"""Lean Beam elaboration for proof attempts.

The checker owns the Beam MCP process and confines it like batch Lean. A
session keeps one attempt document open for one set of compiled imports.
"""

from __future__ import annotations

import json
import math
import os
import selectors
import shutil
import subprocess
import tempfile
import textwrap
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any, TypeVar

from .lean import VeilTimeoutError, _kill_group, repository_root, run_command, smgmt_environment
from .lean_sandbox import ConfinementError, confine, confined_environment

EXECUTABLE_ENV = "INVEIL_PROOF_BEAM"
MAX_CANDIDATES = 8
_MCP_VERSION = "2026-07-28"
#: Lean Beam returns at most 8 MiB in one reply (`responseBytes` in Beam's `Mcp/StdioOutput.lean`) and answers
#: a larger one with the JSON-RPC error `OUTPUT_LIMIT`. More than that, with room for the envelope, is a broken
#: stream, not a reply.
BEAM_REPLY_BYTES = 8 * 1024 * 1024
_MAX_REPLY_BYTES = BEAM_REPLY_BYTES + 64 * 1024
OUTPUT_LIMIT = -32023
#: Each message of the batch run that replaces a reply too large for Beam (`batch_messages`), at most this long.
BATCH_MESSAGE_CHARS = 20_000
OUTPUT_LIMIT_NOTE = (
    "Lean's messages for this check were larger than Lean Beam returns in one reply (8 MiB), so they come from a "
    f"batch Lean run, each cut to {BATCH_MESSAGE_CHARS} characters. The usual cause is many failing tactics that "
    "each print a large goal or report, such as `grind +verbose` on a goal with a large hypothesis.")
_T = TypeVar("_T")


class BeamError(RuntimeError):
    """A Beam session or its workspace could not service a Lean request."""


class BeamOutputLimit(BeamError):
    """Beam elaborated the request but its reply exceeds what Beam returns (`BEAM_REPLY_BYTES`)."""

    def __init__(self) -> None:
        super().__init__(
            "Lean's messages for this check are larger than Lean Beam returns in one reply (8 MiB). The usual "
            "cause is many failing tactics that each print a large goal or report, such as `grind +verbose` on a "
            "goal with a large hypothesis.")


def _revision() -> str:
    return (repository_root() / "beam-toolchain").read_text(encoding="utf-8").strip()


def executable() -> str:
    override = os.environ.get(EXECUTABLE_ENV)
    if override:
        return override
    installed = repository_root() / ".lake" / "lean-beam" / _revision() / "bin" / "lean-beam-mcp"
    return str(installed) if installed.is_file() else "lean-beam-mcp"


def verify_executable(command: str) -> Path:
    """Resolve the installer wrapper and check the provenance of that exact payload."""

    expected = _revision()
    found = shutil.which(command)
    tip = f"Run scripts/install-lean-beam or point {EXECUTABLE_ENV} to an installed wrapper for {expected}."
    if found is None:
        raise BeamError(f"Lean Beam launcher {command!r} was not found. {tip}")
    path = Path(found).resolve()
    manifest = path.parent.parent / "manifest.json"
    try:
        data = json.loads(manifest.read_text(encoding="utf-8"))
        actual = data["sourceCommit"]
        targets = {entry["toolchain"] for entry in data["components"]["targets"]}
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise BeamError(f"Could not read Lean Beam provenance at {manifest}. {tip}") from exc
    if actual != expected:
        raise BeamError(f"Lean Beam at {path} was built from {actual}, expected {expected}. {tip}")
    toolchain = (repository_root() / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain not in targets:
        raise BeamError(f"Lean Beam at {path} has no runtime for {toolchain}. {tip}")
    return path


class _Session:
    def __init__(self, executable: str, root: Path, env: dict[str, str], *,
                 outputs: tuple[Path, ...] = ()) -> None:
        launcher = verify_executable(executable)
        self.root, self.env = root, env
        self.directory = tempfile.TemporaryDirectory(prefix="inveil-beam-", dir=root / ".lake")
        self.path = Path(self.directory.name) / "Attempt.lean"
        self.request_id = 0
        #: Whether Beam tracks the document yet: the first request opens it.
        self.opened = False
        #: Whether a check since the last probe began came from batch Lean (`batch_messages`).
        self.cut = False
        try:
            # Keep the document read-only to Lean, even between requests.
            runtime = self.path.parent / "runtime"
            runtime.mkdir()
            environment = {**os.environ, **env, **smgmt_environment(root)}
            argv, added = confine([str(launcher)], outputs=[runtime, *outputs], env=environment)
            self.process = subprocess.Popen(
                argv, cwd=root, env={**confined_environment(environment), **added},
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            )
        except BaseException:
            self.directory.cleanup()
            raise

    def close(self) -> None:
        try:
            # EOF normally lets Beam close its Lean workers itself.
            self.process.communicate(timeout=1)
        except subprocess.TimeoutExpired:
            _kill_group(self.process)
        finally:
            self.directory.cleanup()

    def call(self, name: str, arguments: dict, root: Path, end: float) -> dict:
        if time.monotonic() >= end:
            raise TimeoutError("Beam elaboration timed out")
        self.request_id += 1
        request = {
            "jsonrpc": "2.0", "id": self.request_id, "method": "tools/call",
            "params": {
                "name": name,
                "arguments": {
                    "workspace": {"root": str(root)},
                    "path": str(self.path.relative_to(root)),
                    **arguments,
                },
                "_meta": {
                    "io.modelcontextprotocol/protocolVersion": _MCP_VERSION,
                    "io.modelcontextprotocol/clientCapabilities": {},
                },
            },
        }
        stdin, stdout = self.process.stdin, self.process.stdout
        assert stdin is not None and stdout is not None
        stdin.write(json.dumps(request).encode() + b"\n")
        stdin.flush()
        pending = bytearray()
        with selectors.DefaultSelector() as selector:
            selector.register(stdout, selectors.EVENT_READ)
            while (remaining := end - time.monotonic()) > 0 and selector.select(remaining):
                chunk = os.read(stdout.fileno(), 65536)
                if not chunk:
                    status = self.process.poll()
                    raise ValueError("Lean Beam exited before it replied"
                                     + (f" (status {status})" if status is not None else "")
                                     + "; the Lean process may have run out of memory")
                pending.extend(chunk)
                if len(pending) > _MAX_REPLY_BYTES:
                    raise ValueError(f"Lean Beam sent more than {_MAX_REPLY_BYTES} bytes without ending its reply")
                while (newline := pending.find(b"\n")) != -1:
                    reply = json.loads(pending[:newline])
                    del pending[:newline + 1]
                    if reply.get("id") != self.request_id:
                        continue
                    if "error" in reply:
                        error = reply["error"]
                        if error.get("code") == OUTPUT_LIMIT:
                            raise BeamOutputLimit()
                        raise BeamError(f"Lean Beam refused the request: {error.get('message', error)}"[:2000])
                    result = reply["result"]
                    reply_data = result["structuredContent"]
                    if result.get("isError"):
                        blockers = reply_data.get("data", {}).get("completion_blocking_diagnostics", [])
                        message = blockers[0]["message"] if blockers else reply_data.get("message", name)
                        raise BeamError(str(message)[:2000])
                    return reply_data
        raise TimeoutError("Beam elaboration timed out")

    def messages(self, text: str, root: Path, end: float, offset: int, goal_lines: int) -> list[dict]:
        self.path.write_text(text, encoding="utf-8")
        options = {"diagnostic_scope": "all", "diagnostics_in_result": True}
        # Beam's `lean_sync` on a tracked document sends an incremental change
        # and waits for diagnostics, but it can return the previous draft's
        # diagnostics stamped with the new version: every item, at the old
        # draft's positions. Nothing in the reply tells them apart, and a stale
        # list for a draft of the same length passes every check below. Once
        # the document is open, `lean_refresh` closes and reopens it from the
        # file on disk and waits for fresh diagnostics, in the same Lean server.
        # The first request of a session opens the document, so nothing earlier
        # can be returned for it.
        operation = "lean_refresh" if self.opened else "lean_sync"
        try:
            synced = self.call(operation, options, root, end)
        except BeamOutputLimit:
            # Beam elaborated the draft, so it tracks the document now.
            self.opened = True
            return batch_messages(text, root, {**self.env, **smgmt_environment(root)}, end, offset, goal_lines)
        self.opened = True
        if root / synced["path"] != self.path:
            raise ValueError("Beam returned diagnostics for another file")
        return _diagnostics(synced, text, offset, goal_lines)

    def check(self, text: str, root: Path, end: float, offset: int, goal_lines: int) -> tuple[list[dict], bool]:
        messages = self.messages(text, root, end, offset, goal_lines)
        self.cut = self.cut or any(m["kind"] == "outputLimit" for m in messages)
        return ([{k: v for k, v in m.items() if k != "kind"} for m in messages if m["severity"] == "error"],
                any(m["kind"] == "hasSorry" for m in messages))

    def probe(self, text: str, root: Path, end: float, offset: int, goal_lines: int,
              position: tuple[int, int], tactics: list[str]) -> dict:
        self.cut = False
        messages = self.messages(text, root, end, offset, goal_lines)
        self.cut = any(m["kind"] == "outputLimit" for m in messages)
        errors = [{k: v for k, v in m.items() if k != "kind"} for m in messages if m["severity"] == "error"]
        probe_line = position[0] + 1 - offset
        diagnostics = [m["text"][:BATCH_MESSAGE_CHARS] for m in messages
                       if m["severity"] == "info" and m["line"] is not None and m["line"] > probe_line]
        debug = {"diagnostics": diagnostics} if diagnostics else {}
        if errors:
            return {"errors": errors, **debug, **({"note": OUTPUT_LIMIT_NOTE} if self.cut else {})}

        # Elaborate the generated Veil theorem with each tactic in its actual
        # source context. Veil can expose the enclosing command as the basis
        # of a position probe.
        line, character = position
        lines = text.split("\n")
        indentation = lines[line][:character]
        if lines[line][character:].strip() != "sorry":
            raise BeamError("Could not locate the draft's final sorry in generated Lean source")
        candidates = []
        for tactic in tactics:
            replacement = textwrap.indent(tactic.rstrip(), indentation)
            amended = "\n".join([*lines[:line], replacement, *lines[line + 1:]])
            errors, has_sorry = self.check(amended, root, end, offset, goal_lines + replacement.count("\n"))
            goals = [message for message in errors if message["text"].startswith("unsolved goals")]
            candidates.append({"closed": not errors and not has_sorry, "goal_states": goals,
                               "errors": [message for message in errors if message not in goals]})
        return {"candidates": candidates, **debug, **({"note": OUTPUT_LIMIT_NOTE} if self.cut else {})}


def _diagnostics(synced: dict[str, Any], text: str, offset: int, goal_lines: int) -> list[dict]:
    """Map Beam's zero-based UTF-16 positions to batch Lean's diagnostic format."""
    diagnostics = synced["diagnostics"]
    source = text.split("\n")
    messages = []
    for item in diagnostics["items"]:
        if item["version"] != synced["version"] or item.get("completionBlocking"):
            raise ValueError("Beam returned incomplete diagnostics")
        start = item["range"]["start"]
        line, column = start["line"], start["character"]
        if not 0 <= line < len(source) or column < 0:
            # Fresh diagnostics always fall inside the document they describe.
            raise BeamError(
                f"Beam returned an invalid diagnostic position: line {line + 1}, "
                f"UTF-16 column {column} (zero-based), in a document with {len(source)} lines"
            )
        prefix = source[line].encode("utf-16-le")[:2 * column]
        severity = "info" if item["severity"] == "information" else item["severity"]
        kind = "hasSorry" if severity == "warning" and item["message"].strip() == "declaration uses `sorry`" else ""
        at = line + 1 - offset
        messages.append({
            "severity": severity, "line": at if 1 <= at <= goal_lines else None, "kind": kind,
            "column": len(prefix.decode("utf-16-le")), "text": item["message"],
        })
    if sum(m["severity"] == "error" for m in messages) != diagnostics["counts"]["error"]:
        raise ValueError("Beam omitted an error from its diagnostics")
    return messages


def batch_messages(text: str, root: Path, env: dict[str, str], end: float, offset: int,
                   goal_lines: int) -> list[dict]:
    """``text``'s messages, as `_Session.messages` gives them, from batch Lean, confined like Beam: for a draft
    whose messages are larger than Beam returns. Each message is cut to `BATCH_MESSAGE_CHARS`, and a warning
    without a line, of kind ``outputLimit``, says so."""

    from .lake_setup import lean_command

    remaining = end - time.monotonic()
    if remaining <= 0:
        raise TimeoutError("Beam elaboration timed out")
    with tempfile.TemporaryDirectory(prefix="inveil-batch-", dir=root / ".lake") as directory:
        folder = Path(directory)
        source = folder / "Attempt.lean"
        source.write_text(text, encoding="utf-8")
        argv, added = lean_command(source, ["--json"], root=root, env=env, timeout=max(1, math.ceil(remaining)))
        try:
            ran = run_command(argv, cwd=root, timeout=max(1, math.ceil(end - time.monotonic())),
                              env={**env, **(added or {})}, confine=[folder])
        except VeilTimeoutError as exc:
            raise TimeoutError("Lean elaboration timed out") from exc
    messages = []
    for row in ran.stdout.splitlines():
        if not row.startswith("{"):
            continue
        item = json.loads(row)
        line = item["pos"]["line"]
        severity = "info" if item["severity"] == "information" else item["severity"]
        body = item["data"]
        if len(body) > BATCH_MESSAGE_CHARS:
            body = body[:BATCH_MESSAGE_CHARS] + f"\n… {len(body) - BATCH_MESSAGE_CHARS} characters cut"
        at = line - offset
        kind = "hasSorry" if severity == "warning" and item["data"].strip() == "declaration uses `sorry`" else ""
        messages.append({"severity": severity, "line": at if 1 <= at <= goal_lines else None,
                         "kind": kind, "column": item["pos"]["column"], "text": body})
    if ran.returncode and not any(m["severity"] == "error" for m in messages):
        raise BeamError("Lean's messages were too large for Lean Beam, and batch Lean failed: "
                        + (ran.stdout + ran.stderr).strip()[-2000:])
    messages.append({"severity": "warning", "line": None, "kind": "outputLimit", "column": None,
                     "text": OUTPUT_LIMIT_NOTE})
    return messages


def run_check(executable: str, text: str, *, root: Path, end: float,
              outputs: tuple[Path, ...], name: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    """Elaborate one job in its own worker, which can be killed independently."""
    try:
        session = _Session(executable, root, env or {}, outputs=outputs)
        try:
            messages = session.messages(text, root, end, 0, len(text.split("\n")))
        finally:
            session.close()
    except TimeoutError:
        raise
    except (OSError, ConfinementError, ValueError, AttributeError, KeyError, TypeError) as exc:
        raise BeamError(f"Could not read Beam diagnostics: {exc}") from exc
    diagnostics = []
    for message in messages:
        severity = "information" if message["severity"] == "info" else message["severity"]
        diagnostics.append(f"{name}:{message['line']}:{message['column']}: {severity}: {message['text']}")
    return subprocess.CompletedProcess([executable], int(any(m["severity"] == "error" for m in messages)),
                                       "\n".join(diagnostics), "")


@dataclass
class _Slot:
    context: tuple[Path, str] | None = None
    session: _Session | None = None

    def stop(self) -> None:
        session, self.session = self.session, None
        if session is not None:
            session.close()


class BeamAttempts:
    """A bounded pool of warm Beam sessions, one document per leased slot."""

    def __init__(self, executable: str, slots: int = 1) -> None:
        if slots < 1:
            raise ValueError("a Beam session pool needs at least one slot")
        self.executable = executable
        self._ready = threading.Condition()
        self._idle = [_Slot() for _ in range(slots)]
        self._size = slots
        self._closed = False

    def close(self) -> None:
        with self._ready:
            if self._closed:
                return
            self._closed = True
            self._ready.notify_all()
            self._ready.wait_for(lambda: len(self._idle) == self._size)
        for slot in self._idle:
            slot.stop()

    def _borrow(self, context: tuple[Path, str], end: float) -> _Slot:
        with self._ready:
            while not self._closed:
                remaining = end - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError("Beam proof request timed out waiting for its session")
                if self._idle:
                    for index in range(len(self._idle) - 1, -1, -1):
                        slot = self._idle[index]
                        if slot.session is not None and slot.context == context:
                            return self._idle.pop(index)
                    # Use a cold slot, or recycle the least recently used idle worker.
                    index = next((i for i, slot in enumerate(self._idle) if slot.session is None), 0)
                    return self._idle.pop(index)
                self._ready.wait(remaining)
            raise BeamError("Beam session pool is closed")

    def probe(self, text: str, *, root: Path, env: dict[str, str], end: float, offset: int,
              goal_lines: int, position: tuple[int, int], tactics: list[str], timing: dict[str, int]) -> dict:
        return self._run(root, env, end, timing, lambda session: session.probe(
            text, root, end, offset, goal_lines, position, tactics))

    def messages(self, text: str, *, root: Path, env: dict[str, str], end: float, offset: int,
                 goal_lines: int, timing: dict[str, int]) -> list[dict]:
        return self._run(root, env, end, timing, lambda session: session.messages(
            text, root, end, offset, goal_lines))

    def _run(self, root: Path, env: dict[str, str], end: float, timing: dict[str, int],
             operation: Callable[[_Session], _T]) -> _T:
        context = (root, env.get("LEAN_PATH", ""))
        queued_at = time.monotonic()
        try:
            slot = self._borrow(context, end)
        finally:
            started_at = time.monotonic()
            timing["beam_lock_wait_ms"] = round((started_at - queued_at) * 1000)
        try:
            if slot.session is None or slot.context != context:
                slot.stop()
                try:
                    slot.session = _Session(self.executable, root, env)
                except (OSError, ConfinementError) as exc:
                    raise BeamError(f"Could not start Lean Beam ({type(exc).__name__}: {exc}). Check the "
                                    "configured executable and toolchain.") from exc
                slot.context = context
            return operation(slot.session)
        except (BeamError, TimeoutError):
            slot.stop()
            raise
        except (OSError, ConfinementError, ValueError, AttributeError, KeyError, TypeError) as exc:
            slot.stop()
            raise BeamError(f"Lean Beam failed: {type(exc).__name__}: {exc}"[:2000]) from exc
        finally:
            timing["beam_execution_ms"] = round((time.monotonic() - started_at) * 1000)
            with self._ready:
                self._idle.append(slot)
                self._ready.notify_all()
