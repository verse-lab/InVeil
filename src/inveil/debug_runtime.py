"""Driver-only hooks for the opt-in, disposable debug pipeline.

The capability is a private file (``$INVEIL_DEBUG_CONFIG``) in the debug run's
private directory, outside every target. A checker caller cannot enable hooks
with job environment overrides (`checker_server.checker_env` passes none), and
the one hook that reaches the checker's jobs, the debug audit, is the
driver's alone: it is served only on the driver's socket
(`checker_daemon.CheckerDaemon.authorize`). An agent that wrote a capability of
its own could enable hooks in its own processes only, whose runs are never
evidence. No hook changes a verdict to success or extends a check's deadline.
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import stat
import threading
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

ENV = "INVEIL_DEBUG_CONFIG"
HANDOFF_ENV = "INVEIL_DEBUG_FORCE_HANDOFF"
_lock = threading.Lock()


def create(path: Path, settings: dict[str, Any]) -> None:
    """Write the capability, private to this user, in ``path``'s private directory."""

    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "w") as handle:
        handle.write(json.dumps(settings, sort_keys=True))
    path.chmod(0o600)


def _private(path: Path) -> bool:
    """Whether ``path`` is this user's, not a link, and no one else may read or write it."""

    info = os.lstat(path)
    return info.st_uid == os.getuid() and not stat.S_ISLNK(info.st_mode) and not info.st_mode & 0o077


def settings() -> dict[str, Any]:
    raw = os.environ.get(ENV)
    if not raw:
        return {}
    try:
        path = Path(raw)
        if not (path.is_file() and _private(path) and _private(path.parent)):
            return {}
        value = json.loads(path.read_text())
        if value["profile"] not in ("debug", "debug-full") or time.time() >= value["expires"]:
            return {}
        return value
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return {}


def enabled() -> bool:
    return bool(settings())


def force_handoff() -> bool:
    return os.environ.get(HANDOFF_ENV) == "1" and enabled()


def audit_environment(env: dict[str, str], *, handoff: bool) -> None:
    """Only the driver's explicit audit (its own socket) may force native work.

    One private marker survives worker/daemon restarts, so the run forces at
    most one handoff. Other audits run natively without repeating interpretation.
    """
    config = settings()
    if not config:
        raise ValueError("debug audit requires a current driver capability")
    env["INVEIL_NATIVE_CHECKS"] = "native"
    if handoff:
        marker = Path(config["journal"]).parent / "handoff-claimed"
        try:
            with marker.open("x"):
                pass
        except FileExistsError:
            return
        env[HANDOFF_ENV] = "1"
        env["INVEIL_NATIVE_CHECKS"] = "handoff"


def event(kind: str, **fields: Any) -> None:
    config = settings()
    if not config:
        return
    append(config["journal"], kind, **fields)


def append(journal: str | Path, kind: str, **fields: Any) -> None:
    # A single write keeps cross-process lines intact; no agent can write here.
    line = json.dumps({"event": kind, "at": time.time(), **fields}, default=str).encode() + b"\n"
    with _lock:
        fd = os.open(journal, os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW, 0o600)
        try:
            os.write(fd, line)
        finally:
            os.close(fd)


def watch_supervisor(config: dict[str, Any], parent: int, stop: Callable[[str], None], *,
                     interval: float = 0.5) -> threading.Thread:
    """Call ``stop`` once the supervising process ``parent`` is gone (this
    process was reparented) or the capability expires.

    After either, `settings` no longer enables the hooks, the journal or the
    deadline, so a worker that carried on would be an ordinary, unbounded run.
    """

    def run() -> None:
        while True:
            if os.getppid() != parent:
                reason = "the debug supervisor exited"
            elif time.time() >= config["expires"]:
                reason = "the debug capability expired"
            else:
                time.sleep(interval)
                continue
            with contextlib.suppress(OSError):
                append(config["journal"], "worker_stop", reason=reason, pid=os.getpid())
            stop(reason)
            return

    thread = threading.Thread(target=run, name="debug-supervisor-watch", daemon=True)
    thread.start()
    return thread


def _within(package: Path, config: dict[str, Any]) -> bool:
    return package.resolve().is_relative_to(Path(config["targets"]).resolve())


def force_review(package: Path, review: Any, *, experiments: bool) -> Any:
    """Add a labelled exercise to a real, valid judge review, once per package.

    Existing blocking findings are retained. The author must perform a real
    documentation revision, and the normal experiment runner checks the model.
    """
    from dataclasses import replace

    from .review import Experiment, Finding, declared_checks

    config = settings()
    if (not config or config["profile"] != "debug-full" or not _within(package, config)
            or not experiments):
        return review
    key = hashlib.sha256(str(package.resolve()).encode()).hexdigest()
    marker = Path(config["journal"]).parent / ("review-" + key)
    with _lock:
        count = int(marker.read_text()) if marker.exists() else 0
        if count >= config["force_revise_rounds"]:
            return review
        marker.write_text(str(count + 1))
    checks = declared_checks(package)
    check = next((c for c in checks.values() if c.mode == "bfs"), None)
    finding = Finding("debug-revision", "blocking", "documentation",
                      "DEBUG-ONLY control-flow exercise; no semantic defect is asserted.",
                      "Add or update debug-exercise.md explaining one actual abstraction boundary and "
                      "the checks that cover it. Keep all real findings and resolve them as usual.")
    extra = () if check is None else (Experiment(
        "debug-experiment", check.name, "bfs", False, True,
        "Rerun this declared exhaustive check through the ordinary experiment runner.",
        "DEBUG-ONLY exercise of judge experiments; this is not a fabricated check result."),)
    result = replace(review, verdict="revise", summary="[DEBUG-ONLY forced revision] " + review.summary,
                     findings=(*review.findings, finding), experiments=(*review.experiments, *extra))
    raw = {**review.raw, "verdict": result.verdict, "summary": result.summary,
           "findings": [f.to_object() for f in result.findings],
           "experiments": [e.to_object() for e in result.experiments]}
    event("forced_review", package=package, original_review=review.raw, forced_round=count + 1)
    return replace(result, raw=raw)


def request_outer_revision(package: Path) -> None:
    """Exercise the real outer controller without inventing a counterexample."""
    from .checker_server import fingerprint, inputs

    config = settings()
    if not config or config["profile"] != "debug-full" or not _within(package, config):
        return
    key = hashlib.sha256(str(package.resolve()).encode()).hexdigest()
    marker = Path(config["journal"]).parent / ("outer-" + key)
    with _lock:
        if marker.exists() or (package / "abstraction-feedback.json").exists():
            return
        marker.touch()
    description = ("DEBUG-ONLY control-flow exercise: reconsider and document one abstraction boundary, "
                   "then regenerate and revalidate the abstraction. No semantic defect is asserted; "
                   "retaining the same justified design is allowed.")
    data = {"schema": 1, "status": "requested", "debug_only": True, "job_id": None,
            "layer": "abstract", "input_hashes": fingerprint(inputs(package)),
            "diagnosis": description, "proposed_change": description, "evidence": [],
            "full_evidence": "debug-revision.md", "created_at": time.time()}
    (package / "debug-revision.md").write_text(description + "\n")
    (package / "abstraction-feedback.json").write_text(json.dumps(data, indent=2) + "\n")
    event("outer_revision_requested", package=package)
