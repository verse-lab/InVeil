"""Locating Veil and running Lean commands headlessly."""

from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import re
import secrets
import shutil
import signal
import stat
import subprocess
import tempfile
import threading
import time
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import safe_io

#: The line a model source carries after `#gen_spec`, where a check command is
#: spliced in. Candidate clauses are spliced at ``INVARIANT_MARKER`` instead,
#: before the spec is finalized (see `inductive`).
CHECK_MARKER = "-- INVEIL_CHECK"


def nat_literal(n: int) -> str:
    """``n`` as a raw `Nat` literal (``nat_lit``), for every number the checker
    generates into Lean: a numeral elaborates through `OfNat`, whose instance
    agent-written Lean in the same file could replace."""

    if type(n) is not int or n < 0:
        raise ValueError(f"not a natural number: {n!r}")
    return f"(nat_lit {n})"


class VeilRunnerError(RuntimeError):
    """Raised when Lean or Veil cannot produce a result."""


class VeilTimeoutError(VeilRunnerError):
    """A process budget expired, without a logical verdict. ``details`` says
    what is known of the run that was stopped (see `run_command`)."""

    def __init__(self, message: str, details: dict[str, Any] | None = None, *, stdout: str = "",
                 stderr: str = "") -> None:
        super().__init__(message)
        self.details: dict[str, Any] = dict(details or {})
        #: What the command printed before it was stopped.
        self.stdout, self.stderr = stdout, stderr


class VeilMemoryError(VeilTimeoutError):
    """A run passed its memory budget (`inveil.memory_guard`) and was killed: a budget exhausted, as a
    timeout is, with ``details["limit"] == "memory"``, the resident bytes seen and the budget."""


class VeilWorkerStalled(VeilRunnerError):
    """Lean reported a cancelled solver task that did not exit. Its worker was reaped."""


class VeilCancelledError(VeilRunnerError):
    """Speculative work was cancelled; this is not a model diagnostic."""


# --- fences of cached compilations -------------------------------------------
#
# Agent-written Lean runs in the same process as the checker's own commands and
# can print anything (``#print "..."``, a tactic's ``trace``, an error that
# quotes a name). The fence around the output a check believes (`Fence`) is
# therefore something the agent cannot know. A cached compilation needs the
# same fence each time it is reused: a random nonce, drawn when its text is
# first staged and kept by the checker, in the state directory no agent turn
# can read (`inveil.state`). An agent's own scratch checks keep theirs with
# their scratch modules.

FENCES = "fences"


def _fence_directory() -> Path:
    from .module_cache import SCRATCH_CACHE
    from .simulation import SCRATCH_BUILD_ENV
    from .state import private_directory, state_dir

    scratch = os.environ.get(SCRATCH_BUILD_ENV)
    if scratch:
        directory = Path(scratch).parent / SCRATCH_CACHE / FENCES
        if not ensure_private_dir(directory, strict=True):
            raise OSError(f"{directory} is not a private directory")
        return directory
    return private_directory(state_dir() / FENCES)


def fence_nonce(content: str) -> str:
    """The nonce of the fence around the staged text ``content``: drawn the
    first time, then the same for the same text."""

    directory = _fence_directory()
    path = directory / hashlib.sha256(b"fence\0" + content.encode()).hexdigest()
    if not path.exists():
        # Created whole under a temporary name, then linked: a concurrent
        # reader never sees a partial nonce, and two writers agree on one.
        temporary = directory / f".{path.name}.{secrets.token_hex(8)}"
        fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            with os.fdopen(fd, "w") as handle:
                handle.write(secrets.token_hex(16))
            try:
                os.link(temporary, path)
            except FileExistsError:
                pass
        finally:
            temporary.unlink(missing_ok=True)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "r") as handle:
        info = os.fstat(handle.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
            raise OSError(f"{path} is not a private file")
        nonce = handle.read()
    if not re.fullmatch(r"[0-9a-f]{32}", nonce):
        raise OSError(f"{path} does not hold a fence nonce")
    return nonce


def ensure_private_dir(path: Path, *, strict: bool = False) -> bool:
    """Create ``path`` (and its parents) if needed; True when it is a real
    directory (not a link) owned by this user that no one else can write
    (with ``strict``, nor read). A directory of this user's that is too open
    is tightened to 0700."""

    mask = 0o077 if strict else 0o022
    try:
        path.mkdir(parents=True, exist_ok=True, mode=0o700)
        info = os.lstat(path)
        if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid():
            return False
        if info.st_mode & mask:
            os.chmod(path, 0o700)  # a directory, not a link: lstat said so
            info = os.lstat(path)
        return stat.S_ISDIR(info.st_mode) and info.st_uid == os.getuid() and not info.st_mode & mask
    except (OSError, NotImplementedError):
        return False


# --- trusting only the checker's own output -----------------------------------

_FENCE_LINE = r"^(?:\S.*?:\d+:\d+: \w+: )?{sentinel}[ \t]*$"


@dataclass(frozen=True)
class Fence:
    """Sentinels the checker prints around the one command whose output it
    believes, ``#print "INVEIL-BEGIN-<nonce>"`` before and ``... END ...``
    after.

    Lean reports messages in the order of the commands, so what the command
    printed is exactly what lies between the two sentinel lines. Agent-written
    commands run before (or after) it and can print anything, but not the
    nonce: it does not exist until the source is staged (`new`), or it is
    drawn for the staged text and kept where the agent cannot read it
    (`derived`, for a compilation that is cached; `fence_nonce`). Output in which either
    sentinel is missing, repeated or out of order is no output at all."""

    nonce: str

    @classmethod
    def new(cls) -> Fence:
        return cls(secrets.token_hex(16))

    @classmethod
    def derived(cls, content: str) -> Fence:
        """The same fence for the same ``content`` (`fence_nonce`)."""

        return cls(fence_nonce(content))

    @property
    def begin(self) -> str:
        return f"INVEIL-BEGIN-{self.nonce}"

    @property
    def end(self) -> str:
        return f"INVEIL-END-{self.nonce}"

    @property
    def opening(self) -> str:
        """The command that prints the opening sentinel."""

        return f'#print "{self.begin}"'

    @property
    def closing(self) -> str:
        return f'#print "{self.end}"'

    def wrap(self, command: str) -> str:
        """``command`` between the two sentinel commands, one per line."""

        return f"{self.opening}\n{command}\n{self.closing}"

    def _lines(self, stdout: str, sentinel: str) -> list[int]:
        pattern = re.compile(_FENCE_LINE.format(sentinel=re.escape(sentinel)))
        return [index for index, line in enumerate(stdout.splitlines()) if pattern.match(line)]

    def window(self, stdout: str) -> str | None:
        """What the fenced command printed; None unless each sentinel line
        occurs exactly once, the beginning first."""

        begins, ends = self._lines(stdout, self.begin), self._lines(stdout, self.end)
        if len(begins) != 1 or len(ends) != 1 or ends[0] < begins[0]:
            return None
        lines = stdout.splitlines()[begins[0] + 1:ends[0]]
        return "\n".join(lines) + "\n" if lines else ""

    def strip(self, stdout: str) -> str:
        """``stdout`` without its sentinel lines."""

        drop = set(self._lines(stdout, self.begin)) | set(self._lines(stdout, self.end))
        lines = [line for index, line in enumerate(stdout.splitlines()) if index not in drop]
        return "\n".join(lines) + "\n" if lines else ""


def repository_root() -> Path:
    """This checkout: the Lake project that resolves the models' imports."""

    return Path(__file__).resolve().parents[2]


def smgmt_environment(root: Path) -> dict[str, str]:
    """Use the cvc5 executable from the same Lake dependency as the in-process solver."""
    system = {'Darwin': 'macOS', 'Windows': 'Win64'}.get(platform.system(), 'Linux')
    arch = 'x86_64' if platform.machine().lower() in ('x86_64', 'amd64') else 'arm64'
    name = 'cvc5.exe' if system == 'Win64' else 'cvc5'
    return {'SMT_CVC5_PATH': str(root / '.lake' / 'packages' / 'cvc5' / f'cvc5-{system}-{arch}-static' / 'bin' / name)}


def resolve_veil_root() -> Path:
    """The Veil source tree Lake fetched for this project, at the commit pinned
    in ``lakefile.lean``; checks run ``lake`` here, so this is the Veil they use."""

    root = repository_root() / ".lake" / "packages" / "veil"
    if (root / "lakefile.lean").is_file() and (root / "Veil").is_dir():
        return root
    raise VeilRunnerError(f"Veil has not been fetched; run `lake build VeilHarness` in {repository_root()}")


def build_harness(root: Path, *, timeout: int) -> None:
    """Build ``VeilHarness`` in ``root`` unless its compiled module is up to date."""
    from .module_cache import build_lock

    source = root / "VeilHarness.lean"
    lake = root / ".lake"
    compiled = lake / "build/lib/lean/VeilHarness.olean"
    # A source newer than its module by date alone (a checkout) stays so after Lake finds nothing to
    # build: the stamp says Lake built, or found built, this very source, so it is not asked again.
    stamp = compiled.with_name("VeilHarness.inveil-built")
    info = source.stat()
    version = f"{info.st_mtime_ns} {info.st_size}"

    # Attempts also import `VeilHarness.PlainGrind`, which the root module does not import; both import
    # `VeilHarness.QuietGrind`, whose source can change while the root's does not.
    modules = [(root / "VeilHarness" / f"{name}.lean", lake / f"build/lib/lean/VeilHarness/{name}.olean")
               for name in ("PlainGrind", "QuietGrind", "Smgmt", "ReplayTime")]

    def plain_current() -> bool:
        try:
            return all(not source.exists() or built.stat().st_mtime >= source.stat().st_mtime
                       for source, built in modules)
        except OSError:
            return False

    def current() -> bool:
        try:
            return plain_current() and (compiled.stat().st_mtime >= info.st_mtime
                                        or stamp.read_text(encoding="utf-8") == version)
        except OSError:
            return False

    if current() and not (lake / "build.lock").exists():
        return
    if not lake.is_dir():
        lake.mkdir(exist_ok=True)
    end = time.monotonic() + min(timeout, 300)
    # Parallel checker processes share the same Lake build. Recheck once its previous builder is done.
    with build_lock(lake, end, operation="VeilHarness"):
        if current():
            return
        built = run_command(["lake", "build", "VeilHarness", "VeilHarness.PlainGrind"], cwd=root,
                            timeout=max(1, math.ceil(end - time.monotonic())))
        if built.returncode:
            raise VeilRunnerError("could not build VeilHarness: " + built.stdout + built.stderr)
        try:
            stamp.write_text(version, encoding="utf-8")
        except OSError:  # a build directory this process may not write: Lake is asked again next time
            pass


_phase_cancel: ContextVar[threading.Event | None] = ContextVar("lean_phase_cancel", default=None)


@contextmanager
def cancellable_phase(cancel: threading.Event) -> Iterator[None]:
    token = _phase_cancel.set(cancel)
    try:
        check_cancelled()
        yield
    finally:
        _phase_cancel.reset(token)


def check_cancelled() -> None:
    cancel = _phase_cancel.get()
    if cancel is not None and cancel.is_set():
        raise VeilCancelledError("lift phase cancelled")


def run_command(argv: list[str], *, cwd: Path, timeout: int,
                env: Mapping[str, str] | None = None, compile_timeout: float | None = None,
                search_started: Path | None = None,
                search_timeout: float | None = None,
                confine: Sequence[Path] | None = None,
                memory_limit: int | None = None,
                stalled_worker: Path | None = None) -> subprocess.CompletedProcess[str]:
    """Run one command to completion, mapping a missing tool or an expired budget.

    ``env`` adds variables to the inherited environment. With ``confine``,
    a run on agent-derived files writes only those directories, the
    checker's outputs for it (`inveil.lean_sandbox`). When the budget
    expires or the caller is interrupted, the command and all its descendants
    are killed: killing only ``lake lean`` would leave its ``lean`` child
    running, orphaned, until it finishes on its own. The command stays in the
    caller's process group, so a supervisor that kills the caller's group (the
    checker service cancelling a job) kills it too; a session of its own would
    survive that.

    Until the command writes ``search_started``, it runs within
    ``compile_timeout``; from then on, given ``search_timeout``, within that
    much more: a search that misses its own deadline does not get the unused
    compilation allowance on top. The file holds what the run last said it was
    doing. A `VeilTimeoutError` carries the limit that stopped the command,
    how long it ran, whether and when its search started, and that phase.

    Confined checks use ``memory_guard.budget()`` when no memory budget is supplied.
    With a budget, the resident memory of the
    command and its descendants is read every `memory_guard.POLL_SECONDS`;
    past the limit they are killed and a `VeilMemoryError` says so. Where user
    systemd scopes are available, the command also runs in a scope of its own
    with a hard memory cap a little above the limit (`memory_guard.contained`);
    ``details["containment"]`` says which way it ran.

    When the worker publishes ``stalled_worker``, kill and reap it before
    raising ``VeilWorkerStalled``. The caller can then launch its replacement."""

    check_cancelled()
    if confine is not None:
        env = {**(env or {}), **smgmt_environment(cwd)}
        if memory_limit is None:
            from . import memory_guard

            memory_limit = memory_guard.budget()
    environment = {**os.environ, **env} if env else None
    if confine is not None:
        from .lean_sandbox import ConfinementError, confined_environment
        from .lean_sandbox import confine as confined

        try:
            argv, added = confined(argv, outputs=confine, env={**os.environ, **(env or {})})
        except ConfinementError as exc:
            raise VeilRunnerError(str(exc)) from exc
        if added:
            # What the run needs of the environment, and no credential it may hold.
            environment = {**confined_environment({**os.environ, **(env or {})}), **added}
    containment: str | None = None
    if memory_limit is not None:
        from . import memory_guard

        argv, containment, environment = memory_guard.contained(argv, memory_limit, environment)
    launch = time.monotonic()
    try:
        process = subprocess.Popen(argv, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   env=environment)
    except FileNotFoundError as exc:
        raise VeilRunnerError(f"required executable not found: {argv[0]}") from exc
    searching: float | None = None
    limit = "total"
    resident = 0
    pressure = stalled_worker.with_name("memory-pressure") if stalled_worker is not None else None
    try:
        if (_phase_cancel.get() is None and compile_timeout is None and search_timeout is None
                and memory_limit is None and stalled_worker is None):
            stdout, stderr = process.communicate(timeout=timeout)
        else:
            end = launch + timeout
            compile_end = launch + compile_timeout if compile_timeout is not None else end
            next_poll = launch
            while True:
                check_cancelled()
                if stalled_worker is not None and stalled_worker.exists():
                    raise VeilWorkerStalled("cancelled solver attempt did not stop")
                now = time.monotonic()
                if memory_limit is not None and now >= next_poll:
                    from . import memory_guard

                    next_poll = now + memory_guard.POLL_SECONDS
                    resident = memory_guard.tree_rss(process.pid)
                    if resident > memory_limit:
                        limit = "memory"
                        raise subprocess.TimeoutExpired(argv, timeout)
                    # Give a supervised worker a chance to reclaim stalled solvers before the cap.
                    near_limit = resident * 10 >= memory_limit * 9
                    if pressure is not None and near_limit != pressure.exists():
                        if near_limit:
                            safe_io.write_bytes(pressure.parent, pressure, b"")
                        else:
                            safe_io.unlink(pressure.parent, pressure)
                if searching is None and search_started is not None and search_started.exists():
                    searching = now
                limit, ends = "total", end
                if search_started is not None and searching is None and compile_end < ends:
                    limit, ends = "compilation", compile_end
                if searching is not None and search_timeout is not None and searching + search_timeout < ends:
                    limit, ends = "search", searching + search_timeout
                remaining = ends - now
                if remaining <= 0:
                    raise subprocess.TimeoutExpired(argv, timeout)
                try:
                    stdout, stderr = process.communicate(timeout=min(0.1, remaining))
                    break
                except subprocess.TimeoutExpired:
                    continue
    except subprocess.TimeoutExpired as exc:
        _kill_group(process)
        # What it printed before it was killed (`communicate` keeps what it has read).
        try:
            partial, partial_err = process.communicate(timeout=10)
        except (subprocess.TimeoutExpired, OSError, ValueError):
            partial, partial_err = "", ""
        printed = {"stdout": partial or "", "stderr": partial_err or ""}
        details = _stopped(limit, launch, search_started, searching, containment)
        if limit == "memory":
            from . import memory_guard

            details.update(resident_bytes=resident, memory_limit_bytes=memory_limit)
            raise VeilMemoryError(f"memory budget exhausted: {memory_guard.describe(resident)} resident, over "
                                  f"{memory_guard.describe(memory_limit or 0)}: {' '.join(argv)}", details, **printed) from exc
        if limit == "compilation":
            raise VeilTimeoutError(
                f"compilation budget exhausted after {compile_timeout:g}s: {' '.join(argv)}", details, **printed) from exc
        if limit == "search":
            raise VeilTimeoutError(
                f"search ran past its {search_timeout:g}s: {' '.join(argv)}", details, **printed) from exc
        raise VeilTimeoutError(f"command timed out after {timeout}s: {' '.join(argv)}", details, **printed) from exc
    except BaseException:
        _kill_group(process)
        raise
    if stalled_worker is not None and stalled_worker.exists():
        raise VeilWorkerStalled("cancelled solver attempt did not stop")
    if containment == "systemd-scope" and process.returncode in (-signal.SIGKILL, 128 + signal.SIGKILL):
        # Killed by its scope's memory cap before the watchdog saw it pass the limit.
        details = _stopped("memory", launch, search_started, searching, containment)
        details.update(resident_bytes=resident, memory_limit_bytes=memory_limit, killed_by="scope")
        raise VeilMemoryError(f"memory budget exhausted: killed by its scope's memory cap: {' '.join(argv)}", details)
    return subprocess.CompletedProcess(argv, process.returncode, stdout, stderr)


def _stopped(limit: str, launch: float, search_started: Path | None, searching: float | None,
             containment: str | None) -> dict[str, Any]:
    """What is known of a run `run_command` stopped: the limit, how long it ran, its search's start and phase."""
    details: dict[str, Any] = {"limit": limit, "run_ms": round((time.monotonic() - launch) * 1000)}
    if containment is not None:
        details["containment"] = containment
    if search_started is not None:
        details["search_started"] = searching is not None
        if searching is not None:
            details["search_started_ms"] = round((searching - launch) * 1000)
            try:
                details["phase"] = search_started.read_text(encoding="utf-8", errors="replace")[:200]
            except OSError:
                pass
    return details


#: The project modules a compiled package module is built against; rebuilding
#: any of them, or any of their submodules, invalidates it.
PROJECT_MODULES = ("VeilRefinement", "VeilHarness")

#: Content hashes of built oleans by (path, mtime, size), for the life of the process.
_OLEAN_HASHES: dict[tuple[str, int, int], str] = {}


def project_lean_inputs(root: Path) -> list[tuple[str, str]]:
    """Content hashes of the lakefile (elaboration options) and every built
    project olean (including submodules). Olean hashes are cached by path,
    mtime and size for the life of the process."""

    lib = root / ".lake/build/lib/lean"
    paths = sorted({p for name in PROJECT_MODULES
                    for p in (*lib.glob(f"{name}.olean"), *lib.glob(f"{name}/**/*.olean"))})
    lakefile = root / "lakefile.lean"
    found = [(lakefile.name, hashlib.sha256(lakefile.read_bytes()).hexdigest())] if lakefile.is_file() else []
    for path in paths:
        info = path.stat()
        key = (str(path), info.st_mtime_ns, info.st_size)
        digest = _OLEAN_HASHES.get(key)
        if digest is None:
            digest = _OLEAN_HASHES[key] = hashlib.sha256(path.read_bytes()).hexdigest()
        found.append((str(path.relative_to(lib)), digest))
    return found


def compile_module(source: Path, build_dir: Path, *, root: Path, timeout: int,
                   native: bool = False, env: Mapping[str, str] | None = None,
                   cache_info: dict[str, Any] | None = None, writable: Sequence[Path] = (),
                   options: Sequence[str] = ()) -> tuple[Path, str]:
    """Compile ``source`` to ``<build_dir>/<stem>.olean``, which a file run with
    `module_path_env(build_dir)` can ``import <stem>``; return the olean and
    what the compilation printed (kept, so a reused olean still has it).

    Elaborating a large model takes most of a check (a 300-line first-order
    module: 28 of 40 seconds), so the olean is reused while the source and the
    project modules it was built against are unchanged. Lean runs with Lake's
    environment and module setup (`inveil.lake_setup`), not bare: the setup
    loads the native code of Veil's dependencies (cvc5).

    ``build_dir`` must be private to this user (`ensure_private_dir`): an olean
    another user could replace would be imported as it stands. It lies out of
    every agent's reach (`inveil.agents.sandbox.AGENT_BUILDS`), and a reused
    olean and its output are believed only under a stamp that records their
    hashes, so a compilation cut short is never reused. ``options``: Lean's command-line options (`-D…`),
    which change how the module is elaborated, not what it declares (they are not part of its cache key).
    """

    if not ensure_private_dir(build_dir):
        raise VeilRunnerError(f"refusing to compile into {build_dir}: another user can write to it")
    end = time.monotonic() + timeout
    olean = build_dir / f"{source.stem}.olean"
    stamp = build_dir / f"{source.stem}.stamp"
    output = build_dir / f"{source.stem}.out"
    c_source = build_dir / f"{source.stem}.c" if native else None
    key = _build_key(source, root)
    reused = _reuse(build_dir, olean, output, stamp, key, c_source)
    if cache_info is not None:
        cache_info["reused"] = reused is not None
    if reused is not None:
        return olean, reused
    for stale in (stamp, olean, output, *((c_source,) if c_source is not None else ())):
        safe_io.unlink(build_dir, stale)
    # Lean writes its outputs, confined, to a directory of their own; they are
    # published into ``build_dir`` once it succeeded (`inveil.lean_sandbox`).
    out = Path(tempfile.mkdtemp(prefix=".compile-", dir=build_dir))
    produced = {olean: out / olean.name, build_dir / f"{source.stem}.ilean": out / f"{source.stem}.ilean",
                **({c_source: out / c_source.name} if c_source is not None else {})}
    args = [f"--root={source.parent}", *options, "-o", str(produced[olean]), "-i", str(out / f"{source.stem}.ilean")]
    if c_source is not None:
        args += ["-c", str(produced[c_source])]
    # Lake calls sources outside its libraries `_unknown`. Give every cached
    # module its real identity: both native initializers and interpreted private
    # declaration names must be distinct across imported helper modules.
    from .lake_setup import direct

    found = direct(source, root=root, env=env, timeout=timeout)
    if found is not None:
        # Lake's environment and setup for this import set, computed once (`inveil.lake_setup`).
        lean, config, env = found
        config = dict(config)
    else:
        lean = None
        # Unconfined: Lake reads only the import header (`lake_setup.direct`, which says why).
        setup = run_command(["lake", "setup-file", str(source)], cwd=root, timeout=timeout,
                            env=env)
        if setup.returncode:
            raise VeilRunnerError(f"could not prepare {source.name}:\n{setup.stdout}{setup.stderr}")
        try:
            config = json.loads(setup.stdout)
        except json.JSONDecodeError as exc:
            raise VeilRunnerError(f"invalid Lake module setup for {source.name}: {exc}") from exc
    config["name"] = source.stem
    setup_path = build_dir / f"{source.stem}.setup.json"
    safe_io.write_text(build_dir, setup_path, json.dumps(config))
    args = [*([lean] if lean is not None else ["lake", "env", "lean"]), str(source), *args,
            "--setup", str(setup_path)]
    remaining = end - time.monotonic()
    try:
        if remaining <= 0:
            raise VeilTimeoutError(f"compilation deadline expired for {source.name}")
        # ``writable``: what else the run may write (the caller vouches that nothing trusts it).
        built = run_command(args, cwd=root, timeout=max(1, math.ceil(remaining)), env=env,
                            confine=[out, *writable])
        if not built.returncode:
            for published, made in produced.items():
                if safe_io.is_regular_file(out, made):
                    os.replace(made, published)
    finally:
        shutil.rmtree(out, ignore_errors=True)
    if built.returncode or not safe_io.is_regular_file(build_dir, olean):
        safe_io.write_text(build_dir, output, built.stdout + built.stderr)
        raise VeilRunnerError(f"could not compile {source.name}:\n" + (built.stdout + built.stderr).strip()[:4000])
    safe_io.write_text(build_dir, output, built.stdout)
    c_bytes = safe_io.read_bytes(build_dir, c_source) if c_source is not None else None
    safe_io.write_text(build_dir, stamp, _stamp(key, safe_io.read_bytes(build_dir, olean), built.stdout, c_bytes))
    return olean, built.stdout


def _stamp(key: str, olean: bytes, output: str, c_source: bytes | None = None) -> str:
    """What a compilation's stamp holds: its build key, and the hashes of the
    olean, the output and the C source."""

    body = f"key={key}\nolean={hashlib.sha256(olean).hexdigest()}\nout={hashlib.sha256(output.encode()).hexdigest()}\n"
    if c_source is not None:
        body += f"c={hashlib.sha256(c_source).hexdigest()}\n"
    return body


def _reuse(build_dir: Path, olean: Path, output: Path, stamp: Path, key: str,
           c_source: Path | None = None) -> str | None:
    """The output of a compilation ``build_dir`` holds for ``key``; None when
    there is none, or its stamp does not vouch for the files as they are."""

    try:
        recorded = safe_io.read_text(build_dir, stamp)
        printed = safe_io.read_text(build_dir, output)
        c_bytes = safe_io.read_bytes(build_dir, c_source) if c_source is not None else None
        expected = _stamp(key, safe_io.read_bytes(build_dir, olean), printed, c_bytes)
    except (OSError, UnicodeError):
        return None
    return printed if recorded == expected else None


def module_path_env(*build_dirs: Path) -> dict[str, str]:
    """The environment under which a Lean run (`lake_setup.lean_command`)
    resolves imports of modules compiled by `compile_module` into
    ``build_dirs`` (Lake's own paths come first)."""

    inherited = os.environ.get("LEAN_PATH")
    return {"LEAN_PATH": os.pathsep.join([*map(str, build_dirs), *([inherited] if inherited else [])])}


def module_current(source: Path, build_dir: Path, *, root: Path, native: bool = False) -> bool:
    """Whether `compile_module` would reuse ``build_dir``'s build of ``source``
    as it stands, without compiling anything."""

    c_source = build_dir / f"{source.stem}.c" if native else None
    try:
        key = _build_key(source, root)
    except OSError:
        return False
    return _reuse(build_dir, build_dir / f"{source.stem}.olean", build_dir / f"{source.stem}.out",
                  build_dir / f"{source.stem}.stamp", key, c_source) is not None


def _build_key(source: Path, root: Path) -> str:
    digest = hashlib.sha256(b"named-lean-module-v2\0" + source.read_bytes())
    for name, content_hash in project_lean_inputs(root):
        digest.update(f"{name}:{content_hash}\0".encode())
    return digest.hexdigest()


def _kill_group(process: subprocess.Popen[str] | subprocess.Popen[bytes]) -> None:
    """SIGKILL ``process`` and every descendant of it, then reap it."""

    for pid in [*_descendants(process.pid), process.pid]:
        try:
            os.kill(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass  # already gone
    process.communicate()


def _descendants(root: int) -> list[int]:
    """The live descendants of ``root``, deepest first."""

    from . import processes

    try:
        children = processes.children(processes.table())
    except OSError:
        return []
    found: list[int] = []
    stack = list(children.get(root, ()))
    while stack:
        pid = stack.pop()
        found.append(pid)
        stack.extend(children.get(pid, ()))
    return found[::-1]
