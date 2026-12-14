"""Running one agent turn: spawn the CLI, follow its output, account, retry.

A turn is one agent conversation that is expected to complete a stage's task.
It may take several invocations of the CLI, each continuing the same native
session: after a transient provider or network error (with backoff), a
content-filter block, or a CLI that died after making progress, within a
budget of continuations in a row without progress; and after a usage or
session limit, once the limit has reset (within a budget of total waiting).
A turn that was cut short can later be resumed by hand.

Every invocation is accounted for as soon as it ends, however it ends: also
when it failed, hit a usage limit, or was cut short because the driver itself
was told to stop.  The usage file keeps one record per run of a turn, so a later
fresh turn of the same stage adds to it instead of erasing it (see
:mod:`inveil.agents.usage`).

Each CLI process gets its own process group.  When it exits, anything it left
behind in that group is terminated, and :func:`stop_all` tears down every group
still running, so background jobs started by an agent never outlive the run.
A sandboxed CLI's processes also carry a mark in their environment, and those
that left the group (``setsid``) but kept the mark are killed as well.

The turn's files lie where the agent can write (the target's ``.inveil/``),
so the runner reaches them without following a link (:mod:`inveil.safe_io`),
from the agent's working directory down: a link the agent left in place of
the log is replaced, never written through.
"""

from __future__ import annotations

import contextlib
import copy
import json
import os
import selectors
import signal
import stat
import subprocess
import sys
import threading
import time
import uuid
from collections.abc import Callable, Iterator, Mapping
from contextlib import contextmanager
from dataclasses import dataclass, replace
from datetime import datetime, timedelta
from pathlib import Path
from types import FrameType
from typing import IO, Any

from inveil import processes, safe_io
from inveil.agents import ceiling as usage_ceiling
from inveil.agents import usage as usage_records
from inveil.agents.backends import (
    AgentSettings,
    Backend,
    Invocation,
    Totals,
    backend_for,
    token_total,
    valid_session_id,
)
from inveil.agents.outcome import Outcome, classify, reset_delay
from inveil.agents.sandbox import (
    WRAP_ENV,
    SandboxError,
    api_proxy_down,
    home_for,
    other_homes,
    owns_memory,
    release_wrap,
    set_memory_owner,
    wrap,
)

FAILED = 1
RATE_LIMITED = 75
INTERRUPTED = 130
#: A turn the run's total time ended (`end_turns`; `inveil.run_budget`), as timeout(1) says.
OUT_OF_TIME = 124

# Seconds a process group gets between SIGTERM and SIGKILL.
GRACE_SECONDS = 3.0
# Once the CLI has exited, how long output still in the pipe may keep arriving.
DRAIN_SECONDS = 2.0
# How long to wait before trying again after a usage limit that names no reset time.
RATE_LIMIT_POLL_SECONDS = 15 * 60
# Added to every usage-limit wait, so the provider has surely reset the limit.
RESET_MARGIN_SECONDS = 60
#: Ceiling on automatic continuations in one turn, progress or not, so a CLI that
#: keeps dying after doing a little work cannot be restarted forever.
MAX_CONTINUATIONS = 100
#: Invocations in a row that failed with a transient error while the API proxy
#: (`sandbox.API_PROXY_ENV`) refused connections, after which the turn gives up:
#: each takes minutes, and retrying does not bring a dead tunnel back.
PROXY_DOWN_ATTEMPTS = 3

RESUME_MESSAGE = (
    "Your previous session on this task ended before the work was finished. Look at the current state of the "
    "workspace to see what has already been done, keep whatever is complete and correct, and carry on until every "
    "remaining deliverable of the original task is in place."
)
TRANSIENT_MESSAGE = (
    "The connection to the model dropped partway through your last reply. Nothing needs to be redone: pick up "
    "exactly where you stopped and keep working on the task."
)
REFUSAL_MESSAGE = (
    "Your last reply was stopped by the provider's content filter. This is legitimate formal-verification work on "
    "a protocol model. Please carry on with the task, describing everything in plain, neutral technical language."
)
REFUSAL_NOTE = (
    "Note: an earlier attempt at this request was stopped by the provider's content filter. This is legitimate "
    "formal-verification work; please phrase your reasoning and output in plain, neutral technical language."
)
LIMIT_RESET_MESSAGE = (
    "The provider's usage limit paused you; it has reset now. Continue where you left off; the workspace still "
    "holds your work."
)

_REASON_FRESH = "fresh"
_REASON_RESUMED = "resumed"
_REASON_FOLLOW_UP = "follow-up"
_REASON_TRANSIENT = "after transient error"
_REASON_REFUSED = "after refusal"
_REASON_DIED = "after the CLI stopped unexpectedly"
_REASON_LIMIT = "after usage limit reset"
_REASON_CEILING = "after the usage ceiling's pause"

CEILING_MESSAGE = (
    "You were paused for a while to leave room in the account's usage quota; the pause is over. Continue where "
    "you left off; the workspace still holds your work. Background tasks and subagents that were running when the "
    "pause began were stopped: start again whatever of them you still need."
)


class _CeilingReached(Exception):
    """Raised from the output handler to stop the CLI at the usage ceiling (`inveil.agents.ceiling`)."""


@dataclass(frozen=True)
class TurnFiles:
    """Where one turn keeps its records; every path but ``prompt`` derives from ``log``."""

    log: Path
    prompt: Path

    def __post_init__(self) -> None:
        object.__setattr__(self, "log", Path(self.log))
        object.__setattr__(self, "prompt", Path(self.prompt))
        if self.log.suffix != ".log":
            raise ValueError(f"turn log must be a .log file, got {self.log}")

    def _beside(self, suffix: str) -> Path:
        return self.log.with_name(self.log.stem + suffix)

    @property
    def events(self) -> Path:
        return self._beside(".events.jsonl")

    @property
    def session(self) -> Path:
        return self._beside(".session.json")

    @property
    def usage(self) -> Path:
        return self._beside(".usage.json")

    @property
    def pid(self) -> Path:
        return self._beside(".pid")


def _backoff(attempt: int) -> float:
    """Seconds to wait before the ``attempt``-th consecutive retry after a transient error."""

    return float(min(300, 10 * 2 ** (attempt - 1)))


# --------------------------------------------------------------------------
# Process registry and stopping
# --------------------------------------------------------------------------

_lock = threading.Lock()
_running: dict[int, subprocess.Popen[bytes]] = {}
# Includes daemon trees before their startup handshake has completed. Plain
# snapshots let the emergency signal path avoid locks held by interrupted code.
_tree_marks: set[str] = set()
_stopping = threading.Event()
_stop_signal: int | None = None
_stop_scopes = 0
#: The run's time is up (`end_turns`): turns end, and new ones do not start, until `resume_turns`.
_ending = threading.Event()


def stop_requested() -> bool:
    return _stop_signal is not None or _stopping.is_set()


def end_turns() -> None:
    """Stop every running agent because the run's total time is up
    (`inveil.run_budget`): its turn returns :data:`OUT_OF_TIME`, and no turn
    starts until `resume_turns`. Unlike `stop_all` it is no stop request:
    the run still ends as usual, and a session after it (the report session,
    `inveil.report_session`) may start once turns resume. Also how that
    session's own limit ends it. Safe to call from any thread."""

    with _lock:
        _ending.set()
        processes = list(_running.values())
    _stop_groups(processes)


def resume_turns() -> None:
    """Let turns start again after `end_turns`."""

    _ending.clear()


def turns_ended() -> bool:
    return _ending.is_set()


def _signal_group(pgid: int, signum: int) -> bool:
    """Send ``signum`` to a process group; False when nobody in it can receive it."""

    try:
        os.killpg(pgid, signum)
    except ProcessLookupError:
        return False
    except PermissionError:
        # macOS answers EPERM for a group that only holds zombies.
        return False
    return True


def _group_alive(pgid: int) -> bool:
    return _signal_group(pgid, 0)


def _stop_groups(processes: list[subprocess.Popen[bytes]]) -> list[subprocess.Popen[bytes]]:
    """SIGTERM each process's group, then SIGKILL the groups still there after
    the grace period; return the processes whose groups had to be killed."""

    for process in processes:
        _signal_group(process.pid, signal.SIGTERM)
    deadline = time.monotonic() + GRACE_SECONDS
    remaining = processes
    while remaining:
        for process in remaining:
            process.poll()  # reap the leader so it does not keep the group alive as a zombie
        remaining = [process for process in remaining if _group_alive(process.pid)]
        if not remaining or time.monotonic() >= deadline:
            break
        time.sleep(0.05)
    for process in remaining:
        _signal_group(process.pid, signal.SIGKILL)
    if remaining:
        _report_survivors(groups={process.pid for process in remaining})
    return remaining


def _terminate_group(process: subprocess.Popen[bytes]) -> None:
    """Stop the process's group (see `_stop_groups`) and reap the process.

    The process is reaped whatever `_stop_groups` concluded: it can exit
    between that function's ``poll()`` and its group check, which then finds
    a group of only an unreaped zombie and reads it as gone (macOS: EPERM).
    Once the group is stopped it has exited, or is exiting, so the wait ends
    at once. A process still running after the wait is an anomaly: its group
    was misjudged gone (EPERM also answers for a member we may not signal),
    or it outlived SIGKILL. The group, which may hold other members still
    running, and the process are killed, and what survives is reported."""

    _stop_groups([process])
    try:
        process.wait(timeout=GRACE_SECONDS)
    except subprocess.TimeoutExpired:
        print(f"inveil: process {process.pid} was still running after its group was stopped; killing the group",
              file=sys.stderr, flush=True)
        _signal_group(process.pid, signal.SIGKILL)
        with contextlib.suppress(OSError):
            process.kill()
        with contextlib.suppress(subprocess.TimeoutExpired):
            process.wait(timeout=GRACE_SECONDS)
        _report_survivors(pids={process.pid}, groups={process.pid})


def _register(process: subprocess.Popen[bytes]) -> bool:
    """Track a running child; False if a stop was requested in the meantime."""

    with _lock:
        _running[process.pid] = process
        return not stop_requested()


def _unregister(process: subprocess.Popen[bytes]) -> None:
    with _lock:
        _running.pop(process.pid, None)


def stop_all() -> None:
    """Stop every running agent and refuse to start new invocations.

    Safe to call from any thread.  Turns that are waiting to retry return
    :data:`INTERRUPTED` immediately, and so do turns whose child is stopped here.
    """

    with _lock:
        _stopping.set()
        processes = list(_running.values())
    _stop_groups(processes)


def _wait(seconds: float) -> bool:
    """Sleep up to ``seconds``; True (at once) if a stop is requested, or the
    run's time ends (`end_turns`), meanwhile."""

    end = time.monotonic() + seconds
    while not _ending.is_set():
        if _stopping.wait(min(1.0, max(0.0, end - time.monotonic()))):
            return True
        if time.monotonic() >= end:
            return False
    return True


def _exit_on_signal(signum: int, _frame: FrameType | None) -> None:
    global _stop_signal
    if _stop_signal is not None:
        _force_exit(signum)
        return  # only reachable in tests replacing os._exit
    _stop_signal = signum
    raise SystemExit(128 + signum)


def _force_exit(signum: int) -> None:
    """Second signal: bounded best-effort cleanup without acquiring our locks."""
    for pid in tuple(_running):
        _signal_group(pid, signal.SIGKILL)
    try:
        for pid in _marked_processes({f'{WRAP_ENV}={mark}' for mark in tuple(_tree_marks)}):
            if pid != os.getpid():
                with contextlib.suppress(OSError):
                    os.kill(pid, signal.SIGKILL)
    finally:
        os._exit(128 + signum)


@contextmanager
def stoppable() -> Iterator[None]:
    """Scope in which agent runs are torn down if anything goes wrong.

    The outermost scope clears a previous request. Explicit handlers also
    replace inherited SIG_IGN (detached shells ignore SIGINT). Nested scopes
    never clear a stop. Any exception stops all running agents first.
    """

    global _stop_scopes, _stop_signal
    with _lock:
        if _stop_scopes == 0:
            _stopping.clear()
            _stop_signal = None
        _stop_scopes += 1
    previous: dict[int, Any] = {}
    if threading.current_thread() is threading.main_thread():
        for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            previous[signum] = signal.getsignal(signum)
            signal.signal(signum, _exit_on_signal)
    try:
        yield
    except BaseException:
        stop_all()
        raise
    finally:
        for number, handler in previous.items():
            signal.signal(number, signal.SIG_DFL if handler is None else handler)
        with _lock:
            _stop_scopes -= 1
            if _stop_scopes == 0 and _stop_signal is not None:
                _stopping.set()
                _stop_signal = None


# --------------------------------------------------------------------------
# Files
# --------------------------------------------------------------------------


def _root(path: Path, cwd: Path) -> Path:
    """The directory ``path`` is reached from without following a link: the
    agent's working directory when ``path`` lies under it (the agent can
    write all of that), else the file's own directory, which the driver made
    and the agent cannot write."""

    path, cwd = Path(os.path.abspath(path)), Path(os.path.abspath(cwd))
    if path != cwd and path.is_relative_to(cwd):
        return cwd
    path.parent.mkdir(parents=True, exist_ok=True)
    return path.parent


def _write_atomic(path: Path, text: str, root: Path) -> None:
    # Other tools poll these files; never let them see a half-written one.  The
    # temporary name (random) matches neither "*.pid" nor "*.usage.json", and a
    # link at ``path`` is replaced, not written through.
    safe_io.write_text(root, path, text)


def _write_json(path: Path, value: object, root: Path) -> None:
    _write_atomic(path, json.dumps(value, indent=2) + "\n", root)


def _read_json(path: Path, root: Path) -> object:
    try:
        return json.loads(safe_io.read_text(root, path))
    except (OSError, UnicodeDecodeError, ValueError):
        return None


def _open_append(root: Path, path: Path) -> IO[str]:
    """``path`` opened for appending; something other than a regular file in
    its place (a link the agent left, a pipe that would block the open) is
    removed first, never written through."""

    try:
        status = os.stat(path, follow_symlinks=False)
    except FileNotFoundError:
        pass
    else:
        if not stat.S_ISREG(status.st_mode):
            safe_io.unlink(root, path)
    return safe_io.open_append(root, path)


class _Log:
    """The human-readable log, flushed line by line so it can be followed live."""

    def __init__(self, path: Path, root: Path) -> None:
        self._handle = _open_append(root, path)

    def write(self, text: str) -> None:
        self._handle.write(text if text.endswith("\n") else text + "\n")
        self._handle.flush()

    def close(self) -> None:
        self._handle.close()


def _now() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def _minutes(seconds: float) -> str:
    return f"{seconds / 60:.0f} min"


def _clock() -> datetime:
    """The current local time, timezone-aware; reset times are measured against it."""

    return datetime.now().astimezone()


def _stamp() -> str:
    """The current local time for a usage record, to the second and with its offset."""

    return _clock().isoformat(timespec="seconds")


def _describe(error: BaseException) -> str:
    if isinstance(error, SystemExit):
        return f"SystemExit({error.code})"
    text = str(error)
    return f"{type(error).__name__}: {text}" if text else type(error).__name__


def _percent(report: Mapping[str, Any] | None) -> str:
    value = report.get("utilization") if report is not None else None
    return f"{value * 100:.0f}%" if isinstance(value, (int, float)) else "?"


def _clock_after(seconds: float) -> str:
    """The local wall-clock time ``seconds`` from now, with the date when it is not today."""

    now = _clock()
    then = now + timedelta(seconds=seconds)
    return then.strftime("%H:%M" if then.date() == now.date() else "%b %d %H:%M")


# --------------------------------------------------------------------------
# One invocation
# --------------------------------------------------------------------------


def _feed(stream: IO[bytes] | None, text: str) -> None:
    if stream is None:
        return
    try:
        stream.write(text.encode("utf-8"))
    except OSError:
        pass  # the child exited or closed stdin early; its output will say why
    finally:
        try:
            stream.close()
        except OSError:
            pass


def _pump(process: subprocess.Popen[bytes], handle: Callable[[bytes], None],
          cancelled: Callable[[], bool] | None = None) -> None:
    """Hand each output line to ``handle`` until the CLI has exited and its output is drained.

    Reading stops shortly after the CLI exits even if a background process it
    started still holds the pipe open, which a plain blocking read would not.
    """

    stream = process.stdout
    if stream is None:
        return
    descriptor = stream.fileno()
    os.set_blocking(descriptor, False)
    pending = b""
    exited_at: float | None = None
    with selectors.DefaultSelector() as selector:
        selector.register(descriptor, selectors.EVENT_READ)
        while cancelled is None or not cancelled():
            if exited_at is None and process.poll() is not None:
                exited_at = time.monotonic()
            ready = selector.select(0.2 if exited_at is None else 0.05)
            if not ready:
                if exited_at is not None:
                    break
                continue
            try:
                chunk = os.read(descriptor, 65536)
            except (BlockingIOError, InterruptedError):
                continue
            if not chunk:
                break
            pending += chunk
            *lines, pending = pending.split(b"\n")
            for line in lines:
                handle(line)
            if exited_at is not None and time.monotonic() - exited_at > DRAIN_SECONDS:
                break
    if pending:
        handle(pending)


class SpawnError(OSError):
    """The agent CLI could not be started at all."""


def _run_cli(
    argv: list[str],
    *,
    cwd: Path,
    env: Mapping[str, str],
    stdin_text: str,
    pid_file: Path,
    on_line: Callable[[bytes], None],
    cancelled: Callable[[], bool] | None = None,
) -> int:
    mark = env.get(WRAP_ENV)
    if mark:
        _tree_marks.add(mark)
    try:
        return _spawn_cli(argv, cwd=cwd, env=env, stdin_text=stdin_text, pid_file=pid_file, on_line=on_line,
                          cancelled=cancelled)
    finally:
        # Also covers a signal during Popen, before the process registry exists.
        _kill_marked(env)
        if mark:
            _tree_marks.discard(mark)


def _spawn_cli(
    argv: list[str], *, cwd: Path, env: Mapping[str, str], stdin_text: str,
    pid_file: Path, on_line: Callable[[bytes], None], cancelled: Callable[[], bool] | None = None,
) -> int:
    """Run one CLI process in its own group, feeding ``stdin_text`` and handing
    each output line to ``on_line``; return its exit code.

    Raises SpawnError when the process cannot be started. Whatever the process
    group still holds when this returns, or when an exception escapes, is
    terminated, so nothing the CLI started outlives the call.
    """

    try:
        process = subprocess.Popen(
            argv,
            cwd=cwd,
            env=dict(env),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
    except OSError as error:
        release_wrap(env)
        raise SpawnError(error.errno, error.strerror, error.filename) from error
    feeder: threading.Thread | None = None
    root = _root(pid_file, cwd)
    try:
        if not _register(process):
            _signal_group(process.pid, signal.SIGKILL)
        from inveil.debug_runtime import enabled as debug_enabled
        from inveil.debug_runtime import event as debug_event

        # The requested wrap only; `_observe_sandbox` records whether it confined anything.
        debug_event("agent_invocation", pid=process.pid, cwd=cwd, sandbox_mark=env.get(WRAP_ENV))
        if env.get(WRAP_ENV) and debug_enabled():
            threading.Thread(target=_observe_sandbox, args=(process, env[WRAP_ENV]), daemon=True,
                             name="sandbox-observer").start()
        _write_atomic(pid_file, f"{process.pid}\n", root)
        feeder = threading.Thread(target=_feed, args=(process.stdin, stdin_text), daemon=True)
        feeder.start()
        _pump(process, on_line, cancelled)
        while cancelled is not None and process.poll() is None:
            if cancelled():
                return -signal.SIGTERM
            try:
                return process.wait(timeout=0.2)
            except subprocess.TimeoutExpired:
                pass
        return process.wait()
    finally:
        # Also runs on KeyboardInterrupt/SystemExit: the child group must not survive us.
        _terminate_group(process)
        # A sandboxed CLI's srt is gone now, and its bridge sockets with it.
        release_wrap(env)
        _unregister(process)
        with contextlib.suppress(OSError):
            safe_io.unlink(root, pid_file)
        if feeder is not None:
            feeder.join(timeout=1.0)
        if process.stdout is not None:
            process.stdout.close()


#: Where Linux shows each process's environment.
_PROC = "/proc"


def _kill_marked(env: Mapping[str, str]) -> None:
    """SIGKILL every process whose environment carries the wrap's mark
    (`inveil.agents.sandbox.WRAP_ENV`): those a sandboxed agent started in a
    session of their own, out of reach of the process group. Best effort: a
    process that cleared its environment is not found."""

    token = env.get(WRAP_ENV)
    if not token:
        return
    try:
        pids = _marked_processes(f"{WRAP_ENV}={token}")
    except Exception:  # finding them must never take the turn down
        return
    for pid in pids:
        if pid != os.getpid():
            with contextlib.suppress(OSError):
                os.kill(pid, signal.SIGKILL)
    if pids and stop_requested():
        _report_survivors(pids=set(pids))


def _report_survivors(*, pids: set[int] | None = None, groups: set[int] | None = None) -> None:
    """Report live processes left after escalation, excluding unreapable zombies."""
    deadline = time.monotonic() + .5
    while True:
        try:
            listed = processes.table()
        except OSError as error:
            print(f'inveil: could not verify process cleanup: {error}', file=sys.stderr, flush=True)
            return
        alive = [pid for pid, process in listed.items() if pid != os.getpid() and not process.zombie
                 and (pid in (pids or set()) or process.pgid in (groups or set()))]
        if not alive:
            return
        if time.monotonic() >= deadline:
            print(f'inveil: processes still alive after cleanup: {alive}', file=sys.stderr, flush=True)
            return
        time.sleep(.05)


def _marked_processes(mark: str | set[str]) -> list[int]:
    """The processes of this user whose environment holds ``mark`` (NAME=VALUE),
    or one of the marks."""

    marks = {mark} if isinstance(mark, str) else mark
    return sorted({pid for item in marks for pid in processes.marked(item)})


def _descendants(root: int) -> list[int]:
    """The live processes below ``root``, from one listing."""

    children = processes.children(processes.table())
    found, frontier = [], [root]
    while frontier:
        below = children.get(frontier.pop(), [])
        found += below
        frontier += below
    return found


def sandbox_confinement(pid: int) -> tuple[bool, str] | None:
    """Whether the OS confines ``pid`` beyond this process, and how that was
    read; None when it cannot be told (unsupported platform, this process
    itself confined, or ``pid`` gone).

    macOS: ``sandbox_check(pid, NULL, SANDBOX_FILTER_NONE)`` is 1 for a process
    under a Seatbelt profile (what srt applies via sandbox-exec). Linux: a mount
    namespace other than this process's (what bubblewrap creates)."""

    if sys.platform == "darwin":
        import ctypes

        try:
            check = ctypes.CDLL("/usr/lib/libSystem.B.dylib").sandbox_check
        except (OSError, AttributeError):
            return None
        check.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int]
        check.restype = ctypes.c_int
        if check(os.getpid(), None, 0) != 0:
            return None
        state = check(pid, None, 0)
        return (state == 1, "sandbox_check") if state in (0, 1) else None
    if sys.platform.startswith("linux"):
        try:
            mine = os.stat(os.path.join(_PROC, "self", "ns", "mnt")).st_ino
            theirs = os.stat(os.path.join(_PROC, str(pid), "ns", "mnt")).st_ino
        except OSError:
            return None
        return theirs != mine, "mount_namespace"
    return None


#: How long the observer looks for a confined process below a sandboxed CLI.
SANDBOX_OBSERVE_SECONDS = 60.0


def _observe_sandbox(process: subprocess.Popen, mark: str) -> None:
    """Record whether the OS actually confined a process the wrapped command
    started (debug runs only): evidence of execution, not of configuration.
    The wrapper itself (srt) runs unconfined; the command it starts must not."""

    from inveil.debug_runtime import event as debug_event

    end = time.monotonic() + SANDBOX_OBSERVE_SECONDS
    seen: dict[int, str] = {}
    while process.poll() is None and time.monotonic() < end:
        for pid in _descendants(process.pid):
            observed = sandbox_confinement(pid)
            if observed is None:
                continue
            seen[pid] = observed[1]
            if observed[0]:
                debug_event("sandbox_observed", pid=process.pid, sandbox_mark=mark, confined=True,
                            confined_pid=pid, method=observed[1])
                return
        time.sleep(0.1)
    debug_event("sandbox_observed", pid=process.pid, sandbox_mark=mark, confined=False,
                inspected=sorted(seen), method=sorted(set(seen.values())))


class _Turn:
    """State shared by the invocations of one :func:`run_turn` call.

    ``totals`` start from what the run continues (for a resumed conversation,
    what earlier records already counted for it); the run's record in the usage
    file holds only what it adds.  ``history`` are the earlier records.
    """

    def __init__(
        self,
        settings: AgentSettings,
        files: TurnFiles,
        *,
        cwd: Path,
        package: Path | None,
        label: str,
        env: Mapping[str, str] | None,
        log: _Log,
        totals: Totals,
        how: str = _REASON_FRESH,
        history: list[usage_records.Record] | None = None,
    ) -> None:
        self.settings = settings
        self.backend: Backend = backend_for(settings)
        self.files = files
        self.cwd = cwd
        #: What the turn's files (all beside the log) are reached from.
        self.root = _root(files.log, cwd)
        self.package = package
        self.label = label
        self.env = env
        self.log = log
        self.totals = totals
        self.meter = self.backend.meter()
        self.how = how
        # Reports can deliberately continue the author's native session. A stand-alone report
        # and the independent judges use their own homes.
        self.home_role = ("author" if settings.checker_role == "reporter" and totals.session_id is not None
                          else settings.checker_role)
        self.history = list(history or [])
        # The figures the run's own share is measured from.
        self.baseline = copy.deepcopy(totals)
        # Invocations the conversation had in earlier runs, so the log keeps counting on.
        self.prior = 0 if how == _REASON_FRESH else usage_records.continued_invocations(self.history)
        self.started_at = _stamp()
        self.ended_at: str | None = None
        self.status: int | None = None
        self.outcome: str | None = None
        self.recovered: dict[str, int | float] | None = None
        self._first = True

    @property
    def session_id(self) -> str | None:
        return self.totals.session_id

    def record(self) -> usage_records.Record:
        """This run's record in the usage file, as it stands."""

        return {
            "how": self.how,
            "agent": self.settings.agent,
            "model": self.settings.model or self.totals.model,
            "effort": self.settings.effort,
            "session_id": self.totals.session_id,
            "started_at": self.started_at,
            "ended_at": self.ended_at,
            "status": self.status,
            "outcome": self.outcome,
            **usage_records.share(self.totals, self.baseline),
            **({"recovered": self.recovered} if self.recovered else {}),
        }

    def save(self) -> None:
        """Write the usage file: the earlier records, then this run's."""

        try:
            _write_json(self.files.usage, usage_records.compose([*self.history, self.record()]), self.root)
        except OSError as error:
            self.log.write(f"! could not write {self.files.usage.name}: {error}")

    def bind(self, session_id: str) -> None:
        """Remember the native session so later invocations continue it."""

        previous = self.totals.session_id
        if session_id == previous:
            return
        if previous is None:
            self.log.write(f"[session {session_id}]")
        else:
            self.log.write(f"[session continues as {session_id}, was {previous}]")
        self.totals.session_id = session_id
        _write_json(
            self.files.session,
            {
                "agent": self.settings.agent,
                "session_id": session_id,
                "model": self.settings.model,
                "effort": self.settings.effort,
                "cwd": str(self.cwd),
                **({"home_role": "judge"} if self.settings.sandbox and self.home_role == "judge" else {}),
            },
            self.root,
        )
        self.save()

    def invoke(self, message: str) -> Invocation:
        """Run the CLI once and account for the run, also when it fails or an exception cuts it short."""

        invocation = Invocation(resumed_session=self.session_id)
        settings = self.settings
        if settings.sandbox and settings.checker_socket is not None:
            # The sandbox would also have to open every link on the way (macOS's /tmp).
            settings = replace(settings, checker_socket=settings.checker_socket.resolve())
        argv = self.backend.command(settings, self.session_id, self.package)
        child_env = self.backend.environment(os.environ if self.env is None else self.env, self.cwd)
        # Track escaped descendants for unsandboxed invocations too.
        child_env[WRAP_ENV] = uuid.uuid4().hex
        started = time.monotonic()
        measuring = False
        memory_home: Path | None = None
        try:
            safe_io.write_text(_root(self.files.prompt, self.cwd), self.files.prompt, message)
            if self.settings.sandbox:
                work_dir = self.files.log.parent
                home = home_for(work_dir, settings.agent, role=self.home_role)
                resuming = self.home_role == "author" and owns_memory(home, invocation.resumed_session)
                argv, child_env = wrap(
                    argv,
                    child_env,
                    agent=self.settings.agent,
                    cwd=self.cwd,
                    home=home,
                    socket=settings.checker_socket,
                    read_only=settings.read_only,
                    hidden=settings.hidden,
                    private_homes=other_homes(work_dir, settings.agent, self.home_role),
                    resuming=resuming,
                )
                if self.home_role == "author":
                    if not resuming:
                        set_memory_owner(home, None)
                    memory_home = home
            self._meter(self.meter.before, invocation, argv, child_env)
            measuring = True
            self._check_uncounted(invocation)
            with _open_append(self.root, self.files.events) as events:
                invocation.exit_code = _run_cli(
                    argv,
                    cwd=self.cwd,
                    env=child_env,
                    stdin_text=message,
                    pid_file=self.files.pid,
                    on_line=lambda raw: self._take(raw, invocation, events),
                    **({"cancelled": settings.cancelled} if settings.cancelled is not None else {}),
                )
        except _CeilingReached:
            pass  # the CLI's group is stopped; the turn waits (`_drive`)
        except SandboxError as error:
            text = f"agent sandbox: {error}"
            invocation.diagnostics.append(text)
            self.log.write(f"! {text}")
        except SpawnError as error:
            text = f"could not start {argv[0]}: {error}"
            invocation.diagnostics.append(text)
            self.log.write(f"! {text}")
        except OSError as error:  # e.g. the log or events file became unwritable mid-run
            text = f"agent run failed: {error}"
            invocation.diagnostics.append(text)
            self.log.write(f"! {text}")
        finally:
            # What the wrap made goes also when the CLI never started (`_run_cli`
            # releases it as well; a second release does nothing).
            release_wrap(child_env)
            # Also on KeyboardInterrupt/SystemExit (the driver told to stop): by
            # now the CLI's process group is gone, and what it spent still counts.
            invocation.wall_ms = int((time.monotonic() - started) * 1000)
            if measuring:
                self._meter(self.meter.after, invocation)
                if memory_home is not None and self.session_id is not None:
                    try:
                        set_memory_owner(memory_home, self.session_id)
                    except OSError as error:
                        self.log.write(f"! could not record the agent memory's session: {error}")
            self._account(invocation)
        return invocation

    def _meter(self, step: Callable[..., list[str]], *arguments: Any) -> None:
        try:
            lines = step(*arguments)
        except Exception as error:  # reading the CLI's records must never take the turn down
            lines = [f"! could not read the agent's session records: {error!r}"]
        for line in lines:
            self.log.write(line)

    def _check_uncounted(self, invocation: Invocation) -> None:
        """Note, once per run, what the session log of a resumed conversation shows beyond what was counted.

        That happens when an earlier run ended without accounting (its driver
        was killed outright); this run's record includes it, under ``recovered``.
        """

        if not self._first:
            return
        self._first = False
        logged, session = invocation.session_usage_before, invocation.resumed_session
        if logged is None or session is None:
            return
        uncounted = usage_records.minus(logged, self.baseline.sessions.get(session, {}))
        if token_total(uncounted) > 0:
            self.recovered = uncounted
            self.log.write(
                f"[usage] the session log of {session} shows {token_total(uncounted)} tokens that no earlier record "
                "counted; this turn's record includes them"
            )

    def _account(self, invocation: Invocation) -> None:
        self.totals.invocations += 1
        try:
            self.backend.account(invocation, self.totals)
        except Exception as error:  # nor may accounting
            self.log.write(f"! could not account for the invocation: {error!r}")
        self.save()

    def _take(self, raw: bytes, invocation: Invocation, events: IO[str]) -> None:
        text = raw.decode("utf-8", errors="replace").rstrip("\r\n")
        if not text.strip():
            return
        events.write(text + "\n")
        events.flush()
        try:
            event = json.loads(text)
        except ValueError:
            event = None
        if not isinstance(event, dict):
            invocation.diagnostics.append(text.strip())
            self.log.write(f"! {text.strip()}")
            return
        if self.settings.on_event is not None:
            self.settings.on_event(event)
        try:
            lines = self.backend.read(event, invocation)
        except Exception as error:  # an odd event must never take the turn down
            lines = [f"! could not interpret a {event.get('type')!r} event: {error!r}"]
        for line in lines:
            self.log.write(line)
        while invocation.checker_calls:
            tool, arguments = invocation.checker_calls.pop(0)
            if self.settings.on_background is not None:
                try:
                    self.settings.on_background(tool, arguments)
                except Exception as error:  # nor may telling the checker
                    self.log.write(f"! could not tell the checker {tool}: {error!r}")
        # The invocation's first session id is authoritative; a change from the
        # previous invocation (a CLI that forks on resume) moves the binding.
        if invocation.session_id is not None and invocation.session_id != self.session_id:
            self.bind(invocation.session_id)
        ceiling = self.settings.usage_ceiling
        if ceiling is not None and event.get("type") == "rate_limit_event" and not invocation.ceiling_hit:
            report = usage_ceiling.latest_report(invocation.rate_limits)
            if usage_ceiling.over(ceiling, report, _clock()):
                invocation.ceiling_hit = True
                self.log.write(f"[{self.label}] usage ceiling: the {usage_ceiling.WINDOW} window is at "
                               f"{_percent(report)}, at or above {ceiling.describe()}; stopping the CLI")
                raise _CeilingReached

    def finish(self, status: int, outcome: str) -> int:
        self.ended_at, self.status, self.outcome = _stamp(), status, outcome
        self.save()
        self.log.write(f"==== {_now()} [{self.label}] turn finished: {outcome}, exit status {status} ====")
        return status

    def abort(self, error: BaseException) -> None:
        """Record a run that an exception cut short (the driver was told to stop, say)."""

        what = _describe(error)
        self.ended_at, self.outcome = _stamp(), f"aborted: {what}"
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            self.status = INTERRUPTED
        self.save()
        self.log.write(f"==== {_now()} [{self.label}] turn aborted: {what} ====")


def run_turn(
    settings: AgentSettings,
    prompt: str,
    files: TurnFiles,
    *,
    cwd: Path,
    package: Path | None = None,
    resume: bool = False,
    note: str = "",
    label: str = "agent",
    env: Mapping[str, str] | None = None,
    follow_up: str | None = None,
) -> int:
    """Drive one agent conversation until it finishes; return an exit status.

    0 on success, :data:`RATE_LIMITED` when the provider's usage limit would
    not reset within ``settings.max_wait`` seconds of total waiting,
    :data:`INTERRUPTED` when a stop was requested, :data:`FAILED` otherwise.
    With ``resume`` and an existing session file the earlier conversation is
    continued and the turn's files are appended to; otherwise the log, the
    events and the session binding start over.  The usage file always keeps the
    records of earlier runs and gains one for this run.  A ``follow_up``
    replaces the resume message: the conversation goes on with a new request
    rather than the instruction to finish an interrupted one.
    """

    cwd = Path(cwd).absolute()
    root = _root(files.log, cwd)
    if stop_requested():
        # Nothing will run, so leave the previous records of this turn untouched.
        log = _Log(files.log, root)
        try:
            log.write(f"==== {_now()} [{label}] not started: a stop was requested, exit status {INTERRUPTED} ====")
        finally:
            log.close()
        return INTERRUPTED
    if _ending.is_set():
        log = _Log(files.log, root)
        try:
            log.write(f"==== {_now()} [{label}] not started: the run's time is up, exit status {OUT_OF_TIME} ====")
        finally:
            log.close()
        return OUT_OF_TIME
    # The conversation to continue (None: a fresh one), and why a requested resume starts afresh.
    resumed: str | None = None
    notice: str | None = None
    if resume and safe_io.is_regular_file(root, files.session):
        binding = _read_json(files.session, root)
        bound = binding if isinstance(binding, dict) else {}
        agent, session_id = bound.get("agent"), bound.get("session_id")
        problem: str | None = None
        if agent != settings.agent:
            owner = agent if isinstance(agent, str) and agent else "an unknown agent"
            problem = f"{files.session.name} belongs to {owner}, not {settings.agent}"
        elif not isinstance(session_id, str) or not session_id:
            problem = f"{files.session.name} names no session"
        elif valid_session_id(session_id):
            if settings.sandbox and settings.checker_role == "judge" and bound.get("home_role") != "judge":
                notice = "! The earlier judge used the shared agent home. Starting a fresh judge in its own home."
            else:
                resumed = session_id
        else:
            # It would go on the CLI's command line, where it could be an option.
            notice = (f"! [{label}] {files.session.name} names a malformed session id {session_id[:80]!r}; "
                      "starting a fresh conversation instead")
        if problem is not None:
            log = _Log(files.log, root)
            try:
                log.write(f"! [{label}] cannot resume: {problem}")
            finally:
                log.close()
            return FAILED
    history = usage_records.load(files.usage, root)
    if resumed is None:
        for path in (files.log, files.events, files.session):
            safe_io.unlink(root, path)
        how, message, totals = _REASON_FRESH, prompt, Totals.empty(settings.agent)
    else:
        if follow_up is not None:
            how, message = _REASON_FOLLOW_UP, follow_up
        else:
            how, message = _REASON_RESUMED, RESUME_MESSAGE + (f"\n\n{note.strip()}" if note.strip() else "")
        totals = usage_records.carried(history, settings.agent, resumed)
    log = _Log(files.log, root)
    try:
        if notice is not None:
            log.write(notice)
        turn = _Turn(
            settings,
            files,
            cwd=cwd,
            package=package,
            label=label,
            env=env,
            log=log,
            totals=totals,
            how=how,
            history=history,
        )
        return _run(turn, prompt, message, how)
    finally:
        log.close()


def _run(turn: _Turn, prompt: str, message: str, reason: str) -> int:
    """Drive the turn, with its record in the usage file from the start to however it ends."""

    turn.save()
    try:
        return _drive(turn, prompt, message, reason)
    except BaseException as error:
        with contextlib.suppress(Exception):  # the exception itself must reach the caller
            turn.abort(error)
        raise


def _drive(turn: _Turn, prompt: str, message: str, reason: str) -> int:
    settings = turn.settings
    label = turn.label
    # Automatic continuations in a row since the last invocation that made progress,
    # and in total.
    retries_used = 0
    continuations = 0
    # Seconds this turn has spent waiting for usage limits to reset, and how
    # many invocations in a row have run into one.
    waited = 0.0
    limit_hits = 0
    # Transient failures in a row, without progress, while the API proxy refused connections.
    proxy_failures = 0
    while True:
        if stop_requested():
            return turn.finish(INTERRUPTED, "stop requested")
        if _ending.is_set():
            return turn.finish(OUT_OF_TIME, "the run's time is up")
        if settings.cancelled is not None and settings.cancelled():
            return turn.finish(FAILED, "the turn was cancelled")
        if settings.usage_ceiling is not None:
            # Over the ceiling still (the last report, its window not reset, inside the hours): wait before
            # starting the CLI, which would otherwise spend a request only to be stopped again.
            pause = _ceiling_pause(turn, waited)
            if pause is not None:
                if pause < 0:
                    return turn.finish(RATE_LIMITED, "usage ceiling: max wait exceeded")
                stopped = _paused_wait(turn, pause, "usage ceiling's pause")
                if stopped is not None:
                    return stopped
                waited += pause
                continue
        number = turn.prior + turn.totals.invocations + 1
        turn.log.write(f"==== {_now()} [{label}] invocation {number} ({reason}), {settings.agent} ====")
        invocation = turn.invoke(message)  # accounted for and recorded, however it ended
        if invocation.ceiling_hit:
            # The next round of the loop waits (`_ceiling_pause`), then continues the session; without one
            # yet, the same message goes again.
            if turn.session_id is not None:
                reason, message = _REASON_CEILING, CEILING_MESSAGE
            continue
        evidence = invocation.evidence()
        crashed = invocation.exit_code in (-signal.SIGKILL, 128 + signal.SIGKILL,
                                           -signal.SIGQUIT, 128 + signal.SIGQUIT)
        outcome = classify(succeeded=invocation.succeeded and not crashed,
                           statuses=invocation.statuses, texts=evidence)
        progress = "after making progress" if invocation.progressed else "without progress"
        turn.log.write(
            f"[{label}] invocation {number} ended: {outcome.value} (exit code {invocation.exit_code}), {progress}"
        )
        code = invocation.exit_code
        if _ending.is_set():
            # Stopped for the run's deadline, not by the operator: no stop request.
            return turn.finish(OUT_OF_TIME, "the run's time is up")
        if settings.cancelled is not None and settings.cancelled():
            return turn.finish(FAILED, "the turn was cancelled")
        operator_signals = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
        if code in {-s for s in operator_signals} | {128 + s for s in operator_signals}:
            stop_all()
        if stop_requested():
            return turn.finish(INTERRUPTED, "stopped")
        if outcome is Outcome.SUCCESS:
            return turn.finish(0, outcome.value)
        if invocation.progressed and retries_used:
            turn.log.write(f"[{label}] progress was made, so the count of retries in a row starts over")
            retries_used = 0
        # With a session to continue, a short nudge suffices; without one the
        # model has seen nothing yet and must get the whole task again.
        session = turn.session_id
        target = f"continue session {session}" if session is not None else "send the task again (no session yet)"

        if outcome is Outcome.RATE_LIMITED:
            limit_hits += 1
            delay = _limit_wait(turn, evidence, waited, limit_hits)
            if delay is None:
                return turn.finish(RATE_LIMITED, outcome.value)
            stopped = _paused_wait(turn, delay, "usage limit")
            if stopped is not None:
                return stopped
            waited += delay
            reason = _REASON_LIMIT
            message = LIMIT_RESET_MESSAGE if session is not None else prompt
            continue
        limit_hits = 0

        if outcome is Outcome.FAILED:
            if not invocation.progressed or session is None:
                why = "no progress was made" if not invocation.progressed else "no session to continue"
                turn.log.write(f"[{label}] unexplained failure and {why}; giving up")
                return turn.finish(FAILED, outcome.value)
            what = "the CLI stopped unexpectedly after making progress; treating it as an interruption"
        elif outcome is Outcome.TRANSIENT:
            what = "transient provider or network error"
            down = None if invocation.progressed else _proxy_down(turn)
            proxy_failures = proxy_failures + 1 if down is not None else 0
            if down is not None and proxy_failures >= PROXY_DOWN_ATTEMPTS:
                turn.log.write(f"[{label}] {what}, {proxy_failures} invocations in a row, and {down}; giving up")
                return turn.finish(FAILED, f"{outcome.value}: {down}")
        else:
            what = "the provider's content filter stopped the reply"
        if continuations >= MAX_CONTINUATIONS:
            turn.log.write(f"[{label}] {what}; {continuations} automatic continuations already; giving up")
            return turn.finish(FAILED, f"{outcome.value}, continuation limit of {MAX_CONTINUATIONS} reached")
        if retries_used >= settings.retries:
            turn.log.write(
                f"[{label}] {what}; the retry budget is used up ({retries_used} of {settings.retries} "
                "retries in a row without progress); giving up"
            )
            return turn.finish(FAILED, f"{outcome.value}, no retries left ({settings.retries} allowed in a row)")
        retries_used += 1
        continuations += 1
        if outcome is Outcome.REFUSED:
            turn.log.write(f"[{label}] {what}; retry {retries_used}/{settings.retries} now: {target}")
            reason = _REASON_REFUSED
            follow_up, first_try = REFUSAL_MESSAGE, f"{prompt}\n\n{REFUSAL_NOTE}"
        else:
            delay = _backoff(retries_used)
            turn.log.write(f"[{label}] {what}; retry {retries_used}/{settings.retries} in {delay:g}s: {target}")
            if _wait(delay):
                return turn.finish(INTERRUPTED, "stopped while waiting to retry")
            reason = _REASON_TRANSIENT if outcome is Outcome.TRANSIENT else _REASON_DIED
            follow_up, first_try = TRANSIENT_MESSAGE, prompt
        message = follow_up if session is not None else first_try


def _paused_wait(turn: _Turn, delay: float, what: str) -> int | None:
    """Wait ``delay`` seconds with the run's clock standing still; the turn's exit status when it was
    stopped meanwhile, else None."""

    # Imported here: run_budget imports this package.
    from inveil import run_budget

    label = turn.label
    before = run_budget.paused()
    with run_budget.clock_paused():
        stopped = _wait(delay)
    end = run_budget.deadline()
    if end is not None:
        turn.log.write(f"[{label}] {what}: run clock paused {(run_budget.paused() - before) / 60:.0f} "
                       f"min; deadline now {time.strftime('%H:%M UTC', time.gmtime(end))}")
    if not stopped:
        return None
    if _ending.is_set() and not stop_requested():
        return turn.finish(OUT_OF_TIME, f"the run's time ran out while waiting for the {what}")
    return turn.finish(INTERRUPTED, f"stopped while waiting for the {what} to {'reset' if what == 'usage limit' else 'end'}")


def _ceiling_pause(turn: _Turn, waited: float) -> float | None:
    """Seconds to wait for the usage ceiling before the next invocation: None when not over it, negative
    when the wait would exceed the turn's max wait. Logs the decision."""

    ceiling, label = turn.settings.usage_ceiling, turn.label
    assert ceiling is not None
    now = _clock()
    report = usage_ceiling.latest_report(turn.totals.rate_limits)
    if not usage_ceiling.over(ceiling, report, now):
        return None
    delay, why = usage_ceiling.wait_seconds(ceiling, report, now, float(RATE_LIMIT_POLL_SECONDS))
    delay += RESET_MARGIN_SECONDS
    budget = f"waited {waited / 60:.0f} of {turn.settings.max_wait / 60:.0f} min so far"
    if waited + delay > turn.settings.max_wait:
        turn.log.write(f"[{label}] usage ceiling ({ceiling.describe()}) reached at {_percent(report)}; waiting "
                       f"{_minutes(delay)} more would exceed the turn's max wait ({budget}); giving up")
        return -1.0
    turn.log.write(f"[{label}] usage ceiling ({ceiling.describe()}) reached at {_percent(report)}; waiting until "
                   f"{_clock_after(delay)} ({_minutes(delay)}), when {why} ({budget})")
    return delay


def _proxy_down(turn: _Turn) -> str | None:
    """Why the API proxy a sandboxed turn's agent goes through refuses connections, or None (also
    unsandboxed, where it is not used)."""

    if not turn.settings.sandbox:
        return None
    try:
        return api_proxy_down(turn.settings.agent, os.environ if turn.env is None else turn.env)
    except SandboxError:  # a malformed setting: the invocation said so itself
        return None


def _limit_wait(turn: _Turn, evidence: list[str], waited: float, hits: int) -> float | None:
    """How long to wait for a usage limit to reset before trying again, or None to give up.

    Logs the decision either way.  ``hits`` counts the invocations in a row that
    ran into a limit: a reset time that has already passed is trusted once (a
    little clock skew), but when the limit is still there afterwards the message
    is stale and the poll interval applies instead.
    """

    settings, label = turn.settings, turn.label
    if settings.max_wait <= 0:
        turn.log.write(f"[{label}] usage limit reached; waiting for it to reset is disabled (max wait 0); giving up")
        return None
    hint = reset_delay(evidence, _clock())
    if hint is None:
        delay, source = float(RATE_LIMIT_POLL_SECONDS), "no reset time stated, will check again"
    elif hint <= 0 and hits > 1:
        delay, source = float(RATE_LIMIT_POLL_SECONDS), "the stated reset time has passed yet the limit remains"
    else:
        delay, source = hint, f"the provider says it resets in {_minutes(hint)}"
    delay += RESET_MARGIN_SECONDS
    budget = f"waited {waited / 60:.0f} of {settings.max_wait / 60:.0f} min so far"
    if waited + delay > settings.max_wait:
        turn.log.write(
            f"[{label}] usage limit reached; {source}; waiting {_minutes(delay)} more would exceed the turn's "
            f"max wait ({budget}); giving up"
        )
        return None
    turn.log.write(
        f"[{label}] usage limit reached; {source}; waiting until {_clock_after(delay)} ({_minutes(delay)}) "
        f"before continuing ({budget})"
    )
    return delay
