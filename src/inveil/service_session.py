"""The run's checker service: one daemon, started by the outermost session."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path

from .review import RecordClient


def _warm_native() -> None:
    """Build what every native checker links before any turn or check
    (`simulation.warm_native`; nothing when it is built), so that no check
    pays for it and a sandboxed or confined one, which cannot build it, finds
    it. Where it cannot be built, checks run interpreted: say so and go on."""

    from .simulation import warm_native

    problem = warm_native()
    if problem is not None:
        print(f"native checks unavailable: {problem.strip()}; checks run interpreted", flush=True)


def _start_checker() -> tuple[RecordClient, Callable[[], None]]:
    """Start a checker daemon; return access to it and how to stop it. Tests replace this."""

    # Imported here: the daemon module pulls in the checker stack.
    from .checker_daemon import CheckerClient, start_daemon

    _warm_native()
    handle = start_daemon(limits=_checker_limits, sandboxed=_checker_sandboxed)
    return RecordClient(Path(handle.socket), CheckerClient(handle.socket)), handle.stop


_checker: RecordClient | None = None


_checker_limits: dict[str, float] | None = None


_checker_sandboxed = False


@contextmanager
def checker_session(limits: dict[str, float] | None = None, *, sandboxed: bool = False) -> Iterator[RecordClient]:
    """This process's checker daemon, started by the outermost session and
    stopped when it ends, however it ends.

    A command that runs several stages can hold a session around all of them.
    ``limits`` caps the walk/BMC minutes an agent's own checks may ask for
    (`start_daemon`). ``sandboxed``: whether every agent turn in the session
    runs in the agent sandbox. If not, the daemon's records read unprotected
    from then on (an inner session's too), and count as evidence to it alone.
    """

    global _checker, _checker_limits, _checker_sandboxed
    if _checker is not None:
        if _checker_sandboxed and not sandboxed:
            _checker.client.unsandboxed()
            _checker_sandboxed = False
        yield _checker
        return
    _checker_limits, _checker_sandboxed = limits, sandboxed
    ledger, stop = _start_checker()
    _checker = ledger
    try:
        yield ledger
    finally:
        _checker = None
        try:
            close = getattr(ledger.client, 'close', None)
            if close is not None:
                close()
        finally:
            stop()
