"""One total time for a run.

`inveil infer-run` takes a total time (`--total-minutes`): from the run's
start it covers every stage and every turn, judges' and checks' time
included, and a stage that finishes early leaves its time to the later ones.
The run's deadline travels to the stages it launches as `DEADLINE_ENV`
(seconds since the epoch); a stage run on its own takes its own
`--total-minutes`.

While time is left, a stage whose final check does not hold continues its
author's session (`stages.Stage.continuation_prompt`). At the deadline a
watchdog (`start`) ends the running turn (`agents.end_turns`): its turn
returns `OUT_OF_TIME`, no turn follows it, and the run ends with an outcome
that names the budget and the stage. The report session a pipeline run
gives its last stage's agent afterwards (`inveil.report_session`) is outside
this time. The bound is the driver's: no agent is trusted to keep it.
Check budgets, revision and judge caps are kept as they are.

Time a turn spends waiting for the provider's usage limit to reset does not
count (`clock_paused`): the deadline moves later by the time waited. The
deadline in `DEADLINE_ENV` stays as set; the pauses are kept in a record in
the private state directory, named after that deadline, which every reader
adds (`deadline`): this process, and the checker daemon, whose requests carry
the deadline as the agent's turn began.
"""

from __future__ import annotations

import json
import os
import sys
import threading
import time
from collections.abc import Iterator, Mapping
from contextlib import contextmanager
from pathlib import Path

from .agents import end_turns, resume_turns
from .state import private_directory, state_dir

#: The run's deadline, in seconds since the epoch, for the stages it launches.
DEADLINE_ENV = "INVEIL_RUN_DEADLINE"
#: The stages the run has still to run after the current one, comma-separated.
AHEAD_ENV = "INVEIL_RUN_AHEAD"
#: The total time of a run that names none. Six hours: about one and a half
#: times the longest whole pipeline run on a target so far (a lifted run, lift
#: and lower included, about 260 minutes), and about twice the longest run
#: without a lift (about 210 minutes, with the refinement proof stage since removed).
DEFAULT_TOTAL_MINUTES = 360.0
#: How often the watchdog looks at the deadline, which a pause moves.
WATCH_SECONDS = 5.0

_lock = threading.Lock()
_watchdog: threading.Thread | None = None
_watched: float | None = None
#: Turns of this process waiting for a usage limit now (`clock_paused`).
_pausing = 0


def _base(env: Mapping[str, str] | None = None) -> float | None:
    raw = (os.environ if env is None else env).get(DEADLINE_ENV)
    try:
        return float(raw) if raw else None
    except ValueError:
        return None


def _record(found: float) -> Path:
    """Where the pauses of the run with deadline ``found`` are kept: in the
    state directory, which no agent can write."""

    return state_dir() / "run-clock" / f"{found:.3f}.json"


def _pauses(found: float) -> tuple[float, float | None]:
    """The paused seconds recorded, and since when the clock stands still (None: it runs)."""

    try:
        record = json.loads(_record(found).read_text())
        since = record.get("since")
        return float(record.get("paused", 0.0)), None if since is None else float(since)
    except (OSError, ValueError, TypeError, AttributeError):
        return 0.0, None


def paused(env: Mapping[str, str] | None = None) -> float:
    """Seconds the run's clock has stood still so far (`clock_paused`); 0 without a deadline."""

    found = _base(env)
    if found is None:
        return 0.0
    total, since = _pauses(found)
    return total + (max(0.0, time.time() - since) if since is not None else 0.0)


def deadline(env: Mapping[str, str] | None = None) -> float | None:
    """The run's deadline (seconds since the epoch) in ``env`` (default: this
    process's environment), moved later by the time paused (`clock_paused`),
    or None when it has none."""

    found = _base(env)
    return None if found is None else found + paused(env)


def _record_pauses(found: float, total: float, since: float | None) -> None:
    path = _record(found)
    private_directory(path.parent)
    temporary = path.with_name(f".{path.name}.{os.getpid()}")
    temporary.write_text(json.dumps({"paused": total, "since": since}))
    os.replace(temporary, path)


@contextmanager
def clock_paused() -> Iterator[None]:
    """Stop the run's clock while the block runs (a turn waits for a usage
    limit to reset): the deadline moves later by the time it takes, for this
    process and the checker daemon alike, and the watchdog does not fire
    meanwhile. Turns that wait at the same time pause it once."""

    global _pausing
    found = _base()
    if found is None:
        yield
        return
    try:
        with _lock:
            _pausing += 1
            if _pausing == 1:
                _record_pauses(found, _pauses(found)[0], time.time())
    except OSError as exc:
        print(f"inveil: the run's clock could not be paused: {exc}", file=sys.stderr, flush=True)
    try:
        yield
    finally:
        try:
            with _lock:
                _pausing -= 1
                if _pausing == 0:
                    _record_pauses(found, paused(), None)
        except OSError as exc:
            print(f"inveil: the run's clock could not be resumed: {exc}", file=sys.stderr, flush=True)


def begin(minutes: float) -> float:
    """Set the run's deadline ``minutes`` from now, unless a run that
    launched this one set it already (`DEADLINE_ENV`); return it."""

    found = deadline()
    if found is None:
        os.environ[DEADLINE_ENV] = f"{time.time() + max(0.0, minutes) * 60:.3f}"
        found = deadline()
        assert found is not None
    return found


def left(env: Mapping[str, str] | None = None) -> float | None:
    """Seconds left in the run, at least 0; None without a deadline (in ``env``, as `deadline`)."""

    found = deadline(env)
    return None if found is None else max(0.0, found - time.time())


def expired() -> bool:
    rest = left()
    return rest is not None and rest <= 0


def describe(seconds: float | None) -> str:
    """``seconds`` left, as "3 h 20 min (until 14:05 UTC)"."""

    if seconds is None:
        return "no total time is set"
    minutes = int(seconds // 60)
    until = time.strftime("%H:%M UTC", time.gmtime(time.time() + seconds))
    hours, rest = divmod(minutes, 60)
    return f"{f'{hours} h ' if hours else ''}{rest} min (until {until})"


def ahead() -> list[str]:
    """The stages the run has still to run after the current one."""

    return [name for name in os.environ.get(AHEAD_ENV, "").split(",") if name]


def start() -> None:
    """Watch the run's deadline: at it, end every running turn
    (`agents.end_turns`). Once per deadline: the stages a run launches share
    its watchdog."""

    global _watchdog, _watched
    found = _base()
    with _lock:
        if found is None or (_watchdog is not None and _watchdog.is_alive() and _watched == found):
            return
        _watched = found

        def watch() -> None:
            # The deadline is read each time: a pause (`clock_paused`) moves it.
            while _watched == found:
                current = deadline()
                if current is None:
                    return
                rest = current - time.time()
                if rest <= 0:
                    end_turns()
                    return
                time.sleep(min(rest, WATCH_SECONDS))

        _watchdog = threading.Thread(target=watch, name="run-deadline", daemon=True)
        _watchdog.start()


@contextmanager
def scope(minutes: float | None) -> Iterator[float]:
    """The run's deadline while the block runs: the one a launching run set,
    or ``minutes`` (`DEFAULT_TOTAL_MINUTES` when None) from now; watched
    (`start`). A deadline set here is dropped, and turns may start again,
    when the block ends, and so is the record of its pauses."""

    global _watched
    own = deadline() is None
    found = begin(DEFAULT_TOTAL_MINUTES if minutes is None else minutes)
    start()
    try:
        yield found
    finally:
        if own:
            if (base := _base()) is not None:
                _record(base).unlink(missing_ok=True)
            os.environ.pop(DEADLINE_ENV, None)
            with _lock:
                _watched = None
            resume_turns()


@contextmanager
def narrowed(minutes: float) -> Iterator[bool]:
    """A deadline ``minutes`` from now while the block runs, when it is sooner than the run's: a part of
    the run with a budget of its own (a level of the ghost refinement pipeline). Yields whether it is
    sooner. Afterwards the run's deadline is back, and turns may start again unless it has passed too.
    The usage-limit pauses inside the block move only its own deadline."""

    global _watched
    outer = os.environ.get(DEADLINE_ENV)
    current = deadline()
    own = time.time() + max(0.0, minutes) * 60
    if current is not None and current <= own:
        yield False
        return
    os.environ[DEADLINE_ENV] = f"{own:.3f}"
    start()
    try:
        yield True
    finally:
        if (base := _base()) is not None:
            _record(base).unlink(missing_ok=True)
        if outer is None:
            os.environ.pop(DEADLINE_ENV, None)
        else:
            os.environ[DEADLINE_ENV] = outer
        with _lock:
            _watched = None
        resume_turns()
        start()
