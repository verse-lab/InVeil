"""The time limit of one check, and how a budgeted refinement check spends it.

A refinement check an agent runs searches for at most ``INVEIL_CHECK_MINUTES``
(``--check-minutes``, default 10); a walk its own minutes (the request's, else
its manifest entry's), up to 60, beyond the check limit, and an ``auto`` check
what its declared walks need. No walk runs longer than `WALK_CEILING_MINUTES` (60), and every walk an agent or
the driver runs stops once its coverage stops growing: no action, and no
(action, observed class) pair, taken for the first time in
`WALK_STALL_MINUTES` (10).
Invariant checks use ``INVEIL_INVARIANT_MINUTES`` (``--invariant-minutes``, default 60).
The daemon sets ``INVEIL_CHECK_MINUTES`` to an individual job's actual limit.
Cold elaboration and native compilation have a separate bounded allowance.
Each process enforces its search budget with its own monotonic deadline.

An ``auto`` check runs the verdict bfs first (a tenth), then every declared
walk sharing the remainder. It stops at a violation, or at a verdict check
that gives no verdict (``incomplete``). BMC is available as an explicit named
check; its legacy low-level session budget helpers remain for compatibility.
Native walks use all available workers. Interpreted, single-worker and walk-less
runs stay sequential (`simulation._sequential_reason`).
"""

from __future__ import annotations

import math
import os
import time
from collections.abc import Mapping, Sequence
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .inference import CheckSpec, RefinementSpec

CHECK_MINUTES_ENV = "INVEIL_CHECK_MINUTES"
# Trusted service deadline for search, after reserving result reporting.
SEARCH_END_ENV = "INVEIL_CHECK_SEARCH_END"
# The same, as the checker service sets it: on the clock its hard wall runs on (`time.monotonic`).
SEARCH_END_MONOTONIC_ENV = "INVEIL_CHECK_SEARCH_END_MONOTONIC"
COMPILE_MINUTES_ENV = "INVEIL_COMPILE_MINUTES"
DEFAULT_COMPILE_MINUTES = 30.0
LEAN_REPORT_SECONDS = 2.0
MIN_SEARCH_SECONDS = 5.0
INVARIANT_MINUTES_ENV = "INVEIL_INVARIANT_MINUTES"
DEFAULT_INVARIANT_MINUTES = 60.0
#: The limit of the reachability survey of a proposed abstraction criterion, which is gone.
#: Nothing reads it: `--criterion-evidence-minutes` is accepted because recorded run commands carry it.
CRITERION_EVIDENCE_MINUTES_ENV = "INVEIL_CRITERION_EVIDENCE_MINUTES"
DEFAULT_CRITERION_EVIDENCE_MINUTES = 4.0
#: Set in the environment of every job the checker service runs: there,
#: ``INVEIL_CHECK_MINUTES`` is that job's own limit, whatever its kind.
JOB_ENV = "INVEIL_CHECKER_JOB"
DEFAULT_CHECK_MINUTES = 10.0
#: Every walk an agent or the driver runs stops (`coverage_stall`) once this
#: many minutes took no action, and no (action, observed class) pair, for the
#: first time (``refinement.coverageStallMs``).
WALK_STALL_MINUTES = 10.0
#: No walk runs longer, whatever its criterion's minutes ask for.
WALK_CEILING_MINUTES = 60.0
#: The default, and the most a caller may ask for, of the time limit of one
#: Lean run that the check limit does not bound: an invariant check. A
#: refinement check runs within the
#: check limit instead; a ``timeout`` given for it only lowers that.
LEAN_RUN_SECONDS = 3600
#: The same for a gate's check of an invariant layer, which reuses nothing: it
#: proves every certificate entry again, each hand proof elaborated again
#: (`CheckerService.check`).
GATE_RUN_SECONDS = 7200
#: A walk run's time limit when the call and the manifest name none.
DEFAULT_WALK_MINUTES = 20.0
#: Identifies one stage turn, for the checker's records.
STAGE_RUN_ENV = "INVEIL_STAGE_RUN"

#: An ``auto`` check's shares of its budget: the verdict bfs check gets a tenth;
#: bmc runs until a fifth is spent (also when it runs beside the walks); the
#: walks share the rest.
BFS_SHARE = 0.10
BMC_UNTIL = 0.20
#: Skip very small auto-schedule shares; compilation has a separate allowance.
MIN_STEP_SECONDS = 120
#: A bmc check that declares no depth is run to this one (the study's bound).
DEFAULT_BMC_DEPTH = 10


def minutes_from_env(name: str, default: float, *, env: Mapping[str, str] | None = None) -> float:
    """The positive number of minutes ``name`` holds in ``env`` (default:
    this process's environment), or ``default`` when it holds none."""

    raw = (os.environ if env is None else env).get(name, "")
    try:
        value = float(raw)
    except ValueError:
        return default
    return value if math.isfinite(value) and value > 0 else default


def compilation_seconds(env: Mapping[str, str] | None = None) -> float:
    """Separate bounded allowance for cold elaboration and native builds."""
    return minutes_from_env(COMPILE_MINUTES_ENV, DEFAULT_COMPILE_MINUTES, env=env) * 60


def search_end() -> float | None:
    """Trusted absolute search deadline (epoch seconds), when a hard wall applies.

    The checker service gives it on the monotonic clock, which is system-wide
    and the one its hard wall runs on (`SEARCH_END_MONOTONIC_ENV`). This is
    that end as the wall clock reads now, so a step of the wall clock since
    the service set it moves nothing: a backward step would otherwise let the
    search run into the wall. `SEARCH_END_ENV`, in epoch seconds, is a caller's
    without the service."""
    for name, offset in ((SEARCH_END_MONOTONIC_ENV, time.time() - time.monotonic()), (SEARCH_END_ENV, 0.)):
        try:
            value = float(os.environ.get(name, ''))
        except ValueError:
            continue
        if math.isfinite(value):
            return value + offset
    return None


def search_deadline_ms() -> int:
    end = search_end()
    return 0 if end is None else max(1, round(end * 1000))


def compilation_end(started: float, allowance: float) -> float:
    """Cold builds and build-lock waits must leave time for search and reporting."""
    end = search_end()
    return min(started + allowance, started + end - time.time() - MIN_SEARCH_SECONDS) if end is not None else started + allowance


def compile_deadline_ms(end: float) -> int:
    """``refinement.compileDeadline`` (ms since the Unix epoch) for a Lean run
    whose compilation allowance ends at ``end`` (`time.monotonic`), where the
    caller's watchdog ends its compilation phase. Lean's own deadline is
    `LEAN_REPORT_SECONDS` earlier, the reserve every Lean deadline keeps for
    reporting. Reaching it, Lean first ends its compilation phase (the search
    signal), which moves the watchdog on to the run's whole time limit, and only
    then stops the build and reports ``native_unavailable``: the reserve only
    has to cover noticing the deadline, not the report."""

    return round((time.time() + (end - time.monotonic()) - LEAN_REPORT_SECONDS) * 1000)


def report_margin(seconds: float) -> float:
    return min(60.0, max(10.0, seconds * .05))


def lean_seconds(seconds: float) -> float:
    """Reserve outer result/cleanup time once; never silently shrink Lean below 80%."""
    from .lean import VeilTimeoutError

    available = seconds - report_margin(seconds)
    if available < .8 * seconds or available < LEAN_REPORT_SECONDS + MIN_SEARCH_SECONDS:
        raise VeilTimeoutError(f"no time left: {seconds:g}s cannot cover reporting and a useful search")
    return available


def no_search_evidence(result: Mapping[str, object]) -> bool:
    """A budget stop before any explored transition is not positive evidence.

    Exhaustive dead-end systems and discovered failures remain valid evidence.
    """
    if result.get("result") not in ("equal_within_budget", "no_violation_found", "budget_exhausted"):
        return False
    safety = result.get("fo_safety")
    if isinstance(safety, dict) and safety.get("violation_count", 0):
        return False
    termination = result.get("termination_reason")
    cut = isinstance(termination, dict) and termination.get("kind") in ("time_limit", "budget_exhausted")
    stopped = result.get("budget_stopped") is True or result.get("result") == "budget_exhausted" or cut
    if not stopped:
        return False
    if result.get("kind") == "refinement_bmc":
        # A bounded check establishes its depths in order: `depth_checked` is the
        # deepest one refuted (0: the initial states), None when none was.
        return result.get("depth_checked") is None
    transitions = result.get("transitions")
    if isinstance(transitions, dict):
        return all(transitions.get(side, 0) == 0 for side in ("concrete", "fo"))
    checked = result.get("transitions_checked")
    if isinstance(checked, dict):
        return not any(checked.values()) and result.get("traces_run", 0) == 0
    return result.get("explored_states", 0) == 0 and result.get("traces_run", 0) == 0


def check_minutes() -> float:
    """The time limit of one check, in minutes (``$INVEIL_CHECK_MINUTES``)."""

    return minutes_from_env(CHECK_MINUTES_ENV, DEFAULT_CHECK_MINUTES)


def non_refinement_minutes(env: Mapping[str, str] | None = None) -> float:
    """Lift, invariant and transfer checks have their own wall-time limit.

    The daemon sets CHECK_MINUTES_ENV to the actual budget of an individual
    job (`JOB_ENV`). Outside a job, the refinement limit must not cap other
    check kinds.
    """
    env = os.environ if env is None else env
    if JOB_ENV in env and CHECK_MINUTES_ENV in env:
        return minutes_from_env(CHECK_MINUTES_ENV, DEFAULT_INVARIANT_MINUTES, env=env)
    return minutes_from_env(INVARIANT_MINUTES_ENV, DEFAULT_INVARIANT_MINUTES, env=env)


def coverage_stall_ms() -> int:
    """``refinement.coverageStallMs`` for every walk an agent or the driver
    runs (`WALK_STALL_MINUTES`)."""

    return round(WALK_STALL_MINUTES * 60_000)


def walk_minutes(minutes: float) -> float:
    """A walk's ``minutes``, as runs give it: at most `WALK_CEILING_MINUTES`."""

    return min(minutes, WALK_CEILING_MINUTES)


class Deadline:
    """The end of one check, on the monotonic clock."""

    def __init__(self, seconds: float) -> None:
        self.seconds = seconds
        self.end = time.monotonic() + seconds
        self.compilation_spent = 0.0

    @classmethod
    def from_env(cls) -> Deadline:
        return cls(check_minutes() * 60)

    def remaining(self) -> float:
        end = search_end()
        remaining = self.end - time.monotonic()
        return max(0.0, min(remaining, end - time.time()) if end is not None else remaining)

    def expired(self) -> bool:
        return self.remaining() <= 0

    def exclude_compilation(self, seconds: float) -> None:
        """Compilation has its own cap; do not debit it from the search clock."""
        self.end += max(0., seconds)
        self.compilation_spent += max(0., seconds)

    def cap(self, seconds: float) -> int:
        """``seconds``, cut to what is left of the check; at least 1."""

        return max(1, round(min(seconds, self.remaining())))


def walk_seconds(requested_minutes: float | None, deadline: Deadline | None = None,
                 timeout: float | None = None) -> tuple[int, float, str | None]:
    """Seconds one walk run may search: the request (default 20 min), cut so
    that search and reporting fit within the check's time limit and within
    ``timeout`` when lower. Compilation uses a separate allowance.

    Returns the seconds, the check's limit in minutes, and a note when the
    request was cut.
    """

    deadline = deadline or Deadline.from_env()
    limit = deadline.seconds / 60
    minutes = DEFAULT_WALK_MINUTES if requested_minutes is None else requested_minutes
    if not math.isfinite(minutes) or minutes <= 0:
        raise ValueError("--minutes must be a positive number")
    seconds = minutes * 60
    left = deadline.remaining()
    run_limit = timeout if timeout is not None and timeout < left else None
    room = lean_seconds(left if run_limit is None else run_limit) - LEAN_REPORT_SECONDS
    note = None
    if seconds > room:
        bound = (f"a check is limited to {limit:g} min" if run_limit is None
                 else f"this run is limited to {run_limit:g} s")
        note = f"{bound}; walking {room / 60:.3g} min instead of {minutes:g} after reporting reserves"
        seconds = room
    return max(1, round(seconds)), limit, note


def verdict_bfs_seconds(env: Mapping[str, str] | None = None) -> float:
    """The verdict bfs's search budget in an auto check at the check limit:
    its share (`BFS_SHARE`) of the session's search budget. The auto schedule
    runs the verdict bfs first, sequentially."""

    return BFS_SHARE * (lean_seconds(minutes_from_env(CHECK_MINUTES_ENV, DEFAULT_CHECK_MINUTES, env=env) * 60)
                        - LEAN_REPORT_SECONDS)


def auto_minutes(minimums: Sequence[float], limit: float) -> float:
    """The default search budget of an auto check whose walks must get at
    least ``minimums`` (their declared minutes, `walk_minutes`): ``limit``,
    the check limit, or more when the walks need it. The walks share what the
    verdict bfs leaves after its `BFS_SHARE` of the budget."""

    return max(limit, sum(minimums) / (1 - BFS_SHARE))


def auto_steps(spec: RefinementSpec) -> list[CheckSpec]:
    """The declared checks an ``auto`` check runs, in order: the verdict check
    (a bfs; or a walk, the fallback for a windowed model too large to search
    within its window), then every other walk check. BMC remains an explicit
    named check."""

    verdict = spec.check(spec.verdict)
    walks = [check for check in spec.checks if check.mode == "walk" and check.name != verdict.name]
    return [verdict, *walks]


def step_seconds(steps: Sequence[CheckSpec], index: int, remaining: float, total: float) -> float:
    """The share of step ``index`` when ``remaining`` of ``total`` seconds is left.

    A step with nothing after it gets all that is left; so do walks when no
    walk follows bmc, and bmc when the package declares no walk.
    """

    later = steps[index + 1:]
    mode = steps[index].mode
    if not later:
        return remaining
    if mode == "bfs":
        return min(remaining, BFS_SHARE * total)
    if mode == "bmc":
        bfs_count = sum(check.mode == "bfs" for check in steps[:index])
        cutoff = min(1.0, BFS_SHARE * (bfs_count + 1))
        return max(0.0, remaining - (1 - cutoff) * total)
    return remaining / (1 + sum(1 for check in later if check.mode == "walk"))
