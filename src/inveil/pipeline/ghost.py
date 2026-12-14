"""The level loop of the ghost refinement pipeline (`inveil.ghost_refinement`).

For level k = 0, 1, … the driver runs two stages, each a new session:
``ghost-model`` (the level's model) and then ``ghost-migrate`` (its
invariant and goals). An abstract level whose certificate is complete and
whose clause mapping agrees with its clause file moves on to level k+1. The
last level (``kind`` ghost, or original at level 0) ends the loop; the run's
gate then delivers it (`Chain.run`: the ghost delivery or the baseline).

A level that does not finish (a model problem the migration agent reports,
a migration that ends short, a model stage whose files do not check, or the
level's time, ``--level-minutes``) goes back to the model stage at the same
level with what happened in ``feedback.md``. After `ATTEMPTS` attempts at one
level the driver falls back to the ``direct`` stage on the run's remaining
time.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path
from typing import Any

from .. import ghost_refinement as ghost
from .. import run_budget, safe_io
from ..agents import INTERRUPTED, OUT_OF_TIME, stop_requested
from ..stages.direct import DirectInferenceStage, require_inductive
from ..stages.ghost import (
    GhostMigrationStage,
    mapping,
    model_problems,
    model_snapshot,
    restore_model,
    seed_clauses,
    write_carry,
)
from ..workspace import Workspace

DEFAULT_LEVEL_MINUTES = 120.0
#: Attempts at one level before the fallback to `direct`.
ATTEMPTS = 3
#: The most a level's reuse of earlier hand proofs may take (one check, then the proofs), in seconds.
REUSE_SECONDS = 1800.0
#: Levels before the driver stops adding one.
MAX_LEVELS = 6


def _feedback(package: Path, k: int, text: str) -> None:
    """What the next model stage at level k reads first: what ended the last attempt."""

    level = package / ghost.level_dir(k)
    problem = level / ghost.MODEL_PROBLEM
    report = problem.read_text(encoding="utf-8") if problem.is_file() else ""
    body = f"# Why the last attempt at level {k} did not finish\n\n{text}\n"
    if report:
        body += f"\n## The migration agent's report ({ghost.MODEL_PROBLEM})\n\n{report}\n"
        safe_io.unlink(package, problem)
    safe_io.write_text(package, level / ghost.FEEDBACK, body)


def restore_line(restored: dict[str, Any]) -> str:
    """`restore_certificate`'s summary in one line: what the level's check proved, what was restored, what
    failed, and the goals still open by action."""

    summary = restored.get("summary") or {}
    opened = summary.get("open_goals") or {}
    line = (f"{summary.get('already_proven', 0)} earlier entries proven by the level's own check, "
            f"{summary.get('restored', 0)} restored, {summary.get('failed', 0)} failed; "
            f"{summary.get('still_open', 0)} goal(s) still open")
    if opened:
        line += " (" + ", ".join(f"{action}: {len(clauses)}" for action, clauses in sorted(opened.items())) + ")"
    return line


def _restorable(package: Path, k: int) -> bool:
    """Whether level k has a level before whose certificate can be restored on it."""
    return k > 0 and all((mapping(package, level) or {}).get("kind") in (ghost.ABSTRACT, ghost.GHOST)
                         for level in (k - 1, k))


def _final_holds(chain: Any, package: Path, kind: str) -> bool:
    if chain.ledger is None:
        return False
    if kind == ghost.GHOST:
        return DirectInferenceStage.publish_ghost(chain.ledger, package) is not None
    try:
        require_inductive(package, ledger=chain.ledger, recheck_minutes=chain.options.recheck_minutes)
    except (OSError, ValueError):
        return False
    return True


def _attempt(chain: Any, package: Path, k: int, attempt: int, minutes: float) -> tuple[int, str | None]:
    """One attempt at level k: its exit code, and why it did not finish (None when it did)."""

    arguments = [*chain.options.flags(resume=False), *chain.options.names]
    mode = f"l{k}-a{attempt}"
    print(f"\n=== inveil ghost: level {k}, attempt {attempt} ===")
    changed: list[str] = []
    with run_budget.narrowed(minutes):
        code = chain.launch("ghost-model", arguments, element=f"level{k}", mode=mode)
        if code in (0, 1, OUT_OF_TIME) and not run_budget.expired():
            problems = model_problems(package, k)
            if problems:
                return 1, "The model stage ended with these problems:\n" + "\n".join(f"- {p}" for p in problems)
            clauses = package / ghost.level_dir(k) / ghost.INVARIANTS
            if (mapping(package, k) or {}).get("kind") != ghost.ORIGINAL and not clauses.exists():
                safe_io.write_text(package, clauses, "")  # The layer's clause file, for the migration to fill.
            write_carry(package, k)
            seed_clauses(package, k)
            if chain.ledger is not None and _restorable(package, k):
                # The level before's certificate, restored as far as it goes before the migration starts.
                left = run_budget.left()
                seconds = min(REUSE_SECONDS, left or REUSE_SECONDS)
                try:
                    restored = chain.ledger.client.call(package, "driver", "restore_certificate", {"level": k},
                                                        timeout=seconds)
                    print(f"level {k}: {restore_line(restored)}")
                except Exception as exc:  # a help, not a step the level needs
                    print(f"level {k}: the earlier certificate was not restored: {exc}", file=sys.stderr)
            snapshot = model_snapshot(package, k)
            code = chain.launch("ghost-migrate", arguments, element=f"level{k}", mode=mode)
            changed = restore_model(package, k, snapshot)
        level_out = run_budget.expired()
    if code == INTERRUPTED or stop_requested():
        return INTERRUPTED, None
    if run_budget.expired():
        return OUT_OF_TIME, None
    if level_out:
        return 1, f"The level's time ({minutes:g} min) ran out."
    if code not in (0, 1):
        return code, None  # A rate limit, a reported tool problem, a disproof: the run's, not the level's.
    if changed:
        # The model is the model stage's to change: what the migration did to it is put back, and its
        # reason, if it gave one, goes to the model stage.
        return 1, (f"The migration changed {', '.join(changed)} of level {k}; the change was put back. A model "
                   f"change goes to the model stage through {ghost.MODEL_PROBLEM}.")
    if (package / ghost.level_dir(k) / ghost.MODEL_PROBLEM).is_file():
        return 1, "The migration agent reported a model problem."
    kind = (mapping(package, k) or {}).get("kind")
    if kind in (ghost.GHOST, ghost.ORIGINAL):
        return (0, None) if _final_holds(chain, package, str(kind)) else (
            1, "The last level's final check does not hold yet.")
    if chain.ledger is None:
        return 1, "No checker service."
    open_items = GhostMigrationStage().level_done(chain.ledger, package)
    return (0, None) if not open_items else (1, "The migration ended with the level not done:\n"
                                             + "\n".join(f"- {p}" for p in open_items))


def run(chain: Any, *, minutes: float | None = None) -> int:
    """The level loop on the run's one target; 0 once its last level holds (the caller delivers it)."""

    minutes = minutes if minutes is not None else getattr(chain.args, "level_minutes", DEFAULT_LEVEL_MINUTES)
    if len(chain.targets) != 1:
        print("--pipeline ghost runs on one target at a time", file=sys.stderr)
        return 2
    [name] = chain.targets
    package = Workspace(chain.targets).work_dir(name) / "inference"
    if DirectInferenceStage.proof_goals(package):
        # The ghost delivery is for safety targets only (`DirectInferenceStage.ghost_available`).
        print(f"{name}: --pipeline ghost is for safety targets; this one has additional proof obligations", file=sys.stderr)
        return 2
    if chain.inert:
        return 0
    k, attempt = 0, 1
    # The level and attempt stay set after the loop: the report session after the run reads the last
    # stage's turn files (`stages.ghost`), which they name.
    while k < MAX_LEVELS:
        os.environ[ghost.LEVEL_ENV], os.environ[ghost.ATTEMPT_ENV] = str(k), str(attempt)
        (package / ghost.level_dir(k)).mkdir(parents=True, exist_ok=True)
        code, why = _attempt(chain, package, k, attempt, minutes)
        if why is None and code != 0:
            return code
        if why is None:
            kind = (mapping(package, k) or {}).get("kind")
            if kind in (ghost.GHOST, ghost.ORIGINAL):
                print(f"{name}: level {k} ({kind}) holds")
                return 0
            print(f"{name}: level {k} done")
            k, attempt = k + 1, 1
            continue
        print(f"{name}: level {k}, attempt {attempt} did not finish: {why.splitlines()[0]}")
        _feedback(package, k, why)
        attempt += 1
        if attempt > ATTEMPTS:
            break
    else:
        print(f"{name}: {MAX_LEVELS} levels and no last level", file=sys.stderr)
    print(f"\n=== inveil direct (fallback from the ghost pipeline at level {k}) ===")
    return int(chain.launch("direct", [*chain.options.flags(resume=False), *chain.options.names],
                            element="direct-fallback"))
