"""The abstraction criteria a run is given, and the one a package has recorded."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .review import RecordClient
from .stage_options import StageOptions
from .stages import (
    AbstractionStage,
    CriterionStage,
    Stage,
)


def _given_criterion(stage: Stage, options: StageOptions, targets: list[str], name: str) -> dict[str, Any] | None:
    """The criterion the operator gave the stage for ``name``, if any."""

    if isinstance(stage, AbstractionStage):
        return abstraction_criteria(options, targets).get(name)
    return None


def _criterion_sha(criterion: object) -> str:
    """The sha of an abstraction criterion, given or recorded, its reason aside."""

    from .abstraction_criterion import AbstractionCriterion

    plain = {k: v for k, v in criterion.items() if k != "reason"} if isinstance(criterion, dict) else criterion
    return AbstractionCriterion.from_object(plain).sha


def _active_criterion(stage: CriterionStage, ledger: RecordClient, package: Path) -> dict | None:
    """The stage's current, protected criterion record, or None."""

    return stage.active_criterion(ledger, package)


def abstraction_criteria(options: StageOptions, targets: list[str]) -> dict[str, dict[str, Any]]:
    """The criteria `--abstraction-criterion` gives, by target: one object for
    every target, or one per target. Raises ValueError when it is no valid
    criterion, or names a target the run does not have or misses one it has."""

    from .abstraction_criterion import AbstractionCriterion, problems

    raw = options.abstraction_criterion
    if raw is None:
        return {}
    try:
        given = json.loads(raw)  # read from its file by the parser (`_criterion_text`)
    except ValueError as exc:
        raise ValueError(f"--abstraction-criterion: not a JSON object ({exc})") from exc
    if not isinstance(given, dict):
        raise ValueError("--abstraction-criterion: give a JSON object")
    each = dict.fromkeys(targets, given) if "verdict" in given else given
    if sorted(each) != sorted(targets):
        raise ValueError(f"--abstraction-criterion: give a criterion for each target ({', '.join(targets)}), "
                         f"not for {', '.join(sorted(each)) or 'none'}")
    criteria = {}
    for name, value in each.items():
        try:
            criterion = AbstractionCriterion.from_object(value)
            found = problems(criterion)
            if found:
                raise ValueError("; ".join(found))
        except ValueError as exc:
            raise ValueError(f"--abstraction-criterion ({name}): {exc}") from exc
        reason = value.get("reason")
        criteria[name] = {**criterion.to_object(), "reason": reason.strip() if isinstance(reason, str)
                          and reason.strip() else "given by the operator (--abstraction-criterion)"}
    return criteria


def abstraction_criterion_problem(options: StageOptions, targets: list[str]) -> str | None:
    """Why `--abstraction-criterion` cannot be read. Without one, and without
    a judge to choose one, the abstraction stage runs with no reference: the
    criterion is the judge's reference, never a condition of a check."""

    try:
        abstraction_criteria(options, targets)
    except ValueError as exc:
        return str(exc)
    return None
