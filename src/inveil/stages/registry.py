"""Runnable inference stages and reserved artifact paths."""

from __future__ import annotations

from pathlib import Path

from .base import Stage
from .chain import ChainStage
from .direct import DirectInferenceStage
from .ghost import GhostMigrationStage, GhostModelStage
from .tlaps import TlapsBackportStage

STAGES: dict[str, Stage] = {
    stage.command: stage for stage in (DirectInferenceStage(), TlapsBackportStage(), GhostModelStage(),
                                     GhostMigrationStage(), ChainStage())
}
STAGE_COMMANDS = tuple(STAGES)


def _reserved_names() -> frozenset[str]:
    """What `RESERVED_NAMES` holds: every file and directory the stages, the
    checker service and the driver write or read in a package by a fixed name."""

    from ..abstract_child import PROOFS_DIR
    from ..abstraction_feedback import CHECKS_DIR
    from ..composition import FILE as DECOMPOSITION
    from ..ghost_protocol import DELIVERY as GHOST_DELIVERY
    from ..ghost_refinement import LEVELS_DIR
    from ..layers import LAYER_RESULTS
    from ..proof_workspace import WORKSPACE_DIR
    from ..tlaps import WORKSPACE as TLAPS_WORKSPACE

    names: set[str] = set()
    for stage in STAGES.values():
        names.update(stage.requires, stage.produces)
        names.add(stage.concern_verdict_path(Path()).name)
    # Historical package readers still check or publish these artifact paths.
    names.update(("lift-feedback.json", DECOMPOSITION, "FirstOrder.lean", "Lift.lean", "lifted-invariants.lean",
                  "lifted-proofs.lean", "lifted-split", "Validate.check.lean", "lift-result.json",
                  "lower-result.json",
                  "Setup.lean", "Abstract.lean", "Refinement.lean", "concrete-invariants.lean",
                  "abstract-invariants.lean", "concrete-invariant-result.json",
                  "abstraction-contracts.json", "abstraction-feedback.json", "abstraction-handoff.md",
                  "abstraction-response.md", "abstraction-review-log.jsonl", "abstraction-review.json",
                  "abstraction-revision-verdict.json", "abstraction.md", "component-inference.md",
                  "critical-actions.json", "critical-actions.md", "lift-criterion.json", "lift-report.md",
                  "lift-response.md", "lift-review-log.jsonl", "lift-review.json", "lift-revision-verdict.json",
                  "lower-report.md", "transfer-report.md", CHECKS_DIR, WORKSPACE_DIR, PROOFS_DIR, TLAPS_WORKSPACE,
                  GHOST_DELIVERY, LAYER_RESULTS["ghost"], LEVELS_DIR))
    return frozenset(name.split("/")[0] for name in names)


#: The names a package's concrete model may not have (its manifest's
#: ``concrete.model``, or a child package's model, `problem.child_model`):
#: with the model under any of them, a stage's own file would overwrite it, or
#: a check would read it as something else. `Concrete.lean` is none of them.
RESERVED_NAMES = _reserved_names()


def model_name_problem(model: str, data: dict | None = None) -> str | None:
    """Why ``model``, a package-relative name, may not be a concrete model's
    file: its first component is one of `RESERVED_NAMES`, or another file
    ``data`` (the package's manifest) names, such as a layer's clause file.
    None when it may."""

    first = Path(model).parts[0] if Path(model).parts else model
    if first in RESERVED_NAMES:
        return (f"the concrete model may not be named {model!r}: {first!r} is a file the stages write or read "
                "in the package; rename the model")
    for section, entry in (data or {}).items():
        if not isinstance(entry, dict):
            continue
        for key, value in entry.items():
            if (section, key) == ("concrete", "model"):
                continue
            named = value if isinstance(value, list) else [value]
            if any(isinstance(item, str) and Path(item) == Path(model) for item in named):
                return (f"the concrete model may not be named {model!r}: the manifest names it as "
                        f"{section}.{key} too; rename the model")
    return None
