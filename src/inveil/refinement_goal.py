"""A benchmark's fixed forward simulation, over finite and symbolic systems."""

from __future__ import annotations

import os
import tempfile
from pathlib import Path

from . import problem
from .inference import InferenceManifest, RefinementGoal, write_ported
from .lean_policy import header_imports, splice_marker
from .manifest import ManifestError
from .simulation import NATIVE_ENV, execution_mode, run_refinement_check
from .validation import generated_profile

PROOFS_FILE = "refinement-proofs.json"


def proof_model(concrete: str, module: str, goal: RefinementGoal, abstract: str, projection: str) -> str:
    """Keep the concrete splice markers for the audited baseline clause environment."""
    for marker in ("-- INVEIL_INVARIANTS", "-- INVEIL_CHECK"):
        abstract = splice_marker(abstract, marker, "", str(goal.abstract_model)) or abstract
    imports = ["import VeilRefinement.Goal"]
    bodies = []
    for text in (abstract, concrete, projection):
        header, body = header_imports(text)
        imports.extend(header)
        bodies.append(body)
    return "\n".join([*dict.fromkeys(imports), *bodies,
                      f"#refinement_goal {goal.name} : {module} => {goal.abstract_module}", ""])


def validate(manifest: InferenceManifest, timeout: int, keep_source: Path | None = None) -> dict:
    goal = manifest.refinement_goal
    assert goal is not None
    model, profile, setup = manifest.validation_target()
    with tempfile.TemporaryDirectory(prefix="inveil-refinement-goal-") as directory:
        stage = Path(directory)
        if manifest.concrete.finite:
            concrete = write_ported(manifest, stage / "Finite.lean")
        else:
            concrete = problem.resolve(manifest.root, model)
        abstract = problem.resolve(manifest.root, goal.abstract_model)
        projection = problem.resolve(manifest.root, goal.map)
        instance = generated_profile(problem.read_bytes(manifest.root, profile).decode())
        if instance is None:
            raise ManifestError("refinement validation needs a #model_check profile with sorts and theory")
        sorts, theory = instance
        criterion = stage / "Criterion.lean"
        # Exact extraction can use the finite profile’s checked ConfiguredAssumptions.
        criterion.write_text("import VeilRefinement.Criterion\nset_option refinement.requireExact true in\n"
                             f"open {manifest.concrete.module} in\n"
                             f"#refinement_criterion Validation : {manifest.concrete.module} => "
                             f"{goal.abstract_module} {sorts} {theory} using {goal.name}\n", encoding="utf-8")
        execution = manifest.validation.refinement_execution if manifest.validation else None
        if execution is None:
            execution = execution_mode() if NATIVE_ENV in os.environ else "interpreted"
        result = run_refinement_check(criterion, models=[concrete, abstract, projection], name="Validation",
                                      setup=problem.resolve(manifest.root, setup) if setup else None,
                                      timeout=timeout, keep_source=keep_source, execution=execution)
    reason = result.result.get("termination_reason") or {}
    if not result.holds or reason.get("kind") != "explored_all_reachable_states":
        raise ManifestError(f"finite refinement check failed: {result.result}\n{result.stderr}")
    return result.result
