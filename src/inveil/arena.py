"""Separate head-to-head packages: one package per arm, not one shared package.

Directory separation prevents accidental artifact handoff. The agent sandbox
(`inveil.agents.sandbox`) is what stops an agent from reading its sibling
or an earlier run: each agent reads only its own arm's directory, and starts
from an empty CLI home, so earlier session transcripts are absent.

So an *arena* gives each arm its own package directory:

    <arena>/
      arena.json                                    which package belongs to which arm
      abstraction/.inveil/inference/        model, profile, manifest
      baseline/.inveil/inference/           model, profile, manifest

The model keeps the name the protocol's manifest gives it (``concrete.model``).

Each arm's directory is a complete phase workspace, so an arm runs with its own
directory as the working directory and the phase commands find their package
where they expect it.

Both start from the same concrete model and the same validation profile, and
nothing else. The abstraction arm writes its abstract model, projection and
clause files into its own directory; the baseline writes `baseline-invariants.lean`
into its own. Neither directory contains the other's work.

Evaluation reads both afterwards and compares them, charging each arm the
checks recorded in its own package's run ledger.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .manifest import ManifestError, relative_file
from .problem import LEGACY_MODEL, model_name
from .workspace import LIFTED_DIR

ARENA_NAME = "arena.json"
ABSTRACTION_DIR = "abstraction"
BASELINE_DIR = "baseline"

#: Where a stage expects its package, relative to the working directory.
PACKAGE_SUBPATH = Path(".inveil") / "inference"


def _shared_inputs(model: str) -> tuple[str, ...]:
    """Files copied into both arms: the concrete model ``model``, by the name
    the protocol's manifest gives it, the profile, and the executable setup
    when there is one. Everything else a package needs is produced by the arm
    that owns it."""

    return (model, "Validate.check.lean", "Setup.lean")


def _pinned_paths(model: str) -> dict[tuple[str, str], str]:
    """Where each shared input must stay named in an arm's manifest: evaluation
    checks the model the manifest names, and only these files are digested."""

    return {("concrete", "model"): model, ("validation", "profile"): "Validate.check.lean"}


def problem_statement(manifest: object) -> dict[str, Any]:
    """The parts of a manifest that say which problem an arm solves: the
    concrete model and its module, the validation profile, and the upstream
    TLAPS-Bench task. An arm may add its own sections and clause files; it
    may not change these."""

    data = manifest if isinstance(manifest, dict) else {}
    concrete = data.get("concrete")
    if not isinstance(concrete, dict):
        concrete = {}
    return {
        "concrete": {key: concrete.get(key) for key in ("model", "module")},
        "validation": data.get("validation"),
        "upstream": data.get("upstream"),
    }


@dataclass(frozen=True)
class Arena:
    """A protocol set up for an isolated two-arm comparison."""

    root: Path
    protocol: str
    abstraction: Path  # manifest path
    baseline: Path  # manifest path
    #: Digests of the shared inputs as laid out, so a later check can tell
    #: whether either arm changed the problem it was given.
    inputs: dict[str, str] = field(default_factory=dict)
    #: The `problem_statement` of the arms' manifests as laid out; empty for
    #: an arena laid out before it was recorded.
    problem: dict[str, Any] = field(default_factory=dict)

    @property
    def model(self) -> str:
        """The concrete model's file in each arm: the one the recorded problem
        names (`LEGACY_MODEL` for an arena laid out before it was recorded,
        when every arm's model had that name)."""

        concrete = self.problem.get("concrete")
        value = concrete.get("model") if isinstance(concrete, dict) else None
        return os.path.normpath(value) if isinstance(value, str) and value.strip() else LEGACY_MODEL

    def to_object(self) -> dict[str, Any]:
        return {
            "schema": 1,
            "kind": "arena",
            "protocol": self.protocol,
            "abstraction": str(self.abstraction.relative_to(self.root)),
            "baseline": str(self.baseline.relative_to(self.root)),
            "inputs": dict(sorted(self.inputs.items())),
            **({"problem": self.problem} if self.problem else {}),
        }


def load_arena(path: Path) -> Arena:
    """Load an ``arena.json``, accepting either the file or its directory."""

    candidate = path.expanduser().resolve()
    if candidate.is_dir():
        candidate = candidate / ARENA_NAME
    try:
        raw = json.loads(candidate.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise ManifestError(f"cannot read arena {candidate}: {exc}") from exc
    if not isinstance(raw, dict) or raw.get("kind") != "arena" or raw.get("schema") != 1:
        raise ManifestError(f"{candidate} is not a schema-1 arena descriptor")
    root = candidate.parent
    protocol = raw.get("protocol")
    if not isinstance(protocol, str) or not protocol.strip():
        raise ManifestError("arena.protocol must be a non-empty string")

    def _side(key: str) -> Path:
        value = raw.get(key)
        if not isinstance(value, str) or not value.strip():
            raise ManifestError(f"arena.{key} must be a non-empty relative path")
        resolved = (root / value).resolve()
        try:
            resolved.relative_to(root)
        except ValueError as exc:
            raise ManifestError(f"arena.{key} escapes the arena directory") from exc
        if not resolved.is_file():
            raise ManifestError(f"arena.{key} does not exist: {resolved}")
        return resolved

    inputs = raw.get("inputs")
    problem = raw.get("problem")
    return Arena(
        root=root,
        protocol=protocol.strip(),
        abstraction=_side("abstraction"),
        baseline=_side("baseline"),
        inputs={str(k): str(v) for k, v in inputs.items()} if isinstance(inputs, dict) else {},
        problem=problem if isinstance(problem, dict) else {},
    )


def _arm_manifest(source: dict[str, Any], *, arm: str) -> dict[str, Any]:
    """The manifest one arm gets: the shared inputs, and only its own clause file."""

    manifest: dict[str, Any] = {
        "schema": 1,
        "backend": "veil",
        "kind": "inference",
        "concrete": dict(source["concrete"]),
    }
    if "validation" in source:
        manifest["validation"] = dict(source["validation"])
    if "upstream" in source:
        # Provenance for the optional TLAPS back-translation; it names no file
        # in the package, so neither arm learns anything from it.
        manifest["upstream"] = dict(source["upstream"])
    if arm == BASELINE_DIR:
        # The baseline arm is checked as the `baseline` layer, which splices the
        # concrete model with its own clauses. It never gets a `concrete`
        # clause file to read or to write.
        manifest["concrete"] = dict(source["concrete"])
        manifest["concrete"].pop("invariants", None)
        manifest["baseline"] = {"invariants": "baseline-invariants.lean"}
    else:
        manifest["concrete"]["invariants"] = "concrete-invariants.lean"
    return manifest


def init_arena(protocol_dir: Path, destination: Path, *, force: bool = False) -> Arena:
    """Lay out an isolated arena for one benchmark protocol.

    Refuses to overwrite a populated destination unless ``force``: an arena that
    already holds a run's output must not be silently reset, because the run
    ledgers and usage records in it are the measurement.
    """

    source_dir = protocol_dir.expanduser().resolve()
    manifest_path = source_dir / "inference.json"
    if not manifest_path.is_file():
        raise ManifestError(f"not a benchmark protocol (no inference.json): {source_dir}")
    try:
        source = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise ManifestError(f"cannot read {manifest_path}: {exc}") from exc
    if not isinstance(source, dict) or "concrete" not in source:
        raise ManifestError(f"{manifest_path} declares no concrete model")
    if "validation" not in source:
        raise ManifestError(
            f"{source_dir.name} has no validation profile; a protocol must be shown "
            "correct before it is worth running a comparison on"
        )
    # Only the shared inputs are copied, under these names; a manifest naming
    # other files would yield arms whose manifest points at nothing. The model
    # is copied under the name the manifest gives it.
    declared_model = source["concrete"].get("model")
    model = model_name(source)
    if not isinstance(declared_model, str) or os.path.normpath(declared_model) != model:
        raise ManifestError(f"{source_dir.name}: an arena needs a concrete model inside the package (the manifest "
                            f"names {declared_model!r})")
    setup_name = source["concrete"].get("setup")
    support_name = "Support.lean" if setup_name == "Support.lean" else "Setup.lean"
    declared = {model: model, "Validate.check.lean": source["validation"].get("profile")}
    if setup_name:
        declared[support_name] = setup_name
    for name, value in declared.items():
        if value != name or not (source_dir / name).is_file():
            raise ManifestError(
                f"{source_dir.name}: an arena needs `{name}` (the manifest names {value!r}); "
                "split a TLAPS-Bench group into targets first (scripts/benchmark/split_safety_targets.py)"
            )
    sources = {name: source_dir / name for name in _shared_inputs(model)}
    sources["Setup.lean"] = relative_file(source_dir, support_name, "concrete.setup")

    dest = destination.expanduser().resolve()
    if dest.exists() and any(dest.iterdir()) and not force:
        raise ManifestError(f"destination is not empty: {dest} (pass force to overwrite)")

    for arm in (ABSTRACTION_DIR, BASELINE_DIR):
        workspace = dest / arm
        if workspace.exists():
            shutil.rmtree(workspace)
        arm_dir = workspace / PACKAGE_SUBPATH
        arm_dir.mkdir(parents=True)
        for name, shared in sources.items():
            if shared.is_file():
                (arm_dir / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(shared, arm_dir / name)
        manifest = _arm_manifest(source, arm=arm)
        if setup_name:
            manifest["concrete"]["setup"] = "Setup.lean"
        (arm_dir / "inference.json").write_text(
            json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
        )
        # No clause file is laid down. The manifest names where the arm's
        # clauses go; an absent file already reads as "none proposed yet"
        # (`ModelLayer.invariant_text`). Pre-creating an empty one would make
        # the next stage's `requires` gate pass on a stage that never ran.

    arena = Arena(
        root=dest,
        protocol=source_dir.name,
        abstraction=dest / ABSTRACTION_DIR / PACKAGE_SUBPATH / "inference.json",
        baseline=dest / BASELINE_DIR / PACKAGE_SUBPATH / "inference.json",
        inputs={
            name: digest(shared) for name, shared in sources.items() if shared.is_file()
        },
        problem=problem_statement(source),
    )
    (dest / ARENA_NAME).write_text(
        json.dumps(arena.to_object(), indent=2) + "\n", encoding="utf-8"
    )
    return arena


def digest(path: Path) -> str:
    """Content hash of one file, or ``"missing"``."""

    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError:
        return "missing"


def model_drift(arena: Arena) -> tuple[str, ...]:
    """Ways in which the two arms are no longer solving the same problem.

    Both arms get a copy of the concrete model in a directory their agents can
    write. No agent may change it: the checker reads the driver's record of
    the model, its profile and their manifest sections (`inveil.problem`),
    and a turn that changed the copy fails and is put back
    (`Stage.problem_diverged`). This is the backstop for what
    the driver did not see, such as a stage run outside it or an edit made
    between runs: an arm that weakened a `safety` clause, or removed an action,
    would report an inductive invariant for a problem the other arm was never
    asked to solve.

    The clause files cannot cause this — they are spliced at the invariant
    marker and can only add `invariant` declarations — so the check is on the
    shared input files.

    Two comparisons, of different strength. The arms are always compared against
    *each other*, which needs nothing recorded and catches any divergence
    between them. When the arena also recorded the benchmark's digests at
    layout, each arm is compared against those too, which additionally catches
    both arms having been changed the same way.
    """

    findings: list[str] = []
    sides = (
        (ABSTRACTION_DIR, arena.abstraction.parent),
        (BASELINE_DIR, arena.baseline.parent),
    )
    # The manifest decides which model evaluation checks: an arm that pointed
    # `concrete.model` at a file of its own would be checked on that file.
    findings.extend(_manifest_drift(arena))
    names = sorted(set(arena.inputs) | set(_shared_inputs(arena.model)))
    for name in names:
        for label, package in sides:
            if (package / name).is_symlink():
                findings.append(f"{label}/{name} is a symlink")
        seen = {label: digest(package / name) for label, package in sides}
        present = [d for d in seen.values() if d != "missing"]
        if not present:
            continue
        if seen[ABSTRACTION_DIR] != seen[BASELINE_DIR]:
            findings.append(f"{name} differs between the two arms")
        expected = arena.inputs.get(name)
        if expected is not None:
            for label, actual in seen.items():
                if actual != expected:
                    findings.append(f"{label}/{name} differs from the benchmark source")
    return tuple(dict.fromkeys(findings))


def _manifest_drift(arena: Arena) -> list[str]:
    """Ways in which the arms' manifests no longer state the problem laid out."""

    findings: list[str] = []
    statements: dict[str, dict[str, Any] | None] = {}
    for label, manifest in ((ABSTRACTION_DIR, arena.abstraction), (BASELINE_DIR, arena.baseline)):
        # `load_arena` resolves the manifest's path; through a symlink it lands elsewhere.
        if manifest != arena.root / label / PACKAGE_SUBPATH / "inference.json":
            findings.append(f"{label}/inference.json is not where the arena laid it out")
        try:
            raw = json.loads(manifest.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, json.JSONDecodeError):
            findings.append(f"{label}/inference.json is unreadable")
            statements[label] = None
            continue
        statement = problem_statement(raw)
        statements[label] = statement
        for (section, key), name in _pinned_paths(arena.model).items():
            value = (statement.get(section) or {}).get(key) if isinstance(statement.get(section), dict) else None
            if not isinstance(value, str) or os.path.normpath(value) != name:
                findings.append(f"{label}/inference.json names {section}.{key} {value!r}, not {name!r}")
        if arena.problem and statement != arena.problem:
            findings.append(f"{label}/inference.json changed the problem it was laid out with")
    if None not in statements.values() and statements[ABSTRACTION_DIR] != statements[BASELINE_DIR]:
        findings.append("inference.json states different problems in the two arms")
    return findings


def drift_is_verifiable(arena: Arena) -> bool:
    """Whether the arena recorded the digests needed for the stronger check.

    Arenas laid out before digests were recorded can still be compared arm to
    arm; they just cannot detect both arms drifting together.
    """

    return bool(arena.inputs)


def leakage(arena: Arena) -> tuple[str, ...]:
    """Files in one arm's directory that belong to the other arm.

    Cheap after-the-fact evidence that the isolation held. An empty result does
    not prove the arms never communicated — only that neither left the other's
    artifacts lying in its own package.
    """

    abstraction_only = {
        "Abstract.lean",
        "Refinement.lean",
        "abstract-invariants.lean",
        "concrete-invariants.lean",
        "abstraction.md",
        "refinement-result.json",
        "inference-log.md",
        "transfer-report.md",
        # The first-order lift (`inveil.lift`).
        "FirstOrder.lean",
        "Lift.lean",
        "lifted-invariants.lean",
        "lift-report.md",
        "lower-report.md",
    }
    baseline_only = {"baseline-invariants.lean", "baseline-log.md", "baseline-result.json"}
    found: list[str] = []
    for name in sorted(baseline_only):
        if (arena.abstraction.parent / name).exists():
            found.append(f"{ABSTRACTION_DIR}/{name}")
    for name in sorted(abstraction_only):
        if (arena.baseline.parent / name).exists():
            found.append(f"{BASELINE_DIR}/{name}")
    # The lift's nested target sits beside the package, in the arm's output directory.
    if (arena.baseline.parent.parent / LIFTED_DIR).exists():
        found.append(f"{BASELINE_DIR}/{PACKAGE_SUBPATH.parent / LIFTED_DIR}")
    return tuple(found)
