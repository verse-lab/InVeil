"""The abstract model as a child target: what the abstraction exports,
and what transfer brings back.

When the abstraction is accepted, the driver creates the child target
``<target>/.inveil/abstracted/``: an ordinary, standalone package whose
concrete model is the abstract model, with no reference to its parent
(`export`). Anything that finds an invariant for a model can run there: the
direct stage, a decomposition, another abstraction.

Before transfer, the driver brings the child's result back (`bring_back`):
the invariant becomes the parent's ``abstract-invariants.lean``, with the
child's manual proofs and, for a split, its decomposition spec: copies, with
no check. The abstract layer is an intermediate product: its invariant was
checked where it was produced (the child's own gate), and the route's verdict
is the concrete layer's check, which reads none of it. Transfer may not change
the copies (`frozen_problem`).

A package without a child (a run directory from before the child existed)
is left as it is: its ``abstract-invariants.lean`` is its own.
"""

from __future__ import annotations

import json
import uuid
from pathlib import Path
from typing import Any

from . import safe_io
from .inference import load_inference_manifest
from .manifest import ManifestError
from .problem import LEGACY_MODEL, child_model, package_model
from .proof_workspace import WORKSPACE_DIR
from .workspace import ABSTRACTED_DIR, child_package, parent_package

#: The parent's copies of the child's result.
#: Where `archive_nested` moves a child's earlier work (the directory name predates the abstract child).
ARCHIVE_DIR = Path(WORKSPACE_DIR) / 'lift-revisions'
#: The revision judge's log, kept in place by `archive_nested`.
REVIEWS_LOG = Path(WORKSPACE_DIR) / 'revision-reviews.jsonl'
#: A child's own files, which `archive_nested` leaves in place.
OWN_FILES = ('Validate.check.lean', 'inference.json')


INVARIANTS = "abstract-invariants.lean"
PROOFS_DIR = "abstract-proofs"
SPEC = "decomposition.json"
#: The child's result, by what ran on it: the layer of its invariant.
RESULT_LAYERS = {"baseline": "baseline", "concrete": "concrete", "components": "concrete"}


def _anchored(package: Path) -> tuple[Path, Path]:
    """`stages.base.anchored` of the parent's package: its target's root holds the child too."""

    from .stages.base import anchored

    return anchored(package)


def child_of(package: Path) -> Path:
    """The package of the abstraction's child target of ``package``."""

    return child_package(package, ABSTRACTED_DIR)


def is_child(package: Path) -> bool:
    """Whether ``package`` is an abstraction's child target, by its path."""

    found = parent_package(package)
    return found is not None and found[1] == ABSTRACTED_DIR


def revision_package(package: Path) -> Path:
    """Where an abstraction revision request of a stage on ``package`` is filed: the package
    itself when it has an abstract model of its own (the request is about that abstraction); else,
    for an abstraction's child target, its parent, whose abstraction made its model."""

    try:
        own = isinstance(json.loads((package / "inference.json").read_text(encoding="utf-8")).get("abstract"), dict)
    except (OSError, ValueError, AttributeError):
        own = False
    found = parent_package(package)
    return found[0] if not own and found is not None and found[1] == ABSTRACTED_DIR else package


def below_abstraction(package: Path) -> bool:
    """Whether the model of ``package`` is an abstract model, or derived from one: an abstraction's
    child target is on the way up from it. A counterexample of such a model is none of the target's."""

    from .workspace import level_of

    return ABSTRACTED_DIR in level_of(package)[1]


def child_manifest(module: str, model: str, existing: dict[str, Any] | None = None) -> dict[str, Any]:
    """The child's manifest as the driver writes it: ``existing`` (what the
    child's stages added, kept on a re-export of the same model) with the
    driver's entries for the abstract model ``module``, in the child's file
    ``model`` (`problem.child_model`)."""

    data = dict(existing or {})
    concrete = {**(data.get("concrete") or {}), "module": module, "model": model,
                "invariants": "concrete-invariants.lean"}
    baseline = {**(data.get("baseline") or {}), "invariants": "baseline-invariants.lean"}
    data.update(schema=1, backend="veil", kind="inference", concrete=concrete, baseline=baseline)
    return data


def export(package: Path) -> Path:
    """Create or update the child target of ``package`` from its abstract
    model, and return the child's package. The same model again leaves the
    child's work as it is; another model (a revised abstraction) archives it
    first: what was found for the old model says nothing about the new one."""

    root, inside = _anchored(package)
    manifest = load_inference_manifest(inside / "inference.json")
    layer = manifest.layer("abstract")
    text = safe_io.read_text(root, inside / layer.model.relative_to(manifest.root))
    child = child_of(inside)
    path = child / "inference.json"
    try:
        existing = json.loads(safe_io.read_text(root, path))
    except (OSError, ValueError):
        existing = {}
    if not isinstance(existing, dict):
        existing = {}
    # The child's model keeps the name it has; a new one takes the parent's model's file name.
    model = child_model(str(manifest.concrete.model.relative_to(manifest.root)), existing)
    try:
        current: str | None = safe_io.read_text(root, child / model)
    except OSError:
        current = None
    fresh = current is None
    if current is not None and current != text:
        archive_nested(child)
        fresh = True
    safe_io.write_text(root, child / model, text)
    safe_io.write_text(root, path, json.dumps(child_manifest(layer.module, model, {} if fresh else existing),
                                              indent=2) + "\n")
    load_inference_manifest(path)
    clauses = child / "baseline-invariants.lean"
    if current is None and not safe_io.is_regular_file(root, clauses) and layer.invariants is not None:
        # A package from before the child existed: its abstract clauses are where the leaf starts.
        try:
            safe_io.write_text(root, clauses, safe_io.read_text(root, inside / layer.invariants.relative_to(
                manifest.root)))
        except OSError:
            pass
    return child


def result_kind(child: Path) -> str:
    """Which result of ``child`` its parent brings back: the split's when the
    child holds a spec of its concrete layer, the baseline layer's when only
    that layer has clauses, else the concrete layer's (the child ran an
    abstraction of its own)."""

    from .composition import spec_layer

    try:
        if spec_layer(safe_io.read_bytes(child, child / SPEC)) == "concrete":
            return "components"
    except (OSError, safe_io.UnsafePath):
        pass
    try:
        manifest = load_inference_manifest(child / "inference.json")
    except ManifestError:
        return "baseline"
    concrete = manifest.concrete.invariants
    return "concrete" if concrete is not None and concrete.is_file() and manifest.abstract is not None else "baseline"


def child_result(package: Path, kind: str | None = None) -> dict[str, str]:
    """The child's result as the parent's copies hold it, each file of the
    parent to its text: the invariant, the manual proofs of the child's layer
    (below `PROOFS_DIR`), and for a split its spec, composing into the parent's
    abstract layer, with the sources it names."""

    root, inside = _anchored(package)
    child = child_of(inside)
    manifest = load_inference_manifest(child / "inference.json")
    kind = kind or result_kind(child)
    layer = manifest.layer(RESULT_LAYERS[kind])

    def read(path: Path | None) -> str:
        if path is None:
            return ""
        try:
            return safe_io.read_text(root, child / path.relative_to(manifest.root))
        except FileNotFoundError:
            return ""

    found = {INVARIANTS: read(layer.invariants)}
    for proof in layer.proofs:
        found[f"{PROOFS_DIR}/{proof.relative_to(manifest.root)}"] = read(proof)
    if kind == "components":
        from .composition import spec_sources

        raw = safe_io.read_bytes(root, child / SPEC)
        found[SPEC] = json.dumps({**json.loads(raw), "layer": "abstract"}, indent=2) + "\n"
        for source in spec_sources(raw):
            found[source] = read(manifest.root / source)
    return found


def bring_back(package: Path, kind: str | None = None) -> list[str]:
    """Write the child's result into ``package`` (`child_result`) and name
    its proofs in the abstract layer of the manifest; the files written."""

    root, inside = _anchored(package)
    found = child_result(package, kind)
    for name, text in found.items():
        try:
            current: str | None = safe_io.read_text(root, inside / name)
        except OSError:
            current = None
        if current != text:
            safe_io.write_text(root, inside / name, text)
    path = inside / "inference.json"
    data = json.loads(safe_io.read_text(root, path))
    proofs = [name for name in found if name.startswith(f"{PROOFS_DIR}/")]
    abstract = dict(data.get("abstract") or {})
    if proofs:
        abstract["proofs"] = proofs
    else:
        abstract.pop("proofs", None)
    if abstract != data.get("abstract"):
        data["abstract"] = abstract
        safe_io.write_text(root, path, json.dumps(data, indent=2) + "\n")
    return list(found)


def frozen_problem(package: Path, kind: str | None = None) -> str | None:
    """Why the parent's copies are refused: the child's model is not the
    parent's abstract model, or a copy differs from the child's result. None
    when they agree, or when the package has no child."""

    root, inside = _anchored(package)
    child = child_of(inside)
    if not safe_io.is_regular_file(root, child / "inference.json"):
        return None
    try:
        manifest = load_inference_manifest(inside / "inference.json")
        model = safe_io.read_text(root, inside / manifest.layer("abstract").model.relative_to(manifest.root))
        if safe_io.read_text(root, child / (package_model(root, child) or LEGACY_MODEL)) != model:
            return ("BLOCKED the child target's model is not this package's abstract model: the abstraction "
                    "changed after the child was created; run `abstract` (or the pipeline) again")
        changed = []
        for name, text in child_result(package, kind).items():
            try:
                held: str | None = safe_io.read_text(root, inside / name)
            except OSError:
                held = None
            if held != text:
                changed.append(name)
    except (OSError, UnicodeError, ValueError) as exc:
        return f"BLOCKED cannot compare the package's copies of the child target's result ({exc})"
    if changed:
        return (f"BLOCKED {', '.join(changed)}: not the child target's result. These copies are frozen in "
                "`transfer`; a change belongs in the child target's pipeline")
    return None


def archive_nested(package: Path) -> Path:
    """Move the nested package's work, all but the lift's own files
    (`OWN_FILES` and its model) and earlier archives, below `ARCHIVE_DIR`:
    the nested pipeline starts again on the patched model. The archive's path."""

    target = package / ARCHIVE_DIR / uuid.uuid4().hex
    target.mkdir(parents=True)
    workspace = package / WORKSPACE_DIR
    own = (*OWN_FILES, Path(package_model(package, package) or LEGACY_MODEL).parts[0])
    for item in sorted(package.iterdir()):
        if item.name in own or item.name == WORKSPACE_DIR:
            continue
        item.rename(target / item.name)
    if workspace.is_dir() and not workspace.is_symlink():
        kept = workspace / 'kept'
        for item in sorted(workspace.iterdir()):
            if item.name in (ARCHIVE_DIR.name, REVIEWS_LOG.name):
                continue
            kept.mkdir(parents=True, exist_ok=True)
            item.rename(kept / item.name)
        if kept.exists():
            kept.rename(target / WORKSPACE_DIR)
    return target

