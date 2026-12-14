"""Evidence-bound abstraction revision requests and preserved revision history."""
from __future__ import annotations

import json
import os
import stat
import time
import uuid
from pathlib import Path

from . import safe_io
from .proof_workspace import WORKSPACE_DIR, obligation_id, write_json

#: Where the refinement's per-check sources live, beside the shared ``Refinement.lean``.
CHECKS_DIR = 'Refinement'
#: Where revisions are archived, below the package.
REVISIONS_DIR = Path(WORKSPACE_DIR) / 'revisions'


def _check_sources(package: Path, *, links: bool = False) -> list[Path]:
    """The per-check sources under ``Refinement/``, declared or not.

    Regular files only, and no directory reached through a symlink: the
    agent can plant a ``.lean`` link to any file. ``links`` also lists the
    symlinks themselves, for removing them.
    """
    folder = package / CHECKS_DIR
    if folder.is_symlink() or not folder.is_dir():
        return []
    found: list[Path] = []
    for directory, _, names in os.walk(folder, followlinks=False):
        for name in names:
            path = Path(directory) / name
            if path.suffix != '.lean':
                continue
            mode = os.lstat(path).st_mode
            if stat.S_ISREG(mode) or (links and stat.S_ISLNK(mode)):
                found.append(path)
    return sorted(found)


def _copy(root: Path, source: Path, package: Path, target: Path) -> None:
    """Copy ``source`` (below ``root``) to ``target`` (below ``package``)
    without following a symlink at either end; skip a source that is one."""
    try:
        data = safe_io.read_bytes(root, source)
    except (FileNotFoundError, safe_io.UnsafePath):
        return
    safe_io.write_bytes(package, target, data)


def _copy_artifacts(package: Path, archive: Path) -> None:
    # Imported lazily: `stages` imports this module.
    from .historical_inference import ABSTRACTION_COMMANDS, turn_stems
    for artifact in sorted(package.iterdir()):
        if artifact.suffix in ('.json', '.md', '.lean', '.jsonl') and not artifact.is_symlink():
            _copy(package, artifact, package, archive / artifact.name)
    for artifact in _check_sources(package):
        _copy(package, artifact, package, archive / artifact.relative_to(package))
    # The turn records of every stage of the route, and of their judges.
    for stem in turn_stems(ABSTRACTION_COMMANDS):
        for suffix in ('.log', '.events.jsonl', '.usage.json'):
            _copy(package.parent, package.parent / (stem + suffix), package, archive / (stem + suffix))


def validate_contracts(path: Path) -> dict:
    data = json.loads(path.read_text())
    if data.get('schema') != 1 or not isinstance(data.get('components'), list):
        raise ValueError('contracts require schema=1 and components array')
    for component in data['components']:
        for field in ('name', 'motivation', 'hidden_internals', 'environment_assumptions',
                      'guarantees', 'phase_boundaries', 'guarantee_representations',
                      'concrete_support', 'refinement_lessons'):
            value = component.get(field)
            if field in ('name', 'motivation'):
                valid = isinstance(value, str) and bool(value.strip())
            else:
                valid = isinstance(value, list) and all(isinstance(v, str) for v in value)
            if not valid:
                raise ValueError(f'component.{field} is missing or invalid')
    if not data['components']:
        raise ValueError('explain at least one abstraction boundary in components')
    return data


#: Layers of the abstraction route; only their evidence can ask for a redesign.
REVISION_LAYERS = ('concrete', 'abstract')


#: The requesting stages' own work files: what their agents edit while the
#: abstraction stays as it is. Every other input is the abstraction's.
WORK_FILES = ('abstract-invariants.lean', 'concrete-invariants.lean')
#: Requests a judge may decline per requesting stage and abstraction; then the request tool refuses.
DECLINE_CAP = 2
#: Requests on which the judge may give no verdict per requesting stage and abstraction; then the tool refuses.
FAILED_REVIEW_CAP = 2
#: Where each review of a request is logged, below the package, for the agents and judges to read.
REVIEWS_LOG = Path(WORKSPACE_DIR) / 'revision-reviews.jsonl'


def _work_file(name: str) -> bool:
    # Attached manual proofs live in the proof workspace, beside the agent's other work.
    return name in WORK_FILES or Path(name).parts[:1] == (WORKSPACE_DIR,)


def changed_inputs(then: object, now: dict[str, str | None]) -> dict[str, list[str]]:
    """The inputs whose hashes differ between ``then`` and ``now`` (`fingerprint`s),
    the abstraction's apart from the requesting stage's own work files."""

    before = then if isinstance(then, dict) else {}
    names = sorted(set(before) | set(now))
    changed = [name for name in names if before.get(name) != now.get(name)]
    return {'abstraction': [n for n in changed if not _work_file(n)],
            'work': [n for n in changed if _work_file(n)]}


def abstraction_fingerprint(package: Path) -> dict[str, str | None]:
    """The hashes of what a revision depends on: every input but the work
    files, with the manifest's lists of attached proofs left out."""
    # Imported lazily to avoid a cycle with the MCP service.
    from .checker_server import fingerprint, inputs
    captured = inputs(package)
    data = json.loads(captured['inference.json'] or b'{}')
    for section in data.values():
        if isinstance(section, dict):
            section.pop('proofs', None)
    captured['inference.json'] = json.dumps(data, sort_keys=True).encode()
    return {name: digest for name, digest in fingerprint(captured).items() if not _work_file(name)}


def revision_request(package: Path, *, layer: str, input_hashes: object, result: dict,
                     evidence_file: Path, diagnosis: str, proposed_change: str,
                     goals: list[str], job_id: str | None = None, evidence_package: Path | None = None) -> dict:
    """A request for the abstraction to be redesigned, bound to unresolved
    checker evidence; not yet filed.

    ``package`` is the abstraction's. A stage on its child target (the abstract
    model as a target of its own) cites a check of the child,
    ``evidence_package``: its layers are the abstract model's.

    ``goals`` name obligations of ``result`` that are still open, each by its
    obligation ID or as ``ACTION/CLAUSE``. The evidence must come from this
    route's own layers. Whether the request is warranted is a judge's call:
    the inputs may have changed since the check (``input_hashes``, kept for
    the judge to compare), so nothing here refuses it for that.
    """
    # Imported lazily to avoid a cycle with the MCP service.
    from .inference import load_inference_manifest
    if load_inference_manifest(package / 'inference.json').abstract is None:
        raise ValueError('there is no abstract model to revise')
    if evidence_package is not None:
        layer = 'abstract'
    if layer not in REVISION_LAYERS:
        raise ValueError('baseline evidence cannot request an abstraction revision')
    if not diagnosis.strip() or not proposed_change.strip() or not goals:
        raise ValueError('provide diagnosis, proposed change and supporting goal IDs')
    obligations = [o for o in result.get('obligations', []) if isinstance(o, dict)]
    chosen: dict[str, dict] = {}
    for goal in dict.fromkeys(goals):
        matches = [o for o in obligations
                   if obligation_id(o) == goal or f"{o.get('group')}/{o.get('clause')}" == goal]
        if not matches:
            raise ValueError(f'unknown supporting goal {goal!r}')
        chosen.update((obligation_id(o), o) for o in matches)
    if any(o.get('status') == 'proven' for o in chosen.values()):
        raise ValueError('supporting goals must be unresolved')
    return {'schema': 1, 'status': 'under_review', 'id': uuid.uuid4().hex, 'job_id': job_id, 'layer': layer,
            'input_hashes': input_hashes, 'diagnosis': diagnosis,
            'proposed_change': proposed_change,
            'evidence': [{**{k: o.get(k) for k in ('group', 'clause', 'kind', 'status')},
                          'id': key,
                          'example_preview': '\n'.join(o.get('counterexamples', [])[:1])[:600],
                          'diagnostic_preview': str(o.get('diagnostics', []))[:600]}
                         for key, o in chosen.items()],
            'full_evidence': str(evidence_file.resolve().relative_to((evidence_package or package).resolve())),
            **({'filed_from': 'child target'} if evidence_package is not None else {}),
            'created_at': time.time()}


def record_review(package: Path, request: dict, *, accepted: bool, reasons: str, reviewer: str) -> dict:
    """Record the verdict on ``request`` (`revision_request`): logged in
    `REVIEWS_LOG` either way; accepted, filed as the pending request the
    inference controller takes up, with the hashes of what the revision depends
    on now (`abstraction_fingerprint`). Return the request as recorded."""

    review = {'accepted': accepted, 'reasons': reasons, 'reviewer': reviewer, 'reviewed_at': time.time()}
    recorded = {**request, 'status': 'requested' if accepted else 'declined', 'review': review}
    path = package / REVIEWS_LOG
    safe_io.append_text(package, path, json.dumps(recorded) + '\n')
    if accepted:
        recorded['abstraction_hashes'] = abstraction_fingerprint(package)
        write_json(package / 'abstraction-feedback.json', recorded)
    return recorded


def file_revision_request(package: Path, *, layer: str, input_hashes: object, result: dict,
                          evidence_file: Path, diagnosis: str, proposed_change: str,
                          goals: list[str], job_id: str | None = None) -> dict:
    """File an operator's request (`inveil request-revision`): the operator is
    its reviewer, so it is pending at once."""

    request = revision_request(package, layer=layer, input_hashes=input_hashes, result=result,
                               evidence_file=evidence_file, diagnosis=diagnosis,
                               proposed_change=proposed_change, goals=goals, job_id=job_id)
    record_review(package, request, accepted=True, reasons='filed by the operator', reviewer='operator')
    return {'status': 'requested', 'artifact': 'abstraction-feedback.json',
            'next': 'The inference controller reruns revise, infer and transfer. Direct results are not inputs.'}


def revision_requested(package: Path, *, new_only: bool = False) -> bool:
    path = package / 'abstraction-feedback.json'
    statuses = ('requested',) if new_only else ('requested', 'in_revision', 'revalidating')
    return path.exists() and json.loads(path.read_text()).get('status') in statuses


def prepare_revision(package: Path) -> dict:
    # Imported lazily to avoid a cycle with the MCP service.
    from .checker_server import inputs
    path = package / 'abstraction-feedback.json'
    feedback = json.loads(path.read_text())
    if feedback.get('status') in ('in_revision', 'revalidating'):
        # A failed revision can be resumed without erasing the original evidence
        # or archiving a second, incomplete version as the original model.
        # Not resolved: the copies walk it without following a symlink.
        relative = Path(str(feedback.get('archive', '')))
        archive = package / relative
        if (relative.is_absolute() or '..' in relative.parts or not relative.is_relative_to(REVISIONS_DIR)
                or relative == REVISIONS_DIR or archive.is_symlink() or not archive.is_dir()):
            raise ValueError('revision archive is missing or outside the workspace')
        _copy_artifacts(package, archive / 'retries' / uuid.uuid4().hex)
        feedback['status'] = 'in_revision'
        write_json(path, feedback, root=package)
        return feedback
    if feedback.get('status') != 'requested':
        raise ValueError('no pending abstraction revision request')
    # Accepted on its evidence: the inputs it rests on may have changed since (`changed_inputs`).
    captured = inputs(package)
    revision_id = uuid.uuid4().hex
    archive = package / REVISIONS_DIR / revision_id
    for name, content in captured.items():
        if content is not None:
            safe_io.write_bytes(package, archive / name, content)
    _copy_artifacts(package, archive)
    manifest_bytes = captured['inference.json']
    assert manifest_bytes is not None
    data = json.loads(manifest_bytes)
    # Revise the existing abstraction rather than rebuilding it. Archive the
    # old proof attempt, then invalidate its downstream results and proofs
    # (and a product module an earlier pipeline's prove stage may have left).
    data.pop('product', None)
    data['concrete'].pop('proofs', None)
    if 'abstract' in data:
        data['abstract'].pop('proofs', None)
    # Preserve regular model/check sources but discard unsafe scratch links.
    for source in _check_sources(package, links=True):
        if source.is_symlink():
            source.unlink()
    for name in ('Product.lean', 'abstract-invariants.lean',
                 'concrete-invariants.lean', 'product-invariants.lean',
                 'abstract-invariant-result.json', 'concrete-invariant-result.json',
                 'product-invariant-result.json', 'refinement-result.json'):
        (package / name).unlink(missing_ok=True)
    for stale in (*package.glob('refinement-*-result.json'),
                  *(package / f'{layer}-action-result.json' for layer in REVISION_LAYERS)):
        stale.unlink(missing_ok=True)
    write_json(package / 'inference.json', data, root=package)
    feedback.update(status='in_revision', revision_id=revision_id, archived_at=time.time(),
                    archive=str(archive.relative_to(package)))
    write_json(path, feedback, root=package)
    return feedback
