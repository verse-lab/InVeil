"""The record of the checks a checker service ran, kept in the package's
evidence store (`inveil.state.evidence_dir`).

Agents run with a full shell under the same OS user as the service. The
authority is therefore where the record is, not a key: the store lies outside
every agent's target directory, and no sandboxed agent turn can write it, or
read it (`inveil.agents.sandbox.wrap`). Records survive the service: a later
process reads them as written. Every read works out again whether a record
still describes the package as it is now (*currency*); that is never stored.

Validity:
- ``protected``: in the store, written by a service whose agent turns all
  ran sandboxed;
- ``unprotected``: written by a service some of whose agent turns ran
  unsandboxed (``protection: "none"``), which could have written the store
  themselves, to a store of its own (`inveil.state.evidence_path`). It is
  evidence to that service alone (`evidence`): never to a later one, and
  never to a protected one;
- ``legacy``: in a package's own ledger from before the store, signed by a
  key that is gone; shown, never evidence;
- ``unreadable``: a line that is not a record, one in the other store than
  its protection says, or whose result file is gone or no longer has the
  bytes the record hashed.

Currency:
- ``current``: the inputs the check depends on are as they were when it ran;
- ``stale``: some inputs changed (listed in ``changed``).

A change of the checker itself (the Lean toolchain, Veil, InVeil's Lean
library or Python) leaves a record current: whoever upgrades them reruns
what must be rerun.

A protected record says only this: a checker service ran the real checker on
these exact inputs and saw this result. Running a check any other way (the
CLI, ``lake lean``) is allowed and produces no record.
"""

from __future__ import annotations

import fcntl
import hashlib
import json
import re
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import safe_io
from .inference import CheckSpec, InferenceManifest, check_dependencies, check_manifest_view

LEDGER_NAME = 'ledger.jsonl'
#: The key under which a refinement record hashes its part of ``inference.json``.
VIEW_KEY = 'inference.json#view'
VALIDITY = ('protected', 'unprotected', 'legacy', 'unreadable')
#: How a record is protected: by the store's location (every agent turn of the
#: service that wrote it ran sandboxed), or not at all.
PROTECTION = ('protected', 'none')
CURRENCY = ('current', 'stale')
#: How a job ended. ``timeout``: the service's wall-time limit stopped the
#: checker, or the checker reported that its own limit did (a ``NO_VERDICT``
#: status). ``error``: the checker failed, or printed no result.
#: ``snapshot_modified``: the inputs the checker read changed under it, so its
#: result describes nothing in particular.
STATES = ('completed', 'error', 'timeout', 'cancelled', 'snapshot_modified')
#: Result statuses of a checker cut off by a time limit before deciding
#: anything; ``budget_exhausted`` is a BMC run that used up the stage's budget,
#: or a bfs run that stopped at its time limit (and says how far it got).
NO_VERDICT = ('timeout', 'budget_exhausted')
REPO = Path(__file__).resolve().parents[2]


def canonical(value: Any) -> bytes:
    """The one byte string a JSON value is signed and hashed as."""

    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_digest(path: Path, root: Path | None = None) -> str | None:
    """The file's hash, or None when it cannot be read. With ``root``, the
    file is read without following any symlink below ``root``."""
    try:
        return digest(safe_io.read_bytes(root, path) if root is not None else path.read_bytes())
    except OSError:
        return None


def problem_digest(root: Path, path: Path) -> str | None:
    """A package file's hash as the checker reads it (a problem file's: the
    driver's record of it, `inveil.problem`), or None when it cannot be read."""
    from .problem import read_bytes

    try:
        return digest(read_bytes(root, path))
    except OSError:
        return None


def check_inputs(manifest: InferenceManifest, check: CheckSpec) -> dict[str, str | None]:
    """The hashes a refinement check's record is bound to: the files it reads,
    its own among them, and its own view of ``inference.json``, so that
    declaring another check leaves this one's evidence current."""

    hashes = {name: problem_digest(manifest.root, path) for name, path in check_dependencies(manifest, check).items()}
    hashes[VIEW_KEY] = digest(canonical(check_manifest_view(manifest, check)))
    return hashes


def bmc_inputs_key(manifest: InferenceManifest, check: CheckSpec) -> str:
    """Solver inputs independent of a request's name, depth and time limits."""
    view = check_manifest_view(manifest, check)
    for key in ('name', 'depth', 'minutes', 'seed', 'classify_depth'):
        view['check'].pop(key, None)
    files = {name: problem_digest(manifest.root, path) for name, path in check_dependencies(manifest, check).items()}
    return digest(canonical({'view': view, 'files': files}))


def evidence(validity: str, record: dict | None, service: str | None) -> bool:
    """Whether a record of ``validity`` counts as evidence to the service
    ``service``: a protected one always, an unprotected one only to the
    service that wrote it."""

    return validity == 'protected' or (validity == 'unprotected' and service is not None
                                       and record is not None and record.get('service') == service)


@dataclass(frozen=True)
class Entry:
    """One ledger line as read: the record (None if unreadable) and its validity."""

    line: int
    record: dict | None
    validity: str


class Ledger:
    """One package's ledger in its evidence store.

    ``root`` is the directory files are read and written below without
    following symlinks: the store. Every record names the package it belongs
    to, how it is protected (`PROTECTION`) and the service that wrote it.
    """

    def __init__(self, path: Path, package: Path, *, root: Path | None = None,
                 protection: str = 'none', service: str = '') -> None:
        if protection not in PROTECTION:
            raise ValueError(f"protection must be one of {', '.join(PROTECTION)}")
        self.path = path
        self.root = Path(root) if root is not None else path.parent
        #: The package as records name it: its canonical path.
        self.package = str(Path(package).resolve())
        self.protection = protection
        self.service = service

    def append(self, record: dict) -> dict:
        written = {**record, 'package': self.package, 'protection': self.protection, 'service': self.service}
        with safe_io.open_append(self.root, self.path) as stream:
            # Another process (a second service on the package) may append to the same file.
            fcntl.flock(stream, fcntl.LOCK_EX)
            stream.write(json.dumps(written, sort_keys=True, ensure_ascii=False) + '\n')
        return written

    def validity(self, record: dict, result_file: Callable[[str], Path]) -> str:
        if record.get('package') != self.package or record.get('protection') != self.protection:
            # Not this package's, or in the other store than its protection says.
            return 'unreadable'
        try:
            path = result_file(str(record.get('run_id')))
        except ValueError:
            return 'unreadable'
        if file_digest(path, self.root) != record.get('result_sha'):
            return 'unreadable'
        return 'protected' if record['protection'] == 'protected' else 'unprotected'

    def read(self, result_file: Callable[[str], Path]) -> list[Entry]:
        """Every line, oldest first, with its validity; a repeated run reads
        as unreadable after its first line."""

        return read_entries(self.root, self.path, lambda record: self.validity(record, result_file))


class EvidenceStore:
    """A package's evidence store (`inveil.state.evidence_dir`): its ledger
    (``protection`` and ``service``: what the records it appends say of the
    service writing them), and each recorded run's job state and result, read
    and written below it without following symlinks."""

    def __init__(self, package: Path, *, protection: str = 'none', service: str = '') -> None:
        from .state import evidence_dir

        # Runs without the sandbox write to a store of their own.
        self.root = evidence_dir(package, protected=protection == 'protected')
        self.ledger = Ledger(self.root / LEDGER_NAME, package, root=self.root, protection=protection,
                             service=service)

    def job(self, run_id: str) -> Path:
        if not isinstance(run_id, str) or not re.fullmatch(r'[a-f0-9]{32}', run_id):
            raise ValueError('invalid run ID')
        return self.root / 'jobs' / run_id

    def job_result(self, run_id: str) -> Path:
        """A recorded run's result in this store."""
        return self.job(run_id) / 'result.json'

    def write_bytes(self, path: Path, data: bytes) -> None:
        safe_io.write_bytes(self.root, path, data)

    def write_json(self, path: Path, value: Any) -> None:
        safe_io.write_json(self.root, path, value)

    def read_bytes(self, path: Path) -> bytes:
        return safe_io.read_bytes(self.root, path)


def stores(package: Path, service: str = '') -> tuple[EvidenceStore, EvidenceStore]:
    """A package's protected store and the one runs without the sandbox write."""

    return (EvidenceStore(package, protection='protected', service=service),
            EvidenceStore(package, protection='none', service=service))


def stored_result(package: Path, run_id: str) -> bytes:
    """A recorded run's result, from whichever store holds it."""

    for store in stores(package):
        try:
            return store.read_bytes(store.job(run_id) / 'result.json')
        except FileNotFoundError:
            continue
    raise FileNotFoundError(f'no store holds the result of run {run_id}')


def read_entries(root: Path, path: Path, validity: Callable[[dict], str]) -> list[Entry]:
    """The records of the ledger at ``path`` (read below ``root``), oldest first."""

    try:
        lines = safe_io.read_bytes(root, path).decode('utf-8', errors='replace').splitlines()
    except FileNotFoundError:
        lines = []
    except OSError:
        # A symlink (or a named pipe) in place of the ledger: nothing in it counts.
        return [Entry(0, None, 'unreadable')]
    entries: list[Entry] = []
    seen: set[object] = set()
    for number, line in enumerate(lines, 1):
        if not line.strip():
            continue
        try:
            record = json.loads(line)
        except ValueError:
            record = None
        # The legacy ledger is the agents' to write: a line not shaped as a record is not read.
        if (not isinstance(record, dict) or not isinstance(record.get('run_id'), str)
                or not isinstance(record.get('check', {}), dict)):
            entries.append(Entry(number, None, 'unreadable'))
            continue
        state = validity(record)
        if record.get('run_id') in seen:
            state = 'unreadable'
        seen.add(record.get('run_id'))
        entries.append(Entry(number, record, state))
    return entries


def legacy(package: Path) -> list[Entry]:
    """A package's own ledger from before the evidence store
    (``.proof-workspace/ledger.jsonl``): its records, every one ``legacy``."""

    return read_entries(Path(package), Path(package) / '.proof-workspace' / LEDGER_NAME, lambda record: 'legacy')


def history(root: Path, path: Path) -> list[dict]:
    """A ledger's records, oldest first, as a reader after the run sees them
    (`inveil.evaluate`): ``path`` read below ``root`` without following a
    symlink (none if it cannot be), skipping a line that is not a JSON object
    with a ``run_id``, and a repeated one.

    Nothing here judges a record's validity (`Ledger.validity`): a reader of
    a finished run's records (`package_history`)."""

    try:
        lines = safe_io.read_bytes(root, path).decode('utf-8', errors='replace').splitlines()
    except OSError:
        return []
    records: list[dict] = []
    seen: set[object] = set()
    for line in lines:
        try:
            record = json.loads(line)
        except ValueError:
            continue
        run_id = record.get('run_id') if isinstance(record, dict) else None
        if isinstance(run_id, str) and run_id not in seen:
            seen.add(run_id)
            records.append(record)
    return records


def package_history(package: Path) -> list[dict]:
    """A package's records, oldest first: its own ledger from before the
    evidence store, then the store's (`inveil.state.evidence_path`)."""

    from .state import evidence_path

    stores = [evidence_path(package, protected=protected) for protected in (True, False)]
    records, seen = [], set()
    for record in (*history(Path(package), Path(package) / '.proof-workspace' / LEDGER_NAME),
                   *(record for store in stores for record in history(store, store / LEDGER_NAME))):
        if record['run_id'] not in seen:
            seen.add(record['run_id'])
            records.append(record)
    return records


def currency(record: dict, current: dict | None) -> tuple[str, list[str]]:
    """Compare a record's input hashes with ``current`` (None: they cannot be
    computed, e.g. ``inference.json`` no longer loads or names the check)."""

    recorded = record.get('inputs')
    recorded = recorded if isinstance(recorded, dict) else {}
    if current is None:
        changed = ['inference.json']
    else:
        changed = sorted(k for k in set(recorded) | set(current) if recorded.get(k) != current.get(k))
    if changed:
        return 'stale', changed
    return 'current', []


def view(entry: Entry) -> dict:
    """A record as tools show it: everything but a legacy MAC, plus its validity."""

    if entry.record is None:
        return {'line': entry.line, 'validity': entry.validity, 'error': 'unreadable ledger line'}
    row = {k: v for k, v in entry.record.items() if k != 'mac'}
    row.update(line=entry.line, validity=entry.validity)
    return row


def transfer_classes(result: dict) -> dict[str, list[str]]:
    """A transfer result's concrete clauses, by verdict, and the vacuous ones."""

    classes: dict[str, list[str]] = {key: [] for key in (
        'transfers', 'needs_concrete_invariant', 'does_not_transfer', 'unknown', 'not_covered')}
    for clause in result.get('clauses') or []:
        if not isinstance(clause, dict):
            continue
        status = clause.get('status')
        classification = clause.get('classification')
        kind = classification.get('kind') if isinstance(classification, dict) else None
        if status == 'valid':
            key = 'transfers'
        elif status == 'not_covered':
            key = 'not_covered'
        elif status == 'counterexample' and kind == 'reachable_violation':
            key = 'does_not_transfer'
        elif status == 'counterexample' and kind == 'not_reachable_within':
            key = 'needs_concrete_invariant'
        else:
            key = 'unknown'
        classes[key].append(str(clause.get('concrete')))
    classes['vacuous'] = [str(c) for c in result.get('vacuous') or []]
    return classes


def _error(payload: dict, inner: dict) -> str | None:
    parts: list[str] = []
    if inner.get('error'):
        parts.append(str(inner['error']))
    for key, source in (('lean_errors', inner), ('errors', payload)):
        values = source.get(key)
        if isinstance(values, list):
            parts += [str(v) for v in values[:2]]
    return '; '.join(parts)[:600] if parts else None


#: What a record keeps of a refinement result's ``execution`` (how the check
#: ran: interpreted or native, and its native build), errors cut short.
EXECUTION_FIELDS = ('requested', 'mode', 'build', 'build_ms', 'handoff_ms', 'wall_ms', 'interpreted_walks',
                    'build_error', 'native_error', 'native_unavailable', 'elaboration_ms', 'shared_elaboration_ms',
                    'native_build_ms', 'search_ms', 'cache', 'workers', 'concurrent_with',
                    'initial_workers', 'partition_workers', 'native_checked_nothing')


def execution_summary(value: object) -> dict | None:
    if not isinstance(value, dict):
        return None
    kept = {key: value[key] for key in EXECUTION_FIELDS if key in value}
    return {key: item[:300] if isinstance(item, str) else item for key, item in kept.items()}


#: An obligation's statuses once its check has finished with it.
DECIDED = ('proven', 'failed', 'error', 'timeout', 'unknown')


def undischarged(payload: dict) -> int | None:
    """How many obligations a checker result leaves undischarged, when it
    reports obligations and a final status for each (`DECIDED`): the Lean run
    reached its check and decided every one. None otherwise."""

    found = payload.get('obligations')
    if not isinstance(found, list) or not found:
        return None
    statuses = [o.get('status') if isinstance(o, dict) else None for o in found]
    if any(status not in DECIDED for status in statuses):
        return None
    return sum(status != 'proven' for status in statuses)


def windowed_summary(windowed: object) -> dict | None:
    """What a record keeps of a windowed run's report: everything but its notes."""
    if not isinstance(windowed, dict):
        return None
    return {k: v for k, v in windowed.items() if not k.endswith('_note')}


def outcome(payload: dict) -> dict:
    """The verdict fields a record keeps from one checker result.

    Reads ``check-refinement`` output (bfs, walk, bmc, transfer: a top-level
    ``status``/``holds`` with the checker's own object under ``result``), the
    validation output an abstract_model check prints (flat), and invariant and
    status results (``result`` is the verdict string).

    A checker cut off by a time limit (a ``NO_VERDICT`` status) decided
    nothing: its outcome has no ``holds``, whatever the payload says.
    """

    nested = payload.get('result')
    inner = nested if isinstance(nested, dict) else {}
    status = payload.get('status')
    if not isinstance(status, str):
        status = nested if isinstance(nested, str) else inner.get('result')
    holds = payload.get('holds')
    if status in (*NO_VERDICT, "inconclusive_relation"):
        holds = None
    elif not isinstance(holds, bool):
        established = payload.get('established')
        holds = established if isinstance(established, bool) else status in ('inductive', 'no_violation_found')
    reason = inner.get('termination_reason')
    termination = reason.get('kind') if isinstance(reason, dict) else None
    exhaustive = payload.get('exhaustive')
    if not isinstance(exhaustive, bool):
        exhaustive = termination == 'explored_all_reachable_states' if termination else None
    validation = 'dead_actions' in payload
    summary: dict[str, Any] = {
        'status': status, 'holds': holds, 'termination': termination, 'exhaustive': exhaustive,
        'model': payload.get('model') or inner.get('model'),
        'explored_states': inner.get('explored_states', payload.get('explored_states')),
        'traces_run': inner.get('traces_run'),
        'elapsed_ms': inner.get('elapsed_ms'),
        'ambiguous_steps': inner.get('ambiguous_steps'),
        'first_ambiguous_step': inner.get('first_ambiguous_step'),
        'carried_abstract_state': inner.get('carried_abstract_state'),
        'abstract_outcomes': inner.get('abstract_outcomes'),
        'candidate_cap': inner.get('candidate_cap'),
        # BMC: the largest depth at which every obligation was refuted.
        'depth_reached': inner.get('depth_checked'),
        'unknown_depth': (inner.get('depth') if type(inner.get('depth')) is int else
                          inner['depth_checked'] + 1 if type(inner.get('depth_checked')) is int else 0)
                         if status == 'unknown' and inner.get('kind') == 'refinement_bmc' else None,
        # A bfs cut by its time limit: every state within this depth had all its steps checked.
        'completed_depth': inner.get('completed_depth'),
        'observation_paths_checked': inner.get('observation_paths_checked'),
        # How the map observed each step of each replayed path (`critical_coverage` reads them).
        'observation_path_steps': inner.get('observation_path_steps'),
        'search_scope': inner.get('search_scope') or (payload.get('scope') if validation else None),
        'action_coverage': inner.get('action_coverage') or payload.get('action_coverage'),
        # A walk: its steps per action and how the map observed them (a coverage stall reads them).
        'transition_classes': inner.get('transition_classes'),
        'dead_actions': payload.get('dead_actions'),
        # A status record of an earlier run: whether the refinement was discharged symbolically.
        'refinement_scope': payload.get('refinement_scope'),
        'error': _error(payload, inner),
        # An invariant check's errors the agent's clauses or proofs caused (`inductive.InputRefused`,
        # `InvariantCheckResult.input_errors`): its to fix, unlike an error of Lean or the checker.
        'input_errors': [str(e)[:2000] for e in payload['input_errors'][:5]]
        if isinstance(payload.get('input_errors'), list) and payload['input_errors'] else None,
        # bfs and walk: interpreted or native (it does not change the verdict).
        'execution': execution_summary(inner.get('execution')),
        # A windowed run (`VeilRefinement.Window`): its evidence, window, disabled steps and
        # relativized clauses; and the windows a walk's picks drew from.
        'windowed': windowed_summary(inner.get('windowed')),
        'sampled_windows': inner.get('sampled_windows'),
        # A search after a partial candidate list (`simulation.note_partial`): what it found is real,
        # what it did not find it did not rule out.
        'concrete_executable': inner.get('concrete_executable') or payload.get('concrete_executable'),
    }
    if inner.get('kind') == 'refinement_transfer':
        summary['transfer'] = transfer_classes(inner)
    return {k: v for k, v in summary.items() if v is not None}
