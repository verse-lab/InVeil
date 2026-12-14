"""Local stdio MCP checker: one pending call, no model-driven process polling.

Uses newline-delimited JSON-RPC and the standard MCP initialize/tools protocol.
The checker subprocess owns a process group; cancellation, timeout and stdin EOF
terminate that group. No provider credentials or network access are needed.

Every finished job appends a record to the package's ledger, in its evidence
store (see `ledger`). With ``--socket`` this server is only a shim: it forwards
each tool call, with its role, to the driver's checker daemon
(`checker_daemon`), which owns the jobs.
Without it, the same service runs in process with a key of its own; its records
verify to nobody else.

The package is the agent's to write, also while a check runs. The checker
therefore reads a snapshot in a directory of the service's own, outside the
package (`tempfile.mkdtemp`, mode 0700, which the sandboxed agent cannot
write), and writes its outputs there; the record is bound to the hashes of
that snapshot and to the bytes of the result as serialized in memory. What
lands in the package (``result.json``, logs, the canonical result files) is a
display copy, written without following symlinks (`safe_io`); a reader that
relies on a job's ``result.json`` checks it against the record's
``result_sha``.
"""
from __future__ import annotations

import argparse
import asyncio
import hashlib
import inspect
import json
import math
import os
import re
import shutil
import signal
import sys
import tempfile
import time
import uuid
import weakref
from collections import Counter
from collections.abc import Awaitable, Callable, Iterable
from dataclasses import dataclass
from dataclasses import field as dataclass_field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inveil import (
    ghost_protocol,
    ghost_refinement,
    goal_text,
    lemma_library,
    model_run,
    proof_attempt,
    run_budget,
    safe_io,
    smt_cache,
)
from inveil.abstract_child import below_abstraction, revision_package
from inveil.abstraction_checks import AUTHOR_SECONDS, BASIC_SECONDS, PROPOSAL, size_comparison
from inveil.abstraction_checks import KIND as BASIC_CHECK_KIND
from inveil.abstraction_checks import Run as BasicCheckRun
from inveil.abstraction_checks import plan as basic_check_plan
from inveil.abstraction_criterion import BOUND_MODES, AbstractionCriterion, entry_problems, probed_entry
from inveil.abstraction_criterion import KIND as ABSTRACTION_KIND
from inveil.abstraction_criterion import Entry as CriterionEntry
from inveil.abstraction_criterion import problems as abstraction_problems
from inveil.abstraction_feedback import (
    DECLINE_CAP,
    FAILED_REVIEW_CAP,
    abstraction_fingerprint,
    changed_inputs,
    record_review,
    revision_request,
)
from inveil.inductive import (
    AUDIT_FAILURE,
    IMPLICIT_CLAUSE,
    InputRefused,
    Rung,
    Sources,
    backend_obligations,
    composition_progress_file,
    text_digest,
)
from inveil.inference import (
    CHAIN_STORE,
    CHECK_MODES,
    CHECK_PARAMETERS,
    EXPLICIT_MODES,
    InferenceManifest,
    auto_schedule,
    check_layer,
    load_inference_manifest,
    recorded_trace,
    refuse_layer_model,
)
from inveil.ladder import (
    AUTO_SMGMT_DEADLINE_MARGIN,
    AUTO_SMGMT_GOALS,
    AUTO_SMGMT_LEAST_SECONDS,
    AUTO_SMGMT_RUN_SECONDS,
    AUTO_SMGMT_SECONDS,
    MAX_PICKED_GOALS,
    PICKED_SMT_SECONDS,
    PREMISES,
    SWEEP_SCOPES,
    SWEEP_SECONDS,
    clause_components,
    declared_assumptions,
    declared_clauses,
    model_actions,
    picked_goals,
    picked_seconds,
    smgmt_retry_sweep,
    sweep_spec,
)
from inveil.layers import (
    is_sketch,
    layer_schema,
    layer_section,
    layer_sections,
    result_file,
    validate_layer,
)
from inveil.lean import VeilRunnerError, VeilTimeoutError, compile_module, module_path_env, repository_root
from inveil.lean_policy import attached_proofs, lex, strip_comments
from inveil.ledger import (
    CURRENCY,
    NO_VERDICT,
    STATES,
    VALIDITY,
    Entry,
    EvidenceStore,
    bmc_inputs_key,
    canonical,
    check_inputs,
    currency,
    digest,
    evidence,
    legacy,
    outcome,
    stored_result,
    undischarged,
    view,
)
from inveil.ledger import stores as evidence_stores
from inveil.manifest import ManifestError, relative_file
from inveil.observation_paths import critical_coverage, load_critical_actions
from inveil.problem import load as load_problem
from inveil.problem import overlay as overlay_problem
from inveil.problem import read_bytes as read_problem_bytes
from inveil.problem import sections as problem_sections
from inveil.proof_beam import MAX_CANDIDATES as MAX_BEAM_CANDIDATES
from inveil.proof_beam import BeamAttempts, BeamError, executable
from inveil.proof_workspace import (
    SMGMT_ADVICE,
    SMGMT_RETRY_DRAFT_NOTE,
    SMGMT_RETRY_NOTE,
    WORKSPACE_DIR,
    ProofWorkspace,
    display_goal,
    joint_goal,
    obligation_id,
    problem_scope,
    proof_targets,
    summarize,
    theorem_name,
)
from inveil.record_kinds import CHECK_KINDS, NOTE_KINDS, RECORD_KINDS, visible
from inveil.refinement_budget import (
    CHECK_MINUTES_ENV,
    COMPILE_MINUTES_ENV,
    CRITERION_EVIDENCE_MINUTES_ENV,
    DEFAULT_CHECK_MINUTES,
    DEFAULT_COMPILE_MINUTES,
    DEFAULT_CRITERION_EVIDENCE_MINUTES,
    DEFAULT_INVARIANT_MINUTES,
    DEFAULT_WALK_MINUTES,
    GATE_RUN_SECONDS,
    INVARIANT_MINUTES_ENV,
    JOB_ENV,
    LEAN_REPORT_SECONDS,
    LEAN_RUN_SECONDS,
    SEARCH_END_ENV,
    SEARCH_END_MONOTONIC_ENV,
    STAGE_RUN_ENV,
    auto_minutes,
    compilation_seconds,
    minutes_from_env,
    report_margin,
    walk_minutes,
)
from inveil.simulation import SCRATCH_BUILD_ENV, VIOLATION_RESULTS, WORKERS_ENV, worker_count
from inveil.smt_cache import DERIVATION, INCREMENTAL, INITIALIZER, PROOF
from inveil.stage_tools import STAGE_TOOLS
from inveil.theory_symbols import HEADING as THEORY_SYMBOLS_HEADING
from inveil.theory_symbols import unconstrained
from inveil.tool_problem import KIND as TOOL_PROBLEM_KIND
from inveil.tool_problem import MAX_RUNS, PART_CHARS
from inveil.validation import generated_profile
from inveil.vc_options import FRAMING_OFF_ENV, SELECTION_OFF_ENV, selection_off
from inveil.workspace import parent_package

REPO = Path(__file__).resolve().parents[2]
CHECKER_EXIT_GRACE_SECONDS = 15
#: In the protected evidence store: the driver's active stage (`CheckerService.set_stage`).
STAGE_FILE = 'stage.json'
#: A probe's prefix search: its default and longest time, and what elaborating
#: the bundle and printing the estimate may add (compilation has its own
#: allowance on top).
DEFAULT_PROBE_SECONDS = 60
MAX_PROBE_SECONDS = 600
PROBE_OVERHEAD_SECONDS = 300
#: What `evidence_summary`'s `theory_symbols` means (`inveil.theory_symbols`).
THEORY_SYMBOLS_NOTE = ('Theory symbols the abstract model\'s transitions use and no assumption mentions, with their '
                       'theory_map entries. Every finite check runs the one interpretation theory_map derives; the '
                       'symbolic invariant check sees every interpretation the assumptions allow. An assumption '
                       'defining one must be true of the intended interpretation (the theory_map definition, on '
                       'every instance), never added only to make a proof go through. A symbol free on purpose is '
                       'allowed.')
#: The check kinds whose Lean is elaborated and natively compiled before they
#: search: their jobs get the separate compile allowance on top of their
#: search budget (`job_wall_seconds`).
COMPILED_KINDS = ('refinement',)
#: How long a driver `check` waits for the package's running job to end
#: before refusing. An agent's MCP server that has just exited may not have
#: closed its connection yet, and the daemon kills that server's jobs only
#: once it has.
HANDOVER_SECONDS = 60
# How long a client should wait on one tool call (several Lean runs of up to `LEAN_RUN_SECONDS` each).
TOOL_TIMEOUT_SECONDS = 4 * LEAN_RUN_SECONDS + int(DEFAULT_COMPILE_MINUTES * 60) + 300
#: The longest wait between reviews of a running check (`review_after`).
MAX_REVIEW_SECONDS = 1800
#: Wake the author before its one-hour prompt cache expires.
SKETCH_WAIT_SECONDS = 50 * 60
#: The wait and the launch event use separate connections. Allow time for the launch to arrive.
SKETCH_REGISTER_SECONDS = 5
#: The shortest wait an agent's review of a running check takes, and its default: a shorter
#: `review_after` is raised to it (`CheckerService.call`). A check that ends sooner returns at once.
MIN_REVIEW_SECONDS = 900
#: The tools that wait on a check for `review_after`.
REVIEW_TOOLS = ('check', 'continue_check', 'check_proof', 'check_premises')
#: The most goals a review of a running check lists as newly not proven (`_running_view`).
NEW_GOALS_SHOWN = 8
#: The most slow goals listed beside the count in a live review.
SLOW_GOALS_SHOWN = 5
#: Bounds for one hand-proof tool call, including queued work and model builds.
MAX_PROOF_BATCH = 32
PROOF_BATCH_SECONDS = LEAN_RUN_SECONDS
GOAL_REFRESH_ATTEMPTS = 3
GOAL_REFRESH_BUSY = (f'The candidate kept changing during {GOAL_REFRESH_ATTEMPTS} goal statement generation '
                     'attempts. Retry with the same goal ID once the edits settle.')
#: The default search budget, in minutes, of a scenario test in the ghost pipeline's model stage.
SCENARIO_MINUTES = 1.0
STAGE_ENV = 'INVEIL_CHECKER_STAGE'
#: How long a driver's `revision_review` call says it watches for a request to have judged.
REVIEWER_SECONDS = 60
#: How the service runs the checker CLI; tests substitute a fake.
CHECKER_COMMAND = [sys.executable, '-m', 'inveil.cli']
ROLES = ('author', 'judge', 'reporter', 'chain-prover', 'driver')
#: The stage limits an agent's environment carries to the checker, and the
#: run's deadline (`run_time`); nothing else of a caller's environment reaches it.
BUDGET_ENV = (INVARIANT_MINUTES_ENV, CHECK_MINUTES_ENV, COMPILE_MINUTES_ENV, STAGE_RUN_ENV, STAGE_ENV, run_budget.DEADLINE_ENV,
              ghost_protocol.WITH_GHOST_ENV)
#: The tools that start or wait on a check: their results carry the run's
#: time left (`run_time`). A new such tool joins here.
#: The refinement chain's head version, as a layer (`pipeline.chain`).
CHAIN_LAYER = 'sketch:chain'
#: A chain step or coupling submission is refused when the run's time left is under twice the longest
#: step this service has run (a step's time varies with the model, not with a constant), and never under
#: `CHAIN_STEP_FLOOR` seconds (`chain_step_reserve`).
#: The chain tools that change the chain: refused once the head is handed over (`chain_call`).
CHAIN_CHANGES = ('step', 'submit_step_proof', 'add_coupling', 'submit_coupling_proof', 'undo', 'ready')
CHAIN_STEP_FLOOR = 180
CHAIN_STEP_FACTOR = 2
CHAIN_PROVER_LEAF_SECONDS = 90
CHAIN_PROVER_FIRST_ATTEMPT_SECONDS = 30
CHAIN_PROVER_TOOLS = {
    'step': ('check_step_leaf', 'submit_step_proof', 'version', 'closed'),
    'add_coupling': ('check_coupling_leaf', 'submit_coupling_proof', 'name', 'proved'),
}
CHAIN_PROVER_FIELD = {'type': 'string', 'enum': ['self', 'basic', 'advanced'],
                      'description': 'Who handles open goals. Default basic: the driver runs a prover on them and '
                                     'you wait for its result. Advanced uses the stronger prover. Self returns the '
                                     'goal file to you instead; choose it only when you expect the open goals to '
                                     'show a modeling problem you need to inspect.'}


@dataclass
class ChainProverRequest:
    id: str
    tier: str
    tool: str
    target: dict[str, int | str]
    expires: float
    env: dict[str, str] | None
    result: dict[str, Any]
    finished: asyncio.Future[str]
    claimed: bool = False
    proof_lock: asyncio.Lock = dataclass_field(default_factory=asyncio.Lock)
    remaining: set[str] = dataclass_field(default_factory=set)
    checked: set[str] = dataclass_field(default_factory=set)
    diagnostics: int = 0
    leaf_rows: dict[str, dict[str, Any]] = dataclass_field(default_factory=dict)
    started: float = dataclass_field(default_factory=time.monotonic)
    leaf_seconds: dict[str, float] = dataclass_field(default_factory=dict)
    obstacles: dict[str, dict[str, str]] = dataclass_field(default_factory=dict)

    def next_leaf(self) -> str | None:
        from inveil.chain_tools import leaf_order

        return min(self.remaining - self.checked - self.obstacles.keys(), key=leaf_order, default=None)

    def sibling_leaves(self, leaf: str) -> list[str]:
        # Look for the same guard/field on another path of this action. A coupling clause also
        # has the same meaning across actions. Try the closest matches first.
        parts = leaf.split('/')
        if len(parts) != 3:
            return []
        action, _, field = parts
        siblings = []
        for candidate in self.remaining - self.checked - self.leaf_seconds.keys():
            other = candidate.split('/')
            if len(other) == 3 and other[2] == field and (other[0] == action or self.tool == 'add_coupling'):
                siblings.append(candidate)
        return sorted(siblings, key=lambda name: (name.split('/')[0] != action, name))

    def next_assignment(self) -> dict[str, Any]:
        from inveil.chain_tools import prover_goal

        leaf = self.next_leaf()
        if leaf is None:
            return {}
        result: dict[str, Any] = {'next_leaf': leaf}
        if row := self.leaf_rows.get(leaf):
            result['next_goal'] = prover_goal(row)
        return result

    def stop(self, reason: str) -> None:
        if not self.finished.done():
            self.finished.set_result(reason)

    def record_submission(self, package: Path, result: dict[str, Any], *, replays_saved: bool = False) -> None:
        from inveil import chain_tools

        self.result = result
        if result.get(CHAIN_PROVER_TOOLS[self.tool][3]):
            self.remaining.clear()
        else:
            rows, checked = chain_tools.proof_submission_status(package, self.tool, result)
            remaining = set(rows)
            self.diagnostics = result['residual_count'] - len(remaining)
            if any(row['name'].split('/')[-1] == 'stopped' for row in result['residuals']):
                # Replay may have finished only some obligations. The goal file still holds its drafts.
                if replays_saved:
                    checked |= self.checked - remaining
                remaining |= self.remaining - checked
                rows = {**self.leaf_rows, **rows}
            self.remaining, self.checked, self.leaf_rows = remaining, checked, rows


def chain_step_reserve(seconds: Iterable[float]) -> float:
    """The time a chain step needs left in the run: `CHAIN_STEP_FACTOR` times the longest of the steps
    measured so far (``seconds``), at least `CHAIN_STEP_FLOOR`."""
    return max([CHAIN_STEP_FLOOR, *(CHAIN_STEP_FACTOR * s for s in seconds)])
RUN_TIME_TOOLS = ('check', 'check_proof', 'continue_check', 'certificate', 'check_premises')
#: Observation files the checker reads whenever they exist, declared or not.
OBSERVATION_ARTIFACTS = ('critical-actions.json', 'observation-paths.json')
#: The kinds of check `check` runs, and what a ledger record may be (`inveil.record_kinds`).
KINDS = CHECK_KINDS
#: What a request for the removed aggregate status check is told.
STATUS_REMOVED = ('the status check was removed: the abstraction route\'s verdict is the concrete layer\'s full '
                  'check (check with kind invariants, layer concrete)')
#: The `certificate` tool's `next`: what the author does with a certificate that covers every goal,
#: and with one that does not (the skills' "When to stop" says the same).
CERTIFICATE_COMPLETE = ('Every goal has an entry: end your turn; the driver runs the layer\'s check, which proves '
                        'each goal with its entry.')
CERTIFICATE_OPEN = 'give each one an entry with an incremental check, check_premises or a hand proof (try_proof).'
CERTIFICATE_REPLAY = ('The gate gives valid hand proofs precedence. For SMT it replays the valid entry that '
                      'proved fastest; of entries about as fast, the one with the fewest clause premises, then '
                      'the newest. Derived goals use their derivation and source proofs.')
#: The `certificate` tool's note on derived clauses whose current `derive` no check has elaborated.
CERTIFICATE_UNELABORATED = ('No check has elaborated the current derive of these clauses, so their goals have no '
                            'entry: run an incremental check, and fix the derive if the check reports an error on it.')
ATTACHED_PENDING_NOTE = ('Run check(mode="incremental") to check the attached proof in the current model. '
                         'A derivation proof counts after an invariant check elaborates its derive.')
#: An invariant check's modes: every goal run, or the decided ones reused (`smt_cache`).
INVARIANT_MODES = ('full', INCREMENTAL)
#: Model concerns a judge may review per stage, after which a concern with no
#: certifying trace is no longer reviewed (`raise_model_concern`).
CONCERN_CAP = 3
#: Where each model concern and its outcome are logged, below the package.
CONCERNS_LOG = Path(WORKSPACE_DIR) / 'model-concerns.jsonl'
#: The stage limits a caller's environment may lower but not raise (see
#: `checker_env`); the driver's own calls are not bounded by them.
LIMITED_ENV = (INVARIANT_MINUTES_ENV, CHECK_MINUTES_ENV, COMPILE_MINUTES_ENV)
#: How a walk ends when walking longer would find nothing new: it is not
#: short of its criterion's minutes, however little of them it used.
WALK_RAN_DRY = ('no_new_states', 'coverage_stall', 'no_initial_states')
#: How a hand proof a recorded check already proved its goal with is taken by the layer's full check
#: (`CheckerService._verified_proofs`).
VERIFIED = 'verified'
#: The proofs `check_proof` attached while another check was live, which
#: are put in the manifest once none is (`CheckerService._apply_pending`).
PENDING_ATTACHES = Path(WORKSPACE_DIR) / 'pending-attaches.json'
#: The attempts `restore_certificate` made, by key (`ghost_restore.attempt_key`): one that failed is not run again.
RESTORE_ATTEMPTS = Path(WORKSPACE_DIR) / 'restore-attempts.json'
#: The agent's `restore_certificate` calls carry.json keeps, newest last.
RESTORE_CALLS_KEPT = 5


def _layer_name(layer: object) -> bool:
    """Whether ``layer`` names a layer a pending attach or lemma change may be for: a fixed layer or a sketch."""
    try:
        return isinstance(layer, str) and validate_layer(layer) == layer
    except ValueError:
        return False
#: The lemma changes (`add_lemma`, `replace_lemma`) made while a check of
#: their layer was live, put in the library once none is (`_apply_pending`):
#: the live check's inputs stay as it read them.
PENDING_LEMMAS = Path(WORKSPACE_DIR) / 'pending-lemmas.json'
PENDING_LEMMA_NOTE = ('a check of the layer is live: the change is made in the library once it ends; '
                      'try_proof and beam_probe use it already')
#: How many checks a daemon runs at once across all packages, the driver's
#: own aside (`JobLimit`).
MAX_CONCURRENT_CHECKS = max(8, os.cpu_count() or 1)


def _read_optional(package: Path, path: Path) -> bytes | None:
    """A package file's bytes (a problem file's, as recorded,
    `problem.read_bytes`), or None when absent. A symlink anywhere below the
    package is refused (`safe_io.UnsafePath`): reading through one would
    snapshot, and hash, a file outside the package."""
    try:
        return read_problem_bytes(package, path)
    except FileNotFoundError:
        return None


def decomposition_inputs(package: Path, directory: str = "") -> dict[str, bytes | None]:
    """A package's decomposition spec and the sources it names, when it has a spec; ``directory``:
    the one below the package that holds them."""
    from .composition import FILE, spec_sources

    base = package / directory if directory else package
    prefix = f"{directory}/" if directory else ""
    raw = _read_optional(package, base / FILE)
    names = spec_sources(raw)
    if not names:
        return {}
    return {prefix + FILE: raw, **{prefix + name: _read_optional(package, base / name) for name in names}}


def chain_store_inputs(package: Path, data: dict) -> dict[str, bytes | None]:
    """The store inputs jobs need to check versions: their audit, support modules and version 0."""
    from .chain import version_audit_path
    from .chain_tools import version0_source
    from .inference import CHAIN_LAYER, CHAIN_STORE, chain_imports

    store = package / CHAIN_STORE
    try:
        model = layer_section(data, CHAIN_LAYER).get('model')
        path = relative_file(package, model, f'{CHAIN_LAYER}.model')
    except ManifestError:
        return {}
    if not path.is_relative_to(store.resolve()):
        return {}
    try:
        state = json.loads(_read_optional(package, store / 'state.json') or b'{}')
    except ValueError:
        return {}
    modules = chain_imports(state)
    original = version0_source(state)
    # Keep only the fixed part of the state, so moving the head leaves these inputs current.
    paths = [CHAIN_STORE / 'build' / f'{name}.olean' for name in modules.values()]
    view: dict[str, Any] = dict(modules)
    if original is not None:
        paths.append(CHAIN_STORE / original)
        view['versions'] = [{'module': original.stem}]
    audit_path = version_audit_path(path)
    audit = _read_optional(package, audit_path)
    if not paths and audit is None:
        return {}
    return {str(CHAIN_STORE / 'state.json'): json.dumps(view).encode() + b'\n',
            **{str(path): _read_optional(package, package / path) for path in paths},
            **({str(audit_path.relative_to(package)): audit} if audit is not None else {})}


def chain_draft_inputs(package: Path, captured: dict[str, bytes | None], request: dict,
                       draft: bytes | None) -> dict[str, bytes | None]:
    """Give a diagnostic job a private chain layer with the fixed version and the draft alone."""
    from .chain_diagnosis import DRAFT

    data = json.loads(captured['inference.json'] or b'{}')
    model = request['model']
    data.setdefault('sketches', {})['chain'] = {
        'module': Path(model).stem, 'model': model, 'invariants': str(DRAFT),
    }
    return {**captured, 'inference.json': json.dumps(data).encode(), str(DRAFT): draft,
            model: _read_optional(package, package / model), **chain_store_inputs(package, data)}


def chain_head_model_key(captured: dict[str, bytes | None], request: dict) -> str:
    """The model key (`smt_cache.model_key`) a draft diagnostic's version has once it is the handed-over
    head: layer `sketch:chain` as `pipeline.chain.register_head` writes it, with the chain's clause file.
    A draft sweep's check row carries this key, so that, when the swept version is handed over, the
    proof phase reads the sweep as a check of its own model (`certificate`)."""
    from .stages.chain import INVARIANTS

    data = json.loads(captured['inference.json'] or b'{}')
    model = request['model']
    data.setdefault('sketches', {})['chain'] = {
        'module': Path(model).stem, 'model': model, 'invariants': str(INVARIANTS),
    }
    return smt_cache.model_key({**captured, 'inference.json': json.dumps(data).encode()}, CHAIN_LAYER)


def write_snapshot(captured: dict[str, bytes | None], snapshot: Path) -> None:
    """Write a job's captured inputs (`inputs`) into ``snapshot``, the directory the checker reads."""
    snapshot.mkdir()
    for name, content in captured.items():
        if content is not None:
            target = snapshot / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)


def inputs(package: Path) -> dict[str, bytes | None]:
    """Capture declared source files, including absent optional clause files.
    The problem (its files, and its sections of the manifest) is the driver's
    record of it (`inveil.problem`), not the package's copy."""
    package = package.resolve()
    manifest = package / 'inference.json'
    raw = safe_io.read_bytes(package, manifest)
    data = json.loads(raw)
    loaded = load_inference_manifest(manifest)
    problem = load_problem(package)
    if problem is not None and problem_sections(data) != problem.sections:
        data = overlay_problem(data, problem)
        raw = json.dumps(data, indent=2).encode() + b'\n'
    captured: dict[str, bytes | None] = {'inference.json': raw}
    sections = {**layer_sections(data), 'concrete.finite': data['concrete'].get('finite') or {},
                **{name: data.get(name) or {} for name in
                ('refinement', 'validation', 'critical_actions', 'observation_paths')}}
    for section, entry in sections.items():
        if section == 'ghost':
            continue
        for key, value in entry.items():
            if key == 'proofs':
                for proof in value:
                    path = relative_file(package, proof, section + '.proofs')
                    captured[str(path.relative_to(package))] = safe_io.read_bytes(package, path)
                continue
            if key == 'lemmas':
                # The layer's lemma library (`inveil.lemma_library`).
                for kind, lemma in lemma_library.manifest_files(entry):
                    path = relative_file(package, lemma, f'{section}.lemmas.{kind}')
                    captured[str(path.relative_to(package))] = safe_io.read_bytes(package, path)
                continue
            if section == 'refinement' and key == 'checks':
                # Each declared check reads its own source as well as the shared one.
                for name, entry in (value or {}).items():
                    path = relative_file(package, entry['source'], f'refinement.checks.{name}.source')
                    captured[str(path.relative_to(package))] = safe_io.read_bytes(package, path)
                continue
            # Not the problem's executable setup (``concrete.setup``): no check here reads it.
            if key not in ('model', 'invariants', 'source', 'profile', 'port_map', 'exec_setup') or value is None:
                continue
            path = relative_file(package, value, section + '.' + key)
            assert path is not None
            captured[str(path.relative_to(package))] = _read_optional(package, path)
    if goal := loaded.refinement_goal:
        for path in (goal.abstract_model, goal.map):
            captured[str(path.relative_to(package))] = read_problem_bytes(package, path)
    # Drafts may name files that the author has yet to create. The selected
    # ghost layer validates its required files against this snapshot.
    if loaded.ghost_entry is not None:
        try:
            ghost = loaded.ghost_layer(require_files=False)
            paths = (ghost.model, ghost.invariants, *ghost.proofs, *(path for _, path in ghost.lemmas))
            draft = {str(path.relative_to(package)): _read_optional(package, path)
                     for path in paths if path is not None}
        except (OSError, ManifestError):
            pass
        else:
            for name, content in draft.items():
                captured.setdefault(name, content)
    # A decomposition spec and its sources: the check of the layer it composes into reads them.
    for name, content in decomposition_inputs(package).items():
        captured.setdefault(name, content)
    for name, content in chain_store_inputs(package, data).items():
        captured.setdefault(name, content)
    # The checker rejects undeclared observation artifacts, so retain them too.
    for name in (*OBSERVATION_ARTIFACTS, PROPOSAL):
        content = _read_optional(package, package / name)
        if content is not None:
            captured[name] = content
    return captured


def fingerprint(captured: dict[str, bytes | None]) -> dict[str, str | None]:
    return {name: hashlib.sha256(data).hexdigest() if data is not None else None
            for name, data in captured.items()}


def note_fingerprint(captured: dict[str, bytes | None], kind: str) -> dict[str, str | None]:
    if kind == ghost_protocol.REVIEW:
        return ghost_protocol.review_inputs(captured)
    if kind == BASIC_CHECK_KIND:
        return fingerprint(captured)
    return criterion_inputs(captured, kind)


#: What an agent does when the problem's executable setup, hidden from it, is what a run needs.
OWN_SETUP = ('Write an executable setup of your own (candidate lists, Decidable instances, and any instantiation '
             'or theory your cfg names), declare it as concrete.exec_setup, and pass it as support; or give a cfg '
             'of your own. bmc needs no cfg.')


def declares(text: str, name: str) -> bool:
    """Whether Lean source ``text`` declares ``name`` (by its last component, in any namespace)."""
    short = re.escape(name.rsplit('.', 1)[-1])
    return re.search(r"(?<![\w.'])(?:def|abbrev|instance|theorem|opaque|structure|inductive|class)\s+"
                     r"(?:[\w']+\.)*" + short + r"(?![\w'])", text) is not None


def model_fingerprint(captured: dict[str, bytes | None], layer: str) -> dict[str, str | None]:
    """The statement-generation snapshot for ``layer`` (`layer_fingerprint`: its model,
    clause file and manifest entry), with its attached proofs and lemma library left out, so that a proof body or a lemma may be edited (a proof's
    row records the lemmas it uses, `smt_cache.ProofKey`). Nothing of another layer is in it: a
    proof of a concrete goal reads the concrete model and its clauses, so an edit to an abstract
    model in the same package leaves it standing."""
    manifest_bytes = captured['inference.json']
    assert manifest_bytes is not None
    data = json.loads(manifest_bytes)
    section = layer_section(data, layer)
    if not isinstance(section, dict):
        # A constant here would hide a call for the wrong layer.
        raise ValueError(f'inference.json declares no {layer} layer')
    section.pop('proofs', None)
    section.pop('lemmas', None)
    # The layer still binds any of these files declared separately as model, clauses or split sources.
    return layer_fingerprint({**captured, 'inference.json': json.dumps(data, sort_keys=True).encode()}, layer)


def derivation_basis(captured: dict[str, bytes | None], layer: str, derived: str) -> str | None:
    """What a derivation's goal (`DERIVATION`, ``derived``) states, beside the model: the layer's inputs but
    its clause file (`smt_cache.model_key`), the derivation's text and the texts of its target and sources.
    An edit to any other clause leaves the exported goal as it was. Return None when the derivation or one
    of its sources is missing from the clause file."""
    data = json.loads(captured['inference.json'] or b'{}')
    name = layer_section(data, layer).get('invariants')
    text = (captured.get(str(Path(name))) or b'').decode() if name else ''
    found = smt_cache.derivations(text)
    clauses = smt_cache.clause_texts(text)
    derivation = found.get(derived)
    if derivation is None or clauses is None:
        return None
    sources: dict[str, str] = {}
    for source in derivation.sources:
        if source in clauses:
            sources[source] = digest(clauses[source].encode())
        elif source in found:
            sources[source] = found[source].sha
        else:
            return None
    return digest(canonical({'model': smt_cache.model_key(captured, layer), 'derivation': derivation.sha,
                             'target': clauses.get(derived), 'sources': sources}))


def goal_context(captured: dict[str, bytes | None], layer: str) -> dict | None:
    """The model and clause texts from which a goal statement was built.

    Store the available premises so a later submission can select its own dependencies. The order
    is retained for proofs that may consume the whole invariant positionally.
    """
    section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
    name = section.get('invariants')
    text = (captured.get(str(Path(name))) or b'').decode() if name else ''
    clauses = smt_cache.clause_texts(text)
    if clauses is None:
        return None
    derived = smt_cache.derivations(text)
    return {'model': smt_cache.model_key(captured, layer), 'order': list(clauses),
            'clauses': {name: text_digest(text) for name, text in clauses.items()},
            'derivations': {name: derivation.sha for name, derivation in derived.items()}}


def goal_current(captured: dict[str, bytes | None], metadata: dict, key: smt_cache.ProofKey | None = None) -> bool:
    """Whether the cached statement can be used for this proof's goal and premises.

    Older exports have only the snapshot fingerprint. They can still be refreshed by the proof tools.
    """
    layer = metadata['layer']
    if model_fingerprint(captured, layer) == metadata.get('model_hashes'):
        return True
    if smt_cache.action_of(metadata) == DERIVATION:
        basis = metadata.get('derivation')
        return isinstance(basis, str) and derivation_basis(captured, layer, str(metadata['clause'])) == basis
    before, now = metadata.get('goal_context'), goal_context(captured, layer)
    if before is None or now is None or before['model'] != now['model']:
        return False
    names = metadata.get('clauses') or [metadata['clause']]
    if smt_cache.action_of(metadata) != INITIALIZER:
        if key is None or key.premises != 'listed':
            return before == now
        names = [*names, *key.listed]
    return all(before[kind].get(name) == now[kind].get(name)
               for name in names for kind in ('clauses', 'derivations'))


def goal_binding(captured: dict[str, bytes | None], layer: str, goal: dict) -> dict:
    binding: dict = {'model_hashes': model_fingerprint(captured, layer)}
    if smt_cache.action_of(goal) == DERIVATION:
        binding['derivation'] = derivation_basis(captured, layer, str(goal['clause']))
    else:
        binding['goal_context'] = goal_context(captured, layer)
    return binding


def layer_fingerprint(captured: dict[str, bytes | None], layer: str, *, include_proofs: bool = True) -> dict[str, str | None]:
    manifest_bytes = captured['inference.json']
    assert manifest_bytes is not None
    data = json.loads(manifest_bytes)
    section = dict(layer_section(data, layer))
    if not include_proofs:
        section.pop('proofs', None)
    if layer == 'concrete':
        section.pop('finite', None)
    if layer == 'baseline':
        section.update(model=data['concrete']['model'], module=data['concrete']['module'])
    relevant: dict[str, bytes | None] = {'layer.json': json.dumps(section, sort_keys=True).encode()}
    lemmas = [file for _, file in lemma_library.manifest_files(section)] if section.get('lemmas') else []
    for name in [section['model'], section.get('invariants'), *section.get('proofs', []), *lemmas]:
        if name:
            key = str(Path(name))
            relevant[key] = captured.get(key)
    from .composition import FILE, spec_layer, spec_sources

    if layer == spec_layer(captured.get(FILE)):
        # The split composed into this layer's check: its spec and sources (`decomposition_inputs`).
        names = spec_sources(captured.get(FILE))
        if names:
            relevant[FILE] = captured[FILE]
            relevant.update({name: captured.get(name) for name in names})
    return fingerprint(relevant)


def proof_fingerprint(captured: dict[str, bytes | None], layer: str, proof: str) -> dict[str, str | None]:
    """What a proof check (`check_proof`) of ``proof`` reads: ``layer``'s
    model, clauses and manifest entry, of its attached proofs only ``proof``
    and those that are not one theorem alone (`smt_cache.proof_key`). Another
    proof attached meanwhile leaves it current."""
    data = json.loads(captured['inference.json'] or b'{}')
    # The layer's entry, at the top level or under `sketches` (`layer_section`), edited in place.
    section = layer_section(data, layer)
    kept = [name for name in section.get('proofs', []) if str(Path(name)) == proof
            or smt_cache.proof_key(str(Path(name)), (captured.get(str(Path(name))) or b'').decode()) is None]
    section['proofs'] = kept
    return layer_fingerprint({**captured, 'inference.json': json.dumps(data).encode()}, layer)


def show_option(show: object) -> list[str] | str:
    """A ``show`` argument of `try_proof`, `beam_probe` or `check_temporal`: hypothesis names to expand, or ``"all"``."""
    if show is None:
        return []
    if show != 'all' and (not isinstance(show, list) or not all(isinstance(name, str) for name in show)):
        raise ValueError('show is a list of hypothesis names, or ["all"]')
    return 'all' if show == 'all' or 'all' in show else show


def criterion_inputs(captured: dict[str, bytes | None], kind: str | None = None) -> dict[str, str | None]:
    """What a note binds: the concrete model, which a criterion is chosen
    from and a certification is of; a criterion stays current while the
    agent edits it."""
    manifest_bytes = captured['inference.json']
    assert manifest_bytes is not None
    data = json.loads(manifest_bytes)
    names = [str(Path(data['concrete']['model']))]
    return fingerprint({name: captured.get(name) for name in names})


def snapshot_changed(snapshot: Path, captured: dict[str, bytes | None]) -> bool:
    """Whether a job's copy of its inputs differs from what was captured: a
    changed or removed file, or an observation artifact the checker would read."""
    for name, content in captured.items():
        path = snapshot / name
        if (path.read_bytes() if path.is_file() else None) != content:
            return True
    return any(name not in captured and (snapshot / name).exists() for name in OBSERVATION_ARTIFACTS)


def checker_env(overrides: dict[str, str] | None = None,
                limits: dict[str, float] | None = None) -> dict[str, str]:
    """The checker's environment: this process's, with a caller's budget
    variables. With ``limits``, a stage limit the caller sets (any of
    `LIMITED_ENV`) is capped at the configured one, and one that is not a
    positive number is replaced by it: a caller can run shorter, not longer.
    What the job used is recorded (`job_limits`)."""
    env = os.environ.copy()
    # A limit the caller leaves unset is the configured one.
    env.update({name: f'{value:g}' for name, value in (limits or {}).items()})
    for name, value in (overrides or {}).items():
        if name not in BUDGET_ENV or not isinstance(value, str):
            raise ValueError('env may only set ' + ', '.join(BUDGET_ENV))
        if limits is not None and name in limits:
            value = clamp_minutes(value, limits[name])
        env[name] = value
    env['PYTHONPATH'] = str(REPO / 'src') + os.pathsep + env.get('PYTHONPATH', '')
    # A sandboxed agent's scratch build directory: the service's checkers are
    # never built, nor run, where an agent can write.
    env.pop(SCRATCH_BUILD_ENV, None)
    env.pop(SEARCH_END_ENV, None)
    env.pop(SEARCH_END_MONOTONIC_ENV, None)
    env.pop('INVEIL_DEBUG_FORCE_HANDOFF', None)
    return env


def clamp_minutes(raw: str, maximum: float) -> str:
    try:
        value = float(raw)
    except ValueError:
        value = math.nan
    if not math.isfinite(value) or value <= 0:
        value = maximum
    return f'{min(value, maximum):g}'


def proof_goals(metadata: dict) -> list[str]:
    """The goals' theorems an exported goal's proof proves: its own, or each of a joint goal's."""
    goals = metadata.get('goals')
    if metadata.get('joint') and isinstance(goals, list):
        return [str(goal) for goal in goals]
    header = metadata.get('header')
    found = theorem_name(header) if isinstance(header, str) else None
    return [found] if found is not None else []


_SORRY = re.compile(r"(?<![\w.'])sorry(?![\w'])")
_TACTIC_SEPARATOR = re.compile(r'\s*(?:<;>|;)\s*')


def failed_at(tactic: str, message: dict, probe_line: int, indentation: str) -> str | None:
    """The part of ``tactic`` (its line, then its ``;`` or ``<;>`` step) that ``message`` is at, when it is
    not the whole tactic. ``probe_line`` is the probe point's line, where the tactic's first line is."""
    line, column = message.get('line'), message.get('column')
    rows = tactic.rstrip().split('\n')
    if not isinstance(line, int) or not 0 <= line - probe_line < len(rows):
        return None
    if not isinstance(column, int):
        return None  # Without a column, any step would be a guess.
    row = rows[line - probe_line]
    at = column - len(indentation)
    part, start = row.strip(), 0
    for found in [*_TACTIC_SEPARATOR.finditer(row), None]:
        stop = found.start() if found is not None else len(row)
        if start <= at < stop or found is None:
            part = row[start:stop].strip()
            break
        start = found.end()
    return part if part and part != tactic.strip() else None


def probe_point(proof: str, body_at: int, draft: str) -> str:
    """Where beam_probe tries its tactics: the body line of the draft's last sorry (``proof`` is the draft as
    probed, its last line that sorry), and the body lines of the sorries of ``draft`` (the body as written) it
    leaves open."""
    point = f"body line {proof.count(chr(10)) - proof.count(chr(10), 0, body_at) + 1}"
    code = lex(draft).code
    sorries = [code.count('\n', 0, m.start()) + 1 for m in _SORRY.finditer(code)]
    if len(sorries) > 1:
        many = len(sorries) > 2
        others = ', '.join(str(n) for n in sorries[:-1])
        point += (f' (sorry {len(sorries)} of {len(sorries)}; the sorr{"ies" if many else "y"} at body '
                  f'line{"s" if many else ""} {others} {"are" if many else "is"} left open)')
    return point


def compact_probe(result: dict, proof: str, show: list[str] | str, *, body_at: int = 0,
                  tactics: list[str] | None = None, draft: str | None = None, clauses: set[str] | None = None) -> dict:
    """``result`` of `ProofBeam.probe` for an agent. ``probe_point`` says where the probe point is
    (`probe_point`; ``draft``, the body as written, defaults to ``proof``'s). The probe point's goal (``goal``,
    no tactics) and the goals a candidate leaves are compacted (`goal_text.compact`, brief: no context, ``has``
    and clause types; copies in the conclusion folded). Each candidate is a row: its tactic,
    ``closed``, Lean's first error on one line (``error``, "same as N" for a failure already given) and the
    step of the tactic it is at (``failed_at``), or the goals it leaves (``goals_left``, folding what they share
    with the goal shown before them, "same as candidate N" for goals already given). A warning of a candidate
    that neither closed nor failed is ``warning``. One candidate's row is the reply itself. Long subterms
    repeated across the reply are named once in ``abbreviations``. A draft that does not elaborate gives its
    ``errors``, each at its ``body_line``. ``show="all"`` returns Lean's text as is."""
    if show == 'all':
        return result
    lines = proof.split('\n')
    first_line = proof.count('\n', 0, body_at) + 1
    probe_line = len(lines)
    indentation = lines[-1][:len(lines[-1]) - len(lines[-1].lstrip())]
    out: dict[str, Any] = {'probe_point': probe_point(proof, body_at, proof[body_at:] if draft is None else draft)}
    if 'note' in result:  # Lean's messages were too large for Beam (`proof_beam.OUTPUT_LIMIT_NOTE`).
        out['output_limit'] = result['note']
    if 'diagnostics' in result:
        out['diagnostics'] = result['diagnostics']
    last: dict = {}
    # Each compacted text, by where it is (a dict and its key, or a list and its index), to abbreviate them all.
    texts: list[tuple[Any, Any]] = []

    body = lex(proof[body_at:]).code

    def compacted(text: str, source: str) -> str:
        shown = goal_text.compact(text, proof=source, clauses=clauses, show=show, fold=True, last=last, brief=True)
        return shown.removeprefix('unsolved goals\n')

    if result.get('errors'):
        errors = []
        for message in goal_text.collapse(result['errors'])[0]:
            line = message.get('line')
            brief: dict[str, Any] = ({'body_line': line - first_line + 1}
                                     if isinstance(line, int) and line >= first_line else {})
            if message.get('severity') not in (None, 'error'):
                brief['severity'] = message['severity']
            if message.get('count', 1) > 1:
                brief['count'] = message['count']
            at = brief.get('body_line', probe_line)
            brief['text'] = compacted(message['text'], '\n'.join(body.split('\n')[:at]))
            texts.append((brief, 'text'))
            errors.append(brief)
        out['errors'] = errors
    candidates = result.get('candidates') or []
    tactics = tactics or ['skip'] * max(len(candidates), 1)
    look = tactics == ['skip']
    failures: dict[str, int] = {}
    goals: dict[str, list[tuple[goal_text.ProofScope, str]]] = {}
    rows = []
    for number, (tactic, candidate) in enumerate(zip(tactics, candidates, strict=False), start=1):
        row: dict[str, Any] = {} if look else {'tactic': tactic}
        row['closed'] = candidate.get('closed', False)
        messages = candidate.get('errors') or []
        said_by = [m for m in messages if m.get('severity', 'error') == 'error']
        if said_by:
            said = goal_text.first_line(said_by[0]['text'])
            row['error'] = f'same as {failures[said]}' if said in failures else said
            failures.setdefault(said, number)
            if (part := failed_at(tactic, said_by[0], probe_line, indentation)) is not None:
                row['failed_at'] = part
            if len(said_by) > 1:
                row['more_errors'] = len(said_by) - 1
        elif messages and not row['closed']:
            row['warning'] = goal_text.first_line(messages[0]['text'])
        label = 'goal' if look else 'goals_left' if len(candidates) == 1 else f'candidate {number}'
        left = []
        candidate_code = lex(tactic).code
        candidate_scope = goal_text.ProofScope.read(candidate_code, clauses or ())
        for message in candidate.get('goal_states') or []:
            key = message['text'].strip().removeprefix('unsolved goals\n')
            # Identical Lean states can expose different facts after a candidate rewrites the context.
            prior = goals.setdefault(key, [])
            if earlier := next((label for scope, label in prior if scope == candidate_scope), None):
                left.append(f'same as {earlier}')
                continue
            prior.append((candidate_scope, label))
            left.append(compacted(message['text'], body.rsplit('sorry', 1)[0] + candidate_code))
        left = list(dict.fromkeys(left))
        if left:
            name = 'goal' if look else 'goals_left'
            row[name] = left[0] if len(left) == 1 else left
            texts.extend((row, name) if len(left) == 1 else (left, i)
                         for i, text in enumerate(left) if not text.startswith('same as '))
        rows.append(row)
    abbreviated, legend = goal_text.abbreviate([holder[key] for holder, key in texts])
    for (holder, key), text in zip(texts, abbreviated, strict=True):
        holder[key] = text
    if len(rows) == 1:
        out.update(rows[0])
    elif rows:
        out['candidates'] = rows
    if legend:
        out['abbreviations'] = legend
    return used_abbreviations(out)


def used_abbreviations(reply: dict) -> dict:
    """``reply`` with only the ``abbreviations`` its texts use (or the names those stand for use)."""
    legend = reply.get('abbreviations')
    if not legend:
        return reply
    pending = set(re.findall(r'\$t\d+', json.dumps({k: v for k, v in reply.items() if k != 'abbreviations'},
                                                   ensure_ascii=False, default=str)))
    used: set[str] = set()
    while pending:
        name = pending.pop()
        if name in legend and name not in used:
            used.add(name)
            pending.update(re.findall(r'\$t\d+', legend[name]))
    kept = {name: term for name, term in legend.items() if name in used}
    return {**{k: v for k, v in reply.items() if k != 'abbreviations'}, **({'abbreviations': kept} if kept else {})}


_ASSUMPTION_DECL = re.compile(r"(?<![\w.'])assumption\s*\[\s*([^\]\s]+)\s*\]")


def model_assumptions(model: Path) -> list[str]:
    """The names of the assumptions the model file ``model`` declares, in order (none when it cannot be read)."""
    try:
        return list(dict.fromkeys(_ASSUMPTION_DECL.findall(strip_comments(model.read_text(encoding='utf-8')))))
    except OSError:
        return []


def name_assumptions(value: Any, names: list[str]) -> Any:
    """``value`` (a reply) with each collapsed ``has`` row in its texts naming ``names`` (`goal_text.name_assumptions`)."""
    if not names:
        return value
    if isinstance(value, str):
        return goal_text.name_assumptions(value, names) if 'model assumption' in value else value
    if isinstance(value, list):
        return [name_assumptions(item, names) for item in value]
    if isinstance(value, dict):
        return {key: name_assumptions(item, names) for key, item in value.items()}
    return value


#: The most declaration names an `add_lemma` reply lists; past it, their number (the module's file has them).
LEMMA_NAMES_SHOWN = 20


#: A lemma build error as `module_cache.declaration_error` gives it: ``<file>:<line>:<column>: error: <text>``.
_LEMMA_ERROR = re.compile(r'(?P<file>[^\n]*?):(?P<line>\d+):(?P<column>\d+): error:? ?(?P<text>.*)', re.DOTALL)
#: Per lemma module, the errors a reply shows; the others get a line each (all are in ``details``).
LEMMA_ERRORS_SHOWN = 2
#: A lemma error up to this long is shown whole: a lemma's goal has few hypotheses, and its proof may use any.
LEMMA_ERROR_WHOLE = 1_500


_AUDIT = 'Manual proofs depend on unsupported axioms:'
_AUDITED = re.compile(r'^(\S+) depends on unsupported axioms: \[(.*)\]$', re.MULTILINE)


def audit_error(text: str) -> str | None:
    """The axiom audit's refusal ``text`` (`_AUDIT`, then a line per declaration) as one line naming every
    declaration by its axioms, without its namespace or its auxiliary proofs (``._proof_1``); None for other text."""
    if not text.startswith(_AUDIT):
        return None
    found = _AUDITED.findall(text)
    if not found:
        return 'axiom audit: ' + ' '.join(text.split())
    names = [re.sub(r'\._?proof_\d+(?:_\d+)*$', '', name) for name, _ in found]
    common = os.path.commonprefix([name.rsplit('.', 1)[0] + '.' if '.' in name else '' for name in names])
    if not common.endswith('.') or any(not name.startswith(common) for name in names):
        common = ''
    by_axioms: dict[str, list[str]] = {}
    for name, (_, axioms) in zip(names, found, strict=True):
        listed = by_axioms.setdefault(axioms, [])
        if name[len(common):] not in listed:
            listed.append(name[len(common):])
    return 'axiom audit: ' + '; '.join(f"{', '.join(listed)} depend{'s' if len(listed) == 1 else ''} on {axioms}"
                                       for axioms, listed in by_axioms.items())


def present_lemma_errors(failed: dict[str, list[str]], texts: dict[str, str]) -> tuple[dict, dict]:
    """Lemma build errors (``failed``: per module, `module_cache.declaration_error`'s texts) as try_proof shows
    an attempt's (`proof_attempt.display`): each at its ``line`` and ``column`` in the module's text
    (``texts``), with that line (``source``) and, past `LEMMA_ERROR_WHOLE` characters, the goals in the text
    compacted (`goal_text.compact`); the first `LEMMA_ERRORS_SHOWN` of a module so, the others a line each in the
    second dict returned."""
    shown: dict[str, list] = {}
    other: dict[str, list[str]] = {}
    last: dict = {}
    for name, errors in failed.items():
        text = texts.get(name, '')
        lines = text.split('\n')
        references = lex(text).code
        parsed = []
        audits = []
        for error in errors:
            match = _LEMMA_ERROR.match(error)
            if match is None:
                parsed.append({'text': error})
                continue
            if (audited := audit_error(match['text'].strip())) is not None:
                # At a line of the generated file the audit runs in, not of the module: named by its declarations.
                audits.append({'text': audited})
                continue
            if not match['file'].endswith(f'{name}.lean'):
                parsed.append({'text': f"{match['file']}: {match['text'].strip()}"})
                continue
            at = int(match['line'])
            brief: dict[str, Any] = {'line': at, 'column': int(match['column'])}
            if 1 <= at <= len(lines) and (snippet := lines[at - 1].strip()):
                brief['source'] = goal_text.preview(snippet, chars=160)
            parsed.append({**brief, 'text': match['text'].strip()})
        keep = goal_text.priority([item['text'] for item in parsed], LEMMA_ERRORS_SHOWN)
        shown[name] = [{**item, 'text': item['text'] if len(item['text']) <= LEMMA_ERROR_WHOLE
                        else goal_text.compact(item['text'], proof=references, last=last)}
                       for i, item in enumerate(parsed) if i in keep] + audits
        if rest := [item for i, item in enumerate(parsed) if i not in keep]:
            other[name] = [(f"line {item['line']}: " if 'line' in item else '')
                           + goal_text.preview(next((row for row in item['text'].splitlines() if row.strip()), ''),
                                               chars=160) for item in rest]
    return shown, other


#: What a tool's file-path input (`Workspace.source_file`) says it takes, for ``what``, the inline argument it replaces.
PATH_INPUT = ('A .lean file of yours in this package (package-relative, e.g. .proof-workspace/scratch/x.lean) whose text is '
              'used exactly as {what} would be. Send a first submission inline, in {what}: writing a file first costs '
              'a turn. A file is for a long text you resubmit with a small change, or for a batch a script writes '
              'from a template.')


#: The most characters of JSON one tool reply gives an agent: well below the size at which Claude Code
#: saves a tool result to a file of its own, which the agent would then read back whole.
REPLY_CHARS = 12_000
#: In a reply cut to `REPLY_CHARS`: the items kept of a list, and the characters of a text.
_CUT_ITEMS = 8
#: run_model cuts its own reply (`model_run.bounded`), with room left for the fields that name the whole one.
RUN_MODEL_CHARS = REPLY_CHARS - 1_500
_CUT_TEXT = 600
#: What a cut reply's own content may take: the rest of `REPLY_CHARS` is for its ``reply_cut`` note.
_CUT_ROOM = REPLY_CHARS - 700
#: Fields a cut reply keeps whole, whatever their length: what an item's outcome is and why.
_KEPT_FIELDS = frozenset({'status', 'verdict', 'closed', 'error', 'reason', 'result'})
#: Values of those fields that mark an item as unfinished: such items come first in a cut list.
_UNFINISHED = frozenset({'failed', 'unknown', 'error', 'timeout', 'open', 'uncovered', 'not_proved', 'rejected',
                         'interrupted', 'invalid', 'stale'})


#: In a goal state cut to fit (`cut_text`): hypotheses longer than this are shortened, to `_HYPOTHESIS_HEAD`.
_LONG_HYPOTHESIS = 200
_HYPOTHESIS_HEAD = 150


def _without_trace(text: str) -> str:
    """``text`` without Lean's bare ``(trace)`` placeholder lines, which carry nothing."""
    return '\n'.join(line for line in text.split('\n') if line.strip() != '(trace)')


def cut_text(text: str, chars: int = _CUT_TEXT, *, keep_hypotheses: bool = False) -> str:
    """``text`` in about ``chars`` characters. In a goal state (`goal_text.has_target`) the conclusion, from
    the last ``⊢`` on, is kept (a very long one keeps its start and end); then the longest hypotheses are
    shortened first, each by what the goal is over (never below its name and first `_HYPOTHESIS_HEAD`
    characters). With ``keep_hypotheses``, remaining rows share the room for shorter prefixes before any
    hypotheses are dropped from the middle."""
    text = _without_trace(text)
    if len(text) <= chars:
        return text
    if not goal_text.has_target(text):
        return goal_text.preview(text, lines=12, chars=chars)
    at = 0 if text.startswith('⊢') else text.rindex('\n⊢') + 1
    head, tail = text[:at], text[at:]
    if len(tail) > 4 * chars:
        tail = f'{tail[:3 * chars]}… {len(tail) - 3 * chars - chars // 2} characters omitted …{tail[-(chars // 2):]}'
    room = max(chars - len(tail), 0)
    blocks = [block.text for block in goal_text.parse(head.rstrip('\n'))]
    for i in sorted(range(len(blocks)), key=lambda i: -len(blocks[i])):
        over = sum(len(block) + 1 for block in blocks) - room
        if over <= 0 or len(blocks[i]) <= _LONG_HYPOTHESIS:
            break
        # Only as much as the goal is over its room, and never below its head.
        flat = ' '.join(blocks[i].split())
        keep = max(_HYPOTHESIS_HEAD, len(flat) - over - 40)
        if keep < len(flat):
            blocks[i] = f'{flat[:keep]}… ({len(flat) - keep} characters omitted)'
    # Expanded clause and inferred types can fill a single attempt. Give every row a
    # type prefix before dropping any, when the remaining budget has room for those prefixes.
    if keep_hypotheses and sum(len(block) + 1 for block in blocks) > room:
        width = room // max(1, len(blocks)) - 1
        if width >= 32:
            blocks = [block if len(block) <= width else ' '.join(block.split())[:width - 1] + '…' for block in blocks]
    # Still too long with every long hypothesis shortened: drop hypotheses from the middle.
    dropped = 0
    while sum(len(block) + 1 for block in blocks) > room and len(blocks) > 2:
        blocks.pop(len(blocks) // 2)
        dropped += 1
    if dropped:
        blocks.insert(len(blocks) // 2, f'… {dropped} hypotheses omitted')
    return '\n'.join(blocks) + '\n' + tail


def _unfinished(item: Any) -> bool:
    """Whether ``item`` reports an unfinished outcome: a failed, unknown, open … status, ``closed`` false, an error."""
    if not isinstance(item, dict):
        return False
    return (item.get('closed') is False or bool(item.get('error'))
            or any(isinstance(item.get(key), str) and item[key] in _UNFINISHED for key in (*_KEPT_FIELDS, 'proof')))


def _shrunk(value: Any) -> Any:
    """``value`` cut: each list to `_CUT_ITEMS` items, unfinished ones (`_unfinished`) first, and each text to
    about `_CUT_TEXT` characters (`cut_text`), but the outcome fields (`_KEPT_FIELDS`), which stay whole."""
    if isinstance(value, str):
        return cut_text(value)
    if isinstance(value, list):
        order = sorted(range(len(value)), key=lambda i: not _unfinished(value[i]))
        kept = [_shrunk(value[i]) for i in order[:_CUT_ITEMS]]
        return kept + ([f'… {len(value) - _CUT_ITEMS} more items'] if len(value) > _CUT_ITEMS else [])
    if isinstance(value, dict):
        return {key: item if key in _KEPT_FIELDS and isinstance(item, str) else _shrunk(item)
                for key, item in value.items()}
    return value


def _outline(value: dict) -> dict:
    """``value``'s scalars, with each list or object named by its size."""
    return {key: item if not isinstance(item, (list, dict)) else
            f'{len(item)} items' if isinstance(item, list)
            else 'object with keys ' + goal_text.preview(', '.join(map(str, item)), chars=300)
            for key, item in value.items()}


def _smt_key_parts(reply: dict) -> dict:
    """An `smt_results` page past the cap: every row not proven, whole; the proven rows by name
    (``action/target``), or only counted when the names do not fit."""
    rows = reply.get('rows')
    if not isinstance(rows, list):
        return reply
    proven = [row for row in rows if isinstance(row, dict) and row.get('result') == 'proven']
    rest = [row for row in rows if not (isinstance(row, dict) and row.get('result') == 'proven')]
    shown = {**{k: v for k, v in reply.items() if k != 'rows'}, 'rows': rest, 'proven_rows': len(proven)}
    names = [f"{row.get('action')}/{row.get('target')}" for row in proven]
    if len(json.dumps({**shown, 'proven': names}, ensure_ascii=False, default=str)) <= _CUT_ROOM:
        shown['proven'] = names
    return shown


def _fold_shared(text: str, previous: str, label: str) -> str:
    """Goal state ``text`` without the hypotheses it shares, word for word, with ``previous``: one line
    names them, and where they are shown (``label``)."""
    if not (goal_text.has_target(text) and goal_text.has_target(previous)):
        return text
    seen = {block.text for block in goal_text.parse(previous) if block.kind == 'hypothesis'}
    rows: list[str] = []
    shared: list[str] = []
    for block in goal_text.parse(text):
        if block.kind == 'hypothesis' and block.text in seen:
            shared.extend(block.names)
            continue
        rows.append(block.text)
    if not shared:
        return text
    first = next((i for i, row in enumerate(rows) if not row.startswith(('… ', 'case ', 'unsolved goals'))
                  and ':' in row.split('\n')[0]), len(rows) - 1)
    rows.insert(first, f'… {goal_text.preview(", ".join(shared), chars=200)} as in {label}')
    return '\n'.join(rows)


def _attempts_key_parts(reply: dict) -> dict:
    """A single attempt keeps its diagnostics, shortened to fit. A batch keeps the first error, first goal state
    and ``details`` file of each open attempt and the ``failure_id`` of each closed attempt. Those texts are
    whole when the reply then fits; else only the excess is cut, spread over them by length (`cut_text`)."""
    results = reply.get('results')

    def view(chars: Callable[[int], int] | None) -> dict:
        if not isinstance(results, list):
            if chars is None:
                return reply
            single = reply.copy()
            for key in ('errors', 'goal_states', 'warnings'):
                if key in reply:
                    single[key] = [{**m, 'text': cut_text(m['text'], chars(len(m['text'])), keep_hypotheses=True)}
                                   for m in reply[key]]
            return used_abbreviations(single)
        closed = [item.get('failure_id') for item in results if isinstance(item, dict) and item.get('closed')]
        failed = []
        previous: tuple[str, str] | None = None
        for item in results:
            if not isinstance(item, dict) or item.get('closed'):
                continue
            brief = {key: item[key] for key in ('failure_id', 'closed', 'timed_out', 'error', 'build', 'sorry',
                                                'details') if key in item}
            for key in ('errors', 'goal_states'):
                if item.get(key):
                    first = item[key][0]
                    text = _without_trace(first.get('text', ''))
                    if key == 'errors':
                        # Each failure's first error lists only what differs from the first failure's, shown whole.
                        if previous is None:
                            previous = (str(item.get('failure_id')), text)
                        else:
                            text = _fold_shared(text, previous[1], f'failure {previous[0]}')
                    brief[key[:-1]] = {**{k: v for k, v in first.items() if k != 'text'},
                                       'text': text if chars is None else cut_text(text, chars(len(text)))}
                    if len(item[key]) > 1 or item.get(f'other_{key}'):
                        brief[f'more_{key}'] = len(item[key]) - 1 + len(item.get(f'other_{key}', []))
            failed.append(brief)
        return {**{k: v for k, v in reply.items() if k != 'results'}, 'not_closed': failed, 'closed': closed}

    whole = view(None)
    excess = len(json.dumps(whole, ensure_ascii=False, default=str)) - _CUT_ROOM
    if excess <= 0:
        return whole
    # Cut only the excess, spread over the texts in proportion to their length.
    if isinstance(results, list):
        texts = [brief[key]['text'] for brief in whole['not_closed'] for key in ('error', 'goal_state') if key in brief]
    else:
        texts = [m['text'] for key in ('errors', 'goal_states', 'warnings') for m in whole.get(key, [])]
    total = sum(map(len, texts)) or 1
    return view(lambda length: max(_CUT_TEXT, length - math.ceil(excess * 1.1 * length / total)))


#: Tools whose reply is cut only past `UNCUT_CHARS`, not `REPLY_CHARS`: a probe's goal, cut, is read back from the
#: file in several turns.
UNCUT = frozenset({'beam_probe'})
#: The most characters of an `UNCUT` tool's reply (Lean's raw text with show=all, say): past it, cut as any reply.
UNCUT_CHARS = 4 * REPLY_CHARS
#: Per tool, the key parts of a reply past the cap (`cap_reply`), before any generic cut.
KEY_PARTS: dict[str, Callable[[dict], dict]] = {'smt_results': _smt_key_parts, 'try_proof': _attempts_key_parts}


def cap_reply(result: Any, tool: str, root: Path, package: Path) -> Any:
    """``result`` as it is when its JSON has at most `REPLY_CHARS` characters; otherwise the whole reply,
    indented, in a file under ``root``, and its key parts (`KEY_PARTS`, then `_shrunk`, then `_outline`, each
    while still too long) naming the file under ``reply_cut``."""
    if not isinstance(result, dict):
        return result

    def size(value: Any) -> int:
        return len(json.dumps(value, ensure_ascii=False, default=str))

    whole = size(result)
    if whole <= (UNCUT_CHARS if tool in UNCUT else REPLY_CHARS):
        return result
    path = root / 'replies' / f'{tool}-{uuid.uuid4().hex[:8]}.json'
    safe_io.write_text(package, path, json.dumps(result, indent=1, ensure_ascii=False, default=str) + '\n')
    cut = {'chars': whole, 'full_reply': str(path.relative_to(package)),
           'note': 'key parts only; grep full_reply or read_artifact(name=full_reply, find=...)'}
    shown = KEY_PARTS[tool](result) if tool in KEY_PARTS else result
    if size(shown) > _CUT_ROOM:
        shown = _shrunk(shown)
    if size(shown) > _CUT_ROOM:
        shown = _outline(shown)
    return {**shown, 'reply_cut': cut}


#: The draft shape beam_probe takes, as its refusals show it.
PROBE_SHAPE = ('a draft whose last line is a sorry indented like the tactics before it, e.g. '
               '"by\\n  intro h\\n  cases h\\n  sorry" (or "  · sorry")')


#: What beam_probe says of a draft that ends by leaving several goals to sorry.
SEVERAL_GOALS = ('several goals remain here, and a probe point is one goal: close the others first and end with '
                 'the one to probe on a line of its own, e.g. "  case b => sorry\\n  case a =>\\n    sorry" '
                 '(a is probed), or "  · sorry"')


def probe_draft(text: str) -> tuple[list[str], str]:
    """The lines of ``text``, a beam_probe draft, with its final sorry alone on its line, and that line's
    indentation. Taken as written: a trailing `done` after the sorry, `· sorry` (the bullet keeps its own
    line), `tac; sorry`, and an unindented last sorry (indented like the line before it). A last
    `all_goals sorry` or `any_goals sorry` is refused with what to write instead: it leaves several goals."""
    lines = text.rstrip().split('\n')
    if len(lines) > 1 and lines[-1].strip() == 'done':
        lines.pop()
    last = lines[-1]
    if re.fullmatch(r'[ \t]*(?:all_goals|any_goals)[ \t]+sorry', last):
        raise ValueError(f'beam_probe tries tactics at one goal, and {SEVERAL_GOALS}')
    if (found := re.fullmatch(r'([ \t]*)(·|\.)[ \t]+sorry', last)) is not None:
        lines[-1:] = [found[1] + found[2], found[1] + '  sorry']
    elif (found := re.fullmatch(r'([ \t]*)(\S.*?)[ \t]*;[ \t]*sorry', last)) is not None:
        lines[-1:] = [found[1] + found[2], found[1] + 'sorry']
    elif last == 'sorry' and len(lines) > 1:
        before = next((line for line in reversed(lines[:-1]) if line.strip()), '')
        indentation = before[:len(before) - len(before.lstrip())]
        if before.rstrip().endswith('by') or not indentation:
            indentation += '  '
        lines[-1] = indentation + 'sorry'
    anchor = re.fullmatch(r'([ \t]+)sorry', lines[-1])
    if anchor is None:
        problem = ('it has no sorry: try_proof checks a complete body' if 'sorry' not in text
                   else 'its last line is ' + repr(last.strip()[:80]))
        raise ValueError(f'beam_probe tries tactics at the draft\'s final sorry, and {problem}. Give {PROBE_SHAPE}, '
                         'or omit body to probe the exported draft')
    return lines, anchor[1]


def compact_premises(view: dict) -> dict:
    """An `open_goals` page with each goal's latest-attempt premises said once per group: a group whose goals
    all had the same premises gets them under ``premises_by_group``; one whose goals differ gets "varies"
    (`open_goals` with premises=true lists them per goal)."""
    groups = view.get('groups')
    if not isinstance(groups, dict):
        return view
    shared: dict[str, object] = {}
    compact: dict[str, list] = {}
    for name, goals in groups.items():
        found = [goal.get('latest_attempt', {}).get('premises') for goal in goals
                 if isinstance(goal.get('latest_attempt'), dict) and 'premises' in goal['latest_attempt']]
        if found:
            shared[name] = found[0] if all(item == found[0] for item in found) else 'varies: open_goals premises=true'
        compact[name] = [{**goal, 'latest_attempt': {k: v for k, v in goal['latest_attempt'].items() if k != 'premises'}}
                         if isinstance(goal.get('latest_attempt'), dict) else goal for goal in goals]
    return {**view, 'groups': compact, **({'premises_by_group': shared} if shared and not selection_off() else {})}


def _joint_hints(goals: Iterable[tuple[str, str]]) -> dict:
    """Suggest a joint export for distinct, hand-provable clauses visible in this reply."""
    by_action: dict[str, dict[str, None]] = {}
    for action, clause in goals:
        if action and action != DERIVATION and clause and clause != IMPLICIT_CLAUSE:
            by_action.setdefault(action, {})[clause] = None
    lines = [f"{action} ({', '.join(clauses)}): consider export_goal(…, joint=true)"
             for action, clauses in by_action.items() if len(clauses) >= 2]
    return {'joint_hints': lines} if lines else {}


def compact_certificate(view: dict) -> dict:
    """A `certificate` reply as the tool gives it: the actions with goals that have no entry, actions whose open
    goals are the same sharing one key (``"A, B"``), without per-action covered counts (``covered`` is the
    total) and with ``invalidated`` as each clause's changed premises, when any changed; ``covered_actions``
    counts the others."""
    actions = view.get('actions')
    if not isinstance(actions, dict):
        return view
    open_pairs: list[tuple[str, str]] = []
    shared: dict[str, tuple[list[str], dict]] = {}
    for name, entry in actions.items():
        if not entry.get('uncovered'):
            continue
        attached = {row['clause'] for row in entry.get('attached_pending', [])}
        open_pairs.extend((name, clause) for clause in entry['uncovered'] if clause not in attached)
        shown = {key: value for key, value in entry.items() if key not in ('covered', 'invalidated')}
        if any(item.get('changed_premises') or item.get('moved_premises') for item in entry.get('invalidated') or []):
            shown['invalidated'] = {
                item['clause']: item['changed_premises'] if not item.get('moved_premises') else
                {'changed_premises': item['changed_premises'], 'moved_premises': item['moved_premises']}
                for item in entry['invalidated']}
        names, _ = shared.setdefault(json.dumps(shown, sort_keys=True), ([], shown))
        names.append(name)
    rest = {key: value for key, value in view.items() if key != 'actions'}
    return {**rest, 'covered_actions': len(actions) - sum(len(names) for names, _ in shared.values()),
            'actions': {', '.join(names): shown for names, shown in shared.values()}, **_joint_hints(open_pairs)}


def compact_open_goals(view: dict) -> dict:
    """An `open_goals` page as the tool gives it: each goal without its group's own key, without
    ``current`` when it is true, and with ``export: "latest_attempt"`` when the export is the latest attempt's
    goal and needs no regeneration."""
    groups = view.get('groups')
    if not isinstance(groups, dict):
        return view
    own = 'action' if view.get('group_by') == 'action' else 'clause'

    def row(goal: dict) -> dict:
        out = {key: value for key, value in goal.items() if key != own}
        latest, export = out.get('latest_attempt'), out.get('export')
        if isinstance(latest, dict):
            if latest.get('current') is True:
                out['latest_attempt'] = {key: value for key, value in latest.items() if key != 'current'}
            if (isinstance(export, dict) and export.get('regenerate') is False
                    and (export.get('job_id'), export.get('failure_id')) == (latest.get('job_id'), latest.get('failure_id'))):
                out['export'] = 'latest_attempt'
        return out

    hints = _joint_hints((goal['action'], goal['clause']) for goals in groups.values() for goal in goals
                         if goal.get('status') != 'attached_pending')
    return {**view, 'groups': {name: [row(goal) for goal in goals] for name, goals in groups.items()}, **hints}


#: What an export reply says of a regenerated statement (`_regenerated`): how long it took, and how, are in the
#: job's ``regenerated/<failure_id>.json``.
_REGENERATED_SHOWN = ('note', 'inputs')


def _brief_regenerated(item: dict) -> dict:
    """An exported goal ``item`` with only `_REGENERATED_SHOWN` of its ``regenerated`` record."""
    if not isinstance(item.get('regenerated'), dict):
        return item
    return {**item, 'regenerated': {k: v for k, v in item['regenerated'].items() if k in _REGENERATED_SHOWN}}


def compact_exports(reply: dict) -> dict:
    """An `export_goal` reply as the tool gives it (`_brief_regenerated`). A batch whose goal files are each
    ``<failure_id>.lean`` in one directory gives that directory once (``goal_dir``) and each goal as a row
    ``[failure_id, action, clause]`` (its status after them when it has one); a ``regenerated`` record the goals
    share once (with the ``goals`` it is of, when not all), ``body_from`` (each goal whose proof attached before
    gave its body), and ``errors`` (each goal not exported)."""
    results = reply.get('results')
    if not isinstance(results, list):
        return _brief_regenerated(reply)
    results = [_brief_regenerated(item) for item in results]
    exported = [item for item in results if 'error' not in item]
    folders = {str(Path(item['artifact']).parent) for item in exported if isinstance(item.get('artifact'), str)}
    if (len(results) < 2 or len(folders) != 1
            or any(item.get('artifact') != f"{next(iter(folders))}/{item.get('failure_id')}.lean" for item in exported)):
        return {**reply, 'results': results}
    out: dict[str, Any] = {key: value for key, value in reply.items() if key != 'results'}
    out['goal_dir'] = next(iter(folders))
    out['goals'] = [[item.get('failure_id'), item.get('action'), item.get('clause')]
                    + ([item['status']] if item.get('status') is not None else []) for item in exported]
    groups: dict[str, tuple[dict, list[str]]] = {}
    for item in exported:
        if 'regenerated' in item:
            groups.setdefault(json.dumps(item['regenerated'], sort_keys=True),
                              (item['regenerated'], []))[1].append(item['failure_id'])
    shared = [record if len(ids) == len(exported) else {**record, 'goals': ids} for record, ids in groups.values()]
    if shared:
        out['regenerated'] = shared[0] if len(shared) == 1 else shared
    if carried := {item['failure_id']: item['body_from'] for item in exported if item.get('body_from')}:
        out['body_from'] = carried
    if failed := [item for item in results if 'error' in item]:
        out['errors'] = failed
    return out


#: The tools whose replies carry each attempt's ``timing``, which goes to `TIMING_LOG` instead of the agent.
TIMED_TOOLS = frozenset({'beam_probe', 'try_proof'})
#: An attempt's wait for a slot from which its reply shows it (`CheckerService._trim_attempts`).
QUEUE_SHOWN_MS = 5_000
#: Below the workspace, the log of proof attempts' timing (`CheckerService._log_timing`), a JSON line each.
TIMING_LOG = 'proof-timing.jsonl'


#: The tools whose reply is a check's summary (`summarize`), shown by `compact_check_reply`.
CHECK_REPLY_TOOLS = frozenset({'check', 'check_premises', 'continue_check', 'inspect_check'})
#: What a row of a check reply's ``unresolved`` holds.
UNRESOLVED_COLUMNS = 'failure_id, action, clause, status, then any of kind, cached_from, count, previews, layer'


def _default_kind(group: Any, kind: Any) -> bool:
    """Whether ``kind`` is what an invariant check's goal of action ``group`` always is, so that a row leaves it
    out: an initializer's goal is its initiation, a derivation's its derivation, an action's its preservation."""
    return kind == {'initializer': 'initiation', 'derive': 'derivation'}.get(group, 'preservation')


#: The error line a check gives for its goals not proven, which ``unresolved_count`` says already.
_UNDISCHARGED = re.compile(r'(\d+) verification conditions? could not be discharged automatically')


def compact_check_reply(reply: Any) -> Any:
    """A check's summary as the tool gives it; the job's ``summary.json`` and its full result keep every field.

    - Each goal not proven is a row (`UNRESOLVED_COLUMNS`, given before the rows) without its empty fields, its
      kind when its action's default (`_default_kind`), or the solver's reasons for ``unknown`` when
      ``diagnostic_preview`` gives them.
    - ``smgmt_candidates`` that are rows already are named by their ids ("all unresolved" when they are all).
    - No zero ``counts``, no error line that only counts the goals not proven, no temporary ``model`` path, and
      no ``delta`` when there was no earlier result to compare with."""
    if not isinstance(reply, dict):
        return reply
    out = dict(reply)
    goals = out.get('unresolved')
    if isinstance(goals, list) and goals and all(isinstance(goal, dict) and 'id' in goal for goal in goals):
        rows = []
        for goal in goals:
            rest = {key: value for key, value in goal.items()
                    if key not in ('id', 'group', 'clause', 'status') and value not in ('', None, [], {})
                    and not (key == 'kind' and _default_kind(goal.get('group'), value))}
            if rest.get('diagnostic_preview') and str(rest.get('example_preview', '')).strip().startswith('Reasons for'):
                del rest['example_preview']
            rows.append([goal.get('id'), goal.get('group'), goal.get('clause'), goal.get('status')]
                        + ([rest] if rest else []))
        ids = {(goal.get('group'), goal.get('clause')): goal.get('id') for goal in goals}
        candidates = out.get('smgmt_candidates')
        if isinstance(candidates, list) and candidates and all(
                isinstance(c, dict) and (c.get('action'), c.get('clause')) in ids for c in candidates):
            named = [ids[(c['action'], c['clause'])] for c in candidates]
            out['smgmt_candidates'] = ('all unresolved' if set(named) == set(ids.values())
                                       and not out.get('unresolved_omitted') else named)
        # The columns before the rows they name.
        out = _before(out, 'unresolved', 'unresolved_columns', UNRESOLVED_COLUMNS)
        out['unresolved'] = rows
        out.update(_joint_hints((g['group'], g['clause']) for g in goals
                                if g.get('group') and g.get('clause') and not g.get('layer')
                                and _default_kind(g['group'], g.get('kind'))))
    if isinstance(out.get('counts'), dict):
        out['counts'] = {status: count for status, count in out['counts'].items() if count != 0}
    if isinstance(out.get('errors'), list):
        out['errors'] = [error for error in out['errors'] if not (
            isinstance(error, str) and (found := _UNDISCHARGED.fullmatch(error.strip()))
            and int(found[1]) == out.get('unresolved_count'))]
        if not out['errors']:
            del out['errors']
    if isinstance(out.get('model'), str) and '/inveil-check-' in out['model']:
        del out['model']
    if isinstance(out.get('delta'), dict) and out['delta'].get('comparison_available') is False:
        del out['delta']
    return out


def _before(value: dict, key: str, new_key: str, new_value: Any) -> dict:
    """``value`` with ``new_key`` set to ``new_value`` just before ``key``."""
    out: dict = {}
    for name, item in value.items():
        if name == key:
            out[new_key] = new_value
        if name != new_key:
            out[name] = item
    return out


def one_line(text: str, limit: int = 160) -> str:
    """The first line of ``text``, cut to ``limit`` characters: a cause to show where the whole text is in a file."""
    line = next((part.strip() for part in text.splitlines() if part.strip()), '')
    return line if len(line) <= limit else line[:limit - 1].rstrip() + '…'


def joint_body(body: str, *, joint: bool) -> str:
    """A proof body as it follows its statement. A joint goal's `case` lines parse only below its `by`: a body
    that starts on the `by`'s line with `case` or `unveil_named` is moved to the next line."""
    first = body.lstrip(' \t')
    if not joint:
        return body if body[:1].isspace() else ' ' + body
    if not body.startswith('\n') and re.match(r'(case|unveil_named)(?![\w\'])', first):
        return '\n  ' + first
    return body if body[:1].isspace() else ' ' + body


def keeps_statement(text: str, metadata: dict) -> bool:
    """Whether an exported goal's proof ``text`` keeps the goal's statement: a theorem's, up to its
    `:=`; a joint goal's command (`prove_veil_invariant_goals`), up to its `by`."""
    header = metadata['header']
    return text.startswith(header if metadata.get('joint') else header + ' :=')


def proof_batch_ids(single: str | None, ids: object, *, unique: bool = True) -> list[str]:
    if single is not None:
        raise ValueError('provide a single goal or a batch, not both')
    if not isinstance(ids, list) or not 1 <= len(ids) <= MAX_PROOF_BATCH:
        raise ValueError(f'a proof batch needs 1 to {MAX_PROOF_BATCH} goals')
    if any(not isinstance(fid, str) or not re.fullmatch(r'[a-f0-9]{16}', fid) for fid in ids):
        raise ValueError('invalid goal ID')
    if unique and len(set(ids)) != len(ids):
        raise ValueError('duplicate goal IDs')
    return ids


def attempt_slots(env: dict[str, str] | os._Environ | None = None) -> int:
    """How many proof requests and Beam sessions one service runs at once:
    `proof_attempt.PARALLEL_ENV`, else `proof_attempt.DEFAULT_PARALLEL`."""

    raw = (os.environ if env is None else env).get(proof_attempt.PARALLEL_ENV, '')
    try:
        return max(1, int(raw)) if raw.strip() else proof_attempt.DEFAULT_PARALLEL
    except ValueError:
        return proof_attempt.DEFAULT_PARALLEL


def configured_limits(env: dict[str, str] | os._Environ | None = None) -> dict[str, float]:
    """The stage limits of this process's environment (the driver's, for a daemon)."""
    return {CHECK_MINUTES_ENV: minutes_from_env(CHECK_MINUTES_ENV, DEFAULT_CHECK_MINUTES, env=env),
            COMPILE_MINUTES_ENV: minutes_from_env(COMPILE_MINUTES_ENV, DEFAULT_COMPILE_MINUTES, env=env),
            INVARIANT_MINUTES_ENV: minutes_from_env(INVARIANT_MINUTES_ENV, DEFAULT_INVARIANT_MINUTES, env=env),
            CRITERION_EVIDENCE_MINUTES_ENV: minutes_from_env(CRITERION_EVIDENCE_MINUTES_ENV,
                                                             DEFAULT_CRITERION_EVIDENCE_MINUTES, env=env)}


def check_seconds(env: dict[str, str]) -> float:
    """The time limit of one check, in seconds, in a job's own environment."""
    return minutes_from_env(CHECK_MINUTES_ENV, DEFAULT_CHECK_MINUTES, env=env) * 60


def job_limits(env: dict[str, str]) -> dict:
    """The limits a job ran with, as its record keeps them."""
    limits: dict = {'check_minutes': check_seconds(env) / 60}
    limits.update(invariant_minutes=minutes_from_env(INVARIANT_MINUTES_ENV, DEFAULT_INVARIANT_MINUTES, env=env),
                  compile_minutes=compilation_seconds(env) / 60)
    if env.get('INVEIL_CHECK_PURPOSE'):
        limits['purpose'] = env['INVEIL_CHECK_PURPOSE']
    if env.get('INVEIL_AUTO_SESSION'):
        limits['auto_session'] = env['INVEIL_AUTO_SESSION']
    if env.get(STAGE_RUN_ENV):
        limits['stage_run'] = env[STAGE_RUN_ENV]
    return limits


class JobLimit:
    """How many checks may run at once, shared by every package of a daemon."""

    def __init__(self, limit: int = MAX_CONCURRENT_CHECKS) -> None:
        self.limit = limit
        self.tasks: set[asyncio.Task] = set()

    def full(self) -> bool:
        self.tasks = {task for task in self.tasks if not task.done()}
        return len(self.tasks) >= self.limit

    def add(self, task: asyncio.Task) -> None:
        self.tasks.add(task)
        task.add_done_callback(self.tasks.discard)


def parse_output(data: bytes | bytearray) -> dict | None:
    """The result the CLI printed: all of its stdout, or the last JSON document in it."""
    text = data.decode('utf-8', errors='replace').strip()
    for start in [0, *(m.start() + 1 for m in re.finditer(r'\n\{', text))]:
        try:
            value = json.loads(text[start:])
        except ValueError:
            continue
        if isinstance(value, dict):
            return value
    return None


async def open_pipe() -> tuple[int, asyncio.StreamReader, asyncio.BaseTransport]:
    """A pipe for the checker's stdout that this service, not the subprocess
    transport, owns: waiting for the process then does not wait for every
    descendant holding the write end, and closing it ends the read."""
    read_end, write_end = os.pipe()
    stream = asyncio.StreamReader()
    transport, _ = await asyncio.get_running_loop().connect_read_pipe(
        lambda: asyncio.StreamReaderProtocol(stream), os.fdopen(read_end, 'rb', buffering=0))
    return write_end, stream, transport


#: Job tasks already told to stop. A second cancel would interrupt the job's
#: own cleanup, which records the run.
_STOPPING: weakref.WeakSet[asyncio.Task] = weakref.WeakSet()


def cancel_job(task: asyncio.Task) -> None:
    """Cancel a job's task, once: every later caller just awaits that end."""
    if not task.done() and task not in _STOPPING:
        _STOPPING.add(task)
        task.cancel()


async def finish(awaitable: Any) -> bool:
    """Await ``awaitable`` to its end even if this task is cancelled
    meanwhile, so that a job's cleanup and record are never cut short; returns
    whether a cancel was held back (the caller raises it once it is done)."""
    inner = asyncio.ensure_future(awaitable)
    held = False
    while True:
        try:
            await asyncio.shield(inner)
            return held
        except asyncio.CancelledError:
            if inner.done():
                raise
            held = True


async def read_stream(stream: asyncio.StreamReader, sink: bytearray) -> None:
    while chunk := await stream.read(1 << 16):
        sink += chunk


def component_check_progress(path: Path) -> dict:
    """Status before the ordinary invariant check starts reporting its goals."""
    try:
        data = json.loads(path.read_bytes())
    except (OSError, ValueError):
        return {}
    if isinstance(data, dict) and data.get('phase') in (
            'elaborating_model', 'preparing_component_obligations',
            'checking_component_obligations', 'composing_component_proofs'):
        return {'phase': data['phase'], 'composition_progress': data}
    return {}


async def stop_process(process: asyncio.subprocess.Process) -> None:
    # This is an isolated, disposable checker group. Kill it once, including
    # descendants if the CLI already exited (e.g. after a subprocess timeout).
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    except PermissionError:
        # macOS answers EPERM, not ESRCH, for a group whose only member is
        # the exited but not yet reaped leader. Anything else is a real error.
        try:
            await asyncio.wait_for(process.wait(), 1)
        except asyncio.TimeoutError:
            raise PermissionError(f"cannot kill checker process group {process.pid}") from None
    await process.wait()


def basic_check_workers(env: dict[str, str], runs: list[BasicCheckRun]) -> dict[str, int]:
    """The search workers of each of a submission's basic checks, by mode: the
    bfs gets the machine's workers (`simulation.worker_count`: an operator's
    ``INVEIL_CHECK_WORKERS``, else the cores) less one for each other check,
    and at least one; every other check one. The bfs is the check whose result
    depends on its speed (it must close within its limit), and an author's own
    run of it has every worker: the judge's record of it should be as fast."""
    others = sum(run.mode != 'bfs' for run in runs)
    total = worker_count(env)
    return {run.mode: max(1, total - others) if run.mode == 'bfs' else 1 for run in runs}


def recorded_outcome(state: dict, payload: dict) -> dict:
    """A record's outcome (`ledger.outcome`). An error that is the check's own
    verdict, from a checker that exited normally having decided every
    obligation, also says how many it left undischarged (``undischarged``):
    a run on the same inputs ends the same way, unlike one the checker's
    process, Lean or the service failed."""

    found = outcome(payload)
    left = undischarged(payload) if state['state'] == 'error' and state.get('exit_code') in (0, 1) else None
    if left:
        found['undischarged'] = left
    return found


def profile_instance(path: Path) -> list[str] | None:
    """The sorts and theory an abstract_model profile runs on, as written,
    when it is a plain ``#model_check {sorts} {theory}``
    (`validation.generated_profile`); None for any other profile."""
    try:
        found = generated_profile(path.read_text(encoding='utf-8'))
    except (OSError, UnicodeError):
        return None
    return list(found) if found is not None else None


def ran_scope(refine: dict, payload: dict, inputs: dict[str, str | None] | None) -> dict:
    """What a bfs, walk or abstract_model run ran (a record's ``ran``): its
    file and that file's hash as the run read it, the instance and theory,
    and its bounds, as the run's result reports them (`search_scope`: the
    instance, as Lean prints it, and the Config's bounds); for an
    abstract_model check, the instance its profile writes, when it is a plain
    `#model_check` (None for any other profile: its file says)."""
    nested, reported = payload.get('result'), payload.get('budget')
    inner = nested if isinstance(nested, dict) else {}
    budget = reported if isinstance(reported, dict) else {}
    source = refine.get('source')
    ran: dict = {'source': source, 'source_sha': (inputs or {}).get(source) if source else None}
    if refine['mode'] == 'abstract_model':
        found = refine.get('profile_instance')
        ran.update(instance=found[0] if found else None, theory=found[1] if found else None)
        return ran
    found_scope = inner.get('search_scope')
    scope: dict = found_scope if isinstance(found_scope, dict) else {}
    found_config = scope.get('config')
    config: dict = found_config if isinstance(found_config, dict) else {}
    instance = scope.get('finiteInstantiation')
    ran['instance'] = instance if isinstance(instance, str) else None
    if refine['mode'] == 'bfs':
        # 0: no depth bound; the search must close.
        ran['depth'] = config.get('maxDepth') if type(config.get('maxDepth')) is int else None
    else:
        limit = budget.get('time_limit_seconds')
        ran['minutes'] = limit / 60 if isinstance(limit, (int, float)) else None
        ran['max_steps'] = config.get('maxSteps') if type(config.get('maxSteps')) is int else None
    return ran


def record_check(kind: str, layer: str, action: str | None, timeout: int | None, max_seconds: float | None,
                 refine: dict | None, payload: dict, inputs: dict[str, str | None] | None = None,
                 incremental: bool = False, rerun_unknown: bool = False,
                 premises: bool = False, proof: bool = False) -> dict:
    """What a record says was run: the parameters the checker actually used,
    where its result reports them (walk seed and limit, BMC depth, classify
    depth), and for a bfs, walk or abstract_model check, what it ran
    (`ran_scope`, with the hash its ``inputs`` give its file).
    ``layer`` is an invariant check's layer.

    A BMC run's ``depth`` is the bound its result reports having checked to.
    A run that reports none (stopped by a time limit, or failed) records the
    depth it was asked for as ``depth_requested``, and as ``depth`` only the
    depth it reports having reached, if any.

    An incremental invariant check says ``mode: incremental`` (and whether it
    ran undecided goals again): it reused earlier results (`smt_cache`), and
    no gate takes it for the layer's check (`stages.whole_check`); a check of
    picked premises (`check_premises`) says ``mode: premises``, and one of
    an attached proof alone (`check_proof`) ``mode: proof``, likewise. A
    check that took the layer's certificate says how many of its entries it
    took as proven from records instead of proving them again (``reused``,
    `smt_cache.certify`'s ``reused_replays``): a gate takes only one with
    none (`stages.base.reused_nothing`)."""
    check: dict = {'kind': kind, 'timeout': timeout, 'max_seconds': max_seconds}
    if kind == 'invariants':
        check.update(layer=layer, action=action)
        counts = payload.get('certificate')
        if isinstance(counts, dict) and type(counts.get('reused_replays')) is int:
            check['reused'] = counts['reused_replays']
        if incremental:
            check.update(mode=INCREMENTAL, rerun_unknown=rerun_unknown)
        if premises:
            check.update(mode=PREMISES)
        if proof:
            check.update(mode=PROOF)
    if refine is not None:
        nested, reported = payload.get('result'), payload.get('budget')
        inner = nested if isinstance(nested, dict) else {}
        budget = reported if isinstance(reported, dict) else {}
        given, defaults = refine['requested'], refine['defaults']
        check.update(name=refine['name'], mode=refine['mode'], declaration=refine['declaration'],
                     config=refine['config'])
        if refine['mode'] in BOUND_MODES:
            check['ran'] = ran_scope(refine, payload, inputs)
        if refine['mode'] == 'walk':
            limit = budget.get('time_limit_seconds')
            check['minutes'] = limit / 60 if isinstance(limit, (int, float)) else given.get('minutes', defaults['minutes'])
            asked = given.get('minutes', defaults['minutes'])
            if asked is not None:
                # What it was given to walk (`walk_budget_short`).
                check['minimum_minutes'] = walk_minutes(asked)
            check['seed'] = inner.get('seed', given.get('seed'))
        elif refine['mode'] == 'bmc':
            check['bmc_inputs'] = refine.get('bmc_inputs')
            if isinstance(inner.get('depth_bound'), int):
                check['depth'] = inner['depth_bound']
            else:
                check['depth_requested'] = given.get('depth', defaults['depth'])
                check['depth'] = inner.get('depth_checked')
        elif refine['mode'] == 'transfer':
            check['classify_depth'] = inner.get('classify_depth', given.get('classify_depth', defaults['classify_depth']))
    return {k: v for k, v in check.items() if v is not None}


def expected_seconds(auto: bool, refine: dict | None, env: dict[str, str]) -> float | None:
    """How long a check searches when that is known in advance: an auto check
    its whole search budget (it walks until the limit), a walk its minutes.
    None for any other check. Compilation is left out of both: its time is not
    known in advance (seconds when warm, minutes when cold), and its allowance
    (`compilation_seconds`) is a cap, not an expectation."""
    limit = check_seconds(env)
    if auto:
        return limit
    if refine is not None and refine['mode'] == 'walk':
        minutes = refine['requested'].get('minutes') or refine['defaults']['minutes'] or DEFAULT_WALK_MINUTES
        return min(limit, minutes * 60 + LEAN_REPORT_SECONDS)
    return None


def job_wall_seconds(kind: str, search_seconds: float, compile_seconds: float) -> float:
    """The hard wall-time bound of one check job: its search budget, plus the
    compile allowance for a kind that compiles (`COMPILED_KINDS`), plus the
    checker's exit grace. The service kills the job there; a client waiting on
    the job must wait at least this long."""
    allowance = compile_seconds if kind in (*COMPILED_KINDS, 'certify') else 0.
    return allowance + search_seconds + CHECKER_EXIT_GRACE_SECONDS


def proof_line(text: str, header: str) -> int:
    """The line of ``text``, an exported goal's file that starts with its statement ``header``, where
    its proof starts: the ``by`` after the statement (a joint goal's header ends with it)."""
    start = len(header) - 2 if header.endswith('by') else len(header)
    found = re.compile(r':=\s*by\b|\bby\b').search(text, max(0, start))
    at = found.end() if found else len(header)
    return text[:at].count('\n') + 1


def review_interval(expected: float | None) -> int | None:
    """How long the agent waits between reviews of a check of known length:
    about a third of it, so that it looks in once or twice before the end;
    5 to 30 minutes."""
    return None if expected is None else int(min(MAX_REVIEW_SECONDS, max(300, expected / 3)))


def gap(code: str, detail: str) -> dict:
    return {'code': code, 'detail': detail}


def action_limit_zero(scope: object) -> list[str]:
    """Actions a search scope disabled outright (``actionLimits`` entries of 0)."""
    limits = scope.get('actionLimits') if isinstance(scope, dict) else None
    if isinstance(limits, dict):
        return sorted(str(name) for name, limit in limits.items() if limit == 0)
    return sorted(str(item[0]) for item in limits or []
                  if isinstance(item, (list, tuple)) and len(item) == 2 and item[1] == 0)


def merge_walks(walks: list[dict]) -> dict:
    """Walk runs taken together: summed action coverage, seeds and time walked."""
    coverage: dict[str, int] = {}
    minutes = 0.0
    for run in walks:
        result = run.get('outcome') or {}
        for name, count in (result.get('action_coverage') or {}).items():
            coverage[name] = coverage.get(name, 0) + (count if isinstance(count, int) else 0)
        elapsed = result.get('elapsed_ms')
        minutes += elapsed / 60000 if isinstance(elapsed, (int, float)) else (run.get('seconds') or 0) / 60
    return {'runs': len(walks), 'run_ids': [r.get('run_id') for r in walks],
            'seeds': [r['check'].get('seed') for r in walks], 'minutes': round(minutes, 2),
            'traces_run': sum((r.get('outcome') or {}).get('traces_run') or 0 for r in walks),
            'action_coverage': coverage}


#: Result statuses that are no verdict on the property: a solver or a time
#: limit left it open, or the checker failed.
INCONCLUSIVE = ('unknown', 'error', 'inconclusive_relation', *NO_VERDICT)


def violated(record: dict) -> bool:
    """Whether a run completed with its checker deciding that the property fails."""
    result = record.get('outcome') or {}
    return (record.get('state') == 'completed' and result.get('holds') is False
            and result.get('status') not in INCONCLUSIVE)


def run_label(record: dict) -> str:
    """A run's ID and the parameters that tell it apart from other runs of its check."""
    check = record.get('check') or {}
    shown = [f'{key} {check[key]}' for key in ('seed', 'depth', 'classify_depth') if check.get(key) is not None]
    return str(record.get('run_id')) + (f" ({', '.join(shown)})" if shown else '')


def windowed_note(windowed: dict) -> str:
    """A windowed run's evidence in one line: what it is, its window, the steps
    it disabled and its approximate clauses (`VeilRefinement.Window`)."""
    window = windowed.get('window') or {}
    bounds = window.get('int') or {}
    disabled = {act: n for act, n in (windowed.get('disabled_steps') or {}).items() if n}
    approximate = [c.get('clause') for c in windowed.get('clauses') or [] if c.get('exactness') == 'approximate']
    return (f"{windowed.get('evidence')}: Int {bounds.get('lo')}..{bounds.get('hi')}, lists up to "
            f"{window.get('list_length')}; disabled steps "
            + (', '.join(f'{act} {n}' for act, n in sorted(disabled.items())) or 'none')
            + '; approximate clauses ' + (', '.join(str(c) for c in approximate) or 'none')
            + ' (evidence within the window, not proof)')


def check_gaps(mode: str, latest: dict | None, finished: list[dict], walks: dict | None) -> list[dict]:
    """Why the evidence for one check is short of what it could say.

    ``finished`` is every current, protected run of the check that completed,
    errored or timed out, oldest first, and ``latest`` the last of them. A
    violation is a verdict: every completed run that found one is ``failed``,
    whatever ran after it. Whether the latest run stopped, failed or was
    inconclusive, and the scope and coverage of a search, come from the latest.
    """
    if latest is None:
        return [gap('no_current_run', 'no current, protected record; run check(check=NAME)')]
    result = latest.get('outcome') or {}
    status = result.get('status')
    stopped = latest['state'] == 'timeout' or status in NO_VERDICT
    broken = not stopped and (latest['state'] == 'error' or status == 'error')
    clauses: list[dict] = []
    if mode == 'transfer' and not stopped and not broken:
        classes = result.get('transfer') or {}
        for key, code in (('does_not_transfer', 'transfer_does_not_transfer'),
                          ('needs_concrete_invariant', 'transfer_needs_concrete_invariant'),
                          ('vacuous', 'transfer_vacuous'), ('unknown', 'transfer_unknown')):
            if classes.get(key):
                clauses.append(gap(code, ', '.join(classes[key])))
    # The latest transfer run's clauses already say how it failed.
    violations = [r for r in finished if violated(r) and not (clauses and r is latest)]
    gaps = [gap('failed', '; '.join(f"{run_label(r)}: {(r.get('outcome') or {}).get('status')}"
                                    for r in violations))] if violations else []
    gaps += clauses
    if stopped:
        return gaps + [gap('timeout', f"the latest run ({latest.get('run_id')}) stopped at its time limit "
                                      f"after {latest.get('seconds')} s")]
    if broken:
        return gaps + [gap('error', result.get('error') or f"the latest run ({latest.get('run_id')}) failed")]
    if status == 'inconclusive_relation':
        gaps.append(gap('inconclusive_relation',
                        'another abstract history matches, or replay reached its candidate cap; '
                        'inspect first_ambiguous_step and strengthen the relation'))
    if status == 'unknown' and not clauses:
        reached = result.get('depth_reached')
        gaps.append(gap('unknown', f"the latest run ({latest.get('run_id')}) was inconclusive: the solver returned "
                                   'unknown' + (f'; no violation up to depth {reached}' if reached is not None else '')))
    if mode == 'transfer' or gaps:
        # A search stopped by a violation, or left open, says nothing about its scope or coverage.
        return gaps
    if mode in ('bfs', 'abstract_model') and result.get('exhaustive') is False:
        gaps.append(gap('not_exhaustive', f"the search ended with {result.get('termination')}, "
                                          'not explored_all_reachable_states'))
    coverage = walks['action_coverage'] if walks is not None else result.get('action_coverage')
    never = sorted(name for name, count in (coverage or {}).items() if not count)
    if mode == 'abstract_model':
        dead = sorted(set(never) | set(result.get('dead_actions') or []))
        if dead:
            gaps.append(gap('abstract_action_never_fired', ', '.join(dead)))
    elif never:
        gaps.append(gap('action_never_fired', ', '.join(never)))
    windowed = result.get('windowed')
    if mode in EXPLICIT_MODES and isinstance(windowed, dict):
        gaps.append(gap('windowed', windowed_note(windowed)))
        cut = sorted(act for act, n in (windowed.get('disabled_steps') or {}).items() if n)
        if cut:
            gaps.append(gap('window_cut', 'steps of ' + ', '.join(cut) + ' left the window and were disabled: '
                                          'behaviour the window cut; widen it if it matters'))
    disabled = action_limit_zero(result.get('search_scope'))
    if disabled:
        gaps.append(gap('action_limit_zero', ', '.join(disabled)))
    ran = latest.get('check') or {}
    minimum, minutes = ran.get('minimum_minutes'), ran.get('minutes')
    # A walk its job's limit or an auto session's schedule gave less than its
    # own minutes. One that stopped with nothing new to find (`no_new_states`,
    # `coverage_stall`), or nothing to walk, needed no more time than it took,
    # whatever its share; a covered walk did not run.
    if (mode == 'walk' and result.get('termination') not in WALK_RAN_DRY
            and isinstance(minimum, (int, float)) and isinstance(minutes, (int, float))
            and minutes * 60 < minimum * 60 - 1):
        gaps.append(gap('walk_budget_short', f"the latest run ({latest.get('run_id')}) walked {minutes:g} min of "
                                             f"its {minimum:g}"))
    return gaps


def windowed_evidence(verdict_is_walk: bool, entries: Iterable[dict]) -> str | None:
    """What `evidence_summary` says, plainly, when the explicit checks ran
    windowed (the latest run of a check, in ``entries`` as `evidence_summary`
    builds them, reports a window) or the verdict check is a walk
    (``verdict_is_walk``). None otherwise."""
    windowed = [((entry.get('latest') or {}).get('outcome') or {}).get('windowed') for entry in entries]
    notes = [windowed_note(w) for w in windowed if isinstance(w, dict)]
    if not notes and not verdict_is_walk:
        return None
    said = []
    if notes:
        said.append('The explicit checks ran windowed: on an instance of the concrete model itself, with values of '
                    'Int, Nat and list types limited to a window, quantifiers over them evaluated over the window and '
                    'steps that leave it disabled. A finished bfs is exhaustive within the window, not beyond it. '
                    + ' | '.join(dict.fromkeys(notes)) + '.')
    if verdict_is_walk:
        said.append('The verdict check is a walk check: sampled evidence, not an exhaustive search.')
    return ' '.join(said)


def reference_object(entry: CriterionEntry) -> dict:
    """The criterion's ``entry`` as `evidence_summary` shows it beside a run."""
    found = {'instance': entry.instance, 'theory': entry.theory, 'depth': entry.depth, 'minutes': entry.minutes,
             'max_steps': entry.max_steps}
    return {'mode': entry.mode, **{k: v for k, v in found.items() if v is not None}}


def against_reference(latest: dict | None, entry: CriterionEntry | None) -> tuple[list[str], list[dict]]:
    """How the latest run of a bfs, walk or abstract_model check compares
    with the abstraction criterion's ``entry`` for it, the judge's reference:
    the fields of what it ran (``ran``, `ran_scope`) that differ from the
    entry's, and where it falls below the entry (gap ``below_reference``).
    Information for the judge, never a refusal. A field the run does not
    report (a bfs or walk's theory, a profile's instance that is not a plain
    `#model_check`) is not compared: the check's file says."""
    if latest is None or entry is None:
        return [], []
    ran = (latest.get('check') or {}).get('ran') or {}
    result = latest.get('outcome') or {}
    differs: list[str] = []
    below: list[dict] = []
    plain = lambda text: re.sub(r'\s+', '', text) if isinstance(text, str) else text  # noqa: E731
    for field, expected in (('instance', entry.instance), ('theory', entry.theory or '{ }')):
        if ran.get(field) is not None and plain(ran[field]) != plain(expected):
            differs.append(field)
    label = f"the latest run ({latest.get('run_id')})"
    if entry.mode == 'bfs':
        depth = ran.get('depth')
        expected_depth = entry.depth or 0
        if depth is not None and depth != expected_depth:
            differs.append('depth')
        if expected_depth == 0 and result.get('exhaustive') is False:
            below.append(gap('below_reference', f"{label} did not close; the reference's search closes"))
        elif depth is not None and expected_depth and 0 < depth < expected_depth:
            below.append(gap('below_reference', f"{label} searched to depth {depth}; the reference's is "
                                                f"{expected_depth}"))
    elif entry.mode == 'walk':
        minutes, least = ran.get('minutes'), walk_minutes(entry.minutes) if entry.minutes is not None else None
        if isinstance(minutes, (int, float)) and least is not None:
            if abs(minutes - least) * 60 >= 1:
                differs.append('minutes')
            # One that stopped with nothing new to find, or nothing to walk, needed no more time.
            if minutes * 60 < least * 60 - 1 and result.get('termination') not in WALK_RAN_DRY:
                below.append(gap('below_reference', f"{label} walked {minutes:g} min; the reference's walk is "
                                                    f"{least:g} min"))
        if entry.max_steps is not None and ran.get('max_steps') is not None and ran['max_steps'] != entry.max_steps:
            differs.append('max_steps')
    return differs, below


def tally(rows: list[dict]) -> dict[str, int]:
    """Records by standing: protected ones by currency, the rest by validity."""
    counts = dict.fromkeys(('current', 'stale', 'unprotected', 'legacy', 'unreadable'), 0)
    for row in rows:
        counts[row.get('currency', 'stale') if row['validity'] == 'protected' else row['validity']] += 1
    return counts


def encode_result(payload: dict) -> bytes:
    """The bytes of a job's result: what its record's ``result_sha`` hashes,
    and what its display copy, ``result.json``, holds."""
    return (json.dumps(payload, indent=2, ensure_ascii=False) + '\n').encode()


class CheckerService:
    """The checker of one package.

    ``limits``: the stage limits a non-driver caller's environment may not
    exceed (default: this process's, `configured_limits`). ``scratch``: where
    jobs' private directories go (default: the system's temporary directory).
    ``job_limit``: a cap on running checks shared with other packages.
    ``sandboxed``: whether every agent turn that can reach the evidence store
    runs in the agent sandbox; if not, the records read ``unprotected``.
    ``service``: the identity its records carry (a daemon's, for all its
    packages), to which alone its unprotected records are evidence.
    """

    def __init__(self, package: Path, *, sandboxed: bool = False, service: str | None = None,
                 limits: dict[str, float] | None = None, scratch: Path | None = None,
                 job_limit: JobLimit | None = None):
        self.workspace = ProofWorkspace(package)
        self.service = service or uuid.uuid4().hex
        # What counts is in the evidence store, outside every agent's reach; the
        # package's `.proof-workspace` holds display copies (`inveil.ledger`).
        # A service whose agents run unsandboxed writes to a store of its own.
        self.stores = evidence_stores(self.workspace.package, self.service)
        #: The driver's active stage (`set_stage`), kept in the protected store:
        #: a restarted daemon, or another service of the package, keeps its budget policy.
        self.stage: str | None = None
        try:
            saved = json.loads(self.stores[0].read_bytes(self.stores[0].root / STAGE_FILE))
            recorded_stage = saved.get('stage') if isinstance(saved, dict) else None
            self.stage = recorded_stage if isinstance(recorded_stage, str) and recorded_stage in STAGE_TOOLS else None
        except (OSError, ValueError):
            pass
        self.store = self.stores[0] if sandboxed else self.stores[1]
        self.ledger = self.store.ledger
        configured = dict(limits) if limits is not None else configured_limits()
        self.limits = {
            CHECK_MINUTES_ENV: configured.get(CHECK_MINUTES_ENV, DEFAULT_CHECK_MINUTES),
            COMPILE_MINUTES_ENV: configured.get(COMPILE_MINUTES_ENV, DEFAULT_COMPILE_MINUTES),
            INVARIANT_MINUTES_ENV: configured.get(INVARIANT_MINUTES_ENV, DEFAULT_INVARIANT_MINUTES),
            CRITERION_EVIDENCE_MINUTES_ENV: configured.get(CRITERION_EVIDENCE_MINUTES_ENV,
                                                           DEFAULT_CRITERION_EVIDENCE_MINUTES)}
        self.scratch = scratch
        self.job_limit = job_limit
        self.lock = asyncio.Lock()
        self.jobs: dict[str, asyncio.Task] = {}
        #: Non-proof invariant jobs own their layer; other checks own the package.
        self.invariant_jobs: dict[str, str] = {}
        #: Hand-proof attempts (`try_proof`) at once: they take no check seat.
        slots = attempt_slots()
        self.attempts = asyncio.Semaphore(slots)
        self.chain_lock = asyncio.Lock()
        self.chain_prover_enabled = False
        self.chain_prover_work: ChainProverRequest | None = None
        #: How long each chain step this service ran took, in seconds (`chain_step_reserve`).
        self.chain_step_seconds: list[float] = []
        self.proof_beam = BeamAttempts(executable(), slots)
        self.temporal_verdict: dict | None = None
        #: One future per lemma module being built (`add_lemma`, `replace_lemma`), done when it is
        #: added or refused: what a temporal check whose library changed waits for.
        self.lemma_builds: set[asyncio.Future[None]] = set()
        #: Hand-proof attempts this service started, closed or not: what the driver
        #: reads to tell a turn that tried proofs from one that did nothing.
        self.proof_attempts = 0
        #: The jobs that check one attached proof (`check_proof`): they hold no seat.
        self.proof_jobs: set[str] = set()
        #: Live checks of picked premises (`check_premises`): a check of one action may run beside them.
        self.premise_jobs: set[str] = set()
        #: Per running job, whether its bound inputs are as the package holds them now.
        self.live_checks: dict[str, Callable[[], bool]] = {}
        self.reviewed: dict[str, set[str]] = {}
        self.slow_woken: set[str] = set()
        self.slow_goals: dict[str, list[dict]] = {}
        #: Per running job, its goals not proven so far (`progress`), and what the agent was shown of
        #: them (`_running_view`): the ids of the goals listed, and the count proven.
        self.live_goals: dict[str, list[dict]] = {}
        self.returned: dict[str, dict] = {}
        #: The waiting time of a job whose length is known (`review_interval`).
        self.intervals: dict[str, int] = {}
        #: Each live job's private directory: its snapshot and the checker's outputs.
        self.private: dict[str, Path] = {}
        self.bmc_unknowns: dict[tuple[str, str], dict] = {}
        #: What the agents' model concerns established (`raise_model_concern`):
        #: a disproof of this package; the model concern awaiting its judge.
        self.certification: dict[str, Any] = {'disproof': None, 'pending': None}
        #: Another package's service of the same daemon, by its path (set by the daemon).
        self.peers: Callable[[Path], CheckerService] | None = None
        #: The abstraction revision request awaiting its judge (`request_abstraction_revision`),
        #: and the driver that runs the judge: its stage, whether it has a judge, until when it is
        #: taken to be watching (`revision_review`).
        self.revision: dict[str, Any] = {'pending': None, 'reviewer': None}
        #: The author's background tasks (its provers, its background commands) that finished and that no
        #: review wait has returned yet (`background_done`), and the executions already queued.
        self.background: dict[tuple[str, str | None], dict] = {}
        self.background_seen: set[tuple[str, str | None]] = set()
        # Remember even ignored notifications so a replay cannot match a different execution.
        self.background_notifications: dict[str, tuple[str, str | None] | None] = {}
        # At most the first execution can have an acknowledgement without an ID.
        self.unidentified_background: dict[str, str | None] = {}
        # A task ID may be resumed. Keep each launch and its result until the batch collects it.
        self.sketch_runs: dict[str, dict[str | None, dict | None]] = {}
        self.sketch_collected: set[tuple[str, str | None]] = set()
        self.sketch_changed = asyncio.Event()
        self.sketch_batch: tuple[str, dict[str, str | None]] | None = None
        self.sketch_wait_lock = asyncio.Lock()

    @property
    def sandboxed(self) -> bool:
        return self.store is self.stores[0]

    def unsandboxed(self) -> None:
        """An agent turn will run unsandboxed: from now on, the records go to
        the store of runs without the sandbox, and read ``unprotected``."""
        self.store = self.stores[1]
        self.ledger = self.store.ledger

    def _store_of(self, run_id: str) -> EvidenceStore:
        """The store that holds ``run_id``'s files (this service's own when neither does yet)."""
        for store in self.stores:
            if store.root.joinpath('jobs', run_id).is_dir():
                return store
        return self.store

    async def call(self, tool: str, arguments: dict | None = None, *, role: str = 'author',
                   env: dict[str, str] | None = None) -> dict:
        """Run one tool as ``role``: only that role's tools, with their declared arguments."""
        stage = self.stage or (env or {}).get(STAGE_ENV)
        schema = role_tools(role, stage).get(tool)
        if schema is None:
            raise ValueError(f'{tool} is not a tool of the {role} role in stage {stage}' if tool in TOOL_NAMES
                             else f'unknown tool {tool!r}')
        args = dict(arguments or {})
        declared = schema['inputSchema']
        unknown = sorted(set(args) - set(declared['properties']))
        if unknown:
            raise ValueError(f'{tool} takes no argument ' + ', '.join(unknown))
        missing = [name for name in declared['required'] if name not in args]
        if missing:
            raise ValueError(f'{tool} needs ' + ', '.join(missing))
        if tool == 'check' and args.get('kind', 'invariants') != 'invariants':
            raise ValueError('check runs invariant checks')
        if role != 'driver' and tool in REVIEW_TOOLS:
            self._review_floor(tool, args)
        if role == 'chain-prover' and tool != 'read_artifact':
            return await self.chain_prover_call(tool, args)
        handlers = {
            'set_stage': lambda: self.set_stage(**args),
            'watch_chain_prover': lambda: self.watch_chain_prover(**args),
            'take_chain_prover': self.take_chain_prover,
            'chain_prover_active': lambda: self.chain_prover_active(**args),
            'finish_chain_prover': lambda: self.finish_chain_prover(**args),
            'check': lambda: self.check(**args, requested_by=role, env=env),
            'check_temporal': lambda: self.check_temporal(**args, env=env, final=role == 'driver'),
            'check_theorem_goal': lambda: self.check_temporal(**args, env=env, final=role == 'driver'),
            'check_refinement_goal': lambda: self.check_temporal(**args, env=env, final=role == 'driver'),
            'temporal_status': self.temporal_status,
            'check_proof': lambda: self.check_proof(**args, requested_by=role, env=env),
            'check_premises': lambda: self.check_premises(**args, requested_by=role, env=env),
            'try_proof': lambda: self.try_proof(**args),
            'beam_probe': lambda: self.beam_probe(**args),
            'add_lemma': lambda: self.add_lemma(**args),
            'replace_lemma': lambda: self.replace_lemma(**args),
            'diagnose_refinement': lambda: self.diagnose_refinement(**args, requested_by=role, env=env),
            'continue_check': lambda: self.continue_check(**args, background=role == 'author'),
            'cancel_check': lambda: self.cancel_check(**args),
            'export_goal': lambda: self._compact_export(args),
            'submit_ghost_protocol': lambda: self.submit_ghost_protocol(**args, env=env),
            'ghost_status': self.ghost_status,
            'request_abstraction_revision': lambda: self.request_abstraction_revision(**args),
            'revision_review': lambda: self.revision_review(**args),
            'decide_revision_request': lambda: self.decide_revision_request(**args),
            'workspace': self.workspace.overview,
            'runs': lambda: self.runs(**args, role=role),
            'inspect_run': lambda: self.inspect_run(**args, role=role),
            'inspect_check': lambda: self.inspect_run(args.pop('job_id'), **args, role=role),
            'evidence_summary': lambda: self.evidence_summary(**args, role=role),
            'read_artifact': lambda: self.workspace.read(**args),
            'smt_results': lambda: self.smt_results(**args),
            'certificate': lambda: compact_certificate(self.certificate(**args)),
            'open_goals': lambda: self._compact_open_goals(args),
            'save_note': lambda: self.workspace.note(**args),
            'set_abstraction_criterion': lambda: self.set_abstraction_criterion(**args, requested_by=role),
            'raise_model_concern': lambda: self.raise_model_concern(**args, env=env),
            'report_tool_problem': lambda: self.report_tool_problem(**args, requested_by=role),
            'certify_trace': lambda: self.certify_trace(**args, env=env),
            'realise_abstract_trace': lambda: self.realise_abstract_trace(**args, env=env),
            'run_model': lambda: self.run_model(**args, requested_by=role, env=env),
            'check_level': lambda: self.check_level(**args),
            'chain_status': lambda: self.chain_call('status'),
            'chain_step': lambda: self.chain_call('step', env=env, **args),
            'submit_step_proof': lambda: self.chain_call('submit_step_proof', env=env, **args),
            'check_step_leaf': lambda: self.chain_call('check_step_leaf', **args),
            'chain_add_coupling': lambda: self.chain_call('add_coupling', env=env, **args),
            'submit_coupling_proof': lambda: self.chain_call('submit_coupling_proof', env=env, **args),
            'check_coupling_leaf': lambda: self.chain_call('check_coupling_leaf', **args),
            'chain_residuals': lambda: self.chain_call('residuals', **args),
            'chain_undo': lambda: self.chain_call('undo', **args),
            'refute_target': lambda: self.refute_target(**args, env=env),
            'chain_ready': lambda: self.chain_call('ready'),
            'safety_premises': lambda: self.shrink_vc_premises(**args),
            'chain_certificate': lambda: self.chain_certificate(**args),
            'chain_handoff': lambda: self.chain_handoff(),
            'restore_certificate': lambda: self.restore_certificate(**args, requested_by=role, env=env),
            'certification_status': lambda: self.certification_status(**args, requested_by=role),
            'proof_attempts': lambda: {'attempts': self.proof_attempts},
            'sketch_started': lambda: self.sketch_started(**args),
            'wait_for_sketches': lambda: self.wait_for_sketches(**args),
            'background_done': lambda: self.background_done(**args),
            'background_delivered': lambda: self.background_delivered(**args),
            'decide_model_concern': lambda: self.decide_model_concern(**args, env=env),
            'probe': lambda: self.probe(**args, requested_by=role, env=env),
            'replay_trace': lambda: self.replay_trace(**args, requested_by=role, env=env),
            'abstraction_basic_check': lambda: self.abstraction_basic_check(env=env),
        }
        result: Any = handlers[tool]()
        result = await result if inspect.isawaitable(result) else result
        if tool in CHECK_REPLY_TOOLS and role != 'driver':
            result = compact_check_reply(result)
        if tool in TIMED_TOOLS and role != 'driver' and isinstance(result, dict):
            result = self._log_timing(tool, args, result)
        if tool in RUN_TIME_TOOLS and isinstance(result, dict):
            shown = self.run_time(tool, args, result, env)
            if shown is not None:
                result = {**result, 'run_time': shown}
        if role != 'driver':
            result = cap_reply(result, tool, self.workspace.root, self.workspace.package)
        return result

    def _log_timing(self, tool: str, args: dict, result: dict) -> dict:
        """``result`` without the ``timing`` of each attempt, which no agent step reads: each goes to
        `TIMING_LOG`, a line per attempt, for the run's telemetry."""
        items = result['results'] if isinstance(result.get('results'), list) else [result]
        now = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        lines = [json.dumps({'now': now, 'tool': tool, 'job_id': args.get('job_id'),
                             'failure_id': item.get('failure_id', args.get('failure_id')), 'timing': item['timing']})
                 for item in items if isinstance(item, dict) and isinstance(item.get('timing'), dict)]
        if lines:
            self._write_timing(lines)
        return self._trim_attempts(result)

    def _write_timing(self, lines: list[str]) -> None:
        try:
            with open(self.workspace.root / TIMING_LOG, 'a', encoding='utf-8') as log:
                log.write('\n'.join(lines) + '\n')
        except OSError:
            pass  # telemetry only

    @staticmethod
    def _trim_attempts(result: dict) -> dict:
        """An attempt reply without ``timing`` (but a long `QUEUE_SHOWN_MS` wait). A batch gives its attempts'
        attach records at the top, as a single attempt's reply does (``job_id``, or ``job_ids`` by failure_id
        when they differ), and an ``attach_note`` its attempts share once."""
        def strip(item: Any, drop: tuple[str, ...] = ()) -> Any:
            if not isinstance(item, dict):
                return item
            out = {k: v for k, v in item.items() if k not in ('timing', *drop)}
            # The one figure an agent can act on: a long wait for an attempt slot (send fewer at once).
            if isinstance(waited := (item.get('timing') or {}).get('attempt_queue_ms'), int) and waited >= QUEUE_SHOWN_MS:
                out['timing'] = {'attempt_queue_ms': waited}
            return out

        batch = result.get('results') if isinstance(result.get('results'), list) else None
        if batch is None:
            return strip(result)
        items = [item for item in batch if isinstance(item, dict)]
        top: dict[str, Any] = {}
        jobs = {item.get('failure_id'): item['job_id'] for item in items if 'job_id' in item}
        if jobs:
            top = {'job_id': next(iter(jobs.values()))} if len(set(jobs.values())) == 1 else {'job_ids': jobs}
        notes = {json.dumps(item['attach_note'], sort_keys=True) for item in items if 'attach_note' in item}
        if len(notes) == 1:
            top['attach_note'] = json.loads(notes.pop())
        drop = ('job_id', *(('attach_note',) if 'attach_note' in top else ()))
        return {**result, **top, 'results': [strip(item, drop) for item in batch]}

    async def _compact_export(self, args: dict) -> dict:
        return compact_exports(await self.export_current_goal(**args))

    async def _compact_open_goals(self, args: dict) -> dict:
        return compact_open_goals(await self.open_goals(**args))

    def sketch_started(self, task_id: str, execution_id: str | None = None) -> dict:
        if not isinstance(task_id, str) or not task_id:
            raise ValueError('task_id must be a nonempty string')
        self.sketch_runs.setdefault(task_id, {}).setdefault(execution_id, None)
        self.sketch_changed.set()
        return {'tracked': True}

    async def _wait_for_sketch_change(self, deadline: float) -> bool:
        self.sketch_changed.clear()
        remaining = deadline - asyncio.get_running_loop().time()
        if remaining <= 0:
            return False
        try:
            await asyncio.wait_for(self.sketch_changed.wait(), remaining)
        except asyncio.TimeoutError:
            return False
        return True

    async def _register_sketch_batch(self, task_ids: list[str], deadline: float) -> dict[str, str | None]:
        pending = dict.fromkeys(task_ids)
        executions: dict[str, str | None] = dict.fromkeys(pending)
        while pending:
            for task_id in list(pending):
                for execution_id in self.sketch_runs.get(task_id, {}):
                    if (task_id, execution_id) not in self.sketch_collected:
                        executions[task_id] = execution_id
                        del pending[task_id]
                        break
            if pending and not await self._wait_for_sketch_change(deadline):
                raise ValueError('no uncollected Sketcher launch registered for: ' + ', '.join(pending))
        return executions

    async def wait_for_sketches(self, task_ids: list[str] | None = None, batch_id: str | None = None) -> dict:
        """Wait for a fixed set of executions, returning their results together."""
        if self.sketch_wait_lock.locked():
            raise ValueError('a Sketcher wait call is already running')
        async with self.sketch_wait_lock:
            return await self._wait_for_sketch_batch(task_ids, batch_id)

    async def _wait_for_sketch_batch(self, task_ids: list[str] | None, batch_id: str | None) -> dict:
        now = asyncio.get_running_loop().time()
        new_batch = batch_id is None
        if new_batch:
            if self.sketch_batch is not None:
                raise ValueError(f'resume the active Sketcher wait with batch_id {self.sketch_batch[0]}')
            if (not isinstance(task_ids, list) or not task_ids
                    or any(not isinstance(task_id, str) or not task_id for task_id in task_ids)):
                raise ValueError('task_ids must be a nonempty list of Sketcher agent IDs')
            executions = await self._register_sketch_batch(task_ids, now + SKETCH_REGISTER_SECONDS)
            batch_id = uuid.uuid4().hex
            self.sketch_batch = (batch_id, executions)
        else:
            if task_ids is not None:
                raise ValueError('resume a Sketcher wait with batch_id alone')
            if self.sketch_batch is None or self.sketch_batch[0] != batch_id:
                raise ValueError('unknown active Sketcher batch_id')
            executions = self.sketch_batch[1]

        refresh = False
        try:
            while True:
                pending = []
                results = []
                for task_id, execution_id in executions.items():
                    result = self.sketch_runs[task_id][execution_id]
                    if result is None:
                        pending.append(task_id)
                    else:
                        results.append(result)
                if not pending:
                    self.sketch_collected.update(executions.items())
                    self.sketch_batch = None
                    return {'status': 'finished', 'pending': [], 'results': results}
                if not await self._wait_for_sketch_change(now + SKETCH_WAIT_SECONDS):
                    refresh = True
                    return {'status': 'refresh', 'batch_id': batch_id, 'pending': pending}
        finally:
            # A cancelled initial call has not told the author how to resume.
            if new_batch and not refresh:
                if self.sketch_batch is not None and self.sketch_batch[0] == batch_id:
                    self.sketch_batch = None

    def background_done(self, task_id: str, status: str, tool_use_id: str | None = None,
                        summary: str | None = None, output_file: str | None = None,
                        execution_id: str | None = None, notification_id: str | None = None) -> dict:
        """Queue a finished execution. Deduplicate the notification before resolving its execution."""
        if not isinstance(task_id, str) or not task_id:
            raise ValueError('task_id must be a nonempty string')
        ignored = {'queued': False, 'pending': len(self.background)}
        if notification_id is not None:
            if notification_id in self.background_notifications:
                return ignored
            self.background_notifications[notification_id] = None
        runs = self.sketch_runs.get(task_id)
        if execution_id is None and runs is not None:
            # An unseen notice can also be late. A task ID alone identifies an
            # execution only when the Sketcher has never been resumed.
            if len(runs) != 1:
                return ignored
            execution_id, result = next(iter(runs.items()))
            if result is not None:
                return ignored
            if notification_id is None:
                self.unidentified_background[task_id] = execution_id
        identity = (task_id, execution_id)
        if identity in self.background_seen:
            return ignored
        self.background_seen.add(identity)
        if notification_id is not None:
            self.background_notifications[notification_id] = identity
        task = {'task_id': task_id, 'tool_use_id': tool_use_id, 'status': status,
                'summary': summary, 'output_file': output_file}
        if execution_id is not None:
            task['execution_id'] = execution_id
        self.background[identity] = task
        if runs is not None and execution_id in runs:
            runs[execution_id] = task
            self.sketch_changed.set()
        return {'queued': True, 'pending': len(self.background)}

    def background_delivered(self, tasks: list[dict[str, str]]) -> dict:
        """Drop the exact execution replies Claude already gave its author."""
        dropped = []
        for task in tasks:
            task_id, execution_id = task['task_id'], task.get('execution_id')
            notice = task.get('notification_id')
            if notice is not None:
                identity = self.background_notifications.get(notice)
                if identity is None:
                    continue
            else:
                if execution_id is None:
                    execution_id = self.unidentified_background.pop(task_id, None)
                identity = (task_id, execution_id)
            if self.background.pop(identity, None) is not None:
                dropped.append(identity[0])
        return {'dropped': dropped, 'pending': len(self.background)}

    def _takes_background(self, layer: str | None) -> bool:
        """Whether a wait on a check of ``layer`` returns with the author's finished background tasks.

        Not for a sketch layer where Sketchers run: a Sketcher subagent checks its sketch through the
        author's own checker tools, as the author, and a wait that returned with the author's tasks would
        hand the Sketcher another agent's reply and take it from the author, who then never sees it. In the
        ghost refinement pipeline's migration stage no Sketcher runs, and a sketch layer is a level the
        author checks itself (`sketch:level<k>`): its waits take them, so a prover's reply ends the wait."""
        return layer is None or not is_sketch(layer) or self.stage == 'ghost-migrate'

    def _take_background(self, job_id: str) -> dict:
        """The running view of ``job_id`` with the finished background tasks, which it delivers."""
        progress = self.progress(job_id)
        progress['event'] = 'background_done'
        progress['background'] = list(self.background.values())
        self.background.clear()
        return self._running_view(job_id, progress)

    def _review_floor(self, tool: str, args: dict) -> None:
        """Raise an agent's ``review_after`` below `MIN_REVIEW_SECONDS` to it (``continue_check``'s
        default too): each review costs the agent a turn, and a check that ends sooner returns at once.
        A job of known length keeps its own interval (`review_interval`), as `continue_check` applies it."""
        given = args.get('review_after', MIN_REVIEW_SECONDS if tool == 'continue_check' else None)
        if type(given) is not int or not 1 <= given <= MAX_REVIEW_SECONDS:
            return  # absent (wait to the end), or refused by the tool itself
        if tool == 'continue_check' and str(args.get('job_id')) in self.intervals:
            args.setdefault('review_after', given)
            return
        args['review_after'] = max(given, MIN_REVIEW_SECONDS)

    def set_stage(self, stage: str) -> dict:
        """Only the driver's tool can set the active budget policy."""
        if not isinstance(stage, str) or stage not in STAGE_TOOLS:
            raise ValueError(f'unknown checker stage {stage!r}')
        self.stores[0].write_json(self.stores[0].root / STAGE_FILE, {'stage': stage})
        self.stage = stage
        return {'stage': stage}

    def _author_wall(self, requested_by: str) -> float | None:
        return AUTHOR_SECONDS if self.stage == 'abstract' and requested_by != 'driver' else None

    def _bounded_wall(self, env: dict[str, str], seconds: float, requested_by: str) -> float:
        wall = self._author_wall(requested_by)
        if wall is not None:
            seconds = min(seconds, wall)
            env[SEARCH_END_MONOTONIC_ENV] = str(time.monotonic() + seconds - report_margin(seconds))
        return seconds

    def run_time(self, tool: str, args: dict, result: dict, env: dict[str, str] | None) -> dict | None:
        """The run's time left, and the wait ``tool``'s call asked for (the
        one it does: a check of known length waits its own interval, as
        `check` and `continue_check` do), for its result; None without a run
        deadline (the caller's forwarded ``env``, else this process's).
        ``wait_seconds`` is None for a call that waits until the check ends."""
        rest = run_budget.left(env)
        if rest is None:
            return None
        wait: int | None = args.get('review_after', None if tool == 'check' else MIN_REVIEW_SECONDS)
        interval = self.intervals.get(str(result.get('job_id')))
        if (tool == 'check' and args.get('wait') is False) or tool == 'certificate':
            # A certificate view runs no check: it does not wait.
            wait = 0
        elif wait is not None and interval is not None:
            wait = max(wait, interval) if tool == 'continue_check' else interval
        text = f'run time left {run_budget.describe(rest)}'
        if wait is not None:
            span = f'{wait} s' if wait < 120 else f'{round(wait / 60)} min'
            share = f'{100 * wait / rest:.0f}%' if rest > 0 else "the run's time is up"
            text += f'; this wait: up to {span} ({share})'
        return {'left_seconds': round(rest), 'wait_seconds': wait, 'text': text}

    def abstraction_criterion(self) -> tuple[AbstractionCriterion, dict] | None:
        """The abstraction stage's criterion, and its record: the newest
        current, protected criterion record's; None when there is none."""
        rows = self._rows()
        for row in reversed(rows):
            if (row['check'].get('kind') == ABSTRACTION_KIND and row['evidence']
                    and row.get('currency') == 'current'):
                try:
                    return AbstractionCriterion.from_object(row.get('criterion')), row
                except ValueError:
                    return None
        return None

    def record_note(self, kind: str, fields: dict, content: dict, *, requested_by: str = 'driver',
                    captured: dict[str, bytes | None] | None = None, status: str = 'recorded') -> str:
        """Record what runs no checker (a criterion, an effective depth, a
        certification; a note kind of
        `inveil.record_kinds`): ``fields`` in the record, ``content`` as its
        result, both in the evidence store, ``status`` its outcome. The package
        gets a display copy only when the authors may see the kind."""
        if kind not in NOTE_KINDS:
            raise ValueError(f'{kind} is not a note kind')
        captured = inputs(self.workspace.package) if captured is None else captured
        run_id = uuid.uuid4().hex
        now = time.time()
        result_bytes = encode_result(content)
        state = {'job_id': run_id, 'kind': kind, 'state': 'completed', 'published': False,
                 'requested_by': requested_by, 'started_at': now}
        self.store.write_json(self.store.job(run_id) / 'job.json', state)
        self.store.write_bytes(self.store.job(run_id) / 'result.json', result_bytes)
        if visible(kind, 'author'):
            self.workspace.write_json(self.workspace.job(run_id) / 'job.json', state)
            self.workspace.write_bytes(self.workspace.job(run_id) / 'result.json', result_bytes)
        self.ledger.append({'run_id': run_id, 'requested_by': requested_by, 'check': {'kind': kind}, **fields,
                            'limits': {}, 'inputs': note_fingerprint(captured, kind),
                            'started_at': now, 'finished_at': now, 'seconds': 0, 'state': 'completed',
                            'outcome': {'status': status}, 'result_sha': digest(result_bytes)})
        return run_id

    def _verified_result(self, row: dict) -> dict | None:
        """The result of a record that is evidence to this service, if its
        bytes are the ones the record names (`inveil.ledger.stored_result`)."""

        try:
            data = stored_result(self.workspace.package, row['run_id'])
        except (OSError, ValueError):
            return None
        if not row.get('evidence') or digest(data) != row.get('result_sha'):
            return None
        result = json.loads(data)
        return result if isinstance(result, dict) else None

    def _record_attempt(self, candidate: dict, status: str, content: dict) -> None:
        self.record_note('certification-attempt', {'source': candidate['source']}, {
            'stage': candidate['stage'], 'candidate': candidate.get('id') or candidate.get('run_id'), **content},
            status=status)

    async def _on_snapshot(self, command: list[str], body: dict, minutes: float, env: dict[str, str] | None,
                           requested_by: str = 'author', *, sources: dict[str, bytes] | None = None,
                           entry: str = 'inference.json', support: str | None = None,
                           invariants: str | None = None, compile_limit: float | None = None) -> dict:
        """``inveil COMMAND <snapshot entry> --input FILE --minutes M --output
        FILE`` on the package's inputs as they are now, in a private directory,
        at low priority: its result, or why there is none."""

        from .falsification import MARGIN_SECONDS

        limits = checker_env(env, self.limits)
        compile_seconds = compilation_seconds(limits)
        if compile_limit is not None:
            compile_seconds = min(compile_seconds, compile_limit)
        wall = self._bounded_wall(limits, job_wall_seconds(
            'certify', minutes * 60 + MARGIN_SECONDS, compile_seconds), requested_by)
        with tempfile.TemporaryDirectory(prefix='inveil-certify-', dir=self.scratch) as temp:
            private = Path(temp)
            snapshot = private / 'inputs'
            snapshot.mkdir()
            captured = inputs(self.workspace.package) if sources is None else sources
            for name, content in captured.items():
                if content is not None:
                    safe_io.write_bytes(snapshot, snapshot / name, content)
            (private / 'input.json').write_text(json.dumps(body), encoding='utf-8')
            result_file = private / 'result.json'
            args = [*CHECKER_COMMAND, *command, str(snapshot / entry), '--input',
                    str(private / 'input.json'), '--minutes', f'{minutes:g}', '--output', str(result_file)]
            for flag, input_name in (('--support', support), ('--invariants', invariants)):
                if input_name is not None:
                    args.extend((flag, str(snapshot / input_name)))
            process = await asyncio.create_subprocess_exec(
                *args, cwd=REPO, env=limits, start_new_session=True, preexec_fn=lambda: os.nice(10),
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            try:
                stdout, stderr = await asyncio.wait_for(process.communicate(), wall)
                if result_file.is_file():
                    found = json.loads(result_file.read_text())
                    return found if isinstance(found, dict) else {'reason': 'no result'}
                return {'reason': 'the run failed: ' + (stdout + stderr).decode(errors='replace')[-1000:]}
            except asyncio.TimeoutError:
                return {'reason': 'the run exceeded its time'}
            finally:
                await stop_process(process)

    async def _certify(self, candidate: dict, env: dict[str, str] | None, minutes: float = 2.0) -> dict:
        """`falsification.certify_candidate` on the package as it is now."""
        return await self._on_snapshot(['certify-candidate'], candidate, minutes, env)

    @staticmethod
    def _trace_input(sorts: object, theory: object, trace: object, encoding: object,
                     choices: object = None) -> None:
        if not isinstance(sorts, str) or not isinstance(theory, str) or not isinstance(trace, dict):
            raise ValueError('sorts and theory are Lean terms, and trace is a JSON object')
        if choices is not None and (not isinstance(choices, str) or len(choices) > 64000):
            raise ValueError('choices is Lean text: candidate instances for the trace\'s picks')
        if encoding not in ('concrete', 'view'):
            raise ValueError('encoding is concrete, or view for a trace a bmc search found')
        from .simulation import MAX_REPLAY_BYTES
        if len(sorts) + len(theory) > 16000 or len(json.dumps(trace)) > MAX_REPLAY_BYTES:
            raise ValueError('the trace is too large')

    @staticmethod
    def _told(outcome: dict) -> dict:
        """A certification's outcome as a caller sees it: certified, or the reason it is not."""
        if outcome.get('certified') is True and isinstance(outcome.get('certificate'), dict):
            certificate = outcome['certificate']
            goal = ({'goal_kind': 'temporal', 'goal': certificate['goal']} if certificate.get('goal_kind') == 'temporal'
                    else {'violated': certificate.get('violated')})
            return {'certified': True, **goal,
                    'instance': certificate.get('instance'), 'states': len(
                        (certificate.get('trace') or {}).get('states') or [])}
        return {'certified': False, 'reason': str(outcome.get('reason') or 'not certified')[:1000],
                **{key: outcome[key] for key in ('realisation', 'replays', 'refused', 'detail') if key in outcome}}

    async def certify_trace(self, sorts: str, theory: str, trace: dict, encoding: str = 'concrete',
                            choices: str | None = None, env: dict[str, str] | None = None) -> dict:
        """Replay ``trace`` on this package's concrete model on the instance
        ``sorts``, ``theory`` (`falsification.certify`): certified if it
        replays and a `safety` clause fails on it, or the reason it does not.
        ``choices``: candidate instances for the trace's own picks, beside the
        package's executable setup. A check: it disproves nothing
        (`raise_model_concern` does)."""
        self._trace_input(sorts, theory, trace, encoding, choices)
        found = await self._certify({'source': 'reported', 'sorts': sorts, 'theory': theory, 'trace': trace,
                                     'encoding': encoding, 'choices': choices}, env)
        return self._told(found)

    async def realise_abstract_trace(self, run_id: str = '', trace: dict | None = None,
                                     env: dict[str, str] | None = None) -> dict:
        """Realise an abstract trace, ``trace`` or the one of the abstract_model
        record ``run_id``, in the verdict refinement check's concrete instance
        through the refinement map (`inference.realise_abstract_trace`), and
        certify each realisation: certified, or the reason none is."""
        from .inference import recorded_trace

        if trace is None:
            rows = [row for row in self._rows() if row.get('run_id') == run_id]
            result = self._verified_result(rows[-1]) if rows else None
            trace = recorded_trace(result) if result is not None else None
            if trace is None:
                raise ValueError('give a trace, or the run_id of a recorded check with one')
        if not isinstance(trace, dict):
            raise ValueError('trace is a JSON object')
        return self._told(await self._certify({'source': 'abstract_model', 'trace': trace}, env))

    def _refuse_hidden_references(self, config: object, sources: dict[str, bytes]) -> None:
        """Refuse, before anything is built, a run whose cfg names a declaration that only a hidden file of the
        problem declares (its executable setup or validation profile): the run would build the model and fail
        on the unknown name. Names only the declaration, never the hidden text."""
        from .instance_cfg import references

        names = references(config)
        if not names:
            return
        package = self.workspace.package
        try:
            data = self.workspace.read_json(package / 'inference.json')
        except (OSError, ValueError):
            return
        hidden_paths = set(problem_scope(package, data if isinstance(data, dict) else {}))
        if (problem := load_problem(package)) is not None:
            hidden_paths.update(problem_scope(package, overlay_problem(data, problem)))
        hidden = []
        for path in hidden_paths:
            try:
                # The record's copy when it is one of the problem's files (`problem.read_bytes`).
                hidden.append(read_problem_bytes(package, path).decode('utf-8', errors='replace'))
            except (OSError, ValueError):
                continue
        seen = [text.decode('utf-8', errors='replace') for text in sources.values()]
        missing = sorted(name for name in names if not any(declares(text, name) for text in seen)
                         and any(declares(text, name) for text in hidden))
        if missing:
            raise ValueError(f'the cfg names {", ".join(missing)}, which only the problem\'s hidden executable setup '
                             f'declares; this run\'s model and support do not. {OWN_SETUP}')

    async def chain_call(self, tool: str, /, *, env: dict[str, str] | None = None, prover: str | None = None,
                         delegated: ChainProverRequest | None = None, **args: Any) -> dict:
        if prover is None:
            # An omitted choice delegates when the driver runs provers; otherwise the goals come back.
            prover = 'basic' if tool in CHAIN_PROVER_TOOLS and self.chain_prover_enabled else 'self'
        if prover not in ('self', 'basic', 'advanced'):
            raise ValueError('prover must be self, basic, or advanced')
        request = None
        if tool in CHAIN_CHANGES:
            async with self.chain_lock:
                if self.chain_prover_work is not delegated:
                    raise ValueError('a prover is working on a chain submission')
                if delegated is not None and delegated.finished.done():
                    raise ValueError('the prover request has ended')
                worker = asyncio.create_task(self._chain_call(tool, env=env, **args))
                try:
                    result = await asyncio.shield(worker)
                except asyncio.CancelledError:
                    # The worker may still be publishing a module. Keep the lock and collect its verdict.
                    finished = await asyncio.gather(worker, return_exceptions=True)
                    if delegated is not None and isinstance(finished[0], dict):
                        delegated.record_submission(self.workspace.package, finished[0], replays_saved=args.get('proofs') is None)
                    raise
                if delegated is not None:
                    delegated.record_submission(self.workspace.package, result, replays_saved=args.get('proofs') is None)
                if prover != 'self':
                    _, _, key, closed = CHAIN_PROVER_TOOLS[tool]
                    if not result.get(closed) and result.get('goal_file'):
                        if not self.chain_prover_enabled:
                            return {**result, 'prover': {'tier': prover, 'status': 'failed',
                                                         'reason': 'The driver did not start a prover.'}}
                        request = self._request_chain_prover(tool, key, prover, env, result)
            return result if request is None else await self._await_chain_prover(request)
        if tool in ('check_step_leaf', 'check_coupling_leaf'):
            from inveil import chain_tools
            from inveil.stages import chain as chain_stage

            async with self.attempts:
                result = await self._chain_call(tool, env=env, beam=self.proof_beam, defer_save=True, **args)
            draft = result.pop('_draft', None)
            if draft is None:
                return result
            async with self.chain_lock:
                active = self.chain_prover_work
                package = self.workspace.package
                if delegated is not None and (delegated is not active or delegated.finished.done()
                                              or time.time() >= delegated.expires):
                    return {'closed': False, 'leaf': result['leaf'], 'errors': ['The prover request ended before saving.']}
                if chain_stage.handed_over(package):
                    raise ValueError('the chain was handed over during the leaf check')
                if tool == 'check_step_leaf':
                    chain_tools.store(package).pending_step(args['version'])
                else:
                    st = chain_tools.store(package)
                    if st.pending_coupling(args['name'], st.state()) is None:
                        raise ValueError('the coupling set is no longer pending')
                result = chain_tools.save_leaf_check(package, result, draft)
                if result.get('saved') and active is not None:
                    check, _, key, _ = CHAIN_PROVER_TOOLS[active.tool]
                    if tool == check and args[key] == active.target[key]:
                        active.checked.add(result['leaf'])
                return result
        return await self._chain_call(tool, env=env, **args)

    def _request_chain_prover(self, tool: str, key: str, tier: str, env: dict[str, str] | None,
                              result: dict[str, Any]) -> ChainProverRequest:
        from inveil.agents.prover import REPORT_MINUTES
        limit = time.time() + REPORT_MINUTES * 60
        until = min(limit, run_budget.deadline(env) or limit)
        request = ChainProverRequest(uuid.uuid4().hex, tier, tool, {key: result[key]}, until,
                                     env, result, asyncio.get_running_loop().create_future())
        request.record_submission(self.workspace.package, result)
        self.chain_prover_work = request
        if request.next_leaf() is None:
            request.stop('Lean reported no open leaves for the prover.')
        return request

    async def _await_chain_prover(self, request: ChainProverRequest) -> dict:
        from inveil import chain_tools

        cancelled = False
        try:
            # Let the driver stop the prover and report its exit status at the deadline.
            try:
                reason = await asyncio.wait_for(asyncio.shield(request.finished), max(0, request.expires - time.time()) + 5)
            except TimeoutError:
                reason = 'The prover ran out of time.'
                request.stop(reason)
            except asyncio.CancelledError:
                reason = 'The author stopped waiting for the prover.'
                request.stop(reason)
                cancelled = True
            async with self.chain_lock:
                result = dict(request.result)
                closed = bool(result.get(CHAIN_PROVER_TOOLS[request.tool][3]))
                progress: dict[str, Any] = {'tier': request.tier, 'status': 'proved' if closed else 'failed',
                                            'elapsed_seconds': round(time.monotonic() - request.started, 2)}
                if not closed:
                    open_leaves = sorted(request.remaining - request.checked)
                    limit = chain_tools.RESIDUAL_REPLY_CHARS // 4
                    checked = chain_tools.bounded_items(sorted(request.checked), limit)
                    pending = chain_tools.bounded_items(open_leaves, limit)
                    progress.update(reason=reason[:300], closed_leaves=checked, open_leaves=pending)
                    if len(checked) < len(request.checked):
                        progress['omitted_closed_leaves'] = len(request.checked) - len(checked)
                    if len(pending) < len(open_leaves):
                        progress['omitted_open_leaves'] = len(open_leaves) - len(pending)
                    prefix = f'{result["step"]}/' if request.tool == 'step' else ''
                    result['residuals'] = [row for row in result['residuals']
                                           if row['name'].removeprefix(prefix) not in request.checked]
                    result['residual_count'] = len(open_leaves) + request.diagnostics
                    omitted = result['residual_count'] - len(result['residuals'])
                    if omitted > 0:
                        result['omitted_residuals'] = omitted
                    else:
                        result.pop('omitted_residuals', None)
                    obstacles = [{'leaf': leaf, **request.obstacles.get(leaf, {'obstacle': 'No tactic tried.'})}
                                 for leaf in open_leaves]
                    chain_tools.record_prover_progress(
                        self.workspace.package, Path(result['goal_file']), reason, sorted(request.checked), obstacles)
                    chain_tools.reply_prover_obstacles(progress, obstacles)
                if cancelled:
                    raise asyncio.CancelledError
                return {**result, 'prover': progress}
        finally:
            request.stop('The author stopped waiting for the prover.')
            if self.chain_prover_work is request:
                self.chain_prover_work = None

    async def watch_chain_prover(self, enabled: bool) -> dict:
        async with self.chain_lock:
            self.chain_prover_enabled = enabled
            if not enabled:
                self._stop_chain_prover('The driver stopped the prover.')
        return {}

    def _stop_chain_prover(self, reason: str) -> None:
        request = self.chain_prover_work
        if request is not None:
            request.stop(reason)
            self.chain_prover_work = None

    def take_chain_prover(self) -> dict:
        from inveil import chain_tools

        request = self.chain_prover_work
        if request is None or request.claimed or request.finished.done() or time.time() >= request.expires:
            return {}
        check, submit, _, _ = CHAIN_PROVER_TOOLS[request.tool]
        package = self.workspace.package
        store = chain_tools.store(package)
        version = request.result['version']
        versions = [store.head(), version] if request.tool == 'step' else [version]
        models = [str((store.version_dir(k) / f'{store.module(k)}.lean').relative_to(package)) for k in versions]
        request.claimed = True
        path = Path(request.result['goal_file'])
        return {'id': request.id, 'tier': request.tier, 'expires': request.expires, 'target': request.target,
                'check': check, 'submit': submit, 'models': models, **request.next_assignment(),
                'leaf_seconds': CHAIN_PROVER_LEAF_SECONDS, 'intent': chain_tools.prover_intent(package, path),
                'goal_file': str(path.relative_to(package))}

    async def finish_chain_prover(self, request_id: str, reason: str) -> dict:
        request = self.chain_prover_work
        if request is None or request.id != request_id:
            return {}
        try:
            # A turn can end after saving its final leaf. Replay the shared file before waking the author.
            if request.remaining and request.remaining <= request.checked and time.time() < request.expires:
                _, submit, _, _ = CHAIN_PROVER_TOOLS[request.tool]
                await self.chain_prover_call(submit, {'request_id': request_id, **request.target})
        except ValueError as exc:
            reason = f'Whole-proof replay could not start: {exc}'
        finally:
            request.stop(reason)
        return {}

    def chain_prover_active(self, request_id: str) -> dict:
        request = self.chain_prover_work
        return {'active': request is not None and request.id == request_id and not request.finished.done()}

    async def chain_prover_call(self, tool: str, args: dict) -> dict:
        from inveil import chain_tools

        request = self.chain_prover_work
        if request is None or args.pop('request_id') != request.id:
            raise ValueError('the prover request is no longer active')
        async with request.proof_lock:
            if self.chain_prover_work is not request or request.finished.done() or time.time() >= request.expires:
                raise ValueError('the prover request is no longer active')
            check, submit, key, closed = CHAIN_PROVER_TOOLS[request.tool]
            if tool not in (check, submit) or args.get(key) != request.target[key] or request.result.get(closed):
                raise ValueError('this tool call is outside the assigned proof')
            next_leaf = request.next_leaf()
            if tool == submit:
                if next_leaf is not None:
                    return {'next_leaf': next_leaf, 'message': 'Try each open leaf once before whole-proof replay.'}
                from inveil.chain import LeanRunner

                deadline = time.monotonic() + max(0, request.expires - time.time())
                runner = LeanRunner(self.workspace.package / chain_tools.STORE, deadline=deadline)
                return await self.chain_call(tool, env=request.env, delegated=request, runner=runner, **args)
            leaf = args.get('leaf')
            if not isinstance(leaf, str) or leaf not in request.remaining - request.checked:
                raise ValueError('use a relative name of an open leaf in the assigned goal file')
            if next_leaf is not None and leaf != next_leaf:
                return {'closed': False, 'next_leaf': next_leaf,
                        'message': 'Try each open leaf once before revisiting a leaf.'}
            spent = request.leaf_seconds.get(leaf, 0)
            remaining = CHAIN_PROVER_LEAF_SECONDS - spent
            if remaining < 1:
                return {'closed': False, 'leaf': leaf, 'message': 'This leaf has used its time budget.'}
            seconds = min(remaining, chain_tools.LEAF_CHECK_SECONDS, request.expires - time.time())
            if next_leaf is not None:
                seconds = min(seconds, CHAIN_PROVER_FIRST_ATTEMPT_SECONDS)
            start = time.monotonic()
            request.obstacles.setdefault(leaf, {'obstacle': 'The last check was interrupted.'})
            try:
                result = await asyncio.wait_for(
                    self.chain_call(tool, env=request.env, delegated=request, timeout=max(1, int(seconds)), **args),
                    timeout=seconds)
            except TimeoutError:
                result = {'closed': False, 'leaf': leaf, 'errors': ['The leaf check timed out.']}
            except ValueError as exc:
                result = {'closed': False, 'leaf': leaf, 'errors': [str(exc)[:450]]}
            finally:
                request.leaf_seconds[leaf] = spent + time.monotonic() - start
            if not result.get('saved'):
                request.obstacles[leaf] = chain_tools.leaf_obstacle(result)
            elif isinstance(proof := args.get('proof'), str):
                await self._reuse_chain_tactic(request, tool, leaf, proof, result)
            result.update(request.next_assignment())
            return result

    async def _reuse_chain_tactic(self, request: ChainProverRequest, tool: str, leaf: str, proof: str,
                                 result: dict[str, Any]) -> None:
        """Try a saved tactic on a few related leaves without another model turn."""
        from inveil.chain import leaf_attachments
        from inveil.safe_io import read_text

        candidates = request.sibling_leaves(leaf)
        if not candidates:
            return
        package = self.workspace.package
        saved = leaf_attachments(read_text(package, Path(result['goal_file'])))
        # Bound speculative work to one first-attempt window. Leave time for the prover to
        # respond to a failed match. Its first manual attempt still gets scheduled.
        end = time.monotonic() + min(CHAIN_PROVER_FIRST_ATTEMPT_SECONDS, (request.expires - time.time()) / 2)
        reused: list[str] = []
        for candidate in (name for name in candidates if name not in saved):
            remaining = end - time.monotonic()
            if remaining < 1 or request.finished.done() or len(reused) == 3:
                break
            start = time.monotonic()
            try:
                args: dict[str, Any] = {**request.target, 'leaf': candidate, 'proof': proof}
                checked = await asyncio.wait_for(
                    self.chain_call(tool, env=request.env, delegated=request, timeout=int(remaining), **args),
                    timeout=remaining)
            except (TimeoutError, ValueError):
                break
            finally:
                request.leaf_seconds[candidate] = time.monotonic() - start
            if not checked.get('saved'):
                break
            reused.append(candidate)
            result['unattached_leaf_count'] = checked['unattached_leaf_count']
        if reused:
            result['also_saved'] = reused

    async def _chain_call(self, tool: str, /, *, env: dict[str, str] | None, **args: Any) -> dict:
        """A chain tool (`inveil.chain_tools`) on this package's chain. Once the head is handed over
        (`chain_handoff`), the tools that change the chain are refused. A tool that runs Lean (a step,
        a coupling set) runs off the event loop and is refused when the run's time left is under the reserve the steps it has run so far ask for
        (`chain_step_reserve`). `ready` hands the head over."""
        from inveil import chain_tools
        from inveil.stages import chain as chain_stage

        package = self.workspace.package
        if tool in CHAIN_CHANGES and chain_stage.handed_over(package):
            raise ValueError(f'the chain is closed: the head (version {chain_stage._state(package).get("head")}) '
                             f'was handed over. Prove its invariant on layer {CHAIN_LAYER}; only a model concern '
                             'the judge finds plausible reopens the chain')
        timed = tool in ('step', 'submit_step_proof', 'add_coupling', 'submit_coupling_proof')
        if timed:
            rest = run_budget.left(env)
            reserve = chain_step_reserve(self.chain_step_seconds)
            if rest is not None and rest < reserve:
                longest = max(self.chain_step_seconds, default=None)
                measured = (f'twice the longest step so far ({round(longest)} s)' if longest is not None
                            and CHAIN_STEP_FACTOR * longest > CHAIN_STEP_FLOOR else 'the least a step is given')
                raise ValueError(f'the run has {round(rest)} s left, under the {round(reserve)} s reserve for a '
                                 f'step ({measured}): end the stage (chain_ready on a closed head, or stop)')
        started = time.monotonic()
        if tool == 'step':
            from inveil import chain_diagnosis

            state = chain_stage._state(package)
            versions = state.get('versions') or []
            has_step = any(v.get('step') not in (None, 'Step0Share') for v in versions)
            if not (state.get('reopened') or has_step):
                draft = _read_optional(package, package / chain_diagnosis.DRAFT)
                if selection_off():
                    model = load_inference_manifest(package / 'inference.json').concrete.model
                    extra = chain_diagnosis.draft_names((draft or b'').decode()) - declared_clauses(
                        safe_io.read_text(package, model))
                    if len(extra) < chain_diagnosis.MIN_DRAFT_CLAUSES:
                        raise ValueError(f'Before chain_step, add at least {chain_diagnosis.MIN_DRAFT_CLAUSES} '
                                         f'supporting invariants to {chain_diagnosis.DRAFT}.')
                elif draft is None or digest(draft) != state.get(chain_diagnosis.TARGET_SWEEP_DIGEST):
                    raise ValueError(f'Before chain_step, add at least {chain_diagnosis.MIN_DRAFT_CLAUSES} '
                                     f'supporting invariants to {chain_diagnosis.DRAFT} and finish '
                                     f'{chain_diagnosis.SWEEP_CALL} for the current draft.')
            # The original model is version 0; it is made on the first step (or by the driver before).
            await asyncio.to_thread(chain_tools.start, package)
        function = getattr(chain_tools, tool)
        result = dict(await asyncio.to_thread(function, package, **args))
        if timed:
            self.chain_step_seconds.append(time.monotonic() - started)
        if tool == 'ready':
            handoff = await self._chain_handoff()
            # The dry run's verdict and pending clauses also at the top, where a reader of the reply looks.
            return {**result, 'handoff': handoff, 'dry_run': handoff.get('dry_run')}
        return result

    async def chain_handoff(self) -> dict:
        async with self.chain_lock:
            # An in-flight submission owns this lock until its Lean verdict is recorded.
            self._stop_chain_prover('The driver handed off the chain.')
            return await self._chain_handoff()

    async def _chain_handoff(self) -> dict:
        """Hand the chain's head over to the proof phase (`pipeline.chain`): the head marked ready
        (`mark_ready`: the build's last closed head when none was), registered as layer `sketch:chain`
        with the seeds and draft as its first clauses and the lemma modules as its library
        (`register_head`). The checker applies inference's policy and compiles the head once under its
        setup (`handoff_problem`) before closing the chain. A refusal leaves the chain open for edits.
        A compile failure is recorded as a tool problem and ends the stage."""
        from inveil import chain_tools
        from inveil.pipeline import chain as rounds
        from inveil.stages import chain as chain_stage

        package = self.workspace.package
        head = await asyncio.to_thread(rounds.mark_ready, package)
        refused = await asyncio.to_thread(rounds.register_head, package, chain_tools.store(package))
        if refused:
            return {'handed_over': False, 'head': head, 'refused': refused,
                    'next': 'Fix the refused files and call chain_ready again.'}
        problem = await asyncio.to_thread(rounds.handoff_problem, package)
        if problem is not None:
            safe_io.write_json(package, package / chain_tools.STORE / rounds.HANDOFF_REPORT,
                               {'head': head, 'problem': problem})
            self.report_tool_problem(
                f'the hand-off of the chain\'s head (version {head}) failed: {problem}',
                'the driver\'s hand-off compile of the head under the inference checker\'s policy and setup',
                'the proof phase: no check can run on the head', requested_by='driver')
            return {'handed_over': False, 'head': head, 'tool_problem': problem,
                    'next': 'The head cannot be checked: a tool problem, recorded. End your turn.'}
        # The gate's file run before any certificate (its statement a hypothesis of the composition): a gate that
        # cannot work on this chain stops the run now, not after the proof phase.
        dry = await asyncio.to_thread(rounds.dry_run, package)
        kept = await asyncio.to_thread(rounds.keep_dry_run_evidence, package, dry)
        dry_reply = {'verdict': dry.verdict, 'pending': dry.pending, 'evidence': str(kept),
                     'scope': 'Checks composition with the certificate statement as a hypothesis. '
                              'Certificate assembly is checked after the proof phase.'}
        if dry.verdict == rounds.DRY_TOOL:
            why = '; '.join(dry.problems)[:3000]
            self.report_tool_problem(
                f'the dry run of the gate on the chain\'s head (version {head}) failed: {why}',
                f'chain/store/{rounds.DRY_RUN_NAME} run as the driver runs it at the hand-off (evidence: {kept})',
                'the gate: the chain could not be accepted whatever the proof phase proves', requested_by='driver')
            return {'handed_over': False, 'head': head, 'tool_problem': why, 'dry_run': dry_reply,
                    'next': 'The gate cannot work on this chain: a tool problem, recorded. End your turn.'}
        st = chain_tools.store(package)
        state = st.state()
        state['closed'] = True
        st._save(state)
        next_ = chain_stage.proof_phase()
        if dry.pending:
            next_ += ('\n\nThe gate will need these clauses of the target, which the head does not declare in the '
                      'target\'s own form yet: ' + ', '.join(dry.pending) + '. The head must end up proving each '
                      'in the target\'s form (or what the chain\'s maps carry to it).')
        return {'handed_over': True, 'head': head, 'layer': CHAIN_LAYER, 'dry_run': dry_reply, 'next': next_}

    def _reopen_chain(self) -> str | None:
        """After a plausible model concern in the proof phase: the chain open again (back to build), with
        the remaining time in the run. What the agent is told;
        None when the chain was not handed over."""
        from inveil import chain_tools
        from inveil.stages import chain as chain_stage

        package = self.workspace.package
        if self.stage != 'chain' or not chain_stage.handed_over(package):
            return None
        st = chain_tools.store(package)
        state = st.state()
        state['closed'] = False
        state['ready'] = None
        state['reopened'] = True
        st._save(state)
        return ('The chain is open again: revise it where the evidence points (chain_undo to an earlier '
                'version if a step was wrong), then chain_ready, which hands the new head over.')

    async def chain_certificate(self, timeout: int = 3600) -> dict:
        """The refinement chain gate's certificate (the driver's): the head version, registered as layer
        `sketch:chain`, compiled once under its own module name with its clauses, its hand proofs
        (spliced and audited) and `#inveil_gen_theorems`, each goal the certificate decides by SMT
        attempted on the rung its entry recorded (`shrink_vc_premises`). Under its own name, so that
        a hand proof's statement, which names the head module's own constants (`<head>.proof_inst…`,
        as the checker generated it for that layer), means what it meant. Compiled here, in the
        service, into a fresh private directory; the olean, ilean and source are copied to the chain's
        `certificate/` directory, which the gate's file puts first on its path, so that it imports
        the certificate in place of the store's head. Returns the module, the directory, the report,
        and the rungs' hash (the attempts the compile was given). When the VCs are complete, publish
        the compiled assembly as well, so the gate imports the theorem checked here."""
        from inveil import chain, chain_tools, final_module

        package = self.workspace.package
        st = chain_tools.store(package)
        head = st.head()
        manifest = load_inference_manifest(package / 'inference.json')
        target = manifest.layer(CHAIN_LAYER)
        expected = st.version_dir(head) / f'{st.module(head)}.lean'
        if target.model.resolve() != expected.resolve():
            raise ValueError(f'layer {CHAIN_LAYER} is {target.model}, not the head version {expected}')
        module = st.module(head)
        rungs = self.shrink_vc_premises(CHAIN_LAYER)
        build = Path(tempfile.mkdtemp(prefix='inveil-chain-certificate-'))
        rungs_path = build / 'rungs.json'
        rungs_text = json.dumps(rungs, sort_keys=True)
        rungs_path.write_text(rungs_text)
        proofs = '\n\n'.join(p.read_text() for p in target.proofs)
        model_lemmas, clause_lemmas = target.lemma_texts() if proofs.strip() else ('', '')
        try:
            text = final_module.certified(target.model, target.invariant_text(), rungs=rungs_path,
                                          text=target.model.read_text(), proofs=proofs,
                                          model_lemmas=model_lemmas, clause_lemmas=clause_lemmas)
        except InputRefused as exc:
            # The agent's clauses or proofs, refused by the policy before anything ran.
            return {'module': module, 'compiled': False, 'refused_by': 'policy', 'error': str(exc)[-4000:],
                    'rungs_sha': text_digest(rungs_text)}
        deadline = time.monotonic() + timeout
        try:
            # Replay in the action elaboration context used by run_invariant_check.
            # The store's parallelActionWP can change which hints the mono fallback keeps.
            olean, output = await asyncio.to_thread(final_module.compile_certified, text, module, build,
                                                    root=repository_root(), timeout=timeout,
                                                    env=target.module_env())
        except VeilRunnerError as exc:
            # The proofs' audit (`#harness_audit_new`) refusing a hand proof's axioms is the agent's;
            # any other failure to compile is the tool's.
            refused = 'proof_audit' if AUDIT_FAILURE in str(exc) else None
            return {'module': module, 'compiled': False, 'refused_by': refused, 'error': str(exc)[-4000:],
                    'rungs_sha': text_digest(rungs_text)}
        report = final_module.report(output)
        artifacts = [olean, build / f'{module}.lean']
        if (report or {}).get('result') == 'proved':
            # Import the head under its certified name, as the final file does. The store's
            # ordinary version has no VC theorems; the freshly compiled module goes first.
            assembly = build / f'{chain.certificate_module(module)}.lean'
            assembly.write_text(f'import {module}\nimport VeilChain\n\n{chain.certificate_command(module)}\n')
            try:
                remaining = int(deadline - time.monotonic())
                if remaining < 1:
                    raise VeilTimeoutError('certificate assembly deadline expired')
                assembled, _ = await asyncio.to_thread(
                    compile_module, assembly, build, root=repository_root(), timeout=remaining,
                    env=module_path_env(build, st.root / 'build'))
            except VeilRunnerError as exc:
                return {'module': module, 'from': head, 'compiled': False, 'report': report,
                        'error': f'{chain.certificate_command(module)}: {str(exc)[-3800:]}',
                        'rungs_sha': text_digest(rungs_text)}
            artifacts.extend([assembled, assembly])
        target_dir = st.root / chain.CERTIFICATE_DIR
        shutil.rmtree(target_dir, ignore_errors=True)
        target_dir.mkdir(parents=True)
        for artifact in artifacts:
            shutil.copyfile(artifact, target_dir / artifact.name)
            if artifact.suffix == '.olean' and (ilean := artifact.with_suffix('.ilean')).is_file():
                shutil.copyfile(ilean, target_dir / ilean.name)
        # The source refers to a temporary path. Preserve the exact selection whose
        # digest the gate records, even when the checker workspace is later removed.
        safe_io.write_text(package, target_dir / 'rungs.json', rungs_text)
        # What the compile printed, whatever its report: the gate keeps it (`keep_gate_evidence`).
        (target_dir / chain.CERTIFICATE_OUTPUT).write_text(output, encoding='utf-8')
        timing = final_module.replay_timing_failures(report, rungs['rungs'])
        return {'module': module, 'from': head, 'compiled': True, 'directory': str(target_dir),
                'report': report, **({'replay_timing_failures': timing} if timing else {}),
                'rungs_sha': text_digest(rungs_text),
                'source_sha': text_digest(text)}

    def check_level(self, level: int) -> dict:
        """The driver's checks of a level of the ghost refinement pipeline, run now on the package's files:
        the model stage's part (files, mapping, registration, and on the last level the erasure check).
        Also, never as a problem: warnings about what the guide asks and the driver does not require
        (`stages.ghost.model_warnings`, the optional clause map). Reads only."""
        from inveil.stages import ghost as stages

        if type(level) is not int or not 0 <= level < 64:
            raise ValueError('level is the number of a level directory, levels/<k>')
        package = self.workspace.package
        mapping = stages.mapping(package, level) or {}
        problems = stages.model_problems(package, level)
        warnings = stages.model_warnings(package, level) + ghost_refinement.clause_map(mapping)[1]
        return {'level': level, 'kind': mapping.get('kind'), 'model_problems': problems, 'ok': not problems,
                **({'warnings': warnings} if warnings else {})}

    async def _carry_lemmas(self, before: str, layer: str, attempts: list, entries: dict, captured: dict,
                            model: str, tried: dict, *, requested_by: str) -> list[dict]:
        """Add to ``layer``'s lemma library the modules of ``before``'s that the earlier hand proofs among
        ``attempts`` use, with the modules those use, in the library's order: each compiled and audited again
        against the new level (`add_lemma`). A module the new level already has with the same text is kept; one
        whose add failed with the same model and text is not tried again. What each gave."""
        earlier = lemma_library.from_captured(captured, before)
        now = lemma_library.from_captured(captured, layer)
        wanted = {str(item[0]) for attempt in attempts if attempt.how == 'proof'
                  for item in (entries.get(tuple(attempt.earlier['goal']), {}).get('lemmas') or [])
                  if isinstance(item, (list, tuple)) and item}
        modules = [m for m in earlier.modules if m.name in wanted]
        needed = {m.name for m in earlier.closure(modules)} | wanted
        order = earlier.ordered() or earlier
        report: list[dict] = []
        for module in [m for m in order.modules if m.name in needed]:
            existing = now.get(module.name)
            if existing is not None:
                report.append({'lemma': module.name, 'outcome': 'already here' if existing.text == module.text
                               else 'not carried: this level has a module of that name with another text'})
                continue
            key = digest(json.dumps({'lemma': module.name, 'kind': module.kind, 'text': module.text,
                                     'layer': layer, 'model': model}, sort_keys=True).encode())
            if tried.get(key, {}).get('outcome') == 'failed':
                report.append({'lemma': module.name, 'outcome': 'failed before with the same model and text: '
                                                               'not run again'})
                continue
            try:
                added = await self.add_lemma(layer, module.kind, module.name, module.text)
                ok = added.get('added') is True
                errors = added.get('errors')
                messages = ([str(m) for found in errors.values() for m in (found if isinstance(found, list) else [found])]
                            if isinstance(errors, dict) else [str(errors)] if errors else [])
                why = '; '.join(messages[:2]) or str(added.get('environment') or '')
            except ValueError as exc:
                ok, why = False, str(exc)
            tried[key] = {'outcome': 'proven' if ok else 'failed', 'at': time.time()}
            report.append({'lemma': module.name, 'outcome': 'carried' if ok else 'failed',
                           **({} if ok else {'why': why or 'it did not compile here'})})
        return report

    async def restore_certificate(self, level: int, *, requested_by: str = 'author',
                                  env: dict[str, str] | None = None) -> dict:
        """Restore what can be restored of level k-1's certificate on level k (`inveil.ghost_restore`): each
        earlier entry, through the action map and the agent's map of renamed or split clauses, run again under
        the new model. One incremental check of level k gives its open goals; then one `check_premises` for
        the solver entries and `try_proof` for each hand proof, on the goals still open. An attempt whose key
        failed before is not run again (`RESTORE_ATTEMPTS`). Returns, and writes to `carry.json`, what each
        entry gave."""
        from inveil import ghost_restore
        from inveil.stages import ghost as stages

        if type(level) is not int or not 1 <= level < 64:
            raise ValueError('level is the number of a level directory above 0, levels/<k>')
        ws = self.workspace
        package = ws.package
        before, layer = stages.level_layer(package, level - 1), stages.level_layer(package, level)
        if before is None or layer is None:
            raise ValueError(f'levels {level - 1} and {level} need a mapping.json with their kind')
        table = smt_cache.read(package)
        captured = self._overlaid(inputs(package))
        earlier = self._certificate_coverage(before, captured, table)
        if earlier is None:
            return {'level': level, 'restored': 0, 'message': f'level {level - 1} has no current check: nothing to '
                                                              'restore from'}
        _, _, covered = earlier
        checks = {str(row.get('job_id')): row for row in table if row.get('row') == 'check'}
        section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
        clause_file = (captured.get(str(Path(section.get('invariants') or ''))) or b'').decode()
        # What a goal may name here: the clauses, and the model's safety properties (a derivation's target).
        clauses = {**ghost_refinement.safeties(stages.level_model(package, level)),
                   **(smt_cache.clause_texts(clause_file) or {})}
        mapping = stages.mapping(package, level) or {}
        renames, _ = ghost_refinement.clause_map(mapping)
        try:
            plan = json.loads(safe_io.read_text(package, package / ghost_refinement.level_dir(level)
                                                / ghost_refinement.CARRY))
        except (OSError, ValueError, UnicodeError):
            plan = {}
        refining: dict[str, list[str]] = {}
        for name, entry in ((plan.get('actions') or {}) if isinstance(plan, dict) else {}).items():
            if isinstance(entry, dict) and isinstance(entry.get('refines'), str):
                refining.setdefault(entry['refines'], []).append(name)

        def proof_text(file: str) -> str | None:
            try:
                return safe_io.read_text(package, package / file)
            except (OSError, UnicodeError, safe_io.UnsafePath):
                return None

        def every(row: dict) -> set[str] | None:
            check = checks.get(str(row.get('job_id')))
            return set(check['clauses']) if check is not None and isinstance(check.get('clauses'), dict) else None

        found, skipped = ghost_restore.attempts(
            covered.entries, premise_names=lambda row: smt_cache.premise_names(row, checks.get(str(row.get('job_id')))),
            every=every, refining=refining, renames=renames, clauses=clauses, proof_text=proof_text,
            derived=smt_cache.derivations(clause_file))
        model = smt_cache.model_key(captured, layer)
        for attempt in found:
            row = covered.entries.get(tuple(attempt.earlier['goal']), {})
            listed = [part for name in (row.get('listed') or []) for part in renames.get(name, [name])]
            attempt.key = ghost_restore.attempt_key(
                attempt, layer=layer, model=model, clauses=clauses,
                proof_premises=listed if row.get('premises') == 'listed' else clauses)
        tried = ws.read_json(package / RESTORE_ATTEMPTS) if ws.exists(package / RESTORE_ATTEMPTS) else {}
        tried = tried if isinstance(tried, dict) else {}
        lemmas = await self._carry_lemmas(before, layer, found, covered.entries, captured, model, tried,
                                          requested_by=requested_by)
        check = await self.check(kind='invariants', layer=layer, mode='incremental', requested_by=requested_by,
                                 env=env)
        try:
            result = json.loads(Path(check['full_result']).read_text(encoding='utf-8'))
        except (OSError, ValueError, KeyError, TypeError):
            result = {}
        open_ids = {(o.get('group'), o.get('clause')): o.get('id') for o in result.get('obligations') or []
                    if isinstance(o, dict) and o.get('status') != 'proven'}
        report: list[dict] = []

        def done(attempt, outcome: str, **more) -> None:
            report.append({**attempt.report(), 'outcome': outcome, **more})

        runnable = []
        for attempt in found:
            if selection_off() and attempt.how == 'smt':
                done(attempt, 'covered by the full-context incremental check' if not any(
                    goal in open_ids for goal in attempt.goals) else 'checked on the current level; still open')
            elif not any(goal in open_ids for goal in attempt.goals):
                done(attempt, 'proven on this level already')
            elif tried.get(attempt.key, {}).get('outcome') == 'failed':
                done(attempt, 'failed before with the same model, clauses and premises: not run again')
            elif not all(goal in open_ids for goal in attempt.goals):
                done(attempt, 'not tried: only some of its goals are open')
            else:
                runnable.append(attempt)
        smt = [a for a in runnable if a.how == 'smt']
        if smt:
            summary = await self.check_premises(
                goals=[{'action': a.goals[0][0], 'clause': a.goals[0][1], 'premises': a.premises} for a in smt],
                layer=layer, requested_by=requested_by, env=env)
            try:
                decided = json.loads(Path(summary['full_result']).read_text(encoding='utf-8'))
                proven = {(o.get('group'), o.get('clause')) for o in decided.get('obligations') or []
                          if isinstance(o, dict) and o.get('status') == 'proven'}
            except (OSError, ValueError, KeyError, TypeError):
                proven = set()
            for attempt in smt:
                ok = attempt.goals[0] in proven
                tried[attempt.key] = {'outcome': 'proven' if ok else 'failed', 'at': time.time()}
                done(attempt, 'restored' if ok else 'failed', **({} if ok else {'why': 'not proven from these '
                                                                                       'premises on this level'}))
        for attempt in [a for a in runnable if a.how == 'proof']:
            ids = [open_ids[goal] for goal in attempt.goals]
            try:
                # As the `export_goal` tool does: a goal the incremental check reused (an earlier unknown, every
                # goal when the solver proves none) has its statement regenerated, with no solver run.
                exported = await self.export_current_goal(check['job_id'], **(
                    {'failure_ids': ids, 'joint': True} if len(ids) > 1 else {'failure_id': ids[0]}))
                answer = await self.try_proof(check['job_id'], exported['failure_id'], body=attempt.body)
            except (ValueError, KeyError, OSError) as exc:
                done(attempt, 'failed', why=str(exc))
                continue
            ok = bool(answer.get('closed') and answer.get('attached'))
            tried[attempt.key] = {'outcome': 'proven' if ok else 'failed', 'at': time.time()}
            if ok:
                done(attempt, 'restored')
                continue
            # One line of cause in the report; Lean's whole diagnostics (goal dumps) in a file it names.
            errors = answer.get('errors') or []
            first = (str(errors[0].get('text', errors[0])) if isinstance(errors[0], dict) else str(errors[0])) \
                if errors else str(answer.get('not_attached') or 'it did not close')
            details = Path(WORKSPACE_DIR) / 'restore' / f'{attempt.key[:16]}.json'
            ws.write_json(package / details, {'attempt': attempt.report(), 'answer': answer})
            done(attempt, 'failed', why=one_line(first), details=str(details))
        ws.write_json(package / RESTORE_ATTEMPTS, tried)
        # What is left: the goals the level's check left open that no attempt restored.
        restored_goals = {goal for attempt in found for goal in attempt.goals
                          if any(r['outcome'] == 'restored' and r['goals'] == [list(g) for g in attempt.goals]
                                 for r in report)}
        still_open = sorted(goal for goal in open_ids if goal not in restored_goals)
        open_by_action: dict[str, list[str]] = {}
        for action, clause in still_open:
            open_by_action.setdefault(str(action), []).append(str(clause))
        already = sum(1 for r in report if r['outcome'] == 'proven on this level already')
        summary = {'already_proven': already, 'restored': sum(1 for r in report if r['outcome'] == 'restored'),
                   'failed': sum(1 for r in report if r['outcome'] == 'failed'),
                   'not_run_again': sum(1 for r in report if r['outcome'].startswith('failed before')),
                   'not_tried': sum(1 for r in report if r['outcome'].startswith('not tried')),
                   'still_open': len(still_open), 'open_goals': open_by_action}
        # The attempts worth reading; the ones the level's own check proved are counted, not listed.
        detail = [r for r in report if r['outcome'] != 'proven on this level already']
        answer = {'level': level, 'check': check.get('job_id'), 'summary': summary, 'attempts': detail,
                  **({'lemmas': lemmas} if lemmas else {}), **({'not_restorable': skipped} if skipped else {})}
        carry = package / ghost_refinement.level_dir(level) / ghost_refinement.CARRY
        plan = plan if isinstance(plan, dict) else {}
        for name, entry in (plan.get('summary') or {}).items():
            if isinstance(entry, dict):
                entry['open'] = open_by_action.get(name, [])
        # The driver's call before the migration and the agent's later calls, kept apart: a later call does not
        # stand in for what the migration started from.
        record = {'at': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                  **{k: v for k, v in answer.items() if k != 'level'}}
        if requested_by == 'driver':
            plan['restored_by_driver'] = record
        else:
            plan['restored_by_agent'] = [*(plan.get('restored_by_agent') or [])[-(RESTORE_CALLS_KEPT - 1):], record]
        safe_io.write_json(package, carry, plan)
        return answer

    async def run_model(self, model: str, mode: str = 'bfs', cfg: dict | str | None = None,
                        support: str | None = None, minutes: float | None = None, seed: int = 1,
                        pattern: dict | None = None, max_depth: int | None = None,
                        trace: dict | None = None, encoding: str = 'concrete',
                        env: dict[str, str] | None = None, requested_by: str = 'author', *,
                        invariants: str | None = None) -> dict:
        """Run the selected workspace files, capturing the exact bytes the run uses."""
        from .instance_cfg import parse_cfg

        if minutes is None:
            # A level's scenario tests are short by default: a long search proves little on a draft model.
            minutes = SCENARIO_MINUTES if self.stage == 'ghost-model' else 5.0
        from .lean_policy import agent_source
        from .problem import read_bytes as problem_bytes

        package = self.workspace.package

        def workspace_path(name: str, suffix: str) -> Path:
            path = Path(name)
            if (path.is_absolute() or path.suffix != suffix
                    or any(part.startswith('.') for part in path.parts)):
                raise ValueError(f'expected a package-relative {suffix} file')
            return path

        config_path = workspace_path(cfg, '.toml') if isinstance(cfg, str) else None
        config = parse_cfg(self.workspace.read_agent_bytes(package / config_path)) if config_path else cfg
        model_run.model_run_options(mode, config, minutes, seed, pattern, max_depth, trace, encoding)
        manifest = load_inference_manifest(package / 'inference.json')
        problem = load_problem(package)
        sources: dict[str, bytes] = {}
        try:
            ghost_model = manifest.ghost_layer(require_files=False).model if manifest.ghost_entry is not None else None
        except ManifestError:
            ghost_model = None

        def capture(name: str, kind: str) -> str:
            path = workspace_path(name, '.lean')
            selected = package / path
            recorded = (kind == 'model' and selected == manifest.concrete.model
                        and problem is not None and str(path) in problem.names)
            try:
                data = self.workspace.read_agent_bytes(selected)
            except safe_io.Withheld:
                raise ValueError(f'{name} is a hidden validation profile or executable setup. {OWN_SETUP}') from None
            if recorded:
                data = problem_bytes(package, selected)
            text = data.decode('utf-8')
            if recorded:
                problems = []
            elif kind == 'model' and ghost_model is not None and selected.resolve() == ghost_model.resolve():
                # The ghost model may keep the original's trusted clauses, as its checks do (`refuse_layer_model`).
                problems = ghost_protocol.model_problems(manifest.concrete.model.read_text(encoding='utf-8'), text, name)
            else:
                problems = agent_source(text, name, kind)
            if problems:
                raise ValueError('\n'.join(problems))
            sources[str(path)] = data
            return str(path)

        entry = capture(model, 'model')
        setup = capture(support, 'setup') if support is not None else None
        self._refuse_hidden_references(config, sources)
        if entry == setup:
            raise ValueError('model and support must be different files')
        clauses = capture(invariants, 'invariants') if invariants is not None else None
        if clauses is not None and clauses in (entry, setup):
            raise ValueError('invariants must be a separate file')
        options = {'mode': mode, 'cfg': config, 'seed': seed, 'pattern': pattern, 'max_depth': max_depth,
                   'trace': trace, 'encoding': encoding}
        compile_limit = model_run.MODEL_SEARCH_COMPILE_SECONDS if mode in model_run.MODEL_SEARCH_MODES else None
        answer = await self._on_snapshot(['run-model'], options, minutes, env, requested_by,
                                         sources=sources, entry=entry, support=setup, invariants=clauses,
                                         compile_limit=compile_limit)
        if 'model' in answer:
            answer['model'] = entry
        if 'support' in answer:
            answer['support'] = setup
        if 'invariants' in answer:
            answer['invariants'] = clauses
        if config_path is not None:
            answer['cfg_file'] = str(config_path)
        reply, cut = model_run.bounded(answer, RUN_MODEL_CHARS)
        if cut:
            # The whole answer stays readable; the reply gives each trace as its steps.
            path = self.workspace.root / 'runs' / f'run-model-{uuid.uuid4().hex[:12]}.json'
            self.workspace.write_json(path, answer)
            reply['full_reply'] = str(path.relative_to(package))
            reply['shows'] = (f'this reply is cut to about {RUN_MODEL_CHARS} characters: each trace is its '
                              'steps (the action and the fields it changed, long values cut), and more_steps says '
                              'how many are left out. The whole reply is full_reply: page it with '
                              'read_artifact(name=full_reply, offset=...)')
        return reply

    def certification_status(self, *, requested_by: str = 'driver') -> dict:
        """The disproof recorded for this package, if any. Driver only."""
        if requested_by != 'driver':
            raise ValueError('certification_status is the driver\'s')
        if not self._current_refutation(self.certification['disproof'] or {}):
            self.certification['disproof'] = None
        if self.certification['disproof'] is None:
            # A service that started after the disproof was recorded (a run that was resumed).
            self.certification['disproof'] = self._recorded_disproof()
        return {'disproof': self.certification['disproof']}

    def _current_refutation(self, evidence: dict) -> bool:
        refutation = evidence.get('lean_refutation')
        if not refutation:
            return True
        captured = inputs(self.workspace.package)
        return self._refutation_matches(refutation, captured)

    @staticmethod
    def _refutation_matches(refutation: dict, captured: dict[str, bytes | None]) -> bool:
        concrete = json.loads(captured['inference.json'] or b'{}')['concrete']
        model = captured.get(concrete['model'])
        return (model is not None and digest(model) == refutation.get('model_sha')
                and (refutation.get('stage') != 'direct' or refutation.get('module') == concrete.get('module'))
                and ('goal' not in refutation or refutation['goal'] in concrete.get('theorem_goal', [])))

    def _recorded_disproof(self) -> dict | None:
        """The disproof an earlier service of this package recorded (`_disprove`), when its record
        is evidence here and is about the package as it is now; None otherwise."""
        for row in reversed(self.visible_rows('driver')):
            if (row['check'].get('kind') != 'counterexample' or row.get('currency') != 'current'
                    or not row.get('evidence') or row.get('state') != 'completed'):
                continue
            result = self._verified_result(row)
            if (row.get('source') != 'concern' or (row.get('outcome') or {}).get('status') != 'disproved'
                    or result is None):
                continue
            evidence = {key: result[key] for key in ('certificate', 'judge_review', 'lean_refutation')
                        if isinstance(result.get(key), dict)}
            if evidence and self._current_refutation(evidence):
                return {'run_id': row['run_id'], 'source': 'concern', 'found_by': row.get('found_by'),
                        'stage': result.get('stage'), **evidence}
        return None

    def report_tool_problem(self, broken: str, reproduction: str, blocks: str, runs: list | None = None, *,
                            requested_by: str = 'author') -> dict:
        """An author reports a defect in InVeil, Veil or the checker that
        blocks its stage: what is ``broken`` (what it did against what it
        should do), a minimal ``reproduction``, what it ``blocks``, and the
        job or run ids (``runs``) it cites. Recorded as a note of
        `inveil.tool_problem.KIND`, with the stage; the driver ends the stage
        on it (`driver._run_turns`). It proves and disproves nothing."""
        parts = {'broken': broken, 'reproduction': reproduction, 'blocks': blocks}
        for part, text in parts.items():
            if not isinstance(text, str) or not text.strip():
                raise ValueError(f'{part} is empty: say what is broken, how to reproduce it and what it blocks')
        if runs is not None and (not isinstance(runs, list) or not all(isinstance(run, str) for run in runs)):
            raise ValueError('runs lists job or run ids')
        report = {**{part: text.strip()[:PART_CHARS] for part, text in parts.items()},
                  'runs': list(runs or [])[:MAX_RUNS], 'stage': self.stage}
        run_id = self.record_note(TOOL_PROBLEM_KIND, {'report': report}, report, requested_by=requested_by,
                                  status='reported')
        return {'recorded': True, 'run_id': run_id,
                'next': 'End your turn now, with one chat sentence. The run stops here, not established: the '
                        'operator reads this report, and your session continues after a fix.'}

    def _disprove(self, stage: str, reasons: str, found_by: str, *,
                  captured: dict[str, bytes | None] | None = None, **evidence: dict) -> dict:
        """Record the evidence establishing a disproof on the captured target."""
        run_id = self.record_note('counterexample', {'source': 'concern', 'found_by': found_by},
                                  {'stage': stage, 'reasons': reasons, 'found_by': found_by, **evidence},
                                  status='disproved', captured=captured)
        self.certification['disproof'] = {'run_id': run_id, 'source': 'concern', 'found_by': found_by,
                                          'stage': stage, **evidence}
        return self.certification['disproof']

    def _concerns_path(self) -> Path:
        return self.store.root / 'model-concerns.json'

    def _concerns(self, stage: str, outcome: str) -> int:
        """Model concerns of ``stage`` a judge reviewed (``reviewed``), or on which it gave no verdict (``failed``)."""
        try:
            counts = json.loads(self.store.read_bytes(self._concerns_path()))
        except (OSError, ValueError):
            counts = {}
        found = counts.get(stage, {}) if isinstance(counts, dict) else {}
        count = found.get(outcome, 0) if isinstance(found, dict) else 0
        return count if type(count) is int else 0

    def _count_concern(self, stage: str, outcome: str) -> None:
        try:
            counts = json.loads(self.store.read_bytes(self._concerns_path()))
        except (OSError, ValueError):
            counts = {}
        counts = counts if isinstance(counts, dict) else {}
        entry = counts.get(stage)
        counts[stage] = {**(entry if isinstance(entry, dict) else {}), outcome: self._concerns(stage, outcome) + 1}
        self.store.write_json(self._concerns_path(), counts)

    def _log_concern(self, concern: dict, outcome: dict) -> None:
        safe_io.append_text(self.workspace.package, self.workspace.package / CONCERNS_LOG,
                            json.dumps({**{k: v for k, v in concern.items() if k != 'trace'},
                                        'has_trace': concern.get('trace') is not None,
                                        'outcome': outcome, 'at': time.time()}) + '\n')

    async def refute_target(self, proof: str, goal: str | None = None, env: dict[str, str] | None = None) -> dict:
        from . import chain_refutation

        stage = self.stage or (env or {}).get(STAGE_ENV)
        if stage not in ('chain', 'direct'):
            raise ValueError('refute_target requires a chain or direct run')
        package = self.workspace.package
        if below_abstraction(package):
            raise ValueError('a refutation must use the original concrete model')
        captured = inputs(package)
        async with self.attempts:
            left = run_budget.left(env)
            timeout = min(3600, int(left)) if left is not None else 3600
            result = await asyncio.to_thread(chain_refutation.check, captured, proof, timeout=timeout,
                                             stage=stage, goal=goal)
        if not result['certified']:
            return result
        if not self._refutation_matches(result, inputs(package)):
            raise ValueError('the target changed while Lean checked the refutation')
        record = self._disprove(stage, 'Lean refutation', 'agent', captured=captured, lean_refutation=result)
        return {'status': 'disproved', 'run_id': record['run_id'], 'method': result['method'],
                'next': 'The kernel checked the refutation. End your turn.'}

    async def raise_model_concern(self, reasons: str, sorts: str | None = None, theory: str | None = None,
                                  trace: dict | None = None, encoding: str = 'concrete', runs: list | None = None,
                                  choices: str | None = None, env: dict[str, str] | None = None) -> dict:
        """An agent believes the concrete model is wrong, for ``reasons``, with
        perhaps a ``trace`` on the instance ``sorts``, ``theory`` and the
        ``runs`` it relies on. It waits for the outcome:

        - a trace certified on the concrete model disproves the target;
        - otherwise an independent judge, which the driver runs
          (`revision_review`, `decide_model_concern`), reviews the reasons
          beside the certifier's: plausible, the agent is asked for a trace,
          with the judge's pointers; not, the concern is declined. A judge
          reviews at most `CONCERN_CAP` concerns of a stage (and goes without a
          verdict at most `FAILED_REVIEW_CAP` times); then an uncertified
          concern comes back with the certifier's reason alone.

        A judge can confirm a concrete trace whose replay is blocked by tooling."""
        if not isinstance(reasons, str) or not reasons.strip():
            raise ValueError('give the reasons you believe the model is wrong')
        if trace is not None:
            self._trace_input(sorts, theory, trace, encoding, choices)
            if 'lasso' in trace:
                from .falsification import lasso_problem
                goals = load_inference_manifest(self.workspace.package / 'inference.json').temporal_goals
                if error := lasso_problem(trace, goals):
                    raise ValueError(error)
                if encoding != 'concrete':
                    raise ValueError('submit the lasso in the concrete encoding')
        if runs is not None and (not isinstance(runs, list) or not all(isinstance(r, str) for r in runs)):
            raise ValueError('runs lists run ids')
        if self.certification['pending'] is not None:
            raise ValueError('another model concern is under review')
        reviewer = self.revision['reviewer']
        stage = self.stage or (env or {}).get(STAGE_ENV) or (reviewer['stage'] if reviewer is not None else 'unknown')
        text = reasons.strip()[:8000]
        concern = {'id': uuid.uuid4().hex, 'stage': stage, 'reasons': text,
                   'sorts': sorts, 'theory': theory, 'trace': trace, 'encoding': encoding,
                   'choices': choices if trace is not None else None, 'runs': list(runs or [])[:20]}
        certifier: dict | None = None
        if trace is not None:
            disproved, certifier = await self._settle(concern, trace, sorts, theory, encoding, 'agent', env,
                                                      choices=choices)
            if disproved is not None:
                self._log_concern(concern, disproved)
                return disproved
        # Certification can outlast a lease. The driver's heartbeat replaces the entry.
        reviewer = self.revision['reviewer']
        if stage == 'unknown' and reviewer is not None:
            stage = concern['stage'] = reviewer['stage']
        why = None
        if reviewer is None or reviewer['stage'] != stage or reviewer['until'] < time.monotonic():
            why = 'no judge reviews model concerns here'
        elif not reviewer['judge']:
            why = 'review is off for this run'
        elif self._concerns(stage, 'reviewed') >= CONCERN_CAP or self._concerns(stage, 'failed') >= FAILED_REVIEW_CAP:
            why = f'the judge has reviewed as many model concerns of the {stage} stage as it may'
        if why:
            told = {'status': 'not_reviewed', 'reason': why, 'certification': certifier,
                    'next': 'Nothing is disproved without a certified trace. Continue the stage.'}
            self._log_concern(concern, told)
            return told
        if self.certification['pending'] is not None:
            raise ValueError('another model concern is under review')
        waiting = asyncio.get_running_loop().create_future()
        self.certification['pending'] = {'concern': concern, 'certification': certifier, 'future': waiting}
        try:
            told = await waiting
        finally:
            if self.certification['pending'] is not None and self.certification['pending']['future'] is waiting:
                self.certification['pending'] = None
        self._log_concern(concern, told)
        return told

    async def _settle(self, concern: dict, trace: dict, sorts: str | None, theory: str | None, encoding: str,
                      found_by: str, env: dict[str, str] | None,
                      choices: str | None = None) -> tuple[dict | None, dict]:
        """Certify ``trace``, given for ``concern`` by ``found_by`` (the agent,
        or its judge), on the concrete model. Certified: the disproof, recorded with its finder, and
        what the agent is told; otherwise None, and what the certifier said."""
        stage, text = concern['stage'], concern['reasons']
        found = await self._certify({'source': 'reported', 'sorts': sorts, 'theory': theory, 'trace': trace,
                                     'encoding': encoding, 'choices': choices}, env)
        self._record_attempt({'source': 'concern', 'stage': stage, 'id': concern['id']},
                             'certified' if found.get('certified') else 'refused',
                             {**self._told(found), 'found_by': found_by})
        if found.get('certified') is True and below_abstraction(self.workspace.package):
            # An abstract model has more behaviour than the model it abstracts: its counterexample
            # disproves nothing above it, and is recorded as no disproof of this package either.
            return None, {'certified': False, 'certified_on_abstract_model': True,
                          'reason': 'the trace certifies on this package\'s model, which is an abstract model: it '
                                    'allows behaviour the model it abstracts may not have, so the trace disproves '
                                    'no target. If the abstract model should not allow it, ask for the abstraction '
                                    'to be revised with request_abstraction_revision, citing unresolved goals of a '
                                    'recorded check of this model.'}
        if found.get('certified') is not True:
            return None, self._told(found)
        disproof = self._disprove(stage, text, found_by, certificate=found['certificate'])
        return ({'status': 'disproved', 'run_id': disproof['run_id'], 'found_by': found_by,
                 'certification': self._told(found), 'next': 'The target is disproved. End your turn.'},
                self._told(found))

    async def decide_model_concern(self, concern_id: str, plausible: bool, reasons: str, counted: bool = True,
                                   trace: dict | None = None, sorts: str | None = None, theory: str | None = None,
                                   encoding: str = 'concrete', replay_blocker: str | None = None,
                                   env: dict[str, str] | None = None) -> dict:
        """The judge's verdict on the model concern under review, as the driver
        read it, which the agent's call returns: ``plausible``, it is asked for
        a trace; not, the concern is declined. ``counted`` false: the judge gave
        no verdict (counted against `FAILED_REVIEW_CAP`). A judge that found a
        ``trace`` itself (on ``sorts``, ``theory``) hands it back: it is
        certified as an agent's is (`_settle`), and certified, the concern
        ends disproved, with the judge as finder. A judge can also confirm a
        submitted trace when a reproducible tooling problem blocks its replay."""
        pending = self.certification['pending']
        if pending is None or pending['concern']['id'] != concern_id:
            raise ValueError('no such model concern is under review (its agent may have stopped waiting)')
        if not reasons.strip():
            raise ValueError('give the reasons the agent is to act on')
        if trace is not None:
            self._trace_input(sorts, theory, trace, encoding)
        concern = pending['concern']
        stage = concern['stage']
        certification = pending['certification'] or {}
        disproved = None
        judged: dict | None = None
        if trace is not None:
            disproved, judged = await self._settle(concern, trace, sorts, theory, encoding, 'judge', env)
        lasso = (concern.get('trace') or {}).get('lasso')
        blockers: tuple[str, ...] = ('undecidable', 'no_candidates', 'replay_error')
        if lasso:
            blockers += ('instance_format', 'temporal_timeout')
        if (disproved is None and plausible and counted and isinstance(replay_blocker, str) and replay_blocker.strip()
                and (concern.get('trace') or {}).get('states')
                and certification.get('refused') in blockers
                and not below_abstraction(self.workspace.package)):
            review = {key: concern[key] for key in ('id', 'trace', 'sorts', 'theory', 'encoding', 'choices', 'runs')}
            if lasso:
                review.update(goal_kind='temporal', goal=lasso['goal'], concern=concern['reasons'])
            review.update(reasons=reasons, replay_blocker=replay_blocker.strip(), certification=certification)
            record = self._disprove(stage, concern['reasons'], 'agent', judge_review=review)
            disproved = {'status': 'disproved', 'run_id': record['run_id'], 'found_by': 'agent',
                         'certification': certification,
                         'next': 'The judge confirmed the counterexample and its replay blocker. End your turn.'}
        if disproved is not None:
            self._count_concern(stage, 'reviewed')
            if not pending['future'].done():
                pending['future'].set_result({**disproved, 'reasons': reasons})
            self.certification['pending'] = None
            return {'recorded': 'disproved', 'run_id': disproved['run_id']}
        self._count_concern(stage, 'reviewed' if counted else 'failed')
        left = max(0, CONCERN_CAP - self._concerns(stage, 'reviewed'))
        if plausible:
            told = {'status': 'plausible', 'reasons': reasons, 'certification': pending['certification'],
                    'concerns_left': left,
                    'next': 'Follow the judge\'s pointers to obtain a certified trace and raise the concern again '
                            'with it.'}
            if (reopened := self._reopen_chain()) is not None:
                # The head (or the protocol) may be wrong: back to build, in the same session.
                told['next'] = reopened + ' ' + told['next']
                told['chain'] = 'reopened'
        else:
            told = {'status': 'declined', 'reasons': reasons, 'certification': pending['certification'],
                    'concerns_left': left, 'next': 'Continue the stage, using the reasons.'}
        if judged is not None:
            # The judge's own trace did not certify: its verdict stands, with the certifier's reason.
            told['judge_trace'] = judged
        if not pending['future'].done():
            pending['future'].set_result(told)
        self.certification['pending'] = None
        return {'recorded': told['status']}

    def set_abstraction_criterion(self, criterion: dict, reason: str, notes: list[str] | None = None, *,
                                  requested_by: str = 'driver') -> dict:
        """Record the abstraction stage's criterion (`inveil.abstraction_criterion`):
        the judge's reference for the bound checks (the verdict bfs, the walks,
        the abstract_model check), which `evidence_summary` shows their runs
        beside; nothing is refused for it. The driver records what the judge
        chose (or the operator gave), with ``notes``, what it found wrong with
        it that the judge kept. Its text must go into the generated checks the
        probe runs."""
        if not isinstance(reason, str):
            raise ValueError('reason must be a string')
        if notes is not None and (not isinstance(notes, list) or not all(isinstance(n, str) for n in notes)):
            raise ValueError('notes must be a list of strings')
        chosen = AbstractionCriterion.from_object(criterion)
        found = abstraction_problems(chosen)
        if found:
            raise ValueError('; '.join(found))
        captured = inputs(self.workspace.package)
        fields = {'criterion': chosen.to_object(), 'criterion_sha': chosen.sha, 'reason': reason.strip()[:2000]}
        if notes:
            fields['notes'] = [note[:600] for note in notes[:8]]
        run_id = self.record_note(ABSTRACTION_KIND, fields, {'kind': ABSTRACTION_KIND, **fields},
                                  requested_by=requested_by, captured=captured)
        return {'recorded': True, 'run_id': run_id, **fields}

    async def probe(self, kind: str, instance: str, depth: int | None = None, theory: str | None = None,
                    seconds: int = DEFAULT_PROBE_SECONDS, mode: str | None = None, minutes: float | None = None,
                    max_steps: int | None = None, env: dict[str, str] | None = None,
                    requested_by: str = 'author') -> dict:
        """Estimate the cost of a candidate entry of the abstraction criterion
        (kind refinement, `inveil.refinement_probe`). Snapshotted like a
        check, never recorded; an estimate, not evidence."""
        if kind != 'refinement':
            raise ValueError('probe takes kind refinement')
        given: dict[str, Any] = {k: v for k, v in {'mode': mode, 'instance': instance, 'theory': theory, 'depth': depth,
                                                   'minutes': minutes, 'max_steps': max_steps}.items()
                                 if v is not None or k in ('mode', 'instance')}
        # The CLI reads the entry with probed_entry too: a parameter of another mode, even null, is unknown there.
        found = entry_problems(probed_entry(given))
        if found:
            raise ValueError('; '.join(found))
        if type(seconds) is not int or not 1 <= seconds <= MAX_PROBE_SECONDS:
            raise ValueError(f'seconds must be 1..{MAX_PROBE_SECONDS}')
        limits = checker_env(env, self.limits)
        ws = self.workspace
        captured = inputs(ws.package)
        probe_id = 'probe-' + uuid.uuid4().hex

        async def run() -> dict:
            with tempfile.TemporaryDirectory(prefix='inveil-probe-', dir=self.scratch) as temp:
                private = Path(temp)
                snapshot = private / 'inputs'
                snapshot.mkdir()
                for name, content in captured.items():
                    if content is not None:
                        safe_io.write_bytes(snapshot, snapshot / name, content)
                written = private / 'given.json'
                written.write_text(json.dumps(given), encoding='utf-8')
                result_file = private / 'result.json'
                wall = self._bounded_wall(limits, seconds + compilation_seconds(limits) + PROBE_OVERHEAD_SECONDS,
                                          requested_by)
                args = [*CHECKER_COMMAND, 'probe-refinement', str(snapshot / 'inference.json'), '--entry', str(written),
                        '--seconds', str(seconds), '--output', str(result_file)]
                process = await asyncio.create_subprocess_exec(*args, cwd=REPO, env=limits, start_new_session=True,
                    stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
                try:
                    stdout, stderr = await asyncio.wait_for(process.communicate(), wall)
                    payload = json.loads(result_file.read_text()) if result_file.is_file() else {
                        'status': 'error', 'errors': [(stdout + stderr).decode(errors='replace')]}
                except asyncio.TimeoutError:
                    payload = {'status': 'timeout', 'errors': ['the probe exceeded its time limit']}
                finally:
                    await stop_process(process)
            report = payload.get('report')
            if isinstance(report, dict) and isinstance(report.get('observed_values'), dict):
                # The windows' values can be long; their sizes say what the estimate needs.
                report['observed_values'] = {name: {k: v for k, v in values.items() if k != 'values'}
                                             for name, values in report['observed_values'].items()
                                             if isinstance(values, dict)}
            payload['errors'] = [str(x)[:2000] for x in (payload.get('errors') or [])[:4]]
            payload.update(diagnostic_only=True, established=False, probe_id=probe_id)
            return payload

        async with self.lock:
            if any(not task.done() for task in self.jobs.values()):
                raise ValueError('a check is already running; finish or cancel it before probing')
            if self.job_limit is not None and self.job_limit.full():
                raise ValueError('the checker service is at its concurrent job limit')
            task = asyncio.create_task(run())
            self.jobs[probe_id] = task
            if self.job_limit is not None:
                self.job_limit.add(task)
        try:
            return await task
        finally:
            self.jobs.pop(probe_id, None)

    async def diagnose_refinement(self, instances: list | None = None, timeout: int = 300,
                                  env: dict[str, str] | None = None, requested_by: str = 'author') -> dict:
        """Elaborate the shared map on each concrete model and check the
        optional instances on the model used for BFS."""
        instances = [] if instances is None else instances
        if (not isinstance(instances, list) or len(instances) > 8
                or not all(isinstance(item, dict) and isinstance(item.get('instance'), str)
                           and (item.get('theory') is None or isinstance(item.get('theory'), str))
                           for item in instances)):
            raise ValueError('instances must be a list of at most 8 {instance, theory}')
        if type(timeout) is not int or timeout < 1:
            raise ValueError('timeout must be a positive integer')
        limits = checker_env(env, self.limits)
        timeout = min(timeout, max(1, math.floor(compilation_seconds(limits))))
        wall = self._bounded_wall(limits, timeout + CHECKER_EXIT_GRACE_SECONDS, requested_by)
        if self._author_wall(requested_by) is not None:
            timeout = min(timeout, max(1, math.floor(wall - report_margin(wall))))
        captured = inputs(self.workspace.package)
        diagnostic_id = 'diagnostic-' + uuid.uuid4().hex

        async def run() -> dict:
            with tempfile.TemporaryDirectory(prefix='inveil-refinement-diagnostic-', dir=self.scratch) as temp:
                private = Path(temp)
                snapshot = private / 'inputs'
                snapshot.mkdir()
                for name, content in captured.items():
                    if content is not None:
                        safe_io.write_bytes(snapshot, snapshot / name, content)
                given = private / 'instances.json'
                given.write_text(json.dumps(instances), encoding='utf-8')
                result_file = private / 'result.json'
                args = [*CHECKER_COMMAND, 'diagnose-refinement', str(snapshot / 'inference.json'),
                        '--instances', str(given), '--timeout', str(timeout), '--output', str(result_file)]
                process = await asyncio.create_subprocess_exec(*args, cwd=REPO, env=limits, start_new_session=True,
                    stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
                try:
                    stdout, stderr = await asyncio.wait_for(process.communicate(), wall)
                    payload = json.loads(result_file.read_text()) if result_file.is_file() else {
                        'status': 'error', 'errors': [(stdout + stderr).decode(errors='replace')]}
                except asyncio.TimeoutError:
                    payload = {'status': 'timeout', 'errors': ['the diagnostic exceeded its time limit']}
                finally:
                    await stop_process(process)
            payload['errors'] = [str(x)[:2000] for x in (payload.get('errors') or [])[:4]]
            payload.update(diagnostic_only=True, established=False, diagnostic_id=diagnostic_id)
            return payload

        async with self.lock:
            if any(not task.done() for task in self.jobs.values()):
                raise ValueError('a check is already running; finish or cancel it before local diagnostics')
            if self.job_limit is not None and self.job_limit.full():
                raise ValueError('the checker service is at its concurrent job limit')
            task = asyncio.create_task(run())
            self.jobs[diagnostic_id] = task
            if self.job_limit is not None:
                self.job_limit.add(task)
        try:
            return await task
        finally:
            self.jobs.pop(diagnostic_id, None)

    async def _snapshot_command(self, argv: list[str], files: dict[str, bytes], timeout: int,
                                env: dict[str, str] | None, label: str, *, cap: int = LEAN_RUN_SECONDS,
                                requested_by: str = 'author') -> dict:
        """Run the checker CLI ``argv`` once on a private snapshot of the
        package, ``{manifest}`` and ``{private}`` in it standing for the
        snapshot's manifest and the private directory, where ``files`` are
        written: a diagnostic, never a record. Refused while a check runs, and,
        but for the driver, when the daemon is at its job limit (as `check`)."""

        if type(timeout) is not int or timeout < 1:
            raise ValueError('timeout must be a positive integer')
        limits = checker_env(env, self.limits)
        timeout = min(timeout, cap)
        wall = self._bounded_wall(limits, timeout + CHECKER_EXIT_GRACE_SECONDS, requested_by)
        if self._author_wall(requested_by) is not None:
            timeout = min(timeout, max(1, math.floor(wall - report_margin(wall))))
            argv = list(argv)
            if '--timeout' in argv:
                argv[argv.index('--timeout') + 1] = str(timeout)
        ws = self.workspace
        captured = inputs(ws.package)

        async def run() -> dict:
            with tempfile.TemporaryDirectory(prefix=f'inveil-{label}-', dir=self.scratch) as temp:
                private = Path(temp)
                snapshot = private / 'inputs'
                snapshot.mkdir()
                for name, content in captured.items():
                    if content is not None:
                        safe_io.write_bytes(snapshot, snapshot / name, content)
                for name, content in files.items():
                    (private / name).write_bytes(content)
                result_file = private / 'result.json'
                args = [*CHECKER_COMMAND, *(arg.format(manifest=snapshot / 'inference.json', private=private)
                                            for arg in argv), '--output', str(result_file)]
                process = await asyncio.create_subprocess_exec(*args, cwd=REPO, env=limits, start_new_session=True,
                    stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
                try:
                    stdout, stderr = await asyncio.wait_for(process.communicate(), wall)
                    payload = json.loads(result_file.read_text()) if result_file.is_file() else {
                        'result': 'error', 'errors': [(stdout + stderr).decode(errors='replace')[-2000:]]}
                except asyncio.TimeoutError:
                    payload = {'result': 'timeout', 'errors': [f'{label} exceeded its timeout']}
                finally:
                    await stop_process(process)
                payload.update(diagnostic_only=True, established=False)
                return payload

        job_id = f'{label}-' + uuid.uuid4().hex
        job_limit = self.job_limit if requested_by != 'driver' else None
        async with self.lock:
            if any(not task.done() for task in self.jobs.values()):
                raise ValueError(f'a check is already running; finish or cancel it before {label}')
            if job_limit is not None and job_limit.full():
                raise ValueError('the checker service is at its concurrent job limit')
            task = asyncio.create_task(run())
            self.jobs[job_id] = task
            if job_limit is not None:
                job_limit.add(task)
        try:
            return await task
        finally:
            self.jobs.pop(job_id, None)

    async def replay_trace(self, run_id: str, timeout: int = 600, env: dict[str, str] | None = None,
                           requested_by: str = 'author') -> dict:
        """Replay the counterexample trace a recorded bfs, walk or abstract_model
        run holds on its check's instance, step by step (`inference.replay_trace`).
        The trace is read from the run's record, one that is evidence, never
        from the caller."""

        if not isinstance(run_id, str) or not re.fullmatch(r'[0-9a-f]{32}', run_id):
            raise ValueError('unknown run ID')
        rows = [row for row in self._rows() if row.get('run_id') == run_id]
        if not rows:
            raise ValueError('unknown run ID')
        record = next((row for row in rows if row['evidence']), None)
        if record is None or record['check'].get('kind') != 'refinement':
            raise ValueError('replay_trace reads a record of a refinement check that is evidence')
        try:
            data = stored_result(self.workspace.package, run_id)
        except OSError as exc:
            raise ValueError('this run has no stored result') from exc
        if digest(data) != record.get('result_sha'):
            raise ValueError("the run's result does not match its record")
        trace = recorded_trace(json.loads(data))
        if trace is None:
            raise ValueError('this run recorded no counterexample trace')
        check = record['check'].get('name')
        if not isinstance(check, str):
            raise ValueError('the record names no check')
        files = {'trace.json': json.dumps(trace).encode()}
        argv = ['replay-trace', '{manifest}', '--check', check, '--trace', '{private}/trace.json',
                '--timeout', str(timeout)]
        payload = await self._snapshot_command(argv, files, timeout, env, 'replay', requested_by=requested_by)
        # The trace replays on the package as it is now: say when the record is of other inputs.
        payload.update(run_id=run_id, check=check, record_currency=record.get('currency'))
        if record.get('currency') != 'current':
            payload['note'] = ('the record is stale: it ran on other inputs, and the replay is on the current '
                               'package; a step it now refuses may be one an edit removed')
        return payload

    async def abstraction_basic_check(self, env: dict[str, str] | None = None) -> dict:
        """Run a submission's four independent searches; every result goes to review.

        One parent owns the package seat. Children publish distinct per-check
        records and share the service's module cache. The bfs, the refinement
        verdict the judge reads first, gets the machine's search workers less one
        for each other child (`basic_check_workers`), as many as an author's own
        run has; the others, a walk that runs its whole limit and an abstract-only
        search that ends in seconds, one each. All limits include compilation;
        cancellation propagates to every child.
        """
        setup_errors: list[str] = []
        try:
            captured = inputs(self.workspace.package)
        except Exception as exc:
            setup_errors.append(f'input capture: {exc}')
            captured = {'inference.json': _read_optional(self.workspace.package,
                                                        self.workspace.package / 'inference.json')}
        running = [task for task in self.jobs.values() if not task.done()]
        remaining = run_budget.left(env)
        if running:
            await asyncio.wait(running, timeout=min(HANDOVER_SECONDS, remaining)
                               if remaining is not None else HANDOVER_SECONDS)
        async with self.lock:
            runs: list[BasicCheckRun] = []
            notes: list[str] = []
            size: dict = {}
            if any(not task.done() for task in self.jobs.values()):
                setup_errors.append('a check is already running; submission checks were not started')
            else:
                try:
                    manifest = load_inference_manifest(self.workspace.package / 'inference.json')
                    runs, notes = basic_check_plan(manifest)
                except Exception as exc:
                    setup_errors.append(f'check setup: {exc}')
                else:
                    try:
                        size = size_comparison(manifest)
                    except Exception as exc:
                        setup_errors.append(f'size comparison: {exc}')
            parent_id = uuid.uuid4().hex
            try:
                workers = basic_check_workers(checker_env(env, self.limits), runs)
            except ValueError as exc:
                setup_errors.append(f'search workers: {exc}')
                workers = {run.mode: 1 for run in runs}

            async def run_one(run: BasicCheckRun) -> dict:
                child_id = uuid.uuid4().hex
                remaining = run_budget.left(env)
                seconds = min(run.seconds, remaining) if remaining is not None else run.seconds
                row = {'check': run.check, 'mode': run.mode, 'job_id': child_id, 'limit_seconds': seconds,
                       'workers': workers[run.mode]}
                if seconds <= 0:
                    return {**row, 'state': 'not_run', 'error': 'the total run deadline has expired'}
                try:
                    limits = checker_env(env, self.limits)
                    limits[CHECK_MINUTES_ENV] = f'{seconds / 60:g}'
                    limits[WORKERS_ENV] = str(workers[run.mode])
                    refine = self._resolve(run.check, None, run.depth,
                                           seconds / 60 if run.mode == 'walk' else None, None, None)
                    result = await self._check('refinement', '', None, child_id, refine=refine,
                                               requested_by='driver', env=limits, max_seconds=seconds,
                                               wall_seconds=seconds)
                    details = result.get('result') or {}
                    return {**row, 'state': result.get('state'), 'status': result.get('status'),
                            'model': result.get('model'),
                            **{key: details[key] for key in ('ambiguous_steps', 'first_ambiguous_step')
                               if isinstance(details, dict) and key in details}}
                except Exception as exc:
                    return {**row, 'state': 'error', 'error': str(exc)[:1000]}

            async def run_all() -> dict:
                rows = await asyncio.gather(*(run_one(run) for run in runs))
                report = {'schema': 1, 'runs': rows, 'notes': notes, 'size': size,
                          'setup_errors': setup_errors, 'wall_limit_seconds': BASIC_SECONDS}
                try:
                    # Whether the walks and the replayed paths saw each critical action take place.
                    critical = self.evidence_summary().get('critical_actions')
                except Exception as exc:
                    critical = {'error': str(exc)[:500]}
                if critical is not None:
                    report['critical_actions'] = critical
                run_id = self.record_note(BASIC_CHECK_KIND, {"report": report}, report, captured=captured,
                                          status='error' if setup_errors else 'recorded')
                return {**report, 'run_id': run_id}

            task = asyncio.create_task(run_all())
            self.jobs[parent_id] = task
        try:
            return await task
        finally:
            self.jobs.pop(parent_id, None)

    def _running_checks(self, layer: str | None = None, *, ending: str | None = None,
                        scoped: bool = False) -> list[asyncio.Task]:
        """Live checks that can conflict with the given layer, or all layers. A ``scoped`` check (one
        action's goals) does not conflict with a check of picked premises (a sweep, or named goals)."""
        return [task for job, task in self.jobs.items()
                if job != ending and job not in self.proof_jobs and not task.done()
                and not (scoped and job in self.premise_jobs)
                and (layer is None or self.invariant_jobs.get(job) in (None, layer))]

    def _static_refusal(self, layer: str) -> None:
        """Raise, at once, what the policy refuses in ``layer``'s model (`refuse_layer_model`), naming the
        file and whose it is: the agent's to fix, or the chain store's (a version no agent may edit:
        a tool problem to report). Nothing when the manifest cannot be read: the check says why."""
        try:
            manifest = load_inference_manifest(self.workspace.package / 'inference.json')
            target = manifest.layer(layer)
        except (ManifestError, OSError):
            return
        try:
            refuse_layer_model(manifest, layer)
        except VeilRunnerError as exc:
            package = self.workspace.package.resolve()
            model = target.model.resolve()
            path = str(model.relative_to(package)) if model.is_relative_to(package) else model.name
            whose = ("the chain store's (a version no agent may edit: report it with report_tool_problem)"
                     if model.is_relative_to(package / CHAIN_STORE) else "the agent's")
            raise ValueError(f'refused before Lean runs: {path}, {whose}: {exc}') from None

    async def check(self, kind: str | None = None, layer: str = 'baseline',
                    timeout: int | None = None, action: str | None = None,
                    review_after: int | None = None, mode: str | None = None,
                    depth: int | None = None, minutes: float | None = None,
                    check: str | None = None, seed: int | None = None,
                    classify_depth: int | None = None, max_seconds: float | None = None, gate: bool = False,
                    debug_audit: bool = False, scratch: bool = False, wait: bool = True,
                    rerun_unknown: bool = False, wall_seconds: float | None = None, *,
                    requested_by: str = 'author', env: dict[str, str] | None = None,
                    premises: dict | None = None, proof: str | None = None) -> dict:
        kind = kind or ('refinement' if check is not None else 'invariants')
        if type(wait) is not bool:
            raise ValueError('wait must be a boolean')
        # An invariant check is full (every goal run: the only kind a gate takes) or
        # incremental (the goals the SMT results table decides reused, `smt_cache`).
        incremental = False
        if mode in INVARIANT_MODES:
            if kind != 'invariants':
                raise ValueError(f'mode {mode} is only valid for invariant checks')
            incremental, mode = mode == INCREMENTAL, None
        if type(rerun_unknown) is not bool or (rerun_unknown and not incremental):
            raise ValueError('rerun_unknown is a boolean, only valid with mode incremental')
        if incremental and gate:
            raise ValueError('a gate check is a full check')
        if premises is not None and selection_off():
            raise ValueError('--smt-premise-selection-off disables check_premises')
        if premises is not None and (kind != 'invariants' or incremental or gate or action
                                     or mode is not None):
            raise ValueError('a check of picked premises (check_premises) runs only its goals')
        if proof is not None and (kind != 'invariants' or incremental or gate or premises is not None
                                  or mode is not None):
            raise ValueError('a proof check (check_proof) runs only its proof')
        if minutes is not None and (isinstance(minutes, bool) or not isinstance(minutes, (int, float))
                                    or not math.isfinite(minutes) or minutes <= 0):
            raise ValueError('minutes must be a positive number')
        # The layer's whole check takes its certificate: a goal with an entry is proven with it alone.
        certificate = (kind == 'invariants' and not incremental and not action and premises is None
                       and proof is None)
        if kind == 'status':
            raise ValueError(STATUS_REMOVED)
        if kind not in KINDS:
            raise ValueError('kind must be invariants or refinement')
        validate_layer(layer)
        if layer == 'ghost' and kind == 'invariants':
            load_inference_manifest(self.workspace.package / 'inference.json').layer(layer)
        draft_sweep = premises is not None and 'chain_draft' in premises
        if is_sketch(layer) and not draft_sweep:
            if kind != 'invariants':
                raise ValueError('a sketch has invariant checks only')
            load_inference_manifest(self.workspace.package / 'inference.json').layer(layer)
        if kind == 'invariants' and requested_by != 'driver' and not draft_sweep and not selection_off():
            # A malformed component tag would end the job with no result (`ladder.with_ladder`): the
            # agent hears so now. (The driver's check keeps its record of the failure.)
            try:
                clause_components(load_inference_manifest(self.workspace.package / 'inference.json')
                                  .layer(layer).invariant_text())
            except VeilRunnerError as exc:
                raise ValueError(f'the {layer} layer\'s {exc}') from None
            except (ManifestError, OSError):
                pass  # the job reports these as it did
        # A gate's whole check of an invariant layer, the verdict of record, reuses no record: every
        # certificate entry is proven again in its one Lean run (each hand proof elaborated again), which has
        # a limit of its own (`GATE_RUN_SECONDS`).
        reuse = not (certificate and gate is True)
        run_limit = GATE_RUN_SECONDS if not reuse else LEAN_RUN_SECONDS
        if timeout is None:
            # A refinement check runs within the check limit; any other, one
            # Lean run at a time, within its own.
            timeout = None if kind == 'refinement' else run_limit
        elif type(timeout) is not int or not 1 <= timeout <= run_limit:
            raise ValueError(f'timeout must be 1..{run_limit} seconds per Lean run')
        if action and kind != 'invariants':
            raise ValueError('action is only valid for invariant checks')
        if action and not re.fullmatch(r"[^\W\d][\w.']*", action):
            raise ValueError('invalid action name')
        if action and action not in (INITIALIZER, DERIVATION):
            # Lean would say so only after elaborating the whole model.
            target = load_inference_manifest(self.workspace.package / 'inference.json').layer(layer)
            known = model_actions(target.model.read_text(encoding='utf-8'))
            if action not in known:
                names = ", ".join(known) or "none"
                raise ValueError(f'no action {action} in the {layer} model; its actions are {names}, '
                                 f'with {INITIALIZER} for initialization and {DERIVATION} for derivations')
        if kind == 'invariants' and not draft_sweep:
            # What the policy refuses before Lean runs is said now, not as a job's later error.
            self._static_refusal(layer)
        if mode == 'auto':
            if kind != 'refinement' or check is not None:
                raise ValueError('mode auto is a refinement check of its own; give no check name')
            if any(v is not None for v in (depth, seed, classify_depth)):
                raise ValueError('an auto check takes only timeout and minutes: it sets its runs\' depth itself')
        elif check is None:
            # Without a check name, mode picks the first declared check of that mode.
            if (mode or 'bfs') not in ('bfs', 'walk', 'bmc'):
                raise ValueError('an invariant check\'s mode is full or incremental' if kind == 'invariants'
                                 else 'mode must be bfs, walk, bmc or auto')
            if (mode or 'bfs') != 'bfs' and kind != 'refinement':
                raise ValueError('mode is only valid for refinement checks')
            if mode == 'bmc' and (type(depth) is not int or depth < 0):
                raise ValueError('a bmc check needs depth, a non-negative integer')
        elif kind != 'refinement':
            raise ValueError('check names a refinement check; kind must be refinement')
        if kind != 'refinement' and (seed is not None or classify_depth is not None):
            raise ValueError('seed and classify_depth are only valid for refinement checks')
        if review_after is not None and (type(review_after) is not int or not 1 <= review_after <= MAX_REVIEW_SECONDS):
            raise ValueError(f'review_after must be 1..{MAX_REVIEW_SECONDS} seconds')
        if max_seconds is not None and (isinstance(max_seconds, bool) or not isinstance(max_seconds, (int, float))
                                        or not math.isfinite(max_seconds) or not max_seconds > 0):
            raise ValueError('max_seconds must be a positive number of seconds')
        if requested_by not in ROLES:
            raise ValueError('requested_by must be ' + ', '.join(ROLES))
        if wall_seconds is not None and (requested_by != 'driver' or type(wall_seconds) not in (int, float)
                                         or not math.isfinite(wall_seconds) or wall_seconds <= 0):
            raise ValueError('wall_seconds requires a driver check and a positive finite limit')
        if type(gate) is not bool or (gate and (requested_by != 'driver' or max_seconds is None)):
            raise ValueError('gate requires a driver check with an explicit max_seconds')
        auto = kind == 'refinement' and mode == 'auto'
        refine = (self._resolve(check, mode, depth, None, seed, classify_depth)
                  if kind == 'refinement' and not auto else None)
        # A walk's minutes are its run's time limit; any other check's, a cap
        # on its job's limit, below the check limit and never above it.
        limit_minutes = None
        if refine is not None and refine['mode'] == 'walk':
            refine = self._resolve(check, mode, depth, minutes, seed, classify_depth)
        else:
            limit_minutes = minutes
        if type(scratch) is not bool:
            raise ValueError('scratch must be a boolean')
        if scratch and (refine is None or refine['mode'] not in BOUND_MODES or gate):
            raise ValueError('scratch runs one bfs, walk or abstract_model check as its own file declares it')
        if refine is not None and refine['mode'] == 'bmc':
            earlier = self._bmc_limit(refine)
            if earlier is not None:
                raise ValueError(f"BMC already returned unknown at depth {earlier['depth']} for unchanged inputs "
                                 f"(run {earlier['run_id']}); refusing that depth or deeper until the inputs change")
        # Agents use the check limit. Driver experiments and prerequisite
        # rechecks carry the pipeline's separately configured wall-time budget.
        job_env = checker_env(env, self.limits)
        if type(debug_audit) is not bool or (debug_audit and requested_by != 'driver'):
            raise ValueError("debug_audit is the driver's alone (its own socket)")
        if debug_audit:
            if kind != 'refinement':
                raise ValueError('debug audit requires a refinement check')
            from .debug_runtime import audit_environment

            audit_environment(job_env, handoff=bool(refine and refine['mode'] == 'walk'))
        if scratch and refine is not None:
            refine = {**refine, 'scratch': True}
        searched = kind == 'refinement' and (refine is None or refine['mode'] != 'transfer')
        selected = minutes_from_env(CHECK_MINUTES_ENV if searched else INVARIANT_MINUTES_ENV,
                                    DEFAULT_CHECK_MINUTES if searched else DEFAULT_INVARIANT_MINUTES, env=job_env)
        # A walk searches for its own minutes (the request's, else its manifest entry's; `walk_minutes`,
        # at most `WALK_CEILING_MINUTES`), beyond the check limit when they are more; an auto check for
        # what its declared walks need (`auto_minutes`).
        if refine is not None and refine['mode'] == 'walk':
            asked = refine['requested'].get('minutes', refine['defaults']['minutes'])
            if asked is not None:
                selected = max(selected, walk_minutes(asked))
        if auto:
            spec = load_inference_manifest(self.workspace.package / 'inference.json').require_refinement()
            selected = auto_minutes([walk_minutes(step.minutes) for step in auto_schedule(spec)
                                     if step.mode == 'walk' and step.minutes is not None], selected)
        if requested_by == 'driver' and max_seconds is not None:
            selected = max_seconds / 60
        if gate:
            assert max_seconds is not None
            selected = max_seconds / 60
            job_env['INVEIL_CHECK_PURPOSE'] = 'gate'
        job_env.update({CHECK_MINUTES_ENV: f'{selected:g}', JOB_ENV: '1'})
        maximum = selected * 60
        if limit_minutes is not None:
            maximum = min(maximum, limit_minutes * 60)
        max_seconds = min(max_seconds, maximum) if max_seconds is not None else maximum
        # The author has no walk/auto exception to the ten-minute limit.
        # This also caps cold compilation and process exit, not just searching.
        author_wall = self._author_wall(requested_by)
        if author_wall is not None:
            max_seconds = min(max_seconds, author_wall)
            wall_seconds = min(wall_seconds, author_wall) if wall_seconds is not None else author_wall
        job_env[CHECK_MINUTES_ENV] = f'{max_seconds / 60:g}'
        if kind != 'refinement':
            timeout = min(timeout or run_limit, max(1, math.floor(maximum)))
        # Only invariant checks have layer-specific results and inputs.
        scope = layer if kind == 'invariants' else None
        # One action's goals (a derivation's, the initializer's) may run beside a sweep of the same layer.
        scoped = kind == 'invariants' and bool(action) and premises is None and proof is None and not gate
        running = self._running_checks(scope, scoped=scoped)
        waited = bool(running) and requested_by == 'driver'
        if waited:
            # The driver runs between agent turns: a job still running is most
            # likely one the last turn's MCP server left, which the daemon kills
            # once that server's connection closes. Give it time to.
            await asyncio.wait(running, timeout=HANDOVER_SECONDS)
        async with self.lock:
            if proof is None and (live := self._running_checks(scope, scoped=scoped)):
                beside = ('. A check of one action (action=...) can run beside a check of picked premises'
                          if kind == 'invariants' and not selection_off()
                          and all(job in self.premise_jobs for job, task in self.jobs.items() if task in live) else '')
                raise ValueError('a check is already running; continue_check or cancel_check first'
                                 + (f' (waited {HANDOVER_SECONDS} s for it to end)' if waited else '') + beside)
            job_limit = self.job_limit if requested_by != 'driver' else None
            if job_limit is not None and job_limit.full():
                raise ValueError(f'{job_limit.limit} checks are already running in this checker service; '
                                 'try again once one has ended')
            if proof is None:
                self._apply_pending()
            job_id = uuid.uuid4().hex
            if proof is not None:
                self.proof_jobs.add(job_id)
            if premises is not None:
                self.premise_jobs.add(job_id)
            if auto:
                job_env['INVEIL_AUTO_SESSION'] = job_id
            job_layer = layer if kind == 'invariants' else ''
            task = asyncio.create_task(
                self._auto(job_id, timeout, requested_by, job_env, max_seconds,
                           wall_seconds=wall_seconds) if auto else
                self._check(kind, job_layer, timeout, job_id, action, refine, requested_by, job_env, max_seconds,
                            incremental=incremental, rerun_unknown=rerun_unknown,
                            certificate=certificate, reuse=reuse, premises=premises, proof=proof,
                            wall_seconds=wall_seconds))
            self.jobs[job_id] = task
            if proof is None and scope is not None:
                self.invariant_jobs[job_id] = scope
                task.add_done_callback(lambda _: self.invariant_jobs.pop(job_id, None))
            if premises is not None:
                task.add_done_callback(lambda _: self.premise_jobs.discard(job_id))
            if self.job_limit is not None:
                self.job_limit.add(task)
        interval = review_interval(expected_seconds(auto, refine, job_env))
        if interval is not None:
            self.intervals[job_id] = interval
            review_after = interval
        if not wait:
            # Started: the caller waits with continue_check or its host's job notification.
            return {'job_id': job_id, 'state': 'running', 'kind': kind,
                    **({'check': refine['name'], 'mode': refine['mode']} if refine is not None else {}),
                    **({'mode': 'auto'} if auto else {}), **({'mode': INCREMENTAL} if incremental else {}),
                    **({'mode': PREMISES} if premises is not None else {}),
                    **({'mode': PROOF} if proof is not None else {}),
                    'expected_seconds': expected_seconds(auto, refine, job_env), 'limit_seconds': max_seconds,
                    'next': 'continue_check(job_id) waits on it; cancel_check(job_id) stops it'}
        # A sketch's check is a Sketcher's in a subagent sketch run: its wait never takes the author's
        # finished background tasks (`_takes_background`). Checks of picked premises
        # (`check_premises`) also wait without taking finished background tasks.
        background = requested_by == 'author' and premises is None and self._takes_background(layer)
        if review_after is None:
            return await (self._wait_to_end(job_id, task) if background else task)
        return await self.continue_check(job_id, review_after, background=background)

    async def _wait_to_end(self, job_id: str, task: asyncio.Task) -> dict:
        """Wait for the job to end; a finished background task of the author ends the wait at once."""
        try:
            while not task.done():
                if self.background:
                    return self._take_background(job_id)
                await asyncio.wait({task}, timeout=1)
            return task.result()
        except asyncio.CancelledError:
            cancel_job(task)
            await asyncio.gather(task, return_exceptions=True)
            raise

    def _resolve(self, name: str | None, mode: str | None, depth: int | None, minutes: float | None,
                 seed: int | None, classify_depth: int | None) -> dict:
        """The declared check a refinement call runs, and the parameters it overrides."""
        manifest = load_inference_manifest(self.workspace.package / 'inference.json')
        spec = manifest.require_refinement()
        if name is None:
            # The verdict check by default (a walk, where the verdict is one).
            target = spec.check(spec.verdict) if mode is None else spec.first(mode)
            if target is None:
                raise ValueError(f'this package declares no {mode} check; name a declared check with check=NAME')
        else:
            if not isinstance(name, str):
                raise ValueError('check must name a check in refinement.checks')
            target = spec.check(name)
            if mode is not None and mode != target.mode:
                raise ValueError(f'{target.name} is a {target.mode} check, not {mode}')
        given = {'minutes': minutes, 'seed': seed, 'depth': depth, 'classify_depth': classify_depth}
        extra = [key for key, value in given.items() if value is not None and key not in CHECK_PARAMETERS[target.mode]]
        if extra:
            raise ValueError(f"{', '.join(extra)} does not apply to {target.name}, a {target.mode} check")
        if minutes is not None and (isinstance(minutes, bool) or not isinstance(minutes, (int, float)) or minutes <= 0):
            raise ValueError('minutes is a positive time limit for walk checks only')
        for key in ('seed', 'depth', 'classify_depth'):
            number = given[key]
            if number is not None and (type(number) is not int or number < 0):
                raise ValueError(f'{key} must be a non-negative integer')
        if target.mode == 'bmc' and depth is None and target.depth is None:
            raise ValueError(f'a bmc check needs depth, a non-negative integer; {target.name} declares none')
        return {'name': target.name, 'mode': target.mode, 'declaration': target.declaration,
                'config': target.config, 'source': str(target.source.relative_to(manifest.root)),
                'verdict': target.name == spec.verdict,
                'bmc_inputs': bmc_inputs_key(manifest, target) if target.mode == 'bmc' else None,
                'requested': {key: value for key, value in given.items() if value is not None},
                'defaults': {'minutes': target.minutes, 'depth': target.depth,
                             'classify_depth': target.classify_depth}}

    def _bmc_limit(self, refine: dict) -> dict | None:
        from inveil import bmc_limits
        requested = refine['requested'].get('depth', refine['defaults']['depth'])
        if type(requested) is not int:
            return None
        key = refine['bmc_inputs']
        earlier = self.bmc_unknowns.get(key)
        if earlier is None:
            earlier = bmc_limits.load(REPO, self.workspace.package, key)
            if earlier is not None:
                self.bmc_unknowns[key] = earlier
        return earlier if earlier is not None and requested >= earlier['depth'] else None

    def _remember_bmc(self, refine: dict, payload: dict, run_id: str) -> None:
        if refine.get('mode') != 'bmc' or not refine.get('bmc_inputs'):
            return
        summary = outcome(payload)
        if summary.get('status') != 'unknown' or type(summary.get('unknown_depth')) is not int:
            return
        from inveil import bmc_limits
        key = refine['bmc_inputs']
        earlier = self.bmc_unknowns.get(key)
        if earlier is None or earlier['depth'] > summary['unknown_depth']:
            self.bmc_unknowns[key] = {'depth': summary['unknown_depth'], 'result': payload['result'], 'run_id': run_id}
        try:
            bmc_limits.remember(REPO, self.workspace.package, key, summary['unknown_depth'], payload['result'], run_id)
        except (OSError, ValueError, RuntimeError) as exc:
            payload['bmc_limit_cache_error'] = str(exc)

    async def continue_check(self, job_id: str, review_after: int = MIN_REVIEW_SECONDS,
                             wake_on_slow_goal: bool = False, *, background: bool = False) -> dict:
        """Wait on a live job until it ends or ``review_after`` passes. Slow goals (much longer than
        their history, or 60 s without one) are listed in the review; only with ``wake_on_slow_goal``
        does the first of them end the wait early: on large models many goals legitimately take minutes,
        and an early return costs the agent a turn at its whole context. With ``background`` (an
        author's wait), a finished background task of the author ends it at once (`background_done`)."""
        if type(review_after) is not int or not 1 <= review_after <= MAX_REVIEW_SECONDS:
            raise ValueError(f'review_after must be 1..{MAX_REVIEW_SECONDS} seconds')
        # A job whose length is known is reviewed at its own interval, never sooner.
        interval = self.intervals.get(job_id)
        if interval is not None:
            review_after = max(review_after, interval)
        task = self.jobs.get(job_id)
        if task is not None and task.cancelled():
            # Cancelled with an earlier wait (an agent turn that ended): awaiting it would raise
            # CancelledError into this call, which then never answers.
            self.jobs.pop(job_id, None)
            task = None
        if task is None:
            job = self.workspace.job(job_id)
            state = self.workspace.read_json(job / 'job.json')
            if state['state'] == 'running':
                raise ValueError('server no longer owns this job; retained state is not a live handle')
            return self.workspace.inspect(job_id)
        deadline = time.monotonic() + review_after
        try:
            while True:
                if (background and self.background and not task.done() and job_id not in self.premise_jobs
                        and self._takes_background(self.invariant_jobs.get(job_id))):
                    return self._take_background(job_id)
                try:
                    result = await asyncio.wait_for(
                        asyncio.shield(task), min(1, max(.01, deadline - time.monotonic())))
                    self._forget_returned(job_id)
                    return result
                except asyncio.TimeoutError:
                    if task.done():
                        self._forget_returned(job_id)
                        return task.result()
                    progress = self.progress(job_id)
                    slow = self.slow_goals.setdefault(job_id, [])
                    for goal in progress.get('running_goals', []):
                        key = goal['group'] + '/' + goal['clause']
                        historical = goal.get('historical_seconds')
                        threshold = max(20, 3 * historical) if historical is not None else 60
                        if goal['elapsed_seconds'] > threshold and key not in self.reviewed.setdefault(job_id, set()):
                            self.reviewed[job_id].add(key)
                            if not wake_on_slow_goal or job_id in self.slow_woken:
                                # Only the first slow goal of a job wakes the agent; later ones
                                # wait for the review deadline.
                                slow.append(goal)
                                continue
                            self.slow_woken.add(job_id)
                            progress['event'] = 'slow_goal'
                            progress['trigger'] = goal
                            self.workspace.write_json(self.workspace.job(job_id) / 'summary.json', progress)
                            return self._running_view(job_id, progress)
                    if time.monotonic() >= deadline:
                        if slow:
                            progress['slow_goals'] = self.slow_goals.pop(job_id)
                        from .debug_runtime import event as debug_event

                        debug_event('check_pending', package=self.workspace.package, job_id=job_id)
                        if interval is not None:
                            progress['review_after'] = interval
                            progress['note'] = ('this check runs for a known time: continue_check waits '
                                                f'{interval} s between reviews, whatever shorter value is given')
                        return self._running_view(job_id, progress)
        except asyncio.CancelledError:
            cancel_job(task)
            await asyncio.gather(task, return_exceptions=True)
            raise

    def _forget_returned(self, job_id: str) -> None:
        self.live_goals.pop(job_id, None)
        self.returned.pop(job_id, None)

    def _running_view(self, job_id: str, progress: dict) -> dict:
        """What a review of the running job ``job_id`` returns to the agent: its ``progress`` with only
        what is new since this job's previous review: the goals newly not proven (``new_unresolved``,
        at most `NEW_GOALS_SHOWN`; the others in a later review), the goals proven since
        (``proven_since_last``), the new slow goals; not the whole list of goals not proven, which the
        result when the job ends gives (and `summary.json`, written whole, keeps)."""
        seen = self.returned.setdefault(job_id, {'ids': set(), 'proven': 0})
        view = {k: v for k, v in progress.items()
                if k not in ('input_hashes', 'unresolved', 'delta', 'running_goals')}
        if slow := progress.get('slow_goals'):
            view['slow_goal_count'] = len(slow)
            view['slow_goals'] = sorted(slow, key=lambda goal: -goal['elapsed_seconds'])[:SLOW_GOALS_SHOWN]
        if job_id in self.live_goals:
            new = [goal for goal in self.live_goals[job_id] if goal['id'] not in seen['ids']]
            view['new_unresolved'] = new[:NEW_GOALS_SHOWN]
            if len(new) > NEW_GOALS_SHOWN:
                view['new_unresolved_more'] = len(new) - NEW_GOALS_SHOWN
            seen['ids'].update(goal['id'] for goal in view['new_unresolved'])
        proven = (progress.get('counts') or {}).get('proven')
        if isinstance(proven, int):
            view['proven_since_last'] = proven - seen['proven']
            seen['proven'] = proven
        view['shows'] = ('only what is new since the previous review of this job (new_unresolved, '
                         'proven_since_last, slow_goal_count and a slow_goals sample); '
                         'the result when the check ends lists every goal')
        return view

    def progress(self, job_id: str) -> dict:
        job = self.workspace.job(job_id)
        if job_id in self.jobs and not self.workspace.exists(job / 'job.json'):
            # Created, not yet run: a wait that a finished background task ends at once reviews it here.
            return {'job_id': job_id, 'state': 'running', 'event': 'review_budget', 'elapsed_seconds': 0.0,
                    'established': False, 'phase': 'starting'}
        state = self.workspace.read_json(job / 'job.json')
        progress = {'job_id': job_id, 'state': state['state'], 'event': 'review_budget',
                    'elapsed_seconds': round(time.time() - state['started_at'], 1),
                    'established': False, 'input_hashes': state['input_hashes']}
        if state.get('mode') == 'auto':
            private = self.private.get(job_id)
            try:
                data = json.loads((private / 'progress.json').read_bytes()) if private is not None else {}
            except (OSError, ValueError):
                data = {}
            progress.update(phase=data.get('phase', state.get('progress')), steps=data.get('steps', []),
                            bmc_skip_reason=data.get('bmc_skip_reason'))
            self.workspace.write_json(job / 'summary.json', progress)
            return progress
        live = self.live_checks.get(job_id)
        try:
            progress['inputs_unchanged'] = (live() if live is not None
                                            else fingerprint(inputs(self.workspace.package)) == state['input_hashes'])
        except (OSError, ValueError):
            progress['inputs_unchanged'] = False
        # A live job's checker writes its progress in the job's private directory.
        private = self.private.get(job_id)
        data = None
        try:
            if private is not None:
                data = json.loads((private / 'progress.json').read_bytes())
            elif self.workspace.exists(job / 'progress.json'):
                data = self.workspace.read_json(job / 'progress.json')
        except (OSError, ValueError):
            data = None  # not written yet, or half written
        if isinstance(data, dict) and 'results' in data:
            result = data['results']
            obligations = [o.to_object() for o in backend_obligations(result)]
            previous = self.workspace.previous(state['kind'], state['layer'], state.get('action'))
            historical = {(o['group'], o['clause']): o.get('timing', {}).get('successfulDischargerTime')
                          for o in (previous or {}).get('obligations', [])}
            progress.update(summarize({'result': 'running', 'obligations': obligations}, previous))
            # The goals decided and not proven, whole, for the agent's review (`_running_view`).
            self.live_goals[job_id] = [display_goal(dict(o, id=obligation_id(o))) for o in obligations
                                       if o.get('status') in ('failed', 'unknown', 'timeout', 'error')]
            progress['phase'] = 'verification'
            running = []
            for o in obligations:
                for variants in o.get('dischargers', []):
                    for d in variants:
                        # An attempt with a time has ended: Veil reports it as running until
                        # its manager takes the result in (`publishedTimes` in VeilHarness).
                        if (d['status'] == 'running' and d.get('startTime') is not None
                                and d.get('time') is None):
                            old_ms = historical.get((o['group'], o['clause']))
                            running.append({'group': o['group'], 'clause': o['clause'],
                                'elapsed_seconds': max(0, (result['serverTime'] - d['startTime']) / 1000),
                                'historical_seconds': old_ms / 1000 if old_ms is not None else None})
            progress['running_goals'] = sorted(running, key=lambda x: -x['elapsed_seconds'])[:8]
        else:
            progress['phase'] = 'preparing_or_compiling'
            if private is not None and state['kind'] == 'invariants':
                progress.update(component_check_progress(composition_progress_file(private / 'progress.json')))
            try:
                # A bfs or walk check writes what it is doing here once its search phase starts.
                if private is not None and state.get('check') is not None:
                    progress['phase'] = (private / 'search.started').read_text(errors='replace')[:200]
            except OSError:
                pass  # not started yet
        self.workspace.write_json(job / 'summary.json', progress)
        return progress

    async def cancel_check(self, job_id: str) -> dict:
        task = self.jobs.get(job_id)
        if task is None:
            raise ValueError('job has no live handle in this server')
        cancel_job(task)
        await asyncio.gather(task, return_exceptions=True)
        return self.workspace.inspect(job_id)

    async def close(self) -> None:
        for task in self.jobs.values():
            cancel_job(task)
        await asyncio.gather(*self.jobs.values(), return_exceptions=True)
        await asyncio.to_thread(self.proof_beam.close)

    def _rows(self, captured: dict[str, bytes | None] | None = None) -> list[dict]:
        """Every record, oldest first, with validity and currency as of now:
        the package's own ledger from before the evidence store (legacy), then
        the store's."""
        def stored(store: EvidenceStore) -> list[Entry]:
            return store.ledger.read(lambda run_id: store.job(run_id) / 'result.json')

        def finished(entry: Entry) -> float:
            at = entry.record.get('finished_at') if entry.record is not None else None
            return float(at) if isinstance(at, (int, float)) and not isinstance(at, bool) else 0.

        # Oldest first by when each run finished, whichever store holds it: "latest" is by time.
        entries = sorted([*legacy(self.workspace.package), *(entry for store in self.stores for entry in stored(store))],
                         key=finished)
        package = self.workspace.package
        cache: dict = {} if captured is None else {'captured': captured}

        def current(check: dict) -> dict | None:
            key = (check.get('kind'), check.get('name'), check.get('layer'), check.get('mode'))
            if key not in cache:
                try:
                    if check.get('kind') in NOTE_KINDS:
                        if 'captured' not in cache:
                            cache['captured'] = inputs(package)
                        cache[key] = note_fingerprint(cache['captured'], check['kind'])
                    elif check.get('kind') == 'refinement':
                        if 'manifest' not in cache:
                            cache['manifest'] = load_inference_manifest(package / 'inference.json')
                        manifest = cache['manifest']
                        spec = manifest.require_refinement().check(check.get('name'))
                        cache[key] = check_inputs(manifest, spec)
                    elif check.get('kind') == 'status':
                        if 'captured' not in cache:
                            cache['captured'] = inputs(package)
                        cache[key] = fingerprint(cache['captured'])
                    elif check.get('kind') == 'invariants':
                        if 'captured' not in cache:
                            cache['captured'] = inputs(package)
                        cache[key] = layer_fingerprint(cache['captured'], str(check.get('layer')))
                    else:
                        cache[key] = None
                except (OSError, ValueError, KeyError, TypeError):
                    cache[key] = None
            return cache[key]

        rows = []
        for entry in entries:
            row = view(entry)
            row['evidence'] = evidence(entry.validity, entry.record, self.service)
            if entry.record is not None and isinstance(entry.record.get('check'), dict):
                row['currency'], changed = currency(entry.record, current(entry.record['check']))
                if changed:
                    row['changed'] = changed
            row.setdefault('check', {})
            rows.append(row)
        return rows

    def visible_rows(self, role: str) -> list[dict]:
        """The records ``role``'s tools show (`inveil.record_kinds.visible`)."""
        return [row for row in self._rows() if visible(row['check'].get('kind'), role)]

    def runs(self, check: str | None = None, mode: str | None = None, kind: str | None = None,
             currency: str | None = None, validity: str | None = None, state: str | None = None,
             offset: int = 0, limit: int = 10, evidence: bool | None = None, *, role: str = 'driver') -> dict:
        """Ledger records for the driver and compact summaries for agents, filtered and paged."""
        for name, value, allowed in (('mode', mode, CHECK_MODES), ('kind', kind, RECORD_KINDS),
                                     ('currency', currency, CURRENCY), ('validity', validity, VALIDITY),
                                     ('state', state, STATES)):
            if value is not None and value not in allowed:
                raise ValueError(f"{name} must be one of {', '.join(allowed)}")
        if type(offset) is not int or offset < 0 or type(limit) is not int or not 1 <= limit <= 50:
            raise ValueError('offset must be nonnegative; limit must be 1..50')
        if evidence is not None and not isinstance(evidence, bool):
            raise ValueError('evidence must be true or false')
        rows = self.visible_rows(role)
        wanted = {'name': check, 'mode': mode, 'kind': kind}
        selected = [row for row in reversed(rows)
                    if all(value is None or row['check'].get(key) == value for key, value in wanted.items())
                    and (currency is None or row.get('currency') == currency)
                    and (validity is None or row['validity'] == validity)
                    and (evidence is None or row['evidence'] == evidence)
                    and (state is None or row.get('state') == state)]
        page = selected[offset:offset + limit]
        # RecordClient reads these hashes to bind driver gates to the checked inputs.
        if role != 'driver':
            page = [{k: v for k, v in row.items() if k != 'inputs'} for row in page]
        return {'runs': page, 'total': len(selected),
                'next_offset': offset + limit if offset + limit < len(selected) else None,
                'records': tally(rows)}

    def inspect_run(self, run_id: str, failure_id: str = '', offset: int = 0, limit: int = 4000, *,
                    role: str = 'driver') -> dict:
        """One run ``role`` may see: its record as of now and its saved summary,
        or a page of its result, read from the evidence store (a legacy
        record's, from the package)."""
        job = self.workspace.job(run_id)
        rows = [row for row in self._rows() if row.get('run_id') == run_id]
        record = next((row for row in rows if row['evidence']), rows[-1] if rows else None)
        if record is not None and not visible(record['check'].get('kind'), role):
            raise ValueError('unknown run ID')
        # A live job has no record yet; its display copy says how it is going.
        stored = record is not None and record['validity'] != 'legacy'
        if not stored and not self.workspace.exists(job / 'job.json'):
            raise ValueError('unknown run ID')
        if failure_id:
            # The page shown is the very bytes checked against the record: the
            # result file can change between the ledger's read and this one.
            validity = record['validity'] if record else 'no_record'
            try:
                store = self._store_of(run_id)
                data = (store.read_bytes(store.job(run_id) / 'result.json') if stored
                        else self.workspace.read_bytes(job / 'result.json'))
            except OSError:
                data = None
            if stored and record is not None and (data is None or digest(data) != record.get('result_sha')):
                validity = 'unreadable'
            result = json.loads(data) if data is not None else None
            live = result is None and not stored
            if live:
                result = self._live_result(run_id, failure_id)
                live = result is not None
            if not isinstance(result, dict):
                raise ValueError('this run has no readable result')
            page = self.workspace.inspect(run_id, failure_id, offset, limit, result=result)
            page['validity'] = validity
            if live:
                page.update(live=True, note='the check is still running: this is its result so far')
            if record and 'currency' in record:
                page['currency'] = record['currency']
            return page
        try:
            summary = self.workspace.read_json(job / 'summary.json')
        except FileNotFoundError:
            # A note has no summary; one the authors may not see has no display copy either.
            store = self._store_of(run_id)
            state = json.loads(store.read_bytes(store.job(run_id) / 'job.json') if stored
                               else self.workspace.read_bytes(job / 'job.json'))
            summary = {k: state.get(k) for k in ('job_id', 'kind', 'layer', 'check', 'mode', 'state')}
        return {'run_id': run_id, 'record': record, 'summary': summary}

    def _live_result(self, job_id: str, failure_id: str) -> dict | None:
        """A running job's goals as its checker's progress data has them so far, whole (as `progress`
        reads them); None for a job not running. A goal not decided yet is refused."""
        job = self.workspace.job(job_id)
        try:
            if self.workspace.read_json(job / 'job.json').get('state') != 'running':
                return None
        except (OSError, ValueError):
            return None
        private = self.private.get(job_id)
        try:
            data = (json.loads((private / 'progress.json').read_bytes()) if private is not None
                    else self.workspace.read_json(job / 'progress.json'))
        except (OSError, ValueError):
            data = None  # not written yet, or half written
        obligations = ([o.to_object() for o in backend_obligations(data['results'])]
                       if isinstance(data, dict) and 'results' in data else [])
        def decided(o: dict) -> bool:
            # Veil can close a VC as unknown while its next attempt (the fmf-on one, a later rung) is
            # starting (`harnessDone` in VeilHarness): an attempt not ended leaves it undecided. A
            # counterexample ends the goal's attempts; the ones not started then never start.
            pending = {d.get('status') for variants in o.get('dischargers', []) for d in variants}
            return o['status'] == 'failed' or (o['status'] in ('unknown', 'timeout', 'error')
                                               and not pending & {'running', 'notStarted'})

        if failure_id != 'full' and not any(obligation_id(o) == failure_id and decided(o) for o in obligations):
            raise ValueError('goal not decided yet; the check is still running or queued')
        return {'result': 'running', 'obligations': obligations, 'partial': True} if obligations else None

    def evidence_summary(self, check: str | None = None, *, role: str = 'driver') -> dict:
        """Per declared refinement check, what the protected records establish
        and where they fall short; for a bfs, walk or abstract_model check, what
        its latest run ran beside the abstraction criterion's entry for it (the
        judge's reference, `against_reference`)."""
        manifest = load_inference_manifest(self.workspace.package / 'inference.json')
        spec = manifest.require_refinement()
        targets = [spec.check(check)] if check is not None else list(spec.checks)
        rows = self.visible_rows(role)
        # The abstraction criterion: the judge's reference, which nothing is refused for.
        found = self.abstraction_criterion()
        criterion, record = found if found is not None else (None, None)
        checks = {}
        for target in targets:
            mine = [row for row in rows if row['check'].get('kind') == 'refinement'
                    and row['check'].get('name') == target.name]
            # A cancelled run says nothing; a run whose snapshot changed says nothing in particular.
            finished = [row for row in mine if row['evidence'] and row.get('currency') == 'current'
                        and row.get('state') in ('completed', 'error', 'timeout')]
            latest = finished[-1] if finished else None
            walks = (merge_walks([row for row in finished if row['state'] == 'completed'])
                     if target.mode == 'walk' else None)
            entry: dict[str, Any] = {'mode': target.mode, 'source': str(target.source.relative_to(self.workspace.package)),
                     'verdict': target.name == spec.verdict, 'latest': latest, 'records': tally(mine),
                     'gaps': check_gaps(target.mode, latest, finished, walks)}
            gaps: list[dict] = entry['gaps']
            if walks is not None:
                entry['walks'] = walks
            if target.mode in BOUND_MODES:
                # What the latest run ran, beside the judge's reference for the check.
                reference = criterion.entry(target.name) if criterion is not None else None
                if reference is not None and reference.mode != target.mode:
                    reference = None
                differs, below = against_reference(latest, reference)
                entry.update(ran=((latest or {}).get('check') or {}).get('ran'),
                             reference=reference_object(reference) if reference is not None else None,
                             differs=differs)
                gaps += below
            checks[target.name] = entry
        records = tally(rows)
        integrity = []
        if records['unreadable']:
            integrity.append(gap('unreadable_records', f"{records['unreadable']} record(s) whose line or result "
                                                       'file does not read'))
        summary = {'verdict': spec.verdict, 'checks': checks, 'records': records, 'gaps': integrity,
                   'theory_symbols': self._theory_symbols(), 'reference': None}
        windowed = windowed_evidence(spec.verdict_is_sampled, checks.values())
        if windowed is not None:
            summary['windowed_evidence'] = windowed
        if manifest.critical_actions is not None and check is None:
            # Whether a walk or a replayed path saw each critical action take place, over every current run.
            coverage = critical_coverage(
                [item.action for item in load_critical_actions(manifest.critical_actions)],
                [row.get('outcome') or {} for row in rows
                 if row['check'].get('kind') == 'refinement' and row['check'].get('mode') in EXPLICIT_MODES
                 and row['evidence']
                 and row.get('currency') == 'current' and row.get('state') == 'completed'])
            summary['critical_actions'] = {**coverage, 'model': manifest.check_model_name('bfs')}
            if coverage['uncovered']:
                integrity.append(gap('critical_action_not_observed',
                                     ', '.join(item['action'] for item in coverage['uncovered'])))
        if criterion is not None and record is not None:
            summary['reference'] = {
                'run_id': record.get('run_id'), 'reason': record.get('reason'), 'notes': record.get('notes') or [],
                # The reference's entries no declared check of their mode runs, or none has a current run of.
                'not_run': [e.check for e in criterion.entries
                            if check is None and (e.check not in checks or checks[e.check]['mode'] != e.mode
                                                  or checks[e.check]['latest'] is None)]}
        return summary

    def smt_results(self, layer: str | None = None, clause: str | None = None, action: str | None = None,
                    result: str | None = None, job_id: str | None = None, offset: int = 0, limit: int = 50,
                    detail: bool = False, summary: bool = False) -> dict:
        """A page of the package's SMT results table (`smt_cache.listing`)."""
        if type(offset) is not int or offset < 0 or type(limit) is not int or not 1 <= limit <= 200:
            raise ValueError('offset must be nonnegative; limit must be 1..200')
        if type(detail) is not bool or type(summary) is not bool:
            raise ValueError('detail and summary must be booleans')
        return smt_cache.listing(smt_cache.read(self.workspace.package), layer=layer, clause=clause, action=action,
                                 result=result, job_id=job_id, offset=offset, limit=limit, detail=detail, summary=summary)

    def _replays_path(self) -> Path:
        return self.store.root / 'replays.jsonl'

    def replayed(self, layer: str) -> dict[str, dict]:
        """The certificate entries of ``layer`` this service proved again in a
        full check, by entry key (`smt_cache.entry_key`): its own replay
        records in its evidence store, outside every agent's reach. Another
        service's records are not taken, so a check in a process of its own
        replays every entry."""
        try:
            text = self.store.read_bytes(self._replays_path()).decode()
        except (OSError, UnicodeError):
            return {}
        found: dict[str, dict] = {}
        for line in text.splitlines():
            try:
                record = json.loads(line)
            except ValueError:
                continue
            if (isinstance(record, dict) and record.get('service') == self.service and record.get('layer') == layer
                    and isinstance(record.get('key'), str)):
                found[record['key']] = {'job_id': record.get('job_id'), 'rung': record.get('rung'),
                                        'attempt_seconds': record.get('attempt_seconds')}
        return found

    def _verified_proofs(self, layer: str) -> dict[str, dict]:
        """The hand-proof entries of ``layer``'s certificate that a recorded
        check already proved its goal with, by entry key, as `replayed` gives
        them: the replay leaves those proofs out rather than elaborate each one
        again. A proof counts when its ``proof`` row in the SMT results table,
        the one the replay takes (`smt_cache.reusable_proofs`), is one that a
        record of this package's ledger which counts as evidence
        (`ledger.evidence`) gives as well: the row computed from that record's
        result, as the service stored it (`smt_cache.rows`), has the same key,
        so the same proof text, clauses and model
        (`smt_cache.entry_key`). Not from a run that timed out, was cancelled
        or read changed inputs, nor one whose axiom audit failed."""
        package = self.workspace.package
        captured = self._overlaid(inputs(package))
        section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
        clauses = smt_cache.clause_texts((captured.get(str(Path(section.get('invariants') or ''))) or b'').decode())
        library = lemma_library.from_captured(captured, layer)
        keys = [proof for name in section.get('proofs') or []
                if (text := captured.get(str(Path(name)))) is not None
                and (proof := smt_cache.proof_key(str(Path(name)), text.decode(), library)) is not None]
        table = smt_cache.read(package)
        invariants = (captured.get(str(Path(section.get('invariants') or ''))) or b'').decode()
        valid = smt_cache.reusable_proofs(table, layer=layer, model=smt_cache.model_key(captured, layer),
                                          clauses=clauses or {}, keys=keys,
                                          derived=smt_cache.derivations(invariants))
        wanted = {wanted_key for row in valid.values()
                  if (wanted_key := smt_cache.entry_key(layer, row, None)) is not None}
        # The checks whose rows give a wanted entry, newest first: where to look for its record.
        jobs: dict[str, list[str]] = {}
        for row in reversed(table):
            if (row.get('row') == 'proof' and row.get('layer') == layer and isinstance(row.get('job_id'), str)
                    and (row_key := smt_cache.entry_key(layer, row, None)) in wanted):
                jobs.setdefault(str(row_key), []).append(row['job_id'])
        return {key: {'job_id': run_id, 'rung': VERIFIED} for key, run_id in self._recorded_keys(layer, jobs).items()}

    def _recorded_keys(self, layer: str, jobs: dict[str, list[str]]) -> dict[str, str]:
        """Of the entry keys ``jobs`` gives, each with the checks whose rows
        have it (newest first), those a record of this package's ledger which
        counts as evidence (`ledger.evidence`) gives as well, with that
        record's run: the rows computed from the record's result, as the
        service stored it (`smt_cache.rows`), include one with the key. Not
        from a run that timed out, was cancelled or read changed inputs; a
        hand proof's, nor from one whose axiom audit failed."""
        if not jobs:
            return {}

        recorded: dict[str, EvidenceStore] = {}
        for store in self.stores:
            for entry in store.ledger.read(store.job_result):
                record = entry.record
                if (record is not None and evidence(entry.validity, record, self.service)
                        and isinstance(record.get('check'), dict) and record['check'].get('kind') == 'invariants'
                        and record['check'].get('layer') == layer
                        and record.get('state') not in ('timeout', 'cancelled', 'snapshot_modified')):
                    recorded[str(record.get('run_id'))] = store
        given: dict[str, set[str]] = {}
        found: dict[str, str] = {}
        for key, runs in jobs.items():
            for run_id in runs:
                if run_id not in recorded:
                    continue
                if run_id not in given:
                    given[run_id] = set()
                    try:
                        payload = json.loads(recorded[run_id].read_bytes(recorded[run_id].job(run_id) / 'result.json'))
                    except (OSError, ValueError):
                        continue
                    if isinstance(payload, dict):
                        audited = not any(AUDIT_FAILURE in str(error) for error in payload.get('errors') or [])
                        computed = smt_cache.rows(payload, job_id=run_id, layer=layer, mode='full', action=None)
                        check = computed[0] if computed else None
                        given[run_id] = {k for row in computed
                                         if (row.get('row') == 'vc' or (row.get('row') == 'proof' and audited))
                                         and (k := smt_cache.entry_key(layer, row,
                                                                       check if row.get('row') == 'vc' else None))
                                         is not None}
                if key in given[run_id]:
                    found[key] = run_id
                    break
        return found

    def shrink_vc_premises(self, layer: str = 'concrete') -> dict:
        """How a check that proves ``layer``'s goals from all of its clauses
        (the chain's certificate, `chain_certificate`) may attempt each goal its certificate decides by SMT: the one rung the
        layer's full check proves the goal's entry again on (`smt_cache.replay_rungs`), as
        `#harness_check`'s selection gives them
        (``{"run": [], "rungs": {"<action>\\u0000<property>": [rung, …]}}``,
        `inductive.Rung.to_object`). A hint, not evidence: a goal its rungs
        do not prove is not proven. Hand-proof entries have none."""
        validate_layer(layer)
        package = self.workspace.package
        captured = self._overlaid(inputs(package))
        section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
        clauses = smt_cache.clause_texts((captured.get(str(Path(section.get('invariants') or ''))) or b'').decode()) or {}
        model = smt_cache.model_key(captured, layer)
        table = smt_cache.read(package)
        shas = {name: text_digest(text) for name, text in clauses.items()}
        check = next((row for row in reversed(table) if row.get('row') == 'check' and row.get('layer') == layer
                      and row.get('model') == model and row.get('clause_shas') == shas
                      and smt_cache.same_order(row, clauses)), None)
        try:
            sources = Sources.from_object({**(check or {}), 'proofs_sha': (check or {}).get('proofs_sha') or ''})
        except ValueError:
            return {'run': [], 'rungs': {}}
        covered = smt_cache.coverage(table, layer=layer, sources=sources, proofs={})
        checks = {row['job_id']: row for row in table if row.get('row') == 'check'}
        rungs = {f'{action}\u0000{target}': [rung.to_object() for rung in smt_cache.replay_rungs(
                     row, sources.smt_timeout, check=checks.get(str(row.get('job_id'))))]
                 for (action, target), row in sorted(covered.entries.items())
                 if row.get('row') == 'vc' and target != IMPLICIT_CLAUSE}
        return {'run': [], 'rungs': rungs}

    def _record_replays(self, payload: dict, job_id: str, layer: str) -> None:
        """A replay record per entry ``payload`` (a full check's result)
        proved again in this run (`replayed`)."""
        lines = [json.dumps({'service': self.service, 'layer': layer, 'key': replay['key'], 'job_id': job_id,
                             'rung': replay.get('rung'), 'goal': [o.get('group'), o.get('clause')],
                             'attempt_seconds': replay.get('attempt_seconds'),
                             'finished_at': time.time()}) + '\n'
                 for o in payload.get('obligations') or [] if isinstance(o, dict) and o.get('status') == 'proven'
                 and isinstance(replay := o.get('replay'), dict) and isinstance(replay.get('key'), str)
                 and 'reused' not in replay]
        if lines:
            path = self._replays_path()
            try:
                old = self.store.read_bytes(path)
            except OSError:
                old = b''
            self.store.write_bytes(path, old + ''.join(lines).encode())

    def _certificate_coverage(self, layer: str, captured: dict[str, bytes | None], table: list[dict]
                              ) -> tuple[str, Sources, smt_cache.Coverage] | None:
        """The newest check of the current model and clauses, and its goals' current coverage."""
        section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
        if not section.get('invariants'):
            raise ValueError(f'the package has no {layer} clause file')
        clauses = smt_cache.clause_texts((captured.get(str(Path(section['invariants']))) or b'').decode()) or {}
        model = smt_cache.model_key(captured, layer)
        shas = {name: text_digest(text) for name, text in clauses.items()}
        check = next((row for row in reversed(table) if row.get('row') == 'check' and row.get('layer') == layer
                      and row.get('model') == model and row.get('clause_shas') == shas
                      and smt_cache.same_order(row, clauses)), None)
        if check is None:
            return None
        try:
            sources = Sources.from_object({**check, 'proofs_sha': check.get('proofs_sha') or ''})
        except ValueError:
            return None
        return check['job_id'], sources, smt_cache.layer_coverage(table, layer=layer, sources=sources, captured=captured)

    @staticmethod
    def _no_current_check(layer: str, captured: dict[str, bytes | None], table: list[dict]) -> str:
        """Why `certificate` knows no goals: no check, a sweep or check of premises included, ran on the current
        model and clauses. Names the newest one and what changed since, so an edit made while it ran is seen."""
        known = 'so the goals are not known: run check(mode="incremental"); it reuses what earlier checks proved.'
        newest = next((row for row in reversed(table) if row.get('row') == 'check' and row.get('layer') == layer), None)
        if newest is None:
            return f'No invariant check of {layer} has run, {known}'
        section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
        clauses = smt_cache.clause_texts((captured.get(str(Path(section['invariants']))) or b'').decode()) or {}
        now = {name: text_digest(text) for name, text in clauses.items()}
        then = newest.get('clause_shas') if isinstance(newest.get('clause_shas'), dict) else {}
        changes = [f'{label}: {", ".join(names[:8])}{" …" if len(names) > 8 else ""}' for label, names in (
            ('added', sorted(set(now) - set(then))), ('removed', sorted(set(then) - set(now))),
            ('edited', sorted(name for name in set(now) & set(then) if now[name] != then[name]))) if names]
        if newest.get('model') != smt_cache.model_key(captured, layer):
            changes.insert(0, 'the model')
        elif not changes:
            changes.append('the order of the clauses')
        kind = 'sweep or check of premises' if newest.get('mode') == PREMISES and not selection_off() else 'check'
        examples = '' if selection_off() else ', a sweep included,'
        return (f'The newest {kind} of {layer} (job {newest.get("job_id")}) ran on other inputs than the current '
                f'ones ({"; ".join(changes)}): an edit made since it started. Any check of the current model and '
                f'clauses{examples} makes the certificate readable; {known}')

    def certificate(self, layer: str) -> dict:
        """Which goals of ``layer`` have an entry in the SMT results table
        (`smt_cache.coverage`), without running Lean: the goals, actions and
        texts are those of the newest check whose model and clause file are
        the current ones (its ``check`` row).

        ``goals`` are the goals an entry can cover. The ``doesNotThrow`` goals have
        no entry: every check, a certificate replay included, runs them itself.
        They are counted apart (``does_not_throw``), and ``check_goals`` is the sum,
        the number of goals a check of the layer reports. A derived clause whose
        current derivation no check elaborated is named in
        ``unelaborated_derivations``: its goals have no entry."""
        open_note = ("give each one an entry with an incremental check or a hand proof (try_proof)."
                     if selection_off() else CERTIFICATE_OPEN)
        replay_rule = ("The gate gives valid hand proofs precedence, then replays the newest SMT entry "
                       "with the full current context. Derived goals use their derivation and source proofs."
                       if selection_off() else CERTIFICATE_REPLAY)
        validate_layer(layer)
        self._apply_pending()
        captured = self._overlaid(inputs(self.workspace.package))
        table = smt_cache.read(self.workspace.package)
        current = self._certificate_coverage(layer, captured, table)
        if current is None:
            return {'layer': layer, 'complete': False, 'check': None,
                    'message': self._no_current_check(layer, captured, table), 'replay_rule': replay_rule}
        check_id, sources, covered = current
        actions: dict[str, dict] = {}
        for action, target in sources.vcs:
            if target == IMPLICIT_CLAUSE:
                continue
            entry = actions.setdefault(action, {'covered': 0, 'uncovered': [], 'invalidated': []})
            if (action, target) in covered.entries:
                entry['covered'] += 1
            else:
                entry['uncovered'].append(target)
                if proof := covered.attached_pending.get((action, target)):
                    entry.setdefault('attached_pending', []).append({'clause': target, 'proof_file': proof})
                if (action, target) in covered.failed:
                    lost = covered.failed[(action, target)]
                    entry.setdefault('entry_failed', []).append({'clause': target, 'run': lost.get('job_id'),
                                                                 'reason': lost.get('reason')})
                if (action, target) in covered.invalidated:
                    entry['invalidated'].append({'clause': target,
                                                 'changed_premises': list(covered.invalidated[(action, target)]),
                                                 **({'moved_premises': list(covered.moved[(action, target)])}
                                                    if covered.moved.get((action, target)) else {})})
        kinds = {'smt_all_clauses': 0, 'smt_fewer_premises': 0, 'hand_proof': 0, 'derived': 0}
        checks = {str(c.get('job_id')): c for c in table if c.get('row') == 'check'}
        for row in covered.entries.values():
            # From every clause: of today's (an initializer goal's row has none to list).
            names = smt_cache.premise_names(row, checks.get(str(row.get('job_id'))))
            kinds['hand_proof' if row.get('row') == 'proof' else 'derived' if row.get('row') == 'derived' else
                  'smt_fewer_premises' if names is not None and set(names) < set(sources.clauses)
                  else 'smt_all_clauses'] += 1
        if selection_off():
            kinds['smt'] = kinds.pop('smt_all_clauses') + kinds.pop('smt_fewer_premises')
        goals = len(covered.entries) + len(covered.uncovered)
        implicit = sum(target == IMPLICIT_CLAUSE for _, target in sources.vcs)
        return {'layer': layer, 'complete': not covered.uncovered, 'check': check_id,
                'goals': goals, 'covered': len(covered.entries), 'does_not_throw': implicit,
                'check_goals': goals + implicit, 'entries': kinds, 'actions': actions, 'replay_rule': replay_rule,
                **({'unelaborated_derivations': {'clauses': list(covered.unelaborated),
                                                 'note': CERTIFICATE_UNELABORATED}}
                   if covered.unelaborated else {}),
                **({'attached_pending_note': ATTACHED_PENDING_NOTE} if covered.attached_pending else {}),
                'next': CERTIFICATE_COMPLETE if not covered.uncovered else
                (f'{len(covered.uncovered)} goals have' if len(covered.uncovered) > 1 else '1 goal has')
                + ' no entry (`uncovered`, per action): ' + open_note}

    def _theory_symbols(self) -> dict:
        """The abstract model's theory symbols that only `theory_map` defines
        (`inveil.theory_symbols`): evidence for the judge, never a gap."""
        try:
            found: list | str = unconstrained(self.workspace.package)
        except Exception as exc:  # a heuristic's failure: the rest of the summary stands
            found = f'not computed: {exc}'
        return {'heading': THEORY_SYMBOLS_HEADING, 'note': THEORY_SYMBOLS_NOTE, 'symbols': found}

    async def open_goals(self, layer: str, *, action: str | None = None, clause: str | None = None,
                         group_by: str = 'action', offset: int = 0, limit: int = 20,
                         expand_blocked: bool = False, premises: bool = False) -> dict:
        """Page the current certificate's gaps and summaries of goals waiting on derivation prerequisites.
        The premises of each goal's latest attempt are given once per group (`compact_premises`), unless
        ``premises``."""
        validate_layer(layer)
        if group_by not in ('action', 'clause'):
            raise ValueError('group_by must be action or clause')
        if type(offset) is not int or offset < 0 or type(limit) is not int or not 1 <= limit <= 50:
            raise ValueError('offset must be nonnegative; limit must be 1..50')
        if type(expand_blocked) is not bool or type(premises) is not bool:
            raise ValueError('expand_blocked and premises must be booleans')
        # Apply pending attaches and capture the inputs on the loop, alongside the check lifecycle.
        self._apply_pending()
        captured = inputs(self.workspace.package)
        view = await asyncio.to_thread(self._open_goals_view, layer, captured, self._overlaid(captured),
                                       action=action, clause=clause, group_by=group_by, offset=offset, limit=limit,
                                       expand_blocked=expand_blocked)
        return view if premises else compact_premises(view)

    def _open_goals_view(self, layer: str, captured: dict[str, bytes | None], overlaid: dict[str, bytes | None], *,
                         action: str | None, clause: str | None, group_by: str, offset: int, limit: int,
                         expand_blocked: bool) -> dict:
        """Read certificate coverage and historical job artifacts in a worker thread."""
        table = smt_cache.read(self.workspace.package)
        current = self._certificate_coverage(layer, overlaid, table)
        view: dict = {'layer': layer, 'group_by': group_by, 'groups': {}, 'next_offset': None}
        if current is None:
            return {**view, 'check': None, 'total': None,
                    'message': 'Run check(mode="incremental") to enumerate the goals of the current model and clauses.'}
        check_id, sources, covered = current
        goals = sorted(((a, c) for a, c in covered.uncovered if action in (None, a) and clause in (None, c)),
                       key=lambda pair: pair if group_by == 'action' else pair[::-1])
        remaining = goals
        blocked: list[dict] = []
        if not expand_blocked:
            remaining, blocked = self._summarize_blocked_goals(goals, sources, covered)
        end = offset + limit
        page = {(a, c): {'action': a, 'clause': c, 'latest_attempt': None, 'export': None}
                for a, c in remaining[offset:end]}
        if summaries := blocked[max(0, offset - len(remaining)):max(0, end - len(remaining))]:
            view['blocked'] = summaries
        for key, goal in page.items():
            if proof := covered.attached_pending.get(key):
                goal.update(status='attached_pending', proof_file=proof)
        if any(goal.get('status') == 'attached_pending' for goal in page.values()):
            view['attached_pending_note'] = ATTACHED_PENDING_NOTE
        if page:
            checks = [row for row in reversed(table) if row.get('layer') == layer and row.get('row') == 'check']
            self._open_goal_jobs(page, checks, model_fingerprint(captured, layer), captured)
        for (a, c), goal in page.items():
            view['groups'].setdefault(a if group_by == 'action' else c, []).append(goal)
        return {**view, 'check': check_id, 'total': len(goals),
                'next_offset': end if end < len(remaining) + len(blocked) else None}

    @staticmethod
    def _summarize_blocked_goals(
        goals: list[tuple[str, str]], sources: Sources, covered: smt_cache.Coverage,
    ) -> tuple[list[tuple[str, str]], list[dict]]:
        """Condense automatic goals with known pending prerequisites, leaving their blockers in the goal list."""
        remaining = []
        counts: Counter[tuple[str, tuple[tuple[str, str], ...]]] = Counter()
        uncovered = set(covered.uncovered)
        for goal in goals:
            action, clause = goal
            derivation = covered.elaborated_derivations.get(clause)
            if (derivation is None or action not in sources.actions
                    or action == DERIVATION or goal in covered.attached_pending):
                remaining.append(goal)
                continue
            own = (DERIVATION, clause)
            if own in uncovered:
                # The shared derivation takes priority over sources pending at individual actions.
                counts[clause, (own,)] += 1
                continue
            prerequisites = tuple((action, name) for name in derivation.sources)
            blockers = tuple(source for source in prerequisites if source in uncovered)
            if own in covered.entries and blockers:
                counts[clause, blockers] += 1
            else:
                remaining.append(goal)
        return remaining, [
            {'clause': clause, 'count': count, 'blocked_by': [{'action': a, 'clause': c} for a, c in blockers]}
            for (clause, blockers), count in counts.items()
        ]

    def _open_goal_jobs(self, page: dict[tuple[str, str], dict], checks: list[dict],
                        hashes: dict, captured: dict[str, bytes | None]) -> None:
        """Walk recorded checks newest first, preferring exports that already have a current theorem."""
        ws = self.workspace
        unresolved = set(page)
        legacy_hashes = fingerprint(captured)
        for check in checks:
            job_id = check['job_id']
            try:
                state = ws.read_json(ws.job(job_id) / 'job.json')
                if (state['state'] in ('running', 'snapshot_modified') or state['kind'] != 'invariants'
                        or state['layer'] != check['layer']):
                    continue
                current = (state['model_hashes'] == hashes if 'model_hashes' in state
                           else state.get('input_hashes') == legacy_hashes)
                obligations = self._job_obligations(job_id, theorems=current)
            except (OSError, ValueError, KeyError):
                continue
            candidates = [(key, obligation_id(o), o) for o in obligations
                          if (key := (smt_cache.action_of(o), o.get('clause'))) in unresolved]
            counts = Counter(fid for _, fid, _ in candidates)
            stated = check.get('clauses')
            for key, fid, obligation in candidates:
                goal = page[key]
                cached, status = obligation.get('cached'), obligation.get('status')
                if (goal['latest_attempt'] is None and not cached and 'vc_id' in obligation
                        and status in ('proven', 'failed', 'unknown', 'timeout', 'error', 'running')):
                    premises = obligation.get('attempted_premises')
                    if premises is None and 'premises' in obligation:
                        premises = {'clauses': obligation['premises'], 'assumptions': obligation.get('assumptions', 'all')}
                    # Compare with this attempt's clauses, even when its job is stale.
                    if (key[0] not in (INITIALIZER, DERIVATION) and isinstance(stated, dict)
                            and isinstance(premises, dict) and isinstance(names := premises.get('clauses'), list)
                            and names and all(isinstance(name, str) for name in names) and set(names) == stated.keys()):
                        premises = {**premises, 'clauses': 'all'}
                    goal['latest_attempt'] = {'job_id': job_id, 'failure_id': fid, 'current': current,
                                              'status': 'interrupted' if status == 'running' else status,
                                              **({'premises': premises} if premises is not None else {})}
                if counts[fid] == 1 and (goal['export'] is None or goal['export']['regenerate']):
                    try:
                        regenerated = self._regenerated(job_id, fid, captured, check['layer'])
                    except (OSError, ValueError):
                        regenerated = None
                    if not (regenerated and regenerated.get('refused')):
                        exported = (None if regenerated or (current and not cached) else
                                    self._exported_statement(job_id, fid, captured))
                        theorem = (regenerated or exported or obligation).get('theorem')
                        if ((regenerated or exported or (current and not cached))
                                and isinstance(theorem, str) and theorem_name(theorem)):
                            goal['export'] = {'job_id': job_id, 'failure_id': fid, 'regenerate': False}
                        elif goal['export'] is None and (cached or not current) and key[0] == obligation.get('group'):
                            goal['export'] = {'job_id': job_id, 'failure_id': fid, 'regenerate': True}
                if goal['latest_attempt'] is not None and goal['export'] and not goal['export']['regenerate']:
                    unresolved.discard(key)
            if not unresolved:
                break

    def export_goal(self, job_id: str, failure_id: str | None = None, *,
                    failure_ids: list[str] | None = None, joint: bool = False) -> dict:
        if joint:
            return self._export_joint(job_id, proof_batch_ids(failure_id, failure_ids))
        if failure_ids is not None:
            ids = proof_batch_ids(failure_id, failure_ids)
            results = []
            for fid in ids:
                try:
                    exported = self.export_goal(job_id, fid)
                    exported.pop('next', None)
                    results.append(exported)
                except (ValueError, OSError) as exc:
                    results.append({'failure_id': fid, 'error': str(exc)})
            return {'results': results}
        if not isinstance(failure_id, str):
            raise ValueError('provide failure_id or failure_ids')
        if not re.fullmatch(r'[a-f0-9]{16}', failure_id):
            raise ValueError('invalid goal ID')
        ws = self.workspace
        job = ws.job(job_id)
        state = ws.read_json(job / 'job.json')
        if state['state'] == 'running' or state['kind'] != 'invariants':
            raise ValueError('finish or cancel the invariant check before exporting')
        captured = inputs(ws.package)
        layer = state['layer']
        model_hashes = model_fingerprint(captured, layer)
        if 'model_hashes' in state:
            current = model_hashes == state['model_hashes']
        else:
            # Older jobs recorded only whole-package hashes.
            current = fingerprint(captured) == state['input_hashes']
        # The goal's statement regenerated for the current candidate (`_regenerate`), when the job did not run it.
        regenerated = self._regenerated(job_id, failure_id, captured, layer)
        if regenerated is not None and regenerated.get('refused'):
            raise ValueError(regenerated['refused'])
        statement = regenerated or self._exported_statement(job_id, failure_id, captured)
        if not current and statement is None:
            raise ValueError('export_current_goal must regenerate this goal for the current candidate')
        matches = [] if statement is not None else self._job_goals(job_id, failure_id)
        if len(matches) == 1 and matches[0].get('cached'):
            raise ValueError(f"this incremental check reused the goal from job {matches[0].get('cached_from')} and did "
                             'not run it; run it (rerun_unknown, or a full check) to export it')
        if statement is None and (len(matches) != 1 or not matches[0].get('theorem')):
            raise ValueError('goal has no generated theorem; use check with structured progress')
        goal = statement or matches[0]
        if theorem_name(goal['theorem']) is None:
            # Veil's `prove_veil_invariant_goal` stub, from a check before the harness gave undecided goals as
            # theorems (`goalsAsTheorems`): its proof would start after `unveil`, where `unveil_named` fails.
            raise ValueError('this check gave the goal as a `prove_veil_invariant_goal` stub, not its theorem: '
                             'check again, then export it')
        header = goal['theorem'].rsplit(' :=', 1)[0]
        path = job / 'goals' / (failure_id + '.lean')
        # A proof attached for this goal before (the clauses changed since) keeps its body: it names the
        # clauses it uses (`unveil_named`), not their positions.
        earlier = next(reversed(self._attached_proofs(layer, theorem_name(header))), None)
        carried = None
        # Re-export must not erase a user's proof edits; a statement regenerated since keeps the file's body.
        text = safe_io.read_text(ws.package, path) if ws.exists(path) else None
        if text is None or not text.startswith(header + ' :='):
            body = ' := by\n  -- `h_<clause>`: each clause the goal assumes. List the ones the proof uses,\n' \
                   '  -- `unveil_named [c₁, c₂]`, so that it depends on no other clause.\n  unveil_named\n  sorry\n'
            before = ws.read_json(path.with_suffix('.json')).get('header') if text is not None else None
            if text is not None and isinstance(before, str) and text.startswith(before):
                body = text[len(before):]
            elif earlier is not None:
                carried, body = earlier
            safe_io.write_text(ws.package, path, header + body)
        ws.write_json(path.with_suffix('.json'), {'job_id': job_id, 'failure_id': failure_id,
                      'header': header, 'layer': layer, 'group': goal['group'], 'clause': goal['clause'],
                      'theorem': theorem_name(header), 'status': goal.get('status'),
                      **goal_binding(captured, layer, goal)})
        # The statement is in the file the agent edits next: the result says where its proof starts instead.
        return {'failure_id': failure_id, 'artifact': str(path.relative_to(ws.package)),
                'action': goal.get('group'), 'clause': goal.get('clause'), 'status': goal.get('status'),
                'proof_line': proof_line(safe_io.read_text(ws.package, path), header),
                **({'body_from': carried} if carried else {}),
                **({'regenerated': {k: regenerated[k] for k in ('note', 'inputs', 'seconds', 'method', 'model_reused')
                                    if k in regenerated}} if regenerated else {}),
                'next': ('The body of the proof attached before for this goal is carried over: try_proof it. '
                         if carried else 'Edit the proof (from proof_line on; keep the statement above it), '
                                         'then try_proof. ')
                        + 'A valid CTI requires invariant repair.'}

    def _job_goals(self, job_id: str, failure_id: str) -> list[dict]:
        """The obligations of ``job_id`` whose goal id is ``failure_id``, each with its theorem when the
        job gave one."""
        return [o for o in self._job_obligations(job_id) if obligation_id(o) == failure_id]

    def _job_obligations(self, job_id: str, *, theorems: bool = True) -> list[dict]:
        """A finished job's obligations, falling back to its retained structured progress."""
        ws = self.workspace
        job = ws.job(job_id)
        result = ws.read_json(job / 'result.json')
        if not result.get('obligations') and ws.exists(job / 'progress.json'):
            snapshot = ws.read_json(job / 'progress.json')['results']
            result['obligations'] = [o.to_object() for o in backend_obligations(snapshot)]
        statements = job / 'progress.json.goals'
        if theorems and ws.exists(statements):
            templates = {o['id']: o.get('theoremText') for o in ws.read_json(statements).get('vcs', [])}
            for goal in result.get('obligations', []):
                if not goal.get('theorem'):
                    goal['theorem'] = templates.get(goal.get('vc_id'))
        return result.get('obligations', [])

    def _exported_statement(self, job_id: str, failure_id: str, captured: dict[str, bytes | None]) -> dict | None:
        """Recover an exported statement whose context still matches the candidate."""
        ws = self.workspace
        path = ws.job(job_id) / 'goals' / (failure_id + '.json')
        if not ws.exists(path):
            return None
        try:
            metadata = ws.read_json(path)
            if not metadata.get('joint') and goal_current(captured, metadata):
                return {**metadata, 'theorem': metadata['header'] + ' :='}
        except (OSError, KeyError, ValueError):
            pass
        return None

    def _regenerated(self, job_id: str, failure_id: str, captured: dict[str, bytes | None], layer: str,
                     key: smt_cache.ProofKey | None = None) -> dict | None:
        """The statement `_regenerate` cached for this goal, or its refusal for these exact inputs."""
        path = self.workspace.job(job_id) / 'regenerated' / (failure_id + '.json')
        if not self.workspace.exists(path):
            return None
        found = self.workspace.read_json(path)
        if found.get('refused'):
            return found if found.get('model_hashes') == model_fingerprint(captured, layer) else None
        return found if goal_current(captured, {**found, 'layer': layer}, key) else None

    async def export_current_goal(self, job_id: str, failure_id: str | None = None, *,
                                  failure_ids: list[str] | None = None, joint: bool = False) -> dict:
        """The `export_goal` tool: a goal ``job_id`` has but did not run for the current candidate (an
        incremental check reused it, or the clauses changed since) has its statement regenerated first
        (`_regenerate`, one Lean run for all of them), then is exported as one the job ran."""
        ids = proof_batch_ids(failure_id, failure_ids) if failure_ids is not None or joint else [failure_id]
        wanted: dict[str, tuple[str, str, str]] = {}
        for fid in ids:
            try:
                state = self.workspace.read_json(self.workspace.job(job_id) / 'job.json')
                if (not isinstance(fid, str) or not re.fullmatch(r'[a-f0-9]{16}', fid)
                        or state['state'] == 'running' or state['kind'] != 'invariants'):
                    continue
                captured = inputs(self.workspace.package)
                hashes = model_fingerprint(captured, state['layer'])
                current = (state['model_hashes'] == hashes if 'model_hashes' in state
                           else state.get('input_hashes') == fingerprint(captured))
                matches = self._job_goals(job_id, fid)
            except (ValueError, OSError, KeyError):
                continue  # `export_goal` says what is wrong
            if (len(matches) == 1 and (matches[0].get('cached') or not current)
                    and self._regenerated(job_id, fid, captured, state['layer']) is None
                    and self._exported_statement(job_id, fid, captured) is None):
                wanted[fid] = (state['layer'], str(matches[0]['group']), str(matches[0]['clause']))
        if wanted:
            for _ in range(GOAL_REFRESH_ATTEMPTS):
                if await self._regenerate(job_id, wanted):
                    break
            else:
                raise ValueError(GOAL_REFRESH_BUSY)
        return self.export_goal(job_id, failure_id, failure_ids=failure_ids, joint=joint)

    async def _regenerate(self, job_id: str, goals: dict[str, tuple[str, str, str]]) -> bool:
        """Regenerate the statements of ``goals`` (by goal id: layer, action, clause) for the current
        candidate, recorded under ``job_id`` (`_regenerated`). Return false when the inputs changed during
        generation so the caller can retry. Try building the statements directly, then fall back to an
        invariant check with one solver resource unit per attempt for models that need the full setup."""
        ws = self.workspace
        [layer] = {layer for layer, _, _ in goals.values()}
        started = time.monotonic()
        captured = inputs(ws.package)
        hashes = model_fingerprint(captured, layer)
        try:
            manifest = load_inference_manifest(ws.package / 'inference.json')
            target = manifest.layer(layer)
            refuse_layer_model(manifest, layer)
            model_text = target.model.read_text(encoding='utf-8')
            invariants = target.invariant_text()
        except (ManifestError, OSError) as exc:
            raise ValueError(f'the {layer} layer cannot be read: {exc}') from exc
        declared, derived = declared_clauses(model_text, invariants), smt_cache.derivations(invariants)
        actions = (INITIALIZER, *model_actions(model_text))
        wanted: dict[str, tuple[str, str]] = {}
        for fid, (_, action, clause) in goals.items():
            if clause in derived if action == DERIVATION else clause in declared and action in actions:
                wanted[fid] = (action, clause)
            else:
                ws.write_json(ws.job(job_id) / 'regenerated' / (fid + '.json'), {
                    'refused': f'the current candidate has no goal {action}/{clause} (its clause, derivation or '
                               'action was removed or renamed)',
                    'model_hashes': hashes})
        if not wanted:
            return model_fingerprint(inputs(ws.package), layer) == hashes
        # One solver resource unit and no frame proof: the run is for the statements, not to decide the goals.
        rung = Rung(tag='', how='picked', timeout=1, rlimit=1, fmf='off', frame='off')

        def pick(sources: Sources) -> dict[tuple[str, str], list[Rung]]:
            missing = [f'{a}/{c}' for a, c in wanted.values() if (a, c) not in sources.vcs]
            if missing:
                raise ValueError(f"the current candidate has no goal {', '.join(missing)}")
            return {goal: [rung] for goal in wanted.values()}

        method = 'selected_statements'
        note = 'Lean built the requested statements without running verification'
        errors = 'Lean gave no theorem'
        model_reused = False
        run = None
        try:
            async with self.attempts:
                try:
                    found, model_reused = await asyncio.to_thread(proof_attempt.goal_statements, target.model,
                                                                 invariants, tuple(dict.fromkeys(wanted.values())),
                                                                 root=REPO, external=target.external_modules())
                except VeilTimeoutError:
                    raise
                except VeilRunnerError:
                    # Each fallback gets its own progress files, including concurrent exports from one job.
                    run = ws.job(job_id) / 'regenerated' / f'run-{uuid.uuid4().hex}'
                    progress = run / 'progress.json'
                    result = await asyncio.to_thread(
                        check_layer, manifest, layer, progress_file=progress, select=pick, omit_proofs=target.proofs,
                        fmf='off', smt_timeout=1, smt_rlimit=1, compose=False)
                    statements = progress.with_suffix('.json.goals')
                    templates = ({o['id']: o.get('theoremText') for o in json.loads(statements.read_text()).get('vcs', [])}
                                 if statements.exists() else {})
                    found = {(o.group, o.clause): theorem for o in result.obligations
                             if isinstance(theorem := o.backend.get('theorem') or templates.get(o.backend.get('vc_id')), str)}
                    errors = '; '.join(result.errors)[:4000] or errors
                    method = 'invariant_check'
                    note = 'Lean used the invariant check with no attached proof and one solver resource unit'
        except VeilRunnerError as exc:
            raise ValueError(f'the goal statements could not be regenerated: {exc}') from exc
        if model_fingerprint(inputs(ws.package), layer) != hashes:
            if run is not None:
                shutil.rmtree(run, ignore_errors=True)
            return False
        seconds = round(time.monotonic() - started, 1)
        for fid, (action, clause) in wanted.items():
            theorem = found.get((action, clause))
            if not theorem or theorem_name(theorem) is None:
                raise ValueError(f'the statement of {action}/{clause} could not be regenerated: {errors}')
            ws.write_json(ws.job(job_id) / 'regenerated' / (fid + '.json'), {
                'group': action, 'clause': clause, 'theorem': theorem,
                **goal_binding(captured, layer, {'group': action, 'clause': clause}),
                'seconds': seconds,
                'method': method, 'model_reused': model_reused,
                'inputs': {name: sha[:12] for name, sha in hashes.items() if sha and name != 'layer.json'},
                'note': f'job {job_id} did not run this goal on the current candidate: its statement was '
                        f'regenerated for the current {layer} model and clauses (`inputs`, by sha256). {note}.'})
        if run is not None:
            shutil.rmtree(run, ignore_errors=True)
        return True

    def _export_joint(self, job_id: str, ids: list[str]) -> dict:
        """Export the goals ``ids`` of one action as one joint goal
        (`prove_veil_invariant_goals`): a file that proves them together,
        whose goal id is that of the set. Each goal is first exported alone
        (`export_goal`), which checks it is current."""
        if len(ids) < 2:
            raise ValueError('a joint goal has at least two goals')
        ws = self.workspace
        for fid in ids:
            self.export_goal(job_id, fid)
        goals = [ws.read_json(ws.job(job_id) / 'goals' / (fid + '.json')) for fid in ids]
        actions = {smt_cache.action_of(goal) for goal in goals}
        if len(actions) != 1:
            raise ValueError('the goals of a joint goal are one action\'s')
        action = next(iter(actions))
        if action == DERIVATION:
            raise ValueError('derivations\' goals are proved one by one: each states one derivation')
        styles = {'tr' if str(goal['theorem']).endswith('_tr') else 'wp' for goal in goals}
        if len(styles) != 1:
            raise ValueError('the goals of a joint goal are all stated with wp, or all with tr')
        clauses = tuple(str(goal['clause']) for goal in goals)
        joint = joint_goal(f"prove_veil_invariant_goals {action} [{', '.join(clauses)}] using {styles.pop()} by")
        assert joint is not None
        joint_id = hashlib.sha256(json.dumps(sorted(ids)).encode()).hexdigest()[:16]
        path = ws.job(job_id) / 'goals' / (joint_id + '.lean')
        if not ws.exists(path):
            body = ('\n  -- One goal per clause, in this order (`case <clause> => …`); each has the post-states of the\n'
                    '  -- clauses before it as hypotheses. Each tactic on a line of its own below `by`.\n'
                    '  -- `h_<clause>`: each clause the pre-state assumes;\n'
                    '  -- `unveil_named [c₁, c₂]` keeps only those.\n  unveil_named\n'
                    + ''.join(f'  case {clause} =>\n    sorry\n' for clause in clauses))
            safe_io.write_text(ws.package, path, joint.header + body)
        ws.write_json(path.with_suffix('.json'), {
            'job_id': job_id, 'failure_id': joint_id, 'failure_ids': ids, 'header': joint.header,
            'layer': goals[0]['layer'], 'group': goals[0]['group'], 'clause': clauses[0], 'clauses': list(clauses),
            'theorem': joint.theorem, 'goals': list(joint.goals), 'joint': True,
            **goal_binding(inputs(ws.package), goals[0]['layer'], goals[0])})
        return {'failure_id': joint_id, 'artifact': str(path.relative_to(ws.package)), 'action': action,
                'proof_line': proof_line(safe_io.read_text(ws.package, path), joint.header),
                'goals': [{'failure_id': fid, 'clause': c} for fid, c in zip(ids, clauses, strict=True)],
                'next': f'Prove the goals together, then try_proof(failure_id="{joint_id}"): one proof covers each '
                        'goal, and replaces a proof attached before for any of them.'}

    def _attached_proofs(self, layer: str, theorem: str | None, data: dict | None = None) -> list[tuple[str, str]]:
        """The attached proofs of ``layer`` for ``theorem``, exported goals
        (`export_goal`), in the order of the manifest ``data`` (by default the
        package's, with the pending attaches, `_manifest`): each one's path
        and body (all after its statement)."""
        ws = self.workspace
        found: list[tuple[str, str]] = []
        if theorem is None:
            return found
        section = layer_section(data if data is not None else self._manifest(), layer)
        for name in section.get('proofs', []):
            path = ws.package / name
            try:
                metadata = ws.read_json(path.with_suffix('.json'))
                text = safe_io.read_text(ws.package, path)
            except (OSError, ValueError, safe_io.UnsafePath):
                continue
            header = metadata.get('header') if isinstance(metadata, dict) else None
            if isinstance(header, str) and theorem in proof_goals(metadata) and keeps_statement(text, metadata):
                found.append((name, text[len(header):]))
        return found

    async def check_premises(self, goals: object = None, layer: str = 'baseline', review_after: int | None = None,
                             wait: bool = True, sweep: object = None, seconds: object = None,
                             minutes: float | None = None, chain_draft: str | None = None, *, assumption_groups: object = None,
                             requested_by: str = 'author',
                             env: dict[str, str] | None = None) -> dict:
        """Run the SMT solver on goals of ``layer``'s invariant check, each from only some premises, in
        one Lean run: the ``goals`` named, each from its picked premises (`ladder.picked_goals`), or a
        premise ``sweep`` (`ladder.sweep_spec`), one premise selection over many goals, which Lean's
        report of the check resolves (`ladder.sweep_rungs`). ``seconds`` per attempt (at most
        `ladder.PICKED_SMT_SECONDS`, its default; a sweep's `ladder.SWEEP_SECONDS`), ``minutes`` a cap
        on the check's time. A goal proven is recorded from those premises; one not proven is
        undecided from them, never a counterexample to induction. Its result is never the layer's
        check. A derivation's goal (``derive``), named, is from some of its sources. The goals or the
        sweep are refused before any Lean runs when they name a clause this layer does not declare, an
        assumption its model does not, a premise of a derivation's goal that is no source of it, or (a
        sweep) an action, a component or an earlier check it does not have."""

        if selection_off():
            raise ValueError('--smt-premise-selection-off disables check_premises')
        if assumption_groups is not None and goals is None:
            raise ValueError('assumption_groups requires named goals')
        if chain_draft is not None:
            return await self._check_chain_draft(chain_draft, goals, sweep, seconds, review_after, wait, minutes,
                                                 requested_by, env, assumption_groups)
        validate_layer(layer)
        if (goals is None) == (sweep is None):
            raise ValueError('give either goals or a sweep')
        try:
            target = load_inference_manifest(self.workspace.package / 'inference.json').layer(layer)
            model_text = target.model.read_text(encoding='utf-8')
            declared = declared_clauses(model_text, target.invariant_text())
            components = clause_components(target.invariant_text()) if sweep is not None else {}
            derived = smt_cache.derivations(target.invariant_text())
        except (ManifestError, OSError, VeilRunnerError) as exc:
            raise ValueError(f'the {layer} layer cannot be read: {exc}') from exc
        request: dict
        if sweep is not None:
            spec = sweep_spec(sweep, declared, declared_assumptions(model_text), model_actions(model_text),
                              components)
            since = spec['since_job']
            if since is not None and not any(row.get('row') == 'check' and row.get('layer') == layer
                                             and row.get('job_id') == since
                                             for row in smt_cache.read(self.workspace.package)):
                raise ValueError(f'sweep since_job: no check {since} of the {layer} layer in the SMT results table')
            request = {'sweep': spec, 'seconds': picked_seconds(seconds, SWEEP_SECONDS)}
        else:
            request = {'goals': picked_goals(goals, declared, declared_assumptions(model_text),
                                             {name: d.sources for name, d in derived.items()},
                                             assumption_groups=assumption_groups),
                       'seconds': picked_seconds(seconds)}
        return await self.check(kind='invariants', layer=layer, review_after=review_after, wait=wait,
                                minutes=minutes, requested_by=requested_by, env=env, premises=request)

    async def _check_chain_draft(self, which: str, goals: object, sweep: object, seconds: object,
                                 review_after: int | None,
                                 wait: bool, minutes: float | None, requested_by: str,
                                 env: dict[str, str] | None, assumption_groups: object = None) -> dict:
        from . import chain_diagnosis, chain_tools
        from .lean_policy import clauses_only
        from .stages.chain import handed_over

        package = self.workspace.package
        if self.stage != 'chain' or handed_over(package) or which not in ('target', 'head'):
            raise ValueError('chain_draft must be target or head during the chain build')
        st = chain_tools.store(package)
        version = chain_diagnosis.target_version(st) if which == 'target' else st.head()
        model = st.version_dir(version) / f'{st.module(version)}.lean'
        model_text = safe_io.read_text(package, model)
        draft = _read_optional(package, package / chain_diagnosis.DRAFT)
        if draft is None:
            raise ValueError(f'Write the draft invariant in {chain_diagnosis.DRAFT} first')
        text = draft.decode()
        if refused := clauses_only(text, str(chain_diagnosis.DRAFT)):
            raise ValueError('The chain draft was refused.\n' + '\n'.join(refused))
        if (goals is None) == (sweep is None):
            raise ValueError('give either goals or a sweep')
        declared = declared_clauses(model_text, text)
        assumptions = declared_assumptions(model_text)
        actions = model_actions(model_text)
        full_sweep = False
        request: dict
        if sweep is not None:
            spec = sweep_spec(sweep, declared, assumptions, actions, clause_components(text))
            if spec['since_job'] is not None:
                raise ValueError('draft diagnostics do not write SMT records for sweep since_job')
            limit = picked_seconds(seconds, chain_diagnosis.SWEEP_SECONDS)
            full_sweep = (spec['goals'] == 'all' and spec['related'] is True and spec['fmf'] == 'off'
                          and not any(spec.get(key) for key in ('actions', 'clauses', 'components',
                                                               'premises', 'backend'))
                          and limit == chain_diagnosis.SWEEP_SECONDS)
            request = {'sweep': spec, 'seconds': limit}
        else:
            derived = smt_cache.derivations(text)
            picked = picked_goals(goals, declared, assumptions, {name: d.sources for name, d in derived.items()},
                                  assumption_groups=assumption_groups)
            if unknown := sorted({str(goal['action']) for goal in picked} - {*actions, INITIALIZER, DERIVATION}):
                raise ValueError(f'draft goals: no action {", ".join(unknown)}')
            request = {'goals': picked, 'seconds': picked_seconds(seconds)}
        gate_sweep = full_sweep and which == 'target'
        if not gate_sweep and not st.state().get(chain_diagnosis.TARGET_SWEEP_DIGEST):
            raise ValueError(f'Finish {chain_diagnosis.SWEEP_CALL} before follow-up calls.')
        # The full report must also contain checked goals for these clauses, so comments, derivations
        # and an invalid draft cannot qualify.
        extra = chain_diagnosis.draft_names(text) - declared_clauses(model_text)
        if gate_sweep and len(extra) < chain_diagnosis.MIN_DRAFT_CLAUSES:
            raise ValueError(f'Add at least {chain_diagnosis.MIN_DRAFT_CLAUSES} distinct supporting invariants '
                             f'to {chain_diagnosis.DRAFT}')
        structure_error = None
        try:
            structure = await asyncio.to_thread(chain_diagnosis.scan, st, version)
        except chain_diagnosis.STRUCTURE_FAILURES as exc:
            structure = None
            structure_error = str(exc) or type(exc).__name__
        remaining = run_budget.left(env)
        if remaining is not None:
            if remaining <= 0:
                raise ValueError('the run has no time left for the draft sweep')
            minutes = min(minutes, remaining / 60) if minutes is not None else remaining / 60
        diagnostic = {'version': version, 'model': str(model.relative_to(package)),
                      'draft': draft, 'extra': extra, 'structure': structure, 'structure_error': structure_error,
                      'full_sweep': full_sweep, 'gate_sweep': gate_sweep}
        return await self.check(kind='invariants', layer=CHAIN_LAYER, review_after=review_after, wait=wait,
                                minutes=minutes, requested_by=requested_by, env=env,
                                premises={**request, 'chain_draft': diagnostic})

    def _pending(self) -> list[dict]:
        """The proofs check_proof attached that are not in the manifest yet
        (`PENDING_ATTACHES`), oldest first."""
        try:
            found = self.workspace.read_json(self.workspace.package / PENDING_ATTACHES)
        except (OSError, ValueError, safe_io.UnsafePath):
            return []
        return [entry for entry in found if isinstance(entry, dict) and _layer_name(entry.get('layer'))
                and isinstance(entry.get('file'), str) and isinstance(entry.get('theorem'), str)
                ] if isinstance(found, list) else []

    def _attach_into(self, data: dict, entry: dict) -> list[str]:
        """Attach a pending ``entry``'s proof to its layer in the manifest
        ``data``. One proof per goal: one attached before for the same theorem
        is replaced (two would declare the theorem twice); its file stays.
        The proofs replaced."""
        layer, relative = entry['layer'], entry['file']
        replaced = [name for theorem in entry.get('goals') or [entry['theorem']]
                    for name, _ in self._attached_proofs(layer, theorem, data) if name != relative]
        section = layer_section(data, layer)
        attached = [name for name in section.get('proofs', []) if name not in replaced]
        if relative not in attached:
            attached.append(relative)
        section['proofs'] = attached
        return replaced

    def _manifest(self) -> dict:
        """The package's manifest with the pending attaches."""
        data = self.workspace.read_json(self.workspace.package / 'inference.json')
        for entry in self._pending():
            self._attach_into(data, entry)
        return data

    def _pending_lemmas(self) -> list[dict]:
        """The lemma changes not in the library yet (`PENDING_LEMMAS`), oldest
        first, at most one per module: its ``layer``, ``name``, ``file`` and
        ``kind`` and ``text``, or ``removed``."""
        try:
            found = self.workspace.read_json(self.workspace.package / PENDING_LEMMAS)
        except (OSError, ValueError, safe_io.UnsafePath):
            return []
        return [entry for entry in found if isinstance(entry, dict) and _layer_name(entry.get('layer'))
                and isinstance(entry.get('name'), str) and isinstance(entry.get('file'), str)
                and (entry.get('removed') is True
                     or (entry.get('kind') in lemma_library.KINDS and isinstance(entry.get('text'), str)))
                ] if isinstance(found, list) else []

    def _stage_lemma(self, entry: dict) -> None:
        """Queue the lemma change ``entry`` (`PENDING_LEMMAS`), in place of one queued for the same module."""
        rest = [old for old in self._pending_lemmas() if (old['layer'], old['name']) != (entry['layer'], entry['name'])]
        self.workspace.write_json(self.workspace.package / PENDING_LEMMAS, [*rest, entry])

    @staticmethod
    def _lemmas_into(data: dict, files: dict[str, bytes | None], entries: list[dict]) -> None:
        """Make the lemma changes ``entries`` in the manifest ``data`` and in
        ``files`` (by relative path, as `inputs` captures them)."""
        for entry in entries:
            section = layer_section(data, entry['layer'])
            library = lemma_library.from_files(section, files)
            key = str(Path(entry['file']))
            if entry.get('removed'):
                library = library.without(entry['name'])
                files.pop(key, None)
            else:
                library = library.with_module(lemma_library.LemmaModule(entry['name'], entry['kind'], key,
                                                                        entry['text']))
                files[key] = entry['text'].encode()
            if library:
                section['lemmas'] = library.to_manifest()
            else:
                section.pop('lemmas', None)

    def _overlaid(self, captured: dict[str, bytes | None]) -> dict[str, bytes | None]:
        """``captured`` (`inputs`) as it is once the pending attaches and lemma changes are made."""
        pending, lemmas = self._pending(), self._pending_lemmas()
        if not pending and not lemmas:
            return captured
        captured = dict(captured)
        data = json.loads(captured['inference.json'] or b'{}')
        self._lemmas_into(data, captured, lemmas)
        package = self.workspace.package
        for entry in pending:
            for name in self._attach_into(data, entry):
                captured.pop(str(Path(name)), None)
            captured[str(Path(entry['file']))] = _read_optional(package, package / entry['file'])
        captured['inference.json'] = json.dumps(data, indent=2).encode() + b'\n'
        return captured

    def _proved_meanwhile(self, payload: dict, layer: str, started: float) -> dict:
        """The goals a finished check left open that a hand proof accepted while it ran covers: the check ran
        on the inputs it started with, so it tried them by SMT; certificate counts them by their proof."""
        rows = [row for row in smt_cache.read(self.workspace.package) if row.get('row') == 'proof'
                and row.get('layer') == layer and float(row.get('finished_at') or 0) >= started]
        proved = {(row.get('action'), row.get('target')) for row in rows}
        meanwhile = sorted({f'{smt_cache.action_of(o)}/{o.get("clause")}' for o in payload.get('obligations') or []
                            if isinstance(o, dict) and o.get('status') != 'proven'
                            and (smt_cache.action_of(o), o.get('clause')) in proved})
        if not meanwhile:
            return {}
        return {'proved_by_hand_meanwhile': meanwhile, 'proved_by_hand_note': (
            'A hand proof of each was accepted while this check ran. The check ran on the inputs it started with, '
            'so it tried these goals by SMT and did not use the proofs; certificate counts them by their proofs. '
            'Nothing to rerun for them.')}

    def _attach_waits(self, layer: str) -> dict:
        """What a pending attach to ``layer`` waits for: the live checks of the layer, each with who started it
        and how, and a note that nothing is left to do (`_apply_pending` attaches it when they end)."""
        waits = []
        live = self._running_checks(layer)
        for job_id, task in self.jobs.items():
            if task not in live:
                continue
            try:
                state = self.workspace.read_json(self.workspace.job(job_id) / 'job.json')
            except (OSError, ValueError):
                state = {}
            mode = state.get('mode') or ('full' if state.get('kind') == 'invariants' else state.get('kind'))
            waits.append({'job_id': job_id, **{key: value for key, value in (
                ('requested_by', state.get('requested_by')), ('mode', mode), ('action', state.get('action')))
                if value}})
        return {'attach': 'pending', 'attach_waits_for': waits, 'attach_note': (
            'The proof is accepted and recorded: certificate already counts its goal. Its manifest entry is '
            'written when the live check(s) of this layer in attach_waits_for end, so that their inputs do not '
            'change under them; nothing to do. Checks you, another agent or the driver '
            'started all count.')}

    def _apply_pending(self, ending: str | None = None) -> set[str]:
        """Attach proofs, and make lemma changes, whose layers have no conflicting live check.

        Return the layers still waiting. A package-wide check defers all
        of them, and ``ending`` has finished reading and publishing results.
        """
        pending, lemmas = self._pending(), self._pending_lemmas()
        blocked = {layer for layer in {entry['layer'] for entry in [*pending, *lemmas]}
                   if self._running_checks(layer, ending=ending)}
        ready = [entry for entry in pending if entry['layer'] not in blocked]
        ready_lemmas = [entry for entry in lemmas if entry['layer'] not in blocked]
        if not ready and not ready_lemmas:
            return blocked
        ws = self.workspace
        manifest = ws.package / 'inference.json'
        data = ws.read_json(manifest)
        if ready_lemmas:
            self._lemmas_into(data, inputs(ws.package), ready_lemmas)
            for entry in ready_lemmas:
                if not entry.get('removed'):
                    safe_io.write_text(ws.package, ws.package / entry['file'], entry['text'])
        for entry in ready:
            self._attach_into(data, entry)
        ws.write_json(manifest, data)
        for entry in ready_lemmas:
            if entry.get('removed'):
                safe_io.unlink(ws.package, ws.package / entry['file'])
        if ready:
            ws.write_json(ws.package / PENDING_ATTACHES, [entry for entry in pending if entry['layer'] in blocked])
        if ready_lemmas:
            ws.write_json(ws.package / PENDING_LEMMAS, [entry for entry in lemmas if entry['layer'] in blocked])
        captured = inputs(ws.package)
        for layer in {entry['layer'] for entry in [*ready, *ready_lemmas]}:
            self._stale_layer_result(captured, layer)
        return blocked

    def _stale_layer_result(self, captured: dict[str, bytes | None], layer: str) -> None:
        """Mark ``layer``'s result file stale when its inputs are no longer the
        ``captured`` ones: an old success must not stand for changed inputs."""
        ws = self.workspace
        full_destination = ws.package / result_file(layer)
        try:
            old = ws.read_json(full_destination) if ws.exists(full_destination) else None
        except (OSError, ValueError):
            old = {}
        if old is not None and (not isinstance(old, dict) or
                                (old.get('evidence') or {}).get('layer_hashes') != layer_fingerprint(captured, layer)):
            ws.write_json(full_destination, {'result': 'stale_inputs', 'established': False})

    async def check_proof(self, job_id: str, failure_id: str | None = None, timeout: int = LEAN_RUN_SECONDS,
                          review_after: int = 60, wait: bool = True, *, requested_by: str = 'author',
                          env: dict[str, str] | None = None, failure_ids: list[str] | None = None,
                          total_seconds: int = PROOF_BATCH_SECONDS) -> dict:
        """Attach an exported goal's proof and check that proof alone: no SMT
        goal runs and no other single-theorem proof is checked (`--proof`).
        Its verdict is the result's ``proof``: accepted, rejected (with Lean's
        errors) or timeout; the action's other goals are as the SMT results
        table decides them (``action_goals``). A proof check holds no seat;
        while another check is live, the attach waits in `PENDING_ATTACHES`
        and is made once that check ends (`_apply_pending`). Its result is
        never the layer's check."""
        if failure_ids is not None:
            ids = proof_batch_ids(failure_id, failure_ids)
            if not wait:
                raise ValueError('batch check_proof requires wait=true')
            # The checker CLI accepts one --proof. Preserve single-call attachment order as well:
            # a file with helper declarations attached later must not affect an earlier verdict.
            serial = asyncio.Lock()

            async def check_one(fid: str) -> dict:
                async with serial:
                    result = await self.check_proof(job_id, fid, timeout, review_after, wait=False,
                                                    requested_by=requested_by, env=env)
                    attached = {k: v for k, v in result.items() if k in ('proof_file', 'attach', 'attach_waits_for', 'attach_note', 'replaced_proofs')}
                    live_id = str(result.get('job_id', ''))
                    try:
                        while result.get('state') == 'running':
                            result = await self.continue_check(live_id, review_after)
                    except asyncio.CancelledError:
                        if live_id in self.jobs and not self.jobs[live_id].done():
                            await self.cancel_check(live_id)
                        raise
                    return {**result, **attached}

            return await self._proof_batch(ids, lambda i: check_one(ids[i]), total_seconds, checking=True)
        ws = self.workspace
        path, metadata, text = await self._proof_source(job_id, failure_id, None)
        if found := attached_proofs(text, 'the proof'):
            raise ValueError('refused: ' + '; '.join(found))
        if text != safe_io.read_text(ws.package, path):
            self._write_goal_proof(path, metadata, text)
        layer = metadata['layer']
        relative = str(path.relative_to(self.workspace.package))
        theorem = metadata['theorem'] if metadata.get('joint') else theorem_name(metadata['header'])
        replaced = [name for goal in proof_goals(metadata)
                    for name, _ in self._attached_proofs(layer, goal) if name != relative]
        # Failed proofs are attached as well, and fail closed; the agent can edit them
        # or detach them explicitly. Final status always reloads these proofs.
        ws.write_json(ws.package / PENDING_ATTACHES, [*(entry for entry in self._pending() if entry['file'] != relative),
                                                      {'layer': layer, 'file': relative, 'theorem': theorem,
                                                       **({'goals': metadata['goals']} if metadata.get('joint')
                                                          else {})}])
        attached = layer not in self._apply_pending()
        result = await self.check(layer=layer, timeout=timeout, review_after=review_after, wait=wait,
                                  action=(None if smt_cache.action_of(metadata) in (INITIALIZER, DERIVATION)
                                          else metadata['group']),
                                  requested_by=requested_by, env=env, proof=relative)
        result['proof_file'] = relative
        if replaced:
            result['replaced_proofs'] = replaced
        if not attached:
            result.update(self._attach_waits(layer))
        return result

    def _temporal_inputs(self, only: str | None = None) -> tuple[dict[str, bytes | None], bytes, dict]:
        from . import temporal

        package = self.workspace.package
        captured = inputs(package)
        data = json.loads(captured['inference.json'] or b'{}')
        concrete = data['concrete']
        theorems = concrete.get('theorem_goal', [])
        filename = temporal.submission_file(bool(concrete.get('refinement_goal')), bool(theorems))
        # A body given as {"file": path} is that file's text from here on, bound by its digest.
        proof = temporal.resolve_files(package, safe_io.read_bytes(package, package / filename), filename)
        goals = [*concrete.get('temporal', []), *theorems]
        binding = {}
        if goal := concrete.get('refinement_goal'):
            goals.append(goal['name'])
            binding = {'refinement_goal': goal, 'refinement_files': {
                str(Path(goal[key])): digest(captured[str(Path(goal[key]))] or b'') for key in ('abstract_model', 'map')}}
        if theorems:
            binding['theorem_goal'] = theorems
        if only is not None:
            if only not in goals:
                raise ValueError(f'unknown proof goal {only!r}. Declared goals: {", ".join(goals)}')
            submission = json.loads(proof)
            if not isinstance(submission, dict) or only not in submission:
                raise ValueError(f'{filename} needs a tactic body for {only}')
            proof = json.dumps({only: submission[only]}, ensure_ascii=False).encode()
            goals = [only]
        # The tactic environment reads the model, clauses and lemma library.
        # The full audit also binds the attached proofs in the baseline certificate.
        layer = layer_fingerprint(captured, 'baseline', include_proofs=only is None)
        return captured, proof, {**binding, 'layer': layer, 'proof_sha': digest(proof), 'goals': goals}

    @staticmethod
    def _temporal_changes(before: dict, after: dict) -> tuple[list[str], bool]:
        """What changed between two `_temporal_inputs` bindings, by name, and whether all of it
        is the baseline lemma library."""
        from .temporal import PROOFS_FILE, THEOREM_PROOFS

        lemmas = f'{lemma_library.LEMMA_DIR / "baseline"}/'
        changed: list[str] = []
        library_only = True
        if any(before.get(k) != after.get(k) for k in ('refinement_goal', 'refinement_files')):
            changed.append('the declared refinement target or its projection')
            library_only = False
        if before['proof_sha'] != after['proof_sha']:
            label = 'the refinement proofs' if 'refinement_goal' in before else f'the temporal proofs ({PROOFS_FILE})'
            if 'theorem_goal' in before and 'refinement_goal' not in before:
                label = f'the theorem_goal proofs ({THEOREM_PROOFS})'
            changed.append(label)
            library_only = False
        if before.get('theorem_goal') != after.get('theorem_goal'):
            changed.append('the declared theorem goals')
            library_only = False
        if before['goals'] != after['goals']:
            changed.append('the temporal goals (concrete.temporal in inference.json)')
            library_only = False
        old, new = before['layer'], after['layer']
        files = [name for name in dict.fromkeys([*old, *new]) if name != 'layer.json' and old.get(name) != new.get(name)]
        for name in files:
            how = 'added' if old.get(name) is None else 'removed' if new.get(name) is None else 'changed'
            if name.startswith(lemmas):
                changed.append(f'lemma module {Path(name).stem} ({how})')
            else:
                changed.append(f'{name} ({how})')
                library_only = False
        if old.get('layer.json') != new.get('layer.json') and not files:
            # The section lists the clause file, the attached proofs and the lemma modules.
            changed.append('the baseline section of inference.json')
            library_only = False
        return changed, library_only

    def temporal_status(self) -> dict:
        """The driver's last temporal replay, if it matches the current inputs."""
        try:
            _, _, bound = self._temporal_inputs()
        except (OSError, ValueError, KeyError) as exc:
            return {'proved': False, 'diagnostics': str(exc)}
        if self.temporal_verdict is not None and self.temporal_verdict['inputs'] == bound:
            return self.temporal_verdict
        return {'proved': False, 'diagnostics': 'No driver replay for the current model, clauses and submission.'}

    async def check_temporal(self, timeout: int = 60, show: list[str] | str | None = None,
                             goal: str | None = None, *, env: dict[str, str] | None = None,
                             final: bool = False) -> dict:
        """Run the proofs on a snapshot of the direct stage's baseline layer. ``show`` expands
        hypotheses as for `try_proof`. The author's reply gives each error and goal state once, in
        ``attempts``; the driver's verdict also keeps their text summary, ``diagnostics``, for the
        stage's own messages. An author can select one declared goal for an independent tactic check.
        """
        from .temporal import check_proofs

        if type(timeout) is not int or not 1 <= timeout <= LEAN_RUN_SECONDS:
            raise ValueError(f'timeout is 1 to {LEAN_RUN_SECONDS} seconds')
        show = show_option(show)
        if goal is not None and (not isinstance(goal, str) or not goal):
            raise ValueError('goal must name one declared proof goal')
        if final and (show or goal is not None):
            raise ValueError('the driver must check all proof goals with the default display')
        left = run_budget.left(env)
        end = time.monotonic() + (timeout if left is None else min(timeout, left))

        checked_proof = b''

        async def replay() -> tuple[dict, list[str], bool]:
            """One replay: its reply, and what changed while it ran (named; all of it lemma modules?)."""
            nonlocal checked_proof
            async with self.attempts:
                captured, proof, bound = self._temporal_inputs(goal)
                checked_proof = proof
                if final and self.temporal_verdict is not None and self.temporal_verdict['inputs'] == bound:
                    return self.temporal_verdict, [], False
                data = json.loads(captured['inference.json'] or b'{}')
                goals = tuple(bound['goals'])
                if not goals:
                    raise ValueError('inference.json declares no proof goals')
                model = Path(data['concrete']['model'])
                clauses = Path(data['baseline']['invariants'])
                model_bytes = captured.get(str(model))
                if model_bytes is None:
                    raise ValueError(f'missing model {model}')
                text = model_bytes.decode()
                refinement_name = None
                if refinement := bound.get('refinement_goal'):
                    from .inference import RefinementGoal
                    from .refinement_goal import proof_model
                    target = RefinementGoal(refinement['name'], refinement['abstract_module'],
                                            Path(refinement['abstract_model']), Path(refinement['map']))
                    text = proof_model(text, data['concrete']['module'], target,
                                       (captured[str(target.abstract_model)] or b'').decode(),
                                       (captured[str(target.map)] or b'').decode())
                    refinement_name = target.name
                library = lemma_library.from_captured(captured, 'baseline')
                result = await asyncio.to_thread(
                    check_proofs, model, goals, math.ceil(end - time.monotonic()), text=text,
                    invariants=(captured.get(str(clauses)) or b'').decode(), submission=proof, library=library,
                    beam=self.proof_beam, show=show, refinement=refinement_name, theorems=bound.get('theorem_goal', ()))
                changed, library_only = self._temporal_changes(bound, self._temporal_inputs(goal)[2])
                verdict = {'proved': result['proved'], 'goals': list(goals), 'inputs': bound,
                           'diagnostics': result['diagnostics'], 'attempts': result['attempts'],
                           'environment': result['environment'], 'seconds': result['seconds'],
                           **({'lemmas': result['lemmas']} if 'lemmas' in result else {})}
                return verdict, changed, library_only

        async def attempt() -> dict:
            try:
                verdict, changed, library_only = await replay()
                if changed and (library_only or self.lemma_builds) and time.monotonic() < end:
                    # A prover's lemma module landed mid-replay: let the builds still running finish,
                    # then replay once on the library as it then is.
                    if self.lemma_builds:
                        await asyncio.wait(set(self.lemma_builds), timeout=max(0.0, end - time.monotonic()))
                    if time.monotonic() < end:
                        verdict, changed, _ = await replay()
                if changed:
                    return {'proved': False, 'changed': changed,
                            'diagnostics': 'Temporal check inputs changed during the replay: '
                                           + '; '.join(changed) + '. Retry the proof check.'}
                if final:
                    self.temporal_verdict = verdict
                    if verdict.get('proved') is True and goal is None:
                        self._inline_file_bodies(checked_proof)
                    return verdict
                # The attempts already hold the diagnostics. Only full checks return the audit binding.
                hidden = {'diagnostics'} if goal is None else {'diagnostics', 'inputs'}
                return {key: value for key, value in verdict.items() if key not in hidden}
            except (OSError, ValueError, KeyError, VeilRunnerError, BeamError) as exc:
                return {'proved': False, 'diagnostics': str(exc)}

        worker = asyncio.create_task(attempt())
        worker.add_done_callback(lambda done: done.exception() if not done.cancelled() else None)
        return await asyncio.shield(worker)

    def _inline_file_bodies(self, checked: bytes) -> None:
        """After the driver's check proves the submission, write it with each {"file": path} body in place
        (``checked``, the bytes the check read and bound by digest) when the proof file still resolves to
        them: the package delivers the proof text itself, which archives and later builds read, not a
        reference to a file that may change. The digest is unchanged, so the verdict stays current."""
        from . import temporal

        package = self.workspace.package
        concrete = json.loads(inputs(package)['inference.json'] or b'{}').get('concrete', {})
        filename = temporal.submission_file(bool(concrete.get('refinement_goal')), bool(concrete.get('theorem_goal')))
        path = package / filename
        raw = safe_io.read_bytes(package, path)
        if raw != checked and temporal.resolve_files(package, raw, filename) == checked:
            safe_io.write_bytes(package, path, checked)

    def _text_or_file(self, text: str | None, path: str | None, what: str) -> str | None:
        """``text`` as given inline, or the text of the agent's file ``path`` (`Workspace.source_file`),
        which the checker then uses exactly as inline text; not both."""
        if path is None:
            return text
        if text is not None:
            raise ValueError(f'give {what} inline or as a path to a file, not both')
        return self.workspace.source_file(path, 'path' if what == 'text' else f'{what}_path')

    def _lemma_errors(self, failed: dict[str, list[str]], library: lemma_library.Library,
                      rebuilt: list[lemma_library.LemmaModule]) -> dict:
        """A lemma build's errors for the reply (`present_lemma_errors`), and the file that has them whole with each
        module's text (``details``)."""
        texts = {module.name: module.text for module in rebuilt}
        shown, other = present_lemma_errors(failed, texts)
        sections = ['# Lemma build']
        for name, errors in failed.items():
            sections.append(f'## Errors of {name}')
            sections.extend('    ' + error.replace('\n', '\n    ') for error in errors)
            sections.extend((f'## Source of {name}', '    ' + texts.get(name, '').rstrip().replace('\n', '\n    ')))
        saved = self.workspace.root / 'lemma-attempts' / f'{"-".join(failed)}-{uuid.uuid4().hex[:8]}.md'
        safe_io.write_text(self.workspace.package, saved, '\n\n'.join(sections) + '\n')
        return {'errors': shown, **({'other_errors': other} if other else {}),
                'details': str(saved.relative_to(self.workspace.package))}

    async def _proof_source(self, job_id: str, failure_id: str | None, body: str | None) -> tuple[Path, dict, str]:
        if not isinstance(failure_id, str) or not re.fullmatch(r'[a-f0-9]{16}', failure_id):
            raise ValueError('invalid goal ID')
        ws = self.workspace
        path = ws.job(job_id) / 'goals' / (failure_id + '.lean')
        if not ws.exists(path.with_suffix('.json')):
            raise ValueError('no such exported goal: export_goal it first')
        metadata = ws.read_json(path.with_suffix('.json'))
        validate_layer(metadata['layer'])
        if body is None:
            text = safe_io.read_text(ws.package, path)
        else:
            # A joint goal's header ends with its `by`; a theorem's statement before its `:=`.
            text = (metadata['header'] + ('' if metadata.get('joint') else ' :=')
                    + joint_body(body, joint=bool(metadata.get('joint'))))
        if not keeps_statement(text, metadata):
            raise ValueError('keep the exported theorem statement and assumptions unchanged')
        layer = metadata['layer']
        refresh_attempts = 0
        while not goal_current(captured := inputs(ws.package), metadata):
            library = lemma_library.from_captured(self._overlaid(captured), layer)
            key = smt_cache.proof_key(str(path.relative_to(ws.package)), text, library)
            if key is not None and key.premises == 'listed' and goal_current(captured, metadata, key):
                break
            if metadata.get('joint'):
                # The joint command elaborates its named goals from the current model in Lean.
                return path, {**metadata, **goal_binding(captured, layer, metadata)}, text
            refreshed = self._regenerated(job_id, failure_id, captured, layer, key)
            if refreshed is None:
                if refresh_attempts == GOAL_REFRESH_ATTEMPTS:
                    raise ValueError(GOAL_REFRESH_BUSY)
                refresh_attempts += 1
                await self._regenerate(job_id, {failure_id: (layer, smt_cache.action_of(metadata), metadata['clause'])})
                continue
            if refreshed.get('refused'):
                raise ValueError(refreshed['refused'])
            header = refreshed['theorem'].rsplit(' :=', 1)[0]
            text = header + text[len(metadata['header']):]
            metadata = {**metadata, 'header': header, 'theorem': theorem_name(header),
                        **goal_binding(captured, layer, refreshed)}
            break
        return path, metadata, text

    async def beam_probe(self, job_id: str, failure_id: str, body: str | None = None,
                         tactics: list[str] | None = None, timeout: int = proof_attempt.DEFAULT_SECONDS,
                         show: list[str] | str | None = None, body_path: str | None = None) -> dict:
        """Test tactics at a draft's final sorry in the current layer and library. Goal states are
        compacted as try_proof's are; ``show`` expands named hypotheses, ``context``, or ``"all"``."""
        beam = self.proof_beam
        show = show_option(show)
        if type(timeout) is not int or not 1 <= timeout <= proof_attempt.MAX_SECONDS:
            raise ValueError(f'timeout is 1 to {proof_attempt.MAX_SECONDS} seconds')
        if body is not None and not isinstance(body, str):
            raise ValueError('body must be Lean source text')
        body = self._text_or_file(body, body_path, 'body')
        if tactics is None:
            tactics = ['skip']
        if (not isinstance(tactics, list) or not 1 <= len(tactics) <= MAX_BEAM_CANDIDATES
                or any(not isinstance(candidate, str) or not candidate.strip() for candidate in tactics)):
            raise ValueError(f'tactics must contain 1 to {MAX_BEAM_CANDIDATES} nonempty tactic blocks')
        path, metadata, text = await self._proof_source(job_id, failure_id, body)
        body_at = len(metadata['header']) + (0 if metadata.get('joint') else len(' :='))
        debug = re.search(r'^#(?:check|print)\b', lex(text).code, re.M)
        proof_end = debug.start() if debug else len(text)
        draft = text[body_at:proof_end]
        lines, indentation = probe_draft(text[:proof_end])
        proof = '\n'.join(lines)
        text = proof + ('\n' + text[proof_end:].rstrip() if debug else '')
        for source in [text, *('theorem probe : True := by\n  ' + candidate.replace('\n', '\n  ')
                              for candidate in tactics)]:
            if problems := proof_attempt.refused(source):
                raise ValueError('refused: ' + '; '.join(problems))
        layer = metadata['layer']
        target, invariants, library = self._lemma_layer(layer)
        root = repository_root().resolve()
        queued_at = time.monotonic()
        end = queued_at + timeout
        timing = {'attempt_queue_ms': 0, 'prepare_ms': 0, 'beam_lock_wait_ms': 0, 'beam_execution_ms': 0}

        def probe() -> dict:
            preparing_at = time.monotonic()
            try:
                built = proof_attempt.build(target.model, invariants, root=root, end=end, library=library,
                                            external=target.external_modules())
                modules = [module.name for module in built.modules()]
                source, offset = proof_attempt.attempt_text(built.environment, modules, text,
                                                           attributes=built.attributes, audit_end="")
            finally:
                timing['prepare_ms'] = round((time.monotonic() - preparing_at) * 1000)
            result = beam.probe(source, root=root, env=module_path_env(*built.folders()), end=end, offset=offset,
                                goal_lines=text.count('\n') + 1, position=(offset + len(lines) - 1, len(indentation)),
                                tactics=tactics, timing=timing)
            if built.lemma_errors:
                result['lemmas_not_built'] = built.lemma_errors
            return result

        self.proof_attempts += 1
        async with self.attempts:
            timing['attempt_queue_ms'] = round((time.monotonic() - queued_at) * 1000)
            worker = asyncio.create_task(asyncio.to_thread(probe))
            try:
                result = await asyncio.shield(worker)
            except asyncio.CancelledError:
                await asyncio.gather(worker, return_exceptions=True)
                raise
            except (TimeoutError, VeilTimeoutError):
                return {'timed_out': True, 'error': 'Beam proof probe timed out', 'timing': timing}
            except (BeamError, VeilRunnerError) as exc:
                return {'error': str(exc), 'timing': timing}
        captured = self._overlaid(inputs(self.workspace.package))
        key = smt_cache.proof_key(str(path.relative_to(self.workspace.package)), text, library)
        if not goal_current(captured, metadata, key):
            return {'error': 'the goal changed during this probe; retry against the current candidate', 'timing': timing}
        if lemma_library.from_captured(captured, layer).shas() != library.shas():
            return {'error': 'the lemma library changed during this probe; retry to load the current library',
                    'timing': timing}
        clauses = declared_clauses(strip_comments(target.model.read_text()), strip_comments(invariants))
        shown = compact_probe(result, proof, show, body_at=body_at, tactics=tactics, draft=draft, clauses=clauses)
        if 'lemmas_not_built' in result:
            shown['lemmas_not_built'] = result['lemmas_not_built']
        if show != 'all' and not all(candidate.get('closed') for candidate in result.get('candidates') or [{}]):
            # Lean's text of every message, which the reply shortens.
            saved = path.with_name(f'{failure_id}.probe-{uuid.uuid4().hex[:8]}.json')
            safe_io.write_text(self.workspace.package, saved,
                               json.dumps({'body': draft, 'tactics': tactics, **result}, indent=1, ensure_ascii=False))
            shown['details'] = str(saved.relative_to(self.workspace.package))
        return {**name_assumptions(shown, model_assumptions(target.model)), 'timing': timing}

    async def try_proof(self, job_id: str, failure_id: str | None = None, body: str | None = None,
                        timeout: int = proof_attempt.DEFAULT_SECONDS, *, attempts: list[dict] | None = None,
                        total_seconds: int = PROOF_BATCH_SECONDS, show: list[str] | str | None = None,
                        body_path: str | None = None, _deadline: float | None = None) -> dict:
        """Try a proof of the goal ``failure_id`` exported from ``job_id``
        (`export_goal`): the goal file as edited, or with ``body`` after its
        statement's ``:=`` (no file is written), against the layer's model and
        clauses as they are now (`proof_attempt.try_proof`). No check seat is
        taken; at most `attempt_slots` attempts run at once, the others wait.
        An attempt that closes is attached and recorded (`_attach_closed`);
        any other records and attaches nothing. ``show`` expands named hypotheses, ``context``, or
        ``"all"`` for the full diagnostic text."""
        if type(timeout) is not int or not 1 <= timeout <= proof_attempt.MAX_SECONDS:
            raise ValueError(f'timeout is 1 to {proof_attempt.MAX_SECONDS} seconds')
        show = show_option(show)
        if attempts is not None:
            if body is not None or body_path is not None:
                raise ValueError('body belongs in each batch attempt')
            if not isinstance(attempts, list) or any(
                    not isinstance(a, dict) or set(a) - {'failure_id', 'body', 'body_path'} or 'failure_id' not in a
                    or ('body' in a and not isinstance(a['body'], str)) for a in attempts):
                raise ValueError('attempts must be a list of {failure_id, body? or body_path?}')
            ids = proof_batch_ids(failure_id, [a['failure_id'] for a in attempts], unique=False)
            if type(total_seconds) is not int or not 1 <= total_seconds <= PROOF_BATCH_SECONDS:
                raise ValueError(f'total_seconds is 1 to {PROOF_BATCH_SECONDS} seconds')
            deadline = time.monotonic() + total_seconds
            return await self._proof_batch(ids, lambda i: self.try_proof(
                job_id, ids[i], body=attempts[i].get('body'), body_path=attempts[i].get('body_path'),
                timeout=timeout, show=show, _deadline=deadline),
                total_seconds)
        ws = self.workspace
        body = self._text_or_file(body, body_path, 'body')
        path, metadata, text = await self._proof_source(job_id, failure_id, body)
        header = metadata['header']
        try:
            manifest = load_inference_manifest(ws.package / 'inference.json')
            target = manifest.layer(metadata['layer'])
            refuse_layer_model(manifest, metadata['layer'])
            invariants = target.invariant_text()
            library = lemma_library.from_captured(self._overlaid(inputs(ws.package)), metadata['layer'])
        except (ManifestError, OSError, ValueError) as exc:
            raise ValueError(f"the {metadata['layer']} layer cannot be read: {exc}") from exc
        started = time.time()
        queued_at = time.monotonic()
        running = False
        body_at = len(header) + (0 if metadata.get('joint') else len(' :='))

        async def run_attempt() -> dict:
            nonlocal running
            async with self.attempts:
                running = True
                began = time.monotonic()
                timing = {'attempt_queue_ms': round((began - queued_at) * 1000)}
                if _deadline is not None and began >= _deadline:
                    return {'closed': False, 'timed_out': True, 'errors': [], 'seconds': 0, 'timing': timing}
                result = await asyncio.to_thread(proof_attempt.try_proof, target.model, invariants, text,
                                                 root=repository_root(), timeout=timeout, deadline=_deadline,
                                                 library=library, beam=self.proof_beam,
                                                 external=target.external_modules())
                result.setdefault('timing', {}).update(timing)
                return result

        # A cancelled batch must keep the slot occupied until its Lean worker actually exits.
        self.proof_attempts += 1
        worker = asyncio.create_task(run_attempt())
        worker.add_done_callback(lambda done: done.exception() if not done.cancelled() else None)
        try:
            result = await asyncio.shield(worker)
        except asyncio.CancelledError:
            if not running:
                worker.cancel()
            raise
        if result['closed']:
            result.update(self._attach_closed(path, metadata, text, invariants, started, library))
        clauses = declared_clauses(strip_comments(target.model.read_text()), strip_comments(invariants))
        shown = proof_attempt.display(result, text, body_at, show, clauses=clauses)
        if not result['closed'] or any(result.get(k) for k in ('goal_states', 'warnings', 'not_carried')) or (
                result.get('lemmas', {}).get('not_built')):
            saved = path.with_name(f'{failure_id}.attempt-{uuid.uuid4().hex[:8]}.md')
            safe_io.write_text(ws.package, saved, proof_attempt.details(result, text))
            shown['details'] = str(saved.relative_to(ws.package))
        return name_assumptions(shown, model_assumptions(target.model))

    def _lemma_layer(self, layer: str) -> tuple[Any, str, lemma_library.Library]:
        """The model, clauses and lemma library of ``layer``, for a change to its library: the library
        with the changes still pending (`PENDING_LEMMAS`)."""
        validate_layer(layer)
        ws = self.workspace
        try:
            manifest = load_inference_manifest(ws.package / 'inference.json')
            target = manifest.layer(layer)
            refuse_layer_model(manifest, layer)
            invariants = target.invariant_text()
            library = lemma_library.from_captured(self._overlaid(inputs(ws.package)), layer)
        except (ManifestError, OSError) as exc:
            raise ValueError(f'the {layer} layer cannot be read: {exc}') from exc
        return target, invariants, library

    def _proofs_using(self, layer: str, library: lemma_library.Library, name: str) -> list[str]:
        """The proofs attached to ``layer`` that use the lemma module ``name`` of ``library``."""
        captured = self._overlaid(inputs(self.workspace.package))
        section = layer_section(json.loads(captured['inference.json'] or b'{}'), layer)
        found = []
        for file in section.get('proofs') or []:
            text = (captured.get(str(Path(file))) or b'').decode()
            used = library.used_by(text)
            if any(module.name == name for module in used):
                found.append(file)
        return found

    async def add_lemma(self, layer: str, kind: str, name: str, text: str | None = None, timeout: int = LEAN_RUN_SECONDS,
                        path: str | None = None) -> dict:
        """Add the lemma module ``name`` (``text``: its declarations, or the file ``path`` holding them,
        `Workspace.source_file`) to ``layer``'s lemma library
        (`inveil.lemma_library`), as a ``kind`` lemma: compiled against the model (``model``) or the
        model with its clauses (``clause``), with the modules it uses, its declarations audited.
        Added only when it compiles; nothing is recorded otherwise."""
        text = self._text_or_file(text, path, 'text')
        if text is None:
            raise ValueError('give the module as text or as path')
        if kind not in lemma_library.KINDS:
            raise ValueError('kind is ' + ' or '.join(lemma_library.KINDS))
        if not isinstance(name, str) or not lemma_library.NAME.fullmatch(name):
            raise ValueError('name: letters, digits and _, starting with a letter (at most 64)')
        target, invariants, library = self._lemma_layer(layer)
        if library.get(name) is not None:
            raise ValueError(f'the {layer} layer has a lemma module {name} already: replace_lemma changes it')
        module = lemma_library.LemmaModule(name, kind, lemma_library.lemma_file(layer, name), text)
        return await self._put_lemma(layer, target, invariants, library, module, timeout)

    async def replace_lemma(self, layer: str, name: str, text: str | None = None,
                            timeout: int = LEAN_RUN_SECONDS, path: str | None = None) -> dict:
        """Replace the lemma module ``name`` of ``layer`` with ``text`` (compiled, with every module that
        uses it, as `add_lemma` compiles one), or without ``text`` remove it (refused while another module
        uses it). The proofs that use it are checked again by the next check (`smt_cache.ProofKey`)."""
        text = self._text_or_file(text, path, 'text')
        _target, invariants, library = self._lemma_layer(layer)
        old = library.get(name) if isinstance(name, str) else None
        if old is None:
            raise ValueError(f'the {layer} layer has no lemma module {name!r}')
        if text is None:
            dependents = library.dependents(old)
            if dependents:
                raise ValueError(f'{name} is used by ' + ', '.join(m.name for m in dependents)
                                 + ': replace or remove those first')
            users = self._proofs_using(layer, library, name)
            self._stage_lemma({'layer': layer, 'name': name, 'file': old.file, 'removed': True})
            applied = layer not in self._apply_pending()
            return {'removed': name, **({} if applied else {'pending': PENDING_LEMMA_NOTE}),
                    **({'proofs_using': users, 'next': 'These attached proofs used it: they fail '
                        'until they no longer do.'} if users else {})}
        module = lemma_library.LemmaModule(name, old.kind, old.file, text)
        return await self._put_lemma(layer, _target, invariants, library, module, timeout)

    async def _put_lemma(self, layer: str, target: Any, invariants: str, library: lemma_library.Library,
                         module: lemma_library.LemmaModule, timeout: int) -> dict:
        done: asyncio.Future[None] = asyncio.get_running_loop().create_future()
        self.lemma_builds.add(done)
        try:
            return await self._build_lemma(layer, target, invariants, library, module, timeout)
        finally:
            self.lemma_builds.discard(done)
            done.set_result(None)

    async def _build_lemma(self, layer: str, target: Any, invariants: str, library: lemma_library.Library,
                           module: lemma_library.LemmaModule, timeout: int) -> dict:
        if type(timeout) is not int or not 1 <= timeout <= LEAN_RUN_SECONDS:
            raise ValueError(f'timeout is 1 to {LEAN_RUN_SECONDS} seconds')
        problems = library.admit(module)
        if problems:
            raise ValueError('refused: ' + '; '.join(problems))
        # The module's own text again: nothing changes; the build says whether it stands (from the cache).
        old = library.get(module.name)
        unchanged = old is not None and old.text == module.text
        updated = library.with_module(module)
        rebuilt = [module, *updated.dependents(module)]
        start = time.monotonic()
        async with self.attempts:
            try:
                built = await asyncio.to_thread(proof_attempt.build, target.model, invariants,
                                                root=repository_root(), end=start + timeout, library=updated,
                                                only={m.name for m in rebuilt}, external=target.external_modules())
            except VeilRunnerError as exc:
                return {'added': False, 'environment': 'the model with its clauses did not build',
                        'errors': [str(exc)[-proof_attempt.MESSAGE_CHARS:]],
                        'seconds': round(time.monotonic() - start, 1)}
        failed = {m.name: built.lemma_errors[m.name] for m in rebuilt if m.name in built.lemma_errors}
        result: dict = {'module': module.name, 'kind': module.kind, 'seconds': round(time.monotonic() - start, 1)}
        if unchanged:
            reused = all(built.lemmas[m.name].reused for m in rebuilt if m.name in built.lemmas)
            return {**result, 'added': False, 'unchanged': True, 'builds': not failed,
                    **(self._lemma_errors(failed, updated, rebuilt) if failed else {'from_cache': reused}),
                    'next': 'The text is the module\'s own: nothing was changed. '
                            + ('It and the modules that use it build.' if not failed else
                               'It, or a module that uses it, does not build: the errors say why.')}
        if failed:
            return {**result, 'added': False, **self._lemma_errors(failed, updated, rebuilt),
                    'next': 'Nothing was changed. Fix the errors and call again.'}
        # The library may have changed while it built.
        if lemma_library.from_captured(self._overlaid(inputs(self.workspace.package)),
                                       layer).shas() != library.shas():
            return {**result, 'added': False,
                    'errors': {module.name: ['the lemma library changed while it built: call again']}}
        self._stage_lemma({'layer': layer, 'name': module.name, 'file': module.file, 'kind': module.kind,
                           'text': module.text})
        if layer in self._apply_pending():
            result['pending'] = PENDING_LEMMA_NOTE
        deps = [m.name for m in updated.deps(module)]
        names = list(module.declarations)
        result.update(added=True, file=module.file,
                      declarations=names if len(names) <= LEMMA_NAMES_SHOWN else len(names),
                      **({'uses': deps} if deps else {}),
                      **({'rebuilt': [m.name for m in rebuilt[1:]]} if len(rebuilt) > 1 else {}))
        users = self._proofs_using(layer, updated, module.name)
        if users:
            result['proofs_using'] = users
        return result

    async def _proof_batch(self, ids: list[str], run: Callable[[int], Awaitable[dict]], total_seconds: int, *,
                           checking: bool = False) -> dict:
        """Ordered, bounded replies; each single call owns its usual attachments and records."""
        if type(total_seconds) is not int or not 1 <= total_seconds <= PROOF_BATCH_SECONDS:
            raise ValueError(f'total_seconds is 1 to {PROOF_BATCH_SECONDS} seconds')
        started = time.monotonic()

        async def one(i: int, fid: str) -> dict:
            mark = time.monotonic()
            try:
                result = await run(i)
            except Exception as exc:
                result = {**({'proof': 'rejected'} if checking else {'closed': False}),
                          'error': goal_text.preview(str(exc))}
            result.setdefault('seconds', round(time.monotonic() - mark, 1))
            if not checking:
                return {'failure_id': fid, **result}
            result.setdefault('proof', 'timeout' if result.get('state') == 'timeout' else 'rejected')
            # The proof job already holds the full diagnostics for inspect_check.
            shown = {key: value for key, value in result.items() if key in (
                'proof', 'proof_reason', 'proof_errors', 'omitted_proof_errors', 'job_id',
                'state', 'result', 'seconds', 'elapsed_seconds', 'timed_out', 'attach', 'attach_waits_for', 'attach_note', 'replaced_proofs', 'error')}
            if result.get('errors') and not result.get('proof_errors'):
                shown['errors'] = result['errors']
            return {'failure_id': fid, **shown}

        tasks = [asyncio.create_task(one(i, fid)) for i, fid in enumerate(ids)]
        try:
            _, pending = await asyncio.wait(tasks, timeout=total_seconds)
        finally:
            for task in tasks:
                if not task.done():
                    task.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)
        results = [({'failure_id': fid, 'timed_out': True,
                     **({'proof': 'timeout'} if checking else {'closed': False}),
                     'seconds': round(time.monotonic() - started, 1),
                     'error': 'batch total time limit reached'} if task in pending else task.result())
                   for fid, task in zip(ids, tasks, strict=True)]
        return {'results': results, 'seconds': round(time.monotonic() - started, 1)}

    def _write_goal_proof(self, path: Path, metadata: dict, text: str) -> None:
        ws = self.workspace
        safe_io.write_text(ws.package, path, text)
        ws.write_json(path.with_suffix('.json'), metadata)

    def _attach_closed(self, path: Path, metadata: dict, text: str, invariants: str, started: float,
                       library: lemma_library.Library = lemma_library.EMPTY) -> dict:
        """Attach the proof ``text`` of the exported goal at ``path``, which an
        attempt just closed against the model with ``invariants``, and record
        it as `check_proof` does a proof it accepts: the goal file holds the
        proof, the attach is pending or made (`_apply_pending`), the SMT
        results table gets its ``proof`` row (`smt_cache.rows`' form, the same
        `ProofKey` and model key) and the run a job record. Nothing of this is
        evidence: a full check elaborates every attached proof
        again. ``not_attached`` says why, when the model, the clauses or the lemma
        ``library`` changed while the attempt ran, or the file is not one goal's proof alone."""
        ws = self.workspace
        layer, relative = metadata['layer'], str(path.relative_to(ws.package))
        if found := attached_proofs(text, 'the proof'):
            return {'attached': False, 'not_attached': 'Remove the diagnostic command before attaching. '
                                                       + '; '.join(found)}
        captured = self._overlaid(inputs(ws.package))
        key = smt_cache.proof_key(relative, text, library)
        if (not goal_current(captured, metadata, key)
                or lemma_library.from_captured(captured, layer).shas() != library.shas()):
            return {'attached': False, 'not_attached': 'the model, the clauses or the lemmas changed while the '
                                                       'attempt ran; try it again'}
        if key is None:
            return {'attached': False, 'not_attached': 'the file declares more than its goal\'s theorem; '
                                                       'submit the theorem body and publish supporting declarations with add_lemma'}
        self._write_goal_proof(path, metadata, text)
        replaced = [name for goal in key.theorems
                    for name, _ in self._attached_proofs(layer, goal) if name != relative]
        ws.write_json(ws.package / PENDING_ATTACHES, [*(entry for entry in self._pending() if entry['file'] != relative),
                                                      {'layer': layer, 'file': relative, 'theorem': key.theorem,
                                                       **({'goals': list(key.goals)} if key.goals else {})}])
        attached = layer not in self._apply_pending()
        run_id, finished = uuid.uuid4().hex, time.time()
        state = {'job_id': run_id, 'kind': 'invariants', 'layer': layer, 'mode': PROOF, 'state': 'completed',
                 'action': (None if smt_cache.action_of(metadata) in (INITIALIZER, DERIVATION)
                            else metadata['group']), 'requested_by': 'author',
                 'started_at': started, 'elapsed_seconds': round(finished - started, 1), 'by': 'try_proof'}
        ws.write_json(ws.job(run_id) / 'job.json', state)
        ws.write_json(ws.job(run_id) / 'summary.json', {
            'job_id': run_id, 'result': 'proof_accepted', 'mode': PROOF, 'established': False, 'proof': 'accepted',
            'proof_theorem': key.theorem, 'proof_file': relative, 'by': 'try_proof'})
        # One row per goal: a joint proof's each with its goal's theorem and the joint theorem (`smt_cache.rows`).
        targets = (list(zip(key.goals, key.clauses, strict=True)) if key.goals
                   else [(key.theorem, metadata['clause'])])
        derivation = (smt_cache.derivations(invariants).get(str(metadata['clause']))
                      if smt_cache.action_of(metadata) == DERIVATION else None)
        smt_cache.append(ws.package, [{
            'row': 'proof', 'job_id': run_id, 'layer': layer, 'action': smt_cache.action_of(metadata),
            'target': target, **{k: v for k, v in key.to_object().items() if k not in ('goals', 'clauses')},
            'theorem': goal, **({'joint': key.theorem, 'targets': list(key.clauses)} if key.goals else {}),
            **({'derivation': derivation.sha, 'derivation_sources': list(derivation.sources)} if derivation else {}),
            'model': smt_cache.model_key(captured, layer),
            'clauses': {name: text_digest(clause) for name, clause in (smt_cache.clause_texts(invariants) or {}).items()},
            'finished_at': finished} for goal, target in targets])
        return {'attached': True, 'proof': 'accepted', 'proof_file': relative, 'job_id': run_id,
                **({'replaced_proofs': replaced} if replaced else {}),
                **({} if attached else self._attach_waits(layer))}

    async def submit_ghost_protocol(self, explanation: str, env: dict[str, str] | None = None) -> dict:
        """Send the current ghost layer and its diff to the direct stage's judge. The direct stage only
        when the run allows it (`--enable-with-ghost`, from the per-turn server's arguments)."""
        stage = self.stage or (env or {}).get(STAGE_ENV)
        if stage == 'direct' and (env or {}).get(ghost_protocol.WITH_GHOST_ENV) != '1':
            raise ValueError('this run does not offer submit_ghost_protocol: deliver the baseline invariant')
        if not isinstance(explanation, str) or not explanation.strip():
            raise ValueError('explain the added fields, their updates, and the proof they help')
        reviewer = self.revision['reviewer']
        if (reviewer is None or reviewer['until'] < time.monotonic()
                or reviewer['stage'] not in ('direct', 'ghost-migrate') or not reviewer.get('ghost')):
            raise ValueError('ghost submissions need an active judge in a standalone direct or sketch safety run')
        package = self.workspace.package
        if parent_package(package) is not None or load_problem(package) is None:
            raise ValueError('ghost submissions need a protected original model at the root of the run')
        captured = inputs(package)
        data = json.loads(captured['inference.json'] or b'{}')
        if any(data['concrete'].get(k) for k in ('temporal', 'theorem_goal', 'refinement_goal')):
            raise ValueError('this target requires proving its declared goals on the original model')
        models = ghost_protocol.sources(captured)
        original_module, original, before = models['concrete']
        module, candidate, after = models['ghost']
        problems = ghost_protocol.preservation_problems(before.decode('utf-8', 'replace'),
                                                        after.decode('utf-8', 'replace'))
        # The ghost refinement pipeline's last level: the original once its ghost blocks and lines are erased.
        erased = reviewer['stage'] == 'ghost-migrate'
        if erased:
            problems += ghost_refinement.erasure_problems(before.decode('utf-8', 'replace'),
                                                          after.decode('utf-8', 'replace'))
        if problems:
            raise ValueError(f'{candidate} was not sent for review: a ghost model may only add state and its '
                             f'updates to {original}, so these must stay as they are there:\n- '
                             + '\n- '.join(problems))
        request = {'id': uuid.uuid4().hex, 'kind': ghost_protocol.REVIEW, 'explanation': explanation.strip(),
                   'module': module, 'model': candidate, 'original_module': original_module,
                   'original': original, 'inputs': ghost_protocol.review_inputs(captured),
                   **({'erased': True} if erased else {})}
        return await self._wait_for_verdict(request, reviewer['stage'], diff=ghost_protocol.model_diff(models))

    def _ghost_verdict(self, request: dict, accept: bool, reasons: str, counted: bool) -> dict:
        try:
            captured = inputs(self.workspace.package)
            current = ghost_protocol.review_inputs(captured)
        except (OSError, ValueError, KeyError):
            captured = {}
            current = None
        if request['inputs'] != current:
            return {'status': 'stale', 'reasons': 'The model changed while the review ran. Submit it again.'}
        status = ('accepted' if accept else 'declined') if counted else 'unavailable'
        content = {'status': status, 'reasons': reasons, 'request': request}
        run_id = self.record_note(ghost_protocol.REVIEW, {}, content, captured=captured, status=status)
        return {'status': status, 'reasons': reasons, 'review_id': run_id,
                **({'next': 'The review gave no verdict on this model, which says nothing of it: call '
                            'submit_ghost_protocol again; the model need not change.'}
                   if status == 'unavailable' else {})}

    def ghost_status(self) -> dict:
        """Read a verdict and a whole invariant check current on one set of inputs."""
        from inveil.review import completed, holds
        from inveil.stages.base import reused_nothing, whole_check

        package = self.workspace.package
        try:
            captured = inputs(package)
            data = json.loads(captured['inference.json'] or b'{}')
            if not data.get('ghost'):
                return {}
            models = ghost_protocol.sources(captured)
        except (OSError, ValueError, KeyError):
            return {}
        status: dict = {'model': models['ghost'][1]}
        rows = [row for row in reversed(self._rows(captured))
                if row['evidence'] and row['currency'] == 'current' and completed(row)]
        review = next((row for row in rows if row['check']['kind'] == ghost_protocol.REVIEW
                       and row['outcome'].get('status') in ('accepted', 'declined')), None)
        verdict = (self._verified_result(review) if review is not None
                   and review['outcome']['status'] == 'accepted' else None)
        if review is None or verdict is None:
            return status
        status['review_id'] = review['run_id']
        proof = next((row for row in rows if row['check']['kind'] == 'invariants'
                      and row['check'].get('layer') == 'ghost'
                      and whole_check(row['check']) and reused_nothing(row['check'])), None)
        if proof is None or not holds(proof):
            return status
        section = layer_section(data, 'ghost')
        status['delivery'] = {
            'model_kind': 'ghost', 'original': models['concrete'][1], 'model': models['ghost'][1],
            'module': models['ghost'][0], 'invariants': section.get('invariants'),
            'proofs': section.get('proofs', []), 'lemmas': section.get('lemmas', {}),
            'review': {'run_id': review['run_id'], 'status': verdict['status'], 'reasons': verdict['reasons'],
                       'inputs': review['inputs']},
            'safety': {'established': True, 'run_id': proof['run_id'], 'inputs': proof['inputs']},
        }
        return status

    async def request_abstraction_revision(self, job_id: str, diagnosis: str,
                                           proposed_change: str, failure_ids: list[str]) -> dict:
        """File a revision request citing ``job_id``, a recorded invariant check
        of this package, and wait for the judge the driver runs on it
        (`revision_review`, `decide_revision_request`): accepted, it is the
        pending request the inference controller takes up; declined, its
        reasons come back, and the stage may file at most `DECLINE_CAP` that are
        declined, and `FAILED_REVIEW_CAP` on which the judge gives no verdict,
        before this refuses."""
        if any(not task.done() for task in self.jobs.values()):
            raise ValueError('finish or cancel the current check before requesting revision')
        # The abstraction's package: this one, or its parent when this is the abstraction's child target.
        home = revision_package(self.workspace.package)
        home_manifest = load_inference_manifest(home / 'inference.json')
        if home_manifest.abstract is None:
            # A route without an abstract model (decompose, direct) has no abstraction to revise.
            raise ValueError('this package has no abstract model: there is no abstraction to revise')
        if home_manifest.refinement is None:
            # An abstract layer with no refinement is a sketch (`--pipeline sketch`): the agent's own
            # scratch model, which it edits itself. Nothing would take an accepted request up.
            raise ValueError('the abstract model here is a sketch, not an abstraction: edit it yourself')
        if not any(row.get('run_id') == job_id and row['check'].get('kind') == 'invariants' for row in self._rows()):
            raise ValueError(f'{job_id} is not an invariant check the checker service recorded for this package')
        ws = self.workspace
        job = ws.job(job_id)
        state = ws.read_json(job / 'job.json')
        result = ws.read_json(job / 'result.json')
        if not result.get('obligations') and ws.exists(job / 'progress.json'):
            result['obligations'] = [o.to_object() for o in backend_obligations(
                ws.read_json(job / 'progress.json')['results'])]
        request = revision_request(
            home, layer=state['layer'], input_hashes=state['input_hashes'],
            result=result, evidence_file=job / 'result.json', diagnosis=diagnosis,
            proposed_change=proposed_change, goals=failure_ids, job_id=job_id,
            evidence_package=None if home == self.workspace.package else self.workspace.package)
        return await self._await_review(request)

    async def _await_review(self, request: dict) -> dict:
        """Wait for the judge's verdict on ``request``, an abstraction
        revision request, within the stage's caps."""
        what, model = 'revision', 'abstraction'
        self._refuse_while_pending()
        reviewer = self.revision['reviewer']
        if reviewer is None or reviewer['until'] < time.monotonic():
            raise ValueError('no judge is reviewing requests for this package: a request is reviewed only while '
                             'the inveil driver runs the stage')
        stage = reviewer['stage']
        declined, failed = self._reviews(stage, 'declined'), self._reviews(stage, 'failed')
        if declined >= DECLINE_CAP:
            raise ValueError(f'the judge declined {declined} {what} requests of the {reviewer["stage"]} stage on '
                             f'this {model}, the most it may: continue on the current {model}')
        if failed >= FAILED_REVIEW_CAP:
            raise ValueError(f'review is unavailable: the judge gave no verdict on {failed} {what} requests of the '
                             f'{reviewer["stage"]} stage on this {model}; continue on the current {model} and report '
                             'the problem')
        if not reviewer['judge']:
            # Review is off for this run (--judge-rounds=0): the request stands as filed.
            return self._verdict(request, reviewer['stage'], accepted=True, reasons='review is off for this run',
                                 reviewer='none')
        return await self._wait_for_verdict(request, reviewer['stage'])

    def _refuse_while_pending(self) -> None:
        pending = self.revision['pending']
        if pending is None:
            return
        kind = pending['request'].get('kind')
        what = 'a ghost model review' if kind == ghost_protocol.REVIEW else 'an abstraction revision request'
        raise ValueError(f'{what} is already under review; wait for its verdict, then submit again')

    async def _wait_for_verdict(self, request: dict, stage: str, **evidence: str) -> dict:
        self._refuse_while_pending()
        waiting = asyncio.get_running_loop().create_future()
        self.revision['pending'] = {'request': request, 'stage': stage, 'future': waiting, **evidence}
        try:
            return await waiting
        finally:
            if self.revision['pending'] is not None and self.revision['pending']['future'] is waiting:
                self.revision['pending'] = None

    def _reviews_path(self) -> Path:
        return self.store.root / 'revision-reviews.json'

    def _reviews_key(self, stage: str) -> str:
        # The abstraction the requests are about: this package's, or its parent's for the child target.
        fingerprint = abstraction_fingerprint(revision_package(self.workspace.package))
        return f'{stage}:{digest(json.dumps(fingerprint, sort_keys=True).encode())}'

    def _review_counts(self) -> dict:
        try:
            counts = json.loads(self.store.read_bytes(self._reviews_path()))
        except (OSError, ValueError):
            counts = {}
        return counts if isinstance(counts, dict) else {}

    def _reviews(self, stage: str, outcome: str) -> int:
        """Requests of ``stage`` on the abstraction as it is now that the judge
        ``declined``, or on which it ``failed`` to give a verdict."""
        found = self._review_counts().get(self._reviews_key(stage), {})
        count = found.get(outcome, 0) if isinstance(found, dict) else 0
        return count if type(count) is int else 0

    def _verdict(self, request: dict, stage: str, *, accepted: bool, reasons: str, reviewer: str,
                 counted: bool = True) -> dict:
        """Record the verdict on ``request``; what the requesting agent is told.
        A decline is ``counted`` against `DECLINE_CAP`, or else (the judge gave
        no verdict) against `FAILED_REVIEW_CAP`."""
        package = self.workspace.package
        counted_as = stage
        if not accepted:
            outcome = 'declined' if counted else 'failed'
            counts = self._review_counts()
            key = self._reviews_key(counted_as)
            entry = counts.get(key)
            counts[key] = {**(entry if isinstance(entry, dict) else {}),
                           outcome: self._reviews(counted_as, outcome) + 1}
            self.store.write_json(self._reviews_path(), counts)
        # Filed where the driver looks for it: in the abstraction's package.
        record_review(revision_package(package), request, accepted=accepted, reasons=reasons, reviewer=reviewer)
        if accepted:
            return {'status': 'accepted', 'reasons': reasons, 'artifact': 'abstraction-feedback.json',
                    'next': 'End your turn now. The inference controller revises the abstraction and reruns the '
                            'stages after it; this stage\'s results are not inputs to the revision.'}
        model = 'abstraction'
        declined_left = max(0, DECLINE_CAP - self._reviews(counted_as, 'declined'))
        failed_left = max(0, FAILED_REVIEW_CAP - self._reviews(counted_as, 'failed'))
        closed = not declined_left or not failed_left
        return {'status': 'declined', 'reasons': reasons, 'declines_left': declined_left,
                'failed_reviews_left': failed_left,
                'next': f'Continue the stage in this session, on the current {model}, using the reasons. '
                        + (f'The tool refuses further requests of this stage on this {model}.' if closed else
                           f'{declined_left} more request(s) of this stage may be declined, and {failed_left} go '
                           'without a verdict, before the tool refuses.')}

    def revision_review(self, stage: str, judge: bool = True, ghost: bool = False) -> dict:
        """The driver running ``stage``: it watches for a request to review for
        the next `REVIEWER_SECONDS`, with a judge or (``judge`` false) without.
        The request under review, if any, comes back with its evidence; again
        on each call until its verdict is given (`decide_revision_request`)."""
        self.revision['reviewer'] = {'stage': stage, 'judge': judge, 'ghost': judge and ghost,
                                     'until': time.monotonic() + REVIEWER_SECONDS}
        concern = self.certification['pending']
        if concern is not None:
            return {'request': None, 'concern': concern['concern'], 'certification': concern['certification']}
        pending = self.revision['pending']
        if pending is None:
            return {'request': None}
        # The driver asks only while it judges nothing: a request handed out
        # before whose verdict never arrived (its recording failed) is handed out again.
        pending['handed_out'] = pending.get('handed_out', 0) + 1
        request = pending['request']
        if request.get('kind') == ghost_protocol.REVIEW:
            evidence = {'diff': pending['diff']}
        else:
            evidence = self._revision_evidence(request)
        return {'request': pending['request'], 'stage': pending['stage'], 'evidence': evidence}

    def _revision_evidence(self, request: dict) -> dict:
        """What the judge of ``request`` is shown beside it: the inputs changed
        since the cited check, the abstraction's apart from the stage's work
        files, and each cited goal's status in the newest completed whole
        check of its layer (`stages.whole_check`)."""
        package = self.workspace.package
        changed = changed_inputs(request.get('input_hashes'), fingerprint(inputs(package)))
        newest = None
        for row in reversed(self._rows()):
            check = row['check']
            if (check.get('kind') == 'invariants' and check.get('layer') == request['layer']
                    and not check.get('action') and check.get('mode') not in (INCREMENTAL, PREMISES, PROOF)
                    and row.get('state') == 'completed'):
                newest = row
                break
        goals = []
        latest: list[dict] = []
        if newest is not None:
            try:
                result = self.workspace.read_json(self.workspace.job(newest['run_id']) / 'result.json')
                latest = [o for o in result.get('obligations', []) if isinstance(o, dict)]
            except (OSError, ValueError):
                latest = []
        for item in request['evidence']:
            now = [o.get('status') for o in latest if (o.get('group'), o.get('clause')) == (item['group'], item['clause'])]
            goals.append({'goal': f"{item['group']}/{item['clause']}", 'cited_status': item.get('status'),
                          'status_now': now[0] if now else None})
        return {'changed_since_check': changed,
                'newest_whole_check': None if newest is None else {
                    'run_id': newest['run_id'], 'currency': newest.get('currency'),
                    'status': (newest.get('outcome') or {}).get('status')},
                'goals': goals}

    def decide_revision_request(self, request_id: str, accept: bool, reasons: str, counted: bool = True) -> dict:
        """The judge's verdict on the request under review, as the driver read
        it: the requesting agent's tool call returns with it. ``counted`` false:
        a decline the judge did not make (it gave no verdict), which the
        stage's own cap (`FAILED_REVIEW_CAP`) counts apart."""
        pending = self.revision['pending']
        if pending is None or pending['request']['id'] != request_id:
            raise ValueError('no such revision request is under review (its agent may have stopped waiting)')
        if not reasons.strip():
            raise ValueError('give the reasons the requesting agent is to act on')
        request = pending['request']
        if request.get('kind') == ghost_protocol.REVIEW:
            told = self._ghost_verdict(request, accept, reasons, counted)
        else:
            told = self._verdict(request, pending['stage'], accepted=accept, reasons=reasons,
                                 reviewer='judge', counted=counted)
        if not pending['future'].done():
            pending['future'].set_result(told)
        self.revision['pending'] = None
        return {'recorded': told['status']}

    async def _auto(self, job_id: str, timeout: int | None, requested_by: str, env: dict[str, str],
                    max_seconds: float | None, wall_seconds: float | None = None) -> dict:
        """One snapshotted CLI/Lean session; its completed steps get individual
        records."""
        refine: dict = {'name': 'auto', 'mode': 'auto', 'declaration': None, 'config': None,
                  'verdict': False, 'requested': {}, 'defaults': {}}
        return await self._check('refinement', '', timeout, job_id, None, refine, requested_by, env, max_seconds,
                                 wall_seconds=wall_seconds)

    def _live_inputs(self, kind: str, layer: str, refine: dict | None, proof: str | None = None) -> Any:
        """A job's bound inputs as the package holds them now: what `_run`
        bound at its start, read again, so that an edit to another check's
        files or manifest entry leaves the job current. A refinement check
        whose name is gone, or a package that no longer reads, gives None:
        changed."""

        package = self.workspace.package
        try:
            if refine is not None and refine['mode'] != 'auto':
                live = load_inference_manifest(package / 'inference.json')
                return check_inputs(live, live.require_refinement().check(refine['name']))
            captured = inputs(package)
            if kind == 'invariants' and proof is not None:
                return proof_fingerprint(self._overlaid(captured), layer, proof)
            if kind == 'invariants':
                return layer_fingerprint(captured, layer)
            return fingerprint(captured)
        except (OSError, ValueError, KeyError):
            return None

    def _steps_unchanged(self, snapshot: Path, names: list[str]) -> dict[str, bool]:
        """For each auto step ``names``, whether its bound inputs (`check_inputs`)
        are the same in the package now as in the job's ``snapshot``."""

        then_manifest = load_inference_manifest(snapshot / 'inference.json')
        then_spec = then_manifest.require_refinement()
        try:
            live: InferenceManifest | None = load_inference_manifest(self.workspace.package / 'inference.json')
        except (OSError, ValueError):
            live = None
        found = {}
        for name in names:
            check = then_spec.check(name)
            try:
                now = check_inputs(live, live.require_refinement().check(name)) if live is not None else None
            except (OSError, ValueError, KeyError):
                now = None
            found[name] = now is not None and now == check_inputs(then_manifest, check)
        return found

    def _record_auto_steps(self, payload: dict, parent: dict, captured: dict[str, bytes | None],
                           snapshot: Path, env: dict[str, str]) -> list[dict]:
        """Sign each actual step against its snapshot, including steps completed
        before cancellation."""
        ws = self.workspace
        manifest = load_inference_manifest(snapshot / 'inference.json')
        spec = manifest.require_refinement()
        expected = auto_schedule(spec)
        inner = payload.get('result')
        rows = inner.get('steps', []) if isinstance(inner, dict) else []
        if not isinstance(rows, list) or len(rows) > len(expected):
            raise ValueError('invalid auto session step table')
        for row, check in zip(rows, expected, strict=False):
            if not isinstance(row, dict) or (row.get('check'), row.get('mode')) != (check.name, check.mode):
                raise ValueError('auto session steps do not match the declared schedule')
            if row.get('state') != 'skipped' and not isinstance(row.get('result'), dict):
                raise ValueError('auto session step has no result')
        if parent['state'] == 'completed' and len(rows) < len(expected):
            failed = any((row.get('result') or {}).get('result') in VIOLATION_RESULTS
                         or (row.get('result') or {}).get('error') for row in rows)
            # A verdict step that gave no verdict ends the session there (`incomplete`).
            incomplete = (isinstance(inner, dict) and inner.get('result') == 'incomplete'
                          and isinstance(inner.get('incomplete'), dict)
                          and inner['incomplete'].get('check') == spec.verdict
                          and any(row.get('check') == spec.verdict for row in rows))
            if not (failed or incomplete):
                raise ValueError('auto session ended without running its declared steps')
        # Per step: an edit to another step's check leaves this one current.
        current = self._steps_unchanged(snapshot, [check.name for check in expected[:len(rows)]])
        modified = snapshot_changed(snapshot, captured)
        completed = []
        for index, (row, check) in enumerate(zip(rows, expected, strict=False)):
            if row.get('state') == 'skipped':
                completed.append({'check': check.name, 'mode': check.mode, 'state': 'skipped',
                                  **{k: row[k] for k in ('covered_by', 'reason', 'bmc_skip_reason') if k in row}})
                continue
            result = row['result']
            status = 'error' if result.get('error') else result.get('result', 'error')
            state = ('snapshot_modified' if modified else 'timeout' if status in NO_VERDICT else
                     'error' if status == 'error' else 'cancelled' if status == 'cancelled' else 'completed')
            child_id = uuid.uuid4().hex
            child = ws.job(child_id)
            verdict = status == 'no_violation_found'
            content = {'check': check.name, 'mode': check.mode, 'refinement': check.declaration,
                       'model': manifest.check_model_name(check.mode),
                       'status': status, 'holds': verdict, 'result': result,
                       'auto_job': parent['job_id'],
                       'budget': {'time_limit_seconds': row.get('share_ms', 0) / 1000}}
            refine = {'name': check.name, 'mode': check.mode, 'declaration': check.declaration,
                      'config': check.config, 'source': str(check.source.relative_to(manifest.root)),
                      'verdict': check.name == spec.verdict, 'requested': {},
                      'defaults': {'minutes': check.minutes, 'depth': check.depth,
                                   'classify_depth': check.classify_depth}}
            bound = check_inputs(manifest, check)
            if check.mode == 'bmc':
                refine['bmc_inputs'] = bmc_inputs_key(manifest, check)
                if not modified:
                    self._remember_bmc(refine, content, child_id)
            began = row.get('started_at_ms', parent['started_at'] * 1000) / 1000
            finished = row.get('finished_at_ms', time.time() * 1000) / 1000
            if index == 0:
                began = parent['started_at']
            unchanged = current[check.name]
            metadata = {'job_id': child_id, 'kind': 'refinement', 'layer': '', 'check': check.name,
                        'mode': check.mode, 'state': state, 'inputs_unchanged': unchanged,
                        'published': unchanged and state == 'completed', 'auto_job': parent['job_id'],
                        'input_hashes': fingerprint(captured), 'started_at': began,
                        'elapsed_seconds': round(max(0, finished - began), 3), 'requested_by': parent['requested_by']}
            content['evidence'] = {'job_id': child_id, 'input_hashes': fingerprint(captured)}
            result_bytes = encode_result(content)
            # The result the record hashes, in the store, before the record.
            self.store.write_json(self.store.job(child_id) / 'job.json', metadata)
            self.store.write_bytes(self.store.job(child_id) / 'result.json', result_bytes)
            self.ledger.append({'run_id': child_id, 'requested_by': parent['requested_by'],
                'check': record_check('refinement', '', None, None, None, refine, content, bound),
                'limits': job_limits(env),
                'inputs': bound,
                'started_at': began, 'finished_at': finished, 'seconds': metadata['elapsed_seconds'],
                'state': state, 'outcome': outcome(content), 'result_sha': digest(result_bytes)})
            summary = {**summarize(content), **metadata, 'recorded': True,
                       'full_result': str(child / 'result.json')}
            destination = ws.package / ('refinement-result.json' if check.name == spec.verdict else
                                         f'refinement-{check.name}-result.json')
            try:
                ws.write_json(child / 'job.json', metadata)
                ws.write_bytes(child / 'result.json', result_bytes)
                ws.write_json(child / 'summary.json', summary)
                ws.write_json(destination, content if metadata['published'] else
                              {'result': state, 'established': False, 'job_id': child_id})
            except OSError as exc:
                summary['display_errors'] = [str(exc)]
                summary['published'] = False
            completed.append(summary)
        return completed

    async def _check(self, kind: str, layer: str, timeout: int | None, job_id: str,
                     action: str | None = None, refine: dict | None = None,
                     requested_by: str = 'author', env: dict[str, str] | None = None,
                     max_seconds: float | None = None, incremental: bool = False, rerun_unknown: bool = False, certificate: bool = False,
                     reuse: bool = True, premises: dict | None = None, proof: str | None = None,
                     wall_seconds: float | None = None) -> dict:
        """Run one checker job. ``layer`` is an invariant check's layer. An
        ``incremental`` invariant check reuses the SMT results table's rows
        (`smt_cache`; with ``rerun_unknown``, not its undecided ones); a
        whole check (``certificate``: it is given the layer's certificate) proves a goal with an entry by
        that entry alone (`smt_cache.certify`), and, unless not ``reuse`` (a gate's check), takes the entries
        this service or a recorded check proved so before as proven (`replayed`, `_verified_proofs`);
        one with ``premises`` (`check_premises`: ``goals`` or a ``sweep``, and ``seconds``) runs only those
        goals, each from its premises;
        one with ``proof`` checks only that attached proof, pending or not (`check_proof`).

        The checker reads a snapshot in a private directory (mode 0700, outside
        the package) and writes its outputs there; the directory is removed
        when the job ends, after display copies of its logs are put in the
        job's directory in the package."""
        captured = inputs(self.workspace.package)
        if proof is not None:
            captured = self._overlaid(captured)
        if premises is not None and (diagnostic := premises.get('chain_draft')) is not None:
            captured = chain_draft_inputs(self.workspace.package, captured, diagnostic, diagnostic['draft'])
        private = Path(tempfile.mkdtemp(prefix='inveil-check-', dir=self.scratch))
        self.private[job_id] = private
        try:
            summary = await self._run(kind, layer, timeout, job_id, action, refine, requested_by, env,
                                      max_seconds, captured, private,
                                      incremental=incremental, rerun_unknown=rerun_unknown, certificate=certificate,
                                      reuse=reuse, premises=premises, proof=proof, wall_seconds=wall_seconds)
        finally:
            self.private.pop(job_id, None)
            self.live_checks.pop(job_id, None)
            shutil.rmtree(private, ignore_errors=True)
            if proof is None:
                try:
                    self._apply_pending(ending=job_id)
                except (OSError, ValueError, KeyError, safe_io.UnsafePath):
                    pass  # applied before the next check, or whatever reads the proofs next
        swept = premises.get('sweep') if premises is not None else None
        if (kind == 'invariants' and proof is None and requested_by != 'driver' and not selection_off()
                and (premises is None or (isinstance(swept, dict) and swept.get('backend') != 'smgmt'))
                and summary.get('smgmt_candidates')
                and summary.get('state') == 'completed' and summary.get('inputs_unchanged') is True):
            summary = await self._smgmt_retry(layer, job_id, requested_by, env, summary, premises)
        return summary

    async def _smgmt_retry(self, layer: str, job_id: str, requested_by: str, env: dict[str, str] | None,
                           summary: dict, premises: dict | None) -> dict:
        """After an agent's invariant check or sweep, retry its `smgmt_candidates` (at most `AUTO_SMGMT_GOALS`)
        with the smgmt backend, each from its target clause alone, at `AUTO_SMGMT_SECONDS` per attempt, in
        one sweep of its own (`ladder.smgmt_retry_sweep`). Its job takes at most `AUTO_SMGMT_RUN_SECONDS`, ends
        `AUTO_SMGMT_DEADLINE_MARGIN` before the run's deadline and within an author's wall for the check, and
        does not start with less than `AUTO_SMGMT_LEAST_SECONDS`. It is a sweep like the agent's: recorded, each goal it proves with a
        certificate entry (a chain draft's, a draft diagnosis that records none). The reply says what was
        retried and closed (``smgmt_retry``) and lists as ``smgmt_candidates`` only the goals still open;
        the check's own result is unchanged."""
        # The whole job, within the run's deadline (leaving time to wrap up) and an author's wall per check.
        limit = float(AUTO_SMGMT_RUN_SECONDS)
        if (rest := run_budget.left(env)) is not None:
            limit = min(limit, rest - AUTO_SMGMT_DEADLINE_MARGIN)
        if (wall := self._author_wall(requested_by)) is not None:
            spent = summary.get('elapsed_seconds')
            limit = min(limit, wall - (spent if isinstance(spent, (int, float)) else wall))
        if limit < AUTO_SMGMT_LEAST_SECONDS:
            return {**summary, 'smgmt_retry': {'retried': 0, 'skipped': 'too little time left for it'}}
        candidates = [(str(c['action']), str(c['clause'])) for c in summary['smgmt_candidates']]
        count = int(summary.get('smgmt_candidate_count', len(candidates)))
        retried = candidates[:AUTO_SMGMT_GOALS]
        sub_id = uuid.uuid4().hex
        request: dict = {'sweep': smgmt_retry_sweep(retried), 'seconds': AUTO_SMGMT_SECONDS}
        draft = premises.get('chain_draft') if premises is not None else None
        if isinstance(draft, dict):
            # A follow-up diagnosis of the same draft: never the first-step gate's sweep.
            request['chain_draft'] = {**draft, 'full_sweep': False, 'gate_sweep': False}
        # The checker's own budget is the retry's, not the check's it follows.
        job_env = {**(env if env is not None else checker_env()), CHECK_MINUTES_ENV: f'{limit / 60:g}'}
        swept = await self._check('invariants', layer, max(1, math.floor(limit)), sub_id, requested_by=requested_by,
                                  env=job_env, max_seconds=limit, premises=request, wall_seconds=limit)
        report = swept.get('sweep')
        closed: list[tuple[str, str]] = []
        if (isinstance(report, dict) and swept.get('inputs_unchanged') is True
                and swept.get('state') in ('completed', 'timeout')):
            left = set(report.get('left') or [])
            closed = [goal for goal in retried if f'{goal[0]}/{goal[1]}' not in left]
        summary = dict(summary)
        summary['smgmt_retry'] = {
            'job_id': sub_id, 'state': swept.get('state'), 'elapsed_seconds': swept.get('elapsed_seconds'),
            'seconds_per_goal': AUTO_SMGMT_SECONDS, 'retried': len(retried),
            'proven': [f'{a}/{c}' for a, c in closed], 'proven_count': len(closed),
            **({'errors': swept['errors']} if swept.get('errors') else {}),
            'note': SMGMT_RETRY_DRAFT_NOTE if isinstance(draft, dict) else SMGMT_RETRY_NOTE}
        still = [goal for goal in candidates if goal not in closed]
        if still or count > len(candidates):
            summary['smgmt_candidates'] = [{'action': a, 'clause': c} for a, c in still]
            summary['smgmt_candidate_count'] = count - len(closed)
        else:
            for key in ('smgmt_candidates', 'smgmt_candidate_count', 'smgmt_note'):
                summary.pop(key, None)
        try:
            self.workspace.write_json(self.workspace.job(job_id) / 'summary.json', summary)
        except OSError:
            pass  # a display copy: the reply carries it
        return summary

    async def _run(self, kind: str, layer: str, timeout: int | None, job_id: str, action: str | None,
                   refine: dict | None, requested_by: str, env: dict[str, str] | None,
                   max_seconds: float | None, captured: dict[str, bytes | None],
                   private: Path, *, incremental: bool = False,
                   rerun_unknown: bool = False, certificate: bool = False, reuse: bool = True,
                   premises: dict | None = None, proof: str | None = None,
                   wall_seconds: float | None = None) -> dict:
        ws = self.workspace
        auto = refine is not None and refine['mode'] == 'auto'
        env = env if env is not None else checker_env()
        job = ws.job(job_id)
        snapshot = private / 'inputs'
        write_snapshot(captured, snapshot)
        # What the record binds: exactly the inputs the checker reads, as snapshotted.
        diagnostic = premises.get('chain_draft') if premises is not None else None

        def live_inputs() -> Any:
            if diagnostic is None:
                return self._live_inputs(kind, layer, refine, proof)
            from .chain_diagnosis import DRAFT

            try:
                live = chain_draft_inputs(ws.package, inputs(ws.package), diagnostic,
                                          _read_optional(ws.package, ws.package / DRAFT))
                return layer_fingerprint(live, layer)
            except (OSError, ValueError, KeyError):
                return None

        checked_model = None
        if refine is not None and not auto:
            copy = load_inference_manifest(snapshot / 'inference.json')
            snapshot_check = copy.require_refinement().check(refine['name'])
            bound = check_inputs(copy, snapshot_check)
            checked_model = copy.check_model_name(snapshot_check.mode)
            refine = {**refine, 'source': str(snapshot_check.source.relative_to(copy.root))}
            if snapshot_check.mode == 'abstract_model':
                refine['profile_instance'] = profile_instance(snapshot_check.source)
            if snapshot_check.mode == 'bmc':
                refine = {**refine, 'bmc_inputs': bmc_inputs_key(copy, snapshot_check)}
                earlier = self._bmc_limit(refine)
                if earlier is not None:
                    raise ValueError(f"BMC unknown at depth {earlier['depth']} for these snapshot inputs; "
                                     f"see run {earlier['run_id']}; deeper requests need changed inputs")
        elif kind == 'invariants':
            bound = (proof_fingerprint(captured, layer, proof) if proof is not None
                     else layer_fingerprint(captured, layer))
        else:
            bound = fingerprint(captured)
        if auto:
            env.pop('INVEIL_BMC_REUSE', None)
        if not auto:
            self.live_checks[job_id] = lambda: live_inputs() == bound
        previous = ws.previous(kind, layer, action) if diagnostic is None else None
        state = {'job_id': job_id, 'kind': kind, 'layer': layer, 'state': 'running',
                 'published': False, 'action': action, 'requested_by': requested_by,
                 **({'check': refine['name'], 'mode': refine['mode']} if refine is not None else {}),
                 **({'mode': INCREMENTAL} if incremental else {}),
                 **({'mode': PREMISES} if premises is not None else {}),
                 **({'mode': PROOF} if proof is not None else {}),
                 'started_at': time.time(), 'input_hashes': fingerprint(captured),
                 **({'model_hashes': model_fingerprint(captured, layer)} if kind == 'invariants' else {}),
                 'progress': 'checker subprocess; detailed backend phase unavailable'}
        ws.write_json(job / 'job.json', state)
        manifest = str(snapshot / 'inference.json')
        progress_file = private / 'progress.json'
        if kind == 'invariants':
            args = ['check-invariants', manifest, layer, '--timeout', str(timeout)]
            args += ['--progress-file', str(progress_file)]
            if action:
                args += ['--action', action]
            if incremental:
                # The layer's rows, as the table holds them now: what the run may reuse.
                table = private / 'smt-results.jsonl'
                table.write_text(''.join(json.dumps(row) + '\n' for row in smt_cache.read(ws.package)
                                         if row.get('layer') == layer), encoding='utf-8')
                args += ['--incremental', str(table), *(['--rerun-unknown'] if rerun_unknown else [])]
            if premises is not None:
                request = private / 'premises.json'
                if 'sweep' in premises:
                    # A sweep: the goals it takes, open ones among them, are known once Lean reports the sources.
                    request.write_text(json.dumps(premises['sweep']), encoding='utf-8')
                    table = private / 'smt-results.jsonl'
                    table.write_text(''.join(json.dumps(row) + '\n' for row in smt_cache.read(ws.package)
                                             if row.get('layer') == layer), encoding='utf-8')
                    args += ['--sweep', str(request), '--sweep-table', str(table)]
                else:
                    request.write_text(json.dumps(premises['goals']), encoding='utf-8')
                    args += ['--premises', str(request)]
                if premises.get('seconds') is not None:
                    args += ['--premise-seconds', str(premises['seconds'])]
            if certificate:
                # The layer's rows, the certificate's entries: a goal with one is proven with it alone. And,
                # unless a gate's check proves every entry again, the entries this service proved so before,
                # in its own store (`replayed`), and the hand proofs a recorded check proved
                # (`_verified_proofs`), which the run takes as proven again.
                table = private / 'smt-results.jsonl'
                table.write_text(''.join(json.dumps(row) + '\n' for row in smt_cache.read(ws.package)
                                         if row.get('layer') == layer), encoding='utf-8')
                args += ['--certificate', str(table)]
                if reuse:
                    replayed = private / 'replayed.json'
                    replayed.write_text(json.dumps({**self._verified_proofs(layer), **self.replayed(layer)}),
                                        encoding='utf-8')
                    args += ['--replayed', str(replayed)]
            if proof is not None:
                args += ['--proof', proof]
            canonical = result_file(layer)
            if proof is not None:
                # Its attach marks the layer's result file stale (`_apply_pending`), not the job.
                canonical = f'{layer}-proof-result.json'
            elif diagnostic is not None:
                canonical = ('chain-draft-premises-result.json' if diagnostic['full_sweep']
                             else 'chain-draft-follow-up-result.json')
            elif action or incremental or premises is not None:
                self._stale_layer_result(captured, layer)
                # Never the layer's result file, which only a full check writes.
                canonical = (f'{layer}-incremental-result.json' if incremental else
                             f'{layer}-premises-result.json' if premises is not None else f'{layer}-action-result.json')
        elif refine is not None:
            # Without a timeout, the check's whole time limit.
            args = ['check-refinement', manifest, *(['--auto', '--progress-file', str(progress_file)] if auto else
                                                   ['--check', refine['name']]),
                    *(['--timeout', str(timeout)] if timeout is not None else [])]
            for key, value in refine['requested'].items():
                args += ['--' + key.replace('_', '-'), str(value)]
            # Only the verdict check may stand as the refinement verdict; a scratch run stands for nothing.
            canonical = ('refinement-auto-result.json' if auto
                         else f"refinement-{refine['name']}-scratch-result.json" if refine.get('scratch')
                         else 'refinement-result.json' if refine['verdict']
                         else f"refinement-{refine['name']}-result.json")
        else:
            raise ValueError(f'no check of kind {kind}')
        # Never read: the result comes from the checker's stdout.
        args += ['--output', str(private / 'result.json')]
        if refine is not None and not auto:
            args += ['--progress-file', str(progress_file)]  # what a bfs or walk is doing (`progress`)
        destination = ws.package / canonical
        try:
            ws.write_bytes(job / 'previous-canonical.json', ws.read_bytes(destination))
        except OSError:
            pass  # none yet, or not a plain file
        # An old success must not survive a failed/cancelled check of a changed
        # candidate. Retain the old evidence, but make the phase gate fail closed.
        ws.write_json(destination, {'result': 'running', 'established': False, 'job_id': job_id})
        if auto:
            ws.write_json(ws.package / 'refinement-result.json',
                          {'result': 'running', 'established': False, 'job_id': job_id})
        env = env if env is not None else checker_env()
        process = None
        pipe = None
        reader = None
        output = bytearray()
        started = time.monotonic()
        if wall_seconds is not None:
            # On the wall's own clock and from its start: no clock step moves one against the other.
            env = {**env, SEARCH_END_MONOTONIC_ENV: str(started + wall_seconds - report_margin(wall_seconds))}
        payload: dict = {}
        sweep_complete = False
        display_errors: list[str] = []

        def display(write, *args) -> None:
            # A display copy that cannot be written (a planted symlink on the
            # way) is skipped: the record does not depend on it.
            try:
                write(*args)
            except OSError as exc:
                display_errors.append(str(exc))

        try:
            # The result is read from the CLI's stdout: a pipe this service holds,
            # unlike the --output file.
            write_end, stream, pipe = await open_pipe()
            try:
                with (private / 'stderr.log').open('wb') as err:
                    process = await asyncio.create_subprocess_exec(
                        *CHECKER_COMMAND, *args, cwd=REPO, env=env, stdin=asyncio.subprocess.DEVNULL,
                        stdout=write_end, stderr=err, start_new_session=True)
            finally:
                os.close(write_end)
            reader = asyncio.create_task(read_stream(stream, output))
            if kind in COMPILED_KINDS:
                # One check, all its Lean runs included, searches within the
                # check's time limit; compilation has its own allowance.
                search: float = check_seconds(env)
            else:
                assert timeout is not None
                search = timeout
            if max_seconds is not None:
                search = min(search, max_seconds)
            budget = job_wall_seconds(kind, search, compilation_seconds(env))
            if wall_seconds is not None:
                budget = min(budget, wall_seconds)
            while process.returncode is None:
                left = budget - (time.monotonic() - started)
                if left <= 0:
                    raise TimeoutError('checker wall-time limit exceeded')
                try:
                    await asyncio.wait_for(process.wait(), min(15, left))
                except asyncio.TimeoutError:
                    state['elapsed_seconds'] = round(time.monotonic() - started, 1)
                    display(ws.write_json, job / 'job.json', state)
            # Reap what the CLI left behind: its output is then complete, and
            # nothing reads the snapshot any more.
            await stop_process(process)
            try:
                await asyncio.wait_for(asyncio.shield(reader), 10)
            except asyncio.TimeoutError:
                pass  # a detached descendant holds the pipe; the CLI's own output is all in
            printed = parse_output(output)
            state['exit_code'] = process.returncode
            if printed is None:
                # The CLI prints every result it reaches, so this one crashed. The
                # --output file is never read.
                stderr = (private / 'stderr.log').read_text(errors='replace')
                last = next((line.strip() for line in reversed(stderr.splitlines()) if line.strip()), '')
                payload = {'result': 'error', 'errors': [
                    f'checker exited {process.returncode} without a result' + (f': {last}' if last else ''),
                    *([stderr[-4000:]] if stderr.strip() else [])]}
                state['state'] = 'error'
            else:
                payload = printed
                nested = payload.get('result')
                rejected = any(payload.get(key) or (isinstance(nested, dict) and nested.get(key))
                               for key in ('error', 'lean_errors'))
                if process.returncode not in (0, 1) or rejected or outcome(payload).get('status') == 'error':
                    state['state'] = 'error'
                elif outcome(payload).get('status') in NO_VERDICT:
                    # The checker's own limit stopped it (a BMC budget, a Lean timeout).
                    state['state'] = 'timeout'
                else:
                    state['state'] = 'completed'
            if diagnostic is not None and process.returncode in (0, 1):
                from .chain_diagnosis import sweep_finished

                assert premises is not None
                picked_count = len({(goal['action'], goal['clause']) for goal in premises['goals']}) if (
                    'goals' in premises) else None
                sweep_complete = sweep_finished(payload, picked_count=picked_count)
                if sweep_complete:
                    # Per-goal timeouts and translation errors are diagnostic outcomes.
                    state['state'] = 'completed'
                    undecided = any(row['status'] != 'proven' for row in payload['obligations'])
                    payload['result'] = 'premises_unknown' if undecided else 'premises_proven'
                    payload['errors'] = []
            if snapshot_changed(snapshot, captured):
                # The checker may have read other inputs than the record would name.
                state['state'] = 'snapshot_modified'
            # The job's own inputs, not the whole package: an edit to another
            # check's files or manifest entry leaves it current (as its record
            # would be). An auto job is current only if every step it ran is.
            try:
                if auto:
                    inner = payload.get('result') if isinstance(payload, dict) else None
                    rows = inner.get('steps', []) if isinstance(inner, dict) else []
                    ran_steps = [row['check'] for row in rows if isinstance(row, dict)
                                 and row.get('state') != 'skipped' and isinstance(row.get('check'), str)]
                    unchanged = all(self._steps_unchanged(snapshot, ran_steps).values())
                else:
                    unchanged = live_inputs() == bound
            except (OSError, ValueError, KeyError):
                unchanged = False
            state['inputs_unchanged'] = unchanged
            state['published'] = unchanged and state['state'] == 'completed'
            payload['evidence'] = {'job_id': job_id, 'input_hashes': state['input_hashes'],
                                   'full_induction': (kind == 'invariants' and state['state'] != 'error'
                                                      and not action and not incremental
                                                      and premises is None and proof is None),
                                   **({'layer_hashes': layer_fingerprint(captured, layer)}
                                      if kind == 'invariants' else {})}
            if diagnostic is not None:
                state['elapsed_seconds'] = round(time.monotonic() - started, 1)
                payload['elapsed_seconds'] = state['elapsed_seconds']
            if state['published']:
                try:
                    ws.write_json(destination, payload)
                except OSError as exc:
                    state['published'] = False
                    display_errors.append(str(exc))
        except asyncio.CancelledError:
            state['state'] = 'cancelled'
            raise
        except Exception as exc:
            state['state'] = 'timeout' if isinstance(exc, TimeoutError) else 'error'
            payload = {'result': state['state'], 'errors': [str(exc)]}
        finally:
            # A further cancel waits until the run is recorded.
            held = False
            if process is not None:
                try:
                    held = await finish(stop_process(process))
                except OSError as exc:
                    state['state'] = 'error'
                    state['published'] = False
                    payload = {'result': 'error', 'errors': [f'checker cleanup failed: {exc}']}
            if pipe is not None:
                pipe.close()
            if reader is not None and not reader.done():
                reader.cancel()
                held |= await finish(asyncio.gather(reader, return_exceptions=True))
            if state['state'] in ('error', 'cancelled', 'timeout'):
                payload = payload or {'result': state['state'], 'errors': []}
            if checked_model is not None:
                payload.setdefault('model', checked_model)
            auto_steps_summary = []
            if refine is not None and not auto and state['state'] == 'completed':
                self._remember_bmc(refine, payload, job_id)
            if auto:
                inner = payload.get('result')
                # Only an interrupted CLI can leave usable partial progress.
                # A returned/rejected payload must never be upgraded by the
                # unfenced progress file into authenticated passing records.
                interrupted = state['state'] in ('timeout', 'cancelled') and not output
                if interrupted:
                    try:
                        partial = json.loads((private / 'progress.json').read_bytes())
                    except (OSError, ValueError):
                        partial = {}
                    rows = inner.get('steps', []) if isinstance(inner, dict) else []
                    rows = partial.get('steps', []) if len(partial.get('steps', [])) > len(rows) else rows
                    # A step the progress shows still running was stopped with this job.
                    rows = [{**row, 'state': 'completed', 'pending': False, 'result': {
                                'result': 'cancelled', 'termination_reason': {'kind': 'job_stopped'},
                                'execution': row.get('execution') or {}}}
                            if isinstance(row, dict) and row.get('pending') is True and row.get('result') is None
                            else row for row in rows]
                    payload = {'check': 'auto', 'mode': 'auto', 'status': state['state'], 'holds': False,
                               'result': {'result': state['state'], 'steps': rows}}
                try:
                    if interrupted or (state['state'] in ('completed', 'timeout')
                            and isinstance(inner, dict) and isinstance(inner.get('steps'), list)
                            and not inner.get('error') and not inner.get('lean_errors')
                            and inner.get('kind') == 'refinement_auto'):
                        auto_steps_summary = self._record_auto_steps(payload, state, captured, snapshot,
                                                                     env or checker_env())
                except (OSError, ValueError) as exc:
                    state['state'] = 'error'
                    state['published'] = False
                    payload['error'] = f'could not record auto steps: {exc}'
            if diagnostic is None or 'elapsed_seconds' not in state:
                state['elapsed_seconds'] = round(time.monotonic() - started, 1)
            if diagnostic is not None:
                from . import chain_diagnosis

                payload['elapsed_seconds'] = state['elapsed_seconds']
                profile = chain_diagnosis.sweep_summary(diagnostic['structure'], payload)
                profile['elapsed_seconds'] = state['elapsed_seconds']
                profile['gate_satisfied'] = False
                if diagnostic['structure_error'] is not None:
                    profile['structure_error'] = diagnostic['structure_error']
                profile_path = (ws.package / chain_diagnosis.STRUCTURE.with_name(f"draft-sweep-v{diagnostic['version']}.md")
                                if diagnostic['full_sweep'] else job / 'draft-diagnosis.md')
                if sweep_complete and state['state'] == 'completed' and state.get('inputs_unchanged'):
                    goal_clauses = {row['clause'] for row in payload['obligations']}
                    if (diagnostic['gate_sweep']
                            and len(diagnostic['extra'] & goal_clauses) >= chain_diagnosis.MIN_DRAFT_CLAUSES):
                        from . import chain_tools

                        try:
                            async with self.chain_lock:
                                if live_inputs() == bound:
                                    st = chain_tools.store(ws.package)
                                    chain_state = st.state()
                                    chain_state[chain_diagnosis.TARGET_SWEEP_DIGEST] = digest(diagnostic['draft'])
                                    st._save(chain_state)
                                    profile['gate_satisfied'] = True
                        except OSError as exc:
                            display_errors.append(f'could not save the target sweep in chain state: {exc}')
                    display(ws.write_bytes, profile_path, chain_diagnosis.render_sweep(profile).encode())
                payload['chain_diagnosis'] = profile
            # The record hashes these very bytes; the package gets a copy of them.
            result_bytes = encode_result(payload)
            # Display copies of what the checker left in the private directory.
            display(ws.write_bytes, job / 'stdout.log', bytes(output))
            rg_progress = composition_progress_file(private / 'progress.json')
            for name in ('stderr.log', 'progress.json', 'progress.json.goals', rg_progress.name):
                if (private / name).is_file():
                    display(lambda name=name: ws.write_bytes(job / name, (private / name).read_bytes()))
            if (private / 'progress.json').is_file():
                state['retained_progress'] = str(job / 'progress.json')
            display(ws.write_json, job / 'job.json', state)
            if not state['published']:
                display(ws.write_json, destination, {'result': state['state'] if state['state'] != 'completed'
                        else 'stale_inputs', 'established': False, 'job_id': job_id})
            # A completed chain sweep already ranks the open work by action and field group.
            # Keep one diagnostic example inline. The full result still contains every obligation.
            ranked_sweep = diagnostic is not None and 'sweep' in payload and sweep_complete and state['state'] == 'completed'
            preview = summarize(payload, previous, limit=1) if ranked_sweep else summarize(payload, previous)
            if ranked_sweep and 'sweep' in preview:
                preview['sweep']['left'] = preview['sweep']['left'][:3]
            summary = {**preview, **{k: state[k] for k in
                ('job_id', 'kind', 'layer', 'check', 'mode', 'state', 'elapsed_seconds', 'inputs_unchanged',
                 'published') if k in state},
                'full_result': str(job / 'result.json')}
            if (layer == CHAIN_LAYER and kind == 'invariants' and premises is None and diagnostic is None
                    and state['state'] == 'completed' and state.get('inputs_unchanged')):
                if targets := proof_targets(payload):
                    summary['proof_targets'] = targets
            if diagnostic is not None:
                summary['diagnosis'] = {'version': diagnostic['version'],
                                        'finished': sweep_complete and state['state'] == 'completed',
                                        'elapsed_seconds': profile['elapsed_seconds'],
                                        'gate_satisfied': profile['gate_satisfied'],
                                        **chain_diagnosis.ranked_preview(profile)}
                if not diagnostic['gate_sweep']:
                    summary['diagnosis']['gate_note'] = 'The first-step gate requires the full target sweep.'
                if diagnostic['structure_error'] is not None:
                    summary['diagnosis']['structure_error'] = diagnostic['structure_error']
                if summary['diagnosis']['finished'] and state.get('inputs_unchanged'):
                    summary['diagnosis']['report'] = str(profile_path)
            if (kind == 'invariants' and state['state'] in ('timeout', 'cancelled', 'error')
                    and 'retained_progress' not in state):
                summary.update(component_check_progress(rg_progress))
            if state['state'] == 'snapshot_modified':
                summary['snapshot_result'] = summary.get('result')
                summary['result'] = 'snapshot_modified'
                summary['established'] = False
            elif state.get('inputs_unchanged') is False:
                summary['snapshot_result'] = summary.get('result')
                summary['result'] = 'stale_inputs'
                summary['established'] = False
            # Every finished job is recorded, whatever its end; a scratch run is not evidence.
            try:
                if diagnostic is not None or (refine is not None and refine.get('scratch')):
                    summary.update(recorded=False, diagnostic_only=True, established=False)
                elif not auto:
                    # The result the record hashes, in the store, before the record.
                    self.store.write_json(self.store.job(job_id) / 'job.json', state)
                    self.store.write_bytes(self.store.job(job_id) / 'result.json', result_bytes)
                    self.ledger.append({
                    'run_id': job_id, 'requested_by': requested_by,
                    'check': record_check(kind, layer, action, timeout, max_seconds, refine, payload,
                                          bound if refine is not None and not auto else None,
                                          incremental=incremental, rerun_unknown=rerun_unknown,
                                          premises=premises is not None,
                                          proof=proof is not None),
                    'limits': {**job_limits(env), **({'wall_seconds': wall_seconds} if wall_seconds is not None else {})},
                    'inputs': bound,
                    'started_at': state['started_at'], 'finished_at': time.time(),
                    'seconds': state['elapsed_seconds'], 'state': state['state'],
                        'outcome': recorded_outcome(state, payload), 'result_sha': digest(result_bytes)})
                summary.setdefault('recorded', True)
            except OSError as exc:
                summary['recorded'] = False
                summary['ledger_error'] = str(exc)
            if kind == 'invariants' and diagnostic is None:
                # What its SMT dischargers decided, for later incremental checks (`smt_cache`).
                try:
                    smt_cache.append(ws.package, smt_cache.rows(
                        payload, job_id=job_id, layer=layer,
                        mode=(INCREMENTAL if incremental else PREMISES if premises is not None
                              else PROOF if proof is not None else 'full'),
                        action=action))
                except (OSError, ValueError) as exc:
                    display_errors.append(f'SMT results table: {exc}')
                if certificate:
                    try:
                        self._record_replays(payload, job_id, layer)
                    except (OSError, ValueError) as exc:
                        display_errors.append(f'replay records: {exc}')
                if proof is None:
                    try:
                        summary.update(self._proved_meanwhile(payload, layer, float(state['started_at'])))
                    except (OSError, ValueError, KeyError, TypeError) as exc:
                        display_errors.append(f'proofs attached meanwhile: {exc}')
                if proof is not None:
                    # The action's other goals, which the proof check did not run: as the table decides them.
                    try:
                        summary['action_goals'] = self.certificate(layer).get('actions', {}).get(action or INITIALIZER)
                    except (OSError, ValueError, KeyError) as exc:
                        display_errors.append(f'action goals: {exc}')
            elif kind == 'invariants' and diagnostic is not None:
                # A chain draft sweep's results, kept for the proof phase: its goals are layer `sketch:chain`'s
                # on the swept version, and a row decides a goal only while its model text, target, action and
                # premises are the ones it ran on (`smt_cache.plan`). When that version is handed over, the
                # proof phase's checks reuse what the sweep proved, and the gate still proves every entry again.
                try:
                    found = smt_cache.rows(payload, job_id=job_id, layer=layer, mode=PREMISES, action=None)
                    head_key = chain_head_model_key(captured, diagnostic)
                    for row in found:
                        if row.get('row') == 'check':
                            row.update(model=head_key, chain_draft=diagnostic['version'])
                    smt_cache.append(ws.package, found)
                except (OSError, ValueError, KeyError) as exc:
                    display_errors.append(f'SMT results table: {exc}')
            # The package's copy, for display: nothing relies on it.
            display(ws.write_bytes, job / 'result.json', result_bytes)
            if display_errors:
                summary['display_errors'] = display_errors[:5]
            if auto:
                inner = payload.get('result')
                inner = inner if isinstance(inner, dict) else {}
                summary.update(steps=auto_steps_summary, found_by=inner.get('found_by'),
                               bmc_skip_reason=inner.get('bmc_skip_reason'),
                               incomplete=inner.get('incomplete'),
                               result=inner.get('result', payload.get('status', state['state'])),
                               budget=payload.get('budget'), status=payload.get('status'),
                               holds=False, established=False)
            display(ws.write_json, job / 'summary.json', summary)
            from .debug_runtime import event as debug_event

            debug_event('check', package=ws.package, job_id=job_id,
                        check_kind=kind, check_mode=refine.get('mode') if refine else layer,
                        trusted=bool(summary.get('recorded') and state['state'] == 'completed'
                                     and state.get('inputs_unchanged') is not False),
                        protection=self.ledger.protection,
                        state=state['state'], seconds=state['elapsed_seconds'], payload=payload)
        if held:
            raise asyncio.CancelledError()
        return summary


def tool(name: str, description: str, properties: dict, required: list[str] | None = None) -> dict:
    return {'name': name, 'description': description, 'inputSchema': {
        'type': 'object', 'properties': properties, 'required': required or [],
        'additionalProperties': False}}


#: How an agent picks the time between reviews of a running check.
REVIEW_AFTER = ('Seconds to wait before this call returns with progress, unless the check ends first (then it '
                f'returns at once, with the whole result). At least {MIN_REVIEW_SECONDS // 60} min: a shorter value '
                f'is raised to {MIN_REVIEW_SECONDS} s. A refinement auto or walk check runs for a known time: the '
                'service waits about a third of it (5 to 30 min) whatever value is given, so wait on it without '
                'polling. For any other check, raise it toward the maximum once the check has run for a while. Goals '
                'that run much longer than usual are counted in the review (slow_goal_count), with up to '
                f'{SLOW_GOALS_SHOWN} examples in slow_goals. continue_check returns '
                'early at the first of them only with wake_on_slow_goal. A background task you started (a prover, a '
                'background command) that finishes ends the wait at once, except on a sketch\'s check: its reply is in '
                'background.')

PAGE = {'offset': {'type': 'integer', 'default': 0}, 'limit': {'type': 'integer', 'default': 4000, 'maximum': 8000}}

#: Every tool, as the author sees it.
_PATTERN_EVENT: dict = {
    'type': 'object', 'required': ['action'], 'additionalProperties': False,
    'properties': {
        'action': {'type': 'string', 'description': 'An action name in the searched model.'},
        'args': {'type': 'object', 'description': 'Parameters by name. $name binds or reuses a value. '
                                                  'Omission or null allows any value.',
                 'additionalProperties': {'type': ['string', 'integer', 'boolean', 'null']}},
    },
}

_GUIDED_PATTERN: dict = {
    'type': 'object', 'required': ['stages'], 'additionalProperties': False,
    'description': 'Required for mode guided. Stages form an ordered subsequence with typed argument bindings.',
    'properties': {
        'stages': {'type': 'array', 'minItems': 1, 'maxItems': 32, 'items': {
            **_PATTERN_EVENT, 'properties': {
                **_PATTERN_EVENT['properties'],
                'within': {'type': 'integer', 'minimum': 1, 'description': 'Maximum steps since the previous stage.'},
                'without': {'type': 'array', 'items': _PATTERN_EVENT,
                            'description': 'Events forbidden strictly between the previous stage and this one.'},
                'before': {'type': 'string', 'description': 'A named state predicate before this action.'},
                'after': {'type': 'string', 'description': 'A named state predicate after this action.'},
            },
        }},
        'goal': {'type': 'string', 'description': 'Optional named property to violate after completing the pattern.'},
        'goalWithin': {'type': 'integer', 'minimum': 0, 'description': 'Further steps allowed to violate goal.'},
        'bfsDepth': {'type': 'integer', 'minimum': 0, 'description': 'Local lookahead depth. Use zero to disable it.'},
        'bfsNodes': {'type': 'integer', 'minimum': 0, 'description': 'Local lookahead queue budget.'},
        'bfsStall': {'type': 'integer', 'minimum': 0, 'description': 'Steps without progress before trying lookahead.'},
    },
}

_PROOF_REPLAY_ARGS = {
    'timeout': {'type': 'integer', 'default': 60},
    'goal': {'type': 'string', 'description': 'Check just this declared goal while editing. Omit to check all goals.'},
    'show': {'type': 'array', 'items': {'type': 'string'},
             'description': 'Diagnostics are compact by default. Expand named hypotheses (e.g. ["hNext"]), '
                            'the preamble with ["context"], every goal with ["goals"], the goals tagged '
                            '`case pos` with ["case pos"], or every message with ["all"].'},
}


TOOLS = [
    tool('workspace', 'List recent checker jobs and saved context notes for this package.', {}),
    tool('diagnose_refinement', 'Elaborate Refinement.lean against the concrete model and its finite counterpart '
         'when declared. For supplied instances, check that the refinement map derives an abstract instance '
         'from the model used by BFS; without instances, elaborate the verdict check\'s declarations (its '
         'instances and its `refinement … using` map) on that model. On the finite counterpart the map, written in the concrete model\'s '
         'vocabulary, is read through the package\'s port map; each symbol it reads that the port map does not '
         'provide is reported.', {
        'instances': {'type': 'array', 'maxItems': 8, 'items': {'type': 'object', 'properties': {
            'instance': {'type': 'string', 'description': '`{ sort := type, ... }`, a concrete instance'},
            'theory': {'type': 'string', 'description': '`{ field := value, ... }`; omitted: `{ }`'}},
            'required': ['instance']}},
        'timeout': {'type': 'integer', 'minimum': 1, 'default': 300}}),
    tool('probe', 'Estimate the cost of a candidate criterion, for choosing it: never evidence, nothing is checked '
         'or recorded. kind=refinement: a candidate bfs, walk or abstract_model entry of the abstraction '
         'criterion, its check run for `seconds` (a bfs: its layers extrapolated to the depth that fits the '
         'verdict\'s share of an auto check at the check limit; a walk: its throughput and the prefix\'s coverage; '
         'abstract_model: whether the search closed).', {
        'kind': {'type': 'string', 'enum': ['refinement']},
        'mode': {'type': 'string', 'enum': ['bfs', 'walk', 'abstract_model'],
                 'description': 'kind=refinement: the entry\'s mode.'},
        'instance': {'type': 'string', 'description': '`{ sort := type, ... }`: a type for each sort, as '
                                                      '`#model_check` takes them; of the concrete model, or of '
                                                      'the abstract model for mode abstract_model'},
        'theory': {'type': 'string', 'description': '`{ field := value, ... }`, every theory field of that model; '
                                                    'omitted: `{ }`, for a model with none'},
        'depth': {'type': 'integer', 'minimum': 1, 'description': 'A bfs\'s target depth (omitted: until the budget).'},
        'minutes': {'type': 'number', 'description': 'kind=refinement, walk: the entry\'s minutes (default 1).'},
        'max_steps': {'type': 'integer', 'minimum': 1, 'description': 'kind=refinement, walk: steps per walk.'},
        'seconds': {'type': 'integer', 'minimum': 1, 'maximum': MAX_PROBE_SECONDS, 'default': DEFAULT_PROBE_SECONDS,
                    'description': 'The prefix search\'s time.'}}, ['kind', 'instance']),
    tool('check', 'Start an invariant check on the target model or a named sketch. Only recorded checks of the '
                  'target can establish its invariant. Use continue_check to wait for an in-flight job.', {
        'kind': {'type': 'string', 'enum': ['invariants'], 'default': 'invariants'},
        'layer': layer_schema(default='baseline'),
        'timeout': {'type': 'integer', 'minimum': 1, 'maximum': LEAN_RUN_SECONDS},
        'action': {'type': 'string', 'description': 'One action, initializer, or derive.'},
        'review_after': {'type': 'integer', 'minimum': 1, 'maximum': MAX_REVIEW_SECONDS,
                         'default': MIN_REVIEW_SECONDS, 'description': REVIEW_AFTER},
        'mode': {'type': 'string', 'enum': list(INVARIANT_MODES),
                 'description': 'Full checks replay certificate entries. Incremental checks reuse earlier results.'},
        'wait': {'type': 'boolean', 'default': True,
                 'description': 'False returns the job ID immediately. Wait with continue_check.'},
        'rerun_unknown': {'type': 'boolean', 'default': False,
                          'description': 'In incremental mode, rerun previously undecided goals.'}}),
    tool('wait_for_sketches',
         'Start a wait with task_ids for the whole batch. After 50 minutes the tool can return refresh '
         'with a batch_id. Resume with batch_id alone. The pending list is informational. '
         'When the whole batch finishes, the tool returns every summary, including failures.',
         {'task_ids': {'type': 'array', 'items': {'type': 'string'}, 'minItems': 1},
          'batch_id': {'type': 'string', 'description': 'Resume the batch returned by a refresh.'}}),
    tool('continue_check', 'Wait on the same live job until it ends or the next review. When it ends, the '
         'reply is the whole result. A review while it still runs lists only what is new since this job\'s '
         'previous reply: the counts, the goals newly not proven (new_unresolved, with short previews), the goals '
         'proven since (proven_since_last), new slow goals, and elapsed time, state and inputs_unchanged; not the '
         'goals listed before.', {
        'job_id': {'type': 'string'}, 'review_after': {'type': 'integer', 'minimum': 1, 'maximum': MAX_REVIEW_SECONDS,
                                                       'default': MIN_REVIEW_SECONDS,
                                                       'description': REVIEW_AFTER},
        'wake_on_slow_goal': {'type': 'boolean', 'default': False,
                              'description': 'Return early at the first goal that runs much longer than usual '
                                             '(slow_goal). Off by default: slow goals are listed in the review, '
                                             'and many goals of a large model legitimately take minutes.'}},
        ['job_id']),
    tool('cancel_check', 'Cancel the owned job and kill its checker process group; retain partial evidence.', {
        'job_id': {'type': 'string'}}, ['job_id']),
    tool('runs', 'List recorded runs, newest first. Each record carries validity (protected: written by the '
                 'checker service where no agent can change it; unprotected: in a run without the sandbox; legacy: '
                 'from before; unreadable), evidence (whether it counts here: a protected record, or an unprotected '
                 'one this service wrote) and currency (current; stale, with the changed '
                 'inputs), all computed on this read. The driver reads full records. Agent listings omit input '
                 'hashes, which are available for an individual run through inspect_run.', {
        'check': {'type': 'string', 'description': 'Only runs of this declared check.'},
        'mode': {'type': 'string', 'enum': list(CHECK_MODES)},
        'kind': {'type': 'string', 'enum': list(RECORD_KINDS)},
        'currency': {'type': 'string', 'enum': list(CURRENCY)},
        'validity': {'type': 'string', 'enum': list(VALIDITY)},
        'evidence': {'type': 'boolean', 'description': 'Only records that count as evidence here (true), or '
                                                       'only those that do not (false).'},
        'state': {'type': 'string', 'enum': list(STATES)},
        'offset': {'type': 'integer', 'minimum': 0, 'default': 0},
        'limit': {'type': 'integer', 'minimum': 1, 'maximum': 50, 'default': 10}}),
    tool('replay_trace', 'Replay the counterexample trace a recorded bfs, walk or abstract_model run holds on '
                         "its check's finite instance, step by step. Refinement: each step's abstract match and the "
                         'first divergence (with the abstract outcomes there); abstract_model: the first state where '
                         'a clause fails. A diagnostic, not evidence; the trace is read from the record.', {
        'run_id': {'type': 'string'}, 'timeout': {'type': 'integer', 'minimum': 1, 'default': 600}}, ['run_id']),
    tool('inspect_run', 'Read one run: its record (including input hashes, validity and currency) and saved summary; or page one '
                        'failure summary by its ID (of a running check: its result so far), or failure_id="full" for the complete '
                        'result, including refinement traces.', {
        'run_id': {'type': 'string'}, 'failure_id': {'type': 'string', 'default': ''}, **PAGE}, ['run_id']),
    tool('evidence_summary', 'Per declared refinement check: the latest current record that is evidence, merged '
                             'coverage of walks, and gaps in the evidence (no_current_run, failed, not_exhaustive, '
                             'action_never_fired, ...). Evidence: a protected record, or in a run without the '
                             'sandbox an unprotected one of this run.', {
        'check': {'type': 'string', 'description': 'Only this declared check.'}}),
    tool('export_goal', 'Export an exact generated VC theorem for manual proof from a completed or cancelled check. '
         'When a check reused a goal or its statement needs refreshing, the tool regenerates it for the current '
         'candidate. The reply\'s `regenerated` gives the input hashes it was built from. The body starts with '
         '`unveil_named`, which gives each clause the goal assumes as a hypothesis `h_<clause>`; '
         '`unveil_named [c1, c2]` keeps only those. A proof attached before for the same goal keeps its body. '
         'The reply gives the goal file (`artifact`, which holds the statement) and `proof_line`, the line where '
         'its proof starts, not the statement itself: read the file. '
         'Group related goals with failure_ids (up to 32): when all the files are `<failure_id>.lean` in one '
         'folder, the reply gives that folder once (`goal_dir`) and each goal as a row [failure_id, action, '
         'clause] in `goals` (read a file for where its proof starts); otherwise each goal\'s file and '
         'proof_line. With '
         'joint, failure_ids of one action become one joint goal (prove_veil_invariant_goals): one proof of '
         'them all, one goal per clause after unveil_named, each with the post-states of the clauses before '
         'it; pass its failure_id to try_proof.', {
        'job_id': {'type': 'string'}, 'failure_id': {'type': 'string'},
        'failure_ids': {'type': 'array', 'minItems': 1, 'maxItems': MAX_PROOF_BATCH,
                        'uniqueItems': True, 'items': {'type': 'string'}},
        'joint': {'type': 'boolean', 'default': False}}, ['job_id']),
    tool('check_proof', 'The slow way to attach a proof: try_proof attaches a proof it closes, in seconds. Use '
         'it only as a fallback: it elaborates the whole model again. Facts several proofs share go in the lemma '
         'library (add_lemma), which try_proof imports. It attaches the edited exported theorem and checks that proof '
         'alone, refreshing its statement for the current candidate when needed. Lean audits axioms and Veil '
         'registers the exact @[veil] proof. The result\'s proof is accepted, rejected (with Lean\'s errors in '
         'proof_errors) or timeout, whatever the action\'s other goals are; action_goals says which of those the '
         'SMT results table covers. It runs beside other checks, including other check_proof calls. The result '
         'is never the layer\'s check. Check related proofs together with failure_ids (up to 32). '
         'The checker runs each proof independently so another proof\'s errors cannot affect its verdict. '
         'For full diagnostics use inspect_check with the returned job_id and failure_id="full".', {
        'job_id': {'type': 'string'}, 'failure_id': {'type': 'string'},
        'failure_ids': {'type': 'array', 'minItems': 1, 'maxItems': MAX_PROOF_BATCH,
                        'uniqueItems': True, 'items': {'type': 'string'}},
        'total_seconds': {'type': 'integer', 'minimum': 1, 'maximum': PROOF_BATCH_SECONDS,
                          'default': PROOF_BATCH_SECONDS, 'description': 'Batch wall time, including queued checks.'},
        'timeout': {'type': 'integer', 'minimum': 1, 'maximum': LEAN_RUN_SECONDS, 'default': LEAN_RUN_SECONDS},
        'review_after': {'type': 'integer', 'minimum': 1, 'maximum': MAX_REVIEW_SECONDS,
                         'default': MIN_REVIEW_SECONDS, 'description': REVIEW_AFTER},
        'wait': {'type': 'boolean', 'default': True,
                 'description': 'false: return the job at once; continue_check(job_id) waits on it.'}},
        ['job_id']),
    tool('beam_probe', 'Inspect or try tactics in an exported goal with Lean Beam. Supply a proof draft ending '
         'in a sorry (its own last line, indented like the tactics before it, or `· sorry`), or use the exported '
         'draft. You may follow the final sorry with an unindented `#check` or `#print name`. '
         'Tactic blocks are tried independently '
         'at that sorry. Omit tactics to see its goal state. Keep promising tactics in the next draft and use '
         'try_proof with the final body. Each call loads the current shared lemma library. Its timing shows the '
         'checker queue, preparation, Beam lock wait and Beam execution in milliseconds. `probe_point` gives the '
         'probe point: the body line of the draft\'s last sorry, and any other sorry left open. Without tactics, '
         '`goal` is its goal. With tactics, each is a row of `candidates` (one tactic: the reply itself): '
         '`closed`, Lean\'s first error on one line (`error`; "same as N" repeats row N\'s) with the step it is at '
         '(`failed_at`), or the goals it leaves (`goals_left`). Goals prioritize conclusion dependencies '
         'and facts about variables in the conclusion. Unmentioned clauses are counted unless explicitly rewritten. '
         'Inferred `have` facts and potentially rewritten body facts show their current types. '
         'A copy of a term inside the conclusion (a havoc choice\'s cases) is one line ⟪…⟫ naming '
         'where it differs. Long subterms repeated in the reply are named `$t1`, `$t2`, … in `abbreviations`. '
         '`show` expands them. `details` is the file with Lean\'s whole text. All results are exploratory.',
         {'job_id': {'type': 'string'}, 'failure_id': {'type': 'string'}, 'body': {'type': 'string'},
          'body_path': {'type': 'string', 'description': PATH_INPUT.format(what='body')},
          'tactics': {'type': 'array', 'minItems': 1, 'maxItems': MAX_BEAM_CANDIDATES, 'items': {'type': 'string'}},
          'show': {'type': 'array', 'items': {'type': 'string'},
                   'description': 'Expand named hypotheses (e.g. ["has"], ["h_C_th"]), the preamble with '
                                  '["context"], every goal with ["goals"], the goals tagged `case pos` with '
                                  '["case pos"], or Lean\'s raw reply, nothing shared or abbreviated, with ["all"].'},
          'timeout': {'type': 'integer', 'minimum': 1, 'maximum': proof_attempt.MAX_SECONDS,
                      'default': proof_attempt.DEFAULT_SECONDS}},
         ['job_id', 'failure_id']),
    tool('try_proof', 'Try a proof of an exported goal (export_goal); one that closes is attached. Use this, not '
         '`lake env lean` on a probe file of your own: it compiles only the goal\'s theorem, against the model with '
         'the current clauses built once and cached. Without `body`, the exported goal file as you edited it; '
         'with `body`, include `by` for an ordinary theorem (e.g. `by\\n  unveil_named [c1, c2]`). '
         'For a joint goal, pass the tactics after the exported `by`. '
         f'Attempts can run side by side ({proof_attempt.DEFAULT_PARALLEL} at once by default; more wait). '
         'Failures show Lean errors and `trace_state` goals, with lines in the exported file and proof body. '
         'The goal preview prioritizes conclusion dependencies, shows inferred types and expands potential rewrites. It '
         'folds repeated conclusions; repeated long subterms are named in `abbreviations`. Messages not shown get '
         'one line each in `other_errors`, `other_goal_states`, `other_warnings`. Omega constraints keep their atom legend. '
         'Read the `details` artifact for the original diagnostics. '
         '`closed`: no error, no `sorry`, and only the standard axioms. A closed attempt is attached and '
         'recorded as its goal\'s proof (`attached`; with `body`, the goal file is written with it). '
         'A final `#check` or `#print name` is diagnostic only. Remove it before attaching the proof. '
         'An unsuccessful attempt leaves the goal file alone. It neither waits for '
         'nor blocks a running check. Prepare related proofs together, then submit attempts '
         '([{failure_id, body?}], up to 32) in one call. Results stay in input order; failures do not stop '
         'other attempts. `attach: pending` means the manifest is updated once the live check ends.', {
        'job_id': {'type': 'string'}, 'failure_id': {'type': 'string'},
        'attempts': {'type': 'array', 'minItems': 1, 'maxItems': MAX_PROOF_BATCH,
                     'items': {'type': 'object', 'additionalProperties': False, 'required': ['failure_id'],
                               'properties': {'failure_id': {'type': 'string'}, 'body': {'type': 'string'},
                                              'body_path': {'type': 'string'}}}},
        'total_seconds': {'type': 'integer', 'minimum': 1, 'maximum': PROOF_BATCH_SECONDS,
                          'default': PROOF_BATCH_SECONDS, 'description': 'Batch wall time, including builds and queueing.'},
        'body': {'type': 'string', 'description': 'The proof after `:=` for a theorem, or after `by` for a joint '
                                                  'goal. Omit it to read the exported goal file.'},
        'body_path': {'type': 'string', 'description': PATH_INPUT.format(what='body')},
        'show': {'type': 'array', 'items': {'type': 'string'},
                 'description': 'Expand named hypotheses (e.g. ["has"]), the preamble with ["context"], '
                                'every goal with ["goals"], the goals tagged `case pos` with ["case pos"], '
                                'or every original diagnostic with ["all"].'},
        'timeout': {'type': 'integer', 'minimum': 1, 'maximum': proof_attempt.MAX_SECONDS,
                    'default': proof_attempt.DEFAULT_SECONDS,
                    'description': 'Seconds for the attempt itself; the build of the model, when due, comes first.'}},
        ['job_id']),
    tool('add_lemma', 'Add a lemma module to a layer\'s lemma library: theorems your '
         'hand proofs share, proven once instead of copied into each proof. `kind` model: facts about the model\'s '
         'own types, functions and definitions, compiled against the model without its clauses, so no clause edit '
         'rebuilds them; they cannot name a clause or `Invariants`. `kind` clause: single-state facts that name '
         'clauses, rebuilt when the clauses change; use it only for what needs a clause name. Several lemmas in '
         'one call make one module: group related ones, since each module costs every attempt an import. A '
         'module may use any other (a model module only model modules; modules that would use each other are '
         'refused); a model module builds without the clauses, so a clause file that does not compile does not '
         'stop it. It is compiled and its '
         'declarations audited as attached proofs are (only the standard axioms: no `sorry`, no SMT step); only '
         'then is it added (`added`; `declarations` names them, or counts them past '
         f'{LEMMA_NAMES_SHOWN}), else `errors` give Lean\'s errors at their line in `text`. Every try_proof '
         'attempt of the layer imports the library; a baseline library is also imported by check_temporal. '
         'Either kind may define helpers with `def`, `abbrev`, `structure` or `inductive`. For a module '
         'named `Ranks`, put helpers between `namespace InVeilLemma.Ranks` and `end InVeilLemma.Ranks`. '
         'The full check elaborates the library with the attached proofs. '
         'No attribute, instance, `private`, or Veil spec command: a lemma states facts about the model, '
         'it never changes or restates it. While a check of the layer runs, the module is added once it ends '
         '(`pending`); try_proof and beam_probe use it at once.', {
        'layer': layer_schema(default='concrete'),
        'kind': {'type': 'string', 'enum': list(lemma_library.KINDS)},
        'name': {'type': 'string', 'description': 'The module\'s name: letters, digits and _.'},
        'text': {'type': 'string', 'description': 'The module\'s declarations, as Lean source: binders explicit, '
                                                  'e.g. `theorem foo {node : Type} [DecidableEq node] … := by …`. '
                                                  'Give text or path.'},
        'path': {'type': 'string', 'description': PATH_INPUT.format(what='text')},
        'timeout': {'type': 'integer', 'minimum': 1, 'maximum': LEAN_RUN_SECONDS, 'default': LEAN_RUN_SECONDS,
                    'description': 'Seconds for the build, the model\'s when it is due included.'}},
        ['layer', 'kind', 'name']),
    tool('replace_lemma', 'Replace a lemma module of the layer\'s library with new text, or remove it (no `text`). '
         'A replacement rebuilds the module and every module that uses it, directly or through another, and '
         'audits them; it is made only if all of them compile. Every attached proof that uses the module, '
         'directly or through another module, is checked again by the next check (`proofs_using`), and fails '
         'there if the new text no longer gives it what it used. A module another one uses is not removed.', {
        'layer': layer_schema(default='concrete'),
        'name': {'type': 'string'},
        'text': {'type': 'string', 'description': 'The new declarations; with neither text nor path: remove the module.'},
        'path': {'type': 'string', 'description': PATH_INPUT.format(what='text')},
        'timeout': {'type': 'integer', 'minimum': 1, 'maximum': LEAN_RUN_SECONDS, 'default': LEAN_RUN_SECONDS}},
        ['layer', 'name']),
    tool('check_premises', 'Run the SMT solver on goals of an invariant check, each from only some of the clauses '
         '(with the model\'s assumptions, or those you keep), all in one Lean run. Give either `goals`, each with the '
         'clauses you name as its premises, or a `sweep`: one premise selection over many goals at once, with no '
         'limit on their number. A sweep takes the goals with no certificate entry (`goals: "open"`, the default) '
         'or all of them, of the `actions` and target `clauses` you name (all when omitted), or only those whose '
         'target clause is new or edited since an earlier check (`since_job`). Each goal is tried from its own '
         'target clause plus the union of: the `premises` you list, the clauses of the `components` you name (by '
         'their `-- components:` tags; `basic` for the basic clauses), and with `related: true` the clauses that '
         'read a state field the action writes or the target clause reads (found syntactically, per goal). With '
         'none of these, a goal is tried from its target clause alone: enough for a goal whose action writes none '
         'of the clause\'s fields. A sweep tries one finite-model-find setting (`fmf`, off by default). '
         f'`seconds` per attempt: at most {PICKED_SMT_SECONDS}; a sweep\'s default is {SWEEP_SECONDS}, so try '
         f'10 to 20 first and give more only to the goals left; named goals default to {PICKED_SMT_SECONDS}. '
         '`minutes` caps the whole check. A goal proven is recorded from exactly its premises and assumptions: an '
         'entry of the certificate, so a later change to any other clause leaves it proven. A goal not proven is '
         'only not proven from these premises: never a counterexample to induction, and nothing is recorded. The '
         'result is never the layer\'s check; a sweep\'s says how many goals it ran and proved, and which are left. '
         '`assumptions` keeps only those of the model\'s assumptions (omitted: all of them). Narrow them when the '
         'solver times out on goals of a model with heavy assumptions (quantifier alternations, arithmetic) the '
         'goal does not need; a goal proven from fewer assumptions holds with all of them. An `initializer` goal '
         'assumes no invariant: name it in `goals` with `assumptions` and no premises (a sweep takes no initializer '
         'goal). A derivation\'s goal (`action` "derive", `clause` the derived clause), named in `goals`, takes as '
         'premises some of its derivation\'s sources (omitted: all of them), and no `assumptions`; a sweep takes '
         'none. A clause the layer does not declare, or an assumption its model does not, is refused before Lean '
         'runs. During chain build, chain_draft=target or head sweeps the fixed version with '
         'chain/work/draft-invariants.lean and writes a diagnostic report. Set sweep.goals=all, related=true, '
         'fmf=off and seconds=10 for the first-step gate; omit other filters except any specific model assumptions. '
         'After it finishes, use selected goals and premises, or a filtered sweep, on target or head at the usual '
         'per-attempt limit. Follow-ups do not satisfy the first-step gate. ' + SMGMT_ADVICE, {
        'assumption_groups': {'type': 'object', 'additionalProperties': {'type': 'array', 'items': {'type': 'string'}},
                              'description': 'Name repeated assumption lists once for this batch of named goals.'},
        'goals': {'type': 'array', 'minItems': 1, 'maxItems': MAX_PICKED_GOALS,
                  'items': {'type': 'object', 'additionalProperties': False,
                            'required': ['action', 'clause'],
                            'properties': {'action': {'type': 'string'}, 'clause': {'type': 'string'},
                                           'premises': {'type': 'array', 'items': {'type': 'string'},
                                                        'description': 'At least one clause; none for an '
                                                                       'initializer goal; for a derivation\'s '
                                                                       'goal, its sources by default.'},
                                           'assumptions': {'oneOf': [{'type': 'array', 'items': {'type': 'string'}},
                                                                     {'type': 'string'}],
                                                           'description': 'Assumption names or a key in '
                                                                          'assumption_groups; omitted: all.'}}}},
        'sweep': {'type': 'object', 'additionalProperties': False,
                  'description': 'In place of goals: one premise selection over many goals.',
                  'properties': {
                      'goals': {'type': 'string', 'enum': list(SWEEP_SCOPES), 'default': 'open',
                                'description': 'open: the goals with no certificate entry; all: every goal.'},
                      'actions': {'type': 'array', 'items': {'type': 'string'}, 'minItems': 1,
                                  'description': 'Only these actions\' goals; omitted: every action.'},
                      'clauses': {'type': 'array', 'items': {'type': 'string'}, 'minItems': 1,
                                  'description': 'Only goals with these target clauses; omitted: every clause.'},
                      'since_job': {'type': 'string',
                                    'description': 'Only goals whose target clause is new or edited since this '
                                                   'earlier check of the layer (its job_id).'},
                      'premises': {'type': 'array', 'items': {'type': 'string'},
                                   'description': 'Clauses every goal gets as premises.'},
                      'components': {'type': 'array', 'items': {'type': 'string'},
                                     'description': 'Components whose clauses every goal gets as premises '
                                                    '(basic: the basic clauses).'},
                      'related': {'type': 'boolean', 'default': False,
                                  'description': 'Also, per goal, the clauses that read a field the action writes '
                                                 'or the target clause reads.'},
                      'assumptions': {'type': 'array', 'items': {'type': 'string'},
                                      'description': 'The model\'s assumptions to keep, by name; omitted: all.'},
                      'fmf': {'type': 'string', 'enum': ['off', 'on'], 'default': 'off'},
                      'backend': {'type': 'string', 'enum': ['smgmt'],
                                  'description': 'Opt in to reconstructed smgmt proofs with the bundled cvc5 and '
                                                 'finite model finding off. Omit to use the usual solver.'}}},
        'seconds': {'type': 'integer', 'minimum': 1, 'maximum': PICKED_SMT_SECONDS,
                    'description': f'Per attempt. Defaults to {SWEEP_SECONDS} for a regular sweep, '
                                   f'10 for a draft sweep, and {PICKED_SMT_SECONDS} for named goals.'},
        'minutes': {'type': 'number', 'exclusiveMinimum': 0, 'description': 'A cap on the whole check\'s time.'},
        'chain_draft': {'type': 'string', 'enum': ['target', 'head'],
                        'description': 'During chain build, profile the target or current head with the draft.'},
        'layer': layer_schema(default='baseline'),
        'review_after': {'type': 'integer', 'minimum': 1, 'maximum': MAX_REVIEW_SECONDS,
                         'default': MIN_REVIEW_SECONDS,
                         'description': REVIEW_AFTER},
        'wait': {'type': 'boolean', 'default': True,
                 'description': 'false: start the check and return its job_id at once; wait with continue_check.'}},
        []),
    tool('submit_ghost_protocol', 'Submit the ghost model declared in inference.json to the independent judge. '
         'If accepted, a full invariant check on this exact model can finish the direct or sketch run.', {
        'explanation': {'type': 'string', 'description': 'List added fields, initial values, update locations '
                        'and the proof they help.'}}, ['explanation']),
    tool('request_abstraction_revision', 'Ask for the abstraction to be revised, citing unresolved goals of a '
         'recorded invariant check of this package: explain the contract or phase mismatch and the proposed change. '
         'An independent judge reviews the request while this call waits. Accepted: end your turn; the driver '
         'revises the abstraction and reruns the later stages. Declined: the reasons come back, and you continue in '
         f'this session; after {DECLINE_CAP} declined requests, or {FAILED_REVIEW_CAP} without a verdict, the tool '
         'refuses. It is not a proof verdict.', {
        'job_id': {'type': 'string'}, 'diagnosis': {'type': 'string'},
        'proposed_change': {'type': 'string'}, 'failure_ids': {'type': 'array', 'items': {'type': 'string'}}},
        ['job_id', 'diagnosis', 'proposed_change', 'failure_ids']),
    tool('smt_results', 'List what the SMT solver decided per goal in earlier invariant checks of this package '
         '(the table incremental checks reuse), newest first: each goal\'s action, target clause, result (proven or '
         'unknown), seconds, decision method and job. Filter by layer, clause, action, result or job.', {
        'detail': {'type': 'boolean', 'description': 'Include premises, solver settings and check metadata.'},
        'summary': {'type': 'boolean', 'description': 'Count matching history rows by result and unknowns by action '
                                                      'and clause across all pages. Omit individual rows.'},
        'layer': layer_schema(),
        'clause': {'type': 'string', 'description': 'The target clause (doesNotThrow for that goal).'},
        'action': {'type': 'string', 'description': 'The action (initializer for the initial state).'},
        'result': {'type': 'string', 'enum': ['proven', 'unknown']},
        'job_id': {'type': 'string'},
        'offset': {'type': 'integer', 'minimum': 0, 'default': 0},
        'limit': {'type': 'integer', 'minimum': 1, 'maximum': 200, 'default': 50}}),
    tool('check_level', 'Check a level of the ghost refinement pipeline as the driver will when your turn ends: '
         'its mapping.json\'s kind, its model, its registration in inference.json, and on the last level the '
         'erasure check against the original. Also warns, never as a problem, about '
         'what the guide asks and the driver does not require (design note, action map, clause map). Reads '
         'only.', {'level': {'type': 'integer', 'minimum': 0, 'description': 'k of levels/<k>'}},
         ['level']),
    tool('chain_status', 'The refinement chain: its versions (each with the step that made it, its kind, the '
         'version it was made from, whether it closed and the goal file for a pending proof), the head, proved '
         'and pending coupling sets, and the working copy '
         '`chain/work/Model.lean` you edit for the next step.', {}),
    tool('chain_step', 'Make the working copy the next version, by a step of `kind` from the head, and prove '
         'the step\'s obligations in Lean: the map from the head to the new version (each kind\'s default, '
         'with your overrides: Lean text, the state as `s`, the theory as `th`, an action as '
         '`<new action> <args>` or `stutter`, its args reading the pre-state as `s` and the theory as `th` too, '
         'with the models\' `open` namespaces open), the step file, and one obligation per action and per initial '
         'state, closed leaf by leaf. Returns map overrides, default counts, the full step record path, '
         'closer counts and residuals. If any leaves stay open, use the editable goal file with '
         'submit_step_proof, or change the model or map and make a new step. Before the first step, finish '
         'check_premises on the current target draft. A step can take minutes.', {
        'name': {'type': 'string', 'pattern': '^[A-Z][A-Za-z0-9_]*$',
                 'description': 'The step\'s name (a Lean identifier, unique in the chain).'},
        'kind': {'type': 'string', 'enum': ['add_ghost', 'abstract_type', 'delete_field', 'modify_action',
                                            'edit_declarations'],
                 'description': 'Use edit_declarations for law or clause edits with the same initializer and actions.'},
        'edits': {'type': 'array', 'description': 'Optional ordered replacements in chain/work/Model.lean. '
                  'Each old text must occur exactly once after preceding edits. The whole edit is saved before '
                  'Lean checks it, including when the candidate leaves open goals.',
                  'items': {'type': 'object', 'required': ['old', 'new'], 'additionalProperties': False,
                            'properties': {'old': {'type': 'string', 'minLength': 1}, 'new': {'type': 'string'}}}},
        'overrides': {'type': 'object', 'description': 'Map entries by part: `sorts`, `state`, `theory`, '
                      '`actions`, each {name: Lean text}. A part or entry left out takes its default.',
                      'properties': {part: {'type': 'object', 'additionalProperties': {'type': 'string'}}
                                     for part in ('sorts', 'state', 'theory', 'actions')},
                      'additionalProperties': False},
        'coupled_by': {'type': 'array', 'items': {'type': 'string'},
                       'description': 'Clauses from one proved coupling set of the head (chain_add_coupling). '
                                      'The step uses the entire set.'},
        'prover': CHAIN_PROVER_FIELD}, ['name', 'kind']),
    tool('submit_step_proof', 'Replay a pending step with the shared lemmas and tactics in its goal file, '
         'using the original versions and map. The head must still be its source version. Move the head to '
         'the target version when the step closes, or refresh the goal file with the latest errors.', {
        'version': {'type': 'integer', 'minimum': 1, 'description': 'The target version returned by chain_step.'},
        'new_name': {'type': 'string', 'pattern': '^[A-Z][A-Za-z0-9_]*$',
                     'description': 'Optional new name for the step. The same proofs carry over.'}}, ['version']),
    tool('check_step_leaf', 'Run Lean on one pending step leaf with its saved context and shared lemmas. '
         'Saves a closing tactic in the shared goal file and returns its block. Set inspect=true to explore a prefix.', {
        'version': {'type': 'integer', 'minimum': 1, 'description': 'The target version of the pending step.'},
        'leaf': {'type': 'string', 'description': 'The relative leaf name from the goal file.'},
        'proof': {'type': 'string', 'description': 'Tactics after by. Start with chain_prepare for the displayed '
                  'context. Omit to check the saved block, or to see the initial goal in inspect mode.'},
        'inspect': {'type': 'boolean', 'description': 'Inspect the goal after proof, without saving the tactic.'},
        'proofs': {'type': 'string', 'description': 'Optional current goal-file text with added helper lemmas, keeping saved proofs.'}},
         ['version', 'leaf']),
    tool('chain_add_coupling', 'Submit the head version\'s invariant clauses for one coupling set. Automatic '
         'closers prove their inductiveness using the set itself. If any leaves stay open, the set is pending and '
         'the result gives their names and an editable Lean goal file. Complete it and call submit_coupling_proof. '
         'A step may use a proved set through coupled_by.', {
        'name': {'type': 'string', 'pattern': '^[A-Z][A-Za-z0-9_]*$'},
        'clauses': {'type': 'array', 'items': {'type': 'string'}, 'minItems': 1},
        'prover': CHAIN_PROVER_FIELD}, ['name', 'clauses']),
    tool('submit_coupling_proof', 'Replay the head\'s pending coupling set with the helper lemmas and tactics in its '
         'goal file. When every leaf closes, the set is proved. If leaves remain, the goal file is refreshed '
         'with their latest diagnostics and your edits are kept.', {
        'name': {'type': 'string', 'description': 'The pending set whose goal file to submit.'},
        'new_name': {'type': 'string', 'pattern': '^[A-Z][A-Za-z0-9_]*$',
                     'description': 'An unused name for the submitted set. The same proofs carry over.'}}, ['name']),
    tool('check_coupling_leaf', 'Run Lean on one pending coupling leaf with its saved context and shared lemmas. '
         'Saves a closing tactic in the shared goal file and returns its block. Set inspect=true to explore a prefix.', {
        'name': {'type': 'string', 'description': 'The pending set.'},
        'leaf': {'type': 'string', 'description': 'The relative name from the goal file (action/path/clause).'},
        'proof': {'type': 'string', 'description': 'Tactics after by, starting with chain_prepare for the '
                  'displayed context. Omit to check the saved block, or to see the initial goal in inspect mode.'},
        'inspect': {'type': 'boolean', 'description': 'Inspect the goal after proof, without saving the tactic.'},
        'proofs': {'type': 'string', 'description': 'Optional current goal-file text with added helper lemmas, keeping saved proofs.'}},
         ['name', 'leaf']),
    tool('chain_residuals', 'A version\'s residuals, bounded: the counts, how many residuals there are, and '
         'per residual its name, kind (guard, field, witness, erased, …), the closers that tried it, what it '
         'expects, the goal\'s tail and the error (the attached proof or strongest closer); and each '
         'proof status. With `leaf`, returns a digest with the target, selected hypotheses and '
         'solver headlines. Open `residual.file` for the full goal and solver answers. For a pending '
         'step this is the editable goal file used by submit_step_proof.',
         {'version': {'type': 'integer', 'minimum': 1},
          'leaf': {'type': 'string', 'description': 'One residual\'s name, for its digest and full details file.'}}, ['version']),
    tool('chain_undo', 'Make an earlier closed version (or the original, 0) the head again; later versions '
         'stay on disk, unused.', {'version': {'type': 'integer', 'minimum': 0}}, ['version']),
    tool('refute_target', 'Disprove the original safety target, or a named theorem_goal in the direct stage. '
         'Supply Lean tactics proving its negation. Use this for counterexamples requiring unbounded carriers '
         'or a theory falsifying a theorem_goal. Local let and have declarations are allowed. '
         'A kernel-audited refutation ends the run as disproved.',
         {'proof': {'type': 'string', 'description': 'The tactic body following by.'},
          'goal': {'type': 'string', 'description': 'A concrete.theorem_goal name. Omit for safety.'}}, ['proof']),
    tool('chain_ready', 'After a rewrite, first record what happened to the costliest part of the proof in your '
         'notes. This tool hands the head over as layer sketch:chain, starts its clause file from the seeds and '
         'surviving draft, compiles it once, and closes the chain. Continue in this session '
         'with its invariant. The original model (version 0) may be handed over when no step helps: call this '
         'directly then, with no notes. An open head is refused.', {}),
    tool('restore_certificate', 'Ghost refinement pipeline: restore what can be restored of the level before\'s '
         'certificate on this level. Each earlier entry (a goal proven from picked premises, or a hand proof) is '
         'tried again under this level\'s model, through the action map and your map of renamed or split clauses '
         '(`clauses` in mapping.json): solver entries with check_premises, proofs with try_proof. Runs one '
         'incremental check first. An attempt that already failed with the same model, clauses and premises is '
         'not run again, so call it again after editing clauses or the map. Reports what was restored, what '
         'failed and why, and the entries that have no counterpart here.',
         {'level': {'type': 'integer', 'minimum': 1, 'description': 'k of levels/<k>'}}, ['level']),
    tool('certificate', 'Which goals of a layer have an entry, a row of the SMT results table or a hand proof that '
         'proves the goal under the current model and clauses, without running a check: `covered` of `goals` in '
         'all; under `actions`, each action with uncovered goals (actions with the same uncovered goals share one '
         'key, "A, B"; `covered_actions` counts the actions with none): the uncovered goals, `invalidated`, for '
         'each uncovered goal an earlier proof lost, the premises whose text '
         'changed or that moved (the proof\'s premises would come in another order: the layer\'s full check '
         'attempts the goal again), and the goals whose entry did not '
         'prove them again in a full check (`entry_failed`: only a proof made since closes such a goal). '
         '`goals` leaves out the doesNotThrow goals, one per action: they have no entry, and every check runs '
         'them itself; `does_not_throw` counts them, and `check_goals` is the number of goals a check reports. '
         '`replay_rule` explains which entry the gate selects. '
         '`next` says what to do: end the turn when every goal has an entry, else close the uncovered goals. '
         'Attached proofs awaiting credit appear in attached_pending per action. '
         'It needs a check (incremental is enough) on the current model and clauses to know the goals.', {
        'layer': layer_schema()}, ['layer']),
    tool('open_goals', 'List the current certificate\'s uncovered goals, grouped by action or clause. '
         'Goals waiting on a derivation or its sources are summarized under blocked. '
         'limit and offset page through individual goals before blocked summaries. Use next_offset to continue. '
         'total counts all underlying goals. Each individual goal has its latest recorded attempt '
         '(job_id, failure_id, status; its premises once per group, premises_by_group) and the IDs for '
         'export_goal, preferring a job with a current theorem (`export: "latest_attempt"` when they are the latest '
         'attempt\'s; `current: false` marks an attempt on an earlier model or clauses). The clause list is "all" '
         'when the attempt used every clause. regenerate=true means export needs to rebuild '
         'the statement. An attached proof awaiting credit gives the goal status attached_pending. '
         'Run an invariant check on the current model and clauses first.', {
        'layer': layer_schema(),
        'action': {'type': 'string', 'description': 'Filter by action, initializer, or derive.'},
        'clause': {'type': 'string', 'description': 'Filter by target clause.'},
        'group_by': {'type': 'string', 'enum': ['action', 'clause'], 'default': 'action'},
        'premises': {'type': 'boolean', 'default': False,
                     'description': 'Give each goal\'s latest-attempt premises; by default they are given once per '
                                    'group (premises_by_group), or "varies".'},
        'offset': {'type': 'integer', 'minimum': 0, 'default': 0},
        'limit': {'type': 'integer', 'minimum': 1, 'maximum': 50, 'default': 20},
        'expand_blocked': {'type': 'boolean', 'default': False,
                           'description': 'List individual blocked goals with their attempt and export references.'}},
        ['layer']),
    tool('inspect_check', 'Same as inspect_run, by job_id; while the check runs, a decided goal\'s result so far.', {
        'job_id': {'type': 'string'}, 'failure_id': {'type': 'string', 'default': ''}, **PAGE}, ['job_id']),
    tool('read_artifact', 'Read a bounded page of a model, projection, design rationale or saved note in this package.', {
        'name': {'type': 'string'}, **PAGE,
        'find': {'type': 'string', 'minLength': 1,
                 'description': 'Start the page at the first literal match at or after offset.'}}, ['name']),
    tool('raise_model_concern', 'Say that you believe the concrete model is wrong (the property it states does '
         'not hold of it), with your reasons and, if you can, a trace on a finite instance. This call waits for '
         'the outcome. A trace that certifies on the original concrete model (it starts in an initial state, takes '
         'real transitions, keeps the module\'s assumptions and reaches a state violating a `safety` clause) '
         'disproves the target: end your turn. Otherwise an independent judge reviews your reasons with what the '
         'certifier said. For a blocked replay, submit a complete concrete counterexample and explain the exact '
         'replay failure in reasons. If the judge confirms both, the target is disproved. '
         'For a temporal goal, submit trace.states from init through the closing step and trace.lasso '
         'with goal (in concrete.temporal), loop_start (zero-based), assumptions, fairness and violation. '
         'Explain every fairness premise on the loop, the failed formula and any porting defect. '
         f'End your turn when the tool returns disproved. The judge reviews at most {CONCERN_CAP} '
         'concerns per stage.', {
        'reasons': {'type': 'string', 'description': 'Explain why the model is wrong and cite the relevant runs. '
                    'If replay is blocked, give the failing call and diagnostic and explain the tooling blocker. '
                    'Submit the full trace and explain why the instance satisfies the model assumptions and init '
                    'produces the first state. For every step, give the pre-state, action, parameters and picks, '
                    'guard evaluation, resulting post-state, and how the step respects assumptions and constraints. '
                    'For safety, name the violated clause and give its final value. Give a file '
                    'path for a long walkthrough. Fix and retry any replay failure caused by your choices or '
                    'executable setup.'},
        'sorts': {'type': 'string', 'description': 'the trace\'s instance\'s sorts: one braced term `{ sort := T, ... }`, '
                                                  'each `T` any type (`Fin 3`, `OrdList (Fin 3)`); each `Fin n` at '
                                                  'most 64'},
        'theory': {'type': 'string', 'description': 'the trace\'s instance\'s theory, `{ field := value, ... }` or '
                                                    '`{ }`'},
        'trace': {'type': 'object', 'description': '`{"states": [{"index", "fields", "transition"}]}`, each value as a check\'s recorded trace shows it (its `$veil`-tagged records, constructors, sets and maps): state 0\'s transition is `after_init`, each later one the label of the step into it'},
        'encoding': {'type': 'string', 'enum': ['concrete', 'view'], 'default': 'concrete',
                     'description': 'view: a trace a symbolic run_model search found'},
        'choices': {'type': 'string', 'description': 'optional Lean text, as an executable setup: candidate '
                    'instances (`MultiExtractor.PartialCandidates`, each with its proof) giving the values the '
                    'trace picks where the model has a pick Veil cannot enumerate, and `Decidable` instances the '
                    'replay needs. Instances and definitions only'},
        'runs': {'type': 'array', 'items': {'type': 'string'}, 'description': 'run ids the concern relies on'}},
        ['reasons']),
    tool('report_tool_problem', 'Report a reproducible defect in InVeil, Veil or the checker that blocks your '
         'progress, with evidence. A hard goal, a solver `unknown` or a slow check is not a tool problem. The '
         'report is recorded for the operator and the run ends there, not established: once it is recorded, end '
         'your turn. Your session is kept and continues after a fix.', {
        'broken': {'type': 'string', 'description': 'the tool or command, what it did, and what it should have '
                                                    'done'},
        'reproduction': {'type': 'string', 'description': 'the smallest way to see it again: files and commands, '
                                                          'or job and run ids'},
        'blocks': {'type': 'string', 'description': 'what you cannot do until it is fixed'},
        'runs': {'type': 'array', 'items': {'type': 'string'}, 'description': 'job or run ids the report cites'}},
        ['broken', 'reproduction', 'blocks']),
    tool('certify_trace', 'Check a trace on the concrete model on a finite instance: certified if it starts in an '
         'initial state, takes real transitions, keeps the module\'s assumptions and reaches a state violating a '
         '`safety` clause; otherwise the reason it is not. A check only: raise_model_concern with a certified '
         'trace disproves the target.', {
        'sorts': {'type': 'string', 'description': 'one braced term `{ sort := T, ... }`, each `T` any type '
                                                  '(`Fin 3`, `OrdList (Fin 3)`); each `Fin n` at most 64'},
        'theory': {'type': 'string', 'description': '`{ field := value, ... }` or `{ }`'},
        'trace': {'type': 'object', 'description': '`{"states": [{"index", "fields", "transition"}]}`, each value as a check\'s recorded trace shows it (its `$veil`-tagged records, constructors, sets and maps): state 0\'s transition is `after_init`, each later one the label of the step into it'},
        'encoding': {'type': 'string', 'enum': ['concrete', 'view'], 'default': 'concrete'},
        'choices': {'type': 'string', 'description': 'optional Lean text, as an executable setup: candidate '
                    'instances (`MultiExtractor.PartialCandidates`, each with its proof) giving the values the '
                    'trace picks where the model has a pick Veil cannot enumerate, and `Decidable` instances the '
                    'replay needs. Instances and definitions only'}},
        ['sorts', 'theory', 'trace']),
    tool('realise_abstract_trace', 'Realise an abstract model\'s trace (given, or the one of a recorded check '
         'by run_id) in the verdict refinement check\'s concrete instance through the refinement map, and certify '
         'each realisation on the concrete model: certified, or the reason none is.', {
        'run_id': {'type': 'string', 'default': ''}, 'trace': {'type': 'object'}}),
    tool('check_theorem_goal', 'Check a tactic body against the theorem_goal statement under the model assumptions. '
         'In the proof file a body may also be {"file": "<path>"}, a .lean file of yours in the package.',
         _PROOF_REPLAY_ARGS),
    tool('check_refinement_goal', 'Check refinement-proofs.json against the declared forward simulation '
         'on reachable states. Start with intro hInv to access the baseline invariants. In a mixed package '
         'the same file holds the temporal proof bodies. A body may also be {"file": "<path>"}, a .lean file '
         'of yours in the package.', _PROOF_REPLAY_ARGS),
    tool('check_temporal', 'Check temporal bodies in the JSON proof file named in the stage prompt '
         'using the baseline clauses and lemma library. A goal\'s value is its body, or {"file": "<path>"}, a '
         '.lean file of yours in the package whose text is checked exactly as that body inline: use a file for '
         'a long body. See the temporal skill for proof diagnostics.',
         _PROOF_REPLAY_ARGS),
    tool('run_model', 'Run a Veil model file in this workspace with executable support and a data-only instance cfg. '
         'Searches check the model\'s declared safety properties. A violation reports the named clauses when '
         'available. Guided results report safety violations on returned witnesses and prefixes. Use replay to check '
         'a trace on those same inputs. Use certify_trace on the recorded benchmark model before reporting a '
         'disproof.', {
        'model': {'type': 'string', 'description': 'Required package-relative Lean model file'},
        'support': {'type': 'string', 'description': 'Optional package-relative agent-authored Lean support file'},
        'invariants': {'type': 'string', 'description': 'Optional package-relative Lean clause file, loaded before '
                                                        '#gen_spec. Accepts invariant and derive declarations.'},
        'mode': {'type': 'string', 'enum': ['bfs', 'walk', 'guided', 'bmc', 'replay'], 'default': 'bfs'},
        'cfg': {'anyOf': [{'type': 'object'}, {'type': 'string'}],
                'description': 'Instance data or a package-relative TOML configuration file'},
        'pattern': _GUIDED_PATTERN,
        'minutes': {'type': 'number', 'exclusiveMinimum': 0, 'maximum': model_run.MODEL_SEARCH_MAX_MINUTES,
                    'default': 5, 'description': 'Search budget. Default 5 minutes (1 in the ghost pipeline\'s model stage). '
                    'BFS, walk and BMC allow up to 45 minutes, guided and replay up to 30.'},
        'seed': {'type': 'integer', 'default': 1},
        'max_depth': {'type': 'integer', 'minimum': 1, 'description': 'Depth bound, for bfs and bmc only '
                      '(bmc default 50)'},
        'trace': {'type': 'object', 'description': 'Trace to check in replay mode'},
        'encoding': {'type': 'string', 'enum': ['concrete', 'view'], 'default': 'concrete'},
    }, ['model']),
    tool('save_note', 'Save inference context: modeling rationale, tried candidates, remaining CTIs. Does not alter models or proof results.', {
        'name': {'type': 'string'}, 'text': {'type': 'string'}}, ['name', 'text']),
]
TOOL_NAMES = [t['name'] for t in TOOLS]
#: What each role may call. The judge reviews records and starts no check (a
#: probe is an unrecorded estimate, for choosing a criterion); this
#: keeps it reviewing, and is not a security boundary. The reporter is the
#: report session after a pipeline run (`inveil.report_session`): it
#: reads records only, so that it changes nothing the run measured: no check,
#: search, proof attempt, attach or note (`certificate` is left out too: it
#: applies pending attaches).
ROLE_TOOLS = {
    'author': tuple(TOOL_NAMES),
    'judge': ('workspace', 'runs', 'inspect_run', 'evidence_summary', 'read_artifact', 'probe', 'replay_trace',
              'certify_trace', 'realise_abstract_trace', 'run_model'),
    'reporter': ('workspace', 'runs', 'inspect_run', 'inspect_check', 'evidence_summary', 'read_artifact',
                 'smt_results'),
    'chain-prover': ('read_artifact', *(tool for check, submit, _, _ in CHAIN_PROVER_TOOLS.values()
                                       for tool in (check, submit))),
    'driver': tuple(TOOL_NAMES),
}


#: The most counterexamples to induction one invariants record contributes.
CTIS_PER_RECORD = 4
_SAFETY = re.compile(r"^\s*safety\s*\[\s*([^\]\s]+)\s*\]", re.MULTILINE)


def safety_clauses(captured: dict[str, bytes | None]) -> set[str]:
    """The `safety` clauses of the concrete model among the ``captured`` inputs."""

    try:
        manifest = json.loads(captured.get('inference.json') or b'{}')
        model = (captured.get(manifest['concrete']['model']) or b'').decode()
    except (ValueError, KeyError, TypeError, UnicodeError):
        return set()
    return set(_SAFETY.findall(model))


def role_tools(role: str, stage: str | None = None) -> dict[str, dict]:
    if role not in ROLES:
        raise ValueError('role must be ' + ', '.join(ROLES))
    retired = {'check_proof', 'diagnose_refinement', 'probe', 'replay_trace', 'realise_abstract_trace',
               'request_abstraction_revision'}
    listed = {t['name']: t for t in TOOLS if t['name'] in ROLE_TOOLS[role] and t['name'] not in retired}
    if selection_off():
        listed.pop('check_premises', None)
        if 'chain_step' in listed:
            schema = listed['chain_step']
            description = schema['description'].split('Before the first step,')[0]
            listed['chain_step'] = {**schema, 'description': description + 'Before the first step, write at least '
                                    'three supporting clauses in the target draft. A step can take minutes.'}
        if 'restore_certificate' in listed:
            listed['restore_certificate'] = {**listed['restore_certificate'], 'description':
                'Check the current level incrementally and retry earlier hand proofs under its model. '
                'Use the action and clause maps to identify counterparts. Report outcomes in carry.json.'}
        if 'open_goals' in listed:
            schema = listed['open_goals']
            inputs = schema['inputSchema']
            properties = {k: v for k, v in inputs['properties'].items() if k != 'premises'}
            listed['open_goals'] = {**schema, 'inputSchema': {**inputs, 'properties': properties},
                                    'description': schema['description'].replace(
                                        '; its premises once per group, premises_by_group', '')}
    if role != 'driver' and stage is not None:
        if stage not in STAGE_TOOLS:
            raise ValueError(f'unknown checker stage {stage!r}')
        # The reporter reads what the stage's author could, no more.
        allowed = STAGE_TOOLS[stage].get('author' if role == 'reporter' else role, ())
        listed = {name: schema for name, schema in listed.items() if name in allowed}
    if role == 'chain-prover':
        for name in tuple(listed):
            if name == 'read_artifact':
                continue
            schema = json.loads(json.dumps(listed[name]))
            props, required = schema['inputSchema']['properties'], schema['inputSchema']['required']
            props.pop('new_name', None)
            props['request_id'] = {'type': 'string', 'description': 'The ID in your proof assignment.'}
            props['proofs'] = {'type': 'string', 'description': 'The Lean goal file text with your lemmas and tactics. '
                                                             'Omit to use the saved goal file.'}
            required.append('request_id')
            listed[name] = schema
    if role == 'driver':
        listed['watch_chain_prover'] = tool('watch_chain_prover', 'Register the driver for delegated chain proofs.',
                                           {'enabled': {'type': 'boolean'}}, ['enabled'])
        listed['take_chain_prover'] = tool('take_chain_prover', 'Claim the current delegated chain proof.', {})
        listed['chain_prover_active'] = tool('chain_prover_active', 'Check whether a prover assignment is still active.',
                                            {'request_id': {'type': 'string'}}, ['request_id'])
        listed['finish_chain_prover'] = tool('finish_chain_prover', 'Report that the delegated prover turn ended.',
                                             {'request_id': {'type': 'string'}, 'reason': {'type': 'string'}},
                                             ['request_id', 'reason'])
        listed['ghost_status'] = tool('ghost_status', 'Read the current ghost review and proof delivery.', {})
        listed['temporal_status'] = tool('temporal_status', "Read the driver's current temporal replay result.", {})
        listed['set_stage'] = tool('set_stage', 'Set the trusted active stage budget policy.',
                                   {'stage': {'type': 'string'}}, ['stage'])
        check = json.loads(json.dumps(listed['check']))
        check['inputSchema']['properties']['max_seconds'] = {
            'type': 'number', 'exclusiveMinimum': 0,
            'description': 'Limit the solver time of this job.'}
        check['inputSchema']['properties']['gate'] = {
            'type': 'boolean', 'description': 'Pipeline gate rerun using the explicit job budget.'}
        check['inputSchema']['properties']['wall_seconds'] = {
            'type': 'number', 'exclusiveMinimum': 0,
            'description': 'Optional hard wall limit including compilation, for bounded review experiments.'}
        listed['check'] = check
        listed['revision_review'] = tool(
            'revision_review', 'The driver watches for the current model concern and its certification, and '
            'for a ghost submission to have judged: the one under review comes back with its evidence, on each '
            'call until its verdict is given.', {
                'stage': {'type': 'string'}, 'judge': {'type': 'boolean', 'default': True},
                'ghost': {'type': 'boolean', 'default': False, 'description': 'Review ghost submissions too.'}},
            ['stage'])
        listed['decide_revision_request'] = tool(
            'decide_revision_request', 'The judge\'s verdict on the ghost submission under review, which its '
            'agent\'s call returns.', {
                'request_id': {'type': 'string'}, 'accept': {'type': 'boolean'}, 'reasons': {'type': 'string'},
                'counted': {'type': 'boolean', 'default': True,
                            'description': 'false: the judge gave no verdict'}},
            ['request_id', 'accept', 'reasons'])
        listed['safety_premises'] = tool(
            'safety_premises', 'Read the replay selections for the final safety proof.',
            {'layer': {'type': 'string', 'enum': ['baseline', 'ghost']}}, ['layer'])
        listed['chain_certificate'] = tool(
            'chain_certificate', "The refinement chain gate's certificate: the head version compiled with its "
            'clauses, hand proofs and VC theorems, as the next version.',
            {'timeout': {'type': 'integer', 'minimum': 1, 'default': 3600}})
        listed['chain_handoff'] = tool(
            'chain_handoff', "Hand the refinement chain's closed head over to the proof phase. Register and compile "
            'the head once as layer sketch:chain, and close the chain.', {})
        listed['certification_status'] = tool('certification_status', 'A disproof the agents\' model concerns '
                                              'certified.', {})
        listed['proof_attempts'] = tool('proof_attempts', 'How many hand-proof attempts this '
                                        'service has started, closed or not.', {})
        listed['sketch_started'] = tool(
            'sketch_started', 'Track a background Sketcher started by the author.',
            {'task_id': {'type': 'string'}, 'execution_id': {'type': 'string'}}, ['task_id'])
        listed['background_done'] = tool(
            'background_done', 'A background task of the author finished: the author\'s review wait (running '
            'or next) returns at once with it. A repeated completion of the same execution is dropped.', {
                'task_id': {'type': 'string'}, 'tool_use_id': {'type': 'string'},
                'execution_id': {'type': 'string'}, 'notification_id': {'type': 'string'},
                'status': {'type': 'string', 'enum': ['completed', 'failed', 'stopped']},
                'summary': {'type': 'string'}, 'output_file': {'type': 'string'}}, ['task_id', 'status'])
        listed['background_delivered'] = tool(
            'background_delivered', 'The author\'s CLI gave it these finished background tasks itself: they no '
            'longer end a review wait.', {'tasks': {'type': 'array', 'items': {'type': 'object',
                'properties': {'task_id': {'type': 'string'}, 'execution_id': {'type': 'string'},
                               'notification_id': {'type': 'string'}},
                'required': ['task_id']}}}, ['tasks'])
        listed['decide_model_concern'] = tool(
            'decide_model_concern', 'The judge\'s verdict on the model concern under review, which its agent\'s '
            'call returns: plausible (asked for a trace) or declined; with a trace the judge found, certified as an '
            'agent\'s is, a disproof if it certifies. A confirmed replay blocker can disprove a submitted trace.', {
                'concern_id': {'type': 'string'}, 'plausible': {'type': 'boolean'}, 'reasons': {'type': 'string'},
                'counted': {'type': 'boolean', 'default': True,
                            'description': 'false: the judge gave no verdict; counted against its own cap'},
                'replay_blocker': {'type': 'string',
                                   'description': 'the tooling failure that blocked a credible submitted trace'},
                'trace': {'type': 'object', 'description': 'a trace the judge found, certified as an agent\'s is'},
                'sorts': {'type': 'string'}, 'theory': {'type': 'string'},
                'encoding': {'type': 'string', 'enum': ['concrete', 'view'], 'default': 'concrete'}},
            ['concern_id', 'plausible', 'reasons'])
    return listed


def tools_for(role: str = 'author', stage: str | None = None, *, sketch_wait: bool = False,
              with_ghost: bool = False) -> list[dict]:
    tools = role_tools(role, stage)
    if not sketch_wait or role != 'author':
        tools.pop('wait_for_sketches', None)
    # The direct stage's ghost delivery only when the run allows it (`--enable-with-ghost`); the ghost
    # pipeline's migration stage always delivers that way.
    if stage == 'direct' and not with_ghost:
        tools.pop('submit_ghost_protocol', None)
    return list(tools.values())


def emit(value: dict) -> None:
    print(json.dumps(value, ensure_ascii=False), flush=True)


async def serve(package: Path, socket: Path | None = None, role: str = 'author', stage: str | None = None,
                *, sketch_wait: bool = False, with_ghost: bool = False) -> None:
    package = package.resolve()
    tools = tools_for(role, stage, sketch_wait=sketch_wait, with_ghost=with_ghost)
    service = None
    connection = None
    # The daemon's own environment is the driver's; the stage's limits come from the agent's.
    budget_env = {name: os.environ[name] for name in BUDGET_ENV if name in os.environ}
    if stage is not None:
        budget_env[STAGE_ENV] = stage
    # From the driver's arguments only, never the agent's environment.
    budget_env.pop(ghost_protocol.WITH_GHOST_ENV, None)
    if with_ghost:
        budget_env[ghost_protocol.WITH_GHOST_ENV] = '1'
    if socket is None:
        service = CheckerService(package)
    else:
        from inveil.checker_daemon import Connection

        connection = Connection(socket)
    tasks: dict[object, asyncio.Task] = {}

    async def invoke(name: str, args: dict) -> dict:
        if name not in {t['name'] for t in tools}:
            raise ValueError(f'{name} is not a tool of the {role} role in stage {stage}')
        if connection is not None:
            return await connection.call(package, role, name, args, env=budget_env)
        assert service is not None
        return await service.call(name, args, role=role, env=budget_env)

    async def handle(message: dict) -> None:
        request_id = message.get('id')
        method = message.get('method')
        params = message.get('params') or {}
        try:
            if method == 'initialize':
                result = {'protocolVersion': params.get('protocolVersion', '2024-11-05'),
                          'capabilities': {'tools': {}},
                          'serverInfo': {'name': 'veil_checker', 'version': '0.1.0'}}
            elif method == 'ping':
                result = {}
            elif method == 'tools/list':
                result = {'tools': tools}
            elif method == 'tools/call':
                name, args = params.get('name'), params.get('arguments') or {}
                if name == 'check':
                    args.setdefault('review_after', MIN_REVIEW_SECONDS)
                content = await invoke(str(name), args)
                if isinstance(content, dict):
                    # The wall clock, for an agent with no shell (a prover keeps to its reporting time by it).
                    content = {**content, 'now': datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')}
                result = {'content': [{'type': 'text', 'text': json.dumps(content, ensure_ascii=False)}],
                          'isError': content.get('state') in ('error', 'cancelled', 'snapshot_modified')}
            else:
                emit({'jsonrpc': '2.0', 'id': request_id, 'error': {'code': -32601, 'message': 'method not found'}})
                return
            emit({'jsonrpc': '2.0', 'id': request_id, 'result': result})
        except asyncio.CancelledError:
            emit({'jsonrpc': '2.0', 'id': request_id, 'error': {'code': -32800, 'message': 'cancelled'}})
        except Exception as exc:
            emit({'jsonrpc': '2.0', 'id': request_id, 'result': {
                'content': [{'type': 'text', 'text': str(exc)}], 'isError': True}})

    loop = asyncio.get_running_loop()
    reader = asyncio.StreamReader(limit=8 * 1024 * 1024)
    transport, _ = await loop.connect_read_pipe(lambda: asyncio.StreamReaderProtocol(reader), sys.stdin)
    current = asyncio.current_task()
    assert current is not None
    for sig in (signal.SIGTERM, signal.SIGINT):
        loop.add_signal_handler(sig, current.cancel)
    try:
        while line := await reader.readline():
            try:
                message = json.loads(line)
            except json.JSONDecodeError:
                emit({'jsonrpc': '2.0', 'id': None, 'error': {'code': -32700, 'message': 'invalid JSON'}})
                continue
            if message.get('method') == 'notifications/cancelled':
                task = tasks.get((message.get('params') or {}).get('requestId'))
                if task:
                    task.cancel()
            elif 'id' in message:
                request_id = message['id']
                task = asyncio.create_task(handle(message))
                tasks[request_id] = task

                def discard_task(done: asyncio.Task, key: object = request_id) -> None:
                    if tasks.get(key) is done:
                        tasks.pop(key, None)

                task.add_done_callback(discard_task)
    finally:
        transport.close()
        remaining = list(tasks.values())
        for task in remaining:
            task.cancel()
        await asyncio.gather(*remaining, return_exceptions=True)
        if service is not None:
            await service.close()
        if connection is not None:
            # Closing the connection makes the daemon cancel the jobs it started.
            await connection.close()


def server_args(package: Path, *, socket: Path | None = None, role: str = 'author',
                stage: str | None = None, sketch_wait: bool = False, with_ghost: bool = False) -> list[str]:
    if role not in ROLES:
        raise ValueError('role must be ' + ', '.join(ROLES))
    args = ['-I', str(Path(__file__).resolve()), '--package', str(package.resolve())]
    if socket is not None:
        args += ['--socket', str(socket), '--role', role]
    elif role != 'author':
        args += ['--role', role]
    if stage is not None:
        if stage not in STAGE_TOOLS:
            raise ValueError(f'unknown checker stage {stage!r}')
        args += ['--stage', stage]
    if sketch_wait:
        args.append('--sketch-wait')
    if with_ghost:
        args.append('--with-ghost')
    return args


def codex_settings(package: Path, *, socket: Path | None = None, role: str = 'author',
                   stage: str | None = None, with_ghost: bool = False) -> list[str]:
    """``codex -c`` overrides that connect this server, bound to one package."""
    config = {'command': sys.executable, 'args': server_args(package, socket=socket, role=role, stage=stage,
                                                            with_ghost=with_ghost),
              'tool_timeout_sec': TOOL_TIMEOUT_SECONDS, 'startup_timeout_sec': 20, 'required': True,
              'env_vars': ['PATH', CHECK_MINUTES_ENV, INVARIANT_MINUTES_ENV, COMPILE_MINUTES_ENV, STAGE_RUN_ENV,
                           SELECTION_OFF_ENV, FRAMING_OFF_ENV],
              'enabled': True}
    return ['mcp_servers.veil_checker.' + name + '=' + json.dumps(value) for name, value in config.items()]


def claude_mcp_config(package: Path, *, socket: Path | None = None, role: str = 'author',
                      stage: str | None = None, sketch_wait: bool = False, with_ghost: bool = False) -> str:
    """``claude --mcp-config`` JSON that connects this server, bound to one package.

    The server inherits the agent's environment (PATH and the refinement budget
    variables). ``timeout`` is in milliseconds; it also keeps Claude Code from
    abandoning a call that is silent while a check runs. ``alwaysLoad`` preloads
    this required server's schemas rather than spending a ToolSearch turn.
    """
    server = {'type': 'stdio', 'command': sys.executable, 'args': server_args(package, socket=socket, role=role, stage=stage,
                                                            sketch_wait=sketch_wait, with_ghost=with_ghost),
              'timeout': TOOL_TIMEOUT_SECONDS * 1000, 'alwaysLoad': True}
    return json.dumps({'mcpServers': {'veil_checker': server}})


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    parser.add_argument('--socket', type=Path, help="forward every call to the driver's checker daemon")
    parser.add_argument('--role', choices=ROLES, default='author')
    parser.add_argument('--stage', choices=STAGE_TOOLS)
    parser.add_argument('--sketch-wait', action='store_true')
    parser.add_argument('--with-ghost', action='store_true')
    parser.add_argument('--print-config', action='store_true')
    args = parser.parse_args()
    if args.print_config:
        print('\n'.join(codex_settings(args.package, socket=args.socket, role=args.role, stage=args.stage)))
    else:
        try:
            asyncio.run(serve(args.package, args.socket, args.role, args.stage, sketch_wait=args.sketch_wait,
                              with_ghost=args.with_ghost))
        except asyncio.CancelledError:
            pass


if __name__ == '__main__':
    main()
