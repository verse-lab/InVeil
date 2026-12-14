"""The `chain-build` stage's tools, over `inveil.chain.Store`.

The chain lives in the package's `chain/` directory. The agent edits the working copy
`chain/work/Model.lean` and calls a step tool; the tool snapshots the working copy as the next
version, runs the step and returns its report. These functions are what the checker service's
handlers call; each returns a JSON-ready dict.
"""
from __future__ import annotations

import json
import re
import tempfile
import uuid
from bisect import bisect_right
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass, replace
from difflib import unified_diff
from pathlib import Path
from textwrap import dedent, indent
from threading import Lock
from typing import TYPE_CHECKING, Any, TypeVar

from inveil import chain, goal_text, safe_io
from inveil import problem as problem_record

WORK = Path('chain') / 'work' / 'Model.lean'
COUPLING_WORK = WORK.parent / 'couplings'
#: The store: versions, step files, their builds, the state, the gate's file. Written by the checker
#: service's tools and the driver only: the chain stages' agents may not write it (`stages.chain`,
#: the sandbox's denyWrite).
STORE = Path('chain') / 'store'
RESIDUAL_WORK = WORK.parent / 'residuals'
LEAF_CHECK_SECONDS = 60

if TYPE_CHECKING:
    from .proof_beam import BeamAttempts


def store(package: Path, runner: chain.Runner | None = None) -> chain.Store:
    root = package / STORE
    return chain.Store(root, base_name(package), runner or chain.LeanRunner(root))


#: Veil's unfolding simp sets that models steer with `attribute [local …] names` (the target's own hints,
#: which step 0 carries into every version; an agent's ghost definitions need them too).
VEIL_SIMP_SETS = ('nextSimp', 'smtSimp', 'ghostRelSimp')
_ATTRIBUTE_LINE = re.compile(r'^[ \t]*attribute[ \t]*\[([^\]]*)\]')


def _admitted_attributes(text: str, original: str) -> str:
    """``text`` with the `attribute` lines a chain version may hold blanked (line count kept): each part
    of its brackets a Veil simp set (`VEIL_SIMP_SETS`), `local`, `scoped` or plain, on any names: they
    steer simp only, and every proof is kernel-checked; or a line verbatim in version 0
    (``original``), the target's own."""
    kept = {line.strip() for line in original.splitlines()}
    out = []
    for line in text.splitlines(keepends=True):
        m = _ATTRIBUTE_LINE.match(line)
        if m is not None:
            parts = [p.split() for p in m.group(1).split(',')]
            local_sets = all(p and p[-1] in VEIL_SIMP_SETS and all(w in ('local', 'scoped') for w in p[:-1])
                             and len(p) <= 2 for p in parts)
            if local_sets or line.strip() in kept:
                line = ' ' * len(line.rstrip('\n')) + ('\n' if line.endswith('\n') else '')
        out.append(line)
    return ''.join(out)


def policy_problems(text: str, source: str, shared: str | None = None, original: str = '', *,
                    prelude: str | None = None, original_module: str | None = None,
                    audit_gaps: bool = False) -> list[str]:
    """What a version the agent wrote may not hold (`lean_policy.agent_model`, as for every agent-written
    model): an import outside the allowed roots and the store's support modules, a
    forbidden command (`#eval`, `run_cmd`, IO, an option that changes trust, an axiom, …), a `trusted`
    clause. Versions may keep trusted clauses and `attribute` and safe `set_option` lines verbatim
    from version 0 (``original``) and use Veil simp-set hints (`_admitted_attributes`).
    Use ``audit_gaps`` for versions that pass through the store's axiom audit."""
    from inveil.lean_policy import forbidden, imports_only, no_trusted

    screened = _admitted_attributes(text, original)
    if original_module is not None:
        # The store generates these exports after checking the unmodified working copy. Only
        # stored versions may export identifier lists from the driver-owned original module.
        ident = r"[A-Za-z_][\w']*"
        alias = re.compile(rf'export {re.escape(original_module)}(?:\.{ident})? \({ident}(?: {ident})*\)\n?')
        screened = ''.join('\n' if alias.fullmatch(line) else line for line in screened.splitlines(keepends=True))
    modules = tuple(name for name in (prelude, shared, original_module) if name is not None)
    return [*imports_only(text, source, modules=modules), *forbidden(screened, source, original=original, audit_gaps=audit_gaps),
            *no_trusted(text, source, original=original)]


def working_problems(st: chain.Store, text: str) -> list[str]:
    """Check the working copy as the store will compile it, including its fixed prelude."""
    state = st.state()
    try:
        source = st.version_source(text, state=state)
    except chain.ChainError as exc:
        return [str(exc)]
    return policy_problems(source, str(WORK), state.get('shared'), version0_text(st.root),
                           prelude=state.get('prelude'), audit_gaps=True)


def version0_source(state: object) -> Path | None:
    """The store-relative path of version 0 as recorded in the store's state."""
    try:
        module = state['versions'][0]['module'] if isinstance(state, dict) else None
    except (KeyError, IndexError, TypeError):
        return None
    if not isinstance(module, str) or not module or Path(module).name != module:
        return None
    return Path('v0') / f'{module}.lean'


def version0_text(root: Path) -> str:
    """Version 0's source in the chain store at ``root``; empty before it is made."""
    try:
        source = version0_source(json.loads(safe_io.read_text(root, Path('state.json'))))
        return safe_io.read_text(root, source) if source else ''
    except (OSError, ValueError):
        return ''


def step0(package: Path, runner: chain.Runner | None = None) -> dict[str, Any]:
    """Build a legacy step 0 (`inveil.chain_step0`): version 0's enums moved to a shared module, by a
    proved step to version 0′, which the working copy then starts from. Not made (`made` false) when
    version 0 has no enum or step 0 was made already. On a model with enums, a step 0 that cannot be
    planned, fails or leaves residuals is a tool problem (`failed`, with its report): it is a renaming,
    and the chain does not route around it."""
    from inveil import chain_step0

    st = store(package, runner)
    state = st.state()
    if len(state['versions']) != 1 or state.get('shared'):
        return {'made': False, 'reason': 'not at version 0'}
    try:
        planned = chain_step0.plan(model_path(package).read_text(), st.base)
    except chain_step0.Unsupported as exc:
        return {'made': False, 'failed': True, 'reason': f'step 0 cannot be planned: {exc}'}
    if planned is None:
        return {'made': False, 'reason': 'no enum'}
    st.add_shared(planned.shared, chain_step0.shared_module(planned.shared, planned.enums, planned.structs,
                                                         planned.sequences))
    maps = planned.overrides
    try:
        record = st.step('Step0Share', 'rename_enums', planned.model, attachments=planned.helpers, namespaced=False,
                         sorts=maps.get('sorts'), state=maps.get('state'), theory=maps.get('theory'),
                         actions=maps.get('actions'))
    except chain.ChainError as exc:
        return {'made': False, 'failed': True, 'reason': f'step 0 failed: {exc}'[:4000]}
    if not record.closed:
        errors = [r['proof_error'] for r in record.residuals if r['name'].endswith('/error')]
        reason = (f'step 0\'s step does not elaborate: {errors[0]}' if errors
                  else 'step 0 left residuals' if record.counts else 'step 0\'s step printed no obligation')
        return {'made': False, 'failed': True, 'reason': reason[:4000], 'record': record.to_json()}
    (package / WORK).write_text(planned.model)
    return {'made': True, 'shared': planned.shared, 'enums': [e.name for e in planned.enums]}


def model_path(package: Path) -> Path:
    """The original model (the manifest's `concrete.model`)."""
    return package / problem_record.model_name(json.loads((package / 'inference.json').read_text()))


def base_name(package: Path) -> str:
    """The original model's module name (the versions are `<it>_v<k>`)."""
    model = model_path(package)
    return model_base_name(model.read_text())


def model_base_name(text: str) -> str:
    _, body = chain.split_prelude(text)
    found = re.match(r'veil module (\S+)', body)
    if found is None:
        raise chain.ChainError('original model has no `veil module`')
    return found.group(1)


def start(package: Path, runner: chain.Runner | None = None) -> dict[str, Any]:
    """Version 0 from the original model, and the working copy from it (once)."""
    st = store(package, runner)
    if st.state()['versions']:
        return status(package, runner)
    text = model_path(package).read_text()
    st.snapshot(text)
    work = package / WORK
    work.parent.mkdir(parents=True, exist_ok=True)
    work.write_text(text)
    return status(package, runner)


def status(package: Path, runner: chain.Runner | None = None) -> dict[str, Any]:
    st = store(package, runner)
    state = st.state()
    sets = st.coupling_sets(state)
    couplings = state.get('couplings', {})
    for cs in sets:
        version = str(cs.version)
        couplings[version] = sorted(set(couplings.get(version, [])).union(cs.clauses))
    pending = [c for c in state.get('pending_couplings', []) if not c.get('superseded')]
    superseded = [c for c in state.get('pending_couplings', []) if c.get('superseded')]
    budget = RESIDUAL_REPLY_CHARS // max(1, len(pending))
    return {'head': state['head'], 'ready': state.get('ready'), 'working_copy': str(package / WORK),
            'versions': [{**{k: v for k, v in version.items()
                             if k in ('version', 'step', 'kind', 'from', 'closed', 'coupling')},
                          **({'goal_file': str(package / _step_goal(version['version']))}
                             if version.get('pending_proof') else {})}
                         for version in state['versions']],
            'couplings': couplings, 'coupling_sets': [cs.to_json() for cs in sets],
            'pending_couplings': [_coupling_reply(package, c, proved=False, budget=budget) for c in pending],
            **({'superseded_couplings': [
                {'name': c['name'], 'version': c['version'], 'clauses': c['clauses'],
                 'note': f'version {c["version"]} is no longer the head: this batch cannot be proved or used. '
                         'Add its clauses again on the head with chain_add_coupling.'} for c in superseded]}
               if superseded else {})}


def _short(r: dict[str, Any]) -> dict[str, Any]:
    """A residual in a step's answer: what it expects, the solvers' answer (cut), and the attached
    proof's error when one was given for it."""
    answers = chain.closer_lines(r)
    solver = '\n'.join(_clip(line, 180 if i == 0 else 100) for i, line in enumerate(answers))
    out = {'name': _clip(r['name'], 200), 'expectation': _clip(r['expectation'], 240),
           'solver': _clip(solver, 600)}
    if dropped := r.get('premises_dropped'):
        out['premises_dropped'] = dropped
    if r.get('proof_error'):
        out['proof_error'] = _clip(r['proof_error'], 300)
    return out


#: The parts of a step's map the agent may override (`chain.default_map`).
MAP_PARTS = ('sorts', 'state', 'theory', 'actions')


def _step_reply(record: dict[str, Any]) -> dict[str, Any]:
    out = {key: value for key, value in record.items() if key not in ('timings', 'proof_plan', 'attempts', 'attached', 'residuals')}
    overrides = {}
    defaults = {}
    for part in MAP_PARTS:
        entries = record['map'].get(part, [])
        given = {entry['key']: entry['value'] for entry in entries if not entry['default']}
        if given:
            overrides[part] = given
        defaults[part] = len(entries) - len(given)
    out['map'] = {'overrides': overrides, 'defaults': defaults}
    out['record_file'] = str(STORE / f'v{record["version"]}' / 'record.json')
    out['residual_count'] = len(record['residuals'])
    _reply_feedback(out, record['residuals'], record['attached'], RESIDUAL_REPLY_CHARS)
    return out


def _step_file_reply(record: chain.StepRecord, path: Path) -> dict[str, str]:
    if record.needs_instance_edit:
        return {'diagnostic_file': str(path),
                'next': 'Check the model and its instantiation map, then retry the step. '
                        'Use modify_action for an intentional behavior change.'}
    return {'goal_file': str(path)}


def _step_goal(version: int) -> Path:
    return RESIDUAL_WORK / f'v{version}.lean'


def _step_name(name: str) -> str:
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name):
        raise chain.ChainError(f'not a step identifier: {name!r}')
    return name


def step(package: Path, name: str, kind: str, *, overrides: dict[str, dict[str, str]] | None = None,
         coupled_by: list[str] | None = None, edits: list[dict[str, str]] | None = None,
         runner: chain.Runner | None = None) -> dict[str, Any]:
    """Snapshot the working copy and export a goal file if the step leaves open goals."""
    from inveil.lean_policy import forbidden, no_trusted

    st = store(package, runner)
    text = safe_io.read_text(package, WORK)
    if edits is not None and not isinstance(edits, list):
        raise chain.ChainError('edits must be an ordered list of working-copy replacements')
    for index, edit in enumerate(edits or (), 1):
        if (not isinstance(edit, dict) or set(edit) != {'old', 'new'} or not isinstance(edit['new'], str)
                or not isinstance(edit['old'], str) or not edit['old']):
            raise chain.ChainError('each working-copy edit needs nonempty old text and a new string')
        old = edit['old']
        matches = text.count(old)
        if matches != 1:
            raise chain.ChainError(f'edit {index} matched {matches} times; old text must match exactly once. '
                                   'No edits were applied.')
        text = text.replace(old, edit['new'], 1)
    refused = working_problems(st, text)
    if refused:
        raise chain.ChainError('the working copy holds what a version may not: ' + '; '.join(refused))
    maps = dict(overrides or {})
    unknown = sorted(set(maps) - set(MAP_PARTS))
    if unknown:
        raise chain.ChainError(f'a step\'s map has the parts {", ".join(MAP_PARTS)}, not {", ".join(unknown)}')
    for part, entries in maps.items():
        for key, value in entries.items():
            source = f'overrides.{part}.{key}'
            problems = forbidden(value, source) + no_trusted(value, source)
            if problems:
                raise chain.ChainError('The map override was refused.\n' + '\n'.join(problems))
    name = _step_name(name)
    if edits:
        safe_io.write_text(package, WORK, text)
    record = st.step(name, kind, text, coupled_by=coupled_by or (), export_goals=True,
                     sorts=maps.get('sorts'), state=maps.get('state'), theory=maps.get('theory'),
                     actions=maps.get('actions'))
    result = _step_reply(record.to_json())
    if not record.closed:
        path = _step_goal(record.version)
        safe_io.create_bytes(package, path, _step_goal_text(st, record, '').encode('utf-8'))
        result.update(_step_file_reply(record, package / path))
    return result


def _step_intent(st: chain.Store, record: chain.StepRecord) -> str:
    lines = [f'Kind: {record.kind}']
    for part, entries in record.map.items():
        overrides = [f"{entry['key']} ↦ {' '.join(entry['value'].split())} (override)" for entry in entries
                     if not entry['default']]
        defaults = [f"{entry['key']} ↦ {entry['value']}" for entry in entries if entry['default']]
        lines.append(f"{part.capitalize()}: " + (', '.join(overrides + defaults) or '(no entries)'))
    if record.kind in ('abstract_type', 'modify_action', 'edit_declarations'):
        def model(version: int) -> list[str]:
            path = st.version_dir(version) / f'{st.module(version)}.lean'
            return [line for line in path.read_text().splitlines()
                    if not line.startswith(('veil module ', '--'))]

        source = st.state()['versions'][record.version]['from']
        changes = list(unified_diff(model(source), model(record.version), n=1, lineterm=''))[2:]
        if changes:
            lines.extend(['', 'Changed model lines (- before, + after)', *changes])
    lines.extend(['', 'Branch conditions by open leaf (source → additional target split)'])
    for row in record.residuals:
        if row.get('source_conditions') or row.get('target_conditions'):
            leaf = row['name'].removeprefix(record.step + '/')
            source_branch = ' ∧ '.join(row.get('source_conditions', ())) or '(none)'
            target_branch = ' ∧ '.join(row.get('target_conditions', ())) or '(none)'
            lines.append(f'{leaf}: {_clip(source_branch, 180)} → {_clip(target_branch, 180)}')
    lines.append('The per-leaf details below give the full recorded conditions.')
    text = '\n'.join(lines)
    return text if len(text) <= 6000 else text[:5999] + '…'


def _step_goal_text(st: chain.Store, record: chain.StepRecord, proofs: str) -> str:
    rows = [{**row, 'name': row['name'].removeprefix(record.step + '/')} for row in record.residuals]
    return chain.goal_file(proofs, rows, step=True, intent=_step_intent(st, record))


def submit_step_proof(package: Path, version: int, *, new_name: str | None = None, proofs: str | None = None,
                      runner: chain.Runner | None = None) -> dict[str, Any]:
    """Replay the saved step against its original versions and advance the head only on success."""
    st = store(package, runner)
    st.pending_step(version)
    new_name = _step_name(new_name) if new_name is not None else None
    path = _step_goal(version)
    text = _submission_text(package, path, proofs)
    record = st.replay_step(version, text, new_name=new_name)
    updated = safe_io.read_text(package, path) == text
    if updated:
        safe_io.write_text(package, path, _step_goal_text(st, record, text))
    return {**_step_reply(record.to_json()), **_step_file_reply(record, package / path), 'goal_file_updated': updated}


def check_step_leaf(package: Path, version: int, leaf: str, *, proof: str | None = None, proofs: str | None = None,
                    inspect: bool = False, defer_save: bool = False, runner: chain.Runner | None = None,
                    beam: BeamAttempts | None = None, timeout: int = LEAF_CHECK_SECONDS) -> dict[str, Any]:
    """Check one of a pending step's reported goals without publishing a module or moving the head."""
    st = store(package, runner)
    record = st.pending_step(version)
    leaf = leaf.removeprefix(record.step + '/')
    previous = next((row for attempt in reversed(record.attempts) for row in attempt['residuals']
                     if row['name'].removeprefix(attempt['step'] + '/') == leaf), None)
    if not chain.STEP_LEAF.fullmatch(leaf) or previous is None:
        raise chain.ChainError(f'{leaf!r} is not a reported leaf of the step for version {version}')
    path = _step_goal(version)
    open_leaves = frozenset(row['name'].removeprefix(record.step + '/') for row in record.residuals
                           if chain.STEP_LEAF.fullmatch(row['name'].removeprefix(record.step + '/')))
    draft = _leaf_draft(package, path, leaf, proof, proofs, inspect, open_leaves)
    assert record.proof_plan is not None
    source = record.proof_plan.render(version, record.step, record.kind, draft.text, leaf=leaf, inspect=inspect)
    result = _check_leaf(package, st, record.step, leaf, source, path, previous, beam=beam, timeout=timeout)
    return _finish_leaf_check(package, result, draft, inspect, defer_save)


#: At most this many residuals in `residuals`' list (the count says how many there are).
RESIDUALS_LISTED = 40
#: Serialized payload budget with room for the checker's metadata in a roughly 3k-character reply.
RESIDUAL_REPLY_CHARS = 2900
_IDENTIFIER = re.compile(r"«[^»]+»|[^\W\d][\w'!?✝]*(?:\.[^\W\d][\w'!?✝]*)*")


def _leaf_kind(name: str) -> str:
    """A leaf's kind, from its name's last part (`guard.0` is a guard, `erased.free` an erased field)."""
    parts = name.split('/')
    if 'assumptions' in parts:
        return 'assumptions'
    last = parts[-1]
    kind = last.split('.', 1)[0]
    if 'aligned' in parts:
        if kind in ('else_then', 'then_else'):
            return 'branch'
        if kind == 'pick':
            return 'pick'
    if kind in ('guard', 'field', 'witness', 'erased', 'exists', 'obligation'):
        return 'initializer ' + kind if 'initializer' in parts else kind
    return 'clause'


def _related_hypotheses(hypotheses: list[goal_text.Block], target: str) -> list[int]:
    """Direct matches, then one hop through their identifiers. Prefer rarer matches in each group."""
    identifiers = [set(_IDENTIFIER.findall(hyp.text)) for hyp in hypotheses]
    frequency = Counter(name for names in identifiers for name in names)

    def matches(shared: set[str], candidates: Iterable[int]) -> list[int]:
        found = [(min(frequency[name] for name in overlap), -i)
                 for i in candidates if (overlap := identifiers[i] & shared)]
        return [-i for _, i in sorted(found)]

    direct = matches(set(_IDENTIFIER.findall(target)), range(len(hypotheses)))
    indirect_names = {name for i in direct for name in identifiers[i]}
    return direct + matches(indirect_names, set(range(len(hypotheses))) - set(direct))


def _json_length(value: Any) -> int:
    return len(json.dumps(value, ensure_ascii=False))


T = TypeVar('T')


def bounded_items(items: Iterable[T], budget: int) -> list[T]:
    """Take a prefix that fits a serialized JSON list's budget."""
    out: list[T] = []
    room = budget - 2
    for item in items:
        cost = _json_length(item) + (2 if out else 0)
        if cost > room:
            break
        out.append(item)
        room -= cost
    return out


def _reply_items(reply: dict[str, Any], key: str, items: list[Any], budget: int) -> None:
    if not items:
        reply[key] = []
        return
    # Reserve room for the field name and an omission count.
    room = budget - _json_length(reply) - _json_length({key: [], 'omitted_' + key: len(items)}) - 4
    selected = bounded_items(items[:RESIDUALS_LISTED], room)
    reply[key] = selected
    if len(selected) < len(items):
        reply['omitted_' + key] = len(items) - len(selected)


def _clip(text: str, limit: int) -> str:
    """Bound the length of the JSON string, excluding its surrounding quotes."""
    def text_length(size: int) -> int:
        return _json_length(text[:size]) - 2

    if len(text) <= limit and text_length(len(text)) <= limit:
        return text
    end = bisect_right(range(min(len(text), limit) + 1), limit - 1, key=text_length) - 1
    return text[:end] + '…'


def _leaf_context(row: dict[str, Any]) -> tuple[str, str, list[goal_text.Block]]:
    prepared = row.get('prepared', '')
    use_prepared = goal_text.has_target(prepared)
    goal = prepared if use_prepared else row.get('goal', '')
    blocks = goal_text.parse(goal)
    target_block = next((block for block in blocks if block.kind == 'target'), None)
    target = target_block.text.removeprefix('⊢').strip() if target_block else goal.strip()
    hypotheses = [block for block in blocks if block.kind == 'hypothesis'] if target_block else []

    return ('prepared' if use_prepared else 'original'), target, hypotheses


def _leaf_feedback(row: dict[str, Any], file: Path) -> tuple[dict[str, Any], str, list[goal_text.Block]]:
    form, target, hypotheses = _leaf_context(row)
    answers = chain.closer_lines(row)
    solver = bounded_items((_clip(' '.join(line.split()), 160 if i == 0 else 120)
                            for i, line in enumerate(answers[:8])), 720)
    residual: dict[str, Any] = {
        'name': _clip(row['name'], 200),
        'expectation': _clip(row.get('expectation', ''), 200),
        'target': _clip(target, 800),
        'goal_form': form,
        'solver': solver,
        'file': str(file),
    }
    if dropped := row.get('premises_dropped'):
        residual['premises_dropped'] = dropped
    if len(answers) > len(solver):
        residual['omitted_solver_answers'] = len(answers) - len(solver)
    if error := row.get('proof_error'):
        headline = error.strip().split('\n\n', 1)[0]
        residual['proof_error'] = _clip('\n'.join(headline.splitlines()[:3]), 240)
    return residual, target, hypotheses


def _leaf_reply(record: dict[str, Any], row: dict[str, Any], file: Path) -> dict[str, Any]:
    residual, target, hypotheses = _leaf_feedback(row, file)
    residual.update(hypotheses=[], omitted_hypotheses=len(hypotheses))
    step_name = record.get('step')
    reply = {'version': record['version'], 'step': _clip(step_name, 120) if step_name else step_name,
             'residual': residual}
    room = RESIDUAL_REPLY_CHARS - _json_length(reply)
    selected = {}
    for index in _related_hypotheses(hypotheses, target):
        if room < 80:
            break
        shown = _clip(hypotheses[index].text, min(400, room - 4))
        selected[index] = shown
        room -= _json_length(shown) + 2  # String and list separator.
    residual['hypotheses'] = [selected[i] for i in sorted(selected)]
    residual['omitted_hypotheses'] -= len(selected)
    return reply


def prover_goal(row: dict[str, Any]) -> dict[str, Any]:
    """A first tactic usually needs the target and a few relevant hypotheses from this leaf."""
    form, target, hypotheses = _leaf_context(row)
    selected = _related_hypotheses(hypotheses, target)
    shown = sorted(selected[:3])
    return {'form': form, 'target': _clip(target, 800),
            'hypotheses': [_clip(hypotheses[i].text, 240) for i in shown],
            'omitted_hypotheses': len(hypotheses) - len(shown)}


def _write_residual(package: Path, version: int, index: int, row: dict[str, Any]) -> Path:
    # Use the position in the version's record. Leaf names may contain slashes or exceed filename limits.
    file = RESIDUAL_WORK / f'v{version}' / f'{index + 1}.lean'
    safe_io.write_text(package, package / file, chain.step_goal_file(row))
    return file


def residuals(package: Path, version: int, leaf: str | None = None,
              runner: chain.Runner | None = None) -> dict[str, Any]:
    """A version's residuals, bounded: the step, the counts, how many residuals there are, and per
    residual (the first `RESIDUALS_LISTED`) its name, kind, the closers that tried it, the goal's tail and
    the error (the attached proof's, else the first solver's). With ``leaf``, return a digest and
    link to the version's Lean goal file under ``chain/work/residuals/``."""
    st = store(package, runner)
    path = st.version_dir(version) / 'record.json'
    if not path.exists():
        raise chain.ChainError(f'version {version} has no step record')
    record = json.loads(path.read_text())
    rows = record.get('residuals', [])
    if leaf is not None:
        prefix = f'{record.get("step")}/'
        for index, row in enumerate(rows):
            if leaf in (row['name'], row['name'].removeprefix(prefix)):
                file = (_step_goal(version) if 'proof_plan' in record
                        else _write_residual(package, version, index, row))
                return _leaf_reply(record, row, file)
        raise chain.ChainError(f'version {version} has no residual {leaf}; its residuals: '
                               + ', '.join(r['name'] for r in rows[:RESIDUALS_LISTED]))
    listed = []
    for r in rows[:RESIDUALS_LISTED]:
        answers = chain.closer_answers(r)
        tried = list(dict.fromkeys(a.closer for a in answers if a.closer and a.outcome != 'not attempted'))
        best = next(iter(chain.closer_lines(r)), '')
        error = r.get('proof_error') or best.split('\n', 1)[0]
        goal = r.get('goal', '')
        listed.append({'name': r['name'], 'kind': _leaf_kind(r['name']), 'closers_tried': tried,
                       'expectation': r.get('expectation', ''),
                       'goal_tail': goal[-chain.GOAL_TAIL:] if len(goal) > chain.GOAL_TAIL else goal,
                       'error': error[:chain.ERROR_HEAD]})
    return {'version': version, 'step': record.get('step'), 'kind': record.get('kind'),
            'counts': record.get('counts', {}), 'residual_count': len(rows), 'listed': len(listed),
            'residuals': listed, 'attached': record.get('attached', []),
            'more': (f'{len(rows) - len(listed)} more; ask for one by `leaf`' if len(rows) > len(listed) else '')}


def _coupling_name(name: str) -> str:
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name):
        raise chain.ChainError(f'not a coupling set identifier: {name!r}')
    return name


def _reply_feedback(reply: dict[str, Any], rows: list[dict[str, Any]], attached: list[dict[str, Any]],
                    budget: int) -> None:
    _reply_items(reply, 'residuals', [_short(row) for row in rows[:RESIDUALS_LISTED]], budget - 220)
    omitted = len(rows) - len(reply['residuals'])
    if omitted:
        reply['omitted_residuals'] = omitted
    attachments = [{**entry, 'error': _clip(entry['error'], 200)} if 'error' in entry else entry
                   for entry in attached[:RESIDUALS_LISTED]]
    _reply_items(reply, 'attached', attachments, budget)
    omitted = len(attached) - len(reply['attached'])
    if omitted:
        reply['omitted_attached'] = omitted


def _coupling_reply(package: Path, record: dict[str, Any], *, proved: bool,
                    budget: int = RESIDUAL_REPLY_CHARS) -> dict[str, Any]:
    attempt = record['attempts'][-1]
    rows = attempt['residuals']
    reply = {**chain.CouplingSet.from_json(record).to_json(), 'proved': proved, 'counts': attempt['counts'],
             'residual_count': len(rows),
             'goal_file': str(package / record['goal_file']) if 'goal_file' in record else None}
    _reply_feedback(reply, rows, attempt['attached'], budget)
    return reply


def _coupling_diagnostics(output: str) -> list[dict[str, Any]]:
    return chain.lean_errors(output) + chain.run_stopped(output)


def _try_coupling(package: Path, st: chain.Store, state: dict[str, Any], coupling: chain.CouplingSet,
                  previous: dict[str, Any] | None = None, proofs: str = '') -> dict[str, Any]:
    source = st.coupling_file(coupling)
    source.parent.mkdir(parents=True, exist_ok=True)
    # Earlier results its leaves re-check first (this batch's own earlier attempts included).
    carry = st.carry_for(coupling)
    source.write_text(chain.render_coupling(coupling, st.module(coupling.version), st.coupling_module(coupling), proofs,
                                            dependency_modules=st.dependency_modules(coupling), carry=carry))
    output = st.compile_coupling(coupling)
    carried = st.record_coupling_results(coupling, output, proofs, carry)
    # Carried hand proofs that no longer close their leaf: drafts at the top of a new goal file, not run.
    def with_drafts(text: str) -> str:
        """``text`` with each failed carried proof appended once, commented out."""
        blocks = []
        for failed in carried['failed_proofs']:
            lines = ['-- Carried proof that failed its re-check on this version (draft):',
                     f'-- #chain_prove {json.dumps(failed["leaf"], ensure_ascii=False)} by']
            lines.extend(f'--   {line.rstrip()}' for line in dedent(failed['proof']).splitlines() if line.strip())
            block = '\n'.join(lines)
            if block not in text:
                blocks.append(block)
        if not blocks:
            return text
        return (text.rstrip() + '\n\n' if text.strip() else '') + '\n\n'.join(blocks) + '\n'
    obs = chain.obligations(output)
    relative = chain.relative_obligations(obs, coupling.name)
    rows = [chain.residual_entry(leaf) for ob in relative for leaf in ob.residuals]
    errors = _coupling_diagnostics(output)
    if rows:
        # The audit also reports the sorries Lean uses to leave the residuals open.
        errors = [e for e in errors if not ('#chain_audit:' in e['proof_error']
                                           and e['proof_error'].endswith(': sorryAx'))]
    proved = chain.coupling_proved(output, audit=coupling.name)
    if not proved and not (rows or errors):
        message = ('Lean reported no coupling obligations' if not obs else
                   '\n'.join(chain.verdict(output, nonce='', theorems=[coupling.name]).rejected)
                   or 'Lean reported an unfinished coupling obligation')
        errors.append(chain.residual_entry(chain.Leaf('error', None, 0, proof_error=message)))
    record = {**coupling.to_json(), 'audited': True,
              'attempts': [*(previous['attempts'] if previous else []),
                           {'name': coupling.name, 'counts': chain.closer_counts(obs), 'residuals': errors + rows,
                            'attached': chain.attached_statuses(proofs, relative)}]}
    updated = True
    if previous is not None or not proved:
        goal_file = COUPLING_WORK / f'v{coupling.version}' / f'{coupling.name}.lean'
        record['goal_file'] = str(goal_file)
        before = Path(previous['goal_file']) if previous is not None else None
        latest = safe_io.read_text(package, before) if before is not None else ''
        if before != goal_file:
            # On rename, carry over even edits that arrived while this snapshot was running.
            updated = latest == proofs or before is None
            text = chain.goal_file(with_drafts(latest), errors + rows) if updated else latest
            try:
                safe_io.create_bytes(package, goal_file, text.encode('utf-8'))
            except FileExistsError:
                if safe_io.read_text(package, goal_file) != text:
                    raise chain.ChainError(f'{goal_file} already contains other edits; use another set name') from None
        elif latest == proofs:
            safe_io.write_text(package, goal_file, chain.goal_file(with_drafts(proofs), errors + rows))
        else:
            updated = False

    pending = state.setdefault('pending_couplings', [])
    if previous is not None:
        pending.remove(previous)
    if proved:
        state.setdefault('coupling_sets', []).append(record)
    else:
        pending.append(record)
    st._save(state)
    return {**_coupling_reply(package, record, proved=proved), 'goal_file_updated': updated and 'goal_file' in record,
            'carried': {**carried, 'failed_proofs': [f['leaf'] for f in carried['failed_proofs']]}}


def add_coupling(package: Path, name: str, clauses: list[str], *,
                 runner: chain.Runner | None = None) -> dict[str, Any]:
    """Run the automatic closers on the head's clauses and export any goals that remain."""
    st = store(package, runner)
    state = st.state()
    head = st.head()
    # On top of every batch already proved on the head (fixed now: a batch proved later never joins).
    after = tuple(c.name for c in st.coupling_sets(state) if c.version == head)
    coupling = chain.CouplingSet(_coupling_name(name), head, tuple(clauses), audited=True, after=after)
    if any(c.version == head and c.name == name for c in st.coupling_sets(state)):
        raise chain.ChainError(f'version {head} already has a proved coupling set named {name}; use a new name')
    # The composition imports every linked batch's module, each declaring its name at the top level.
    links = st.links()
    if _coupling_name(name) in st.linked_names(links) or any(link.step == _coupling_name(name) for link in links):
        raise chain.ChainError(f'a step or coupling set on the path to the head is already named {name}; '
                               'use a new name')
    existing = st.pending_coupling(name, state)
    if existing is not None:
        if clauses != existing['clauses']:
            raise chain.ChainError(f'{name} is pending with other clauses on version {head}; use a new name')
        return _coupling_reply(package, existing, proved=False)
    return _try_coupling(package, st, state, coupling)


def _proof_block(leaf: str, proof: str) -> str:
    return f'#chain_prove {json.dumps(leaf, ensure_ascii=False)} by\n{indent(dedent(proof), "  ").rstrip()}'


def _read_goal_proofs(package: Path, path: Path, *, draft: str | None = None) -> str:
    from inveil.lean_policy import chain_attachments

    text = safe_io.read_text(package, path) if draft is None else draft
    problems = chain_attachments(text, str(path), allow_gaps=False)
    if problems:
        raise chain.ChainError('The goal file proofs were refused.\n' + '\n'.join(problems))
    return text


@dataclass(frozen=True)
class LeafDraft:
    path: Path
    original: str
    text: str
    added_tactic: str
    open_leaves: frozenset[str]


def _attachment_lines(text: str) -> list[str]:
    """Code lines with their indentation and string literals intact."""
    from inveil.lean_policy import COMMENT, lex

    source = ''.join(' ' if kind == COMMENT and char != '\n' else char
                     for char, kind in zip(text, lex(text).classes, strict=True))
    return [line.rstrip() for line in source.splitlines() if line.strip()]


def _leaf_draft(package: Path, path: Path, leaf: str, proof: str | None, proofs: str | None,
                inspect: bool, open_leaves: frozenset[str]) -> LeafDraft:
    original = safe_io.read_text(package, path)
    text = original if proofs is None else proofs
    if not inspect and proofs is not None:
        # A prover may insert helpers in the draft. A stale snapshot must not erase any existing
        # helpers or proof blocks. Use the per-leaf proof argument to supersede an existing tactic.
        supplied = iter(_attachment_lines(proofs))
        if not all(line in supplied for line in _attachment_lines(original)):
            raise chain.ChainError('The draft is missing existing proofs or helpers. Reload the goal file and add your edits.')
    if inspect and proof is None:
        proof = 'skip'
    added = f'\n\n{_proof_block(leaf, proof)}\n' if proof is not None else ''
    if added and text.rstrip().endswith(added.strip()):
        added = ''
    return LeafDraft(path, original, _read_goal_proofs(package, path, draft=text + added),
                     added if text == original else '', open_leaves)


_goal_write_lock = Lock()


def save_leaf_check(package: Path, result: dict[str, Any], draft: LeafDraft) -> dict[str, Any]:
    """Publish a checked tactic while preserving every concurrently saved block."""
    path = str((package / draft.path).relative_to(package))
    with _goal_write_lock:
        current = safe_io.read_text(package, draft.path)
        if current == draft.original:
            saved = draft.text
        elif current.startswith(draft.original) and draft.text == draft.original + draft.added_tactic:
            # Concurrent tactic-only additions share the checked context. Helper edits require a
            # fresh check of the combined draft.
            additions = _attachment_lines(current[len(draft.original):])
            commands = [line for line in additions if not line[0].isspace()]
            if not commands or any(not line.startswith('#chain_prove ') for line in commands):
                return {'closed': False, 'leaf': result['leaf'], 'goal_file': path,
                        'errors': ['Shared helpers changed during the check. Retry with the current goal file.']}
            saved = current + draft.added_tactic
        else:
            return {'closed': False, 'leaf': result['leaf'], 'goal_file': path,
                    'errors': ['The goal file changed during the check. Retry with the current goal file.']}
        if saved != current:
            safe_io.write_text(package, draft.path, saved)
    blocks = chain.leaf_attachments(saved)
    result.update(saved=True, goal_file=path, unattached_leaf_count=len(draft.open_leaves - blocks.keys()))
    if block := blocks.get(result['leaf']):
        room = min(900, max(1, RESIDUAL_REPLY_CHARS - _json_length(result) - 160))
        result['proof_block'] = _clip(block, room)
        if result['proof_block'] != block:
            result['proof_block_truncated'] = True
    return result


def _finish_leaf_check(package: Path, result: dict[str, Any], draft: LeafDraft,
                       inspect: bool, defer_save: bool) -> dict[str, Any]:
    if not result['closed'] or inspect:
        return result
    if defer_save:
        result['_draft'] = draft
        return result
    return save_leaf_check(package, result, draft)


def _submission_text(package: Path, path: Path, proofs: str | None) -> str:
    text = _read_goal_proofs(package, path, draft=proofs)
    if proofs is not None:
        safe_io.write_text(package, path, text)
    return text


def _pending_coupling(st: chain.Store, name: str, state: dict[str, Any]) -> dict[str, Any]:
    record = st.pending_coupling(_coupling_name(name), state)
    if record is None:
        raise chain.ChainError(f'version {state["head"]} has no pending coupling set named {name}')
    return record


def submit_coupling_proof(package: Path, name: str, *, new_name: str | None = None, proofs: str | None = None,
                          runner: chain.Runner | None = None) -> dict[str, Any]:
    """Replay the head's pending set with the goal file, optionally under a new name."""
    st = store(package, runner)
    state = st.state()
    pending = _pending_coupling(st, name, state)
    coupling = chain.CouplingSet.from_json(pending)
    if new_name is not None and new_name != name:
        coupling = replace(coupling, name=_coupling_name(new_name))
        if (st.pending_coupling(new_name, state) is not None
                or any(c.version == coupling.version and c.name == new_name for c in st.coupling_sets(state))):
            raise chain.ChainError(f'version {coupling.version} already has a coupling set named {new_name}')
    path = Path(pending['goal_file'])
    text = _submission_text(package, path, proofs)
    return _try_coupling(package, st, state, coupling, pending, text)


def check_coupling_leaf(package: Path, name: str, leaf: str, *, proof: str | None = None, proofs: str | None = None,
                        inspect: bool = False, defer_save: bool = False, runner: chain.Runner | None = None,
                        beam: BeamAttempts | None = None, timeout: int = LEAF_CHECK_SECONDS) -> dict[str, Any]:
    """Check one tactic in its real context without compiling or recording the coupling set."""
    st = store(package, runner)
    pending = _pending_coupling(st, name, st.state())
    coupling = chain.CouplingSet.from_json(pending)
    previous = next((row for attempt in reversed(pending['attempts']) for row in attempt['residuals']
                     if row['name'] == leaf), None)
    if not chain.COUPLING_LEAF.fullmatch(leaf) or previous is None:
        raise chain.ChainError(f'{leaf!r} is not a reported leaf of coupling set {name}')
    path = Path(pending['goal_file'])
    open_leaves = frozenset(row['name'] for row in pending['attempts'][-1]['residuals']
                           if chain.COUPLING_LEAF.fullmatch(row['name']))
    draft = _leaf_draft(package, path, leaf, proof, proofs, inspect, open_leaves)
    source = chain.render_coupling(coupling, st.module(coupling.version), st.coupling_module(coupling), draft.text,
                                   dependency_modules=st.dependency_modules(coupling),
                                   leaf=leaf, inspect=inspect)
    result = _check_leaf(package, st, name, leaf, source, path, previous, beam=beam, timeout=timeout)
    return _finish_leaf_check(package, result, draft, inspect, defer_save)


def _check_leaf(package: Path, st: chain.Store, name: str, leaf: str, text: str, file: Path,
                previous: dict[str, Any], *, beam: BeamAttempts | None, timeout: int) -> dict[str, Any]:
    temporary = st.root / 'tmp'
    temporary.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='leaf-', dir=temporary) as folder:
        source = Path(folder) / f'{name}.lean'
        source.write_text(text)
        if isinstance(st.runner, chain.LeanRunner):
            output = st.runner.run_leaf(source, timeout, beam)
        else:
            output = st.runner.run(source)
    obs = chain.obligations(output)
    found = next((entry for ob in obs for entry in ob.leaves if entry.name == f'{name}/{leaf}'), None)
    diagnostics = chain.lean_messages(output)
    errors = [message for level, message in diagnostics if level == 'error']
    errors.extend(row['proof_error'] for row in chain.run_stopped(output))
    closed = found is not None and found.closer == 'proof' and not errors
    reply: dict[str, Any] = {'closed': closed, 'leaf': leaf if closed else _clip(leaf, 200)}
    reported_errors = list(found.proof_errors) if found else []
    if found and found.proof_error and not (reported_errors or found.remaining_goals):
        reported_errors.append(found.proof_error)
    reported_errors.extend(errors)
    if found is None:
        reported_errors.insert(0, 'Lean did not find this leaf')
    messages = list(found.proof_messages) if found else []
    messages.extend(text for level, text in diagnostics if level != 'error'
                    and not text.endswith('warning: declaration uses `sorry`'))
    goals = list(found.remaining_goals) if found else []
    if found is not None and found.residual:
        row = chain.residual_entry(replace(found, name=leaf))
        # A proof-only check runs the draft tactic. Its preceding submission has the automatic
        # closer answers and the context recorded in the goal file.
        if not (row['solver'] or row.get('closer_answers')):
            row.update(solver=previous.get('solver', ''), closer_answers=previous.get('closer_answers'))
        if not row.get('prepared') and not row.get('goal'):
            row.update(goal=previous.get('goal', ''), prepared=previous.get('prepared', ''))
        if dropped := previous.get('premises_dropped'):
            row.setdefault('premises_dropped', dropped)
        reply['residual'], _, _ = _leaf_feedback(row, file)
    if not closed:
        reply['goal_file'] = str(file)
    feedback = {key: list(dict.fromkeys(values)) if key != 'remaining_goals' else values
                for key, values in (('remaining_goals', goals), ('errors', reported_errors), ('messages', messages))
                if values}
    if feedback:
        # Keep the conclusion of each goal and the start of each diagnostic. The artifact carries the
        # full report when any part exceeds its share of the reply.
        if (goals or (found and found.proof_errors)) and (residual := reply.get('residual')):
            reply['residual'] = {key: residual[key] for key in ('name', 'expectation', 'file')}
        limit = RESIDUAL_REPLY_CHARS - (1150 if closed else 240)  # leave room for the closing proof
        for index, (key, values) in enumerate(feedback.items()):
            room = (limit - _json_length(reply)) // (len(feedback) - index)
            per_item = max(80, (room - 70) // min(len(values), 6))
            _reply_items(reply, key, [_clip(value, per_item) for value in values], _json_length(reply) + room)
        if any(reply.get(key) != values for key, values in feedback.items()):
            artifact = RESIDUAL_WORK / 'attempts' / f'{uuid.uuid4().hex}.md'
            sections = {'remaining_goals': 'Remaining goals', 'errors': 'Lean errors', 'messages': 'Lean messages'}
            report = '\n\n'.join('## ' + sections[key] + '\n\n' + '\n\n'.join(values)
                                 for key, values in feedback.items())
            safe_io.write_text(package, artifact, report + '\n')
            reply['feedback_file'] = str(artifact)
    if found is None or errors:
        other = list(dict.fromkeys(_clip(entry.name.removeprefix(name + '/'), 200)
                                   for ob in obs for entry in ob.residuals if entry is not found))
        _reply_items(reply, 'other_residuals', other, RESIDUAL_REPLY_CHARS - 100)
    return reply


def leaf_order(leaf: str) -> tuple[bool, str]:
    """Start with theory laws and assumptions before action or initializer leaves."""
    return (not leaf.startswith(('assumptions/', 'ghost_theory/')), leaf)


def leaf_obstacle(result: dict[str, Any]) -> dict[str, str]:
    errors, goals = result.get('errors'), result.get('remaining_goals')
    if errors:
        text = errors[0]
    elif goals:
        text = goals[0]
    elif result.get('closed'):
        text = 'This tactic closed in inspection. Check it with inspect=false to save it.'
    else:
        residual = result.get('residual', {})
        text = residual.get('proof_error') or residual.get('target') or 'Lean reported no diagnostic.'
    obstacle = {'obstacle': _clip(text, 450)}
    if artifact := result.get('feedback_file'):
        obstacle['feedback_file'] = artifact
    return obstacle


def prover_intent(package: Path, path: Path) -> str:
    intent = chain.goal_intent(safe_io.read_text(package, path))
    summary = '\n\n'.join(_clip(part, 1000) for part in intent.split('\n\n', 2))
    return summary


def reply_prover_obstacles(progress: dict[str, Any], obstacles: list[dict[str, str]]) -> None:
    _reply_items(progress, 'open_obstacles', obstacles, RESIDUAL_REPLY_CHARS)


def record_prover_progress(package: Path, file: Path, reason: str, closed: list[str],
                           obstacles: list[dict[str, str]]) -> None:
    text = safe_io.read_text(package, file)
    lines = [reason, 'Checked proofs saved in this file: ' + (', '.join(closed) or '(none)')]
    for row in obstacles:
        lines.append(f"{row['leaf']}: {row['obstacle']}")
        if artifact := row.get('feedback_file'):
            lines.append(f'Full feedback: {artifact}')
    safe_io.write_text(package, file, chain.goal_prover_progress(text, '\n'.join(lines)))


def proof_submission_status(
    package: Path, submission: str, result: dict[str, Any],
) -> tuple[dict[str, dict[str, Any]], set[str]]:
    """Read the open leaf diagnostics and successfully attached names from the full submission record."""
    st = store(package)
    if submission == 'step':
        record = st.pending_step(result['version'])
        rows = [(row['name'].removeprefix(record.step + '/'), row) for row in record.residuals]
        remaining = {name: row for name, row in rows if chain.STEP_LEAF.fullmatch(name)}
        attached = record.attached
    else:
        pending = _pending_coupling(st, result['name'], st.state())['attempts'][-1]
        remaining = {row['name']: row for row in pending['residuals'] if chain.COUPLING_LEAF.fullmatch(row['name'])}
        attached = pending['attached']
    return remaining, {entry['leaf'] for entry in attached if entry['status'] == 'closed'}


def undo(package: Path, version: int, runner: chain.Runner | None = None) -> dict[str, Any]:
    store(package, runner).undo(version)
    return status(package, runner)


def ready(package: Path, runner: chain.Runner | None = None) -> dict[str, Any]:
    """The head is the version to certify (the stage ends). Version 0 too: when no step helps, the
    original is handed over (inference then runs on it, as direct does)."""
    st = store(package, runner)
    head = st.head()
    state = st.state()
    if head != 0 and not state['versions'][head].get('closed'):
        raise chain.ChainError(f'version {head} has residuals')
    state['ready'] = head
    st._save(state)
    return status(package, runner)
