"""Persistent, bounded views of checker results; full evidence stays on disk.

The workspace lies inside the package, which an agent can write; the checker
service that reads and writes it runs outside the agent's sandbox. Every file
access here therefore goes through `safe_io`, which refuses symlinks below the
package: a planted ``summary.json -> ~/.codex/auth.json`` must neither be
returned to the agent nor overwritten.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import goal_text, safe_io
from .ledger import execution_summary
from .safe_io import UnsafePath, Withheld
from .vc_options import selection_off

#: The largest file an agent can pass in place of inline Lean text (`Workspace.source_file`).
SOURCE_FILE_BYTES = 4_000_000

#: The checker service's directory below a package: jobs, notes, revisions and
#: the signed ledger.
WORKSPACE_DIR = '.proof-workspace'


def problem_scope(package: Path, manifest: dict[str, Any] | None, *, setup_only: bool = False) -> tuple[Path, ...]:
    """The concrete validation profile and the problem's executable setup
    (``concrete.setup``) that ``manifest``, ``package``'s, names. The setup is
    the operator's alone (`inference.validate_protocol`): no agent may read it in any stage
    and no check an agent runs reads it (``setup_only``: it alone, what every
    stage hides, `Stage.hidden_inputs`). The profile's instance and depth are
    the benchmark's, which must not anchor a stage's choice of scope: the
    stages that choose one hide it too. `ProofWorkspace.read` serves neither."""

    found = []
    for section, key, default in (("validation", "profile", "Validate.check.lean"),
                                 ("validation", "temporal_profile", None), ("validation", "temporal_model", None),
                                 ("validation", "theorem_goal_setup", None), ("concrete", "setup", None)):
        if setup_only and key not in ("setup", "theorem_goal_setup"):
            continue
        entry = (manifest or {}).get(section)
        value = entry.get(key) if isinstance(entry, dict) else None
        name = value if isinstance(value, str) and value.strip() else default
        if name is not None and not os.path.isabs(name) and os.path.normpath(name).split(os.sep)[0] != "..":
            found.append(package / os.path.normpath(name))
    return tuple(found)


def write_json(path: Path, value: Any, root: Path | None = None) -> None:
    """Atomically replace ``path`` with ``value``. A symlink at ``path`` is
    replaced, never followed; with ``root``, no symlink below it is followed."""
    if root is None:
        path.parent.mkdir(parents=True, exist_ok=True)
        root = path.parent
    safe_io.write_json(root, path, value)


def theorem_name(header: str) -> str | None:
    """The name a goal's theorem statement (`export_goal`'s header) declares."""
    match = re.search(r"\btheorem\s+([^\s(\[{:]+)", header)
    return match.group(1) if match else None


#: A joint proof (`prove_veil_invariant_goals`, `VeilHarness/Derive.lean`): one action's
#: goals of several clauses, proven together.
JOINT_COMMAND = "prove_veil_invariant_goals"
_JOINT = re.compile(r"(?<![\w.'])" + JOINT_COMMAND + r"\s+([^\s\[]+)\s*\[([^\]]*)\]\s*using\s+(wp|tr)(?![\w'])")


@dataclass(frozen=True)
class JointGoal:
    """The goals a joint proof proves: its action's, of ``clauses``, in the ``style`` of each VC."""

    action: str
    clauses: tuple[str, ...]
    style: str

    @property
    def header(self) -> str:
        """The command's statement, all before its proof: what a joint goal file keeps unchanged."""
        return f"{JOINT_COMMAND} {self.action} [{', '.join(self.clauses)}] using {self.style} by"

    @property
    def theorem(self) -> str:
        """The joint theorem's name (`InVeil.jointName`)."""
        return f"{self.action}_joint_" + "_".join(self.clauses) + ("_tr" if self.style == "tr" else "")

    @property
    def goals(self) -> tuple[str, ...]:
        """The goals' theorems, one per clause, as Veil names each VC (`Module.mkInvariantGoalVC`)."""
        return tuple(f"{self.action}_{c}" + ("_tr" if self.style == "tr" else "") for c in self.clauses)


def joint_goal(text: str) -> JointGoal | None:
    """The joint proof ``text`` (Lean code, without comments) holds, when it holds one."""
    match = _JOINT.search(text)
    if match is None:
        return None
    clauses = tuple(part.strip() for part in match.group(2).split(",") if part.strip())
    return JointGoal(match.group(1), clauses, match.group(3)) if clauses else None


def obligation_id(value: dict) -> str:
    key = [value.get('group'), value.get('clause'), value.get('kind')]
    return hashlib.sha256(json.dumps(key).encode()).hexdigest()[:16]


def unresolved(result: dict) -> list[dict]:
    # failures[] duplicates entries in obligations[]. Unknowns are not failures.
    obligations = result.get('obligations', result.get('failures', []))
    return [dict(x, id=obligation_id(x)) for x in obligations
            if x.get('status') in ('failed', 'unknown', 'timeout', 'error', 'waiting', 'running')]


def display_goal(x: dict) -> dict:
    """A goal not proven (an `unresolved` item), as a result lists it: what it is, with short previews."""
    return {**{k: x.get(k) for k in ('id', 'group', 'clause', 'kind', 'status')},
            **({'cached_from': x.get('cached_from')} if x.get('cached') else {}),
            'example_preview': '\n'.join(x.get('counterexamples', [])[:1])[:600],
            **({'diagnostic_preview': str(x['diagnostics'])[:600]} if x.get('diagnostics') else {})}


def _propagated_error(goal: dict, derived: set[str]) -> str | None:
    """The explanation of a derived goal's failure, independent of the affected action."""
    clause, action = goal.get('clause'), goal.get('group')
    prefix = f'{clause} at {action} is derived (derive), and its '
    for text in goal.get('diagnostics') or []:
        if isinstance(text, str) and text.startswith(prefix):
            reason = text.removeprefix(prefix)
            return reason.replace(f' at {action} is ', ' is ', 1) if reason.startswith('source ') else reason
    if (action != 'derive' and isinstance(clause, str) and clause in derived
            and isinstance(saved_reason := goal.get('reason'), str)):
        return saved_reason
    return None


def proof_targets(result: dict, limit: int = 50) -> dict:
    """Exportable undecided goals of this job, grouped for delegation by the chain author."""
    rows = result.get('obligations') or []
    ids = Counter(obligation_id(row) for row in rows)
    derived = set((result.get('sources') or {}).get('derived') or [])
    groups: dict[str, list[dict[str, str]]] = {}
    count = 0
    for row in rows:
        if row.get('status') not in ('unknown', 'timeout') or row.get('cached') or _propagated_error(row, derived):
            continue
        fid = obligation_id(row)
        header = row.get('theorem')
        if ids[fid] != 1 or not isinstance(header, str) or theorem_name(header) is None:
            continue
        count += 1
        if count <= limit:
            groups.setdefault(row['group'], []).append({'clause': row['clause'], 'failure_id': fid})
    return {'by_action': groups, 'omitted': max(0, count - limit)} if groups else {}


def _repeat_counts(items: list[dict], key: Callable[[dict], tuple | None]) -> list[tuple[dict, int]]:
    """The first item of each repeated group and its count, in the original order."""
    grouped: dict[tuple | int, list[dict]] = {}
    for index, item in enumerate(items):
        grouped.setdefault(key(item) or index, []).append(item)
    return [(group[0], len(group)) for group in grouped.values()]


def _unresolved_previews(items: list[dict], derived: set[str], limit: int) -> list[dict]:
    def key(goal: dict) -> tuple | None:
        reason = _propagated_error(goal, derived)
        if reason and goal.get('status') in ('error', 'unknown'):
            return (goal.get('clause'), goal.get('status'), reason)
        return None

    shown = []
    for item, count in _repeat_counts(items, key)[:limit]:
        preview = display_goal(item)
        if count > 1:
            # Lean's text report puts propagated exceptions in the same slot as counterexamples.
            reason = _propagated_error(item, derived) or ''
            preview.update(count=count, example_preview='', diagnostic_preview=reason[:600])
        shown.append(preview)
    return shown


def _entry_failure_key(item: dict) -> tuple | None:
    entry = item.get('entry')
    if (isinstance(entry, dict) and entry.get('method') == 'derived'
            and isinstance(reason := item.get('reason'), str)):
        return (str(item.get('goal')).partition('/')[2], str(item.get('status')), reason)
    return None


#: The most goals a sweep's summary lists as left (all are in its result file).
SWEEP_LEFT_SHOWN = 60

#: Solver answers that say nothing of a goal and that the default pipeline can give on a valid one: the
#: smgmt backend often proves such goals (`smgmt_candidates`).
INCONCLUSIVE_ANSWERS = ('INCOMPLETE', 'SAT_WITH_MONO')
#: What a check's summary says of its `smgmt_candidates`: check_premises' description says the rest (`SMGMT_ADVICE`).
SMGMT_NOTE = ('Not a verdict on the premises: the default solver pipeline answered INCOMPLETE or SAT_WITH_MONO on '
              'these goals. Before a hand proof, sweep them with check_premises, backend "smgmt", fmf "off" (its '
              'description says more).')
#: What check_premises' description says of a check's `smgmt_candidates`.
SMGMT_ADVICE = ('A check\'s `smgmt_candidates` are action goals on which the default solver pipeline answered '
                'INCOMPLETE or SAT_WITH_MONO. These answers do not mean the premises are insufficient: the smgmt '
                'backend often proves such goals. After a check other than check_premises, the checker retries them '
                'with smgmt from their target clause alone (`smgmt_retry`) and lists only those still open. Before a '
                'hand proof, sweep them here with {"actions": [...], "clauses": [...], "backend": "smgmt", "fmf": '
                '"off"}, adding premises or related when a goal needs more than its target clause. ')
SMGMT_RETRY_NOTE = ('The checker retried these goals with the smgmt backend, each from its target clause alone, '
                    'as a sweep of its own (job_id). Each goal it proved has a certificate entry now, which the '
                    'next full check replays; the check\'s own result above is unchanged.')
SMGMT_RETRY_DRAFT_NOTE = ('The checker retried these goals with the smgmt backend, each from its target clause '
                          'alone, as a draft diagnosis of its own (job_id). Like any draft check it recorded '
                          'nothing: the goals it proved get certificate entries once checked so on the chain '
                          'layer. The check\'s own result above is unchanged.')


def smgmt_candidates(items: list[dict]) -> list[dict[str, str]]:
    """The action goals not proven on which some attempt gave an `INCONCLUSIVE_ANSWERS` answer."""
    found = []
    for item in items:
        if item.get('status') not in ('unknown', 'timeout') or item.get('group') in ('initializer', 'derive'):
            continue
        said = [str(text) for text in item.get('diagnostics') or []]
        if any(text.startswith(INCONCLUSIVE_ANSWERS) for text in said):
            found.append({'action': str(item.get('group')), 'clause': str(item.get('clause'))})
    return found


def summarize(result: dict, previous: dict | None = None, limit: int = 8) -> dict:
    """A display summary, never a proof verdict synthesized from truncated data."""
    items = unresolved(result)
    old_items = {x['id']: x for x in unresolved(previous or {})}
    old = set(old_items)
    now = {x['id'] for x in items}
    changed = {x['id'] for x in items if x['id'] in old
               and (x.get('status'), x.get('counterexamples')) !=
               (old_items[x['id']].get('status'), old_items[x['id']].get('counterexamples'))}
    items.sort(key=lambda x: (x['id'] not in now - old, x['id'] not in changed))
    summary = {k: result[k] for k in ('result', 'status', 'holds', 'established', 'mode', 'cache',
               'refinement_scope', 'model', 'stages', 'scope', 'coverage', 'timing', 'proof', 'proof_theorem',
               'proof_reason', 'proof_errors') if k in result}
    summary['counts'] = {status: sum(x.get('status') == status
                        for x in result.get('obligations', []))
                        for status in ('proven', 'failed', 'unknown', 'timeout', 'error', 'waiting', 'running')}
    errors = result.get('errors') or []
    counts = Counter(map(str, errors)) if errors != result.get('proof_errors') else Counter()
    summary['errors'] = [text[:600] + (f' (×{count})' if count > 1 else '')
                         for text, count in list(counts.items())[:3]]
    if result.get('proof_errors'):
        summary['proof_errors'], omitted = goal_text.compact_errors([str(x) for x in result['proof_errors']])
        if omitted:
            summary['omitted_proof_errors'] = omitted
    # A lift check's verdict is its list of problems.
    if result.get('problems'):
        summary['problems'] = [str(x)[:600] for x in result['problems'][:limit]]
        summary['problem_count'] = len(result['problems'])
    # The questions a lift check puts to its judge: the author answers them in its report first.
    if result.get('questions'):
        summary['questions'] = [{k: q.get(k) for k in ('id', 'question')} for q in result['questions'][:limit]
                                if isinstance(q, dict)]
        summary['question_count'] = len(result['questions'])
    if isinstance(result.get('interpretations'), dict):
        searched = result['interpretations']
        summary['interpretations'] = {k: searched.get(k) for k in ('result', 'depth_checked', 'depth', 'depth_bound',
                                                                    'reason') if searched.get(k) is not None}
    # A whole invariant check: the goals whose certificate entry did not prove them again (`smt_cache.certify`).
    if result.get('entry_failures'):
        failures = [x for x in result['entry_failures'] if isinstance(x, dict)]
        summary['entry_failures'] = [
            {**{k: x.get(k) for k in ('goal', 'status', 'reason')}, **({'count': count} if count > 1 else {})}
            for x, count in _repeat_counts(failures, _entry_failure_key)[:limit]]
        summary['entry_failure_count'] = len(result['entry_failures'])
        method = ('an incremental check' if selection_off() else 'check_premises')
        summary['entry_failures_note'] = (
            'Each of these goals has a certificate entry that did not prove it again, and nothing else was '
            f'attempted for it. Close the goal again with {method} or export_goal and try_proof. If you '
            'believe the tool is at fault, report_tool_problem.')
        if any(x.get('reason') == 'replay_timing_failure' for x in failures):
            summary['replay_timing_note'] = 'A previously accepted SMT entry reached its replay wall guard.'
    if slow := result.get('slow_entries'):
        summary['slow_entries'] = slow[:limit]
        summary['slow_entry_count'] = len(slow)
        summary['slow_entries_note'] = 'These SMT attempts proved their goals and may take time to replay.'
    # A premise sweep (`check_premises`): its counts, and the goals it left (a next sweep takes them).
    swept = result.get('sweep')
    if isinstance(swept, dict) and isinstance(swept.get('left'), list):
        summary['sweep'] = {'goals': swept.get('goals'), 'proven': swept.get('proven'),
                            'left_count': len(swept['left']), 'left': swept['left'][:SWEEP_LEFT_SHOWN]}
    summary['unresolved_count'] = len(items)
    # The advice names check_premises, which is off without premise selection.
    if not selection_off() and (candidates := smgmt_candidates(items)):
        summary['smgmt_candidates'] = candidates[:SWEEP_LEFT_SHOWN]
        summary['smgmt_candidate_count'] = len(candidates)
        summary['smgmt_note'] = SMGMT_NOTE
    sources = result.get('sources')
    derived = sources.get('derived') if isinstance(sources, dict) else None
    names = {name for name in derived if isinstance(name, str)} if isinstance(derived, list) else set()
    # A derived clause's goals at the actions, which its derivation or a source holds back: one line per cause.
    blocked: dict[tuple[str, str], list[str]] = {}
    for item in items:
        reason = _propagated_error(item, names) if item.get('group') != 'derive' else None
        if reason and item.get('status') in ('error', 'unknown'):
            blocked.setdefault((str(item.get('clause')), reason), []).append(str(item.get('group')))
    if blocked:
        summary['blocked'] = [
            {'clause': clause, 'count': len(actions), 'actions': actions[:limit],
             'blocked_by': (reason.removeprefix('derivation goal ') if reason.startswith('derivation goal ')
                            else f'derive/{clause}: {reason}')}
            for (clause, reason), actions in list(blocked.items())[:limit]]
        summary['blocked_note'] = ('These goals of a derived clause were not checked themselves: each stands once '
                                   'its derivation (derive/<clause>) and the sources it names are proven.')
        items = [item for item in items if not (
            item.get('group') != 'derive' and item.get('status') in ('error', 'unknown')
            and (str(item.get('clause')), _propagated_error(item, names)) in blocked)]
    summary['unresolved'] = _unresolved_previews(items, names, limit)
    omitted = len(items) - sum(goal.get('count', 1) for goal in summary['unresolved'])
    if omitted > 0:
        summary['unresolved_omitted'] = omitted
        summary['unresolved_more'] = (f'{omitted} more goals not proven are not listed here: '
                                      "inspect_run(run_id, failure_id='full') pages the whole result")
    summary['delta'] = {'new_count': len(now - old), 'resolved_count': len(old - now),
                        'new_ids': sorted(now - old)[:limit],
                        'resolved_ids': sorted(old - now)[:limit],
                        'changed_count': len(changed), 'changed_ids': sorted(changed)[:limit],
                        'comparison_available': previous is not None}
    # Refinement scope is essential even when the invariant table is absent.
    nested = result.get('result')
    if isinstance(nested, dict):
        summary['result'] = {k: nested[k] for k in ('result', 'explored_states',
            'search_scope', 'termination_reason', 'observation_paths_checked',
            'completed_depth', 'frontier_depth', 'frontier_size', 'ambiguous_steps',
            'first_ambiguous_step', 'candidate_cap', 'reason', 'model') if k in nested}
        if execution_summary(nested.get('execution')):
            summary['result']['execution'] = execution_summary(nested['execution'])
    # Status results have no obligation table, but their layer verdicts matter: their goals by status
    # and the goals not proven are the layers' (`inference._layer_summary`).
    for layer in ('abstract', 'concrete', 'proof'):
        if isinstance(result.get(layer), dict):
            r = result[layer]
            summary[layer] = {'result': r.get('result'), 'failures': len(r.get('failures', [])),
                              'errors': len(r.get('errors', []))}
            if isinstance(r.get('counts'), dict) and 'obligations' not in result:
                for status, count in r['counts'].items():
                    summary['counts'][status] = summary['counts'].get(status, 0) + count
                summary['unresolved_count'] += r.get('unresolved_count', 0)
                summary['unresolved'] += [{'layer': layer, **goal} for goal in r.get('unresolved') or []
                                          ][:max(0, limit - len(summary['unresolved']))]
    if isinstance(result.get('refinement'), dict):
        summary['refinement'] = summarize(result['refinement'])
    return summary


def _mtime(path: Path) -> float:
    try:
        return path.lstat().st_mtime
    except OSError:
        return 0.0


class ProofWorkspace:
    def __init__(self, package: Path):
        self.package = package.resolve()
        self.root = self.package / WORKSPACE_DIR
        if not self.root.resolve().is_relative_to(self.package):
            raise ValueError('proof workspace escapes package')
        self.root.mkdir(parents=True, exist_ok=True)

    # Symlink-refusing file access below the package.
    def read_bytes(self, path: Path) -> bytes:
        return safe_io.read_bytes(self.package, path)

    def read_json(self, path: Path) -> Any:
        return json.loads(safe_io.read_text(self.package, path))

    def write_json(self, path: Path, value: Any) -> None:
        safe_io.write_json(self.package, path, value)

    def write_bytes(self, path: Path, data: bytes) -> None:
        safe_io.write_bytes(self.package, path, data)

    def exists(self, path: Path) -> bool:
        """Whether ``path`` is a regular file reached without symlinks."""
        return safe_io.is_regular_file(self.package, path)

    def job(self, job_id: str) -> Path:
        if not isinstance(job_id, str) or not re.fullmatch(r'[a-f0-9]{32}', job_id):
            raise ValueError('invalid job ID')
        # Not resolved: `safe_io` walks it, and refuses a symlink on the way.
        return self.root / 'jobs' / job_id

    def _states(self) -> list[tuple[Path, dict]]:
        """Every job's job.json that reads safely, newest first."""
        states = []
        for path in sorted((self.root / 'jobs').glob('*/job.json'), key=_mtime, reverse=True):
            try:
                state = self.read_json(path)
            except (OSError, ValueError):
                continue
            if isinstance(state, dict):
                states.append((path, state))
        return states

    def previous(self, kind: str, layer: str, action: str | None = None) -> dict | None:
        for path, state in self._states():
            if ((state.get('kind'), state.get('layer'), state.get('state')) == (kind, layer, 'completed')
                    and state.get('action') == action):
                try:
                    return self.read_json(path.parent / 'result.json')
                except (OSError, ValueError):
                    return None
        return None

    def overview(self) -> dict:
        jobs = self._states()
        notes = sorted(p for p in (self.root / 'notes').glob('*.md') if self.exists(p))
        return {'recent_jobs': [{k: v for k, v in state.items()
                                if k in ('job_id', 'kind', 'layer', 'state', 'elapsed_seconds', 'published')}
                               for _, state in jobs[:8]], 'job_count': len(jobs),
                'notes': [str(p.relative_to(self.package)) for p in notes[:20]],
                'note_count': len(notes)}

    def inspect(self, job_id: str, failure_id: str = '', offset: int = 0, limit: int = 4000,
                result: dict | None = None) -> dict:
        """A job's summary, or a page of its result (``result``: the one the
        caller already read and verified, else the job's result.json)."""
        if offset < 0 or not 1 <= limit <= 8000:
            raise ValueError('offset must be nonnegative; limit must be 1..8000')
        job = self.job(job_id)
        if not failure_id:
            return self.read_json(job / 'summary.json')
        result = dict(result) if result is not None else self.read_json(job / 'result.json')
        if not result.get('obligations') and self.exists(job / 'progress.json'):
            from .inductive import backend_obligations
            progress = self.read_json(job / 'progress.json')
            result['obligations'] = [o.to_object() for o in backend_obligations(progress['results'])]
            result['partial'] = not progress.get('done', False)
        if failure_id == 'full':
            text = json.dumps(result, ensure_ascii=False, indent=2)
        else:
            matches = [x for x in unresolved(result) if x['id'] == failure_id]
            if not matches:
                raise ValueError('unknown failure ID; use full to page the original result')
            goal = matches[0]
            statement = goal.pop('theorem', None)
            if isinstance(statement, str) and (name := theorem_name(statement)):
                goal.setdefault('vc_name', name)
            timing = goal.get('timing')
            if isinstance(timing, dict) and timing.get('dischargers') in (goal.get('dischargers') or []):
                goal['timing'] = {k: v for k, v in timing.items() if k != 'dischargers'}
            text = json.dumps(goal, ensure_ascii=False, indent=2)
        return {'job_id': job_id, 'failure_id': failure_id, 'offset': offset,
                'text': text[offset:offset + limit],
                'next_offset': offset + limit if offset + limit < len(text) else None}

    def read_agent_bytes(self, path: Path) -> bytes:
        """Read a source for an agent without following links or using private problem files."""
        from .problem import load, overlay

        try:
            manifest = self.read_json(self.package / 'inference.json')
        except (OSError, ValueError):
            manifest = None
        data = manifest if isinstance(manifest, dict) else {}
        hidden_paths = set(problem_scope(self.package, data))
        if (problem := load(self.package)) is not None:
            hidden_paths.update(problem_scope(self.package, overlay(data, problem)))
        if path in hidden_paths:
            raise Withheld(f'{path} is a hidden validation profile or executable setup')
        hidden = set()
        for hidden_path in hidden_paths:
            try:
                info = hidden_path.stat()
            except FileNotFoundError:
                continue
            hidden.add((info.st_dev, info.st_ino))
        return safe_io.read_bytes(self.package, path, refuse=frozenset(hidden))

    def read_artifact_text(self, name: str) -> str:
        """A package artifact whose type and source are available to agents."""
        refused = 'artifact must be a Lean, JSON or Markdown file within this package'
        if not isinstance(name, str) or Path(name).suffix not in ('.lean', '.json', '.md'):
            raise ValueError(refused)
        try:
            return self.read_agent_bytes(self.package / name).decode('utf-8', errors='replace')
        except Withheld:
            raise ValueError(f'{name} is the validation profile or the executable setup, '
                             'which the checker reads and read_artifact does not serve') from None
        except UnsafePath:
            raise ValueError(refused) from None

    def source_file(self, name: object, what: str = 'path') -> str:
        """The text of the Lean file ``name`` (package-relative) that an agent gives a tool in place of inline
        text: the checker uses it exactly as the inline text. Only what the agent's sandbox lets it read and
        write is served: a regular `.lean` file inside the package (its scratch under ``.proof-workspace``
        included), not reached through a link or ``..``, in no agent's home (the sandbox hides the other
        roles' homes), and not a hidden problem file (`read_agent_bytes`)."""
        refused = (f'{what} must name a .lean file of yours in this package, relative to it (write long text '
                   'to such a file, e.g. .proof-workspace/scratch/x.lean, and pass its path)')
        if not isinstance(name, str) or not name or Path(name).is_absolute() or Path(name).suffix != '.lean':
            raise ValueError(refused)
        parts = Path(name).parts
        if any(part == '..' or part == 'agent-home' or part.endswith('-home') for part in parts):
            raise ValueError(refused)
        try:
            data = self.read_agent_bytes(self.package / name)
        except FileNotFoundError:
            raise ValueError(f'{what}: no file {name} in this package') from None
        except (Withheld, UnsafePath, IsADirectoryError):
            raise ValueError(refused) from None
        if len(data) > SOURCE_FILE_BYTES:
            raise ValueError(f'{what}: {name} is larger than {SOURCE_FILE_BYTES} bytes')
        try:
            return data.decode('utf-8')
        except UnicodeDecodeError:
            raise ValueError(f'{what}: {name} is not UTF-8 text') from None

    def read(self, name: str, offset: int = 0, limit: int = 4000, find: str | None = None) -> dict:
        """A bounded page of an artifact."""
        if offset < 0 or not 1 <= limit <= 8000:
            raise ValueError('offset must be nonnegative; limit must be 1..8000')
        text = self.read_artifact_text(name)
        if find is not None:
            if not isinstance(find, str) or not find:
                raise ValueError('find must be a nonempty string')
            offset = text.find(find, offset)
            if offset < 0:
                raise ValueError('no literal match in the requested part of the artifact')
        return {'artifact': name, 'offset': offset, 'text': text[offset:offset + limit],
                'next_offset': offset + limit if offset + limit < len(text) else None}

    def note(self, name: str, text: str) -> dict:
        if not re.fullmatch(r'[a-zA-Z0-9_-]+', name):
            raise ValueError('note name must contain only letters, digits, underscore or hyphen')
        path = self.root / 'notes' / (name + '.md')
        try:
            safe_io.write_text(self.package, path, text)
        except UnsafePath:
            raise ValueError('note escapes workspace') from None
        return {'artifact': str(path.relative_to(self.package)), 'characters': len(text)}
