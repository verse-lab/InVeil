"""The refinement chain: maps between versions, step files, and the
reports of the Lean step commands (`VeilChain/Step.lean`).

A version's signature comes from Lean (`#chain_signature`), as JSON. A step's map is built here
from the two signatures (each kind's default: identity, projection, erasure, the instance), with
the agent's overrides marked as such, and written as the step command's text. The step command
prints each obligation's leaves as one JSON line; `obligations` reads them back and `acceptance`
reads the composition's axiom audit.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import re
import time
import uuid
from collections.abc import Iterable
from dataclasses import dataclass, field, replace
from pathlib import Path
from textwrap import dedent, indent
from typing import TYPE_CHECKING, Any

from . import safe_io
from .lean_policy import CODE, COMMENT, header_import_lines, lex, strip_comments
from .lemma_library import MATHLIB_IMPORTS

if TYPE_CHECKING:
    from .proof_beam import BeamAttempts

KINDS = ('add_ghost', 'abstract_type', 'delete_field', 'modify_action', 'edit_declarations', 'rename_enums')

# The axioms a chain's composition may depend on.
ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})


class ChainError(ValueError):
    """A map or a step that cannot be written as asked (said to the agent as is)."""


@dataclass(frozen=True)
class Signature:
    """What the maps need of a version: its sorts, state fields, theory symbols and actions (each with
    its parameters' names)."""

    module: str
    sorts: tuple[str, ...]
    state: tuple[str, ...]
    theory: tuple[str, ...]
    actions: tuple[tuple[str, tuple[str, ...]], ...]
    #: The `safety` clauses, as Veil registered them (none for a module not registered).
    safety: tuple[str, ...] = ()
    #: The clauses the module checks (`invariant`, `safety`): what its VCs prove.
    clauses: tuple[str, ...] = ()
    #: Its `trusted invariant`s: assumed by its VCs (`Invariants` conjoins them), never proved.
    trusted: tuple[str, ...] = ()

    @classmethod
    def from_json(cls, data: dict[str, Any]) -> Signature:
        return cls(module=data['module'], sorts=tuple(data.get('sorts', ())), state=tuple(data.get('state', ())),
                   theory=tuple(data.get('theory', ())),
                   actions=tuple((a['name'], tuple(a.get('params', ()))) for a in data.get('actions', ())),
                   safety=tuple(data.get('safety', ())), clauses=tuple(data.get('clauses', ())),
                   trusted=tuple(data.get('trusted', ())))

    def action(self, name: str) -> tuple[str, ...] | None:
        for a, params in self.actions:
            if a == name:
                return params
        return None


def signatures(output: str) -> dict[str, Signature]:
    """The signatures `#chain_signature` printed (one `chain_signature` JSON line each), by module."""
    out = {}
    for line in output.splitlines():
        if line.startswith('{') and '"chain_signature"' in line:
            s = Signature.from_json(json.loads(line))
            out[s.module] = s
    return out


@dataclass(frozen=True)
class Entry:
    """One entry of a map: what it maps (a field, a symbol, a sort, an action) to what (Lean text),
    and whether the kind's default gave it or the agent did."""

    key: str
    value: str
    default: bool

    def to_json(self) -> dict[str, Any]:
        return {'key': self.key, 'value': self.value, 'default': self.default}


@dataclass
class StepMap:
    sorts: list[Entry] = field(default_factory=list)
    state: list[Entry] = field(default_factory=list)
    theory: list[Entry] = field(default_factory=list)
    actions: list[Entry] = field(default_factory=list)

    def to_json(self) -> dict[str, Any]:
        return {part: [e.to_json() for e in getattr(self, part)] for part in ('sorts', 'state', 'theory', 'actions')}


def _entries(keys: Iterable[str], default: dict[str, str], overrides: dict[str, str], what: str) -> list[Entry]:
    out: list[Entry] = []
    missing: list[str] = []
    for k in keys:
        if k in overrides:
            out.append(Entry(k, overrides[k], False))
        elif k in default:
            out.append(Entry(k, default[k], True))
        else:
            missing.append(k)
    unknown = sorted(set(overrides) - set(keys))
    if unknown:
        raise ChainError(f'{what}: no such entry in the new version: {", ".join(unknown)}')
    if missing:
        raise ChainError(f'{what}: the new version has {", ".join(missing)}, which the previous version does not; '
                         f'give each a value')
    return out


def default_map(kind: str, previous: Signature, new: Signature, *, sorts: dict[str, str] | None = None,
                state: dict[str, str] | None = None, theory: dict[str, str] | None = None,
                actions: dict[str, str] | None = None) -> StepMap:
    """The map of a step of `kind` from `previous` to `new`: each kind's default, with the agent's
    overrides (Lean text, the state as `s`, the theory as `th`, an action entry as
    `<new action> <args>` or `stutter`; an entry's arguments read the pre-state as `s` and the
    theory as `th` too, and every override is elaborated with the models' `open` namespaces).

    The defaults: a field or symbol of the same name is the previous version's (identity, or a
    projection when the new version has fewer); an action maps to the action of the same name with
    the same parameters. `abstract_type`'s sorts and class symbols have no default: they are the
    instance, given as overrides. A field the new version adds, or an action it does not have, has
    no default either.
    """
    if kind not in KINDS:
        raise ChainError(f'unknown kind {kind!r}; the kinds are {", ".join(KINDS)}')
    if kind == 'edit_declarations':
        if (set(previous.sorts) != set(new.sorts) or set(previous.state) != set(new.state)
                or dict(previous.actions) != dict(new.actions)):
            raise ChainError('edit_declarations keeps the sorts, state fields, actions and their parameters')
        if sorts or state or actions or set(theory or {}) & set(previous.theory):
            raise ChainError('edit_declarations only accepts theory overrides for new immutable symbols')
    if kind == 'add_ghost':
        # A ghost step's map is fixed: the erasure (`#chain_ghost` builds it), each action to the ghost
        # version's action of the same name with the same parameters. Recorded as such; an override that
        # says otherwise is refused, not dropped.
        if sorts or state or theory:
            raise ChainError('an add_ghost step\'s map is the erasure: it takes no sort, state or theory '
                             'overrides (use modify_action or delete_field for another map)')
        out = StepMap()
        for a, params in previous.actions:
            if new.action(a) is None or len(new.action(a) or ()) != len(params):
                raise ChainError(f'an add_ghost step keeps every action with its parameters: the ghost version has '
                                 f'no {a} with {len(params)} parameters')
        identity = {a: ' '.join((a, *params)) for a, params in previous.actions}
        given = {a: ' '.join(v.split()) for a, v in (actions or {}).items()}
        differ = sorted(a for a, v in given.items() if identity.get(a) != v)
        if differ:
            raise ChainError(f'an add_ghost step maps each action to itself ({"; ".join(identity[a] for a in differ if a in identity) or "no such action"}): '
                             f'the override of {", ".join(differ)} says otherwise; use modify_action for another '
                             f'action map')
        out.actions = [Entry(a, identity[a], a not in given) for a, _ in previous.actions]
        return out
    sorts, state, theory, actions = sorts or {}, state or {}, theory or {}, actions or {}
    new_sorts = [s for s in new.sorts if s not in previous.sorts]
    out = StepMap()
    out.sorts = _entries(new_sorts, {}, sorts, 'sort_map')
    out.state = _entries(new.state, {f: f's.{f}' for f in new.state if f in previous.state}, state, 'state_map')
    out.theory = _entries(new.theory, {f: f'th.{f}' for f in new.theory if f in previous.theory}, theory,
                          'theory_map')
    default_actions = {}
    for a, params in previous.actions:
        if new.action(a) is not None and len(new.action(a) or ()) == len(params):
            default_actions[a] = ' '.join((a, *params))
    out.actions = _entries([a for a, _ in previous.actions], default_actions, actions, 'action_map')
    return out


def _ident(name: str) -> str:
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', name):
        raise ChainError(f'not a Lean name: {name!r}')
    return name


_ACTION_HEAD = re.compile(r'^action[ \t]+([A-Za-z_][\w\']*)[^\n{]*\{[ \t]*$', re.M)
_PICK = re.compile(r'^([ \t]*)let[ \t]+([A-Za-z_][\w\']*)[ \t]*(?::[^\n|]*)?:\|', re.M)


def action_picks(text: str) -> dict[str, tuple[tuple[str, ...], tuple[str, ...]]]:
    """Each action's picks (`let x :| …`): the names of those at its top level, in order, and of those
    inside a block (an `if`'s), where a path's picks are not the top-level ones."""
    out: dict[str, tuple[tuple[str, ...], tuple[str, ...]]] = {}
    for head in _ACTION_HEAD.finditer(text):
        end = text.find('\n}', head.end())
        body = text[head.end():end if end >= 0 else len(text)]
        lines = [line for line in body.splitlines() if line.strip() and not line.strip().startswith('--')]
        if not lines:
            continue
        base = len(lines[0]) - len(lines[0].lstrip())
        top: list[str] = []
        nested: list[str] = []
        for m in _PICK.finditer(body):
            (top if len(m.group(1).expandtabs()) == base else nested).append(m.group(2))
        out[head.group(1)] = (tuple(top), tuple(nested))
    return out


def _entry_picks(action: str, params: Iterable[str], target: str,
                 picks: dict[str, tuple[tuple[str, ...], tuple[str, ...]]]) -> tuple[str, ...]:
    """The picks an action-map entry names (`with …`): all of the action's, in order, when its target
    reads one of them (a pick made a parameter of the next version); none otherwise."""
    names, nested = picks.get(action, ((), ()))
    used = set(re.findall(r"[A-Za-z_][\w']*", target)) - set(params)
    if not used & set(names + nested):
        return ()
    if nested:
        raise ChainError(f'{action}: an action-map entry may name its picks only when all of them are at the '
                         'action\'s top level, not inside an `if`')
    return names


def _preserve(clauses: tuple[str, ...]) -> str:
    names = ', '.join(_ident(c) for c in clauses)
    return f'  preserve [{names}] from [{names}]'


_NAME = r'[A-Za-z_][\w.]*'
# `open A B` or `open A (x y)`, not `open … in`; the text kept whole.
_OPEN = re.compile(rf'^[ \t]*open[ \t]+((?!in\b){_NAME}(?:[ \t]+(?!in\b){_NAME})*(?:[ \t]*\([ \t]*{_NAME}(?:[ \t]+{_NAME})*[ \t]*\))?)'
                   r'[ \t]*(?:--.*)?$', re.M)


def model_opens(*texts: str) -> tuple[str, ...]:
    """The `open` commands of the versions' sources (`open A B`, `open A (x y)`; not `open … in`), each
    as written, in order: the step's map is elaborated with them, so it reads names as the models do."""
    out: list[str] = []
    for text in texts:
        for match in _OPEN.finditer(re.sub(r'/-.*?-/', '', text, flags=re.S)):
            clause = ' '.join(match.group(1).split())
            if clause not in out:
                out.append(clause)
    return tuple(out)


def render_step(name: str, kind: str, previous: Signature, new: Signature, m: StepMap,
                coupled_by: Iterable[str] = (),
                picks: dict[str, tuple[tuple[str, ...], tuple[str, ...]]] | None = None, *,
                property_clauses: tuple[str, ...] = (), opens: tuple[str, ...] = ()) -> str:
    """The `#chain_step` command of a simulation step (every kind but `add_ghost`). ``picks``: the
    previous version's (`action_picks`), which an entry may name. ``opens``: the `open` commands
    it is elaborated under (`model_opens`)."""
    if kind == 'add_ghost':
        raise ChainError('add_ghost is written by render_ghost')
    lines = [f'open {clause} in' for clause in opens]
    lines.append(f'#chain_step {_ident(name)} : {_ident(previous.module)} => {_ident(new.module)}')
    if property_clauses:
        lines.append(_preserve(property_clauses))
    # The alignment strategy determines the leaf names.
    strategy = ' align_conditions' if kind in ('modify_action', 'delete_field') else ''
    lines.append(f'  kind {kind}{strategy}')
    if m.sorts:
        lines.append('  sort_map ' + ', '.join(f'{e.key} := {e.value}' for e in m.sorts))
    lines.append('  state_map s => {')
    lines.append(',\n'.join(f'      {e.key} := {e.value}' for e in m.state) + ' }')
    if new.theory:
        lines.append('  theory_map th => {')
        lines.append(',\n'.join(f'      {e.key} := {e.value}' for e in m.theory) + ' }')
    coupled = [_ident(c) for c in coupled_by]
    if coupled:
        lines.append(f'  coupled_by [{", ".join(coupled)}]')
    lines.append('  action_map')
    for e in m.actions:
        params = previous.action(e.key) or ()
        named = _entry_picks(e.key, params, e.value, picks or {})
        given = f' with {" ".join(named)}' if named else ''
        lines.append(f'    {" ".join((e.key, *params))}{given} => {e.value}')
    return '\n'.join(lines) + '\n'


def render_ghost(name: str, previous: Signature, new: Signature, *,
                 property_clauses: tuple[str, ...] = ()) -> str:
    """The `#chain_ghost` command of an `add_ghost` step."""
    lines = [f'#chain_ghost {_ident(name)} : {_ident(previous.module)} => {_ident(new.module)}']
    if property_clauses:
        lines.append(_preserve(property_clauses))
    return '\n'.join(lines) + '\n'


def render_invariant(name: str, module: str, clauses: Iterable[str], after: Iterable[str] = ()) -> str:
    """The `#chain_invariant` command of a version's coupling batch, on top of the proved batches
    ``after`` (none: the command as it always was)."""
    cs = [_ident(c) for c in clauses]
    if not cs:
        raise ChainError('a coupling set needs at least one clause')
    deps = [_ident(a) for a in after]
    tail = f' after [{", ".join(deps)}]' if deps else ''
    return f'#chain_invariant {_ident(name)} : {_ident(module)} [{", ".join(cs)}]{tail}\n'


@dataclass(frozen=True)
class CloserAnswer:
    closer: str
    stage: str
    outcome: str
    message: str


@dataclass(frozen=True)
class Leaf:
    name: str
    closer: str | None
    ms: int
    goal: str = ''
    expectation: str = ''
    solver: str = ''
    stub: str = ''
    #: Why a proof attached for this leaf (`#chain_prove`, `@[chain_leaf]`) did not close it.
    proof_error: str = ''
    #: A residual's goal as `chain_prepare` leaves it: named hypotheses and the target, each line trimmed.
    prepared: str = ''

    closer_answers: tuple[CloserAnswer, ...] = ()
    premises_dropped: int = 0
    remaining_goals: tuple[str, ...] = ()
    proof_errors: tuple[str, ...] = ()
    proof_messages: tuple[str, ...] = ()
    source_conditions: tuple[str, ...] = ()
    target_conditions: tuple[str, ...] = ()

    @property
    def residual(self) -> bool:
        # `skipped`: a debugging run on some leaves only (`chain.onlyLeaves`) admitted it unattempted.
        return self.closer is None or self.closer == 'skipped'


@dataclass(frozen=True)
class Obligation:
    name: str
    leaves: tuple[Leaf, ...]
    failed: bool = False
    #: The obligation's split and leaves, in ms (not its statement's elaboration).
    ms: int = 0

    @property
    def residuals(self) -> list[Leaf]:
        return [leaf for leaf in self.leaves if leaf.residual]


def obligations(output: str) -> list[Obligation]:
    """The obligations a step command printed (one `chain_obligation` JSON line each)."""
    out = []
    for line in output.splitlines():
        line = re.sub(r'^.*?:\d+:\d+: (?:info|information): (?=\{)', '', line)
        if not line.startswith('{') or '"chain_obligation"' not in line:
            continue
        d = json.loads(line)
        leaves = tuple(Leaf(name=x['name'], closer=x.get('closer'), ms=int(x.get('ms', 0)), goal=x.get('goal', ''),
                            expectation=x.get('expectation', ''), solver=x.get('solver', ''), stub=x.get('stub', ''),
                            proof_error=x.get('proofError', '') or '', prepared=x.get('prepared', '') or '',
                            closer_answers=tuple(CloserAnswer(**answer) for answer in x.get('closerAnswers', ())),
                            premises_dropped=int(x.get('premisesDropped', 0)),
                            remaining_goals=tuple(x.get('remainingGoals', ())),
                            proof_errors=tuple(x.get('proofErrors', ())),
                            proof_messages=tuple(x.get('proofMessages', ())),
                            source_conditions=tuple(x.get('sourceConditions', ())),
                            target_conditions=tuple(x.get('targetConditions', ())))
                       for x in d.get('leaves', ()))
        out.append(Obligation(name=d['action'], leaves=leaves, failed=bool(d.get('failed', False)),
                              ms=int(d.get('ms', 0))))
    return out


def closer_counts(obs: Iterable[Obligation]) -> dict[str, int]:
    """Leaves by how they closed (`residual` for the rest)."""
    counts: dict[str, int] = {}
    for ob in obs:
        for leaf in ob.leaves:
            k = leaf.closer or 'residual'
            counts[k] = counts.get(k, 0) + 1
    return counts


_AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
_NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")


def acceptance(output: str, theorem: str) -> list[str]:
    """Why `#print axioms <theorem>`'s output rejects the chain (empty: accepted). Accepted means the
    theorem's axioms are among propext, Classical.choice and Quot.sound: `sorryAx` (a residual) or
    any other axiom rejects, and so does a missing audit."""
    for m in _NO_AXIOMS.finditer(output):
        if m.group(1) == theorem:
            return []
    for m in _AXIOMS.finditer(output):
        if m.group(1) != theorem:
            continue
        axioms = [a.strip() for a in m.group(2).split(',') if a.strip()]
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if 'sorryAx' in bad:
            return ['the proof has residuals (sorryAx)'] + [f'axiom {a}' for a in bad if a != 'sorryAx']
        return [f'axiom {a}' for a in bad]
    return [f'no axiom audit of {theorem}']


# ---------------------------------------------------------------------------------------------
# The version store: `chain/v<k>/Model.lean` (the snapshot, its module renamed `<Base>_v<k>`),
# `chain/v<k>/record.json` (the step that made it), `chain/steps/<Step>.lean`, `chain/state.json`.

#: Where the gate's certificate lives in the store: the head compiled under its own module name with its
#: clauses and VC theorems (`CheckerServer.chain_certificate`).
CERTIFICATE_DIR = 'certificate'
#: The certificate compile's whole Lean output, in `CERTIFICATE_DIR`.
CERTIFICATE_OUTPUT = 'certificate-output.txt'


#: Veil's parallel elaboration of a module's actions, for the versions the
#: store compiles: the same declarations as serial elaboration, on workers. Driver options, given on the
#: command line (`weak.`: ignored by a Veil without them), never in a version's text.
PARALLEL_OPTIONS = ('-Dweak.veil.experimental.parallelActionWP=true',
                    '-Dweak.veil.experimental.parallelActionDo=true')
#: Also, for the versions after version 0: no internal WP for actions no procedure calls. A version in the
#: store is only imported by step files (and version 0 by the gate's file, for the target's statement and
#: doesNotThrow); the head's hand proofs and its certificate compile its text afresh, without this.
SKIP_INTERNAL_OPTION = '-Dweak.veil.experimental.skipInternalActionWP=true'


def version_options(k: int) -> tuple[str, ...]:
    """The Lean options of version ``k``'s compile (`PARALLEL_OPTIONS`, `SKIP_INTERNAL_OPTION`)."""
    return PARALLEL_OPTIONS + ((SKIP_INTERNAL_OPTION,) if k > 0 else ())


class Runner:
    """How the store runs Lean (injected; the tests give a fake one)."""

    def compile(self, source: Path, module: str, options: tuple[str, ...] = (), into: Path | None = None) -> str:
        """Compile a version or a step to its module (its `.olean` where the files after it import it;
        into ``into`` when given), with Lean ``options``; the output."""
        raise NotImplementedError

    def compile_model(self, source: Path, module: str, options: tuple[str, ...] = ()) -> str:
        """Compile a chain version or a support module, checking for proof gaps."""
        return self.compile(source, module, options)

    def run(self, source: Path) -> str:
        """Elaborate a step file; its output (the obligations' JSON lines, the audit)."""
        raise NotImplementedError

    def with_first(self, directory: Path) -> Runner:
        """This runner with ``directory`` first on Lean's path (the gate's certificate in place of the
        store's head version); a runner with no path of its own is itself."""
        return self


class LeanRunner(Runner):
    """Lean in this checkout: a version compiled to `<root>/build/<module>.olean`, a file run with
    that directory on the path (`lake lean`, which loads the solver). Every run is confined to
    `root`: the versions are the agent's edits."""

    def __init__(self, root: Path, *, timeout: int = 3600, first: Path | None = None,
                 deadline: float | None = None) -> None:
        # The real path: the confinement compares real paths (a temporary directory is often reached
        # through a link).
        self.root, self.timeout = root.resolve(), timeout
        self.build = self.root / 'build'
        self.first = first.resolve() if first is not None else None
        self.deadline = deadline
        self._lake_environment: dict[str, Any] | None = None

    def with_first(self, directory: Path) -> Runner:
        runner = LeanRunner(self.root, timeout=self.timeout, first=directory, deadline=self.deadline)
        runner._lake_environment = self._lake_environment
        return runner

    def _command(self, argv: list[str], workspace: Path, env: dict[str, str],
                 timeout: int) -> tuple[list[str], dict[str, str]]:
        """Reuse Lake's workspace environment across this runner's commands."""
        import shlex

        from inveil import lake_setup
        from inveil.lean import VeilCancelledError, VeilRunnerError, VeilTimeoutError

        dirs = [str(self.build)] if self.first is None else [str(self.first), str(self.build)]
        if lake_setup.enabled():
            try:
                if self._lake_environment is None:
                    self._lake_environment = lake_setup.environment(workspace, timeout=timeout)
            except VeilCancelledError:
                raise
            except VeilTimeoutError as exc:
                # The environment probe's partial stdout may include inherited variables.
                raise VeilTimeoutError('timed out preparing the Lake environment') from exc
            except (OSError, VeilRunnerError):
                # The template cache may be unavailable, for example in a read-only checkout.
                pass
            else:
                env = lake_setup.apply(self._lake_environment, env)
                env['LEAN_PATH'] = os.pathsep.join((*dirs, env.get('LEAN_PATH', os.environ.get('LEAN_PATH', ''))))
                if argv[0] == 'lean':
                    argv = [env['LEAN'], *argv[1:]]
                return argv, env

        command = ' '.join(shlex.quote(a) for a in argv)
        path = shlex.quote(os.pathsep.join(dirs))
        return ['lake', 'env', 'sh', '-c', f'LEAN_PATH={path}:"$LEAN_PATH" {command}'], env

    def _sh(self, argv: list[str]) -> tuple[str, str]:
        """Run a Lean or Lake command in the store's sandbox and collect its obligation reports."""
        from inveil.lean import VeilTimeoutError, repository_root, run_command

        timeout = self.timeout
        if self.deadline is not None:
            timeout = min(timeout, int(self.deadline - time.monotonic()))
            if timeout < 1:
                return '', f'\n{STOPPED}: the prover assignment ran out of time\n'
        self.build.mkdir(parents=True, exist_ok=True)
        workspace = repository_root()
        # smgmt launches the cvc5 CLI from the same release Veil already downloads for its library.
        system = {'Darwin': 'macOS', 'Linux': 'Linux'}.get(platform.system())
        arch = 'x86_64' if platform.machine() == 'x86_64' else 'arm64'
        solver_bin = workspace / '.lake' / 'packages' / 'cvc5' / f'cvc5-{system}-{arch}-static' / 'bin'
        path = os.environ.get('PATH', os.defpath)
        env = {'PATH': os.pathsep.join((str(solver_bin), path))} if solver_bin.is_dir() else {}
        # Each obligation's line is appended to a report file of this run as it ends (`emitLine`), not
        # printed when the command ends: a stopped run keeps the ones that finished, and Lean's own
        # output cannot cut into them. Under the store (the driver's), a fresh name per run.
        reports = self.root / 'tmp'
        reports.mkdir(parents=True, exist_ok=True)
        report = reports / f'report-{uuid.uuid4().hex}.jsonl'
        env['INVEIL_CHAIN_REPORT'] = str(report)
        end = time.monotonic() + timeout
        try:
            command, env = self._command(argv, workspace, env, timeout)
            remaining = math.ceil(end - time.monotonic())
            if remaining <= 0:
                raise VeilTimeoutError('no time left after preparing the Lake environment')
            # Send a Unix timestamp across processes. Lean converts it to its own monotonic clock.
            margin = min(30, remaining / 10)
            env['INVEIL_CHAIN_DEADLINE_MS'] = str(int((time.time() + end - time.monotonic() - margin) * 1000))
            done = run_command(command, cwd=workspace, timeout=remaining, env=env, confine=[self.root])
            stdout, stderr = done.stdout, done.stderr
        except VeilTimeoutError as exc:
            # What it printed before it was stopped, and the stop: a step reports the obligations that
            # finished, and the stop as a residual.
            stdout, stderr = exc.stdout, f'{exc.stderr}\n{STOPPED}: {exc}\n'
        finally:
            lines = report.read_text(errors='replace') if report.is_file() else ''
            report.unlink(missing_ok=True)
        return lines + stdout, stderr

    def compile(self, source: Path, module: str, options: tuple[str, ...] = (), into: Path | None = None) -> str:
        """Lake's setup for the file (its imports' artifacts, and the solver's plugin that a version
        proving its VCs needs) under the module's own name (Lake's is `_unknown`, under which two
        versions' private names clash), then `lean` with it, the source's directory as its root (a
        chain lives outside this checkout). The module goes to the build directory, or to ``into``."""
        out_dir = into.resolve() if into is not None else self.build
        out_dir.mkdir(parents=True, exist_ok=True)
        setup_text, err = self._sh(['lake', 'setup-file', str(source)])
        try:
            setup = json.loads(setup_text)
        except json.JSONDecodeError:
            return f'error: no Lake setup for {source}\n{setup_text[-2000:]}{err[-2000:]}'
        setup['name'] = module
        setup_path = out_dir / f'{module}.setup.json'
        setup_path.write_text(json.dumps(setup))
        out, err = self._sh(['lean', f'--root={source.parent}', '--setup', str(setup_path), *options,
                             '-o', str(out_dir / (module + '.olean')), str(source)])
        return out + err

    def compile_model(self, source: Path, module: str, options: tuple[str, ...] = ()) -> str:
        artifact = self.build / f'{module}.olean'
        artifact.unlink(missing_ok=True)
        audited = False
        try:
            output = self.compile(source, module, options)
            if lean_errors(output) or run_stopped(output) or 'must be contained' in output:
                return output
            if not artifact.is_file():
                return f'error: Lean produced no module for {source}\n{output}'
            # Audit the resulting module. Lean compiles the original file, so its diagnostics
            # retain their source path and line numbers.
            audit = self.root / 'tmp' / f'{module}.audit.lean'
            audit.parent.mkdir(parents=True, exist_ok=True)
            audit.write_text(f'import VeilChain.Audit\nimport {module}\n#chain_no_sorry {module}\n')
            result = self.run(audit)
            if lean_errors(result) or run_stopped(result):
                return result
            audited = f'chain version audit passed: {module}' in result.splitlines()
            if not audited:
                return f'error: no axiom audit result for {module}\n{result}'
            return output
        finally:
            if not audited:
                artifact.unlink(missing_ok=True)

    def run_leaf(self, source: Path, timeout: int, beam: BeamAttempts | None) -> str:
        from .lean import module_path_env, repository_root
        from .proof_beam import BeamError

        end = time.monotonic() + min(timeout, self.timeout)
        if beam is not None:
            folders = (self.first, self.build) if self.first is not None else (self.build,)
            text = source.read_text()
            try:
                messages = beam.messages(text, root=repository_root(), env=module_path_env(*folders),
                                         end=end, offset=0, goal_lines=len(text.splitlines()), timing={})
            except BeamError:
                # The chain can also run on installations without the optional Beam executable.
                pass
            except TimeoutError:
                return f'{STOPPED}: Lean Beam timed out'
            else:
                return '\n'.join(
                    f"{source.name}:{msg['line'] or 1}:{msg['column']}: {msg['severity']}: {msg['text']}"
                    for msg in messages)
        remaining = int(end - time.monotonic())
        if remaining < 1:
            return f'{STOPPED}: leaf check timed out'
        return LeanRunner(self.root, timeout=remaining, first=self.first).run(source)

    def run(self, source: Path) -> str:
        out, err = self._sh(['lake', 'lean', str(source)])
        return out + err


#: A leaf an attachment names: `#chain_prove "<leaf>"`, `@[chain_leaf "<leaf>"]`.
_ATTACHED = re.compile(r'(?:#chain_prove|@\[chain_leaf)\s+"([^"]+)"')
#: The goal's tail and an error kept in a residual's short form (`chain_tools.residuals`).
GOAL_TAIL, ERROR_HEAD = 400, 400


#: The first line of any Lean message (error, warning or information), which ends the one before it.
_LEAN_MESSAGE = re.compile(r'^\S[^\n]*:\d+:\d+: (error|warning|info(?:rmation)?)(?:\([^)]+\))?: ')

#: How much of each Lean error a residual keeps.
LEAN_ERROR_CHARS = 3000


#: The line a run stopped at its time or memory limit ends with (`LeanRunner`): an `error:`, so that a
#: version's compile that was stopped is refused as one that failed.
STOPPED = 'error: the Lean run was stopped'


def run_stopped(output: str) -> list[dict[str, Any]]:
    """The stop of a run that reached its limit, as a residual (`<file>/stopped`): the obligations it
    printed before are reported with their leaves; the others are not known."""
    at = output.rfind(STOPPED)
    if at < 0:
        return []
    found = len(obligations(output))
    return [{'name': 'stopped', 'expectation': "the step's Lean run ends within its limit", 'solver': '', 'stub': '',
             'goal': '', 'prepared': '',
             'proof_error': f'{output[at:].strip()[:1000]} ({found} obligation(s) reported before it; the others were '
                            'not finished)'}]


def lean_messages(output: str) -> list[tuple[str, str]]:
    """Lean diagnostics with their continuation lines, outside the chain's JSON reports."""
    messages: list[tuple[str, str]] = []
    current: list[str] = []
    severity = ''
    for line in output.splitlines():
        match = _LEAN_MESSAGE.match(line)
        if line.startswith(('{', 'error:')) or match:
            if current:
                messages.append((severity, '\n'.join(current).rstrip()))
            severity = match[1] if match else 'error'
            report = match and line[match.end():].startswith('{') and '"chain_obligation"' in line
            current = [line] if (match or line.startswith('error:')) and not report and not line.startswith(STOPPED) else []
        elif current:
            current.append(line)
    if current:
        messages.append((severity, '\n'.join(current).rstrip()))
    return messages


def lean_errors(output: str) -> list[dict[str, Any]]:
    """Lean's errors in a step file's output, outside the obligations' JSON lines, each as a residual
    (`<file>/error`): a declaration of the agent's attachments that does not elaborate is added with
    `sorry`, so a leaf it closes would close, and the step with it, on an unproved fact. Each error with
    its continuation lines (the type a failed instance search was for, say); an error repeated word for
    word is one residual, with its count."""
    counts: dict[str, int] = {}
    for severity, message in lean_messages(output):
        if severity == 'error':
            counts[message] = counts.get(message, 0) + 1
    return [{'name': 'error', 'expectation': 'the step file elaborates without errors', 'solver': '', 'stub': '',
             'goal': '', 'prepared': '',
             'proof_error': (f'({n} times) ' if n > 1 else '') + m[:LEAN_ERROR_CHARS]} for m, n in counts.items()]


def residual_entry(leaf: Leaf) -> dict[str, Any]:
    """A residual as the step record keeps it (in full: its goal, the solvers' answers, its stub)."""
    return {'name': leaf.name, 'ms': leaf.ms,
            **({'closer_answers': [vars(answer) for answer in leaf.closer_answers]} if leaf.closer_answers else {}),
            **({'premises_dropped': leaf.premises_dropped} if leaf.premises_dropped else {}), 'expectation': leaf.expectation, 'solver': leaf.solver,
            'stub': leaf.stub, 'goal': leaf.goal, 'proof_error': leaf.proof_error, 'prepared': leaf.prepared,
            **({'source_conditions': leaf.source_conditions} if leaf.source_conditions else {}),
            **({'target_conditions': leaf.target_conditions} if leaf.target_conditions else {})}


#: A leaf that took at least this long (ms) is listed by name in the step record's timings.
SLOW_LEAF_MS = 1000


def timings(obs: Iterable[Obligation]) -> list[dict[str, Any]]:
    """Where a step's time went, slowest obligation first: each obligation's time, its leaves' total,
    and each leaf that took `SLOW_LEAF_MS` or more, with the closer that closed it (none: a residual)."""
    out = []
    for ob in obs:
        slow = sorted((leaf for leaf in ob.leaves if leaf.ms >= SLOW_LEAF_MS), key=lambda leaf: -leaf.ms)
        out.append({'obligation': ob.name, 'ms': ob.ms, 'leaves': len(ob.leaves),
                    'leaves_ms': sum(leaf.ms for leaf in ob.leaves),
                    'slow': [{'name': leaf.name, 'closer': leaf.closer, 'ms': leaf.ms} for leaf in slow]})
    return sorted(out, key=lambda t: -t['ms'])


def leaf_attachments(text: str) -> dict[str, str]:
    """The last tactic (or the tagged theorem) saved for each leaf."""
    classes = lex(text).classes
    theorems: dict[str, str] = {}
    tactics: dict[str, str] = {}
    for match in _ATTACHED.finditer(text):
        start = match.start()
        if classes[start] != CODE:
            continue
        end_of_line = text.find('\n', match.end())
        if end_of_line == -1:
            end_of_line = len(text)
        is_tactic = match[0].startswith('#chain_prove')
        end = end_of_line
        if not is_tactic and text[match.end():end_of_line].strip() == ']':
            # A theorem can start on the line after its attribute.
            end = text.find('\n', end + 1)
            if end == -1:
                end = len(text)
        while end < len(text):
            next_end = text.find('\n', end + 1)
            if next_end == -1:
                next_end = len(text)
            line = text[end + 1:next_end]
            if line and not line[0].isspace():
                break
            end = next_end
        (tactics if is_tactic else theorems)[match[1]] = text[start:end].rstrip()
    return {**theorems, **tactics}


def attached_statuses(attachments: str, obs: Iterable[Obligation]) -> list[dict[str, Any]]:
    """Each leaf the agent attached a proof for, with what became of it: `closed` (by the proof),
    `failed` (with the proof's error: the leaf stayed residual, or another closer took it first), or
    `no such leaf` (the step has no leaf of that name: the proof was not used)."""
    leaves = {leaf.name: leaf for ob in obs for leaf in ob.leaves}
    out: list[dict[str, Any]] = []
    classes = lex(attachments).classes
    for name in dict.fromkeys(match[1] for match in _ATTACHED.finditer(attachments) if classes[match.start()] == CODE):
        leaf = leaves.get(name)
        if leaf is None:
            out.append({'leaf': name, 'status': 'no such leaf'})
        elif leaf.closer == 'proof':
            out.append({'leaf': name, 'status': 'closed'})
        elif leaf.residual:
            out.append({'leaf': name, 'status': 'failed',
                        'error': (leaf.proof_error or 'the proof did not close the leaf')[:ERROR_HEAD]})
        else:
            out.append({'leaf': name, 'status': f'closed by {leaf.closer} (the proof was not needed)'})
    return out


def relative_obligations(obs: Iterable[Obligation], name: str) -> list[Obligation]:
    return [replace(ob, leaves=tuple(replace(leaf, name=leaf.name.removeprefix(name + '/'))
                                     for leaf in ob.leaves)) for ob in obs]


@dataclass(frozen=True)
class StepProofPlan:
    """The exact generated command and imports for a step's frozen version pair and map."""

    imports: tuple[str, ...]
    command: str
    trusted: bool
    preserve: bool = False

    def audit(self, name: str, kind: str) -> tuple[str, ...]:
        main = 'covers' if kind == 'add_ghost' else 'simulation'
        theorems = [f'{name}.{main}']
        if self.trusted:
            theorems.append(f'{name}.trusted')
        if self.preserve:
            theorems.append(f'{name}.propertyTransport')
        return tuple(theorems)

    def render(self, version: int, name: str, kind: str, proofs: str, *, leaf: str | None = None,
               inspect: bool = False) -> str:
        keyword = '#chain_ghost' if kind == 'add_ghost' else '#chain_step'
        # Only the generated declaration name changes. The remaining command is the saved map verbatim.
        head, separator, body = self.command.partition(' : ')
        scope = head[:head.index(keyword)] if keyword in head else ''  # `open … in`
        command = f'{scope}{keyword} {name}{separator}{body}'
        return render_proof_command(self.imports, f'Step_{version}', proofs, command, name,
                                    self.audit(name, kind), leaf=leaf, inspect=inspect)


@dataclass
class StepRecord:
    version: int
    step: str
    kind: str
    map: dict[str, Any]
    counts: dict[str, int]
    residuals: list[dict[str, Any]]
    closed: bool
    #: Each proof the agent attached for a leaf: the leaf, and whether it closed it, failed (with the
    #: error), or named no leaf of the step.
    attached: list[dict[str, Any]] = field(default_factory=list)
    #: Where the step's time went (`timings`).
    timings: list[dict[str, Any]] = field(default_factory=list)
    #: The coupling batches of the source version the step is linked with: a list (one name, a set of
    #: the older format, in records written before batches).
    coupling: str | list[str] | None = None
    proof_plan: StepProofPlan | None = None
    attempts: list[dict[str, Any]] = field(default_factory=list)
    size_estimates: list[dict[str, Any]] = field(default_factory=list)

    @property
    def needs_instance_edit(self) -> bool:
        """Only instance laws can be repaired by a prover. Defer even those if the model differs."""
        if self.kind not in ('abstract_type', 'edit_declarations') or self.closed:
            return False
        leaves = [row['name'] for row in self.residuals if row['name'] != f'{self.step}/error']
        return not leaves or any(not name.startswith(f'{self.step}/assumptions/') for name in leaves)

    def to_json(self) -> dict[str, Any]:
        result = {'version': self.version, 'step': self.step, 'kind': self.kind, 'map': self.map,
                  'counts': self.counts, 'residuals': self.residuals, 'closed': self.closed,
                  'attached': self.attached, 'timings': self.timings, 'coupling': self.coupling}
        if self.size_estimates:
            result['size_estimates'] = self.size_estimates
        if self.proof_plan is not None:
            plan = self.proof_plan
            result.update(proof_plan={'imports': plan.imports, 'command': plan.command,
                                      'trusted': plan.trusted, 'preserve': plan.preserve},
                          attempts=self.attempts)
        return result


@dataclass(frozen=True)
class CouplingSet:
    name: str
    version: int
    clauses: tuple[str, ...]
    legacy: bool = False
    audited: bool = False
    #: The proved batches of the version this batch is on top of, fixed when it was added (its leaves
    #: have their clauses at the pre-state). A record without it is a set of the older format: none.
    after: tuple[str, ...] = ()

    @classmethod
    def from_json(cls, record: dict[str, Any]) -> CouplingSet:
        return cls(record['name'], record['version'], tuple(record['clauses']), audited=record.get('audited', False),
                   after=tuple(record.get('after', ())))

    def to_json(self) -> dict[str, Any]:
        out: dict[str, Any] = {'name': self.name, 'version': self.version, 'clauses': list(self.clauses)}
        if self.after:
            out['after'] = list(self.after)
        return out


@dataclass(frozen=True)
class Link:
    """A step on the path to the head, with the coupling batches of its source version it is linked
    with; ``listed``: the composition names them as a list (`S with [C…]`), else as one set (`S with C`,
    a record of the older format)."""
    step: str
    batches: tuple[CouplingSet, ...] = ()
    listed: bool = False

    def render(self) -> str:
        if not self.batches:
            return self.step
        if self.listed:
            return f'{self.step} with [{", ".join(c.name for c in self.batches)}]'
        return f'{self.step} with {self.batches[0].name}'


#: The per-leaf results of every coupling batch the store compiled, proved or pending, kept after undo:
#: what a batch added later carries (`Store.carry_for`).
COUPLING_RESULTS = 'coupling-results.json'


@dataclass(frozen=True)
class Carry:
    """Earlier results a batch's leaves re-check first, by content key (`action|clause|path key`): a
    closer to run alone, or a hand proof to run as written. ``sources``: each key's result record."""
    closers: dict[str, str] = field(default_factory=dict)
    proofs: dict[str, str] = field(default_factory=dict)
    sources: dict[str, str] = field(default_factory=dict)

    def render_proofs(self) -> str:
        blocks = [f'#chain_prove_key {json.dumps(key, ensure_ascii=False)} by\n{indent(dedent(proof).strip(), "  ")}'
                  for key, proof in self.proofs.items()]
        return '\n\n'.join(blocks)

    def option(self) -> str | None:
        if not self.closers:
            return None
        lines = '\n'.join(f'{key}={closer}' for key, closer in self.closers.items())
        return f'set_option chain.carryClosers {json.dumps(lines, ensure_ascii=False)} in'


def render_coupling(coupling: CouplingSet, module: str, namespace: str, proofs: str,
                    *, leaf: str | None = None, inspect: bool = False,
                    dependency_modules: Iterable[str] = (), carry: Carry | None = None) -> str:
    """Compile the set, or replay one leaf in its enclosing obligation for feedback. A batch on top of
    others imports their modules (``dependency_modules``); ``carry``: earlier results its leaves
    re-check first."""
    options: list[str] = []
    if carry is not None and leaf is None:
        carried = carry.render_proofs()
        if carried:
            proofs = carried + ('\n\n' + proofs if proofs.strip() else '')
        if (option := carry.option()) is not None:
            options.append(option)
    return render_proof_command((module, *dependency_modules, 'VeilChain.Audit'), namespace, proofs,
                                render_invariant(coupling.name, module, coupling.clauses, coupling.after),
                                coupling.name, (coupling.name,), leaf=leaf, inspect=inspect, options=options)


def render_proof_command(imports: Iterable[str], namespace: str, proofs: str, command: str,
                         name: str, audits: Iterable[str], *, leaf: str | None = None, inspect: bool = False,
                         options: Iterable[str] = ()) -> str:
    """Elaborate a full proof or filter the command to one leaf in its own obligation."""
    parts = [f'import {module}' for module in imports]
    if leaf is not None:
        parts.extend(['import Mathlib.Tactic.Linter.UnusedTactic', 'import Batteries.Linter.UnreachableTactic'])
    parts.extend(['', 'set_option veil.smt.trust false', ''])
    if leaf is not None:
        # Lean's tactic linters do not see the later execution of syntax saved by #chain_prove.
        parts.extend(['set_option linter.unusedTactic false', 'set_option linter.unreachableTactic false', ''])
    if proofs.strip():
        parts.extend([f'namespace {namespace}', proofs.rstrip(), f'end {namespace}', f'open {namespace}', ''])
    parts.append('set_option chain.relativeProofNames true in')
    if leaf is not None:
        action = leaf.split('/', 1)[0]
        parts.extend([f'set_option chain.only {json.dumps(action, ensure_ascii=False)} in',
                      f'set_option chain.onlyLeaves {json.dumps(name + "/" + leaf, ensure_ascii=False)} in',
                      'set_option chain.proofOnly true in'])
        if inspect:
            parts.append('set_option chain.inspectLeaf true in')
    parts.extend(options)
    parts.append(command.rstrip())
    if leaf is None:
        parts.extend(f'#chain_audit {theorem}' for theorem in audits)
    return '\n'.join(parts) + '\n'


COUPLING_LEAF = re.compile(r'[^/]+/[0-9]+/[^/]+')
STEP_LEAF = re.compile(r'[^/]+/[0-9]+(?:\.[01])*/[^/]+|(?:assumptions|ghost_theory|property)/[^/]+')
_GOAL_FEEDBACK = '-- Generated feedback'
_GOAL_SHARED = '-- Shared leaf context'
_GOAL_LEAF = '-- Leaf '
_GOAL_DETAIL = '-- | '
_GOAL_INTENT = '-- Step intent'
_GOAL_PROGRESS = '-- Prover progress'


def _goal_comments(lines: str) -> list[str]:
    return [_GOAL_DETAIL + line for line in lines.splitlines()]


_CLOSER_ANSWER = re.compile(r'^([a-z_]+)(?: \(at ([^)\n]+)\))?(?: \[([^\]\n]*)\])?:[ \t]*(.*)$', re.M)
_SOLVER_ORDER = {'smt': 0, 'smgmt': 0, 'native': 1}
_SOLVER_OUTCOME_ORDER = {'reconstruction failed': 0, 'sat': 1, 'unknown': 2, 'timeout': 3,
                         'not attempted': 5}


def closer_answers(row: dict[str, Any]) -> list[CloserAnswer]:
    """Read both current reports and persisted records with a multiline solver string."""
    if records := row.get('closer_answers'):
        answers = [CloserAnswer(**record) for record in records]
    else:
        solver = row.get('solver', '').strip()
        matches = list(_CLOSER_ANSWER.finditer(solver))
        answers = []
        for i, match in enumerate(matches):
            name, stage, note, headline = match.groups()
            if name == 'veil_smt':
                name, stage = 'smt', stage or 'solver'
            end = matches[i + 1].start() if i + 1 < len(matches) else len(solver)
            message = solver[match.start(4):end].strip() if name in _SOLVER_ORDER else headline.strip()
            outcome = note or ''
            if message.startswith('not attempted:'):
                outcome, message = 'not attempted', message.removeprefix('not attempted:').strip()
            cap = 320 if name in _SOLVER_ORDER else 120
            if len(message) > cap:
                message = message[:cap - 1] + '…'
            answers.append(CloserAnswer(name, stage or '', outcome, message))
        if not answers and solver:
            answers = [CloserAnswer('', '', '', solver)]
    return sorted(answers, key=lambda answer: (
        _SOLVER_ORDER.get(answer.closer, len(_SOLVER_ORDER)),
        _SOLVER_OUTCOME_ORDER.get(answer.outcome, 4),
        answer.closer != 'smt',
        answer.stage != 'solver with unpruned premises',
    ))


def closer_lines(row: dict[str, Any]) -> list[str]:
    return [f'{a.closer}{f" (at {a.stage})" if a.stage else ""}: '
            f'{f"{a.outcome}: " if a.outcome else ""}{a.message}'.rstrip(': ')
            if a.closer else a.message for a in closer_answers(row)]


def _goal_context(text: str) -> tuple[list[str], str]:
    """Separate Lean's printed local declarations from its target, preserving multiline types."""
    context, marker, target = text.partition('\n⊢')
    if not marker:
        return [], text
    blocks: list[str] = []
    for line in context.splitlines():
        if line.startswith(' ') and blocks:
            blocks[-1] += '\n' + line
        else:
            blocks.append(line)
    return blocks, '⊢' + target


def _shared_goal_context(rows: list[dict[str, Any]]) -> list[str]:
    if len(rows) < 2:
        return []
    contexts = [_goal_context(row.get('prepared') or row.get('goal', ''))[0] for row in rows]
    common = set(contexts[0]).intersection(*contexts[1:])
    path_local = re.compile(r'(?:hguard|hpick|hcond|hyp)(?:_?\d|$)')
    shared = []
    for block in contexts[0]:
        line = block.split('\n', 1)[0]
        names, separator, _ = line.partition(' :')
        if (block in common and separator and not line.startswith(('…', 'case '))
                and not any(path_local.match(name) for name in names.split())):
            shared.append(block)
    return shared


def _goal_details(row: dict[str, Any], *, full: bool = False, shared: frozenset[str] = frozenset()) -> list[str]:
    def local_context(text: str) -> str:
        if not shared:
            return text
        context, target = _goal_context(text)
        return '\n'.join([*(block for block in context if block not in shared), target])

    prepared = row.get('prepared', '')
    original = row.get('goal', '')
    title = 'After chain_prepare' if prepared else 'Goal before preparation'
    lines = [row.get('expectation', ''), '', title, local_context(prepared or original) or '(Lean did not report a goal)']
    if full and prepared and original:
        lines.extend(['', 'Goal before preparation', local_context(original)])
    if dropped := row.get('premises_dropped', 0):
        lines.append(f'Hypotheses dropped by chain_prepare: {dropped}')
    source = row.get('source_conditions', ())
    target = row.get('target_conditions', ())
    if source or target:
        lines.extend(['', 'Source branch conditions', *(source or ['(none)'])])
        if target:
            lines.extend(['Additional target branch conditions', *target])
        else:
            lines.append('The target needed no additional branch split.')
    lines.extend(['', 'Automatic closers', '\n'.join(closer_lines(row)) or '(no answer reported)'])
    if error := row.get('proof_error'):
        lines.extend(['', 'Latest proof error', error])
    if full:
        if stub := row.get('stub'):
            lines.extend(['', 'Proof stub', stub])
        if 'ms' in row:
            lines.extend(['', f'Elapsed: {row["ms"]} ms'])
    return _goal_comments('\n'.join(lines))


def _goal_section(text: str, heading: str) -> str:
    _, found, tail = ('\n' + text).partition('\n' + heading + '\n')
    lines = []
    if found:
        for line in tail.splitlines():
            if not line.startswith(_GOAL_DETAIL):
                break
            lines.append(line.removeprefix(_GOAL_DETAIL))
    return '\n'.join(lines)


def _set_goal_section(text: str, heading: str, content: str) -> str:
    old = _goal_section(text, heading)
    marker = heading + '\n'
    if old:
        text = text.replace(marker + '\n'.join(_goal_comments(old)) + '\n\n', '', 1)
    if not content:
        return text
    index = text.find(_GOAL_FEEDBACK + '\n')
    if index < 0:
        index = 0
    section = '\n'.join([heading, *_goal_comments(content), '', ''])
    return text[:index] + section + text[index:]


def goal_intent(text: str) -> str:
    return _goal_section(text, _GOAL_INTENT)


def goal_prover_progress(text: str, content: str) -> str:
    return _set_goal_section(text, _GOAL_PROGRESS, content)


def _goal_tactic_stub(name: str) -> list[str]:
    return [f'-- #chain_prove {json.dumps(name, ensure_ascii=False)} by',
            '--   chain_prepare', '--   <write your tactic here>']


def step_goal_file(row: dict[str, Any]) -> str:
    """A recorded step residual in the same goal-file format as a coupling leaf."""
    name = row['name']
    heading = _GOAL_LEAF + ' '.join(name.splitlines())
    lines = ['-- Recorded diagnostics for this residual.', '', heading, *_goal_details(row, full=True)]
    return '\n'.join(lines) + '\n'


def goal_file(text: str, residuals: list[dict[str, Any]], *, step: bool = False, intent: str = '') -> str:
    """Refresh generated diagnostics by leaf, keeping the agent's lemmas and tactics verbatim."""
    kind = 'step' if step else 'coupling set'
    tools = 'step' if step else 'coupling'
    leaf_pattern = STEP_LEAF if step else COUPLING_LEAF
    if not text:
        text = f"""\
-- Complete this {kind} with kernel-checked Lean proofs.
-- Add shared helper lemmas here. They are compiled in the {kind}'s namespace.
-- For a leaf below, uncomment its #chain_prove block and replace the placeholder.
-- Start with chain_prepare to get the hypotheses and target shown in the comments.
-- Use inspect=true in check_{tools}_leaf to see the goal after a tactic prefix.
-- Check a complete tactic, then submit the file with submit_{tools}_proof.
-- Lines beginning with '-- | ' are refreshed after submission.

-- Shared helper lemmas go here.

-- Generated feedback
"""
    leaves = {row['name']: row for row in residuals if leaf_pattern.fullmatch(row['name'])}
    feedback = ['\n'.join(filter(None, (row['name'], row.get('expectation'), *closer_lines(row), row.get('proof_error'))))
                for row in residuals if not leaf_pattern.fullmatch(row['name'])]

    shared = _shared_goal_context(list(leaves.values()))
    shared_set = frozenset(shared)
    context_header = [_GOAL_SHARED, *_goal_comments(
        'Every leaf context below includes these declarations.\n' + '\n'.join(shared)), _GOAL_DETAIL] if shared else []

    out: list[str] = []
    refreshing = False
    for line in text.rstrip('\n').split('\n'):
        if refreshing and line.startswith(_GOAL_DETAIL):
            continue
        if line == _GOAL_SHARED:
            refreshing = True
            continue
        if context_header and (line == _GOAL_FEEDBACK or line.startswith(_GOAL_LEAF)):
            out.extend(context_header)
            context_header = []
        out.append(line)
        refreshing = line == _GOAL_FEEDBACK or line.startswith(_GOAL_LEAF)
        if line == _GOAL_FEEDBACK:
            out.extend(_goal_comments('\n\n'.join(feedback)))
            feedback = []
        elif line.startswith(_GOAL_LEAF):
            row = leaves.pop(line.removeprefix(_GOAL_LEAF), None)
            if row is not None:
                out.extend(_goal_details(row, full=step, shared=shared_set))
    if feedback:
        out.extend(['', _GOAL_FEEDBACK, *_goal_comments('\n\n'.join(feedback))])
    out.extend(context_header)
    for name, row in sorted(leaves.items()):
        out.extend(['', _GOAL_LEAF + name, *_goal_details(row, full=step, shared=shared_set), *_goal_tactic_stub(name)])
    return _set_goal_section('\n'.join(out) + '\n', _GOAL_INTENT, intent)


_COUPLED_BY = re.compile(r'^  coupled_by \[([^\]\n]+)\][ \t]*$', re.M)
_COUPLING_COMMAND = re.compile(r'^#chain_invariant (\S+) : (\S+) \[([^\]\n]+)\][ \t]*$', re.M)


def coupling_proved(output: str, *, audit: str | None = None) -> bool:
    obs = obligations(output)
    if not obs or any(ob.failed or ob.residuals for ob in obs) or lean_errors(output) or run_stopped(output):
        return False
    return audit is None or not verdict(output, nonce='', theorems=[audit]).rejected


_MODULE = re.compile(r'^veil module (\S+)[ \t]*$', re.M)


#: A state field's declaration, a ghost definition, a trusted clause (each a block: the line and its
#: indented continuation lines).
_FIELD = re.compile(r'^(individual|relation|function)\s+(\w+)')
_GHOST_DEF = re.compile(r'^(?:theory\s+)?ghost\s+(?:relation|function)\s+(\w+)')
_TRUSTED = re.compile(r'^trusted\s+invariant\s*\[(\w+)\]')
_IDENT = re.compile(r"[A-Za-z_][\w']*")


def _blocks(text: str) -> list[str]:
    """The model's top-level declarations, each with its indented continuation lines, comments dropped
    and whitespace collapsed (so that layout is not a difference)."""
    out: list[list[str]] = []
    for line in text.splitlines():
        code = line.split('--', 1)[0].rstrip()
        if not code.strip():
            continue
        if code[:1].isspace() and out:
            out[-1].append(code)
        else:
            out.append([code])
    return [' '.join(' '.join(b).split()) for b in out]


def trusted_problems(original: str, version: str) -> list[str]:
    """How `version` fails to keep version 0's (`original`'s) trusted clauses: each must be there with
    the same name and text, and so must every state field it reads (same name and type) and every ghost
    definition it reads (same text, and in turn its fields). The step's Lean obligation (`R.trusted`:
    the maps carry the clauses) then holds by the copies. Empty when it keeps them."""
    blocks = _blocks(original)
    kept = set(_blocks(version))
    fields = {m.group(2): b for b in blocks if (m := _FIELD.match(b))}
    ghosts = {m.group(1): b for b in blocks if (m := _GHOST_DEF.match(b))}
    problems: list[str] = []
    for clause in blocks:
        m = _TRUSTED.match(clause)
        if not m:
            continue
        name = m.group(1)
        if clause not in kept:
            problems.append(f'the trusted clause `{name}` of version 0 is not in the new version as it is '
                            f'(`{clause}`): every version keeps the target\'s trusted clauses verbatim')
        seen: set[str] = set()
        todo = [clause]
        while todo:
            text = todo.pop()
            for ident in sorted(set(_IDENT.findall(text))):
                if ident in seen:
                    continue
                seen.add(ident)
                if ident in fields and fields[ident] not in kept:
                    problems.append(f'the field `{ident}`, which the trusted clause `{name}` reads, is not in the new '
                                    f'version as version 0 declares it (`{fields[ident]}`)')
                elif ident in ghosts:
                    if ghosts[ident] not in kept:
                        problems.append(f'the definition `{ident}`, which the trusted clause `{name}` reads, is not in '
                                        f'the new version as version 0 defines it')
                    todo.append(ghosts[ident])
    return problems


def instantiation_problems(original: str, version: str, *, shared: str | None = None) -> list[str]:
    """How `version` fails to keep version 0's `prove_on_instantiation` after step 0 moves its types.
    The final theorem uses version 0's instantiation, as a direct proof of the target would."""
    defaults: list[str] = []
    if shared:
        from . import chain_step0

        enums = chain_step0.enums(original)
        structs = chain_step0.structures(original, enums)
        sequences = chain_step0.sequence_instances(original, [*enums, *structs])
        original = chain_step0.qualify_sequence_instantiations(original, shared, sequences)
        defaults = list(dict.fromkeys(seq.default_declaration for seq in sequences if seq.on_list))
    wanted = [b for b in _blocks(original) if b.startswith('prove_on_instantiation')]
    if not wanted:
        return []
    have = set(_blocks(version))
    return ([f'version 0 is proved on an instantiation (`{b}`); every version keeps it as it is'
             for b in wanted if b not in have]
            + [f'every version keeps `{b}` so the list interpretation uses the transported default'
               for b in defaults if b not in have])


def split_prelude(text: str) -> tuple[str, str]:
    """The source before the first real `veil module` line and the model starting at that line."""
    found = _MODULE.search(strip_comments(text))
    at = found.start() if found else 0
    return text[:at], text[at:]


# These commands affect later commands in the same file. Importing their module brings only
# declarations and persistent extensions, so replay the directives that are in scope at the split.
_SCOPE_START = re.compile(r'(?:namespace|(?:(?:noncomputable|public|meta)\s+)?section|mutual)\b')
_SCOPE_END = re.compile(r'end(?:\s+\S+)?$')
_SCOPE_DIRECTIVE = re.compile(r'(?:open|set_option|universe|variable|include|omit)\b|'
                              r'local\s+(?:notation|infix[lr]?|prefix|postfix|syntax|macro)\b|'
                              r'attribute\s*\[\s*local\b')
_SCOPED_COMMAND = re.compile(r'(?:open|set_option|attribute)\b.*\s+in(?:\s|$)')

# Match modifier lists at the start of a command, including attribute lists split across lines.
_ATTRIBUTE_LIST = r'\[(?:[^\[\]]|\[[^\[\]]*\])*\]'
_DECL_MODIFIERS = r'(?:(?:protected|meta|noncomputable|unsafe|partial|nonrec)\s+)*'
_PRIVATE_DECL = re.compile(
    rf'^[ \t]*(?:@{_ATTRIBUTE_LIST}\s*)?{_DECL_MODIFIERS}(?P<private>private)'
    rf'(?=\s+{_DECL_MODIFIERS}(?:def|theorem|abbrev|opaque|instance|axiom|example|'
    r'inductive|coinductive|structure|class)\b)', re.M)
_LOCAL_INSTANCE = re.compile(
    rf'^[ \t]*(?:@{_ATTRIBUTE_LIST}\s*)?(?:private\s+|public\s+)?{_DECL_MODIFIERS}local\s+instance\b', re.M)
_ATTRIBUTE_COMMAND = re.compile(rf'^(?P<indent>[ \t]*)(?P<kind>attribute\s*|@)(?P<attrs>{_ATTRIBUTE_LIST})', re.M)
_LOCAL_ATTRIBUTE = re.compile(r'\s*local\s+')
_INDENTED_LINE = re.compile(r'^([ \t]*)\S', re.M)


def _export_prelude(text: str) -> str:
    """Export shared declarations and check for scope the version header cannot restore."""
    code = lex(text).code
    if local := _LOCAL_INSTANCE.search(code):
        line = code.count('\n', 0, local.start()) + 1
        raise ChainError(f'chain prelude line {line}: `local instance` is not supported in a shared prelude')
    for attr in _ATTRIBUTE_COMMAND.finditer(code):
        local_entries = [_LOCAL_ATTRIBUTE.match(entry) for entry in attr['attrs'][1:-1].split(',')]
        if not any(local_entries):
            continue
        # The scope replay supports a single line with local entries only.
        end = code.find('\n', attr.end())
        end = len(code) if end == -1 else end
        if '\n' not in attr[0] and _SCOPED_COMMAND.match(code[attr.start():end].lstrip()):
            continue
        following = _INDENTED_LINE.search(code, end + 1)
        if (attr['kind'] == '@' or '\n' in attr[0] or not code[attr.end():end].strip() or not all(local_entries)
                or (following and len(following[1]) > len(attr['indent']))):
            line = code.count('\n', 0, attr.start()) + 1
            raise ChainError(f'chain prelude line {line}: use a single-line `attribute [local …]` command '
                             'with only local attributes in the list')
    # Offsets in the lexed source agree with the original. A spelled-out escaped name is an identifier.
    for decl in reversed(list(_PRIVATE_DECL.finditer(code))):
        start, stop = decl.span('private')
        if text[stop:stop + 1] == '»':
            continue
        text = text[:start] + text[stop:].lstrip(' \t')
    return text


def _prelude_scope(text: str) -> str:
    """File-local directives in the prelude's outer scope, using the model's line-oriented syntax."""
    lexed = lex(text)
    uncommented = ''.join(' ' if cls == COMMENT and ch != '\n' else ch
                          for ch, cls in zip(text, lexed.classes, strict=True))
    depth = 0
    kept = []
    for code, source in zip(lexed.code.split('\n'), uncommented.split('\n'), strict=True):
        command = code.strip()
        if _SCOPE_START.match(command):
            depth += 1
        elif _SCOPE_END.fullmatch(command):
            depth -= 1
        elif not depth and _SCOPE_DIRECTIVE.match(command) and not _SCOPED_COMMAND.match(command):
            kept.append(source.rstrip() + '\n')
    return ''.join(kept)


def rename_module(text: str, name: str) -> str:
    """`text` with its `veil module` (and the `end` closing it) renamed to `name`."""
    found = _MODULE.search(strip_comments(text))
    if found is None:
        raise ChainError('the model has no `veil module` line')
    old = found.group(1)
    text = text[:found.start(1)] + name + text[found.end(1):]
    return re.sub(rf'^end {re.escape(old)}[ \t]*$', f'end {name}', text, flags=re.M)


def _version_compile_error(output: str) -> str:
    """Keep all declaration names from a version's audit; bound ordinary compiler diagnostics."""
    return output if '#chain_no_sorry:' in output else output[-4000:]


def version_audit_path(source: Path) -> Path:
    return source.with_suffix('.sorry-audited')


def _version_digest(text: str) -> str:
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def version_audited(source: Path, text: str) -> bool:
    """Whether the store recorded a successful audit of this version's exact text."""
    try:
        return safe_io.read_text(source.parent, version_audit_path(source)) == _version_digest(text)
    except (OSError, UnicodeError):
        return False


class Store:
    """A chain's versions and steps under `root`. Version 0 is the original model; the head is the
    last version whose step has no residual."""

    def __init__(self, root: Path, base: str, runner: Runner) -> None:
        self.root, self.base, self.runner = root, base, runner
        self.state_path = root / 'state.json'

    def state(self) -> dict[str, Any]:
        if self.state_path.exists():
            return dict(json.loads(self.state_path.read_text()))
        return {'head': None, 'versions': []}

    def _save(self, state: dict[str, Any]) -> None:
        # A pending batch of a version that is not the head cannot be proved or used: superseded (an
        # undo back to its version makes it pending again). Its records stay.
        for pending in state.get('pending_couplings', []):
            if pending['version'] != state.get('head'):
                pending['superseded'] = True
            else:
                pending.pop('superseded', None)
        self.root.mkdir(parents=True, exist_ok=True)
        safe_io.write_json(self.root, Path('state.json'), state)

    def module(self, k: int) -> str:
        return f'{self.base}_v{k}'

    def version_dir(self, k: int) -> Path:
        return self.root / f'v{k}'

    def step_module(self, k: int) -> str:
        """The module of the step that made version ``k``: the gate's file imports it, and does not
        elaborate the step again."""
        return f'{self.module(k)}_step'

    def step_built(self, k: int) -> bool:
        return (self.root / 'build' / f'{self.step_module(k)}.olean').is_file()

    def compile_step(self, k: int, *, runner: Runner | None = None, into: Path | None = None) -> str:
        """Compile the step that made version ``k`` (its own copy) to its module; the output."""
        source = self.step_file(k)
        if source is None:
            raise ChainError(f'version {k} has no step file')
        return (runner or self.runner).compile(source, self.step_module(k), into=into)

    def coupling_sets(self, state: dict[str, Any] | None = None) -> list[CouplingSet]:
        state = self.state() if state is None else state
        return [CouplingSet.from_json(c) for c in state.get('coupling_sets', [])]

    def pending_coupling(self, name: str, state: dict[str, Any]) -> dict[str, Any] | None:
        return next((c for c in state.get('pending_couplings', [])
                     if c['name'] == name and c['version'] == state['head']), None)

    def coupling_module(self, coupling: CouplingSet) -> str:
        return f'{self.module(coupling.version)}_coupling_{coupling.name}'

    def coupling_file(self, coupling: CouplingSet) -> Path:
        directory = self.root / 'steps' if coupling.legacy else self.version_dir(coupling.version) / 'couplings'
        return directory / f'{coupling.name}.lean'

    def coupling_closure(self, batches: Iterable[CouplingSet], state: dict[str, Any] | None = None) -> list[CouplingSet]:
        """``batches`` and the proved batches they are on top of, transitively, in proof order."""
        state = self.state() if state is None else state
        proved = self.coupling_sets(state)
        index = {(c.version, c.name): i for i, c in enumerate(proved)}
        found: dict[tuple[int, str], CouplingSet] = {}
        pending = list(batches)
        while pending:
            c = pending.pop()
            if (c.version, c.name) in found:
                continue
            found[(c.version, c.name)] = c
            for name in c.after:
                dep = next((d for d in proved if d.version == c.version and d.name == name), None)
                if dep is None:
                    raise ChainError(f'the coupling batch {c.name} on version {c.version} is on top of {name}, '
                                     'which is not a proved batch of that version')
                pending.append(dep)
        return sorted(found.values(), key=lambda c: index.get((c.version, c.name), len(index)))

    def dependency_modules(self, coupling: CouplingSet) -> list[str]:
        """The modules of the proved batches ``coupling`` is on top of, built first."""
        deps = [c for c in self.coupling_closure([coupling]) if c.name != coupling.name]
        for dep in deps:
            self.ensure_coupling_built(dep)
        return [self.coupling_module(dep) for dep in deps]

    # -- Carrying a batch's leaf results to a batch added later ------------------------------------------

    def coupling_results(self) -> dict[str, Any]:
        """The store's leaf results (`COUPLING_RESULTS`): ``records``, newest last, and ``failed``, the
        (record, version) pairs whose re-check failed."""
        path = self.root / COUPLING_RESULTS
        if not path.is_file():
            return {'records': [], 'failed': []}
        return json.loads(path.read_text())

    def _save_coupling_results(self, results: dict[str, Any]) -> None:
        safe_io.write_json(self.root, Path(COUPLING_RESULTS), results)

    def clause_text(self, version: int, clause: str) -> str | None:
        """The declaration of ``clause`` in a version's model, whitespace normalized."""
        text = strip_comments((self.version_dir(version) / f'{self.module(version)}.lean').read_text())
        match = re.search(rf'^[ \t]*(?:trusted[ \t]+)?(?:invariant|safety)[ \t]*\[{re.escape(clause)}\]'
                          r'(.*?)(?=^\S|\Z)', text, re.M | re.S)
        return ' '.join(match[1].split()) if match else None

    def _action_map(self, k: int) -> dict[str, str | None]:
        """The step that made version ``k``: each action of its source to the action of ``k`` it maps to
        (none: a stutter)."""
        path = self.version_dir(k) / 'record.json'
        if not path.is_file():
            return {}
        entries = json.loads(path.read_text()).get('map', {}).get('actions', [])
        out: dict[str, str | None] = {}
        for entry in entries:
            words = str(entry['value']).split()
            out[entry['key']] = None if not words or words[0] == 'stutter' else words[0]
        return out

    def carried_action(self, version: int, action: str) -> str | None:
        """``action`` of ``version`` as an action of the head: through the action maps of the steps from
        the version up to the head (renames and splits followed), and, for a version an undo discarded,
        back to the head's path first through the steps that kept the name. None: no such action."""
        state = self.state()
        on_path = self.path()
        names = {'initializer'}
        k = version
        current: str | None = action
        while k not in on_path:
            parent = int(state['versions'][k]['from'])
            back = [a for a, b in self._action_map(k).items() if b == current and a == current]
            current = back[0] if back else (current if current in names else None)
            if current is None:
                return None
            k = parent
        for step in on_path[on_path.index(k) + 1:]:
            if current is None or current in names:
                continue
            mapped = self._action_map(step)
            if current in mapped:
                current = mapped[current]
        return current

    def carry_for(self, coupling: CouplingSet) -> Carry:
        """Earlier results a batch's leaves re-check first: for each leaf of an earlier batch (proved or
        pending, on the head's path or a version an undo discarded, newest first) that a closer or a hand
        proof closed, with the same clause text, path conditions and action (through the steps' maps) as
        a leaf of this one. A result whose re-check failed on this version is not carried again."""
        results = self.coupling_results()
        failed = {(f['record'], f['version']) for f in results['failed']}
        texts = {c: self.clause_text(coupling.version, c) for c in coupling.clauses}
        carry = Carry()
        for record in reversed(results['records']):
            if record.get('closer') is None or texts.get(record['clause']) is None:
                continue
            if (record['id'], coupling.version) in failed or record['clause_text'] != texts[record['clause']]:
                continue
            action = self.carried_action(record['version'], record['action'])
            if action is None:
                continue
            key = f'{action}|{record["clause"]}|{record["path_key"]}'
            if key in carry.sources:
                continue
            if record['closer'] == 'proof':
                # The batch's own goal file has its proofs; a proof from another batch is carried.
                if record['batch'] == coupling.name and record['version'] == coupling.version:
                    continue
                if not record.get('proof'):
                    continue
                carry.proofs[key] = record['proof']
            else:
                carry.closers[key] = record['closer']
            carry.sources[key] = record['id']
        return carry

    def record_coupling_results(self, coupling: CouplingSet, output: str, proofs: str, carry: Carry) -> dict[str, Any]:
        """Keep a batch compile's leaf results, note the carried results whose re-check failed, and say
        what was carried."""
        attached = leaf_attachments(proofs)
        results = self.coupling_results()
        new_records: list[dict[str, Any]] = []
        texts = {c: self.clause_text(coupling.version, c) for c in coupling.clauses}
        keys: dict[str, tuple[str, str | None]] = {}
        closed_carry: set[str] = set()
        failed_carry: set[str] = set()
        for line in output.splitlines():
            line = re.sub(r'^.*?:\d+:\d+: (?:info|information): (?=\{)', '', line)
            if not line.startswith('{'):
                continue
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            if row.get('kind') == 'chain_carry':
                closed_carry.update(row.get('closed', []))
                failed_carry.update(row.get('failed', []))
                continue
            if row.get('kind') != 'chain_obligation' or 'pathKeys' not in row:
                continue
            for leaf in row['leaves']:
                parts = leaf['name'].split('/')
                if len(parts) < 4 or parts[0] != coupling.name:
                    continue
                action, index, clause = parts[1], int(parts[2]), '/'.join(parts[3:])
                key = f'{action}|{clause}|{row["pathKeys"][index]}'
                keys[key] = ('/'.join(parts[1:]), leaf.get('closer'))
                proof = None
                if leaf.get('closer') == 'proof':
                    block = attached.get('/'.join(parts[1:])) or ''
                    proof = block.split(' by', 1)[1].strip('\n') if ' by' in block else carry.proofs.get(key)
                if leaf.get('closer') not in (None, 'skipped') and texts.get(clause) is not None:
                    new_records.append({
                        'id': f'{coupling.version}:{coupling.name}:{key}', 'version': coupling.version,
                        'batch': coupling.name, 'action': action, 'clause': clause,
                        'path_key': row['pathKeys'][index], 'clause_text': texts[clause],
                        'closer': leaf['closer'], 'proof': proof})
        failed_proofs = []
        for key, proof in carry.proofs.items():
            if keys.get(key, ('', None))[1] != 'proof':
                failed_carry.add(key)
                if key in keys:
                    failed_proofs.append({'leaf': keys[key][0], 'proof': proof})
        # One record per leaf result (version, batch, key): a newer compile's replaces the older.
        fresh = {r['id'] for r in new_records}
        results['records'] = [r for r in results['records'] if r['id'] not in fresh] + new_records
        for key in failed_carry:
            pair = {'record': carry.sources[key], 'version': coupling.version} if key in carry.sources else None
            if pair is not None and pair not in results['failed']:
                results['failed'].append(pair)
        self._save_coupling_results(results)
        carried = len(closed_carry) + sum(1 for key in carry.proofs if keys.get(key, ('', None))[1] == 'proof')
        return {'carried': carried, 'failed_rechecks': len(failed_carry),
                'reran': len(keys) - carried, 'failed_proofs': failed_proofs}

    def compile_coupling(self, coupling: CouplingSet) -> str:
        module = self.coupling_module(coupling)
        output = self.runner.compile(self.coupling_file(coupling), module)
        if not coupling_proved(output, audit=coupling.name if coupling.audited else None):
            (self.root / 'build' / f'{module}.olean').unlink(missing_ok=True)
        return output

    def ensure_coupling_built(self, coupling: CouplingSet) -> None:
        if (self.root / 'build' / f'{self.coupling_module(coupling)}.olean').is_file():
            return
        self.dependency_modules(coupling)
        output = self.compile_coupling(coupling)
        if not coupling_proved(output, audit=coupling.name if coupling.audited else None):
            raise ChainError(f'the coupling set {coupling.name} on version {coupling.version} '
                             f'no longer compiles with all obligations closed:\n{output[-2000:]}')

    def _select_couplings(self, head: int, clauses: set[str], taken: set[str]) -> list[CouplingSet]:
        """The proved batches of the head a step coupled by ``clauses`` is linked with: for each clause in
        none chosen yet, the batch holding it that adds the fewest clauses to the step's `J` (a batch
        brings the batches it is on top of). Pending batches are not proved, and a name the path's steps
        use cannot be a batch's link."""
        if not clauses:
            return []
        state = self.state()
        sets = [c for c in self.coupling_sets(state) if c.version == head]
        missing = clauses.difference(*(c.clauses for c in sets))
        if missing:
            pending = [c['name'] for c in state.get('pending_couplings', [])
                       if c['version'] == head and missing & set(c['clauses'])]
            if pending:
                raise ChainError(f'coupled_by needs a proved coupling set. The pending sets are {", ".join(pending)}. '
                                 'Complete a goal file and call submit_coupling_proof first.')
            raise ChainError(f'coupled_by names clauses the head has no proved coupling set for: '
                             f'{", ".join(sorted(missing))}; prove them first (chain_add_coupling)')
        available = [c for c in sets if c.name not in taken]

        def brings(c: CouplingSet) -> set[str]:
            return {x for b in self.coupling_closure([c], state) for x in b.clauses}

        chosen: list[CouplingSet] = []
        covered: set[str] = set()
        for clause in (x for c in sets for x in c.clauses if x in clauses):
            if clause in covered:
                continue
            options = [c for c in available if clause in c.clauses]
            if not options:
                raise ChainError('the matching coupling set names are already used on the chain; '
                                 'prove the set under a different name with chain_add_coupling')
            best = min(options, key=lambda c: len(brings(c) - covered))
            chosen.append(best)
            covered |= brings(best)
        # A batch another chosen one is on top of comes with it: the link names only the top ones.
        chosen = list({c.name: c for c in chosen}.values())
        below = {d.name for c in chosen for d in self.coupling_closure([c], state) if d.name != c.name}
        order = {c.name: i for i, c in enumerate(sets)}
        return sorted((c for c in chosen if c.name not in below), key=lambda c: order[c.name])

    def linked_names(self, links: list[Link] | None = None) -> set[str]:
        """The names of the coupling batches the path's links use, with those they are on top of: the
        composition imports their modules, each declaring its name at the top level."""
        links = self.links() if links is None else links
        return {c.name for link in links for c in self.coupling_closure(link.batches)}

    def step_coupling_clauses(self, batches: Iterable[CouplingSet]) -> tuple[str, ...]:
        """A step's `J`: the clauses of its batches and of those they are on top of, in proof order, once."""
        out: list[str] = []
        for c in self.coupling_closure(batches):
            out.extend(x for x in c.clauses if x not in out)
        return tuple(out)

    def _legacy_coupling(self, version: int, parent: int, step: str, known: list[str]) -> CouplingSet | None:
        """Recover an old link from the generated step and the saved coupling command."""
        source = self.step_file(version)
        match = _COUPLED_BY.search(source.read_text()) if source is not None else None
        if match is None:
            return None
        clauses = tuple(c.strip() for c in match[1].split(','))
        matches = []
        for candidate in sorted((self.root / 'steps').glob('*.lean')):
            command = _COUPLING_COMMAND.search(candidate.read_text())
            if (command and command[1] == candidate.stem and command[2] == self.module(parent)
                    and tuple(c.strip() for c in command[3].split(',')) == clauses):
                matches.append(candidate.stem)
        if len(matches) == 1 and set(clauses).issubset(known):
            return CouplingSet(matches[0], parent, clauses, legacy=True)
        raise ChainError(f'cannot recover the proved coupling set for {step} in the old store; '
                         'prove its clauses as one set with chain_add_coupling and resubmit the step')

    def links(self) -> list[Link]:
        """Each step on the path to the head, with the coupling batches of its source version it is
        linked with. A version record naming one set (the older format) keeps its single link."""
        state = self.state()
        sets = {(c.version, c.name): c for c in self.coupling_sets()}
        links = []
        for k in self.path()[1:]:
            version = state['versions'][k]
            parent, step = version['from'], version['step']
            if 'coupling' in version:
                named = version['coupling']
                listed = isinstance(named, list)
                names = named if listed else ([] if named is None else [named])
                batches = []
                for name in names:
                    coupling = sets.get((parent, name))
                    if coupling is None:
                        raise ChainError(f'{step}: coupling set {name} is missing from version {parent}')
                    batches.append(coupling)
                links.append(Link(step, tuple(batches), listed))
            else:
                known = state.get('couplings', {}).get(str(parent), [])
                coupling = self._legacy_coupling(k, parent, step, known) if known else None
                links.append(Link(step, () if coupling is None else (coupling,), False))
        return links

    def signature(self, k: int) -> Signature:
        return self._read_signatures(k)[0]

    def _read_signatures(self, first: int, *rest: int) -> list[Signature]:
        versions = (first, *rest)
        modules = tuple(self.module(k) for k in versions)
        filename = 'StepSignatures.lean' if rest else 'Signature.lean'
        path = self.version_dir(versions[-1]) / filename
        path.parent.mkdir(parents=True, exist_ok=True)
        imports = ''.join(f'import {module}\n' for module in modules)
        commands = ''.join(f'#chain_signature {module}\n' for module in modules)
        path.write_text(imports + 'import VeilChain.Step\n' + commands)
        out = self.runner.run(path)
        found = signatures(out)
        result = []
        for k, module in zip(versions, modules, strict=True):
            signature = found.get(module)
            if signature is None:
                raise ChainError(f'version {k}: no signature in the output\n{out[-2000:]}')
            result.append(signature)
        return result

    def version_source(self, text: str, *, state: dict[str, Any] | None = None) -> str:
        """Validate a candidate's prelude and reconstruct the version's driver-owned header."""
        state = self.state() if state is None else state
        prefix, body = split_prelude(text)
        prelude, shared = state.get('prelude'), state.get('shared')
        shared_import = ''
        if shared:
            # Step 0's separate import may be combined with either spelling of the fixed prelude.
            lines = prefix.splitlines(keepends=True)
            command = f'import {shared}'
            for index, (imp, _) in header_import_lines(prefix.splitlines()).items():
                if imp == command and lines[index] == command + '\n':
                    shared_import = lines.pop(index)
                    prefix = ''.join(lines)
                    break
        allowed: tuple[str, ...]
        if prelude:
            original = state.get('original_prelude')
            if original is None:
                original = (self.root / f'{prelude}.lean').read_text()
            prelude_import = f'import {prelude}\n'
            scope = _prelude_scope(original)
            header = prelude_import + shared_import + scope
            allowed = (original, prelude_import + scope)
        else:
            # Stores created before shared preludes keep version 0's original header.
            versions = state['versions']
            original = (split_prelude((self.version_dir(0) / f'{self.module(0)}.lean').read_text())[0]
                        if versions else '')
            header = shared_import + original
            allowed = (original,)
        if prefix.strip() and prefix not in allowed:
            raise ChainError('the text before `veil module` must match version 0 exactly or be omitted')
        return header + body

    def snapshot(self, text: str) -> int:
        """Store `text` as the next version and compile it; its number."""
        state = self.state()
        k = len(state['versions'])
        if k == 0:
            prefix, _ = split_prelude(text)
            if prefix.strip():
                prelude = f'{self.base}Prelude'
                exported = _export_prelude(prefix)
                self._compile_support(prelude, exported, 'prelude')
                state['prelude'] = prelude
                if exported != prefix:
                    state['original_prelude'] = prefix
        d = self.version_dir(k)
        d.mkdir(parents=True, exist_ok=True)
        source = d / f'{self.module(k)}.lean'
        version = self.version_source(text, state=state)
        if k and not state.get('shared'):
            from .chain_step0 import reuse_declared_types

            original = self.version_dir(0) / f'{self.module(0)}.lean'
            prepared = reuse_declared_types(original.read_text(), version, self.module(0))
            if prepared != version:
                state['original_module'] = self.module(0)
                version = prepared
        version = rename_module(version, self.module(k))
        marker = version_audit_path(source)
        marker.unlink(missing_ok=True)
        source.write_text(version)
        out = self.runner.compile_model(source, self.module(k), version_options(k))
        if lean_errors(out) or run_stopped(out) or 'must be contained' in out:
            raise ChainError(f'version {k} does not compile:\n{_version_compile_error(out)}')
        safe_io.write_text(self.root, marker, _version_digest(version))
        state['versions'].append({'version': k, 'module': self.module(k)})
        if state['head'] is None:
            state['head'] = k
        self._save(state)
        return k

    def step(self, name: str, kind: str, text: str, *, coupled_by: Iterable[str] = (), attachments: str = '',
             namespaced: bool = True, export_goals: bool = False, **overrides: Any) -> StepRecord:
        """Make the working copy `text` the next version, by a step of `kind` from the head: the map
        (defaults and `overrides`), the step file (the agent's `attachments` before the step's
        command: `@[chain_leaf]` and `@[chain_lemma]` theorems, `#chain_prove`), its obligations. The
        head moves to the new version only if no leaf is residual.

        The attachments are in the step's own namespace (`Step_<k>`, opened for the step), unless
        ``namespaced`` is false (step 0's tool-made helpers, which have their own): the gate's file
        imports every step's module, and two steps' helpers of one name would clash there."""
        state = self.state()
        head = state['head']
        if head is None:
            raise ChainError('no version yet: the original model is version 0')
        # The target's trusted clauses, and what they read, stay as they are along the chain: the final
        # theorem assumes them on version 0's reachable states, as a direct proof does.
        original = (self.version_dir(0) / f'{self.module(0)}.lean').read_text()
        if not state.get('shared') and kind != 'rename_enums':
            from .chain_step0 import enum_sorts

            previous = original if head == 0 else (self.version_dir(head) / f'{self.module(head)}.lean').read_text()
            before, after = enum_sorts(previous), enum_sorts(text)
            added = sorted(after.keys() - before.keys())
            if added:
                raise ChainError(f'the step adds enums {", ".join(added)}; '
                                 'a new enum needs an `abstract_type` step with an explicit map')
            changed = sorted(name for name in before.keys() & after.keys() if before[name] != after[name])
            if changed:
                raise ChainError(f'the step changes enums {", ".join(changed)}; '
                                 'keep the original enum declarations and constructor order')
        problems = trusted_problems(original, text) + instantiation_problems(original, text, shared=state.get('shared'))
        if problems:
            raise ChainError('; '.join(problems))
        clauses = set(coupled_by)
        if clauses and kind == 'add_ghost':
            raise ChainError('add_ghost does not take coupled_by')
        links = self.links()
        self._check_step_name(name, links)
        couplings = self._select_couplings(self.head(), clauses,
                                           {name, *(link.step for link in links), *self.linked_names(links)})
        return self._step_to(self.snapshot(text), name, kind, couplings=couplings, attachments=attachments,
                             namespaced=namespaced, export_goals=export_goals, **overrides)

    def _check_step_name(self, name: str, links: list[Link]) -> None:
        if any(link.step == name for link in links):
            raise ChainError(f'a step on the path to the head is already named {name}: name this one differently')
        if any(c.name == name for link in links for c in link.batches):
            raise ChainError(f'a coupling set on the path to the head is already named {name}; rename the step')

    def _step_to(self, k: int, name: str, kind: str, *, couplings: list[CouplingSet] | None = None,
                 attachments: str = '',
                 namespaced: bool = True, export_goals: bool = False, **overrides: Any) -> StepRecord:
        head = self.head()

        versions = (0, k) if head == 0 else (0, head, k)
        sigs = self._read_signatures(*versions)
        property_clauses = sigs[0].clauses
        previous, new = sigs[-2:]
        for version, signature in ((head, previous), (k, new)):
            missing = [clause for clause in property_clauses if clause not in signature.clauses]
            if missing:
                raise ChainError(f'version {version} is missing checked clauses from version 0: {", ".join(missing)}. '
                                 'Keep each original clause name when rewriting it.')
        if kind == 'add_ghost':
            m = default_map(kind, previous, new, **overrides)
            body = render_ghost(name, previous, new, property_clauses=property_clauses)
        else:
            m = default_map(kind, previous, new, **overrides)
            head_text = (self.version_dir(head) / f'{self.module(head)}.lean').read_text()
            new_text = (self.version_dir(k) / f'{self.module(k)}.lean').read_text()
            clauses = self.step_coupling_clauses(couplings or ())
            body = render_step(name, kind, previous, new, m, clauses, action_picks(head_text),
                               property_clauses=property_clauses, opens=model_opens(head_text, new_text))
        preserve = bool(property_clauses)
        record = StepRecord(k, name, kind, m.to_json(), {}, [], False,
                            coupling=[c.name for c in couplings] if couplings else None)
        if export_goals:
            record.proof_plan = StepProofPlan((previous.module, new.module, 'VeilChain.Audit', *MATHLIB_IMPORTS),
                                              body, trusted=bool(previous.trusted), preserve=preserve)
            text = record.proof_plan.render(k, name, kind, '')
            return self._run_step(record, head, text, '', preserve=preserve)

        attached = attachments.strip()
        if attached and namespaced:
            ns = f'Step_{k}'
            placed = f'namespace {ns}\n\n{attached}\n\nend {ns}\n\nopen {ns}\n\n'
        else:
            placed = f'{attached}\n\n' if attached else ''
        imports = (previous.module, new.module, 'VeilChain.Step', *MATHLIB_IMPORTS)
        text = '\n'.join(f'import {module}' for module in imports) + '\n\n' + placed + body
        return self._run_step(record, head, text, attached, preserve=preserve)

    def pending_step(self, version: int) -> StepRecord:
        """Read a pending proof plan whose source version is still the head."""
        state = self.state()
        if not 0 < version < len(state['versions']):
            raise ChainError(f'no step for version {version}')
        metadata = state['versions'][version]
        if not metadata.get('pending_proof'):
            raise ChainError(f'version {version} has no pending step proof')
        if metadata['from'] != state['head']:
            raise ChainError(f'version {version} starts from version {metadata["from"]}, '
                             f'but the head is version {state["head"]}. Return to its source with chain_undo to submit it.')
        return self._proof_step_record(version)

    def step_audits(self, version: int) -> tuple[str, ...]:
        """The audits generated for this version's saved proof plan, if it has one."""
        if 'pending_proof' not in self.state()['versions'][version]:
            return ()  # The goal-file flow records pending_proof even when it closes the step.
        try:
            record = self._proof_step_record(version)
        except (OSError, ValueError, TypeError, KeyError) as exc:
            raise ChainError(f'could not read the proof plan for version {version}: {exc}') from exc
        assert record.proof_plan is not None
        return record.proof_plan.audit(record.step, record.kind)

    def _proof_step_record(self, version: int) -> StepRecord:
        stored = json.loads((self.version_dir(version) / 'record.json').read_text())
        plan = stored['proof_plan']
        stored['proof_plan'] = StepProofPlan(tuple(plan['imports']), plan['command'], plan['trusted'], plan.get('preserve', False))
        return StepRecord(**stored)

    def replay_step(self, version: int, proofs: str, *, new_name: str | None = None) -> StepRecord:
        record = self.pending_step(version)
        if new_name is not None:
            self._check_step_name(new_name, self.links())
            if new_name == record.coupling or (isinstance(record.coupling, list) and new_name in record.coupling):
                raise ChainError(f'the step uses a coupling set named {new_name}. Choose another name.')
            record.step = new_name
        assert record.proof_plan is not None
        text = record.proof_plan.render(version, record.step, record.kind, proofs)
        return self._run_step(record, self.head(), text, proofs, preserve=record.proof_plan.preserve)

    def _run_step(self, record: StepRecord, head: int, text: str, attached: str, *, preserve: bool) -> StepRecord:
        k, name = record.version, record.step
        steps = self.root / 'steps'
        steps.mkdir(parents=True, exist_ok=True)
        source = steps / f'{name}.lean'
        source.write_text(text)
        # The version's own copy: a later attempt under the same name rewrites `steps/<name>.lean`, and
        # the gate must import the step that made this version (`compile_step`).
        safe_io.write_text(self.root, Path(f'v{k}') / STEP_FILE, text)
        # Compiled to the step's module: the gate's file imports it as it was elaborated here.
        output = self.runner.compile(source, self.step_module(k))
        obs = obligations(output)
        sizes = {}
        for line in output.splitlines():
            if not line.startswith('{') or not ('"chain_size"' in line or '"chain_pool"' in line):
                continue
            row = json.loads(line)
            if row.get('kind') == 'chain_size':
                sizes[row['action']] = row
            elif row.get('kind') == 'chain_pool' and row['action'] in sizes:
                sizes[row['action']]['pool_used_ms'] = row['pool_used_ms']
        record.size_estimates = list(sizes.values())
        residuals = [residual_entry(r) for ob in obs for r in ob.residuals]
        errors = lean_errors(output) + run_stopped(output)
        if preserve and not (residuals or errors) and not any(ob.name == f'{name}/property' for ob in obs):
            residuals.append(residual_entry(Leaf(f'{name}/property/obligation', None, 0,
                                                 goal='the step reported no property transport proof')))
        record.counts, record.timings = closer_counts(obs), timings(obs)
        record.closed = bool(obs) and not (residuals or errors or any(ob.failed for ob in obs))
        proof_obligations = obs
        if record.proof_plan is not None:
            if record.closed:
                rejected = verdict(output, nonce='', theorems=record.proof_plan.audit(name, record.kind)).rejected
                if rejected:
                    errors.append(residual_entry(Leaf('error', None, 0, proof_error='\n'.join(rejected))))
                    record.closed = False
            elif residuals:
                errors = [e for e in errors if not ('#chain_audit:' in e['proof_error']
                                                   and e['proof_error'].endswith(': sorryAx'))]
            elif not errors:
                errors.append(residual_entry(Leaf('error', None, 0, proof_error='Lean reported no completed obligations')))
            if not record.closed:
                (self.root / 'build' / f'{self.step_module(k)}.olean').unlink(missing_ok=True)
            proof_obligations = relative_obligations(obs, name)
        record.residuals = residuals + [{**e, 'name': f'{name}/{e["name"]}'} for e in errors]
        record.attached = attached_statuses(attached, proof_obligations)
        if record.proof_plan is not None:
            record.attempts.append({'step': name, 'counts': record.counts, 'residuals': record.residuals,
                                    'attached': record.attached})
        safe_io.write_json(self.root, Path(f'v{k}') / 'record.json', record.to_json())
        state = self.state()
        state['versions'][k].update({'step': name, 'kind': record.kind, 'from': head, 'closed': record.closed,
                                     'coupling': record.coupling})
        if record.proof_plan is not None:
            state['versions'][k]['pending_proof'] = not record.closed and not record.needs_instance_edit
        if record.closed:
            if preserve:
                state['versions'][k]['property_checked'] = True
            state['head'] = k
        self._save(state)
        return record

    def head(self) -> int:
        head = self.state()['head']
        if head is None:
            raise ChainError('no version yet')
        return int(head)

    def path(self) -> list[int]:
        """The versions from 0 to the head, along the steps that made them."""
        versions = self.state()['versions']
        k, out = self.head(), []
        while True:
            out.append(k)
            if k == 0:
                return out[::-1]
            k = int(versions[k]['from'])

    def _compile_support(self, name: str, text: str, kind: str) -> None:
        source = self.root / f'{name}.lean'
        self.root.mkdir(parents=True, exist_ok=True)
        source.write_text(text)
        out = self.runner.compile_model(source, name)
        if lean_errors(out) or run_stopped(out) or 'must be contained' in out:
            raise ChainError(f'the {kind} module {name} does not compile:\n{_version_compile_error(out)}')

    def add_shared(self, name: str, text: str) -> None:
        """Compile and record the module every version from step 0 on imports (the shared enums)."""
        self._compile_support(name, text, 'shared')
        state = self.state()
        state['shared'] = name
        self._save(state)

    def step_file(self, k: int) -> Path | None:
        """The step file that made version ``k``: its own copy, else (a store from before the copies)
        `steps/<name>.lean`."""
        own = self.version_dir(k) / STEP_FILE
        if own.is_file():
            return own
        legacy = self.root / 'steps' / f'{self.state()["versions"][k]["step"]}.lean'
        return legacy if legacy.is_file() else None

    def undo(self, k: int) -> None:
        """Make version `k` the head again; later versions stay on disk, unused."""
        state = self.state()
        if not 0 <= k < len(state['versions']):
            raise ChainError(f'no version {k}')
        if k != 0 and not state['versions'][k].get('closed'):
            raise ChainError(f'version {k} has residuals; it cannot be the head')
        state['head'] = k
        self._save(state)


@dataclass(frozen=True)
class Verdict:
    accepted: bool
    rejected: list[str]
    certificate_smt: list[str]
    residuals: list[str]
    errors: list[str]
    #: An expected, unique audit with the correct nonce rejected an axiom.
    rejected_axiom: bool = False


#: Each version's copy of the step file that made it (`Store.version_dir`).
STEP_FILE = 'step.lean'

#: The theorem the gate's file proves: the target's checked clauses on its reachable states.
FINAL_THEOREM = 'ChainFinal'
#: The gate's doesNotThrow theorems of the target, one per action: `ChainNoThrow.<action>`.
NO_THROW = 'ChainNoThrow'


def audited_theorems(actions: Iterable[str]) -> list[str]:
    """The theorems the gate's file audits: the final theorem and each action's doesNotThrow."""
    return [FINAL_THEOREM, *(f'{NO_THROW}.{a}' for a in actions)]


def _composition(store: Store, *, property_clauses: Iterable[str], theorem: str, certificate: str) -> tuple[list[str], str]:
    """The imports and composition command, including an empty link list when V0 is the head."""
    path = store.path()
    clauses = [_ident(c) for c in property_clauses]
    if not clauses:
        raise ChainError('the property is empty: the final theorem would say nothing')
    links = store.links()
    imports = [f'import {store.module(k)}' for k in path] + [f'import {store.step_module(k)}' for k in path[1:]]
    imports.extend(f'import {store.coupling_module(c)}' for link in links for c in link.batches)
    imports.append('import VeilChain')
    v0 = store.module(path[0])
    steps = [link.render() for link in links]
    command = (f'#chain_compose {theorem} : {v0} := [{", ".join(steps)}] certificate {certificate} '
               f'property [{", ".join(clauses)}]')
    return imports, command


def refutation_statement(module: str, clauses: Iterable[str]) -> str:
    """The negation of the final theorem on version zero."""
    names = ", ".join(_ident(c) for c in clauses)
    return f'¬ (chain_target_type {_ident(module)} property [{names}])'


def no_throw_module(v0: str) -> str:
    """The module exporting the checked action VCs for version zero."""
    return f'{_ident(v0)}_no_throw'


def _no_throw_command(v0: str) -> str:
    return f'#chain_no_throw {NO_THROW} : {_ident(v0)}'


def render_no_throw(v0: str) -> str:
    return f'import {_ident(v0)}\nimport VeilChain\n\n{_no_throw_command(v0)}\n'


def certificate_command(head: str) -> str:
    """The service's command that assembles the certified head's VCs."""
    return f'#chain_certificate ChainCertificate : {_ident(head)}'


def certificate_module(head: str) -> str:
    """The module exporting the already assembled `ChainCertificate` theorem."""
    return f'{_ident(head)}_certificate'


def render_final(store: Store, *, property_clauses: Iterable[str], actions: Iterable[str], nonce: str) -> str:
    """The gate's file: the version, step and used coupling modules on the path to the head imported (the
    steps as they were elaborated when made; the gate compiles the last one again against the head's
    certificate first), the head's certificate and the target's checked doesNotThrow VCs. It
    composes the target's ``property_clauses`` and audits the result and each of the target's
    ``actions`` with this run's ``nonce``."""
    if not re.fullmatch(r'[0-9a-f]{16,64}', nonce):
        raise ChainError('the audit nonce must be 16 to 64 hex digits')
    head = store.module(store.path()[-1])
    imports, command = _composition(store, property_clauses=property_clauses, theorem=FINAL_THEOREM,
                                    certificate='ChainCertificate')
    imports.extend((f'import {certificate_module(head)}', f'import {no_throw_module(store.module(0))}'))
    audits = [f'set_option chain.auditNonce "{nonce}"',
              *(f'#chain_audit {thm} certificate {head}' for thm in audited_theorems(_ident(a) for a in actions))]
    checked = 'set_option chain.requireCheckedComposition true'
    return '\n\n'.join(('\n'.join(imports), checked, command, *audits)) + '\n'


#: The dry run's theorem: the property from the head's certificate statement, taken as a hypothesis.
DRY_THEOREM = 'ChainDryRun'


def render_dry_run(store: Store, *, property_clauses: Iterable[str]) -> str:
    """The hand-off's dry run of the gate's file, before any certificate: the same imports, and the
    composition as a theorem whose hypothesis is the head's certificate statement (`#chain_compose …
    certificate h : <head>`), with doesNotThrow; no certificate and no audit. It is written to its own
    file (`pipeline.chain.DRY_RUN_NAME`); nothing reads it for a verdict of the chain."""
    head = store.module(store.path()[-1])
    imports, command = _composition(store, property_clauses=property_clauses, theorem=DRY_THEOREM,
                                    certificate=f'hcert : {head}')
    return '\n'.join(imports) + '\n\n' + command + '\n\n' + _no_throw_command(store.module(0)) + '\n'


def lean_error_lines(output: str) -> list[str]:
    """Error lines from Lean or its launcher, outside the JSON reports."""
    return [line for line in output.splitlines()
            if not line.startswith('{') and (': error' in line or line.startswith('error:'))]


def verdict(output: str, *, nonce: str, theorems: Iterable[str]) -> Verdict:
    """The gate's verdict from its file's output: accepted only if each of ``theorems`` has exactly one
    audit verdict, it carries this run's ``nonce`` and accepts, no other audit verdict was printed
    (a line that looks like one without the nonce is a forgery: refused), no leaf is residual, and
    Lean reported no error."""
    expected = list(theorems)
    rejected: list[str] = []
    rejected_axiom = False
    smt: list[str] = []
    audits: dict[str, list[dict[str, Any]]] = {}
    for line in output.splitlines():
        if not line.startswith('{') or 'chain_audit' not in line:
            continue
        try:
            found = json.loads(line)
        except ValueError:
            rejected.append('an unreadable audit line')
            continue
        if not isinstance(found, dict) or found.get('kind') != 'chain_audit':
            continue
        if found.get('nonce') != nonce:
            rejected.append(f'an audit verdict without this run\'s nonce (theorem {found.get("theorem")})')
            continue
        audits.setdefault(str(found.get('theorem')), []).append(found)
    for thm, found in audits.items():
        if thm not in expected:
            rejected.append(f'an audit of {thm}, which the gate did not ask for')
        elif len(found) > 1:
            rejected.append(f'{len(found)} audit verdicts of {thm}')
    for thm in expected:
        found = audits.get(thm, [])
        if not found:
            rejected.append(f'no audit of {thm}')
        elif len(found) == 1:
            axioms = found[0].get('rejected') or []
            rejected_axiom = rejected_axiom or bool(axioms)
            rejected += [f'{thm}: {a}' for a in axioms]
            # Not checked by the kernel (its proof failed, or uses sorry): `#chain_audit` says why.
            if found[0].get('unchecked'):
                rejected.append(f"{thm}: {found[0]['unchecked']}")
            elif not found[0].get('accepted') and not found[0].get('rejected'):
                rejected.append(f'{thm}: not accepted')
            if thm == FINAL_THEOREM:
                smt = list(found[0].get('certificate_smt') or [])
    residuals = [leaf.name for ob in obligations(output) for leaf in ob.residuals]
    errors = lean_error_lines(output)
    return Verdict(not rejected and not residuals and not errors, rejected, smt, residuals, errors, rejected_axiom)
