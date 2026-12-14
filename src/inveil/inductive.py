"""Headless execution and parsing of Veil's ``#check_invariants`` report.

``#check_invariants`` discharges two obligation groups per model: the
initializer must establish every clause, and every action must preserve every
clause.  Veil renders the outcome as a nested InfoView diagnostic rather than
as JSON, so this module runs the check as ``lake lean`` would and turns the
rendered report into the structured result an inference loop needs: which
clause failed under which action, and the counterexample-to-induction (CTI)
that witnesses the failure.

As ``lake lean``, not ``lake env lean``: the SMT backend is a precompiled
native module, and only Lake's module setup (its ``plugins``) loads the dynamic
libraries its interpreter needs. `inveil.lake_setup` passes that setup to Lean
without starting Lake each time.
"""

from __future__ import annotations

import bisect
import dataclasses
import hashlib
import json
import math
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, NamedTuple

from . import safe_io
from .lake_setup import lean_command

# ``CHECK_MARKER`` is the splice point for the check command, after ``#gen_spec``.
# The validation profile is spliced at the same position, so one model source
# serves finite protocol validation and invariant inference unchanged.
from .lean import (
    CHECK_MARKER,
    VeilRunnerError,
    VeilTimeoutError,
    VeilWorkerStalled,
    build_harness,
    repository_root,
    resolve_veil_root,
    run_command,
)
from .lean_policy import (
    ambiguity,
    attached_proofs,
    clauses_only,
    code_markers,
    header_import_lines,
    lex,
    same_lexing,
    strip_comments,
)
from .refinement_budget import LEAN_RUN_SECONDS
from .vc_options import framing_off


class InputRefused(VeilRunnerError):
    """The agent's clauses or attached proofs, refused before Lean runs: the agent's to fix."""


#: How Lean's audit of the attached proofs (`#harness_audit_new`) reports a proof on an unsupported axiom.
AUDIT_FAILURE = "Manual proofs depend on unsupported axioms"

#: The linters turned off where the agent's hand proofs are elaborated: in the full check and
#: `check_proof` (`materialize_model`) and in a `try_proof` attempt (`proof_attempt.attempt_text`),
#: alike. They only warn (a deprecated name, a tactic that does nothing, an unused simp argument or
#: variable), so what elaborates is the same; each proof's warnings were most of an attempt's result.
#: The options are scoped to a section of their own around the proofs: nothing of the model's own
#: text, or after it, changes. ``linter.unreachableTactic`` and ``linter.unnecessarySeqFocus`` are
#: Batteries', which every model and attempt imports through Veil.
QUIET_LINTERS = ("deprecated", "unreachableTactic", "unusedSimpArgs", "unnecessarySeqFocus", "unusedVariables")
PROOFS_BEGIN = "section InVeilProofs\n" + "\n".join(f"set_option linter.{name} false" for name in QUIET_LINTERS)
PROOFS_END = "end InVeilProofs"


def quiet_proofs(text: str) -> str:
    """The hand proofs ``text`` in the section that turns off `QUIET_LINTERS`."""

    return f"{PROOFS_BEGIN}\n{text}\n{PROOFS_END}"


#: Splice point for candidate invariant clauses.  Must sit *before* ``#gen_spec``:
#: Veil refuses to accept assertions once a module's spec is finalized.
INVARIANT_MARKER = "-- INVEIL_INVARIANTS"

#: Apply the harness limits before ``#gen_spec`` so typeclass search can handle large conjunctions.
GEN_SPEC_LIMITS = "#harness_gen_spec_limits "
_GEN_SPEC = re.compile(r"(?<![\w.'!?])#gen_spec(?![\w'!?])")
#: What `#harness_local_vcs` says when it refuses to run the check, and how
#: Veil's warnings that say why begin.
LOCAL_VCS_MISSING = "could not build the local form of the action goals"
_LOCALITY_WARNING = re.compile(r"unable to (?:synthesize|define|prove|generate|simplify) ")

PASS_GLYPH = "✅"
FAIL_GLYPH = "❌"

_INIT_HEADER = "Initialization must establish the invariant:"
_ACTIONS_HEADER = "The following set of actions must preserve the invariant"
#: Lean prefixes diagnostics with ``file:line:col: severity:``.  The report body
#: is indented, so only the header line of a diagnostic carries the prefix.
#: A Lean diagnostic's header; Lean may name the error after its severity (``error(lean.unknownIdentifier):``).
_DIAGNOSTIC = re.compile(r"^(?P<path>\S.*?):(?P<line>\d+):(?P<col>\d+): (?P<severity>\w+)(?:\([\w.]+\))?: (?P<rest>.*)$")
_CLAUSE = re.compile(r"^\s+(?P<name>\S+) \.\.\. (?P<glyph>\S+)\s*$")
#: An action header: a bare identifier indented two spaces inside the
#: preservation section.
_ACTION_NAME = re.compile(r"^ {2}[A-Za-z_][\w.]*\s*$")

#: Veil's implicit "this action cannot throw" obligation.  It is reported beside
#: the user's clauses but is not an invariant, so callers usually filter it out.
IMPLICIT_CLAUSE = "doesNotThrow"


#: The initializer, as an obligation's group and a goal's action: Veil's own name for it, which no
#: action of a model can have (Veil refuses `action initializer`: "already declared").
INITIALIZER = "initializer"

#: A derivation's own goal (`derive [D] from [S₁, …]`, `VeilHarness/Derive.lean`), as an obligation's group
#: and a goal's action: `D` follows from the `Sᵢ` in one state. `derive` is a keyword there, so no action of
#: a model has this name. Its theorem is `<D>_derived` (`goal_theorem`).
DERIVATION = "derive"


def goal_theorem(action: str, clause: str) -> str:
    """The theorem Veil names a goal's VC by (its primary form): `<action>_<clause>`, a derivation's
    `<clause>_derived`."""
    return f"{clause}_derived" if action == DERIVATION else f"{action}_{clause}"


@dataclass(frozen=True)
class Obligation:
    """One (group, clause) verification condition and its outcome."""

    group: str  # `INITIALIZER` or the action name
    clause: str
    status: str  # "proven" | "failed" | "unknown"
    counterexamples: tuple[str, ...] = ()
    backend: dict[str, Any] = field(default_factory=dict)

    @property
    def kind(self) -> str:
        return ("initiation" if self.group == INITIALIZER else "derivation" if self.group == DERIVATION
                else "preservation")

    def to_object(self) -> dict[str, Any]:
        return {
            "group": self.group,
            "clause": self.clause,
            "kind": self.kind,
            "status": self.status,
            "counterexamples": list(self.counterexamples),
            **self.backend,
        }


@dataclass(frozen=True)
class InvariantCheckResult:
    """Structured form of one ``#check_invariants`` run."""

    model: Path
    obligations: tuple[Obligation, ...]
    clauses: tuple[str, ...]
    actions: tuple[str, ...]
    stdout: str
    stderr: str
    errors: tuple[str, ...] = ()
    retained_source: Path | None = None
    _unparsed: bool = field(default=False, repr=False)
    #: The texts of what the run elaborated (`Sources`), when the harness reported them.
    sources: Sources | None = None
    #: How the run ran the solver beyond each goal's attempts (`solverReport` in VeilHarness:
    #: ``time_limit_margin``, ``options``), when the harness reported it.
    solver: dict[str, Any] | None = None
    #: With a rely–guarantee split (`composition.summary`): per original VC whether an attached proof
    #: composed from the split's obligations closed it and the SMT lemma axioms it depends on, and how
    #: each obligation was proved.
    composition: dict[str, Any] | None = None
    worker_restarts: int = 0
    #: The errors the agent's inputs caused: Lean's errors in its clauses or attached proofs, and
    #: the audit refusing a proof's axioms. Its to fix, unlike an error of Lean or the checker.
    input_errors: tuple[str, ...] = ()
    _completed_empty_selection: bool = field(default=False, repr=False)
    worker_restart_log: tuple[dict[str, Any], ...] = ()

    @property
    def failures(self) -> tuple[Obligation, ...]:
        return tuple(o for o in self.obligations if o.status == "failed")

    @property
    def status(self) -> str:
        """``inductive`` only when every obligation was discharged.

        An empty report is an error unless Lean completed an explicitly empty derivation selection.
        """

        if self.errors or ((self._unparsed or not self.obligations) and not self._completed_empty_selection):
            return "error"
        if any(o.status == "error" for o in self.obligations):
            return "error"
        if any(o.status == "timeout" for o in self.obligations):
            return "timeout"
        if any(o.status in ("unknown", "running", "waiting") for o in self.obligations):
            return "unknown"
        return "not_inductive" if self.failures else "inductive"

    def to_object(self) -> dict[str, Any]:
        return {
            "result": self.status,
            "model": str(self.model),
            "clauses": list(self.clauses),
            "actions": list(self.actions),
            "obligations": [o.to_object() for o in self.obligations],
            "failures": [o.to_object() for o in self.failures],
            "errors": list(self.errors),
            "source": str(self.retained_source) if self.retained_source else None,
            **({"sources": self.sources.to_object()} if self.sources is not None else {}),
            **({"solver": self.solver} if self.solver is not None else {}),
            **({"composition": self.composition} if self.composition is not None else {}),
            **({"worker_restarts": self.worker_restarts, "worker_restart_log": list(self.worker_restart_log)}
               if self.worker_restarts else {}),
            **({"input_errors": list(self.input_errors)} if self.input_errors else {}),
        }


#: The lake module of the commands a rely–guarantee split's text uses (`composition`).
COMPOSE_LIBRARY = "VeilRefinement.RelyGuarantee.Compose"


@dataclass(frozen=True)
class Composed:
    """What a rely–guarantee split adds to the original check (`composition.composed`):
    the driver's commands before and after the agent's sources."""

    prelude: str
    sources: str
    epilogue: str
    #: Each solver-proved obligation's key and whether its recorded configuration is replayed
    #: (`composition.Generator.configs`).
    configs: dict[str, dict[str, str]] = field(default_factory=dict)

    @property
    def text(self) -> str:
        return "\n".join((self.prelude, self.sources, self.epilogue))


#: The assertion kinds Veil's `Invariants` conjunction and its trusted
#: invariants are made of: an action goal's premises (`Sources.clauses`).
CLAUSE_KINDS = ("invariant", "safety", "trusted invariant")
#: What stands in `Sources.rest` for an action block, and for text that is not
#: the model's own (a splice, the limits before `#gen_spec`).
ACTION_GAP = "\x00"
SPLICE_GAP = "\x01"


def text_digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class Sources:
    """The texts of what one invariant check elaborated, cut by the ranges
    Lean reported for the module's declarations (``#harness_check``'s
    ``.sources``): every clause (`CLAUSE_KINDS`, whether from the invariant
    file or the model), every action and the initializer, the rest of the
    model (its own text, without the action blocks), the primary induction
    goals as (action, property), the SMT solver's timeout, a digest of the
    attached proofs, the solver's resource limit per query (None when the
    run set none), and the names of the model's assumptions (their texts are in
    ``rest``). ``clauses`` come in the module's order, the order of the
    invariant's conjuncts; ``ordered`` is False for sources read back from an
    object that does not record it (``clause_order``, which `to_object` writes:
    a table row's keys are sorted). ``derived``: the clauses whose derivation
    (`derive`) the run elaborated, so that their goals were derived ones; None
    when not reported (a result of before). ``derivations``: the text of each
    derivation the run made, by derived clause: what its own goal
    (`DERIVATION`) states besides the clauses' texts."""

    clauses: dict[str, str]
    actions: dict[str, str]
    rest: str
    vcs: tuple[tuple[str, str], ...]
    smt_timeout: int | None
    proofs_sha: str
    smt_rlimit: int | None = None
    assumptions: tuple[str, ...] = ()
    ordered: bool = True
    derived: tuple[str, ...] | None = None
    #: The actions whose primary VCs are in the transition form (``using tr``); the others' are in wp.
    transitions: tuple[str, ...] = ()
    derivations: dict[str, str] = field(default_factory=dict)

    def action_text(self, action: str, target: str) -> str | None:
        """The text a goal's own statement stands on besides its target clause: its action's, or for a
        derivation's goal (`DERIVATION`) its derivation's. None when the check had none."""
        return self.derivations.get(target) if action == DERIVATION else self.actions.get(action)

    @property
    def rest_sha(self) -> str:
        return text_digest(self.rest)

    def to_object(self) -> dict[str, Any]:
        return {"clauses": dict(self.clauses), **({"clause_order": list(self.clauses)} if self.ordered else {}),
                "actions": dict(self.actions), "rest": self.rest,
                "rest_sha": self.rest_sha, "vcs": [list(vc) for vc in self.vcs],
                "smt_timeout": self.smt_timeout, "proofs_sha": self.proofs_sha,
                **({"smt_rlimit": self.smt_rlimit} if self.smt_rlimit is not None else {}),
                **({"assumptions": list(self.assumptions)} if self.assumptions else {}),
                **({"derived": list(self.derived)} if self.derived is not None else {}),
                **({"transitions": list(self.transitions)} if self.transitions else {}),
                **({"derivations": dict(self.derivations)} if self.derivations else {})}

    @classmethod
    def from_object(cls, value: Any) -> Sources:
        if not isinstance(value, dict):
            raise ValueError("sources must be an object")
        clauses, actions, rest = value.get("clauses"), value.get("actions"), value.get("rest")
        vcs, timeout, proofs = value.get("vcs"), value.get("smt_timeout"), value.get("proofs_sha")
        rlimit, assumptions = value.get("smt_rlimit"), value.get("assumptions", [])
        transitions, derivations = value.get("transitions", []), value.get("derivations", {})
        if (not isinstance(clauses, dict) or not isinstance(actions, dict) or not isinstance(rest, str)
                or not isinstance(vcs, list) or not isinstance(proofs, str)
                or not (timeout is None or type(timeout) is int) or not (rlimit is None or type(rlimit) is int)
                or not all(isinstance(k, str) and isinstance(v, str) for k, v in (*clauses.items(), *actions.items()))
                or not all(isinstance(vc, list) and len(vc) == 2 and all(isinstance(x, str) for x in vc)
                           for vc in vcs)
                or not isinstance(assumptions, list) or not all(isinstance(a, str) for a in assumptions)
                or not isinstance(transitions, list) or not all(isinstance(a, str) for a in transitions)
                or not isinstance(derivations, dict)
                or not all(isinstance(k, str) and isinstance(v, str) for k, v in derivations.items())):
            raise ValueError("malformed sources")
        recorded = value.get("clause_order")
        order: list = recorded if isinstance(recorded, list) else []
        ordered = (len(order) == len(clauses) and all(isinstance(name, str) for name in order)
                   and set(order) == set(clauses))
        return cls({name: clauses[name] for name in order} if ordered else dict(clauses), dict(actions), rest,
                   tuple((a, b) for a, b in vcs), timeout, proofs, rlimit, tuple(assumptions), ordered,
                   derived=_names(value.get("derived")), transitions=tuple(transitions),
                   derivations=dict(derivations))


def _names(value: Any) -> tuple[str, ...] | None:
    """``value`` as names, or None when it is no list of them."""
    return tuple(value) if isinstance(value, list) and all(isinstance(x, str) for x in value) else None


def read_sources(reported: Any, staged: str, spans: list[tuple[int, int]], proofs: str = "") -> Sources:
    """The `Sources` of a run of ``staged`` (the file Lean elaborated), from
    what ``#harness_check`` reported (``reported``: the ranges of the module's
    assertions and procedures in UTF-8 bytes, its primary goals, the solver's
    limits, the file's length) and where ``staged`` holds the model's own
    text (``spans``, from `materialize_model`, in characters). Each text is
    the file's exact text over the range Lean gave the declaring syntax.
    Raises ValueError when the report does not describe ``staged`` (another
    length, a range outside it or missing for a clause or an action, an
    action that is not within the model's own text)."""

    if not isinstance(reported, dict):
        raise ValueError("the harness reported no sources")
    data = staged.encode("utf-8")
    if reported.get("source_bytes") != len(data):
        raise ValueError(f"the harness read {reported.get('source_bytes')} bytes, not the {len(data)} staged")
    # Character offset of each UTF-8 byte offset that starts a character.
    chars: dict[int, int] = {}
    at = 0
    for index, char in enumerate(staged):
        chars[at] = index
        at += len(char.encode("utf-8"))
    chars[at] = len(staged)

    def cut(entry: Any) -> tuple[str, str, tuple[int, int] | None]:
        if not isinstance(entry, dict) or not isinstance(entry.get("name"), str) or not isinstance(entry.get("kind"), str):
            raise ValueError(f"malformed declaration {entry!r}")
        found = entry.get("range")
        if found is None:
            return entry["name"], entry["kind"], None
        if (not isinstance(found, list) or len(found) != 2 or not all(type(x) is int for x in found)
                or found[0] not in chars or found[1] not in chars or found[0] > found[1]):
            raise ValueError(f"{entry['name']}: range {found!r} is not within the staged file")
        return entry["name"], entry["kind"], (chars[found[0]], chars[found[1]])

    clauses: dict[str, str] = {}
    assumptions: list[str] = []
    for name, kind, where in map(cut, reported.get("assertions") or []):
        if kind == "assumption":
            assumptions.append(name)
        if kind not in CLAUSE_KINDS:
            continue
        if where is None or name in clauses:
            raise ValueError(f"clause {name}: no source range, or declared twice")
        clauses[name] = staged[where[0]:where[1]]
    actions: dict[str, str] = {}
    blocks: list[tuple[int, int]] = []
    for name, kind, where in map(cut, reported.get("procedures") or []):
        if kind not in ("initializer", "action"):
            continue
        if where is None or name in actions:
            raise ValueError(f"action {name}: no source range, or declared twice")
        if not any(start <= where[0] and where[1] <= start + size for start, size in spans):
            raise ValueError(f"action {name} is not within the model's own text")
        actions[name] = staged[where[0]:where[1]]
        blocks.append(where)
    rest: list[str] = []
    for start, size in spans:
        stop, at = start + size, start
        for first, last in sorted(b for b in blocks if start <= b[0] and b[1] <= stop):
            rest += [staged[at:first], ACTION_GAP]
            at = last
        rest += [staged[at:stop], SPLICE_GAP]
    derivations: dict[str, str] = {}
    for entry in reported.get("derivations") or []:
        name, _, where = cut({**entry, "kind": "derivation"} if isinstance(entry, dict) else entry)
        if where is None or name in derivations:
            raise ValueError(f"derivation of {name}: no source range, or made twice")
        derivations[name] = staged[where[0]:where[1]]
    vcs = reported.get("vcs")
    timeout, rlimit = reported.get("smt_timeout"), reported.get("smt_rlimit")
    if (not isinstance(vcs, list) or not all(isinstance(vc, list) and len(vc) == 2
                                             and all(isinstance(x, str) for x in vc) for vc in vcs)):
        raise ValueError("malformed goal list")
    return Sources(clauses, actions, "".join(rest), tuple((a, b) for a, b in vcs),
                   timeout if type(timeout) is int else None, text_digest(proofs.strip()),
                   rlimit if type(rlimit) is int and rlimit > 0 else None, tuple(assumptions),
                   derived=_names(reported.get("derived")),
                   transitions=tuple(str(a) for a in reported.get("transitions") or []), derivations=derivations)


#: What an obligation records, as ``how``, of the rung that decided it (`smt_cache`).
RUNG_ROUTES = ("ladder:0", "ladder:1", "ladder:2", "picked", "replay")


@dataclass(frozen=True)
class Rung:
    """One rung of a goal's attempts (``#harness_check``'s rungs, `HarnessRung`):
    a pair of attempts, without and then with finite model finding, from the
    clauses ``premises`` (all of them when None) and the model's assumptions
    ``assumptions`` (all of them when None) under the solver limit
    ``timeout`` in seconds (the run's when None) and the resource limit per
    solver query ``rlimit`` (the run's when None, none when 0); with ``fmf`` (``off`` or
    ``on``), one attempt, with that setting alone. ``tag`` names its attempts
    (``_<tag>_fmf_off``; none when empty), ``how`` is what the goal's obligation
    records when the rung proves it. A goal with rungs is attempted on them, in
    order, alone. With ``show_model``, a model its premises admit is given on the
    goal's obligation apart, as ``premises_model`` (`with_rungs`).

    ``frame`` is Veil's frame proof (`veil_frame`: the action leaves every field the goal's clause
    reads unchanged) on the rung: ``auto``, before its solver attempts when its clauses include the
    goal's own, the one clause a frame proof uses; ``only``, it alone; ``off``, never. The harness
    makes the frame proof once, before every rung, for the first rung it may stand for, and names
    it for that rung (``_<tag>_FRAME``)."""

    tag: str
    how: str
    premises: tuple[str, ...] | None = None
    timeout: int | None = None
    show_model: bool = False
    fmf: str | None = None
    rlimit: int | None = None
    assumptions: tuple[str, ...] | None = None
    frame: str = "auto"
    backend: str | None = None
    # The harness's whole-attempt deadline, before its margin, when different from the solver's.
    attempt_timeout: int | None = None

    @property
    def narrowed(self) -> bool:
        """Whether the rung keeps fewer than all clauses or all assumptions: a model its attempts
        find is then never a counterexample, and a goal it leaves undecided says nothing of the goal."""
        return self.premises is not None or self.assumptions is not None

    def to_object(self) -> dict[str, Any]:
        return {"tag": self.tag, "premises": None if self.premises is None else list(self.premises),
                "timeout": self.timeout, "show_model": self.show_model, "fmf": self.fmf, "rlimit": self.rlimit,
                "frame": self.frame, **({"assumptions": list(self.assumptions)} if self.assumptions is not None else {}),
                **({"backend": self.backend} if self.backend is not None else {}),
                **({"attempt_timeout": self.attempt_timeout} if self.attempt_timeout is not None else {})}


#: What ``premises_model`` says it is.
PREMISES_MODEL_NOTE = ("a model of the picked clauses (and of the picked assumptions, when named) only, NOT a "
                       "counterexample to the invariant: it shows which fact your argument is missing")


#: What a check's ``select`` answers: the goals to run, or the goals with the rungs of those that have their own.
Selection = Iterable[tuple[str, str]] | Mapping[tuple[str, str], Sequence[Rung]]


def check_rungs(rungs: Mapping[tuple[str, str], Sequence[Rung]], sources: Sources) -> None:
    """Refuse rungs the harness cannot run as meant: a clause not in the check, a malformed tag or
    route, an assumption the model does not have, two rungs of one goal with one tag, a limit that is not a positive number of seconds, a
    resource limit that is not a number, a finite-model-find setting that is not ``off`` or ``on``, a frame
    setting that is not ``auto``, ``only`` or ``off``."""

    for goal, items in rungs.items():
        tags = [rung.tag for rung in items]
        if len(set(tags)) != len(tags):
            raise ValueError(f"the rungs of {goal[0]}/{goal[1]} repeat a tag: {tags}")
        for rung in items:
            if not re.fullmatch(r"[A-Za-z0-9]*", rung.tag) or rung.how not in RUNG_ROUTES:
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has tag {rung.tag!r} and route {rung.how!r}")
            if rung.timeout is not None and (type(rung.timeout) is not int or rung.timeout < 1):
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has the limit {rung.timeout!r}")
            if rung.attempt_timeout is not None and (type(rung.attempt_timeout) is not int
                                                     or rung.attempt_timeout < (rung.timeout or 1)):
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has the attempt limit {rung.attempt_timeout!r}")
            if rung.rlimit is not None and (type(rung.rlimit) is not int or rung.rlimit < 0):
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has the resource limit {rung.rlimit!r}")
            if rung.backend not in (None, "smgmt"):
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has the backend {rung.backend!r}")
            if rung.frame not in ("auto", "only", "off"):
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has the frame setting {rung.frame!r}")
            if rung.fmf not in (None, "off", "on"):
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} has the fmf setting {rung.fmf!r}")
            if goal[0] == DERIVATION and rung.assumptions is not None:
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} names assumptions: a derivation's goal keeps "
                                 "them all")
            if goal[0] == DERIVATION and rung.premises is not None:
                from .smt_cache import derivation_sources
                sources_of = derivation_sources(sources.derivations.get(goal[1], ""))
                outside = [name for name in rung.premises if name not in sources_of]
                if outside:
                    raise ValueError(f"a rung of {goal[0]}/{goal[1]} names premises that are no sources of its "
                                     f"derivation: {', '.join(outside)}")
            unknown = [name for name in rung.premises or () if name not in sources.clauses]
            if unknown:
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} names no clause of the check: {', '.join(unknown)}")
            unknown = [name for name in rung.assumptions or () if name not in sources.assumptions]
            if unknown:
                raise ValueError(f"a rung of {goal[0]}/{goal[1]} names no assumption of the model: "
                                 f"{', '.join(unknown)}")


def _attempted_rung(obligation: Obligation, rungs: Sequence[Rung]) -> Rung | None:
    """The proven rung, or the last rung that ran, from its discharger's name:
    ``<vc>_<index>_<tag>_fmf_<setting>``, or ``<vc>_<index>_fmf_<setting>`` for an empty tag; the frame
    proof's, ``<vc>_<index>_<tag>_FRAME``, is the rung's it was made for."""

    base = str(obligation.backend.get("vc_name", ""))
    tags = set()
    for variant in obligation.backend.get("dischargers") or []:
        for discharger in variant:
            name = str(discharger.get("name", ""))
            found = re.fullmatch(re.escape(base) + r"_\d+(?:_([A-Za-z0-9]+))?(?:_fmf_\w+|_FRAME)", name)
            if found is not None:
                tag = found.group(1) or ""
                status = discharger.get("status")
                if obligation.status == "proven" and status == "proven":
                    return next((rung for rung in rungs if rung.tag == tag), None)
                if status in ("proven", "disproven", "unknown", "timeout", "error", "running"):
                    tags.add(tag)
    return next((rung for rung in reversed(rungs) if rung.tag in tags), None) if obligation.status != "proven" else None


def with_rungs(result: InvariantCheckResult, rungs: Mapping[tuple[str, str], Sequence[Rung]],
               models: Mapping[str, Any] | None = None) -> InvariantCheckResult:
    """Attach the run's rung metadata to its obligations."""
    if not rungs:
        return result
    return dataclasses.replace(result, obligations=_obligations_with_rungs(result.obligations, rungs, models))


def _obligations_with_rungs(obligations: Sequence[Obligation], rungs: Mapping[tuple[str, str], Sequence[Rung]],
                            models: Mapping[str, Any] | None) -> tuple[Obligation, ...]:
    """Each goal a rung proved records it (`smt_cache`): ``how``, the rung's
    ``rung`` tag, ``premises`` (sorted) when the rung kept some of the clauses, ``assumptions`` (sorted)
    when it kept some of the model's assumptions, and
    ``rung_timeout`` and ``rung_rlimit`` when it had limits of its own. A goal not proven whose every rung kept some
    of the clauses or of the assumptions says so (``premises_only``), and one whose rung shows its models
    (`Rung.show_model`) gives the models its attempts found (``models``, by attempt, as
    ``#harness_check`` kept them) as ``premises_model``, with what they are: never a
    counterexample, never in ``counterexamples``."""

    annotated = []
    for obligation in obligations:
        items = rungs.get((obligation.group, obligation.clause))
        attempted = _attempted_rung(obligation, items) if items else None
        rung = attempted if obligation.status == "proven" else None
        extra: dict[str, Any] = {}
        if rung is not None:
            extra = {"how": rung.how, "rung": rung.tag}
            if rung.premises is not None:
                extra["premises"] = sorted(rung.premises)
            if rung.assumptions is not None:
                extra["assumptions"] = sorted(rung.assumptions)
            if rung.timeout is not None:
                extra["rung_timeout"] = rung.timeout
            if rung.rlimit is not None:
                extra["rung_rlimit"] = rung.rlimit
        elif items and all(item.narrowed for item in items):
            extra = {"premises_only": True}
        if attempted is not None and attempted.backend is not None:
            extra["smt_backend"] = attempted.backend
        if rung is None and attempted is not None:
            extra["attempted_premises"] = {
                "clauses": list(attempted.premises) if attempted.premises is not None else "all",
                "assumptions": list(attempted.assumptions) if attempted.assumptions is not None else "all",
            }
        if rung is None and items and models and any(item.show_model for item in items):
            found = [{"attempt": str(d.get("name")),
                      "models": [{"raw": m.get("raw"), "structured": m.get("structuredJson")}
                                 for m in (models[str(d.get("name"))].get("counterexamples") or []) if m]}
                     for variant in obligation.backend.get("dischargers") or [] for d in variant
                     if isinstance(models.get(str(d.get("name"))), dict)]
            if found:
                extra["premises_model"] = {"note": PREMISES_MODEL_NOTE, "attempts": found}
        if extra:
            obligation = dataclasses.replace(obligation, backend={**obligation.backend, **extra})
        annotated.append(obligation)
    return tuple(annotated)


class _SourcesWatch:
    """Reads ``#harness_check``'s ``.sources`` report while Lean runs
    (`read_sources`), and, given ``select``, answers it with the goals to run:
    the selection file the harness waits for (``{"run": [[action, property],
    ...]}``, with ``"rungs"`` for the goals that have their own, `Rung`; or
    ``{"error": reason}``)."""

    def __init__(self, report: Path, staged: str, spans: list[tuple[int, int]], proofs: str,
                 select: Callable[[Sources], Selection] | None, selection: Path) -> None:
        self.report, self.staged, self.spans, self.proofs = report, staged, spans, proofs
        self.select, self.selection = select, selection
        self.sources: Sources | None = None
        self.solver: dict[str, Any] | None = None
        self.selected: list[tuple[str, str]] | None = None
        self.rungs: dict[tuple[str, str], tuple[Rung, ...]] = {}
        self.problem: str | None = None
        self.done = False
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._watch, daemon=True)

    def __enter__(self) -> _SourcesWatch:
        self._thread.start()
        return self

    def __exit__(self, *_exc: object) -> None:
        self._stop.set()
        self._thread.join()
        if not self.done:
            self.poll()

    def _watch(self) -> None:
        while not self._stop.is_set() and not self.poll():
            self._stop.wait(0.05)

    def poll(self) -> bool:
        """Read the report once it is there; True once it has been read."""
        if self.done or not self.report.exists():
            return self.done
        self.done = True
        answer: dict[str, Any]
        try:
            reported = json.loads(self.report.read_text(encoding="utf-8"))
            self.sources = read_sources(reported, self.staged, self.spans, self.proofs)
            solver = reported.get("solver")
            self.solver = solver if isinstance(solver, dict) else None
            if self.select is not None:
                picked = self.select(self.sources)
                if isinstance(picked, Mapping):
                    self.rungs = {goal: tuple(items) for goal, items in picked.items() if items}
                    check_rungs(self.rungs, self.sources)
                self.selected = sorted(set(picked))
            answer = {"run": [list(vc) for vc in self.selected or []]}
            if self.rungs:
                answer["rungs"] = {f"{action}\u0000{prop}": [rung.to_object() for rung in items]
                                   for (action, prop), items in self.rungs.items()}
        except Exception as exc:  # a malformed report or a failing selection: the check fails, saying why
            self.problem = f"{type(exc).__name__}: {exc}"
            answer = {"error": self.problem}
        if self.select is not None:
            temporary = self.selection.with_name(self.selection.name + ".tmp")
            temporary.write_text(json.dumps(answer), encoding="utf-8")
            temporary.rename(self.selection)
        return True


def _located_diagnostics(stdout: str) -> list[tuple[str, int | None, list[str]]]:
    """Group Lean output into ``(severity, line, body-lines)`` diagnostics.

    The first diagnostic's header text is kept as the first body line so a
    report that starts on the header line (``... error: Initialization must
    establish ...``) is not lost. ``line`` is where Lean located the
    diagnostic; None for output before any header (Lean prints information
    without a position).
    """

    blocks: list[tuple[str, int | None, list[str]]] = []
    current: tuple[str, int | None, list[str]] | None = None
    for line in stdout.splitlines():
        match = _DIAGNOSTIC.match(line)
        if match:
            current = (match.group("severity"), int(match.group("line")), [match.group("rest")])
            blocks.append(current)
        elif current is not None:
            current[2].append(line)
        else:
            # Output before any diagnostic header: a successful check prints its
            # report unprefixed.
            current = ("information", None, [line])
            blocks.append(current)
    return blocks


def _parse_report(lines: list[str]) -> tuple[list[Obligation], list[str]]:
    """Parse one rendered ``#check_invariants`` body.

    The report is indentation-structured::

        Initialization must establish the invariant:
          <clause> ... <glyph>
        The following set of actions must preserve the invariant ...:
          <action>
            <clause> ... <glyph>
              Counterexample (WP):
                ...

    A ``<clause> ... <glyph>`` line is unambiguous, so clauses anchor the parse:
    a bare line in the action section is an action header, and anything after a
    clause that is neither is that clause's counterexample text.
    """

    obligations: list[Obligation] = []
    actions: list[str] = []
    group = INITIALIZER
    in_actions = False
    pending: list[str] = []

    def flush() -> None:
        nonlocal pending
        text = "\n".join(pending).strip("\n")
        if text.strip() and obligations:
            last = obligations[-1]
            obligations[-1] = Obligation(last.group, last.clause, last.status, (*last.counterexamples, text))
        pending = []

    for line in lines:
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith(_INIT_HEADER):
            flush()
            group, in_actions = INITIALIZER, False
            continue
        if stripped.startswith(_ACTIONS_HEADER):
            flush()
            in_actions = True
            group = ""
            continue
        match = _CLAUSE.match(line)
        if match:
            flush()
            glyph = match.group("glyph").rstrip('\ufe0f')
            status = {PASS_GLYPH: "proven", FAIL_GLYPH: "failed", "💥": "error",
                      "⏱": "timeout", "⏳": "waiting"}.get(glyph, "unknown")
            obligations.append(Obligation(group, match.group("name"), status))
            continue
        # In the action section a bare identifier at the shallowest indent names
        # the action whose obligations follow.
        if in_actions and _ACTION_NAME.match(line):
            flush()
            group = stripped
            actions.append(group)
            continue
        if obligations:
            pending.append(line)
    flush()
    return obligations, actions


@dataclass(frozen=True)
class CheckOutput:
    """What one Lean run of a model with ``#check_invariants`` printed."""

    obligations: tuple[Obligation, ...]
    actions: tuple[str, ...]
    #: Error diagnostics that are not the report, each with the line Lean
    #: located it at (None when unknown).
    errors: tuple[tuple[int | None, str], ...]
    #: Whether a report was printed at all.
    seen_report: bool
    #: Veil can report unsuccessful VC checks as a Lean error diagnostic.
    violation_is_error: bool
    #: Veil's warnings that it could not build the local form of a predicate
    #: or of the action goals (`LOCAL_VCS_MISSING`), as they were printed.
    locality_warnings: tuple[str, ...] = ()


def parse_check_output(stdout: str) -> CheckOutput:
    """Split Lean's output into the ``#check_invariants`` report and the other errors."""

    obligations: list[Obligation] = []
    actions: list[str] = []
    errors: list[tuple[int | None, str]] = []
    warnings: list[str] = []
    seen_report = False
    violation_is_error = False
    for severity, line, body in _located_diagnostics(stdout):
        if severity == "warning" and body and _LOCALITY_WARNING.match(body[0]):
            warnings.append("\n".join(body).strip())
        # A passing report is printed unprefixed, so it lands in whatever
        # diagnostic block precedes it.  Split the block at the report's
        # first header: the lines before it are that diagnostic's own text.
        head = next(
            (i for i, text in enumerate(body) if _INIT_HEADER in text or _ACTIONS_HEADER in text),
            None,
        )
        if head is None:
            if severity == "error":
                errors.append((line, "\n".join(body).strip()))
            continue
        if severity == "error" and any(text.strip() for text in body[:head]):
            errors.append((line, "\n".join(body[:head]).strip()))
        seen_report = True
        parsed, parsed_actions = _parse_report(body[head:])
        if severity == "error" and any(o.status != "proven" for o in parsed):
            violation_is_error = True
        obligations.extend(parsed)
        actions.extend(parsed_actions)
    return CheckOutput(tuple(obligations), tuple(actions), tuple(errors), seen_report, violation_is_error,
                       tuple(warnings))


def materialize_model(
    model: Path,
    *,
    invariants: str = "",
    check: str = "#check_invariants",
    print_counterexamples: bool = True,
    proofs: str = '',
    audit: bool = False,
    text: str | None = None,
    guard: bool = False,
    spans: list[tuple[int, int]] | None = None,
    composed: Composed | None = None,
    agent: list[tuple[int, int]] | None = None,
    model_lemmas: str = "",
    clause_lemmas: str = "",
    mathlib: bool = False,
    options: Sequence[str] = (),
    given: str | None = None,
) -> str:
    """Splice candidate invariants and the check command into a model source,
    each in place of its marker line (`marker_lines`). ``text``: the source,
    when the caller has read it already (``model`` then only names it).
    ``spans``, when given, receives where the result holds the model's own
    text verbatim: ``(offset, length)`` pieces, in order (`read_sources`).

    With ``audit`` (the source then imports ``VeilHarness``), the proofs are
    bracketed by ``#harness_audit_begin``/``#harness_audit_new``: every
    declaration they make, whatever its kind, name or namespace, is audited
    for axioms before the check runs. With ``guard`` (likewise), each ``#gen_spec``
    runs under the harness's limits (`with_gen_spec_limits`), and the check
    (the first command of ``check``) is not run when ``#gen_spec`` could not
    build the local form of the action goals (``#harness_local_vcs``).
    ``composed``: a rely–guarantee split (`composition.composed`), spliced with
    the proofs: the driver's commands, which load the agent's sources (checked
    against the policy when they are read, `composition.source_files`).
    ``agent``, when given, receives where the result holds the agent's
    ``invariants`` and ``proofs``: ``(offset, length)`` pieces.
    ``model_lemmas`` and ``clause_lemmas``: the layer's lemma library
    (`lemma_library.splice_text`), the model lemmas before the clauses and the
    clause lemmas before the proofs, each audited (the source then imports
    ``VeilHarness``). ``mathlib``: `lemma_library.MATHLIB_IMPORTS` after the
    model's header, which every check of an invariant layer has, whether or not
    it splices a library, so that its text stays the same when one is added."""

    lines = (model.read_text(encoding="utf-8") if text is None else text).splitlines()
    markers = marker_lines(lines, str(model))
    # Agent-written text spliced into the model: clauses only, before `#gen_spec`
    # (an `assumption` or `trusted invariant` there would make every obligation
    # vacuous); no command that changes what the check means in the proofs.
    from .lemma_library import HELPER_NAMESPACE, MODEL, reserved_name
    from .lemma_library import problems as lemma_problems

    refused = [*clauses_only(invariants, "the invariant clauses"),
               *attached_proofs(proofs, "the attached proofs"),
               *lemma_problems(model_lemmas, "the model lemmas", MODEL, replay=True),
               *lemma_problems(clause_lemmas, "the clause lemmas", replay=True)]
    if (reserved_name(model_lemmas) or reserved_name(clause_lemmas)) and (
            reserved_name("\n".join(lines)) or reserved_name(invariants)):
        refused.append(f"`{HELPER_NAMESPACE}` is reserved for lemma helpers")
    if refused:
        raise InputRefused("refused to splice into " + model.name + ": " + "; ".join(refused))
    from .lemma_library import MATHLIB_IMPORTS

    preamble = "\n".join([*(f"import {m}" for m in MATHLIB_IMPORTS if mathlib), *options])
    header_end = max(header_import_lines(lines), default=-1) if preamble else None
    command = check
    # The check command, past the `set_option … in` lines it may start with (`harness_check_command`).
    bare = re.sub(r"\A(?:set_option [^\n]* in\n)*", "", check)
    if print_counterexamples and bare.startswith(("#check_invariants", "#harness_check")):
        command = "set_option veil.printCounterexamples true in\n" + check
    if guard:
        command = "#harness_local_vcs " + command
    spliced = quiet_proofs(proofs.strip()) if proofs.strip() else ""
    if clause_lemmas.strip():
        # Before the proofs, which may use them; audited with them.
        spliced = clause_lemmas.strip() + ("\n\n" + spliced if spliced else "")
        audit = True
    if composed is not None:
        # The split's views and obligations, the attached proofs, then the VCs
        # composed from the obligations (a VC with an attached proof keeps it).
        spliced = "\n".join((composed.prelude, composed.sources, spliced, composed.epilogue))
    if spliced and audit:
        spliced = "#harness_audit_begin\n" + spliced + "\n#harness_audit_new"
    lemmas = ("#harness_audit_begin\n" + model_lemmas.strip() + "\n#harness_audit_new\n"
              if model_lemmas.strip() else "")
    if given is not None:
        refused = clauses_only(given, "the given invariant")
        if refused:
            raise InputRefused("; ".join(refused))
        lemmas = "#given_reference\n" + given + "\n#end_given\n" + lemmas
    replacement = {INVARIANT_MARKER: lemmas + invariants.strip("\n"),
                   CHECK_MARKER: spliced + "\n" + command if spliced else command}
    if given is not None:
        replacement[INVARIANT_MARKER] += "\n#check_given_invariant"
    # Where the agent's text starts within each replacement, and its length.
    own = {INVARIANT_MARKER: (len(lemmas), len(invariants.strip("\n"))),
           CHECK_MARKER: (spliced.find(proofs.strip(), len(clause_lemmas.strip())), len(proofs.strip()))}
    placed: list[tuple[int, int]] = []
    out: list[str] = []
    # What of the model the result holds verbatim: (its offset, length, offset in the result).
    kept: list[tuple[int, int, int]] = []
    start = written = 0
    if header_end == -1:
        out.append(preamble)
        written += len(preamble) + 1
    for index, line in enumerate(lines):
        marker = markers.get(index)
        piece = line if marker is None else before_marker(line, marker)
        if piece is not None:
            kept.append((start, len(piece), written))
            out.append(piece)
            written += len(piece) + 1
        if index == header_end:
            out.append(preamble)
            written += len(preamble) + 1
        if marker is not None:
            at, size = own[marker.name]
            if size and at >= 0:
                placed.append((written + at, size))
            out.append(replacement[marker.name])
            written += len(out[-1]) + 1
        start += len(line) + 1
    result = "\n".join(out) + "\n"
    # Nothing spliced in may change how the model's own text reads (a comment
    # or a literal left open would swallow the code after it).
    if not same_lexing("\n".join(lines), result, kept):
        raise InputRefused(f"refused to splice into {model.name}: what is spliced in changes how the model "
                              "around it reads (a comment or a literal left open)")
    kept = _joined(kept)
    if guard:
        result, limited = _with_gen_spec_limits(result)
        kept = _compose(kept, limited)
        placed = [(at, size) for _, size, at in _compose([(at, size, at) for at, size in placed], limited)]
    if agent is not None:
        agent[:] = placed
    if spans is not None:
        spans[:] = [(to, size) for _at, size, to in kept]
    return result


def _joined(pieces: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    """Verbatim ``pieces`` (as `same_lexing` takes them, in order), those one
    character apart in both texts (a line and the next: the newline between
    them is verbatim too) joined into one; none empty."""

    joined: list[tuple[int, int, int]] = []
    for at, size, to in pieces:
        if joined and at == joined[-1][0] + joined[-1][1] + 1 and to == joined[-1][2] + joined[-1][1] + 1:
            first, length, written = joined[-1]
            joined[-1] = (first, length + 1 + size, written)
        else:
            joined.append((at, size, to))
    return [piece for piece in joined if piece[1]]


def _compose(first: list[tuple[int, int, int]], second: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    """The verbatim pieces of two rewrites in turn: ``first`` maps a source
    into an intermediate text, ``second`` the intermediate text into the
    result, each as ``(offset, length, offset in the rewritten text)``."""

    pieces = []
    for at, size, to in first:
        for at2, size2, to2 in second:
            start, stop = max(to, at2), min(to + size, at2 + size2)
            if start < stop:
                pieces.append((at + start - to, stop - start, to2 + start - at2))
    return pieces


def with_gen_spec_limits(text: str) -> str:
    """``text`` with `GEN_SPEC_LIMITS` before each ``#gen_spec`` command, on its
    line (the lines keep their numbers). The source must import the harness."""

    return _with_gen_spec_limits(text)[0]


def _with_gen_spec_limits(text: str) -> tuple[str, list[tuple[int, int, int]]]:
    """`with_gen_spec_limits`, and the pieces of ``text`` the result holds
    verbatim, as `same_lexing` takes them."""

    code = lex(text).code
    pieces: list[str] = []
    kept: list[tuple[int, int, int]] = []
    start = written = 0
    # Set the native option at VC generation, including in a certified head's standalone source.
    prefix = ("set_option veil.frame false " if framing_off() else "") + GEN_SPEC_LIMITS
    for match in _GEN_SPEC.finditer(code):
        kept.append((start, match.start() - start, written))
        pieces += [text[start:match.start()], prefix]
        written += match.start() - start + len(prefix)
        start = match.start()
    kept.append((start, len(text) - start, written))
    result = "".join(pieces) + text[start:]
    if not same_lexing(text, result, kept):
        raise VeilRunnerError("the limits put before #gen_spec change how the model around it reads")
    return result, kept


class Marker(NamedTuple):
    """A splice marker where it stands on its line (`marker_lines`)."""

    name: str
    column: int


def marker_lines(lines: list[str], name: str) -> dict[int, Marker]:
    """Where the splice markers stand in ``lines`` (the model ``name``): each
    marker by the index of its line.

    A marker is a line comment at code level (`lean_policy.code_markers`):
    its text in a literal or inside another comment is no marker. Code before
    it on its line stays, on a line of its own (`before_marker`); the rest of
    the line belongs to the comment and goes with the marker (left in, it
    would become Lean code). Refuses ``lines`` that cannot be lexed exactly
    (`lean_policy.ambiguity`), without exactly one of each marker, or with
    both on one line: one splice would be lost in the other's comment."""

    text = "\n".join(lines)
    problem = ambiguity(text, name)
    if problem is not None:
        raise VeilRunnerError(f"cannot locate the splice markers in {name}: {problem}")
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line) + 1)
    def line_of(offset: int) -> int:
        return bisect.bisect_right(starts, offset) - 1

    at = {marker: code_markers(text, marker) for marker in (INVARIANT_MARKER, CHECK_MARKER)}
    lines_of = {line_of(offset) for offsets in at.values() for offset in offsets}
    found: dict[int, Marker] = {}
    for marker, offsets in at.items():
        written = text.find(marker)
        if not offsets and written >= 0 and line_of(written) in lines_of:
            raise VeilRunnerError(f"{name}:{line_of(written) + 1}: {INVARIANT_MARKER!r} and {CHECK_MARKER!r} must "
                                  "be on separate lines")
        if len(offsets) != 1:
            hint = (" (its text stands inside a literal or another comment)"
                    if not offsets and written >= 0 else "")
            raise VeilRunnerError(f"{name} must contain exactly one {marker!r} marker, as a line comment of its "
                                  f"own; found {len(offsets)}{hint}")
        index = line_of(offsets[0])
        found[index] = Marker(marker, offsets[0] - starts[index])
    return found


def execution_source(text: str) -> str:
    """Supply splice markers for a model with a single standalone `#gen_spec`."""
    before = code_markers(text, INVARIANT_MARKER)
    after = code_markers(text, CHECK_MARKER)
    if before and after:
        return text
    lines = text.split("\n")
    command = re.compile(r"[ \t]*#gen_spec[ \t]*(?:--.*)?")
    specs = [index for index, (line, code) in enumerate(zip(lines, strip_comments(text).split("\n"), strict=True))
             if command.fullmatch(line.rstrip("\r")) and code.strip() == "#gen_spec"]
    if len(specs) != 1:
        raise VeilRunnerError("a model needs one standalone #gen_spec or explicit InVeil insertion markers")
    start = specs[0]
    if not after:
        lines.insert(start + 1, CHECK_MARKER)
    if not before:
        lines.insert(start, INVARIANT_MARKER)
    return "\n".join(lines)


def before_marker(line: str, marker: Marker) -> str | None:
    """The code before ``marker`` on its line, or None when there is none."""

    before = line[:marker.column]
    return before if before.strip() else None


def backend_obligations(results: dict[str, Any]) -> list[Obligation]:
    """Mirror Veil's primary/alternative status resolution; retain exact
    evidence, and which finite-model-find setting decided each goal (``fmf``)."""
    vcs = results.get('vcs', [])
    query_times = results.get('query_times') or {}
    obligations = []
    precedence = ('proven', 'disproven', None, 'error', 'timeout', 'unknown')
    for vc in vcs:
        meta = vc.get('metadata', {})
        if (meta.get('type') != 'induction' or vc.get('isDormant')
                or vc.get('alternativeFor') is not None):
            continue
        variants = [vc] + [alt for alt in vcs if alt.get('alternativeFor') == vc['id']
                           and not alt.get('isDormant')]
        statuses = [v.get('status') for v in variants]
        status = next((s for s in precedence if s in statuses), 'unknown')
        data = meta['data']
        group = data['action']
        diagnostics, models, examples = [], [], []
        # A VC closed by an attached (`@[veil]`, interactive) proof that uses
        # `sorry` is not proved. (SMT-trusted VCs also carry the flag: Veil
        # closes them by `admit`; that is its trust in the solver, not ours.)
        sorry_proof = any(_interactive_sorry(v) for v in variants)
        if sorry_proof and status == 'proven':
            status = 'error'
            diagnostics.append('the attached proof closing this goal uses sorry')
        active = False
        for variant in variants:
            for discharger in variant.get('timing', {}).get('dischargers', []):
                active = active or discharger.get('status') == 'running'
                if elapsed := query_times.get(discharger.get('name')):
                    discharger['query_seconds'] = elapsed
                outcome = discharger.get('result') or {}
                solver = outcome.get('data') or {}
                diagnostics.extend(solver.get('reasons', []))
                diagnostics.extend(outcome.get('exceptions', []))
                for model in solver.get('counterexamples', []):
                    if model:
                        models.append(model.get('structuredJson'))
                        examples.append(json.dumps(model.get('raw'), ensure_ascii=False))
        if status is None:
            status = 'running' if active else 'waiting'
        elif status == 'disproven':
            status = 'failed'
        # The finite-model-find setting of the attempt that decided the goal
        # (`fmfPortfolio` in VeilHarness): "off" or "on"; "frame" for Veil's frame
        # proof (`addFrameAttempt`), which calls no solver; None when none did.
        decided = {'proven': 'proven', 'failed': 'disproven'}.get(status)
        fmf = next(('frame' if name.endswith('_FRAME') else name.rsplit('_fmf_', 1)[1] for variant in variants
                    for discharger in variant.get('timing', {}).get('dischargers', [])
                    if decided is not None and discharger.get('status') == decided
                    and ('_fmf_' in (name := str(discharger.get('name', ''))) or name.endswith('_FRAME'))), None)
        obligations.append(Obligation(group,
            data['property'], status,
            tuple(examples),
            backend={'vc_id': vc['id'], 'vc_name': vc['name'],
                     'timing': vc.get('timing', {}), 'theorem': vc.get('theoremText'),
                     'diagnostics': diagnostics, 'counterexample_models': models,
                     'proof_has_sorry': vc.get('proofHasSorry', False), 'fmf': fmf,
                     'dischargers': [v.get('timing', {}).get('dischargers', []) for v in variants]}))
    return obligations


def _interactive_sorry(vc: dict[str, Any]) -> bool:
    """Whether ``vc`` was closed by an interactive discharger whose proof has `sorry`."""

    if not vc.get('proofHasSorry'):
        return False
    timing = vc.get('timing') or {}
    successful = timing.get('successfulDischargerId')
    return any(d.get('id') == successful and d.get('isInteractive')
               for d in timing.get('dischargers', []))


def merge_backend(rendered: list[Obligation], results: dict[str, Any]) -> list[Obligation]:
    examples = {(o.group, o.clause): o.counterexamples for o in rendered}
    return [Obligation(o.group, o.clause, o.status, examples.get((o.group, o.clause)) or o.counterexamples, o.backend)
            for o in backend_obligations(results)]


#: What `harness.fmf` takes (`VeilHarness.lean`): both finite-model-find settings, one after the other
#: (checks), or one attempt with one setting (measurements of a solver strategy).
FMF_SETTINGS = ("portfolio", "off", "on")


#: Default per-attempt time limit when no resource limit is set.
DEFAULT_SMT_SECONDS = 10

#: Conversion factor for explicit time budgets in cvc5 resource units.
UNITS_PER_SECOND = 300_000
#: A wall-clock ceiling's floor, in seconds (the Lean work around the solver), and the slowest
#: rate, in units per second, it allows for.
WALL_FLOOR_SECONDS = 30
SLOWEST_UNITS_PER_SECOND = 50_000


def rlimit_of(seconds: int) -> int:
    """The resource limit per query that stands for a time limit of ``seconds``."""
    return seconds * UNITS_PER_SECOND


def wall_ceiling(rlimit: int) -> int:
    """The wall-clock budget in seconds for finding a proof at this resource limit.
    A timeout can move proving on to another rung. Replays use `smt_cache.replay_hang_guard`."""
    return WALL_FLOOR_SECONDS + math.ceil(rlimit / SLOWEST_UNITS_PER_SECOND)


#: The default stages' resource limit per query. Explicit time budgets use `rlimit_of`.
DEFAULT_SMT_RLIMIT = 1_000_000


def harness_check_command(progress_file: Path, *, selection: Path | None = None, action: str | None = None,
                          fmf: str = "portfolio") -> str:
    """The ``#harness_check`` command of an invariant check: its progress file, the selection file
    it waits for (``selecting``), the one action it checks, and, unless ``fmf`` is the default
    ``portfolio``, the one finite-model-find setting each goal is attempted with."""

    if fmf not in FMF_SETTINGS:
        raise ValueError(f"fmf is one of {', '.join(FMF_SETTINGS)}, not {fmf!r}")
    # The derivation scope is a Lean keyword. Quote it so the command reads it as an identifier.
    lean_action = '«derive»' if action == DERIVATION else action
    command = ('#harness_check ' + json.dumps(str(progress_file))
               + (' selecting ' + json.dumps(str(selection)) if selection is not None else '')
               + (' ' + lean_action if lean_action else ''))
    return command if fmf == "portfolio" else f'set_option harness.fmf "{fmf}" in\n' + command


def composition_progress_file(progress_file: Path) -> Path:
    """The diagnostic snapshot written before the ordinary goal harness starts."""
    return progress_file.with_name(progress_file.name + '.composition.json')


def run_invariant_check(
    model: Path,
    *,
    invariants: str = "",
    project_root: Path | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    print_counterexamples: bool = True,
    keep_source: Path | None = None,
    action: str | None = None,
    progress_file: Path | None = None,
    proofs: str = '',
    select: Callable[[Sources], Selection] | None = None,
    fmf: str = "portfolio",
    smt_timeout: int | None = None,
    smt_rlimit: int | None = None,
    hand_smgmt_seconds: int | None = None,
    trace_smt_translation: bool = False,
    composed: Composed | None = None,
    model_lemmas: str = "",
    clause_lemmas: str = "",
    mathlib: bool = False,
    given: str | None = None,
    env: dict[str, str] | None = None,
) -> InvariantCheckResult:
    """Run ``#check_invariants`` on a model and return the parsed obligations.

    ``invariants`` is Lean source spliced at :data:`INVARIANT_MARKER`; passing
    the empty string checks the model's declared clauses alone.

    The result carries the `Sources` of the run. With ``select``, only the
    goals it picks from them, as (action, property), are run (and those with
    an interactive proof, and the ``doesNotThrow`` goals Veil starts at
    ``#gen_spec``): the others are removed before any discharger starts
    (``#harness_check … selecting``); given as a mapping, each goal with its rungs
    (`Rung`), and a goal a rung proved records it (`with_rungs`). A `VeilTimeoutError` carries the sources,
    selection and partial obligations with their rung metadata in its ``details``, when available. ``fmf``
    is the finite-model-find setting of each goal's attempts
    (`harness_check_command`). ``smt_timeout``: the solver's limit per attempt
    (``veil.smt.timeout``), in seconds, for the whole Lean run; None keeps
    Veil's default. ``smt_rlimit``: the solver's resource limit per query
    (``veil.smt.rlimit``, cvc5's ``rlimit-per``) for the whole run; None sets none.
    ``model_lemmas``, ``clause_lemmas``: the lemma library, spliced as
    `materialize_model` splices it. ``env``: what Lean's run adds to its environment, such as the
    search path of modules the model imports from outside the project (`ModelLayer.module_env`).
    """

    source_model = model.expanduser().resolve()
    if not source_model.is_file():
        raise VeilRunnerError(f"model file not found: {source_model}")
    # Lean must run from a project that can resolve the model's imports
    # *and* load Veil's precompiled SMT backend.  This repository's lakefile
    # depends on the Veil checkout, so it satisfies both.
    root = (project_root or repository_root()).expanduser().resolve()
    resolve_veil_root()  # fail early with a clear message
    if action and not re.fullmatch(r"[^\W\d][\w.']*", action):
        raise ValueError('invalid action name')
    if fmf not in FMF_SETTINGS:
        raise ValueError(f"fmf is one of {', '.join(FMF_SETTINGS)}, not {fmf!r}")
    if smt_timeout is not None and (type(smt_timeout) is not int or smt_timeout < 1):
        raise ValueError(f"smt_timeout is a positive number of seconds, not {smt_timeout!r}")
    if smt_rlimit is not None and (type(smt_rlimit) is not int or smt_rlimit < 1):
        raise ValueError(f"smt_rlimit is a positive number of resource units, not {smt_rlimit!r}")
    # The check is `#harness_check`, which tries every goal without and then with
    # finite model finding (`fmfPortfolio`) and waits for both attempts
    # (`harnessDone`; Veil's own wait in `#check_invariants` can end between
    # them), and attached proofs are audited by `#harness_audit_new` (every
    # declaration they make): the source needs the harness.
    build_harness(root, timeout=timeout)
    stage_dir = Path(tempfile.mkdtemp(prefix="inveil-invariants-"))
    # Without the caller's progress file, one of the run's own: the snapshot gives the obligations.
    confined = [stage_dir]
    composition_progress = None
    if progress_file is None:
        progress_file = stage_dir / 'progress.json'
    else:
        progress_file = progress_file.resolve()
        progress_file.parent.mkdir(parents=True, exist_ok=True)
        progress_file.unlink(missing_ok=True)
        Path(str(progress_file) + '.goals').unlink(missing_ok=True)
        companion = composition_progress_file(progress_file)
        companion.unlink(missing_ok=True)
        if composed is not None:
            composition_progress = companion
        confined.append(progress_file.parent)
    report = Path(str(progress_file) + '.sources')
    report.unlink(missing_ok=True)
    selection = stage_dir / 'selection.json'
    # The bridge observes the same VC manager, without modifying Veil.
    command = harness_check_command(progress_file, selection=selection if select is not None else None,
                                    action=action, fmf=fmf)
    if composed is not None and fmf != "portfolio":
        composed = dataclasses.replace(composed, prelude=f'set_option harness.fmf "{fmf}"\n' + composed.prelude)
    spans: list[tuple[int, int]] = []
    agent: list[tuple[int, int]] = []
    text = materialize_model(
        source_model,
        invariants=invariants,
        print_counterexamples=print_counterexamples and not action,
        check=command,
        proofs=proofs,
        audit=bool(proofs.strip()) or composed is not None,
        guard=True,
        spans=spans,
        composed=composed,
        agent=agent,
        model_lemmas=model_lemmas,
        clause_lemmas=clause_lemmas,
        mathlib=mathlib,
        given=given,
    )
    prefix = 'import VeilHarness\n' + (f'import {COMPOSE_LIBRARY}\n' if composed is not None else '')
    if given is not None:
        prefix += "import VeilHarness.GivenInvariant\n"
    text = prefix + text
    # The lines of the agent's clauses and proofs, as Lean numbers them.
    agent_lines = frozenset(line for at, size in agent
                            for line in range(text.count("\n", 0, at + len(prefix)) + 1,
                                              text.count("\n", 0, at + len(prefix) + size) + 2))
    spans = [(start + len(prefix), size) for start, size in spans]
    retained: Path | None = None
    # The split is part of what the run's proofs are: a changed obligation is a changed check.
    watch = _SourcesWatch(report, text, spans, proofs if composed is None else composed.text + proofs,
                          select, selection)
    try:
        staged = stage_dir / source_model.name
        staged.write_text(text, encoding="utf-8")
        options = []
        if smt_timeout is not None:
            options.append(f"-Dveil.smt.timeout={smt_timeout}")
        if smt_rlimit is not None:
            options.append(f"-Dveil.smt.rlimit={smt_rlimit}")
        if hand_smgmt_seconds is not None:
            options.append(f"-Dharness.handSmgmtSeconds={hand_smgmt_seconds}")
        if trace_smt_translation:
            options.append("-Dtrace.veil.smt.droppedHints=true")
        if composition_progress is not None:
            options.append(f"-Dinveil.rg.progressFile={composition_progress}")
            # Lean replaces this snapshot when it begins elaborating the split.
            try:
                safe_io.write_json(composition_progress.parent, composition_progress, {'phase': 'elaborating_model'})
            except OSError:
                pass  # Diagnostic I/O must not change the proof result.
        if keep_source is not None:
            keep_source.parent.mkdir(parents=True, exist_ok=True)
            keep_source.write_text(text, encoding="utf-8")
            keep_source.with_name(keep_source.name + ".args.json").write_text(json.dumps(options) + "\n",
                                                                             encoding="utf-8")
            retained = keep_source
        # Preparing Lean's setup may build stale imports: it counts against the run's time.
        end = time.monotonic() + timeout
        recovery = stage_dir / 'solver-worker'
        recovery.mkdir()
        stalled = recovery / 'stalled.json'
        abandoned: set[str] = set()
        restart_log: list[dict[str, Any]] = []
        replacement: dict[str, Any] | None = None
        try:
            argv, environment = lean_command(staged, options, root=root, env=env, timeout=timeout)
            environment = {**(environment or env or {}), 'INVEIL_SOLVER_WORKER_DIR': str(recovery)}
            with watch:
                while True:
                    remaining = end - time.monotonic()
                    if remaining <= 0:
                        raise VeilTimeoutError(f'invariant check timed out after {timeout}s')
                    if replacement is not None:
                        restart_log.append(replacement)
                    launch_ns = time.time_ns()
                    try:
                        completed = run_command(argv, cwd=root, timeout=math.ceil(remaining),
                                                env=environment, confine=confined, stalled_worker=stalled)
                        # A confined Lean runs under bwrap, which reports a child killed by a signal
                        # as exit status 128 + signo instead of Python's negative signal code.
                        if (completed.returncode not in (-signal.SIGABRT, 128 + signal.SIGABRT)
                                or "Stack overflow detected" not in completed.stderr + completed.stdout):
                            break
                        interrupted = _recover_stack_overflow(progress_file, recovery, launch_ns, abandoned)
                        if not interrupted:
                            break
                        abandoned.update(interrupted)
                        reason, reported = "solver_stack_overflow", interrupted
                        reaped_at_ms = time.time_ns() // 1_000_000
                    except VeilWorkerStalled:
                        reaped_at_ms = time.time_ns() // 1_000_000
                        try:
                            reason, reported = _worker_stall(stalled)
                        except (OSError, ValueError) as exc:
                            raise VeilRunnerError('invalid solver worker timeout report') from exc
                        if reported <= abandoned:
                            raise VeilRunnerError('replacement solver worker retried an abandoned attempt') from None
                        abandoned.update(reported)
                        stalled.replace(recovery / 'checkpoint.json')
                    finally:
                        # Each worker publishes .sources after elaborating the model. An older report
                        # can remain if this replacement timed out before reaching the check command.
                        if replacement is not None:
                            try:
                                elapsed_ns = report.stat().st_mtime_ns - launch_ns
                            except OSError:
                                pass
                            else:
                                if elapsed_ns >= 0:
                                    replacement['replacement_elaboration_ms'] = elapsed_ns // 1_000_000
                    attempt_key = 'interrupted_attempts' if reason == 'solver_stack_overflow' else 'stalled_attempts'
                    replacement = {'reason': reason, attempt_key: sorted(reported),
                                   'reaped_at_unix_ms': reaped_at_ms}
        except VeilTimeoutError as exc:
            exc.details.update(worker_restarts=len(restart_log), worker_restart_log=restart_log)
            if watch.sources is not None:
                exc.details['sources'] = watch.sources.to_object()
            if watch.selected is not None:
                exc.details['selected'] = [list(vc) for vc in watch.selected]
            try:
                partial = json.loads(progress_file.read_text(encoding='utf-8'))
            except (OSError, ValueError):
                partial = {}
            if isinstance(partial, dict) and isinstance(backend := partial.get('results'), dict):
                models = partial.get('premises_models')
                obligations = _obligations_with_rungs(backend_obligations(backend), watch.rungs,
                                                       models if isinstance(models, dict) else None)
                exc.details['obligations'] = [o.to_object() for o in obligations]
            raise
        backend = None
        models = None
        if progress_file.exists():
            structured = json.loads(progress_file.read_text())
            if structured.get('done') or completed.returncode != 0:
                backend = structured['results']
                models = structured.get('premises_models')
        if backend is None and completed.returncode == 0:
            raise VeilRunnerError("Lean returned no completed invariant check report")
        result = with_rungs(invariant_check_result(source_model, completed, retained_source=retained,
                                                   backend=backend, sources=watch.sources,
                                                   agent_lines=agent_lines), watch.rungs,
                            models if isinstance(models, dict) else None)
        if watch.problem is not None and select is not None:
            result = dataclasses.replace(result, errors=(*result.errors, watch.problem))
        if composed is not None:
            from .composition import summary

            result = dataclasses.replace(result, composition=summary(completed.stdout, composed.configs))
        # A derivation scope has no implicit action goals. Once all its goals are cached,
        # Lean confirms an empty selection with a completed structured report.
        empty_selection = (action == DERIVATION and watch.selected == [] and backend is not None
                           and completed.returncode == 0)
        return dataclasses.replace(result, solver=watch.solver, worker_restarts=len(restart_log),
                                   worker_restart_log=tuple(restart_log),
                                   _completed_empty_selection=empty_selection)
    finally:
        shutil.rmtree(stage_dir, ignore_errors=True)


def _recover_stack_overflow(progress: Path, directory: Path, launch_ns: int, abandoned: set[str]) -> set[str]:
    """A sampling snapshot identifies interrupted attempts, not the offending solver.
    Retry the same model and selection; the replacement rechecks completed proofs and
    resolves the sampled automatic attempts as unknown. Never import a proof from progress JSON.
    """
    try:
        if progress.stat().st_mtime_ns < launch_ns:
            return set()
        snapshot = json.loads(progress.read_text())
    except (FileNotFoundError, ValueError):
        return set()
    if snapshot.get("done") is not False:
        return set()
    results = snapshot["results"]
    interrupted = {
        d["name"]: max(0, results["serverTime"] - d["startTime"])
        for vc in results["vcs"] if vc["metadata"].get("data", {}).get("property") != IMPLICIT_CLAUSE
        for d in vc["timing"]["dischargers"]
        if d["status"] == "running" and d.get("isInteractive") is False and isinstance(d.get("startTime"), int)
    }
    fresh = interrupted.keys() - abandoned
    if not fresh:
        return set()
    path = directory / "checkpoint.json"
    checkpoint = json.loads(path.read_text()) if path.exists() else {"stalled": [], "attempts": [], "models": []}
    for name in sorted(fresh):
        checkpoint["attempts"].append({
            "name": name, "witness": None, "querySeconds": [],
            "result": {"status": "unknown", "time": interrupted[name], "data": {"reasons": ["WORKER_STACK_OVERFLOW"]}},
        })
    safe_io.write_json(directory, path, checkpoint)
    return fresh


def _worker_stall(path: Path) -> tuple[str, set[str]]:
    report = json.loads(path.read_text(encoding='utf-8'))
    entries = report.get('stalled') if isinstance(report, dict) else None
    if not isinstance(entries, list) or not all(
        isinstance(entry, list) and len(entry) == 2 and isinstance(entry[0], str)
        and type(entry[1]) is int and entry[1] >= 0 for entry in entries
    ):
        raise ValueError('expected discharger names and elapsed milliseconds')
    reason = report.get("reason")
    if reason not in ("stalled_solver_pool", "stalled_frontend_task", "memory_pressure"):
        raise ValueError("expected a worker restart reason")
    return reason, {entry[0] for entry in entries}


_SHORT_NAME = re.compile(r"(?<![\w.'`])([A-Z][0-9]?)(?![\w'])")


def clash_hint(error: str) -> str:
    """``error`` with a hint when it is an application type mismatch on a short capital name taken as a
    polymorphic global (``(t : Type ?u) → …``): a clause variable named like a global of Lean or Mathlib
    (`W` has been one) is read as that global, and the clause fails with no word of why."""

    if "Application type mismatch" not in error or "Type ?" not in error:
        return error
    names = sorted(set(_SHORT_NAME.findall(error)))
    if not names:
        return error
    listed = ", ".join(f"`{name}`" for name in names)
    return (error + f"\nHint: {listed} may be a global name here (Lean's or Mathlib's), not your clause's "
            "variable: rename the clause variable (for example `W` to `W1`).")


def invariant_check_result(model: Path, completed: subprocess.CompletedProcess[str], *,
                           retained_source: Path | None = None,
                           backend: dict[str, Any] | None = None,
                           sources: Sources | None = None,
                           agent_lines: frozenset[int] = frozenset()) -> InvariantCheckResult:
    """The ``#check_invariants`` result in one Lean run of ``model``; its
    obligations are taken from Veil's VC manager when ``backend`` (a
    ``#harness_check`` snapshot) is given. An error located on one of
    ``agent_lines`` (the agent's clauses and proofs), or the audit's refusal,
    is one of its ``input_errors``."""

    stdout, stderr = completed.stdout, completed.stderr
    output = parse_check_output(stdout)
    obligations = list(output.obligations)
    errors = [clash_hint(text) for _line, text in output.errors]
    input_errors = tuple(clash_hint(text) for line, text in output.errors
                         if line in agent_lines or AUDIT_FAILURE in text)
    if backend is not None:
        obligations = merge_backend(obligations, backend)
    # A failed verification report can intentionally make Lean exit 1. After any other failed exit,
    # even a complete VC snapshot can only describe the individual goals we saw.
    reported_violation = (completed.returncode == 1 and output.violation_is_error and not stderr.strip()
                          and any(o.status != "proven" for o in obligations))
    unexpected_exit = (completed.returncode != 0 and not reported_violation
                       and (completed.returncode != 1 or not errors or bool(stderr.strip())))
    if unexpected_exit:
        detail = (stderr if output.seen_report else stdout + "\n" + stderr).strip()[:4000]
        errors.append(f"Lean exited with code {completed.returncode}" + (f": {detail}" if detail else ""))
        # A diagnostic snapshot from a crashed process must not create cache rows or replay evidence.
        sources = None
    # The refusal says what is missing; #gen_spec's warnings, which limit ran out.
    if any(LOCAL_VCS_MISSING in error for error in errors):
        errors.extend(output.locality_warnings)
    return InvariantCheckResult(
        model=model,
        obligations=tuple(obligations),
        clauses=tuple(dict.fromkeys(o.clause for o in obligations)),
        actions=tuple(dict.fromkeys(output.actions)),
        stdout=stdout,
        stderr=stderr,
        errors=tuple(errors),
        retained_source=retained_source,
        _unparsed=not output.seen_report,
        sources=sources,
        input_errors=input_errors,
    )


def render_result(result: InvariantCheckResult) -> str:
    return json.dumps(result.to_object(), indent=2, sort_keys=True) + "\n"
