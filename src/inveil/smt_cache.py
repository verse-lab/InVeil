"""The SMT results table, and incremental invariant checks.

While an agent iterates on candidate clauses, most goals of a check were
already decided by an earlier one. After every invariant check, full, of one
action or incremental, the checker service appends to a table in the
package's proof workspace (`TABLE`, JSON lines) what the automatic SMT
dischargers decided: one ``check`` row per check, with the texts the check
elaborated (`inductive.Sources`: every clause, every action, the rest of the
model, the SMT timeout, a digest of the attached proofs),
and one ``vc`` row per goal it proved or left undecided (``unknown``). A goal
with an interactive proof, and one an SMT discharger disproved or failed on,
gets no row.

An incremental check (`plan`) reuses a row instead of running its goal:

* a ``proven`` row when the goal's target clause, its action and the rest of
  the model have the texts the row's check had, and every premise of the
  row is present now with its text, in the order the row's query had them
  (`PremiseOrders`). A row names every one of its premises, with their
  texts in its check: the clauses a discharger proved the goal from alone (a
  rung of the premise ladder, picked premises), or, for Veil's own attempt
  from the invariant conjunction, every clause the check had (a row of
  before says ``all_clauses`` for those). None for an initializer goal (Veil
  states it without them, `mkInductionPrecondition`). A row proven from some of
  the model's assumptions only names them (``assumptions``); one that names none
  had them all, as every row of before. Their texts are the model's (the rest of
  it), and fewer assumptions only make the goal stronger. So
  adding a clause keeps every row; editing or removing one drops the rows
  that had it as a premise, and so does moving one so that a row's premises
  come in another order. Of several such rows, the fastest by its recorded
  proving time (``seconds``; `preferred_row`), and of those about as fast
  (`SAME_SPEED`), the one with the fewest premises, then the newest.
* an ``unknown`` row, unless the caller asks to run undecided goals again,
  when, besides, its premises are all the clauses, exactly the same clauses
  with the same texts, the attached proofs are the same, the solver's limits
  then were at least today's (a resource limit, when the check sets one, and
  the timeout), and both finite-model-find settings were tried.
  (Fewer premises leaving a goal undecided say nothing of the goal.)

The proven rows and the hand proofs that decide a layer's goals this way are
its certificate (`coverage`): a goal with none is uncovered. A derivation
(`derive [D] from [S₁, …]`) has a goal of its own, ``derive``/``D``
(`inductive.DERIVATION`): ``D`` follows from the ``Sᵢ`` in one state. Its
rows are as an action goal's, with the derivation's text for the action's and
its sources for premises (the solver's attempt keeps them all, in the order
the derivation lists them, which its text records); its hand proof's row also
records the derivation's text (``derivation``). A derived clause's goal of an
action is covered through the derivation's goal's entry and its sources'
entries, and only once a check elaborated its derivation as it is now: each
``check`` row lists the derivations Lean made, by their text's digest
(``elaborated_derivations``, `elaborated`). An entry is
replayed exactly as it was proven, once (`replay_rungs`): from the clauses
it names, in its setting, under one and a half times its limit, with the
hypothesis `hinv` cut down to those clauses (``harness_keep_clauses``). That
keeps them in the module's order, not the order they are listed in, so the
replayed query is the recorded one only while the row's premises come in the
order they had then: each ``check`` row records the order of its clauses
(``clause_order``), and a row whose premises come in another order now is no
entry, as one whose premise was edited. A row of Veil's own attempt names
every clause its check had, so it stays an entry when a clause is added: its
replay keeps exactly those clauses, in that order.

A hand proof (an attached proof of one goal, `export_goal`) gets a
``proof`` row when it proved its goal, with its text's digest, the clauses
its proof may use and the layer's model (`ProofKey`, `model_key`). An
incremental check leaves out the proof, and reuses the row, when the proof's
text, the layer's model and manifest entry, and its goal's target clause
are what they were, and so are the clauses it may use: the ones it lists
(`unveil_named [c₁, c₂]`), every clause it had (`unveil_named`; a clause
added keeps the row), or exactly the clauses it had (a proof that reads
`hinv`). So a hand proof is checked again only when its goal or the clauses
it names change. A proof that names a declaration of the layer's lemma
library (`inveil.lemma_library`) records those modules, with the modules they
use, by digest (``lemmas``): its row is reused only while each is what it was.
One that uses a clause lemma may use any clause through it: it keeps its row
only while the clauses are exactly the ones it had.

Only the goals left are run (`inductive.run_invariant_check`'s ``select``);
the result lists every goal, the reused ones marked ``cached`` with the job
that decided them (`merge`). Its verdict is never a full check's: it says
``mode: incremental``, ``established: false``, and ``proven_incremental``
where a full check would say ``inductive``. The stage's record is a full
check, which proves every goal again: one with an entry by that entry alone
(`certify`), any other on the premise ladder. So the table needs no
protection: a row an agent edits proves its goal again, or fails.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import time
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field, replace
from functools import cache
from pathlib import Path
from typing import Any

from . import safe_io
from .inductive import DERIVATION, IMPLICIT_CLAUSE, INITIALIZER, Rung, Sources, goal_theorem, text_digest, wall_ceiling
from .ladder import PICKED_SMT_SECONDS
from .layers import layer_section
from .lean import repository_root, smgmt_environment
from .lean_policy import strip_comments
from .ledger import canonical, digest
from .lemma_library import CLAUSE, Library
from .proof_workspace import JOINT_COMMAND, WORKSPACE_DIR, joint_goal, obligation_id, theorem_name
from .vc_options import framing_off, selection_off

#: The table, below a package.
TABLE = Path(WORKSPACE_DIR) / "smt-results.jsonl"
#: The finite-model-find settings every automatic attempt at a goal tries
#: (`fmfPortfolio` in VeilHarness).
FMF_PORTFOLIO = ("off", "on")
INCREMENTAL = "incremental"
#: The invariant check of one attached proof alone (`check_proof`).
PROOF = "proof"
#: Multiplier for the recorded per-query solver budget during replay.
RLIMIT_REPLAY_FACTOR = 1.5
REPLAY_WALL_FLOOR_SECONDS = 300
REPLAY_LEAN_ALLOWANCE_SECONDS = 120
REPLAY_WALL_FACTOR = 4
SLOW_ENTRY_SECONDS = 30
#: The ``result`` of the ``vc`` row a full check writes for a goal whose entry did not prove it again
#: (`certify`), with the entry's job: the goal's rows of before are no entries any more (`coverage`), so
#: that only a proof made since closes it. The reasons that are the entry's failure, not the run's end.
ENTRY_FAILED = "entry_failed"
ENTRY_FAILURES = ("premises_insufficient", "resource_limit", "time_limit", "replay_timing_failure", "counterexample",
                  "no_local_form")
#: The obligation statuses a ``vc`` row keeps: proven, and undecided (Veil's
#: ``timeout`` is an undecided goal whose every attempt hit the solver timeout).
RECORDED = {"proven": "proven", "unknown": "unknown", "timeout": "unknown"}
#: The kinds of row: a check, a goal an SMT discharger decided, a hand proof, and a solver-proved
#: obligation of a decomposition spec (`lemma`: the configuration that decided it, which the next
#: check of its layer replays, `composition.lemma_rows`).
ROW_KINDS = ("check", "vc", "proof", "lemma")


def vc_kind(action: str, target: str) -> str:
    if target == IMPLICIT_CLAUSE:
        return "doesNotThrow"
    return "initiation" if action == INITIALIZER else "derivation" if action == DERIVATION else "preservation"


def action_of(obligation: dict) -> str:
    """The action of an obligation object or an exported goal's metadata: its ``group``. One written
    before the initializer's group was `INITIALIZER` says ``init`` for it, and is told from a goal of
    an action named ``init`` by its kind (``initiation``) or its theorem (Veil's ``initializer_<clause>``)."""
    group = str(obligation.get("group"))
    theorem = str(obligation.get("theorem") or "").rsplit(".", 1)[-1]
    old = group == "init" and (obligation.get("kind") == "initiation" or theorem.startswith(INITIALIZER + "_"))
    return INITIALIZER if old else group


def premises(action: str, clauses: dict[str, str], derivation: str | None = None) -> dict[str, str]:
    """A goal's premises: every clause, none for an initializer goal; a derivation's goal's, its sources
    (``derivation``: its text)."""
    if action == DERIVATION:
        return {name: clauses[name] for name in derivation_sources(derivation or "") if name in clauses}
    return {} if action == INITIALIZER else clauses


def row_premises(row: dict, check: dict) -> dict[str, str] | None:
    """The premises a ``vc`` row's goal was decided from, with their texts in
    the row's check: none, every clause of the check (``all_clauses``), or the
    clauses it lists. None when the row names a clause its check did not have."""

    clauses = check.get("clauses")
    listed = row.get("premises")
    if not isinstance(clauses, dict):
        return None
    if listed == "none":
        return {}
    if listed == "all_clauses":
        return clauses
    if not isinstance(listed, list) or not all(isinstance(name, str) and name in clauses for name in listed):
        return None
    return {name: clauses[name] for name in listed}


def premise_names(row: dict, check: dict | None) -> list[str] | None:
    """The clauses a ``vc`` row lists as its premises: its list, or, for a row
    of before that says ``all_clauses``, the clauses of its ``check`` row.
    None for an initializer goal's row, and when the check row is not known."""

    listed = row.get("premises")
    if isinstance(listed, list):
        return listed
    clauses = check.get("clauses") if check is not None else None
    return sorted(clauses) if listed == "all_clauses" and isinstance(clauses, dict) else None


class PremiseOrders:
    """The order a ``vc`` row's query had its premises in (`order`), from the ``check`` rows of one
    layer, in the table's order.

    ``harness_keep_clauses`` keeps the clauses it is given in the module's order, so that order, not
    the row's list, is the order of the replayed hypothesis. A ``check`` row records the module's order
    of its clauses (``clause_order``). A row's order is that of the first check row, from its own on,
    that records an order and has each of the row's premises with the row's text: its own check for a
    row written since checks record the order. A check row of before records none, and a row of such a
    check is held to the order its premises had at the first check since that recorded one: what it had
    before is not known (and was never checked before either)."""

    def __init__(self, checks: Iterable[dict]) -> None:
        self.checks = [c for c in checks if isinstance(c.get("job_id"), str)]
        self.at = {c["job_id"]: i for i, c in enumerate(self.checks)}
        self.found: dict[tuple[str, tuple[str, ...]], list[str] | None] = {}

    def order(self, row: dict, check: dict) -> list[str] | None:
        """``row``'s premises in its query's order; None when no check row says it (or the row has no
        premises to order)."""
        names = premise_names(row, check)
        clauses = check.get("clauses")
        if not names or not isinstance(clauses, dict) or not all(name in clauses for name in names):
            return None
        key = (str(check.get("job_id")), tuple(sorted(names)))
        if key not in self.found:
            wanted, self.found[key] = set(names), None
            for later in self.checks[self.at.get(key[0], len(self.checks)):]:
                recorded, had = later.get("clause_order"), later.get("clauses")
                if (isinstance(recorded, list) and isinstance(had, dict)
                        and all(had.get(name) == clauses[name] for name in names)):
                    kept = [name for name in recorded if name in wanted]
                    if len(kept) == len(wanted):
                        self.found[key] = kept
                        break
        return self.found[key]


def same_order(check: dict, clauses: dict[str, str]) -> bool:
    """Whether ``check`` (a ``check`` row) had ``clauses`` (a clause file's, in the file's order) in
    that order: else its sources are not the module's now. True for a check row of before, which
    records no order."""
    order = check.get("clause_order")
    return not isinstance(order, list) or [name for name in order if name in clauses] == list(clauses)


def moved_premises(then: list[str] | None, sources: Sources) -> tuple[str, ...]:
    """The premises (in ``then``, their query's order) whose place among them is another in the
    module's order now: none when that order is the same, or either is not known."""
    if then is None or not sources.ordered:
        return ()
    wanted = set(then)
    now = [name for name in sources.clauses if name in wanted]
    if len(now) != len(then):
        return ()
    return tuple(sorted(name for name, was in zip(now, then, strict=True) if name != was))


def _interactive(obligation: dict) -> bool:
    return any(isinstance(d, dict) and d.get("isInteractive")
               for variant in obligation.get("dischargers") or [] if isinstance(variant, list) for d in variant)


#: The name part of a derived clause's one discharger (`InVeil.derivedSuffix`).
DERIVED_DISCHARGER = "_derived"


def derived_obligation(obligation: dict) -> bool:
    """Whether ``obligation`` is a derived clause's goal (`derive`): decided by its sources' goals."""
    return any(isinstance(d, dict) and str(d.get("name", "")).endswith(DERIVED_DISCHARGER)
               for variant in obligation.get("dischargers") or [] if isinstance(variant, list) for d in variant)


def _attempts(obligation: dict) -> list[str]:
    """The finite-model-find settings of the attempts that ended."""
    found = []
    for variant in obligation.get("dischargers") or []:
        for d in variant if isinstance(variant, list) else []:
            name = str(d.get("name", "")) if isinstance(d, dict) else ""
            if "_fmf_" in name and d.get("status") in ("proven", "disproven", "unknown", "error", "timeout"):
                found.append(name.rsplit("_fmf_", 1)[1])
    return sorted(set(found), key=lambda s: (s != "off", s))


_DECLARATION = re.compile(r"(?<![\w.'])(theorem|lemma|def|abbrev|instance|example|axiom|opaque|structure|inductive)"
                          r"(?![\w'])")
_UNVEIL_NAMED = re.compile(r"(?<![\w.'])unveil_named(?![\w'])(\s*\[([^\]]*)\])?")
_CLAUSE = re.compile(r"(?<![\w.'])invariant(?![\w'])\s*\[\s*([^\]\s]+)\s*\]")


def clause_texts(invariants: str) -> dict[str, str] | None:
    """The clauses of a layer's clause file (`invariant [name] …` and
    nothing else, `lean_policy.clauses_only`), by name, without comments.
    None when a clause has no name."""

    code = strip_comments(invariants)
    starts = [m.start() for m in re.finditer(r"(?<![\w.'])invariant(?![\w'])", code)]
    # A clause ends where the next clause or derivation starts (`derivations`).
    ends = sorted([*starts[1:], *(m.start() for m in _DERIVE_START.finditer(code)), len(code)])
    found: dict[str, str] = {}
    for start in starts:
        named = _CLAUSE.match(code, start)
        if named is None:
            return None
        end = next(at for at in ends if at > start)
        found[named.group(1)] = " ".join(code[start:end].split())
    return found


#: A derivation in a clause file (`derive [D] from [S₁, …]`, `VeilHarness/Derive.lean`), at the start
#: of a line.
_DERIVE_START = re.compile(r"^derive(?![\w'])", re.MULTILINE)
_DERIVE = re.compile(r"derive\s*\[\s*([^\]\s]+)\s*\]\s*from\s*\[([^\]]*)\]")


@dataclass(frozen=True)
class Derivation:
    """A clause derived from others in a single state (`derive`): its sources, and its text's digest."""

    sources: tuple[str, ...]
    sha: str


def derivation_sources(text: str) -> tuple[str, ...]:
    """The sources a derivation's text (`derive [D] from [S₁, …]`) lists, in its order; none when it is not one."""
    named = _DERIVE.search(strip_comments(text))
    return tuple(part.strip() for part in named.group(2).split(",") if part.strip()) if named else ()


def derivation_sha(text: str) -> str:
    """The digest of a derivation's text, without comments, its whitespace collapsed: the same for its range in
    a check's sources and for its text in the clause file (`derivations`)."""
    return text_digest(" ".join(strip_comments(text).split()))


def derivations(invariants: str) -> dict[str, Derivation]:
    """The derivations of a layer's clause file, by derived clause: each from the start of its
    `derive` to the next clause or derivation, without comments. A derived clause's goals are
    proven from its derivation's goal and its sources' goals of the same action, never on their own."""

    code = strip_comments(invariants)
    clause_starts = [m.start() for m in re.finditer(r"(?<![\w.'])invariant(?![\w'])", code)]
    starts = [m.start() for m in _DERIVE_START.finditer(code)]
    found: dict[str, Derivation] = {}
    for start in starts:
        end = min([at for at in [*clause_starts, *starts] if at > start] + [len(code)])
        named = _DERIVE.match(code, start)
        if named is None:
            continue
        sources = tuple(part.strip() for part in named.group(2).split(",") if part.strip())
        found[named.group(1)] = Derivation(sources, text_digest(" ".join(code[start:end].split())))
    return found


def derived_goals(goals: Iterable[tuple[str, str]], derived: dict[str, Derivation],
                  sources: Sources) -> dict[tuple[str, str], dict]:
    """The goals of ``sources`` a derivation decides once ``goals`` are decided: a derived clause's
    goal of an action once the derivation's own goal (`inductive.DERIVATION`) is and each of its
    sources' goals of that action is, through other derivations too. Each as its ``derived`` row:
    the derivation and the sources it stands on."""

    have = set(goals)
    found: dict[tuple[str, str], dict] = {}
    changed = True
    while changed:
        changed = False
        for target, derivation in derived.items():
            for action in sources.actions:
                goal = (action, target)
                if goal in found or goal not in sources.vcs:
                    continue
                if (DERIVATION, target) in have and all((action, s) in have for s in derivation.sources):
                    found[goal] = {"row": "derived", "action": action, "target": target,
                                   "sources": list(derivation.sources), "sha": derivation.sha}
                    have.add(goal)
                    changed = True
    return found


def defer_derived(sources: Sources, reused: Iterable[tuple[str, str]]) -> dict[tuple[str, str], tuple[str, ...]]:
    """Keep derived goals with reused dependencies out of Lean, transitively.

    Lean's watcher requires live witnesses and would pull an omitted source back into the check.
    Only defer goals Lean has actually wired to its kernel-checked derivation lemma.
    """
    if not sources.derived:
        return {}
    made = derivations("\n".join(sources.derivations.values()))
    wired = {target: made[target].sources for target in sources.derived if target in made}
    pending = {goal: wired[goal[1]] for goal in sources.vcs if goal[0] != DERIVATION and goal[1] in wired}
    outside = set(reused)
    deferred: dict[tuple[str, str], tuple[str, ...]] = {}
    while newly := {goal: names for goal, names in pending.items()
                    if (DERIVATION, goal[1]) in outside or any((goal[0], name) in outside for name in names)}:
        deferred.update(newly)
        outside.update(newly)
        for goal in newly:
            pending.pop(goal)
    return deferred


def _derived_results(pending: dict[tuple[str, str], tuple[str, ...]], proven: set[tuple[str, str]],
                     primary: set[tuple[str, str]], live: set[tuple[str, str]]) -> dict[tuple[str, str], str]:
    """Resolve derived goals, then explain the ones with missing or alternative-form dependencies."""
    proven, primary = proven.copy(), primary.copy()
    left = dict(pending)
    while ready := [goal for goal, names in left.items() if (DERIVATION, goal[1]) in proven
                    and all((goal[0], name) in (proven if goal in live else primary) for name in names)]:
        proven.update(ready)
        primary.update(ready)
        for goal in ready:
            left.pop(goal)
    reasons = {}
    for (action, target), names in left.items():
        missing = [name for name in names if (action, name) not in proven]
        other = [name for name in names if (action, name) in proven and (action, name) not in primary]
        why = []
        if (DERIVATION, target) not in proven:
            why.append(f"derivation goal {DERIVATION}/{target} not proven")
        if missing:
            why.append(f"sources not proven: {', '.join(missing)}")
        if other:
            why.append(f"sources not proven in the form the derivation takes (its primary VC): {', '.join(other)}")
        reasons[(action, target)] = "; ".join(why)
    return reasons


def _primary_obligation(obligation: dict) -> bool:
    """Whether the run proved the primary VC, the first of the reported variants."""
    variants = obligation.get("dischargers") or []
    return bool(variants) and any(d.get("status") == "proven" for d in variants[0])


@dataclass(frozen=True)
class ProofKey:
    """What an attached proof file is checked again on: the one theorem it
    declares (a goal's, `export_goal`), its text's digest, and the clauses it
    may use: ``listed`` (`unveil_named [c₁, c₂]`), ``named`` (`unveil_named`:
    every clause, by name), or ``all`` (it reads the invariant otherwise)."""

    file: str
    theorem: str
    sha: str
    premises: str
    listed: tuple[str, ...] = ()
    #: The lemma modules it uses, with those they use: (name, digest of the text), by name.
    lemmas: tuple[tuple[str, str], ...] = ()
    #: A joint proof's (`prove_veil_invariant_goals`): the goals' theorems it proves, one per clause, and
    #: those clauses. Editing or removing any of them invalidates the whole proof.
    goals: tuple[str, ...] = ()
    clauses: tuple[str, ...] = ()

    @property
    def theorems(self) -> tuple[str, ...]:
        """The goals' theorems this proof proves: its own, or a joint proof's."""
        return self.goals or (self.theorem,)

    def to_object(self) -> dict[str, Any]:
        return {"file": self.file, "theorem": self.theorem, "sha": self.sha, "premises": self.premises,
                "listed": list(self.listed), **({"lemmas": dict(self.lemmas)} if self.lemmas else {}),
                **({"goals": list(self.goals), "clauses": list(self.clauses)} if self.goals else {})}


def proof_key(file: str, text: str, library: Library | None = None) -> ProofKey | None:
    """The key of an attached proof file, or None when it is not one goal's
    proof alone (it declares more, or other things) and is always checked.
    ``library``: the layer's lemma library, whose modules the proof uses."""

    code = strip_comments(text)
    declared = _DECLARATION.findall(code)
    joint = joint_goal(code)
    name = theorem_name(code)
    if joint is not None:
        # A joint proof (`prove_veil_invariant_goals`): that one command, and no declaration.
        if declared or code.count(JOINT_COMMAND) != 1 or joint.header not in code:
            return None
        proof = code[code.index(joint.header) + len(joint.header):]
    elif declared != ["theorem"] or name is None:
        return None
    else:
        proof = code[code.index(":="):] if ":=" in code else ""
    uses = _UNVEIL_NAMED.findall(code)
    reads = re.search(r"(?<![\w.'])(hinv|unveil|Invariants)(?![\w'])", proof)
    if len(uses) == 1 and reads is None:
        listed = tuple(part.strip() for part in uses[0][1].split(",") if part.strip()) if uses[0][0] else ()
        premises = "listed" if uses[0][0] else "named"
    else:
        listed, premises = (), "all"
    used = library.used_by(code) if library is not None else ()
    if any(module.kind == CLAUSE for module in used):
        # A clause lemma may unfold any clause: the proof is bound to them all.
        listed, premises = (), "all"
    lemmas = tuple(sorted((module.name, module.sha) for module in used))
    if joint is not None:
        return ProofKey(file, joint.theorem, text_digest(text), premises, listed, lemmas, joint.goals, joint.clauses)
    assert name is not None
    return ProofKey(file, name, text_digest(text), premises, listed, lemmas)


def model_key(captured: dict[str, bytes | None], layer: str) -> str:
    """A digest of the layer's own inputs but its clause file and its attached
    proofs (`model_fingerprint`): what a hand proof of one of its goals is
    bound to, beside its own text and the clauses it uses. Another layer's
    files are not in it."""

    # Imported lazily to avoid a cycle with the MCP service.
    from .checker_server import model_fingerprint

    data = json.loads(captured["inference.json"] or b"{}")
    hashes = model_fingerprint(captured, layer)
    clauses = layer_section(data, layer).get("invariants")
    if clauses:
        hashes.pop(str(Path(clauses)), None)
    return digest(canonical(hashes))


def reusable_proofs(table: Iterable[dict], *, layer: str, model: str, clauses: dict[str, str],
                    keys: Iterable[ProofKey], derived: dict[str, Derivation] | None = None) -> dict[str, dict]:
    """The ``proof`` rows of ``table`` that decide a goal without its proof
    being checked again (see the module docstring), by the proof's file.
    ``clauses``: the layer's clause file now (`clause_texts`); ``derived``: its
    derivations (`derivations`). A derivation's goal's proof holds while the
    derivation's text is what it was, and of the clauses only its target and
    sources count: its statement names no other."""

    now = {name: text_digest(text) for name, text in clauses.items()}
    rows_ = [row for row in table if row.get("row") == "proof" and row.get("layer") == layer]
    found: dict[str, dict] = {}
    for key in keys:
        held: dict[str, dict] = {}
        for theorem in key.theorems:
            for row in reversed(rows_):
                then = row.get("clauses")
                if (row.get("theorem") != theorem or row.get("sha") != key.sha or row.get("model") != model
                        or row.get("joint") != (key.theorem if key.goals else None) or not isinstance(then, dict)
                        or (row.get("lemmas") or {}) != dict(key.lemmas)):
                    continue
                target, initial = row.get("target"), row.get("action") == INITIALIZER
                if target in then and now.get(target) != then[target]:
                    continue
                derivation = (derived or {}).get(str(target)) if row.get("action") == DERIVATION else None
                if row.get("action") == DERIVATION and (derivation is None or row.get("derivation") != derivation.sha):
                    continue
                # A joint proof's clauses are each one of its goals: one edited or gone, and none holds.
                if any(now.get(name) != then.get(name) for name in key.clauses):
                    continue
                if initial:
                    premises_hold = True
                elif derivation is not None:
                    names = (*derivation.sources, *key.listed)
                    premises_hold = all(now.get(name) == then.get(name) for name in names)
                elif key.premises == "listed":
                    premises_hold = all(now.get(name) == then.get(name) for name in key.listed)
                elif key.premises == "named":
                    premises_hold = all(now.get(name) == sha for name, sha in then.items())
                else:
                    premises_hold = now == then
                if premises_hold:
                    held[theorem] = row
                    break
        if len(held) == len(key.theorems):
            first = held[key.theorems[0]]
            # A joint proof's row stands for all its goals (`proof_goals`).
            found[key.file] = ({**first, "covers": [[str(r.get("action")), str(r.get("target"))]
                                                    for r in held.values()]} if key.goals else first)
    return found


def proof_goals(row: dict) -> list[tuple[str, str]]:
    """The goals a hand proof's row (`reusable_proofs`) decides: its own, or each of a joint proof's."""
    covers = row.get("covers")
    if isinstance(covers, list):
        return [(str(a), str(t)) for a, t in covers]
    return [(str(row.get("action")), str(row.get("target")))]


@cache
def smgmt_profile() -> dict[str, str]:
    """The pins and configuration that a smgmt entry can be replayed with."""
    root = repository_root()
    packages = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    pinned = {item["name"]: item["rev"] for item in packages if item["name"] in ("cvc5", "smgmt", "veil")}
    binary = Path(smgmt_environment(root)["SMT_CVC5_PATH"])
    return {"profile": "inveil-smgmt-v1", "lean": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "cvc5_sha256": hashlib.sha256(binary.read_bytes()).hexdigest() if binary.is_file() else "unavailable",
            **pinned}


def _seconds(value: Any) -> float | None:
    if type(value) in (int, float) and 0 <= value < math.inf:
        return float(value)
    return None


def _proving_attempt(obligation: dict) -> dict:
    """The winning solver discharger, if any."""
    if obligation.get("status") != "proven" or obligation.get("fmf") == "frame":
        return {}
    for variant in obligation.get("dischargers") or []:
        for attempt in variant if isinstance(variant, list) else []:
            if (isinstance(attempt, dict) and attempt.get("status") == "proven" and not attempt.get("isInteractive")
                    and not str(attempt.get("name", "")).endswith("_FRAME")):
                return attempt
    return {}


def _attempt_seconds(attempt: dict) -> float | None:
    """The discharger's wall time, including Lean work for that attempt."""
    ms = _seconds(attempt.get("time"))
    return round(ms / 1000, 3) if ms is not None else None


def rows(payload: dict, *, job_id: str, layer: str, mode: str, action: str | None,
         finished_at: float | None = None) -> list[dict]:
    """The table rows of one finished invariant check: its ``check`` row and
    a ``vc`` row per goal it ran (not one it reused) that an automatic
    discharger proved or left undecided. None when the result carries no
    sources (the run did not reach the check)."""

    raw = payload.get("sources")
    if not isinstance(raw, dict):
        return []
    sources = Sources.from_object(raw)
    # Only an old result records a toolchain: kept on its rows, so that their entry keys stay the ones
    # recorded then (`entry_key`); nothing compares it.
    toolchain = {"toolchain": raw["toolchain"]} if isinstance(raw.get("toolchain"), str) else {}
    proofs = {str(theorem): key for key in raw.get("proof_keys") or [] if isinstance(key, dict)
              for theorem in (key.get("goals") or [key.get("theorem")])}
    # How the run ran the solver (`solverReport`), when the harness said: each row records it, so that the
    # configuration that decided a goal is written down with it.
    reported = payload.get("solver")
    solver: dict = reported if isinstance(reported, dict) else {}
    margin = solver.get("time_limit_margin")
    options = solver.get("options")
    finished = finished_at if finished_at is not None else time.time()
    found: list[dict] = [{
        "row": "check", "job_id": job_id, "layer": layer, "mode": mode, "action": action,
        "finished_at": finished, **toolchain,
        "smt_timeout": sources.smt_timeout, "proofs_sha": sources.proofs_sha, "rest_sha": sources.rest_sha,
        "rest": sources.rest, "clauses": sources.clauses, "actions": sources.actions,
        # The module's order of the clauses (the table's rows sort their keys): the order of a replayed
        # hypothesis (`PremiseOrders`). Not known for a result of before that does not record it.
        **({"clause_order": list(sources.clauses)} if sources.ordered else {}),
        "vcs": [list(goal) for goal in sources.vcs],
        "model": raw["model_key"] if isinstance(raw.get("model_key"), str) else None,
        "clause_shas": raw["clause_shas"] if isinstance(raw.get("clause_shas"), dict) else None,
        # The derivations the check elaborated, by derived clause, with their text's digest (`elaborated`).
        **({"elaborated_derivations": made} if isinstance(made := raw.get("elaborated_derivations"), dict) else {}),
        # The text of each derivation it made: what its goal's rows stand on besides the clauses, which a
        # certificate read from this row needs (`checker_server.certificate`).
        **({"derivations": sources.derivations} if sources.derivations else {})}]
    for obligation in payload.get("obligations") or []:
        if not isinstance(obligation, dict) or obligation.get("cached") or "vc_id" not in obligation:
            continue
        result = RECORDED.get(str(obligation.get("status")))
        group, target = obligation.get("group"), obligation.get("clause")
        if not isinstance(group, str) or not isinstance(target, str):
            continue
        entry = obligation.get("entry")
        if (isinstance(entry, dict) and entry.get("method") == "smt" and obligation.get("status") != "proven"
                and obligation.get("reason") in ENTRY_FAILURES):
            found.append({"row": "vc", "job_id": job_id, "layer": layer, "action": action_of(obligation),
                          "target": target, "result": ENTRY_FAILED, "reason": obligation.get("reason"),
                          "entry_job": entry.get("job_id"), "finished_at": finished})
            continue
        if isinstance(entry, dict) and entry.get("method") == "smt" and isinstance(obligation.get("replay"), dict):
            # Proven again by its entry: the entry is its row. (A row of the replay would record the
            # replay's limit, 1.5 times the entry's, and be replayed at 1.5 times that.)
            continue
        if _interactive(obligation):
            key = proofs.get(str(obligation.get("vc_name")))
            if result == "proven" and key is not None and isinstance(raw.get("model_key"), str):
                # A joint proof's row is its goal's: the goal's theorem, and the joint theorem it is derived from.
                joint = ({"theorem": obligation.get("vc_name"), "joint": key.get("theorem"),
                          "targets": key.get("clauses")} if key.get("goals") else {})
                # A derivation's goal's proof stands on the derivation's text too: its sources are its statement's.
                made = sources.derivations.get(target) if action_of(obligation) == DERIVATION else None
                found.append({"row": "proof", "job_id": job_id, "layer": layer, "action": action_of(obligation),
                              "target": target, **({"derivation": derivation_sha(made),
                                                   "derivation_sources": list(derivation_sources(made))}
                                                  if made is not None else {}),
                              "file": key.get("file"), "theorem": key.get("theorem"),
                              "sha": key.get("sha"), "premises": key.get("premises"), "listed": key.get("listed"),
                              **({"lemmas": key["lemmas"]} if key.get("lemmas") else {}),
                              "model": raw["model_key"], "clauses": raw.get("clause_shas"),
                              **joint, **toolchain, "finished_at": finished})
            continue
        if derived_obligation(obligation):
            # Decided by its sources (`derive`): no row of its own; its sources' rows decide it again.
            continue
        if result is None or (result == "unknown" and obligation.get("premises_only")):
            # Undecided from some of the clauses only: it says nothing of the goal (`plan`).
            continue
        name = action_of(obligation)
        target_text = sources.clauses.get(target, "" if target == IMPLICIT_CLAUSE else None)
        action_text = sources.action_text(name, target)
        if target_text is None or action_text is None:
            continue
        # The clauses the goal was decided from, by name (their texts and order are the check row's): those
        # a discharger had, when it had fewer than all (a ladder rung, picked premises), else every clause.
        listed = obligation.get("premises")
        if name == INITIALIZER:
            used: str | list[str] = "none"
        elif name == DERIVATION:
            # The sources it had: those picked (`check_premises`), else every one.
            sourced = premises(name, sources.clauses, action_text)
            used = (sorted(set(listed)) if isinstance(listed, list) and listed and set(listed) <= set(sourced)
                    else sorted(sourced))
        elif listed is None:
            # Veil's own attempt, from the invariant: every clause the check had, which its replay keeps
            # (`harness_keep_clauses`), in the same order.
            used = sorted(sources.clauses)
        elif isinstance(listed, list) and all(isinstance(c, str) and c in sources.clauses for c in listed):
            used = sorted(set(listed))
        else:
            continue
        kept = obligation.get("assumptions")
        if kept is not None and not (isinstance(kept, list)
                                     and all(isinstance(a, str) and a in sources.assumptions for a in kept)):
            continue
        how = obligation.get("how")
        timing = obligation.get("timing") if isinstance(obligation.get("timing"), dict) else {}
        total = timing.get("totalTime") if isinstance(timing, dict) else None
        limit = rung_limit if type(rung_limit := obligation.get("rung_timeout")) is int else sources.smt_timeout
        rlimit = rung_rlimit if type(rung_rlimit := obligation.get("rung_rlimit")) is int else sources.smt_rlimit
        smgmt = obligation.get("smt_backend") == "smgmt"
        attempt = _proving_attempt(obligation)
        found.append({
            "row": "vc", "job_id": job_id, "layer": layer, "kind": vc_kind(name, target), "action": name,
            "target": target, "target_sha": text_digest(target_text), "action_sha": text_digest(action_text),
            "premises": used, **({"how": how} if isinstance(how, str) else {}), "result": result,
            # The model's assumptions it was decided from, when fewer than all (none listed: all of them).
            **({"assumptions": sorted(set(kept))} if kept is not None else {}),
            "fmf": _attempts(obligation), "decided_by": obligation.get("fmf") if result == "proven" else None,
            # The limits of the rung that decided it (picked premises, a replay), else the run's. A resource
            # limit bounds each solver query (cvc5's `rlimit-per`), the same on every machine; the time limit
            # is then its wall-clock ceiling. The time limit bounds each attempt (one finite-model-find
            # setting): the harness ends one past it and the margin (`enforceTimeLimit`), and each solver
            # query in it gets it as cvc5's `tlimit-per`.
            "smt_timeout": limit,
            **({"smt_backend": "smgmt", "smt_profile": smgmt_profile()} if smgmt else {}),
            **({"smt_rlimit": rlimit} if rlimit else {}),
            **(({"limit": {"rlimit": rlimit, "per": "query", "wall_ceiling_seconds": limit,
                           "margin_seconds": margin}} if rlimit else
                {"limit": {"seconds": limit, "per": "attempt", "margin_seconds": margin}})
               if type(limit) is int and type(margin) is int else {}),
            **({"solver_options": options} if isinstance(options, dict) and not smgmt else {}),
            "seconds": round(total / 1000, 3) if isinstance(total, (int, float)) else None,
            **({"attempt_seconds": elapsed} if (elapsed := _attempt_seconds(attempt)) is not None else {}),
            **({"query_seconds": [round(value, 3) for value in query_times]}
               if (query_times := attempt.get("query_seconds")) else {}),
            "finished_at": finished})
    found.extend(lemma_rows(payload, job_id=job_id, layer=layer, margin=margin, finished=finished))
    return found


def lemma_rows(payload: dict, *, job_id: str, layer: str, margin: Any, finished: float) -> list[dict]:
    """A ``lemma`` row for each obligation of a decomposition spec the solver proved in this check
    (its result's ``composition``): its key (`composition.lemma_key`: its statement, the split, the
    module and layer) and the configuration that decided it, with the semantics of its limits, as a
    ``vc`` row records them. The next check of the layer replays it (`composition.lemma_rows`),
    once, at 1.5 times its limit (`replay_rungs`)."""

    composition = payload.get("composition")
    lemmas = composition.get("lemmas") if isinstance(composition, dict) else None
    found: list[dict] = []
    for name, lemma in (lemmas or {}).items():
        if (not isinstance(lemma, dict) or lemma.get("engine") != "smt" or lemma.get("status") != "proved"
                or lemma.get("fmf") not in FMF_PORTFOLIO or not isinstance(lemma.get("key"), str)):
            continue
        if lemma.get("config") == "replayed":
            # Proven again on its recorded configuration: that row stays the obligation's. (A row of
            # the replay would record the replay's limit, 1.5 times it, and be replayed at 1.5 times that.)
            continue
        rlimit, limit = lemma.get("rlimit"), lemma.get("timeout")
        if type(limit) is not int:
            continue
        semantics = ({"rlimit": rlimit, "per": "query", "wall_ceiling_seconds": limit}
                     if type(rlimit) is int and rlimit > 0 else {"seconds": limit, "per": "attempt"})
        if type(margin) is int:
            semantics["margin_seconds"] = margin
        attempts = lemma.get("attempts") or []
        elapsed = _seconds(attempts[-1].get("elapsed_ms")) if attempts else None
        found.append({"row": "lemma", "job_id": job_id, "layer": layer, "lemma": name, "key": lemma["key"],
                      "fmf": lemma["fmf"], "smt_timeout": limit,
                      **({"smt_rlimit": rlimit} if type(rlimit) is int and rlimit > 0 else {}),
                      "limit": semantics, **({"attempt_seconds": elapsed / 1000} if elapsed is not None else {}),
                      "finished_at": finished})
    return found


def append(package: Path, new_rows: list[dict]) -> None:
    if new_rows:
        safe_io.append_text(package, package / TABLE,
                            "".join(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n" for row in new_rows))


def parse(text: str) -> list[dict]:
    """The rows of a table's text; a line that is not a row is skipped."""
    found = []
    for line in text.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and row.get("row") in ROW_KINDS and isinstance(row.get("job_id"), str):
            found.append(row)
    return found


def read(package: Path) -> list[dict]:
    """The package's table (empty when there is none or it cannot be read)."""
    try:
        return parse(safe_io.read_text(package, package / TABLE))
    except (OSError, UnicodeError):
        return []


@dataclass(frozen=True)
class Reuse:
    """A row a goal reuses instead of running: ``proven``, or ``unknown``."""

    status: str
    row: dict


def plan(table: Iterable[dict], *, layer: str, sources: Sources, rerun_unknown: bool = False,
         derived: dict[str, Derivation] | None = None) -> dict[tuple[str, str], Reuse]:
    """Which goals of ``sources`` a row of ``table`` decides (see the module
    docstring), by (action, property). A ``doesNotThrow`` goal is never
    reused: Veil starts it at ``#gen_spec``, before a check can skip it. A
    derived clause's goal (``derived``, `derivations`) is reused proven when
    its sources' goals of its action are (`derived_goals`), and only then."""
    decided = _decide(table, layer=layer, sources=sources, rerun_unknown=rerun_unknown)
    if derived:
        for goal in [g for g in decided if g[1] in derived and g[0] != DERIVATION]:
            decided.pop(goal)
        proven = [goal for goal, reuse in decided.items() if reuse.status == "proven"]
        decided.update({goal: Reuse("proven", row) for goal, row in derived_goals(proven, derived, sources).items()})
    return decided


#: Proving times this close to the fastest row's count as the same speed (`preferred_row`): a factor
#: and an absolute slack, for timing noise.
SAME_SPEED = (1.1, 0.5)


def preferred_row(proven: Sequence[tuple[int, dict]]) -> dict:
    """The entry a goal's valid proven rows (premise count, row; newest first) give it: the fastest
    by recorded proving time (``seconds``; a row without one is slowest), and of the rows about as
    fast as it (`SAME_SPEED`), the one with the fewest premises, then the newest. The time a row
    took to prove its goal is what its replay costs the final check, and fewer premises do not
    make a replay cheaper: a narrower query can be much slower. An edit that invalidates the row
    chosen leaves the others to choose from."""

    def seconds(row: dict) -> float:
        value = _seconds(row.get("seconds"))
        return math.inf if value is None else value

    fastest = min(seconds(row) for _, row in proven)
    factor, slack = SAME_SPEED
    close = [(count, index, row) for index, (count, row) in enumerate(proven)
             if seconds(row) <= fastest * factor + slack or seconds(row) == fastest]
    return min(close, key=lambda item: (item[0], item[1]))[2]


def _decide(table: Iterable[dict], *, layer: str, sources: Sources, rerun_unknown: bool, exact: bool = False,
            failed: dict[tuple[str, str], dict] | None = None) -> dict[tuple[str, str], Reuse]:
    """`plan`. With ``exact`` (a certificate's entries, `coverage`), no row older than the goal's
    newest `ENTRY_FAILED` row decides it (``failed`` gets that row, for a goal left with none): an
    entry that failed is closed by a proof made since, not by another row of before."""

    checks: dict[str, dict] = {}
    by_goal: dict[tuple[str, str], list[dict]] = {}
    in_order: list[dict] = []
    for row in table:
        if row.get("layer") != layer:
            continue
        if row.get("row") == "check":
            checks[row["job_id"]] = row
            in_order.append(row)
        elif row.get("row") == "vc" and isinstance(row.get("action"), str) and isinstance(row.get("target"), str):
            by_goal.setdefault((row["action"], row["target"]), []).append(row)
    orders = PremiseOrders(in_order)
    decided: dict[tuple[str, str], Reuse] = {}
    full_context_only = selection_off()
    skip_frames = framing_off()
    for goal in sources.vcs:
        action, target = goal
        action_text = sources.action_text(action, target)
        if target == IMPLICIT_CLAUSE or target not in sources.clauses or action_text is None:
            continue
        target_sha, action_sha = text_digest(sources.clauses[target]), text_digest(action_text)
        now = premises(action, sources.clauses, action_text)
        proven: list[tuple[int, dict]] = []
        unknown: Reuse | None = None
        marker: dict | None = None
        for row in reversed(by_goal.get(goal, [])):
            if row.get("result") == ENTRY_FAILED:
                if exact:
                    marker = row
                    break
                continue
            check = checks.get(row["job_id"])
            if (check is None or check.get("rest_sha") != sources.rest_sha
                    or row.get("target_sha") != target_sha or row.get("action_sha") != action_sha):
                continue
            if row.get("smt_backend") is not None and not (
                row.get("smt_backend") == "smgmt" and row.get("smt_profile") == smgmt_profile()
                and type(row.get("smt_timeout")) is int and row["smt_timeout"] > 0
                and type(row.get("smt_rlimit")) is int and row["smt_rlimit"] > 0
            ):
                continue
            # Legacy proven rows without a deciding method cannot establish a frame-free run.
            if skip_frames and row.get("result") == "proven" and row.get("decided_by") not in FMF_PORTFOLIO:
                continue
            then = row_premises(row, check)
            if full_context_only and (then != now or row.get("assumptions") is not None or row.get("how") == "picked"):
                continue
            # A premise moved: the replayed hypothesis would have its clauses in another order. (A derivation's
            # goal has its sources in the order its text, its action's, lists them.)
            if then is None or (action != DERIVATION and moved_premises(orders.order(row, check), sources)):
                continue
            if row.get("result") == "proven":
                if all(sources.clauses.get(name) == text for name, text in then.items()):
                    proven.append((len(then), row))
            elif (row.get("result") == "unknown" and unknown is None and not rerun_unknown
                  and then == now
                  and check.get("proofs_sha") == sources.proofs_sha and tuple(row.get("fmf") or ()) == FMF_PORTFOLIO
                  and _at_least(row.get("smt_timeout"), sources.smt_timeout)
                  and (row.get("smt_rlimit") is None if sources.smt_rlimit is None
                       else _at_least(row.get("smt_rlimit"), sources.smt_rlimit))):
                unknown = Reuse("unknown", row)
        if proven:
            decided[goal] = Reuse("proven", preferred_row(proven))
        elif unknown is not None:
            decided[goal] = unknown
        if not proven and marker is not None and failed is not None:
            failed[goal] = marker
    return decided


@dataclass(frozen=True)
class Coverage:
    """Which goals of a layer have an entry, a row that proves them under the
    current sources (`plan`'s proven rows, and hand proofs `reusable_proofs`
    keeps): ``entries`` by goal; ``uncovered``, the goals with none; and
    ``invalidated``, for an uncovered goal that a proven ``vc`` row had, the
    premises whose text has changed or that are gone since (``moved``: those
    whose place among the row's premises is another now). ``doesNotThrow``
    goals are not counted: every Lean run of the model proves them again."""

    entries: dict[tuple[str, str], dict]
    uncovered: tuple[tuple[str, str], ...]
    invalidated: dict[tuple[str, str], tuple[str, ...]]
    #: For an uncovered goal whose newest proven row had its premises in another order than the module
    #: has them now: the premises that moved (`moved_premises`), which make its replay another query.
    moved: dict[tuple[str, str], tuple[str, ...]] = field(default_factory=dict)
    #: For an uncovered goal whose entry did not prove it again, with no proof made since: that
    #: check's `ENTRY_FAILED` row (its ``job_id``, the ``reason``).
    failed: dict[tuple[str, str], dict] = field(default_factory=dict)
    #: The derived clauses whose derivation, as it is now, no check elaborated (`elaborated`): their goals
    #: get no ``derived`` row.
    unelaborated: tuple[str, ...] = ()
    #: Uncovered goals with an attached proof that the current certificate does not yet credit.
    attached_pending: dict[tuple[str, str], str] = field(default_factory=dict)
    #: Derivations whose current declarations and dependencies were elaborated by Lean.
    elaborated_derivations: dict[str, Derivation] = field(default_factory=dict)


def layer_coverage(table: list[dict], *, layer: str, sources: Sources,
                   captured: dict[str, bytes | None]) -> Coverage:
    """The `Coverage` of ``layer``'s goals in ``sources`` by ``table``, its clause texts, model, attached
    proofs (with the layer's lemma library) and derivations read from the package inputs ``captured``
    (`checker_server.inputs`): what `certificate` reports, and what a premise sweep takes for the open
    goals (`ladder.sweep_rungs`), the one computation for both."""

    from .lemma_library import from_captured

    section = layer_section(json.loads(captured.get("inference.json") or b"{}"), layer)
    name = section.get("invariants")
    invariant = (captured.get(str(Path(name))) or b"").decode() if isinstance(name, str) else ""
    clauses = clause_texts(invariant) or {}
    library = from_captured(captured, layer)
    keys = [key for proof in section.get("proofs") or []
            if (text := captured.get(str(Path(proof)))) is not None
            and (key := proof_key(str(Path(proof)), text.decode(), library)) is not None]
    derived = derivations(invariant)
    proofs = reusable_proofs(table, layer=layer, model=model_key(captured, layer), clauses=clauses, keys=keys,
                             derived=derived)
    covered = coverage(table, layer=layer, sources=sources, proofs=proofs, derived=derived)
    attached = {theorem: key.file for key in keys for theorem in key.theorems}
    pending = {goal: file for goal in covered.uncovered
               if (file := attached.get(name := goal_theorem(*goal)) or attached.get(f"{name}_tr")) is not None}
    return replace(covered, attached_pending=pending)


def coverage(table: list[dict], *, layer: str, sources: Sources, proofs: dict[str, dict],
             derived: dict[str, Derivation] | None = None) -> Coverage:
    """The `Coverage` of the goals of ``sources`` by ``table``; ``proofs``:
    the hand-proof rows that still decide their goals (`reusable_proofs`).
    A derived clause's goal (``derived``, `derivations`) is covered by its
    ``derived`` row while each of its sources' goals of its action is
    covered and a check elaborated its derivation as it is now
    (`elaborated`), and only then (`derived_goals`)."""

    failed: dict[tuple[str, str], dict] = {}
    decided = _decide(table, layer=layer, sources=sources, rerun_unknown=True, exact=True, failed=failed)
    entries = {goal: reuse.row for goal, reuse in decided.items()}
    for row in proofs.values():
        for goal in proof_goals(row):
            if goal in sources.vcs:
                # A hand proof takes its goal: it is checked again as it is, where a solver's row may not replay.
                entries[goal] = row
    made = elaborated(table, layer=layer, sources=sources, derived=derived or {})
    if derived is not None:
        # A derivation's goal's solver row stands on the derivation's text in ``sources``, which may be an
        # earlier check's (`checker_server.certificate`): it counts while that text is the clause file's.
        for goal in [g for g, row in entries.items() if g[0] == DERIVATION and row.get("row") == "vc" and (
                g[1] not in derived or derivation_sha(sources.derivations.get(g[1], "")) != derived[g[1]].sha)]:
            entries.pop(goal)
    if derived:
        for goal in [g for g in entries if g[1] in derived and g[0] != DERIVATION]:
            entries.pop(goal)
        entries.update(derived_goals(entries, made, sources))
    goals = [goal for goal in sources.vcs if goal[1] != IMPLICIT_CLAUSE]
    uncovered = tuple(goal for goal in goals if goal not in entries)
    in_order = [row for row in table if row.get("row") == "check" and row.get("layer") == layer]
    checks = {row["job_id"]: row for row in in_order}
    orders = PremiseOrders(in_order)
    invalidated: dict[tuple[str, str], tuple[str, ...]] = {}
    moved: dict[tuple[str, str], tuple[str, ...]] = {}
    for goal in uncovered:
        action, target = goal
        action_text = sources.action_text(action, target)
        if target not in sources.clauses or action_text is None or goal in failed:
            continue
        for row in reversed(table):
            check = checks.get(row.get("job_id"))
            if (row.get("row") != "vc" or row.get("layer") != layer or (row.get("action"), row.get("target")) != goal
                    or row.get("result") != "proven" or check is None or check.get("rest_sha") != sources.rest_sha
                    or row.get("target_sha") != text_digest(sources.clauses[target])
                    or row.get("action_sha") != text_digest(action_text)):
                continue
            then = row_premises(row, check)
            if then is not None:
                invalidated[goal] = tuple(sorted(name for name, text in then.items()
                                                 if sources.clauses.get(name) != text))
                if not invalidated[goal] and action != DERIVATION and (
                        shifted := moved_premises(orders.order(row, check), sources)):
                    moved[goal] = shifted
                break
    return Coverage(entries, uncovered, invalidated, moved,
                    {goal: row for goal, row in failed.items() if goal not in entries},
                    tuple(sorted(set(derived or {}) - set(made))), elaborated_derivations=made)


def elaborated(table: Iterable[dict], *, layer: str, sources: Sources,
               derived: dict[str, Derivation]) -> dict[str, Derivation]:
    """The derivations of ``derived`` that a check of ``layer`` in ``table`` elaborated as they are
    now: its ``check`` row lists the derivation's text digest (``elaborated_derivations``, those Lean
    made) and had the rest of the model, and the texts of the derived clause and of its sources, that
    ``sources`` has. A derivation whose proof fails makes no derived goal, so its text alone is no
    evidence; nor is a check row of before, which lists none."""

    found: dict[str, Derivation] = {}
    for row in table:
        made = row.get("elaborated_derivations")
        if row.get("row") != "check" or row.get("layer") != layer or not isinstance(made, dict):
            continue
        then = clauses if isinstance(clauses := row.get("clauses"), dict) else {}
        for target, derivation in derived.items():
            if (made.get(target) == derivation.sha and row.get("rest_sha") == sources.rest_sha
                    and all(name in sources.clauses and then.get(name) == sources.clauses[name]
                            for name in (target, *derivation.sources))):
                found[target] = derivation
    return found


def _at_least(then: Any, now: int | None) -> bool:
    """Whether a solver limit ``then`` was at least ``now``."""
    return type(then) is int and now is not None and then >= now


def in_scope(goal: tuple[str, str], action: str | None) -> bool:
    return action is None or goal[0] == action


def merge(payload: dict, sources: Sources, decided: dict[tuple[str, str], Reuse], *, action: str | None,
          rerun_unknown: bool, deferred: dict[tuple[str, str], tuple[str, ...]] | None = None) -> dict:
    """``payload`` (an incremental check's result) with every goal in scope
    that the run did not report, reused from its row: marked ``cached``, with
    the job that decided it (``cached_from``). Its verdict is the full
    check's on these obligations, but ``proven_incremental`` for
    ``inductive``, under ``mode: incremental`` and ``established: false``,
    with counts of the goals run and reused (``cache``). Resolve ``deferred``
    derived goals from the checked and reused source goals."""

    obligations = [o for o in payload.get("obligations") or [] if isinstance(o, dict)]
    reported = {(action_of(o), str(o.get("clause"))): o for o in obligations}
    counts = {"ran": len(obligations), "reused_proven": 0, "reused_hand_proofs": 0, "suppressed_unknown": 0}
    for goal in sources.vcs:
        reuse = decided.get(goal)
        if goal in reported or reuse is None or not in_scope(goal, action):
            continue
        name, target = goal
        cached: dict[str, Any] = {"group": name, "clause": target, "kind": vc_kind(name, target),
                  "status": reuse.status, "counterexamples": [], "cached": True,
                  "cached_from": reuse.row.get("job_id"), "cached_seconds": reuse.row.get("seconds"),
                  "fmf": reuse.row.get("decided_by")}
        if reuse.row.get("row") == "proof":
            cached["proof_file"] = reuse.row.get("file")
        if reuse.row.get("smt_backend") == "smgmt":
            cached["smt_backend"] = "smgmt"
        cached["id"] = obligation_id(cached)
        obligations.append(cached)
        counts["reused_hand_proofs" if reuse.row.get("row") == "proof" else
               "reused_proven" if reuse.status == "proven" else "suppressed_unknown"] += 1
    if deferred:
        pending = {goal: names for goal, names in deferred.items()
                   if in_scope(goal, action) and goal not in reported}
        proven = {goal for goal, reuse in decided.items() if reuse.status == "proven" and goal not in reported}
        primary = {goal for goal in proven if decided[goal].row.get("row") != "proof"
                   or _proof_is_primary(decided[goal].row, sources)}
        proven.update(goal for goal, o in reported.items() if o.get("status") == "proven")
        primary.update(goal for goal, o in reported.items() if goal in proven and _primary_obligation(o))
        reasons = _derived_results(pending, proven, primary, set())
        for (name, target) in pending:
            reason = reasons.get((name, target))
            obligation: dict[str, Any] = {
                "group": name, "clause": target, "kind": vc_kind(name, target), "counterexamples": [],
                "status": "unknown" if reason else "proven", **({"reason": reason} if reason else {"cached": True}),
            }
            obligation["id"] = obligation_id(obligation)
            obligations.append(obligation)
            counts["reused_proven"] += reason is None
    status = payload.get("result")
    if status not in ("error", "timeout"):
        statuses = {o.get("status") for o in obligations}
        status = ("unknown" if statuses & {"unknown", "running", "waiting"} else
                  "not_inductive" if "failed" in statuses else "proven_incremental")
    return {**payload, "result": status, "obligations": obligations, "mode": INCREMENTAL, "established": False,
            "cache": {**counts, "rerun_unknown": rerun_unknown}}


def listing(table: list[dict], *, layer: str | None = None, clause: str | None = None, action: str | None = None,
            result: str | None = None, job_id: str | None = None, offset: int = 0, limit: int = 50,
            detail: bool = False, summary: bool = False) -> dict:
    """Page matching VC history newest first, or summarize the entire filtered history.
    Detailed pages include the recorded solver metadata and premise counts."""
    checks = {row["job_id"]: row for row in table if row.get("row") == "check"} if detail and not summary else {}
    wanted = {"layer": layer, "target": clause, "action": action, "result": result, "job_id": job_id}
    matched = [row for row in reversed(table) if row.get("row") == "vc"
               and all(value is None or row.get(key) == value for key, value in wanted.items())]
    totals: dict[str, int] = {}
    unknowns: dict[str, dict[str, int]] = {}
    for row in matched:
        outcome = str(row.get("result"))
        totals[outcome] = totals.get(outcome, 0) + 1
        if summary and outcome == "unknown":
            counts = unknowns.setdefault(row["action"], {})
            clause_name = row["target"]
            counts[clause_name] = counts.get(clause_name, 0) + 1
    if summary:
        return {"total": len(matched), "by_result": totals, "unknown_by_action_clause": unknowns}
    shown = []
    for row in matched[offset:offset + limit]:
        if not detail:
            shown.append({**{k: row.get(k) for k in ("job_id", "action", "target", "result", "seconds")},
                          "how": row.get("how") or row.get("decided_by")})
            continue
        check = checks.get(row["job_id"], {})
        used = row_premises(row, check)
        shown.append({**{k: row.get(k) for k in ("job_id", "layer", "kind", "action", "target", "result",
                                                  "decided_by", "fmf", "smt_timeout", "seconds", "premises", "how")},
                      **{k: row[k] for k in ("assumptions", "smt_backend", "smt_profile", "smt_rlimit") if k in row},
                      "check_mode": check.get("mode"), "finished_at": row.get("finished_at"),
                      "premise_count": len(used) if used is not None else None})
    return {"rows": shown, "total": len(matched), "by_result": totals,
            "next_offset": offset + limit if offset + limit < len(matched) else None}


def entry_key(layer: str, row: dict, check: dict | None) -> str | None:
    """What a certificate entry is replayed on: its goal, the
    texts its proof depends on and how it was proven, as one digest. A
    ``vc`` row: its target's and action's texts, the rest of the model, its
    premises' texts (`row_premises`) and the solver limits it was proven
    under, and the model's assumptions it names when it was proven from some
    of them. A ``proof`` row: the model, the proof's text, its target clauses,
    and its recorded premises. Retain the toolchain field for rows that record it. None when
    ``check`` (a ``vc`` row's check row) does not give its premises."""

    if row.get("row") == "proof":
        body = {key: row.get(key) for key in ("action", "target", "file", "theorem", "sha", "premises", "listed",
                                              "model", "clauses", "toolchain")}
        targets = row.get("targets") if row.get("joint") else [row.get("target")]
        clauses = row.get("clauses")
        sources, listed = row.get("derivation_sources"), row.get("listed")
        if isinstance(targets, list) and isinstance(clauses, dict):
            names: Iterable[object]
            if row.get("action") == INITIALIZER:
                names = targets
            elif row.get("premises") == "listed" and isinstance(listed, list):
                names = [*targets, *listed, *(sources if isinstance(sources, list) else [])]
            elif isinstance(sources, list):
                names = [*targets, *sources]
            else:
                names = clauses.keys()
            body["clauses"] = {name: clauses[name] for name in names if isinstance(name, str) and name in clauses}
        if row.get("derivation"):
            body["derivation"] = row["derivation"]
        if row.get("lemmas"):
            # The lemma modules it used (a row without any keeps the key it had).
            body["lemmas"] = row["lemmas"]
        # A joint proof's goal: also the joint theorem it is derived from (none for a row of before).
        return digest(canonical({**body, "layer": layer, "method": "proof",
                                 **({"joint": row["joint"]} if "joint" in row else {})}))
    if row.get("row") == "derived":
        return None
    used = row_premises(row, check) if check is not None else None
    if used is None:
        return None
    return digest(canonical({
        "layer": layer, "method": "smt", "action": row.get("action"), "target": row.get("target"),
        "target_sha": row.get("target_sha"), "action_sha": row.get("action_sha"),
        "rest_sha": check.get("rest_sha") if check else None, "toolchain": check.get("toolchain") if check else None,
        "premises": {name: text_digest(text) for name, text in used.items()}, "limit": row.get("smt_timeout"),
        **({"rlimit": row["smt_rlimit"]} if "smt_rlimit" in row else {}),
        **({"backend": row["smt_backend"], "profile": row.get("smt_profile")} if "smt_backend" in row else {}),
        # A row written while rows recorded how the goal was stated (``form``) keeps the key it had.
        **({"form": row["form"]} if "form" in row else {}),
        # A row from every assumption names none, and keeps the key it had.
        **({"assumptions": row["assumptions"]} if "assumptions" in row else {})}))


def _premises(row: dict, check: dict | None) -> tuple[str, ...] | None:
    """The premises a rung that reproduces ``row``'s query has: the clauses it names (every clause its
    check had, for Veil's own attempt); None for an initializer goal, which has none."""
    listed = premise_names(row, check)
    return tuple(listed) if listed is not None else None


def replay_hang_guard(rlimit: int, row: dict) -> int:
    """A replay's wall backstop, in seconds. The enclosing check has its own deadline."""
    elapsed = _seconds(row.get("attempt_seconds"))
    return max(REPLAY_WALL_FLOOR_SECONDS, REPLAY_WALL_FACTOR * wall_ceiling(rlimit),
               REPLAY_WALL_FACTOR * math.ceil(elapsed) if elapsed is not None else 0)


def _replay_attempt_timeout(solver_timeout: int, row: dict) -> int:
    """Allow Lean work in addition to the solver's wall backstop."""
    elapsed = _seconds(row.get("attempt_seconds"))
    queries = row.get("query_seconds")
    if elapsed is None or not isinstance(queries, list):
        return solver_timeout + REPLAY_LEAN_ALLOWANCE_SECONDS
    solver_seconds = sum(_seconds(seconds) or 0 for seconds in queries)
    lean_seconds = math.ceil(max(0, elapsed - solver_seconds))
    return solver_timeout + max(REPLAY_LEAN_ALLOWANCE_SECONDS, REPLAY_WALL_FACTOR * lean_seconds)


def replay_rungs(row: dict, default: int | None, *, check: dict | None = None) -> list[Rung]:
    """The one rung a ``vc`` entry is replayed on: the query it was proven on, and
    nothing else. Its premises as recorded: the clauses it names, kept by name
    (``harness_keep_clauses``) also when they are every clause of today's, in the module's order,
    which `coverage` takes for the order the row had them in (`PremiseOrders`). Its assumptions as
    recorded: those it names, or all of them (a row that names none). The finite-model-find
    setting that decided it (``decided_by``) alone; a row of before that records none gets both,
    without and then with.

    Its limit is `RLIMIT_REPLAY_FACTOR` times the one it was proven under: the resource limit R
    (``smt_rlimit``), with a wall-clock hang guard (`replay_hang_guard`); for a row with a
    time limit only, its seconds (``smt_timeout``; a row of picked premises had
    `ladder.PICKED_SMT_SECONDS`, whatever an older row says; the check's ``default`` for a row that
    records none), under no resource limit. A smgmt entry uses the recorded resource limit of
    its pinned profile and the same wall-clock hang-guard policy. The harness adds an allowance
    for Lean work to its whole-attempt guard. An entry this does not prove again gets no other configuration. So an entry Veil's frame proof decided (``decided_by`` ``frame``) is
    replayed by that proof alone, and any other entry by its solver attempts alone, never the frame
    proof (`Rung.frame`)."""

    # A derivation's goal is replayed as it was proven: from its sources, which its statement holds, or
    # from those of them picked (`check_premises`).
    derivation = row.get("action") == DERIVATION
    picked = row.get("premises") if derivation and row.get("how") == "picked" else None
    premises = ((tuple(str(p) for p in picked) if isinstance(picked, list) else None) if derivation
                else _premises(row, check))
    listed = row.get("assumptions")
    assumptions = tuple(str(a) for a in listed) if isinstance(listed, list) and not derivation else None
    if row.get("smt_backend") == "smgmt":
        rlimit = row["smt_rlimit"]
        timeout = replay_hang_guard(rlimit, row)
        return [Rung("ra", "replay", premises, timeout, fmf="off", rlimit=rlimit,
                     assumptions=assumptions, frame="off", backend="smgmt",
                     attempt_timeout=_replay_attempt_timeout(timeout, row))]
    if row.get("decided_by") == "frame":
        return [Rung("ra", "replay", premises, assumptions=assumptions, frame="only")]
    fmf = row.get("decided_by") if row.get("decided_by") in FMF_PORTFOLIO else None
    rlimit = row.get("smt_rlimit")
    if type(rlimit) is int and rlimit > 0:
        more = math.ceil(RLIMIT_REPLAY_FACTOR * rlimit)
        timeout = replay_hang_guard(more, row)
        return [Rung("ra", "replay", premises, timeout, fmf=fmf, rlimit=more, assumptions=assumptions,
                     frame="off", attempt_timeout=_replay_attempt_timeout(timeout, row))]
    own = row.get("smt_timeout")
    if row.get("how") == "picked":
        own = max(own if type(own) is int else 0, PICKED_SMT_SECONDS)
    limit = own if type(own) is int and own > 0 else default
    return [Rung("ra", "replay", premises, math.ceil(RLIMIT_REPLAY_FACTOR * limit) if limit else None,
                 fmf=fmf, rlimit=0, assumptions=assumptions, frame="off")]


#: What the replay of a frame-decided entry says when Veil made no frame proof (`harnessRungs`).
NO_FRAME_PROOF = "frame-decided entry: Veil made no frame proof"

_REPLAY_RUNG = re.compile(r"_(r[ab])_(?:fmf_\w+|FRAME)$")


def _proven_by(obligation: dict) -> str | None:
    """The replay rung (``ra``) or ``proof`` that proved a replayed goal."""
    for variant in obligation.get("dischargers") or []:
        for d in variant if isinstance(variant, list) else []:
            if isinstance(d, dict) and d.get("status") == "proven":
                if d.get("isInteractive"):
                    return "proof"
                found = _REPLAY_RUNG.search(str(d.get("name", "")))
                if found:
                    return found.group(1)
    return None


def failure_reason(obligation: dict) -> str:
    """Why an entry did not prove its goal again: its premises admit a
    model of the goal (``premises_insufficient``), the solver's resource limit
    (``resource_limit``) or time limit (``time_limit``), a counterexample to the goal itself (an
    initializer goal's entry, which has no premises), ``no_local_form`` when its attempts
    ended in an error, not in a solver's answer (the goal cannot be stated from the clauses the
    entry names), ``no_frame_proof`` when an entry Veil's frame proof decided has none to replay it now
    (`harnessRungs`), or the attempt's status."""
    said = json.dumps([obligation.get("diagnostics"), obligation.get("dischargers")])
    if NO_FRAME_PROOF in said:
        return "no_frame_proof"
    if "PREMISES_INSUFFICIENT" in said:
        return "premises_insufficient"
    if obligation.get("status") == "failed":
        return "counterexample"
    own = [d for variant in obligation.get("dischargers") or [] for d in (variant if isinstance(variant, list) else [])
           if isinstance(d, dict) and _REPLAY_RUNG.search(str(d.get("name", "")))]
    if own and all(d.get("status") == "error" for d in own):
        return "no_local_form"
    if "RESOURCEOUT" in said:
        return "resource_limit"
    if "TIME_LIMIT" in said or "TIMEOUT" in said or obligation.get("status") == "timeout":
        return "time_limit"
    return str(obligation.get("status"))


def _proof_is_primary(row: dict, sources: Sources) -> bool:
    """Whether a hand proof's row proves its goal in its primary form, as the run reported it
    (``transitions``): ``using tr`` (theorem ``<action>_<clause>_tr``) for an action listed there,
    ``using wp`` for any other action and the initializer."""

    tr = row.get("theorem") == f"{row.get('action')}_{row.get('target')}_tr"
    return tr == (str(row.get("action")) in sources.transitions)


def certify(payload: dict, sources: Sources, covered: Coverage, *, keys: dict[tuple[str, str], str],
            proofs: dict[tuple[str, str], tuple[dict, str]], replayed: dict[str, dict],
            deferred: dict[tuple[str, str], tuple[str, ...]] | None = None) -> dict:
    """The whole check's result from a run that had the layer's certificate
    (``covered``): every goal of ``sources``. A goal with an entry is
    ``proven`` when the entry proved it again: its replay rung, its hand proof,
    or a replay record of this service (``replayed``, by entry key); else
    ``unknown`` (or ``failed``, a counterexample to the goal) with the
    ``reason``: nothing else was attempted for it. Each carries its ``entry``
    and, when proven, ``replay``: the rung, or the record it reused, and the
    entry's ``key``. ``keys``: each covered goal's entry key; ``proofs``: the
    goals a hand proof entry covers, with its row and key: a goal its attached
    proof proved is that entry's, whatever ``covered`` took.
    A goal with no entry, and a ``doesNotThrow`` goal, is as the run reported
    it (the ladder, its attached proof); a ``doesNotThrow`` goal the run did
    not report is ``unknown`` (``not_run``): every run proves these itself.

    A derived goal (a ``derived`` entry, `derive`) is ``proven`` when the
    derivation's own goal is proven here and each of its sources' goals of its
    action is, in its primary form, the one the derivation lemma takes (by the
    run, or by a replay record); else ``unknown``, the reason naming what is
    not. Lean's own
    verdict on it is taken only when it is ``proven``: its watcher reads the
    goals the run proved. The run leaves out a derived goal with a dependency
    decided by a replay record (``deferred``), and combines them here. Sound because
    the lemma (`<action>_D_derived : D_derived's statement → VC(S₁) → … → VC(D)`)
    is kernel-checked in this run at `#gen_spec`, universally over the proofs of
    the derivation's goal and the sources' VCs: the derived goal holds once they
    hold, however they were proven. A derivation that fails there is an error of the run, which keeps
    it from being ``inductive``.

    The verdict: ``inductive`` (``established``) when every goal is proven and
    the run said so too; ``replay_failed`` when some entry did not prove its
    goal again (``entry_failures`` names each, with the reason); else the
    run's own (goals without an entry left open, an error, a timeout)."""

    ran = {(action_of(o), str(o.get("clause"))): o
           for o in payload.get("obligations") or [] if isinstance(o, dict)}
    obligations: list[dict] = []
    counts = {"replayed": 0, "reused_replays": 0, "derived": 0, "no_entry": 0, "not_proven": 0}
    open_goals = 0
    # True for a goal proven in the primary form the derivation lemma takes.
    primary: dict[tuple[str, str], bool] = {}
    derived: dict[tuple[str, str], int] = {}
    deferred = deferred or {}
    for goal in sources.vcs:
        action, target = goal
        found = ran.get(goal)
        if target == IMPLICIT_CLAUSE:
            # Every run proves these itself: one the run did not report was not checked.
            if found is None:
                found = {"group": action, "clause": target, "kind": vc_kind(action, target), "counterexamples": [],
                         "status": "unknown", "reason": "not_run"}
                found["id"] = obligation_id(found)
            obligations.append(found)
            open_goals += found.get("status") != "proven"
            continue
        base = {"group": action, "clause": target, "kind": vc_kind(action, target), "counterexamples": []}
        row, key = covered.entries.get(goal), keys.get(goal)
        if found is not None and _proven_by(found) == "proof" and goal in proofs:
            row, key = proofs[goal]
        if goal in deferred and (row is None or row.get("row") != "derived"):
            derived[goal] = len(obligations)
            obligations.append(base)
            continue
        if row is None:
            # No entry: what the run made of the goal (not reported: it did not reach it).
            obligation: dict[str, Any] = dict(found) if found is not None else {**base, "status": "unknown",
                                                                               "reason": "not_run"}
            if goal in covered.invalidated:
                obligation["invalidated_by"] = sorted({*covered.invalidated[goal], *covered.moved.get(goal, ())})
            counts["no_entry"] += 1
            open_goals += obligation.get("status") != "proven"
            primary[goal] = _primary_obligation(obligation)
        else:
            entry = {"method": "proof" if row.get("row") == "proof" else
                     "derived" if row.get("row") == "derived" else "smt",
                     "premises": row.get("listed") or row.get("premises") if row.get("row") == "proof"
                     else row.get("sources") if row.get("row") == "derived"
                     else row.get("premises"), "job_id": row.get("job_id"), "how": row.get("how"),
                     **({"assumptions": row["assumptions"]} if "assumptions" in row else {})}
            # A `vc` entry is its primary VC's (`primaryOnly`); a hand proof is in the form its theorem names.
            primary[goal] = row.get("row") != "proof" or _proof_is_primary(row, sources)
            if row.get("row") == "derived":
                # Decided below, once every other goal is.
                derived[goal] = len(obligations)
                obligations.append({**(found or base), "entry": entry})
                continue
            if key is not None and key in replayed and (found is None or found.get("status") != "proven"):
                obligation = {**base, "status": "proven", "entry": entry,
                              "replay": {"reused": replayed[key].get("job_id"), "key": key,
                                         **({"attempt_seconds": elapsed}
                                            if (elapsed := replayed[key].get("attempt_seconds")) is not None else {})}}
                counts["reused_replays"] += 1
            elif found is not None and found.get("status") == "proven":
                primary[goal] = _primary_obligation(found)
                timing = found.get("timing") if isinstance(found.get("timing"), dict) else {}
                total = timing.get("totalTime") if isinstance(timing, dict) else None
                obligation = {**found, "entry": entry,
                              "replay": {"rung": _proven_by(found), "key": key,
                                         "seconds": round(total / 1000, 3) if isinstance(total, (int, float))
                                         else None, "attempt_seconds": _attempt_seconds(_proving_attempt(found))}}
                counts["replayed"] += 1
            else:
                reason = failure_reason(found) if found is not None else "not_run"
                if reason == "time_limit" and row.get("smt_rlimit") and row.get("row") == "vc":
                    reason = "replay_timing_failure"
                obligation = {**(found or base), "entry": entry,
                              "status": "failed" if found is not None and found.get("status") == "failed"
                              else "unknown", "reason": reason}
                counts["not_proven"] += 1
        obligation["id"] = obligation_id(obligation)
        obligations.append(obligation)
    # Each derived goal from its sources' goals of its action, through other derivations too.
    # A source in a form not known to be the primary one (an attached proof with no row) is taken when the run
    # proved the derived goal itself: its watcher reads the sources' primary VCs.
    proven = {(action_of(o), str(o.get("clause"))) for o in obligations
              if o.get("status") == "proven" and (action_of(o), str(o.get("clause"))) not in derived}
    pending = {goal: deferred[goal] if goal in deferred else tuple(obligations[at]["entry"]["premises"] or [])
               for goal, at in derived.items()}
    reasons = _derived_results(pending, proven, {goal for goal in proven if primary.get(goal) is True},
                               {goal for goal in derived if ran.get(goal, {}).get("status") == "proven"})
    for goal, at in derived.items():
        obligation = obligations[at]
        if goal in reasons:
            obligation.update(status="unknown", reason=reasons[goal])
            if "entry" in obligation:
                counts["not_proven"] += 1
            else:
                counts["no_entry"] += 1
                open_goals += 1
        else:
            obligation.pop("reason", None)
            obligation.update(status="proven", replay={"derived": list(pending[goal])})
            counts["derived"] += 1
        obligation["id"] = obligation_id(obligation)
    # The goals give the verdict; the run's own only stops it from establishing the layer: a timeout stays one,
    # and a run that was not itself `inductive` (an error besides its goals) never makes the layer so. An
    # entry that did not prove its goal again is named before goals without one that the run left open.
    status = payload.get("result")
    if status != "timeout":
        if counts["not_proven"]:
            status = "replay_failed"
        elif not open_goals and status != "inductive":
            status = "error"
        elif open_goals and status == "inductive":
            status = "unknown"
    failed = [{"goal": f"{o.get('group')}/{o.get('clause')}", "status": o.get("status"), "reason": o.get("reason"),
               "entry": o["entry"]} for o in obligations if o.get("status") != "proven" and "entry" in o]
    slow: list[tuple[float, str, str]] = []
    for obligation in obligations:
        if obligation.get("status") != "proven" or obligation.get("clause") == IMPLICIT_CLAUSE:
            continue
        proof_entry = obligation.get("entry")
        if isinstance(proof_entry, dict):
            if proof_entry.get("method") != "smt":
                continue
            attempt_seconds = _seconds(obligation["replay"].get("attempt_seconds"))
            measured = "replay"
        else:
            attempt_seconds = _attempt_seconds(_proving_attempt(obligation))
            measured = "proving"
        if attempt_seconds is not None and attempt_seconds >= SLOW_ENTRY_SECONDS:
            slow.append((attempt_seconds, f"{action_of(obligation)}/{obligation['clause']}", measured))
    slow_entries = [{"goal": goal, "attempt_seconds": duration, "measured": measured}
                    for duration, goal, measured in sorted(slow, key=lambda item: (-item[0], item[1]))]
    return {**payload, "result": status, "obligations": obligations,
            "failures": [o for o in obligations if o.get("status") == "failed"],
            "established": status == "inductive", "certificate": counts,
            **({"entry_failures": failed} if failed else {}),
            **({"slow_entries": slow_entries} if slow_entries else {})}
