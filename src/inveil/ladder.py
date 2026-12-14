"""The premise ladder: each goal is attempted first from its target clause
alone and none of the model's assumptions, then from the clauses its
target belongs with, then from all of them.

The agent tags the clauses of a layer's clause file with components, each a
group of clauses about one part of the state, by a comment line directly above
the clause:

    -- components: vote, log
    invariant [pending_cur_voted] ...

A clause may belong to several components; one without a tag, or tagged
``basic``, is basic. A goal whose target clause has components ``C₁ … Cₙ`` is
attempted first from the target clause alone, without the model's assumptions
(rung 0: an action that leaves alone every field the clause reads needs nothing
more, and heavy assumptions only slow the solver on such a goal), then from the basic
clauses and those of ``C₁ … Cₙ`` (rung 1; a basic target, from the basic
clauses alone), then from all clauses (rung 2), each at the run's solver limit
(`inductive.Rung`). Rung 0 does not need tags: without them, a goal has rungs 0
and 2. A rung that repeats an earlier one, or that is all clauses and all
assumptions, is no rung (a check of one clause of a model without assumptions runs
as without the ladder). A rung-0 or rung-1 failure
says only that those clauses were too few, never that the invariant fails
(`#harness_check` publishes a model of fewer clauses as ``unknown``).

Tags are comments: a clause's text, and so every row of the SMT results table
that names it (`smt_cache`), is the same whatever its tags.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import cast

from .inductive import DERIVATION, IMPLICIT_CLAUSE, INITIALIZER, Rung, Selection, Sources, rlimit_of
from .lean import VeilRunnerError
from .lean_policy import strip_comments

BASIC = "basic"

_TAG = re.compile(r"\s*--\s*components\s*:(.*)")
_NAMED_TAG = re.compile(r"\s*--\s*components\s+of\s+([^\s:]+)\s*:(.*)")
_CLAUSE = re.compile(r"\s*invariant\s*\[\s*([^\]\s]+)\s*\]")
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def clause_components(invariants: str) -> dict[str, frozenset[str]]:
    """The components of each tagged clause of a clause file (empty: basic). A clause is tagged by
    a `-- components:` line directly above it, or, a clause the model declares (a `safety`
    clause), by a line `-- components of <clause>:` anywhere in the file. A tag line not directly
    above a clause, naming no component, or ``basic`` with others, or a clause tagged twice, is
    refused; so, in the check, is a tag of a clause it does not have (`ladder_rungs`)."""

    found: dict[str, frozenset[str]] = {}
    lines = invariants.splitlines()
    for number, line in enumerate(lines, 1):
        named = _NAMED_TAG.fullmatch(line)
        tag = named or _TAG.fullmatch(line)
        if tag is None:
            continue
        listed = tag.group(2 if named else 1)
        names = [name.strip() for name in listed.split(",")]
        if not names or not all(_NAME.fullmatch(name) for name in names):
            raise VeilRunnerError(f"clause file line {number}: `-- components:` names components, separated by "
                                  f"commas, not {listed.strip()!r}")
        if BASIC in names and len(names) > 1:
            raise VeilRunnerError(f"clause file line {number}: a clause is basic or has components, not both")
        if named is not None:
            clause = named.group(1)
        else:
            above = _CLAUSE.match(lines[number]) if number < len(lines) else None
            if above is None:
                raise VeilRunnerError(f"clause file line {number}: a `-- components:` line goes directly above "
                                      "the `invariant [name]` it tags (or names it: `-- components of <clause>:`)")
            clause = above.group(1)
        if clause in found:
            raise VeilRunnerError(f"clause file line {number}: clause {clause} is tagged twice")
        found[clause] = frozenset(names) - {BASIC}
    return found


def ladder_rungs(sources: Sources, components: Mapping[str, frozenset[str]]) -> dict[tuple[str, str], tuple[Rung, ...]]:
    """Each preservation goal's rungs (see the module docstring), for the goals whose rung 0 or 1
    is not all clauses. ``components``: `clause_components` of the layer's clause file. A
    derivation's goal (`inductive.DERIVATION`) has none: its sources are its premises."""

    clauses = set(sources.clauses)
    unknown = sorted(set(components) - clauses)
    if unknown:
        raise VeilRunnerError(f"component tags name no clause of the check: {', '.join(unknown)}")
    tagged = {name: comps for name, comps in components.items() if comps}
    basic = clauses - set(tagged)
    members: dict[str, set[str]] = {}
    for name, comps in tagged.items():
        for component in comps:
            members.setdefault(component, set()).add(name)
    rungs: dict[tuple[str, str], tuple[Rung, ...]] = {}
    for action, target in sources.vcs:
        if action in (INITIALIZER, DERIVATION) or target == IMPLICIT_CLAUSE or target not in clauses:
            continue
        first = set(basic)
        for component in tagged.get(target, ()):
            first |= members[component]
        narrowed: list[Rung] = []
        # Without the assumptions, rung 0 differs from all clauses even in a check of one clause.
        if {target} != clauses or sources.assumptions:
            narrowed.append(Rung("r0", "ladder:0", (target,), assumptions=()))
        if first != clauses and first != {target}:
            narrowed.append(Rung("r1", "ladder:1", tuple(sorted(first))))
        if narrowed:
            rungs[(action, target)] = (*narrowed, Rung("", "ladder:2"))
    return rungs


def with_ladder(select: Callable[[Sources], Selection] | None,
                invariants: str) -> Callable[[Sources], Selection]:
    """A check's ``select`` (`run_invariant_check`) with the ladder's rungs for the goals it runs,
    given ``invariants``, the layer's clause file, tagged or not (rung 0 needs no tags); a goal that
    comes with rungs of its own keeps them."""

    components = clause_components(invariants)

    def laddered(sources: Sources) -> Selection:
        rungs = ladder_rungs(sources, components)
        picked = sources.vcs if select is None else select(sources)
        given = dict(picked) if isinstance(picked, Mapping) else dict.fromkeys(picked, ())
        return {goal: tuple(given[goal]) or rungs.get(goal, ()) for goal in given}

    return laddered


#: A check of the premises the agent picked for some goals (`check_premises`): its
#: mode, its solver limit per attempt (a resource limit per query: what that many seconds take,
#: under its wall-clock ceiling), and the most goals one check takes.
PREMISES = "premises"
PICKED_SMT_SECONDS = 60
PICKED_SMT_RLIMIT = rlimit_of(PICKED_SMT_SECONDS)
MAX_PICKED_GOALS = 100

_DECLARED = re.compile(r"(?<![\w.'])(?:trusted\s+invariant|invariant|safety)\s*\[\s*([^\]\s]+)\s*\]")


def declared_clauses(*texts: str) -> set[str]:
    """The names of the clauses ``texts`` (a model, a clause file) declare."""
    return {name for text in texts for name in _DECLARED.findall(text)}


_ASSUMPTION = re.compile(r"(?<![\w.'])assumption\s*\[\s*([^\]\s]+)\s*\]")


def declared_assumptions(*texts: str) -> set[str]:
    """The names of the assumptions ``texts`` (a model) declare: what `picked_goals` tells an
    unknown assumption by before Lean runs. (An unnamed assumption cannot be picked.)"""
    return {name for text in texts for name in _ASSUMPTION.findall(text)}


_ACTION = re.compile(r"(?<![\w.'])(?:action|transition)[ \t]+([^\s({\[:=]+)")


def model_actions(model: str) -> list[str]:
    """The names a model's text declares actions by, in order: what `check` tells an unknown
    ``action`` by before Lean runs. Comments and string literals are ignored."""
    return list(dict.fromkeys(_ACTION.findall(strip_comments(model))))


def picked_goals(goals: object, declared: set[str], assumptions: set[str] | None = None,
                 derivations: Mapping[str, Sequence[str]] | None = None, *,
                 assumption_groups: object = None) -> list[dict[str, object]]:
    """``goals`` (``[{"action", "clause", "premises": [...], "assumptions"?: [...]}]``), checked: each a
    preservation goal of a declared clause, from declared clauses, at least one; the premises sorted,
    without repeats. ``assumptions``, when a goal gives it, names some of the model's assumptions
    (``assumptions``: those the model declares; none, maybe empty, are kept but those): sorted, without
    repeats. Without it, the goal keeps every assumption, and its object has no ``assumptions``.
    An initializer goal assumes no invariant: it is checked only when it names ``assumptions``, its
    ``premises`` empty or left out, and its object has no ``premises``. A derivation's goal
    (``derive``/``D``; ``derivations``: the sources of each, by derived clause) is from some of its
    sources, all of them when it names none, and keeps every assumption.
    Raises ValueError, saying which, before any Lean runs."""

    if not isinstance(goals, list) or not 1 <= len(goals) <= MAX_PICKED_GOALS:
        raise ValueError(f"goals is a list of 1..{MAX_PICKED_GOALS} goals")
    groups = {} if assumption_groups is None else assumption_groups
    if not isinstance(groups, dict):
        raise ValueError("assumption_groups must map group names to lists of model assumptions")
    for group, names in groups.items():
        if not isinstance(group, str) or not group or not isinstance(names, list) or not all(
            isinstance(name, str) for name in names
        ):
            raise ValueError("each assumption group needs a name and a list of assumption names")
        unknown = sorted(set(names) - (assumptions or set()))
        if unknown:
            raise ValueError(f"assumption group {group}: no assumption {', '.join(unknown)} in this model")
    checked: list[dict[str, object]] = []
    for goal in goals:
        if assumption_groups is not None and isinstance(goal, dict) and isinstance(group := goal.get("assumptions"), str):
            if group not in groups:
                raise ValueError(f"no assumption group named {group}")
            goal = {**goal, "assumptions": groups[group]}
        initial = isinstance(goal, dict) and goal.get("action") == INITIALIZER
        derive = isinstance(goal, dict) and goal.get("action") == DERIVATION
        if (not isinstance(goal, dict)
                or not ({"action", "clause"} | (set() if initial or derive else {"premises"})) <= set(goal)
                or not set(goal) <= {"action", "clause", "premises", "assumptions"}
                or not isinstance(goal["action"], str) or not isinstance(goal["clause"], str)
                or not isinstance(goal.get("premises", []), list)
                or not all(isinstance(p, str) for p in goal.get("premises", []))
                or not isinstance(goal.get("assumptions", []), list)
                or not all(isinstance(a, str) for a in goal.get("assumptions", []))):
            raise ValueError("each goal is {action, clause, premises: [clause, ...], assumptions?: [assumption, ...]}")
        action, clause, premises = goal["action"], goal["clause"], sorted(set(goal.get("premises", [])))
        if derive:
            sources = (derivations or {}).get(clause)
            if sources is None:
                raise ValueError(f"{action}/{clause}: no derivation of {clause} in this layer")
            if "assumptions" in goal:
                raise ValueError(f"{action}/{clause}: a derivation's goal keeps every assumption; "
                                 "name only its `premises`")
            premises = premises if "premises" in goal else sorted(set(sources))
            outside = [name for name in premises if name not in sources]
            if outside:
                raise ValueError(f"{action}/{clause}: {', '.join(outside)} is no source of its derivation; "
                                 f"its premises are some of its sources: {', '.join(sources) or 'none'}")
            if sources and not premises:
                raise ValueError(f"{action}/{clause}: name at least one premise")
        if initial and (premises or "assumptions" not in goal):
            raise ValueError(f"{action}/{clause}: an initializer goal assumes no invariant, so it has no premises; "
                             "name only its `assumptions`")
        if not premises and not (initial or derive):
            raise ValueError(f"{action}/{clause}: name at least one premise")
        unknown = [name for name in [clause, *premises] if name not in declared]
        if unknown:
            raise ValueError(f"{action}/{clause}: no clause {', '.join(unknown)} in this layer; "
                             f"its clauses are {', '.join(sorted(declared))}")
        picked: dict[str, object] = {"action": action, "clause": clause}
        if not initial:
            picked["premises"] = premises
        if "assumptions" in goal:
            kept = sorted(set(goal["assumptions"]))
            unknown = [name for name in kept if name not in (assumptions or set())]
            if unknown:
                raise ValueError(f"{action}/{clause}: no assumption {', '.join(unknown)} in this model; "
                                 f"its named assumptions are {', '.join(sorted(assumptions or ())) or 'none'}")
            picked["assumptions"] = kept
        checked.append(picked)
    if len({(g["action"], g["clause"]) for g in checked}) != len(checked):
        raise ValueError("a goal is given twice")
    return checked


def picked_rungs(goals: list[dict[str, object]],
                 seconds: int = PICKED_SMT_SECONDS) -> dict[tuple[str, str], tuple[Rung, ...]]:
    """Each picked goal's one rung: from its premises alone (and its assumptions alone, when it names
    them), at the resource limit of ``seconds`` (at most `PICKED_SMT_SECONDS`) per query and
    within ``seconds`` of wall-clock time (an attempt is the agent's to wait for: the
    replay gets its own hang guard), giving a model
    its premises admit apart (`inductive.Rung.show_model`). An initializer goal's rung names no
    premises: the goal has no invariant hypothesis to narrow."""
    rungs: dict[tuple[str, str], tuple[Rung, ...]] = {}
    for goal in goals:
        premises, kept = goal.get("premises"), goal.get("assumptions")
        assert (premises is None or isinstance(premises, list)) and (kept is None or isinstance(kept, list))
        rungs[(str(goal["action"]), str(goal["clause"]))] = (
            Rung("p", "picked", None if premises is None else tuple(str(p) for p in premises),
                 seconds, show_model=True,
                 rlimit=rlimit_of(seconds), assumptions=None if kept is None else tuple(str(a) for a in kept)),)
    return rungs


def picked_seconds(value: object, default: int = PICKED_SMT_SECONDS) -> int:
    """``value``, the seconds per attempt an agent gives a check of picked premises: 1 to
    `PICKED_SMT_SECONDS`, ``default`` when None. Raises ValueError otherwise."""
    if value is None:
        return default
    if type(value) is not int or not 1 <= value <= PICKED_SMT_SECONDS:
        raise ValueError(f"seconds is a whole number of seconds per attempt, 1..{PICKED_SMT_SECONDS}")
    return value


#: A sweep's default seconds per attempt: short, so that one pass over many goals is cheap; a goal
#: these do not prove is only left for a longer attempt.
SWEEP_SECONDS = 15
#: Which goals a sweep takes: those of the layer with no certificate entry, or all of them.
SWEEP_SCOPES = ("open", "all")
_SWEEP_KEYS = {"goals", "actions", "clauses", "since_job", "premises", "components", "related", "assumptions",
               "fmf", "backend", "only"}

#: The checker's own smgmt retry of a check's `proof_workspace.smgmt_candidates` (`smgmt_retry_sweep`): at
#: most this many goals, this many seconds per attempt, and this many seconds for its whole job, which also
#: ends this long before the run's deadline; with less than the least time left, it does not run.
AUTO_SMGMT_GOALS = 60
AUTO_SMGMT_SECONDS = 20
AUTO_SMGMT_RUN_SECONDS = 600
AUTO_SMGMT_DEADLINE_MARGIN = 300
AUTO_SMGMT_LEAST_SECONDS = 60


def smgmt_retry_sweep(goals: Iterable[tuple[str, str]]) -> dict[str, object]:
    """The sweep (`sweep_spec`) that retries exactly ``goals`` with the smgmt backend, each from its
    target clause alone: what an agent's sweep with ``backend: "smgmt"`` and no premises runs."""
    return {"goals": "all", "only": [f"{action}/{clause}" for action, clause in goals],
            "backend": "smgmt", "fmf": "off"}


def sweep_spec(value: object, declared: set[str], assumptions: set[str], actions: list[str],
               components: Mapping[str, frozenset[str]]) -> dict[str, object]:
    """A premise sweep's request, checked before any Lean runs (`sweep_rungs` resolves it on the
    check's sources): ``goals`` (`SWEEP_SCOPES`, default ``open``), the ``actions`` and ``clauses``
    whose goals it takes (all when omitted), ``since_job`` (only the goals whose target clause is new
    or edited since that check), and the premises each goal gets besides its target clause: the
    ``premises`` named, the clauses of the ``components`` named (``basic``: the basic clauses), and
    with ``related`` those `related_clauses` finds; ``assumptions``, the model's assumptions kept
    (omitted: all); ``fmf``, the one finite-model-find setting (``off`` by default); and the optional
    ``backend`` (``smgmt`` with ``fmf`` off, or the usual solver when omitted); ``only``, the exact goals
    (``action/clause``) it takes, which the checker's own retry names (`smgmt_retry_sweep`). ``declared``,
    ``assumptions``, ``actions``: the layer's clauses, the model's named assumptions and its actions;
    ``components``: `clause_components` of its clause file. Raises ValueError, saying which."""

    if not isinstance(value, dict) or not set(value) <= _SWEEP_KEYS:
        raise ValueError(f"sweep is an object with some of {', '.join(sorted(_SWEEP_KEYS))}")

    def names(key: str, known: Iterable[str], what: str) -> list[str] | None:
        given = value.get(key)
        if given is None:
            return None
        if not isinstance(given, list) or not all(isinstance(name, str) for name in given):
            raise ValueError(f"sweep {key} is a list of names")
        unknown = sorted(set(given) - set(known))
        if unknown:
            raise ValueError(f"sweep {key}: no {what} {', '.join(unknown)}; there are {', '.join(sorted(known)) or 'none'}")
        return sorted(set(given))

    scope = value.get("goals", "open")
    if scope not in SWEEP_SCOPES:
        raise ValueError(f"sweep goals is one of {', '.join(SWEEP_SCOPES)}")
    since = value.get("since_job")
    if since is not None and (not isinstance(since, str) or not since):
        raise ValueError("sweep since_job is the job_id of an earlier check of this layer")
    related = value.get("related", False)
    if type(related) is not bool:
        raise ValueError("sweep related is a boolean")
    fmf = value.get("fmf", "off")
    if fmf not in ("off", "on"):
        raise ValueError("sweep fmf is off or on")
    backend = value.get("backend")
    if backend not in (None, "smgmt"):
        raise ValueError("sweep backend is smgmt when specified")
    if backend == "smgmt" and fmf != "off":
        raise ValueError("a smgmt sweep requires fmf off")
    known_components = {component for comps in components.values() for component in comps} | {BASIC}
    spec: dict[str, object] = {
        "goals": scope, "actions": names("actions", actions, "action"), "clauses": names("clauses", declared, "clause"),
        "since_job": since, "premises": names("premises", declared, "clause") or [],
        "components": names("components", known_components, "component") or [], "related": related,
        "assumptions": names("assumptions", assumptions, "assumption"), "fmf": fmf}
    if backend is not None:
        spec["backend"] = backend
    only = value.get("only")
    if only is not None:
        if not isinstance(only, list) or not only or not all(isinstance(goal, str) for goal in only):
            raise ValueError("sweep only is a list of goals, each action/clause")
        for goal in only:
            action, _, clause = goal.partition("/")
            if action not in actions or clause not in declared:
                raise ValueError(f"sweep only: no goal {goal} in this layer")
        spec["only"] = sorted(set(only))
    if spec["actions"] == [] or spec["clauses"] == []:
        raise ValueError("sweep actions and clauses, when given, name at least one")
    return spec


_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_FIELD = re.compile(r"^[ \t]*(immutable[ \t]+)?(?:relation|function|individual)[ \t]+([A-Za-z_][A-Za-z0-9_']*)",
                    re.MULTILINE)
_GHOST = re.compile(r"^[ \t]*ghost[ \t]+(?:relation|function|individual)[ \t]+([A-Za-z_][A-Za-z0-9_']*)",
                    re.MULTILINE)
_PROCEDURE = re.compile(r"^[ \t]*procedure[ \t]+([A-Za-z_][A-Za-z0-9_']*)", re.MULTILINE)
_WRITE = re.compile(r"^[ \t]*([A-Za-z_][A-Za-z0-9_']*)\b[^\n]*?:=", re.MULTILINE)


def _strip_comments(text: str) -> str:
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.DOTALL))


def _block(text: str, start: int) -> str:
    """The brace-delimited body after ``start`` (to its matching brace, or the end)."""
    opening = text.find("{", start)
    if opening < 0:
        return ""
    depth = 0
    for index in range(opening, len(text)):
        depth += {"{": 1, "}": -1}.get(text[index], 0)
        if depth == 0:
            return text[opening:index + 1]
    return text[opening:]


@dataclass(frozen=True)
class StateFields:
    """What `related_clauses` reads of a model's text, syntactically: its mutable and immutable
    state fields, the fields each ghost definition reads (through other ghosts too), and the
    fields each procedure writes (through the procedures it calls too)."""

    mutable: frozenset[str]
    immutable: frozenset[str]
    ghosts: Mapping[str, frozenset[str]]
    procedures: Mapping[str, frozenset[str]]

    @classmethod
    def of(cls, rest: str) -> StateFields:
        """From a check's model text without its actions (`inductive.Sources.rest`)."""
        text = _strip_comments(rest)
        mutable = frozenset(m.group(2) for m in _FIELD.finditer(text) if not m.group(1))
        immutable = frozenset(m.group(2) for m in _FIELD.finditer(text) if m.group(1))
        lines = text.splitlines(keepends=True)
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line))
        # A ghost's text: its line and the indented lines after it.
        bodies: dict[str, set[str]] = {}
        for match in _GHOST.finditer(text):
            row = next(i for i, at in enumerate(offsets) if at > match.start()) - 1
            body = [lines[row]]
            for line in lines[row + 1:]:
                if line.strip() and not line[0].isspace():
                    break
                body.append(line)
            bodies[match.group(1)] = set(_IDENT.findall("".join(body))) - {match.group(1)}
        ghosts = _closure({name: idents & (mutable | immutable) for name, idents in bodies.items()},
                          {name: idents & set(bodies) for name, idents in bodies.items()})
        called: dict[str, set[str]] = {}
        writes: dict[str, set[str]] = {}
        for match in _PROCEDURE.finditer(text):
            block = _block(text, match.end())
            called[match.group(1)] = set(_IDENT.findall(block))
            writes[match.group(1)] = {m.group(1) for m in _WRITE.finditer(block)} & mutable
        procedures = _closure(writes, {name: idents & set(writes) - {name} for name, idents in called.items()})
        return cls(mutable, immutable, ghosts, procedures)

    def reads(self, text: str) -> frozenset[str]:
        """The state fields ``text`` names, directly or through a ghost definition."""
        idents = set(_IDENT.findall(_strip_comments(text)))
        found = set(idents & (self.mutable | self.immutable))
        for ghost in idents & set(self.ghosts):
            found |= self.ghosts[ghost]
        return frozenset(found)

    def writes(self, action: str) -> frozenset[str]:
        """The mutable fields the action text ``action`` assigns, directly or in a procedure it calls."""
        text = _strip_comments(action)
        found = {m.group(1) for m in _WRITE.finditer(text)} & self.mutable
        for procedure in set(_IDENT.findall(text)) & set(self.procedures):
            found |= self.procedures[procedure]
        return frozenset(found)


def _closure(own: Mapping[str, set[str]], uses: Mapping[str, set[str]]) -> dict[str, frozenset[str]]:
    """Each name's ``own`` set with those of the names it ``uses``, transitively."""
    result: dict[str, frozenset[str]] = {}
    for name in own:
        seen, todo, found = {name}, [name], set()
        while todo:
            current = todo.pop()
            found |= own.get(current, set())
            for other in uses.get(current, set()) - seen:
                seen.add(other)
                todo.append(other)
        result[name] = frozenset(found)
    return result


def related_clauses(fields: StateFields, clauses: Mapping[str, str], action: str, target: str) -> set[str]:
    """The clauses that read a mutable field the action ``action`` writes or the clause ``target``
    reads (`StateFields`; immutable fields, which every clause may read, do not relate clauses).
    Syntactic: a clause it misses or adds changes only which premises a goal is tried from, never
    what a proof proves."""
    shared = (fields.writes(action) | fields.reads(clauses[target])) & fields.mutable
    return {name for name, text in clauses.items() if fields.reads(text) & shared}


def sweep_rungs(spec: Mapping[str, object], sources: Sources, components: Mapping[str, frozenset[str]],
                seconds: int, open_goals: Iterable[tuple[str, str]] | None = None,
                since: Mapping[str, str] | None = None) -> dict[tuple[str, str], tuple[Rung, ...]]:
    """The goals a sweep (`sweep_spec`) runs on the check's ``sources``, each with its one rung: from
    its target clause and the premises the sweep selects, the assumptions it keeps, at ``seconds`` per
    attempt and one finite-model-find setting. ``open_goals``: the goals with no certificate entry (for
    scope ``open``); ``since``: the clause texts of the check ``since_job`` names. A sweep takes only
    preservation goals of an action: an initializer goal assumes no invariant, and a derivation's goal
    and a derived clause's goals stand on its sources. Raises ValueError when no goal is left."""

    clauses = dict(sources.clauses)
    derived = set(sources.derived or ()) | set(sources.derivations)
    actions, targets = spec.get("actions"), spec.get("clauses")
    open_set = None if open_goals is None else set(open_goals)
    tagged = {name: comps for name, comps in components.items() if comps and name in clauses}
    chosen = set(cast(list, spec.get("premises") or []))
    for component in cast(list, spec.get("components") or []):
        chosen |= (set(clauses) - set(tagged)) if component == BASIC else {
            name for name, comps in tagged.items() if component in comps}
    fields = StateFields.of(sources.rest) if spec.get("related") else None
    kept = spec.get("assumptions")
    rungs: dict[tuple[str, str], tuple[Rung, ...]] = {}
    smgmt = spec.get("backend") == "smgmt"
    only = spec.get("only")
    for action, target in sources.vcs:
        if (action in (INITIALIZER, DERIVATION) or target == IMPLICIT_CLAUSE or target not in clauses
                or (only is not None and f"{action}/{target}" not in cast(list, only))
                or target in derived or (actions is not None and action not in cast(list, actions))
                or (targets is not None and target not in cast(list, targets))
                or (open_set is not None and (action, target) not in open_set)
                or (since is not None and since.get(target) == clauses[target])):
            continue
        premises = {target} | (chosen & set(clauses))
        if fields is not None:
            premises |= related_clauses(fields, clauses, sources.actions.get(action, ""), target)
        rungs[(action, target)] = (Rung(
            "p", "picked", tuple(sorted(premises)), seconds, fmf=str(spec.get("fmf", "off")), rlimit=rlimit_of(seconds),
            assumptions=None if kept is None else tuple(cast(list, kept)),
            frame="off" if smgmt else "auto", backend="smgmt" if smgmt else None),)
    if not rungs:
        raise ValueError("no goal of this check matches the sweep" + (
            " (every matching goal has a certificate entry)" if open_set is not None else ""))
    return rungs
