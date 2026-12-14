"""A rely–guarantee split as data, and its composition into the original check.

``decomposition.json`` with schema 3 (mode ``decompose``) states the split:
the components, the actions each owns, each component's view (fields of the
model's state), its invariant as clauses of the model, what it imports and
exports, and the names of its relations and of the proofs of its obligations.
Lean is left for the two-state relations and the proofs.

From the spec this module writes

- the clause file of the layer it composes into (`clause_file`): the agent
  translates nothing by hand;
- the Lean of `VeilRefinement.RelyGuarantee.Compose` around the agent's
  sources: views, the invariants on them, monotonicity of each action
  (`prelude`), then each obligation with its statement, and for each original
  VC "action preserves clause" a proof from them (`epilogue`).

The protected model is one layer of the package (`DEFAULT_LAYER`, a
parameter throughout): its module, file and clause file, and the original
check of that layer, which stays the acceptance: a composed
proof is an attached ``@[veil]`` theorem of Veil's own statement, audited as
any attached proof. A VC with an obligation unproved, and every VC the spec
does not reach (``doesNotThrow``, a clause no component holds), is left to the
solver as before.
"""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import lean_policy, module_cache, safe_io
from .inductive import COMPOSE_LIBRARY as LIBRARY
from .inductive import DEFAULT_SMT_RLIMIT, Composed, materialize_model, wall_ceiling
from .lean import Fence, VeilRunnerError, ensure_private_dir, repository_root
from .ledger import canonical, digest
from .proof_attempt import COMMANDS, PERSIST

SCHEMA = 3
#: The spec's file in a package.
FILE = "decomposition.json"
#: The layer a split composes into, unless the spec says (`"layer"`): the protected model of that
#: layer of the package, whose original invariant check accepts it. The decompose route composes
#: into the concrete layer, simplify-decompose into the abstract one; the stages check that a
#: spec names its route's layer. Nothing below assumes either.
DEFAULT_LAYER = "concrete"
LAYERS = ("concrete", "abstract")
#: The phases of `check-decomposition`.
PHASES = ("validate", "local", "connections", "bmc", "walk")
#: What a walk's time limit leaves for printing its result.
WALK_REPORT_SECONDS = 15
#: The namespace, inside the model's, of everything generated.
RG = "RG"
#: A component's obligations, and what each is about.
LOCAL = ("initial", "own", "environment", "guarantee")
#: Names under `RG` that are not components.
RESERVED = ("assumptions", "all", "exports", "clause", "cover", "step", "safety", "system", "plan")
INITIALIZER = "initializer"
#: After the obligations are stated: the solver-proved ones are attempted, at once (`#rg_solve`).
SOLVE = "#rg_solve"
BEGIN = "-- BEGIN GENERATED from decomposition.json: edit the spec, not these lines"
END = "-- END GENERATED"

_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
_SORT = re.compile(r"(?m)^[ \t]*(?:type|enum)[ \t]+([A-Za-z_][A-Za-z0-9_']*)")
_REPORT = re.compile(r'(?m)^\{.*"kind":"rg_[a-z]+".*\}$')


@dataclass(frozen=True)
class Proof:
    """How an obligation is proved: by the Lean declaration ``declaration``,
    or by the solver with ``unfold`` (the definitions the relations use)
    unfolded."""

    declaration: str | None = None
    unfold: tuple[str, ...] = ()


@dataclass(frozen=True)
class Clause:
    name: str
    #: Veil clause text; None for a clause the model declares (a safety clause).
    text: str | None
    export: bool


@dataclass(frozen=True)
class Component:
    name: str
    actions: tuple[str, ...]
    view: tuple[str, ...]
    clauses: tuple[Clause, ...]
    #: (component, clause): exported clauses of other components, assumed on the state before a step.
    imports: tuple[tuple[str, str], ...]
    initial: str
    rely: str | None
    guarantee: str
    frame: str | None
    proofs: dict[str, Proof | dict[str, Proof]]


@dataclass(frozen=True)
class Spec:
    root: Path
    layer: str
    sources: tuple[str, ...]
    components: tuple[Component, ...]
    cover: dict[str, Proof]
    step: dict[tuple[str, str], Proof]
    safety: dict[str, Proof]

    def component(self, name: str | None) -> Component:
        found = next((c for c in self.components if c.name == name), None)
        if found is None:
            raise ValueError(f"select a component: {', '.join(c.name for c in self.components)}")
        return found

    @property
    def actions(self) -> tuple[str, ...]:
        return tuple(a for c in self.components for a in c.actions)

    @property
    def exported(self) -> tuple[str, ...]:
        return tuple(clause.name for c in self.components for clause in c.clauses if clause.export)


def is_spec(path: Path) -> bool:
    """Whether ``path`` is a schema-3 decomposition (else the typed package of `decomposition`)."""
    try:
        data = json.loads(safe_io.read_text(path.absolute().parent, path.absolute()))
    except (OSError, ValueError):
        return False
    return isinstance(data, dict) and data.get("schema") == SCHEMA


def spec_layer(raw: bytes | None) -> str | None:
    """The layer a spec's bytes compose into; None for anything that is no spec."""
    try:
        data = json.loads(raw or b"")
    except ValueError:
        return None
    if not isinstance(data, dict) or data.get("schema") != SCHEMA:
        return None
    layer = data.get("layer", DEFAULT_LAYER)
    return layer if layer in LAYERS else None


def spec_sources(raw: bytes | None) -> tuple[str, ...]:
    """The source files a spec's bytes name; none for anything else."""
    try:
        data = json.loads(raw or b"")
    except ValueError:
        return ()
    if not isinstance(data, dict) or data.get("schema") != SCHEMA or not isinstance(data.get("sources"), list):
        return ()
    return tuple(s for s in data["sources"] if isinstance(s, str) and not Path(s).is_absolute()
                 and ".." not in Path(s).parts)


def _keys(value: Any, allowed: set[str], required: set[str], where: str) -> dict[str, Any]:
    if not isinstance(value, dict) or set(value) - allowed or required - set(value):
        raise ValueError(f"{where}: an object with {', '.join(sorted(required))}"
                         + (f" and optionally {', '.join(sorted(allowed - required))}" if allowed - required else ""))
    return value


def _names(value: Any, where: str, pattern: re.Pattern[str] = _IDENT) -> tuple[str, ...]:
    if (not isinstance(value, list) or not all(isinstance(v, str) and pattern.fullmatch(v) for v in value)
            or len(set(value)) != len(value)):
        raise ValueError(f"{where}: a list of distinct names")
    return tuple(value)


def _name(value: Any, where: str) -> str:
    if not isinstance(value, str) or not _NAME.fullmatch(value):
        raise ValueError(f"{where}: a Lean declaration name")
    return value


def _proof(value: Any, where: str) -> Proof:
    if isinstance(value, str):
        return Proof(declaration=_name(value, where))
    if isinstance(value, dict) and set(value) == {"smt"}:
        return Proof(unfold=_names(value["smt"], where + ".smt", _NAME))
    raise ValueError(f'{where}: a Lean declaration name, or {{"smt": [definitions to unfold]}}')


def load(path: Path) -> Spec:
    """The spec at ``path``, checked as far as the file alone allows. What
    needs the model (`check_model` here, the sorts, the actions and the fields
    in Lean) is checked where the model is read."""

    path = path.absolute()
    data = _keys(json.loads(safe_io.read_text(path.parent, path)),
                 {"schema", "mode", "layer", "sources", "components", "connections"},
                 {"schema", "mode", "sources", "components"}, "decomposition")
    if data["schema"] == 2:
        raise ValueError("schema 2 is no longer supported: schema 3 removes own, requires guarantee, "
                         "and makes rely optional; write a fresh decomposition spec")
    if data["schema"] != SCHEMA or data["mode"] != "decompose":
        raise ValueError("a decomposition spec has schema 3 and mode decompose")
    layer = data.get("layer", DEFAULT_LAYER)
    if layer not in LAYERS:
        raise ValueError(f"layer: the layer the split composes into, one of {', '.join(LAYERS)}")
    sources = data["sources"]
    if (not isinstance(sources, list) or not sources or len(set(sources)) != len(sources)
            or not all(isinstance(s, str) and not Path(s).is_absolute() and ".." not in Path(s).parts
                       and Path(s).suffix == ".lean" for s in sources)):
        raise ValueError("sources: the relative .lean files of the relations and proofs, in the order to read them")
    if not isinstance(data["components"], list) or not data["components"]:
        raise ValueError("components: at least one")
    components = []
    for entry in data["components"]:
        if isinstance(entry, dict) and "own" in entry:
            raise ValueError("component.own was removed in schema 3: use the model's owned actions directly; "
                             "guarantee is the component's promise about those steps")
        entry = _keys(entry, {"name", "actions", "view", "invariant", "imports", "initial", "rely",
                              "guarantee", "frame", "proofs"},
                      {"name", "actions", "view", "invariant", "initial", "guarantee"}, "component")
        name = entry["name"]
        if not isinstance(name, str) or not _IDENT.fullmatch(name) or name in RESERVED:
            raise ValueError(f"component name {name!r}: an identifier other than {', '.join(RESERVED)}")
        if not isinstance(entry["invariant"], list):
            raise ValueError(f"{name}.invariant: a list of clauses")
        clauses = []
        for clause in entry["invariant"]:
            clause = _keys(clause, {"name", "clause", "export"}, {"name"}, f"{name}.invariant")
            text = clause.get("clause")
            if (not isinstance(clause["name"], str) or not _IDENT.fullmatch(clause["name"])
                    or not (text is None or isinstance(text, str) and text.strip())
                    or not isinstance(clause.get("export", False), bool)):
                raise ValueError(f"{name}.invariant: each clause is {{name, clause: Veil clause text "
                                 "(none for a clause of the model), export: true or false}}")
            clauses.append(Clause(clause["name"], text.strip() if text else None, clause.get("export", False)))
        imports = []
        for item in _names(entry.get("imports", []), f"{name}.imports", _NAME):
            if item.count(".") != 1:
                raise ValueError(f"{name}.imports: each is component.clause, not {item!r}")
            provider, clause_name = item.split(".")
            imports.append((provider, clause_name))
        proofs = _keys(entry.get("proofs", {}), set(LOCAL), set(), f"{name}.proofs")
        components.append(Component(
            name=name, actions=_names(entry["actions"], f"{name}.actions"),
            view=_names(entry["view"], f"{name}.view"), clauses=tuple(clauses), imports=tuple(imports),
            initial=_name(entry["initial"], f"{name}.initial"),
            rely=_name(entry["rely"], f"{name}.rely") if "rely" in entry else None, guarantee=_name(entry["guarantee"], f"{name}.guarantee"),
            frame=None if entry.get("frame") is None else _name(entry["frame"], f"{name}.frame"),
            proofs={key: ({str(k): _proof(v, f"{name}.proofs.{key}.{k}") for k, v in value.items()}
                          if key in ("own", "guarantee", "environment") and isinstance(value, dict)
                          and set(value) != {"smt"} else _proof(value, f"{name}.proofs.{key}"))
                    for key, value in proofs.items()}))
    by_name = {c.name: c for c in components}
    if len(by_name) != len(components):
        raise ValueError("component names must be distinct")
    owned = [a for c in components for a in c.actions]
    if len(set(owned)) != len(owned) or INITIALIZER in owned:
        raise ValueError("each action has exactly one owner (the initializer has none)")
    held = [clause.name for c in components for clause in c.clauses]
    if len(set(held)) != len(held):
        raise ValueError("each clause belongs to one component")
    for c in components:
        for provider, clause_name in c.imports:
            source = by_name.get(provider)
            if source is None or source is c or clause_name not in [x.name for x in source.clauses if x.export]:
                raise ValueError(f"{c.name}.imports: {provider}.{clause_name} is not an exported clause "
                                 "of another component")
    connections = _keys(data.get("connections", {}), {"cover", "step", "safety"}, set(), "connections")
    cover = {action: _proof(value, f"connections.cover.{action}")
             for action, value in _keys(connections.get("cover", {}), {INITIALIZER}, set(),
                                        "connections.cover (only initializer; owned actions use guarantee)").items()}
    step: dict[tuple[str, str], Proof] = {}
    for key, value in connections.get("step", {}).items() if isinstance(connections.get("step", {}), dict) else ():
        pair = key.split(">")
        if len(pair) != 2 or pair[0] == pair[1] or pair[0] not in by_name or pair[1] not in by_name:
            raise ValueError(f"connections.step: {key!r} is not `mover>observer` of two components")
        if by_name[pair[1]].rely is None:
            raise ValueError(f"connections.step.{key}: the observer has no explicit rely; "
                             "prove its environment obligation instead")
        step[(pair[0], pair[1])] = _proof(value, f"connections.step.{key}")
    safety_entries = connections.get("safety", {})
    if not isinstance(safety_entries, dict) or not all(_IDENT.fullmatch(str(k)) for k in safety_entries):
        raise ValueError("connections.safety: maps a safety clause no component holds to its proof")
    if set(safety_entries) & set(held):
        raise ValueError("connections.safety: a clause a component holds needs no safety proof")
    safety = {str(k): _proof(v, f"connections.safety.{k}") for k, v in safety_entries.items()}
    return Spec(path.parent, layer, tuple(sources), tuple(components), cover, step, safety)


def sorts_of(model: str) -> tuple[str, ...]:
    """The sorts the model's text declares, in order. `#rg_begin` refuses them unless they are the model's."""
    return tuple(_SORT.findall(lean_policy.strip_comments(model)))


def check_model(spec: Spec, model: str) -> None:
    """What of the spec the model's text decides: a clause with text is new,
    one without is the model's."""

    from .ladder import declared_clauses

    declared = declared_clauses(lean_policy.strip_comments(model))
    for c in spec.components:
        for clause in c.clauses:
            if clause.text is None and clause.name not in declared:
                raise ValueError(f"{c.name}.invariant: {clause.name} has no clause text and the model declares "
                                 "no clause of that name")
            if clause.text is not None and clause.name in declared:
                raise ValueError(f"{c.name}.invariant: the model declares {clause.name} already; name it "
                                 "without clause text")
    for name in spec.safety:
        if name not in declared:
            raise ValueError(f"connections.safety: the model declares no clause {name}")


def clause_file(spec: Spec, existing: str = "") -> str:
    """The clause file of the concrete layer: the spec's clauses, each tagged
    with its component (the premise ladder reads the tags), then what
    ``existing`` holds after its generated part (clauses the agent added)."""

    lines = [BEGIN]
    for c in spec.components:
        for clause in c.clauses:
            if clause.text is None:
                lines.append(f"-- components of {clause.name}: {c.name}")
            else:
                lines += [f"-- components: {c.name}",
                          f"invariant [{clause.name}] " + "\n  ".join(clause.text.splitlines())]
    lines.append(END)
    rest = existing.split(END + "\n", 1)[1] if END + "\n" in existing else ""
    return "\n".join(lines) + "\n" + rest


def clause_file_problem(spec: Spec, text: str) -> str | None:
    """Why ``text`` is not a clause file of ``spec`` (its generated part is not what the spec gives)."""
    if not text.startswith(clause_file(spec)):
        return ("the concrete clause file does not start with the clauses decomposition.json generates: "
                "run check-decomposition --phase validate, which writes them")
    return None


def split_digest(spec: Spec, model: str) -> str:
    """A digest of what a split's obligations mean beyond their statements: the spec, the agent's
    sources and the model. A recorded solver configuration goes stale when any of them changes."""
    parts = {"spec": safe_io.read_text(spec.root, spec.root / FILE) if (spec.root / FILE).is_file() else "",
             "sources": {name: text for name, text in source_files(spec)}, "model": model}
    return digest(canonical(parts))


def lemma_key(layer: str, module: str, split: str, command: str) -> str:
    """What a recorded solver configuration of an obligation is replayed on: its tool-generated
    statement (the command without a configuration), the model's module and layer, and the split."""
    return digest(canonical({"layer": layer, "module": module, "split": split, "statement": command}))


def replay_clause(row: dict) -> str:
    """The configuration a ``lemma`` row recorded, as `#rg_smt_lemma`'s ``replay``: its finite-model-find
    setting, and the one attempt a replay makes, at 1.5 times its limit (`smt_cache.replay_rungs`)."""
    from .smt_cache import replay_rungs

    rungs = replay_rungs({**row, "decided_by": row.get("fmf")}, None)
    pairs = " ".join(f"{rung.rlimit or 0} {rung.timeout or row.get('smt_timeout') or 1}" for rung in rungs)
    return f" replay {row.get('fmf')} {pairs}"


def lemma_rows(table: list[dict], layer: str) -> dict[str, dict]:
    """The newest ``lemma`` row of each obligation of ``layer`` in an SMT results table."""
    found: dict[str, dict] = {}
    for row in table:
        if row.get("row") == "lemma" and row.get("layer") == layer and isinstance(row.get("lemma"), str):
            if row.get("fmf") in ("on", "off") and isinstance(row.get("key"), str):
                found[row["lemma"]] = row
    return found


def _q(name: str) -> str:
    return f"{RG}.{name}"


def _tuple(items: list[str]) -> str:
    """A proof of a conjunction of `items` (right-nested, as `#rg_clauses` builds it)."""
    return "trivial" if not items else items[0] if len(items) == 1 else "⟨" + ", ".join(items) + "⟩"


def _part(index: int, count: int) -> str:
    """The projection of the `index`-th of `count` conjuncts."""
    return "" if count == 1 else ".2" * index + (".1" if index < count - 1 else "")


@dataclass
class Covers:
    """The WP lemmas a composed proof consumes, and its projections from their conjunction."""
    names: list[str] = field(default_factory=list)
    cited: list[str] = field(default_factory=list)

    def arguments(self, pre: str, *extra: str) -> str:
        cover = " and ".join(map(_q, self.names))
        cited = ", ".join(map(_q, dict.fromkeys([*self.cited, *extra])))
        return f"cover {cover}{pre} [{cited}]"

    def use(self, name: str) -> str:
        if name not in self.names:
            self.names.append(name)
        return f"rgPost{self.names.index(name)}"

    def bind(self, body: str) -> str:
        return "".join(f"have rgPost{i} := rgCover{_part(i, len(self.names))}; "
                       for i in range(len(self.names))) + body


@dataclass
class StepPost:
    name: str
    proof: Proof | None
    # Generated conjuncts in the order used by a hand proof of the whole statement.
    parts: dict[str, str]
    whole: str

    def fact(self, part: str, covers: Covers) -> str:
        if self.proof is not None and self.proof.declaration is None:
            return covers.use(f"{self.name}.{part}")
        return covers.use(self.name) + _part(list(self.parts).index(part), len(self.parts))


def _proof_for(c: Component, which: str, item: str | None = None) -> Proof | None:
    proof = c.proofs.get(which)
    return proof.get(item or "") if isinstance(proof, dict) else proof


class Generator:
    """The Lean text of a spec over the model ``module`` with ``sorts``."""

    def __init__(self, spec: Spec, module: str, sorts: tuple[str, ...], split: str = "",
                 replay: dict[str, dict] | None = None) -> None:
        """``split``: a digest of everything the obligations' meaning depends on beyond their
        statements (the spec, the sources, the model; `split_digest`). ``replay``: the recorded
        deciding configuration of solver-proved obligations, by name (`lemma` rows of the SMT
        results table): an obligation whose row has its key (`lemma_key`) is attempted on that
        configuration alone."""
        self.spec, self.module = spec, module
        self.split, self.replay = split, replay or {}
        #: Each solver-proved obligation's key, and whether its configuration was replayed
        #: (``replayed``), or the run's taken because its table has no row for it (``no_entry``) or
        #: only a row of another key (``stale_entry``). Filled by `lemmas`.
        self.configs: dict[str, dict[str, str]] = {}
        self.sorts = " ".join(sorts)
        self.theory = f"Theory {self.sorts}".strip()
        self.state = f"State (FieldAbstractType {self.sorts})" if sorts else "State FieldAbstractType"
        self.sort_list = ", ".join(sorts)

    def view(self, c: Component) -> str:
        return f"{_q(c.name)}.View {self.sorts}".strip()

    # ---- before the agent's sources ---------------------------------------------------------

    def prelude(self) -> str:
        spec, m = self.spec, self.module
        lines = [f"#rg_begin {m} [{self.sort_list}] [{', '.join(spec.actions)}]",
                 f"#rg_assumptions {_q('assumptions')} of {m}",
                 f"#rg_clauses {_q('all')} of {m} on State [] all",
                 f"#rg_clauses {_q('exports')} of {m} on State [{', '.join(spec.exported)}]"]
        for name in [clause.name for c in spec.components for clause in c.clauses] + list(spec.safety):
            lines.append(f"#rg_clauses {_q('clause.' + name)} of {m} on State [{name}]")
        for c in spec.components:
            q = _q(c.name)
            lines += [f"#rg_view {q}.View {q}.view of {m} [{', '.join(c.view)}]",
                      f"#rg_clauses {q}.invariant of {m} on {q}.View [{', '.join(x.name for x in c.clauses)}]",
                      f"#rg_clauses {q}.imports of {m} on {q}.View [{', '.join(x for _, x in c.imports)}]",
                      f"#rg_clauses {q}.exported of {m} on {q}.View "
                      f"[{', '.join(x.name for x in c.clauses if x.export)}]",
                      f"def {q}.pre (th : {self.theory}) (s : {self.state}) : Prop := "
                      f"{q}.invariant th ({q}.view s) ∧ {q}.imports th ({q}.view s)"]
        lines += [f"#rg_mono {action} of {m}" for action in (INITIALIZER, *spec.actions)]
        lines += [f"#rg_and {action} of {m}" for action in (INITIALIZER, *spec.actions)]
        return "\n".join(lines) + "\n"

    def signatures(self) -> str:
        """Each relation the spec names has the type its obligations use it at."""
        lines = []
        for c in self.spec.components:
            v = self.view(c)
            lines.append(f"example : {self.theory} → {v} → Prop := {c.initial}")
            lines += [f"example : {self.theory} → {v} → {v} → Prop := {relation}"
                      for relation in (c.rely, c.guarantee) if relation is not None]
            if c.frame is not None:
                lines.append(f"example : {self.theory} → {self.state} → {self.state} → Prop := {c.frame}")
        return "\n".join(lines) + "\n"

    # ---- the obligations ----------------------------------------------------------------------

    def _frame(self, c: Component, before: str = "s", after: str = "t", th: str = "th") -> str:
        return "True" if c.frame is None else f"{c.frame} {th} {before} {after}"

    def local_statement(self, c: Component, which: str) -> str:
        q, v = _q(c.name), self.view(c)
        if which == "initial":
            return (f"∀ (th : {self.theory}) (x : {v}), {_q('assumptions')} th → {c.initial} th x → "
                    f"{q}.invariant th x")
        if which != "environment" or c.rely is None:
            raise ValueError("own and guarantee are action obligations; a default environment names its mover")
        return (f"∀ (th : {self.theory}) (x y : {v}), {_q('assumptions')} th → "
                f"{q}.invariant th x → {q}.imports th x → {c.rely} th x y → {q}.invariant th y")

    def environment_statement(self, mover: Component, observer: Component) -> str:
        """Full states connect different views; a frame restricts fields the guarantee cannot see.

        With no frame those fields are unrestricted, never implicitly unchanged. Every pair is
        checked, including disjoint views: a frame can make such an obligation trivial.
        """
        q = _q(observer.name)
        return (f"∀ (th : {self.theory}) (s t : {self.state}), {_q('assumptions')} th → "
                f"{_q('exports')} th s → {q}.imports th ({q}.view s) → "
                f"{q}.invariant th ({q}.view s) → "
                f"{mover.guarantee} th ({_q(mover.name)}.view s) ({_q(mover.name)}.view t) → "
                f"{self._frame(observer)} → {q}.invariant th ({q}.view t)")

    def step_statement(self, mover: Component, observer: Component) -> str:
        assert observer.rely is not None
        return (f"∀ (th : {self.theory}) (s t : {self.state}), {_q('assumptions')} th → {_q('exports')} th s → "
                f"{mover.guarantee} th ({_q(mover.name)}.view s) ({_q(mover.name)}.view t) → "
                f"{self._frame(observer)} → "
                f"{observer.rely} th ({_q(observer.name)}.view s) ({_q(observer.name)}.view t)")

    def safety_statement(self, clause: str) -> str:
        held = " → ".join(f"{_q(c.name)}.invariant th ({_q(c.name)}.view s)" for c in self.spec.components)
        return (f"∀ (th : {self.theory}) (s : {self.state}), {_q('assumptions')} th → {held} → "
                f"{_q('clause.' + clause)} th s")

    def _post(self, action: str, which: str) -> StepPost:
        if action == INITIALIZER:
            parts = {c.name: f"{c.initial} th ({_q(c.name)}.view t)" for c in self.spec.components}
            return StepPost(f"cover.{action}", self.spec.cover.get(action), parts, " ∧ ".join(parts.values()))
        owner = self.owner(action)
        q = _q(owner.name)
        if which == "own":
            # The full-state single-clause predicates are definitionally equal to
            # the corresponding component clauses on its projection.
            parts = {c.name: f"{_q('clause.' + c.name)} th t" for c in owner.clauses} or {"empty": "True"}
            whole = f"{q}.invariant th ({q}.view t)"
        else:
            parts = {"guarantee": f"{owner.guarantee} th ({q}.view s) ({q}.view t)"}
            parts.update({f"frame.{c.name}": self._frame(c) for c in self.spec.components if c is not owner})
            whole = " ∧ ".join(parts.values())
        return StepPost(f"{owner.name}.{which}.{action}", _proof_for(owner, which, action), parts, whole)

    def owner(self, action: str) -> Component:
        return next(c for c in self.spec.components if action in c.actions)

    def _defined(self, *components: Component) -> list[str]:
        """What a solver query about ``components`` unfolds besides the agent's definitions."""
        names = [_q("assumptions"), _q("exports")]
        for c in components:
            q = _q(c.name)
            names += [f"{q}.invariant", f"{q}.imports", f"{q}.view", f"{q}.pre", c.initial, c.guarantee]
            names += [c.rely] if c.rely else []
            names += [c.frame] if c.frame else []
        return names

    def lemmas(self) -> dict[str, str]:
        """Each obligation that has a proof, by its name under `RG`, as the command that states and proves it."""
        spec, m = self.spec, self.module
        found: dict[str, str] = {}

        def solver(name: str, head: str, tail: str) -> str:
            """The command of a solver-proved obligation, ``head`` then ``tail``, with its recorded
            configuration when the table has one for exactly this obligation."""
            key = lemma_key(spec.layer, m, self.split, head + tail)
            row = self.replay.get(name)
            config = "no_entry" if row is None else "replayed" if row.get("key") == key else "stale_entry"
            self.configs[name] = {"key": key, "config": config}
            return head + (replay_clause(row) if config == "replayed" and row is not None else "") + tail

        def lemma(name: str, statement: str, proof: Proof | None, defined: list[str]) -> None:
            if proof is None:
                return
            if proof.declaration is not None:
                found[name] = f"#rg_lemma {_q(name)} : {statement} := {proof.declaration}"
            else:
                unfold = ", ".join(dict.fromkeys([*proof.unfold, *defined]))
                found[name] = solver(name, f"#rg_smt_lemma {_q(name)} of {m} [{unfold}]", f" : {statement}")

        def step(post: StepPost, action: str, defined: list[str], pre: str = "") -> None:
            proof = post.proof
            if proof is None:
                return
            kind = "step" if pre else "cover"
            head = f"of {m} for {action}{pre}"
            if proof.declaration is not None:
                found[post.name] = f"#rg_{kind} {_q(post.name)} {head} : {post.whole} := {proof.declaration}"
                return
            for part, goal in post.parts.items():
                name = f"{post.name}.{part}"
                predicates = [goal.split()[0]] if goal != "True" else []
                unfold = ", ".join(dict.fromkeys([*proof.unfold, *defined, *predicates]))
                found[name] = solver(name, f"#rg_smt_{kind} {_q(name)} {head} [{unfold}]", f" : {goal}")

        for c in spec.components:
            lemma(f"{c.name}.initial", self.local_statement(c, "initial"), _proof_for(c, "initial"), self._defined(c))
            if c.rely is not None:
                lemma(f"{c.name}.environment", self.local_statement(c, "environment"),
                      _proof_for(c, "environment"), self._defined(c))
            else:
                for mover in spec.components:
                    if mover is not c:
                        lemma(f"{c.name}.environment.{mover.name}", self.environment_statement(mover, c),
                              _proof_for(c, "environment", mover.name), self._defined(mover, c))
            for action in c.actions:
                pre = f" given {_q(c.name)}.pre"
                step(self._post(action, "own"), action, self._defined(c), pre)
                step(self._post(action, "guarantee"), action, self._defined(*spec.components), pre)
        step(self._post(INITIALIZER, "cover"), INITIALIZER, self._defined(*spec.components))
        for (mover_name, observer_name), proof in spec.step.items():
            a, b = spec.component(mover_name), spec.component(observer_name)
            lemma(f"step.{mover_name}.{observer_name}", self.step_statement(a, b), proof, self._defined(a, b))
        for clause, proof in spec.safety.items():
            lemma(f"safety.{clause}", self.safety_statement(clause), proof,
                  [*self._defined(*spec.components), _q("clause." + clause)])
        return found

    # ---- the original VCs ---------------------------------------------------------------------

    def _held(self, c: Component) -> tuple[str, str]:
        """Proofs of a component's invariant and imports on its view of the state before the step."""
        return (_tuple([f"rgh_{clause.name}" for clause in c.clauses]),
                _tuple([f"rgh_{clause}" for _, clause in c.imports]))

    def _after(self, c: Component, action: str, post: StepPost, covers: Covers,
               clause: str | None = None) -> str:
        """Proof of a clause (or the full component invariant) after the action."""
        spec, q = self.spec, _q(c.name)
        if action == INITIALIZER:
            covers.cited.append(f"{c.name}.initial")
            term = f"({q}.initial rgTh ({q}.view rgT) has {post.fact(c.name, covers)})"
        elif c is self.owner(action):
            if clause is not None:
                return post.fact(clause, covers)
            return _tuple([post.fact(part, covers) for part in post.parts])
        else:
            owner = self.owner(action)
            guarantee = post.fact("guarantee", covers)
            frame = post.fact(f"frame.{c.name}", covers)
            invariant, imports = self._held(c)
            exports = _tuple([f"rgh_{name}" for name in spec.exported])
            if c.rely is None:
                name = f"{c.name}.environment.{owner.name}"
                covers.cited.append(name)
                term = f"({_q(name)} rgTh rgS rgT has {exports} {imports} {invariant} {guarantee} {frame})"
            else:
                step = f"step.{owner.name}.{c.name}"
                covers.cited.extend([f"{c.name}.environment", step])
                rely = f"({_q(step)} rgTh rgS rgT has {exports} {guarantee} {frame})"
                views = f"({q}.view rgS) ({q}.view rgT)"
                term = f"({q}.environment rgTh {views} has {invariant} {imports} {rely})"
        if clause is not None:
            term += _part([x.name for x in c.clauses].index(clause), len(c.clauses))
        return term

    def _pre(self, action: str) -> str:
        invariant, imports = self._held(self.owner(action))
        return f"⟨{invariant}, {imports}⟩"

    def vcs(self) -> list[str]:
        """Compose once per action. Each individual VC also has its own minimal cover
        and dependencies in case the action-wide proof is unavailable."""
        spec, m = self.spec, self.module
        lines = []
        for action in (INITIALIZER, *spec.actions):
            pre = "" if action == INITIALIZER else f" given {self._pre(action)}"

            post = self._post(action, "guarantee")
            own = self._post(action, "own") if action != INITIALIZER else post
            joint = Covers()
            bound, parts, clauses, singles = [], [], [], []
            for i, c in enumerate(spec.components):
                group = own if action in c.actions else post
                after = self._after(c, action, group, joint)
                bound.append(f"have rgA{i} : {_q(c.name)}.invariant rgTh ({_q(c.name)}.view rgT) := {after}; ")
                for k, held in enumerate(c.clauses):
                    clauses.append(held.name)
                    parts.append(f"rgA{i}{_part(k, len(c.clauses))}")
                    covers = Covers()
                    term = self._after(c, action, group, covers, held.name)
                    singles.append(f"#rg_vc {action} {held.name} of {m} post {_q('clause.' + held.name)} "
                                   f"{covers.arguments(pre)} := {covers.bind(term)}")
            component_terms = " ".join(f"rgA{i}" for i in range(len(spec.components)))
            for name in spec.safety:
                safety = f"safety.{name}"
                clauses.append(name)
                term = f"({_q(safety)} rgTh rgT has {component_terms})"
                parts.append(term)
                singles.append(f"#rg_vc {action} {name} of {m} post {_q('clause.' + name)} "
                               f"{joint.arguments(pre, safety)} := {joint.bind(''.join(bound) + term)}")
            args = joint.arguments(pre, *("safety." + name for name in spec.safety))
            lines.append(f"#rg_action {action} of {m} {args} "
                         f"clauses [{', '.join(clauses)}] := {joint.bind(''.join(bound) + _tuple(parts))}")
            lines.extend(singles)
        return lines

    def epilogue(self) -> str:
        return "\n".join([*self.lemmas().values(), SOLVE, *self.vcs()]) + "\n"

    # ---- the plan the walk and the bounded check read ------------------------------------------

    def environment(self, c: Component) -> str:
        if c.rely is not None:
            return f"{c.rely} th ({_q(c.name)}.view s) ({_q(c.name)}.view t)"
        return " ∨ ".join(
            f"({mover.guarantee} th ({_q(mover.name)}.view s) ({_q(mover.name)}.view t) ∧ {self._frame(c)})"
            for mover in self.spec.components if mover is not c) or "False"

    def plan(self) -> str:
        """Each component as a `Component` of the model's system, and the plan: what `#rg_walk`
        and a bounded check (`#rg_query Bounded`) read."""
        spec = self.spec
        core = "InVeil.RelyGuarantee"
        lines = []
        for c in spec.components:
            q = _q(c.name)
            lines.append(f"#rg_steps {q}.steps of {self.module} [{', '.join(c.actions)}]")
            # `assumption` and `invariant` are keywords where the model's `Veil` scope is open
            # (`#harness_try_scope`), so these field names are quoted.
            lines.append(
                f"def {q}.component (th : {self.theory}) : {core}.Component ({self.state}) where\n"
                f"  Local := {self.view(c)}\n  view := {q}.view\n  background := RG.assumptions th\n  initial := {c.initial} th\n"
                f"  step := {q}.steps {self.sorts} th\n"
                f"  environment := fun s t => {self.environment(c)}\n"
                + f"  «assumption» := {q}.imports th\n"
                f"  «invariant» := {q}.invariant th\n  exported := {q}.exported th\n  guarantee := {c.guarantee} th")
        last = len(spec.components) - 1
        cases = "".join(f"    | ⟨{i}, _⟩ => {_q(c.name)}.component th\n" for i, c in enumerate(spec.components[:-1]))
        cases += f"    | ⟨_ + {last}, _⟩ => {_q(spec.components[-1].name)}.component th" if last else \
            f"    | _ => {_q(spec.components[-1].name)}.component th"
        owners = "\n".join(f"    | .{action} .. => {i}"
                           for i, c in enumerate(spec.components) for action in c.actions)
        lines.append(
            f"def {_q('plan')} (th : {self.theory}) : {core}.Decomposition ({_q('system')} {self.sorts} th) where\n"
            f"  count := {len(spec.components)}\n  component\n{cases}\n  owner\n{owners}")
        return "\n".join(lines) + "\n"


def source_files(spec: Spec) -> list[tuple[str, str]]:
    """The agent's sources, in the spec's order, each with its text: relations and proofs, no
    command (`lean_policy.forbidden`; an attached ``@[veil]`` proof is not one of them)."""

    parts, problems = [], []
    for relative in spec.sources:
        text = safe_io.read_text(spec.root, spec.root / relative)
        problems += [*lean_policy.forbidden(text, relative),
                     *lean_policy.no_spec_commands(text, relative,
                                                   why="a component source cannot change a Veil specification")]
        if re.search(r"(?m)^\s*import\b", lean_policy.strip_comments(text)):
            problems.append(f"{relative}: no import: the sources are read inside the model, after its `#gen_spec`")
        parts.append((relative, text.rstrip("\n")))
    if problems:
        raise ValueError("\n".join(problems))
    return parts


def lean_string(text: str) -> str:
    """``text`` as a Lean string literal."""
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t") + '"'


def sources_text(spec: Spec) -> str:
    """The agent's sources, as the commands that load them one declaration at a time (`#rg_source`):
    a declaration that does not check is left out and reported, and affects only what cites it."""
    return "".join(f"#rg_source {lean_string(name)} {lean_string(text)}\n" for name, text in source_files(spec))


def composed(spec: Spec, module: str, model: str, replay: dict[str, dict] | None = None) -> Composed:
    """The composition of ``spec`` into the check of the model ``module`` (its text ``model``);
    ``replay``: the recorded solver configurations of its obligations (`lemma_rows`)."""
    check_model(spec, model)
    generator = Generator(spec, module, sorts_of(model), split_digest(spec, model), replay)
    epilogue = generator.epilogue()
    return Composed(generator.prelude(), sources_text(spec), epilogue, generator.configs)


def package_composition(root: Path, layer: str, module: str, model: Path, invariants: str,
                        table: list[dict] | None = None) -> Composed | None:
    """The composition the check of ``layer`` (its model ``model``, module ``module``, clause file
    text ``invariants``) attaches: that of the package's spec at ``root`` when the spec composes
    into that layer; none otherwise. The clause file must then be the one the spec generates.
    ``table``: the SMT results table whose ``lemma`` rows give the recorded solver configurations
    to replay (the package's own, when None)."""

    from .smt_cache import read

    path = root / FILE
    if not safe_io.is_regular_file(root, path) or not is_spec(path):
        return None
    spec = load(path)
    if spec.layer != layer:
        return None
    problem = clause_file_problem(spec, invariants)
    if problem is not None:
        raise VeilRunnerError(problem)
    try:
        return composed(spec, module, safe_io.read_text(model.parent, model),
                        lemma_rows(read(root) if table is None else table, layer))
    except ValueError as exc:
        raise VeilRunnerError(f"{FILE}: {exc}") from exc


def reports(output: str) -> list[dict[str, Any]]:
    """What the commands of `LIBRARY` printed in a Lean run's output."""
    found = []
    for line in _REPORT.findall(output):
        try:
            found.append(json.loads(line))
        except ValueError:
            continue
    return found


def summary(output: str, configs: dict[str, dict[str, str]] | None = None) -> dict[str, Any]:
    """Per original VC whether it was composed and the SMT lemma axioms it
    depends on, and how each obligation was proved."""

    found = reports(output)
    lemmas = {r["lemma"].removeprefix(RG + "."): {k: v for k, v in r.items() if k not in ("kind", "lemma")}
              for r in found if r["kind"] == "rg_lemma"}
    # A solver-proved obligation's key, and whether its recorded configuration was replayed.
    for name, config in (configs or {}).items():
        if name in lemmas:
            lemmas[name].update(config)
    vcs = [{k: v for k, v in r.items() if k != "kind"} for r in found if r["kind"] == "rg_vc"]
    failed = {r["file"]: r["failed"] for r in found if r["kind"] == "rg_source" and r["failed"]}
    # Each action's composed theorem (`#rg_action`): proved, or why its goals were composed one by one.
    actions = {r["action"]: (True if r.get("composed") else r.get("reason", "")) for r in found
               if r["kind"] == "rg_action"}
    wp_failures = [r for r in found if r["kind"] in ("rg_mono", "rg_and") and r["status"] != "proved"]
    return {"composed": sum(1 for vc in vcs if vc.get("composed")), "vcs": vcs, "lemmas": lemmas,
            "monotonicity": {r["action"]: r["status"] for r in found if r["kind"] == "rg_mono"},
            "actions": actions,
            **({"wp_failures": wp_failures} if wp_failures else {}),
            **({"source_errors": failed} if failed else {})}


# ---- checks before the original check: one obligation at a time, on the built model ---------------


def _obligations(spec: Spec, phase: str, component: str | None, obligation: str | None) -> list[str]:
    """The names (under `RG`) of the obligations a `local` or `connections` check runs."""
    if phase == "local":
        c = spec.component(component)
        if obligation is not None and obligation not in LOCAL:
            raise ValueError(f"select a local obligation: {', '.join(LOCAL)}")
        names: list[str] = []
        for which in LOCAL:
            if obligation not in (None, which):
                continue
            if which in ("own", "guarantee"):
                names.extend(f"{c.name}.{which}.{action}" for action in c.actions)
            elif which == "environment" and c.rely is None:
                names.extend(f"{c.name}.environment.{mover.name}" for mover in spec.components if mover is not c)
            else:
                names.append(f"{c.name}.{which}")
        return names
    names = ([f"cover.{INITIALIZER}"]
             + [f"step.{a.name}.{b.name}" for a in spec.components for b in spec.components if a is not b and b.rely]
             + [f"safety.{clause}" for clause in spec.safety])
    if obligation is None:
        return names
    wanted = obligation.replace(":", ".").replace(">", ".")
    if wanted not in names:
        raise ValueError("select a connection obligation: cover:initializer, "
                         "step:MOVER>OBSERVER, safety:CLAUSE")
    return [wanted]


def run(path: Path, *, phase: str, module: str, model_path: Path, invariants_file: Path | None = None,
        validation_profile: Path | None = None, component: str | None = None, obligation: str | None = None,
        depth: int = 3, seed: int = 7, walks: int = 50, steps: int = 100, tactic: str | None = None,
        timeout: int = 300, walkable: bool = True) -> dict[str, Any]:
    """One phase of `check-decomposition` for the spec at ``path``, against the protected model
    ``model_path`` (its Veil module ``module``) of the layer the spec composes into. ``validate``
    writes the clauses it generates to ``invariants_file``, that layer's clause file. A walk runs
    on ``validation_profile``, the model's finite instance; only a layer that has one is
    ``walkable``. Nothing here establishes anything."""

    if phase not in PHASES:
        raise ValueError(f"unknown decomposition phase: {phase}; one of {', '.join(PHASES)}")
    if type(timeout) is not int or timeout <= 0:
        raise ValueError("timeout must be a positive integer")
    if type(depth) is not int or not 0 <= depth <= 20:
        raise ValueError("BMC depth must be between 0 and 20")
    if (type(seed) is not int or not 0 <= seed < 2**32
            or any(type(n) is not int or not 1 <= n <= 100000 for n in (walks, steps))):
        raise ValueError("walk requires a 32-bit nonnegative seed, 1..100000 walks and 1..100000 steps")
    if phase == "walk" and not walkable:
        raise ValueError("this layer's model has no finite instance to walk")
    if not _NAME.fullmatch(module):
        raise ValueError(f"not a Veil module name: {module}")
    spec = load(path)
    model = safe_io.read_text(model_path.parent, model_path)
    check_model(spec, model)
    generator = Generator(spec, module, sorts_of(model))
    result: dict[str, Any] = {"schema": SCHEMA, "mode": "decompose", "phase": phase, "established": False,
                              "diagnostic_only": True}
    wanted: list[str] = []
    if phase in ("local", "connections"):
        wanted = _obligations(spec, phase, component, obligation)
    single_obligation = len(wanted) == 1
    lemmas = generator.lemmas()
    # A schema-3 selector still names the whole obligation. Run and report every
    # generated child; keep a missing parent visible when the spec omitted its proof.
    wanted = [child for parent in wanted
              for child in ([n for n in lemmas if n == parent or n.startswith(parent + ".")] or [parent])]
    tail = generator.signatures() + "".join(lemmas[name] + "\n" for name in wanted if name in lemmas) + SOLVE + "\n"
    libraries = [LIBRARY]
    before = after = walk = ""
    if phase in ("bmc", "walk"):
        libraries.append("VeilRefinement.RelyGuarantee.Veil")
        # The system of the model, as a declaration of its namespace.
        before = f"#rg_system {module}.{RG}.system : {module}\n"
        tail += generator.plan()
    if phase == "bmc":
        libraries.append("VeilRefinement.RelyGuarantee.SMT")
        c = spec.component(component)
        core = "InVeil.RelyGuarantee."
        unfold = ", ".join([core + "Bounded", core + "LocalReach", f"{_q(c.name)}.component", f"{_q(c.name)}.steps", "nextSimp",
                            *generator._defined(*spec.components), "IsSubStateOf.getFrom", "IsSubStateOf.setIn",
                            "instIsSubStateOfRefl", "State.mk.injEq", "funext_iff"])
        # Split by depth: each depth is its own query, and a failing one says so.
        chosen = tactic or (f"veil_simp +instances only [{unfold}]; intros; "
                            "veil_destruct_goal <;> (veil_intros; veil_destruct; "
                            "veil_simp +instances only [State.mk.injEq, funext_iff] at *; veil_bmc)")
        problems = lean_policy.forbidden(chosen, "query tactic")
        if problems or lean_policy.no_spec_commands(chosen, "query tactic"):
            raise ValueError("invalid query tactic: " + "; ".join(problems))
        after = ("set_option veil.smt.finiteModelFind true in\n"
                 f"open {module} in\n#rg_query {core}Bounded {_q(c.name)}.component depth {depth} by\n"
                 f"  {chosen}\n")
    if phase == "walk":
        from .terms import term_problems

        if validation_profile is None:
            raise ValueError("a walk takes executions of the protected model on its validation instance: "
                             "the inference manifest needs a validation profile")
        terms = lean_policy.model_check_terms(safe_io.read_text(validation_profile.parent, validation_profile))
        if terms is None:
            raise ValueError("the validation profile has no `#model_check { sorts } { theory }`")
        problems = [found for name, term in zip(("sorts", "theory"), terms, strict=True)
                    for found in term_problems(name, term)]
        if problems:
            raise ValueError("the validation instance cannot be walked: " + "; ".join(problems))
        libraries.append("VeilRefinement.RelyGuarantee.Testing")
        names = ", ".join(json.dumps(c.name) for c in spec.components)
        stop = round((time.time() + max(1, timeout - WALK_REPORT_SECONDS)) * 1000)
        walk = (f"#rg_walk {module}.{RG}.plan : {module} {terms[0]} {terms[1]} [{names}] "
                f"(seed := {seed}) (numTraces := {walks}) (maxSteps := {steps}) (deadline := {stop})")
    # A solver-proved obligation is attempted under the limits of the original check's goals.
    limits = (f"set_option veil.smt.rlimit {DEFAULT_SMT_RLIMIT}\n"
              f"set_option veil.smt.timeout {wall_ceiling(DEFAULT_SMT_RLIMIT)}\n")
    # A fresh fence: no source can print what stands for the result of the query.
    fence = Fence.new()
    if walk:
        # Restore the model scope without the symbolic parameters of the proof section.
        after = f"section\n#harness_try_scope\nopen {module}\n{limits}{fence.wrap(walk)}\nend\n"
    elif after:
        after = fence.wrap(after)
    root = repository_root()
    cache = module_cache.directory(root) / "rely-guarantee"
    if not ensure_private_dir(cache):
        raise VeilRunnerError(f"unsafe decomposition cache: {cache}")
    end = time.monotonic() + timeout
    clauses = clause_file(spec)
    try:
        # The model with the spec's clauses, built once for every check of them. It keeps its Veil
        # state and its scope (`proof_attempt`), so that the checks read the sources as the
        # original check does: inside the model, after `#gen_spec`.
        commands = module_cache.compile_cached(COMMANDS.read_text(encoding="utf-8"), root=root, cache=cache,
                                               end=end, native=False)
        built = module_cache.compile_cached(
            module_cache.export_models(f"import VeilHarness\nimport {commands.name}\n" + materialize_model(
                model_path, invariants=clauses, check=PERSIST, guard=True)),
            root=root, cache=cache, end=end, native=False, imports=(commands,))
        header = "".join(f"import {name}\n" for name in (*libraries, built.name))
        checked = module_cache.compile_cached(
            f"{header}{before}section\n#harness_try_scope\nopen {module}\n{limits}"
            f"{generator.prelude()}{sources_text(spec)}{tail}end\n{after}",
            root=root, cache=cache, end=end, imports=(commands, built), native=False)
    except VeilRunnerError as exc:
        return {**result, "status": "error", "error": str(exc)}
    output = checked.output
    # Declarations of the sources that did not check: left out, each with its file and line.
    source_errors = summary(output).get("source_errors")
    if source_errors:
        result["source_errors"] = source_errors
    if phase == "validate":
        if invariants_file is not None:
            existing = (safe_io.read_text(invariants_file.parent, invariants_file)
                        if invariants_file.is_file() else "")
            safe_io.write_text(invariants_file.parent, invariants_file, clause_file(spec, existing))
        failed = {a: s for a, s in summary(output)["monotonicity"].items() if s != "proved"}
        return {**result, "status": "checked", "details": {
            "clauses": [clause.name for c in spec.components for clause in c.clauses],
            **({"no_monotonicity": failed} if failed else {})}}
    if phase in ("local", "connections"):
        found = summary(output)["lemmas"]
        proved = {name: found.get(name, {"status": "missing", "detail": "the spec names no proof of it"})
                  for name in wanted}
        status = "checked" if all(d["status"] == "proved" for d in proved.values()) else "unproved"
        if single_obligation and status != "checked":
            failures = {d["status"] for d in proved.values() if d["status"] != "proved"}
            if "sat" in failures:
                status = "sat"
            elif len(failures) == 1:
                status = failures.pop()
        return {**result, "status": status, "details": proved}
    # A walk or a bounded check: the one result its command printed.
    details: dict[str, Any] = {}
    for line in (fence.window(output) or "").splitlines():
        candidate = line[line.find("{"):] if "{" in line else line
        try:
            value = json.loads(candidate)
        except ValueError:
            continue
        if isinstance(value, dict) and "status" in value:
            details = value
    if not details:
        raise VeilRunnerError("decomposition query produced no authenticated result")
    return {**result, "status": details["status"], "details": details}
