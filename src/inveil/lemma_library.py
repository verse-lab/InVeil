"""A layer's lemma library: facts an agent proves once and its hand proofs use.

A layer of a package may hold lemma modules (its manifest entry's ``lemmas``:
``{"model": [file, …], "clause": [file, …]}``), each a file of declarations
that one `add_lemma` call added, in two layers:

* **model lemmas**, about the model's types, functions and operators: they
  are compiled against the model up to its clause marker (`proof_attempt`'s
  ``M0``), so no clause edit rebuilds them, and they may not name a clause or
  ``Invariants``;
* **clause lemmas**, single-state facts that name clauses: they are compiled
  against the model with its clauses (``M1``), and rebuilt when a clause
  changes.

Both kinds may declare theorems and helpers. Put new definitions, abbreviations,
structures and inductives in ``namespace InVeilLemma.<module name>``. The checker
compiles each module against its layer and audits every declaration against the
standard axioms. Attributes, instances and elaboration-changing commands are
refused (`problems`).

A module uses another when it names one of its declarations (`Library.deps`),
any other of the library, a model lemma only model lemmas; the library keeps
an order in which each module comes after the ones it uses (`Library.ordered`),
and refuses modules that would use each other.
Hand-proof attempts (`try_proof`) import every module of the library. The full
check splices the library into the model's text (`splice_text`): the model
lemmas before the clauses, the clause lemmas after ``#gen_spec``, each module
in a ``section`` of its own, audited with the attached proofs. A hand proof's
``proof`` row records the modules it names, with their dependencies, by
digest (`Library.used_by`, `smt_cache.ProofKey`): editing a module makes only
those proofs be checked again.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

from .lean_policy import CODE, forbidden, lex, no_spec_commands, refinement_only
from .proof_workspace import WORKSPACE_DIR

MODEL = "model"
CLAUSE = "clause"
#: The layers of a library, in the order their modules are elaborated.
KINDS = (MODEL, CLAUSE)
#: Where the checker keeps a layer's lemma modules, below the package.
LEMMA_DIR = Path(WORKSPACE_DIR) / "lemmas"
#: The Mathlib modules imported by invariant checks, chain step files, and chain certificates,
#: so that their lemma modules, hand proofs, and step attachments can use the same facts.
#:
#: Keep `Mathlib.Util.TermReduce`: it defines `delta%`, which Veil spelled so until it renamed its own
#: to `veil_delta%`. Goal statements printed before that rename, and so hand proofs recorded then,
#: say `delta%`; without this module they no longer parse and their goals fall back to the solver.
#: `tests/e2e/test_lemma_library.py` adds a lemma written with `delta%`.
#: The Nat and Int interval modules provide `Finset.Ico`/`Icc`, their cardinalities, and the
#: transitive `Finset.Card` lemmas used in quorum arguments. `LeastGreatest` supplies bounded
#: integer extrema such as `Int.exists_greatest_of_bdd`.
MATHLIB_IMPORTS = ("Mathlib.Util.TermReduce",
                   "Mathlib.Logic.Function.Basic", "Mathlib.Order.Lattice", "Mathlib.Order.MinMax",
                   "Mathlib.Data.Set.Basic", "Mathlib.Data.Option.Basic", "Mathlib.Data.Prod.Basic",
                   "Mathlib.Data.Nat.Basic", "Mathlib.Algebra.Order.Group.Int", "Mathlib.Data.List.Basic",
                   "Mathlib.Data.List.Nodup", "Mathlib.Data.Finset.Basic",
                   "Mathlib.Order.Interval.Finset.Nat", "Mathlib.Data.Int.Interval", "Mathlib.Order.Int.LeastGreatest")
#: A module's name: its file's stem.
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,63}")
#: The commands a lemma module may hold at top level.
COMMANDS = ("theorem", "lemma", "def", "abbrev", "noncomputable", "protected", "open", "section", "end",
            "variable", "set_option", "omit", "include", "universe", "example", "mutual",
            "namespace", "structure", "inductive")
#: Words that would change how the model, or another proof, elaborates: no lemma holds one.
_CHANGES = re.compile(r"(?<![\w.'!?])(attribute|local|scoped|instance|priority|default_instance|private|"
                      r"deriving|partial|meta)(?![\w'!?])|@\[")
#: What a model lemma may not hold besides (`problems`); a clause lemma may, under the rules there.
_MODEL_ONLY = re.compile(r"(?<![\w.'!?])(import|veil_temporal_lemma|veil_temporal_def|"
                         r"prove_veil_temporal_lemma)(?![\w'!?])")
#: The extra top-level commands of a clause lemma (`problems`).
CLAUSE_COMMANDS = ("import", "veil_temporal_lemma", "veil_temporal_def",
                   "prove_veil_temporal_lemma")
_IMPORT = re.compile(r"^[ \t]*import[ \t]+(\S+)[ \t]*$", re.MULTILINE)
_BARE_NAME_PART = re.compile(r"[^\W\d][\w'!?]*")
_ESCAPED_NAME_PART = r"«[^«»\s]+»"
_NAME_PART = re.compile(rf"{_ESCAPED_NAME_PART}|{_BARE_NAME_PART.pattern}")
_NAME = re.compile(rf"(?:{_NAME_PART.pattern})(?:\.(?:{_NAME_PART.pattern}))*")
_DECLARED = re.compile(r"(?<![\w.'!?])(theorem|lemma|def|abbrev|structure|inductive|veil_temporal_lemma|veil_temporal_def|"
                       r"prove_veil_temporal_lemma)"
                       rf"\s+({_NAME.pattern})")
_TEMPORAL_TOKENS = re.compile(r"^[ \t]*(?:" + "|".join((*COMMANDS, *CLAUSE_COMMANDS)) +
                              rf")\b|{_ESCAPED_NAME_PART}|:=|[(){{}}⦃⦄\[\]⟨⟩⌜⌝⌞⌟]", re.M)
HELPER_NAMESPACE = "InVeilLemma"
_RESERVED_NAME = re.compile(r"(?<![\w'!?])InVeilLemma(?![\w'!?])")
_SCOPE_OR_DEF = re.compile(
    r"(?<![\w.'!?«])(?P<command>namespace|section|mutual|end|theorem|lemma|def|abbrev|structure|inductive|"
    r"opaque|class|coinductive)"
    r"(?![\w'!?.»])")
_HELPERS = frozenset(("def", "abbrev", "structure", "inductive"))
_OPTION_IN = re.compile(r"(?<![\w.'!?])in\s*\Z")
_AXIOM = re.compile(r"(?<![\w.'!?])(axiom)(?![\w'!?])")
_WHY = "a lemma states facts about the model; it does not change it"


def problems(text: str, source: str, kind: str | None = None, *, module_name: str | None = None,
             replay: bool = False) -> list[str]:
    """Screen a lemma module before Lean runs. New helpers need the module's reserved namespace.
    Replay also supports clause definitions and Prop structures stored under the previous policy.
    The Lean audit checks the axioms of every declaration separately."""

    allowed = COMMANDS if kind == MODEL else COMMANDS + CLAUSE_COMMANDS
    found = [*forbidden(text, source, display_options="section", trace_state=True),
             *no_spec_commands(text, source, why=_WHY),
             *refinement_only(text, source, allowed=allowed, where="in a lemma module")]
    code = lex(text).code

    def at(offset: int) -> str:
        line = code.count("\n", 0, offset) + 1
        return f"{source}:{line}"

    for match in _CHANGES.finditer(code):
        found.append(f"`{match.group()}` not allowed ({at(match.start())}): {_WHY}")
    if kind == MODEL:
        for match in _MODEL_ONLY.finditer(code):
            found.append(f"`{match.group()}` not allowed in a model lemma ({at(match.start())}): it is "
                         "spliced into the model; make it a clause lemma")
    else:
        for match in _IMPORT.finditer(code):
            target = match.group(1)
            if target not in MATHLIB_IMPORTS and not NAME.fullmatch(target):
                found.append(f"`import {target}` not allowed ({at(match.start())}): import another module of "
                             "the library (by its name) or one of the Mathlib modules every check imports")
    for match in _AXIOM.finditer(code):
        found.append(f"`axiom` not allowed ({at(match.start())}): a lemma is proved, never assumed")
    return [*found, *_helper_problems(_name_code(text), source, kind, module_name, replay)]


def _helper_problems(code: str, source: str, kind: str | None, module_name: str | None,
                     replay: bool) -> list[str]:
    """Track Lean scope headers so the definitions are inside their module's namespace
    and a module cannot close the section that isolates its options and opens."""
    found = []
    scopes: list[tuple[str, str]] = []
    expected = f"{HELPER_NAMESPACE}.{module_name or '<module name>'}"
    for match in _SCOPE_OR_DEF.finditer(code):
        command = match["command"]
        line = code.count("\n", 0, match.start()) + 1
        if command in ("namespace", "section", "mutual", "end"):
            tail = code[match.end():].split("\n", 1)[0].strip()
            before = code[:match.start()]
            modifier = before.rsplit("\n", 1)[-1].strip()
            if ((tail and (command == "mutual" or not _NAME.fullmatch(tail)))
                    or (not tail and command == "namespace")
                    or (modifier and (command != "section" or modifier != "noncomputable"))
                    or _OPTION_IN.search(before)):
                found.append(f"`{command}` not allowed ({source}:{line}): put the scope command on its own line")
                continue
            names = _name_parts(tail) if tail else [""]
            if command == "end":
                if [name for _, name in scopes[-len(names):]] == names:
                    del scopes[-len(names):]
                else:
                    found.append(f"`end {tail}` has no matching scope in the module ({source}:{line})")
                continue
            if command == "namespace":
                parent = [name for scope, name in scopes if scope == "namespace"]
                opened = [*parent, *names]
                reserved = opened[0] == HELPER_NAMESPACE
                if (reserved and (len(opened) < 2 or not NAME.fullmatch(opened[1])
                                  or module_name is not None and opened[1] != module_name)) or (
                        not reserved and kind == MODEL):
                    found.append(f"`namespace {tail}` not allowed ({source}:{line}): use `namespace {expected}`")
            # A `mutual` block is closed by a bare `end`; it opens no namespace.
            scopes.extend((command, name) for name in names)
            continue

        namespace = [name for scope, name in scopes if scope == "namespace"]
        declaration = _NAME.match(code[match.end():].lstrip())
        name = _name_parts(declaration.group()) if declaration else []
        own_namespace = (len(namespace) >= 2 and namespace[0] == HELPER_NAMESPACE
                         and (module_name is None or namespace[1] == module_name))
        if command in ("theorem", "lemma"):
            if name and ((own_namespace and name[0] == "_root_") or HELPER_NAMESPACE in name):
                found.append(f"`{declaration.group() if declaration else command}` not allowed ({source}:{line}): "
                             f"declare the theorem inside `namespace {expected}`")
            continue
        if command not in _HELPERS:
            found.append(f"`{command}` not allowed ({source}:{line}): use a theorem or a plain helper definition")
            continue
        if own_namespace and name and name[0] != "_root_":
            continue
        if replay and kind != MODEL and not own_namespace and HELPER_NAMESPACE not in name:
            if command in ("def", "abbrev"):
                continue
            if command == "structure":
                head, *rest = re.split(r"\bwhere\b", code[match.end():], maxsplit=1)
                if rest and re.search(r":\s*Prop\s*$", head):
                    continue
        found.append(f"`{command}` not allowed ({source}:{line}): put the helper in "
                     f"`namespace {expected}` and close it with `end {expected}`")
    if scopes:
        scope, header = scopes[-1]
        found.append(f"`{f'{scope} {header}'.strip()}` is not closed in the module ({source})")
    return found


def reserved_name(text: str) -> bool:
    """Whether model or clause source uses the reserved helper namespace."""
    return _RESERVED_NAME.search(lex(text).code) is not None


def imports(text: str) -> tuple[str, ...]:
    """The modules ``text`` imports."""

    return tuple(_IMPORT.findall(lex(text).code))


def _name_code(text: str) -> str:
    """Keep escaped name delimiters in the code used for dependency extraction."""

    source = lex(text)
    if "«" not in text:
        return source.code
    return "".join(char if kind == CODE and char in "«»" else code
                   for char, code, kind in zip(text, source.code, source.classes, strict=True))


def _has_temporal_proof(code: str, start: int) -> bool:
    """Whether the statement ends in `:=` before the next command. Skip binder defaults and
    assignments in state or action atoms. Literals and comments were already blanked by `lex`."""

    depth = 0
    for token in _TEMPORAL_TOKENS.finditer(code, start):
        value = token.group()
        if value.startswith("«"):
            continue
        if value in "({⦃[⟨⌜⌞":
            depth += 1
        elif value in ")}⦄]⟩⌝⌟":
            depth -= 1
        elif depth == 0:
            return value == ":="
    return False


def declared(text: str) -> tuple[str, ...]:
    """The names the module supplies. A temporal statement defines its proof obligation;
    the proof (inline or separate) defines the theorem under its original name."""

    code = _name_code(text)
    names = []
    for match in _DECLARED.finditer(code):
        kind, name = match.groups()
        if kind == "veil_temporal_lemma":
            names.append(name + ".ProofObligation")
            if not _has_temporal_proof(code, match.end()):
                continue
        names.append(name)
    return tuple(dict.fromkeys(names))


def _name_parts(name: str) -> list[str]:
    # `«plain»` and `plain` refer to the same component. Keep quotes around
    # components with punctuation so a dot inside a name stays distinct.
    return [part[1:-1] if part.startswith("«") and _BARE_NAME_PART.fullmatch(part[1:-1]) else part
            for part in _NAME_PART.findall(name)]


def _short(name: str) -> str:
    parts = _name_parts(name)
    return ".".join(parts[-2:]) if parts[-1] == "ProofObligation" else parts[-1]


def named(text: str) -> set[str]:
    """Name components that may refer to another module, including a split proof's obligation."""

    words: set[str] = set()

    def reference(match: re.Match[str]) -> str:
        kind, name = match.groups()
        if kind == "veil_temporal_lemma":
            return ""
        if kind == "prove_veil_temporal_lemma":
            words.add(_short(name + ".ProofObligation"))
            return ""
        return match.group()

    code = _DECLARED.sub(reference, _name_code(text))
    for name in _NAME.findall(code):
        parts = _name_parts(name)
        if len(parts) > 1 and parts[-1] == "ProofObligation":
            # Keep the bare declaration name for ordinary obligations declared inside a namespace.
            words.add(".".join(parts[-2:]))
            words.update(parts[:-2])
            words.add("ProofObligation")
        else:
            words.update(parts)
    return words


@dataclass(frozen=True)
class LemmaModule:
    """One lemma module: its name (the file's stem), its layer (`KINDS`), its file below the package
    and its text."""

    name: str
    kind: str
    file: str
    text: str

    @property
    def sha(self) -> str:
        return hashlib.sha256(self.text.encode("utf-8")).hexdigest()

    @property
    def declarations(self) -> tuple[str, ...]:
        return declared(self.text)

    @property
    def short_names(self) -> frozenset[str]:
        return frozenset(_short(name) for name in self.declarations)


def lemma_file(layer: str, name: str) -> str:
    """Where the checker keeps the module ``name`` of ``layer``, relative to the package."""

    return str(LEMMA_DIR / layer / f"{name}.lean")


@dataclass(frozen=True)
class Library:
    """A layer's lemma modules: the model lemmas, then the clause lemmas, each in manifest order."""

    modules: tuple[LemmaModule, ...] = ()

    def __bool__(self) -> bool:
        return bool(self.modules)

    def get(self, name: str) -> LemmaModule | None:
        return next((module for module in self.modules if module.name == name), None)

    def of_kind(self, kind: str) -> tuple[LemmaModule, ...]:
        return tuple(module for module in self.modules if module.kind == kind)

    def _usable(self, module: LemmaModule) -> tuple[LemmaModule, ...]:
        """The modules ``module`` may use: every other one, a model lemma's of its own layer only."""

        return tuple(m for m in self.modules if m.name != module.name and (module.kind == CLAUSE or m.kind == MODEL))

    def deps(self, module: LemmaModule) -> tuple[LemmaModule, ...]:
        """The modules ``module`` names a declaration of, among those it may use."""

        words = named(module.text)
        imported = set(imports(module.text))
        return tuple(m for m in self._usable(module) if m.short_names & words or m.name in imported)

    def ordered(self) -> Library | None:
        """The library in an order each module comes after the ones it uses, the model lemmas first, the
        order it has kept where it allows; None when modules use each other (`cycle`)."""

        placed: list[LemmaModule] = []
        done: set[str] = set()
        for kind in KINDS:
            left = list(self.of_kind(kind))
            while left:
                ready = next((m for m in left if all(d.name in done for d in self.deps(m))), None)
                if ready is None:
                    return None
                placed.append(ready)
                done.add(ready.name)
                left.remove(ready)
        return Library(tuple(placed))

    def cycle(self) -> tuple[str, ...]:
        """The modules that use each other, directly or not (none when the library has an order)."""

        return tuple(m.name for m in self.modules if m in self.closure(self.deps(m)))

    def closure(self, start: Iterable[LemmaModule]) -> tuple[LemmaModule, ...]:
        """``start`` with every module they depend on, in library order."""

        found: set[str] = set()
        todo = list(start)
        while todo:
            module = todo.pop()
            if module.name in found:
                continue
            found.add(module.name)
            todo.extend(self.deps(module))
        return tuple(m for m in self.modules if m.name in found)

    def used_by(self, text: str) -> tuple[LemmaModule, ...]:
        """The modules a proof ``text`` names a declaration of, with their dependencies."""

        words = named(text)
        return self.closure(m for m in self.modules if m.short_names & words)

    def dependents(self, module: LemmaModule) -> tuple[LemmaModule, ...]:
        """The modules that depend on ``module``, directly or not, in library order."""

        out: list[LemmaModule] = []
        for other in self.modules:
            if other.name != module.name and module.name in {m.name for m in self.closure([other])}:
                out.append(other)
        return tuple(out)

    def with_module(self, module: LemmaModule) -> Library:
        """The library with ``module``: in place of the module of its name, else last of its layer; then
        ordered so that each module comes after the ones it uses (`ordered`), when it can be."""

        if self.get(module.name) is not None:
            updated = Library(tuple(module if m.name == module.name else m for m in self.modules))
        else:
            models, clauses = self.of_kind(MODEL), self.of_kind(CLAUSE)
            updated = Library((*models, module, *clauses) if module.kind == MODEL else (*models, *clauses, module))
        return updated.ordered() or updated

    def without(self, name: str) -> Library:
        return Library(tuple(m for m in self.modules if m.name != name))

    def admit(self, module: LemmaModule) -> list[str]:
        """Why ``module`` may not join the library (in its place, when it replaces a module of its name)."""

        found = problems(module.text, module.file, module.kind, module_name=module.name)
        names = module.declarations
        if not names:
            found.append("a lemma module declares at least one theorem")
        others = [m for m in self.modules if m.name != module.name]
        taken = {_short(name) for m in others for name in m.declarations}
        clash = sorted({_short(name) for name in names} & taken)
        if clash:
            found.append("declared already by another lemma module: " + ", ".join(clash))
        updated = self.with_module(module)
        words = named(module.text)
        usable = {m.name for m in updated._usable(module)}
        for other in others:
            if other.name not in usable and other.short_names & words:
                found.append(f"it names {', '.join(sorted(other.short_names & words))} of `{other.name}`: "
                             "a model lemma may not use a clause lemma")
        if updated.ordered() is None:
            found.append("lemma modules would use each other: " + ", ".join(updated.cycle()))
        return found

    def to_manifest(self) -> dict[str, list[str]]:
        return {kind: [m.file for m in self.of_kind(kind)] for kind in KINDS if self.of_kind(kind)}

    def shas(self) -> dict[str, str]:
        return {m.name: m.sha for m in self.modules}


def manifest_files(entry: Mapping) -> list[tuple[str, str]]:
    """A layer entry's lemma files as (kind, file), model lemmas first. Raises ValueError on a malformed entry."""

    lemmas = entry.get("lemmas") or {}
    if not isinstance(lemmas, dict) or set(lemmas) - set(KINDS):
        raise ValueError(f"lemmas must be an object with {' and '.join(KINDS)} file lists")
    found: list[tuple[str, str]] = []
    for kind in KINDS:
        files = lemmas.get(kind) or []
        if not isinstance(files, list) or not all(isinstance(f, str) and f.endswith(".lean") for f in files):
            raise ValueError(f"lemmas.{kind} must be an array of Lean files")
        found.extend((kind, f) for f in files)
    names = [Path(f).stem for _, f in found]
    if len(set(names)) != len(names) or not all(NAME.fullmatch(name) for name in names):
        raise ValueError("lemma module files must have distinct names of letters, digits and _")
    return found


def from_files(entry: Mapping, read: Mapping[str, bytes | None] | None = None, *,
               root: Path | None = None) -> Library:
    """The library a layer entry declares: its files' texts from ``read`` (captured inputs, by
    relative path) or below ``root``. A file that cannot be read is left out."""

    modules = []
    for kind, file in manifest_files(entry):
        key = str(Path(file))
        if read is not None:
            raw = read.get(key)
            if raw is None:
                continue
            text = raw.decode("utf-8", "replace")
        else:
            assert root is not None
            path = root / key
            if not path.is_file():
                continue
            text = path.read_text(encoding="utf-8")
        modules.append(LemmaModule(Path(file).stem, kind, key, text))
    return Library(tuple(modules))


def from_captured(captured: Mapping[str, bytes | None], layer: str) -> Library:
    """The library of ``layer`` among captured inputs (`checker_server.inputs`)."""

    from .layers import layer_section

    try:
        data = json.loads(captured.get("inference.json") or b"{}")
        return from_files(layer_section(data, layer), captured)
    except (ValueError, KeyError, TypeError):
        return Library()


def splice_text(modules: Iterable[LemmaModule]) -> str:
    """``modules`` as the full check splices them: each in a ``section`` of its own, so that what it
    opens does not reach past it."""

    from .inductive import InputRefused

    sections = []
    for module in modules:
        if found := problems(module.text, module.file, module.kind, module_name=module.name, replay=True):
            raise InputRefused("refused lemma module: " + "; ".join(found))
        # Library dependencies are spliced above it. The check already imports the shared Mathlib modules.
        body = _IMPORT.sub('', module.text).strip()
        sections.append(f"-- lemma module {module.name}\nsection\n{body}\nend\n")
    return "\n".join(sections)


#: The empty library.
EMPTY = Library()
