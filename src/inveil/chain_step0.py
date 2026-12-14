"""Model-local type handling and the legacy enum-renaming step used by older chains.

The legacy step takes
version 0's `enum` sorts (Veil's `enum Name = {A, B, …}`, a class with constants) and its
`@[veil_decl] inductive`s, declares each as an inductive in `<Base>Shared` (namespace of that
name), and makes version 0′: version 0 importing and opening it, with the declarations removed.
The step maps enum results by the position of each constructor in the two lists, and enum arguments
through the inverse (`step0_inv_<E>`): `fun k e => th.f k (step0_inv_E e)`.

New chains reuse supported concrete declarations directly from V0 and preserve Veil enum sorts.
The source transforms recognize declaration forms lexically, like `port_map.signatures`.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass, field

from .chain import split_prelude
from .lean_policy import strip_comments
from .port_map import signatures

_ENUM = re.compile(r"^[ \t]*enum[ \t]+([A-Za-z_][\w']*)[ \t]*=[ \t]*\{([^}]*)\}[ \t]*\n?", re.MULTILINE)
_INDUCTIVE = re.compile(r"^[ \t]*@\[veil_decl\][ \t]*inductive[ \t]+([A-Za-z_][\w']*)[ \t]*\n((?:[ \t]*\|[^\n]*\n)+)"
                        r"((?:[ \t]*deriving instance[^\n]*\n)*)", re.MULTILINE)
#: A doc comment right above a declaration: removed with it (left alone, it would document the next one,
#: and Lean refuses a doc comment before `type`).
_DOC = r"(?:^[ \t]*/--(?:(?!-/)[\s\S])*-/[ \t]*\n)?"
_ENUM_WITH_DOC = re.compile(_DOC + _ENUM.pattern, re.MULTILINE)
_INDUCTIVE_WITH_DOC = re.compile(_DOC + _INDUCTIVE.pattern, re.MULTILINE)
_STRUCTURE = re.compile(r"^[ \t]*@\[veil_decl\][ \t]*\n?[ \t]*structure[ \t]+([A-Za-z_][\w']*)[ \t]+where[ \t]*\n"
                        r"((?:[ \t]+[^\n]*\n|[ \t]*\n(?=[ \t]+\S))*)", re.MULTILINE)
_STRUCTURE_WITH_DOC = re.compile(_DOC + _STRUCTURE.pattern, re.MULTILINE)
_LOCAL_INDUCTIVE = re.compile(
    _DOC + r"^[ \t]*@\[veil_decl\][ \t]*\n?[ \t]*inductive[ \t]+([A-Za-z_][\w']*)"
    r"(?:[ \t]+\([^()\n]*\))*[ \t]*(?:where[ \t]*)?\n"
    r"(?:[ \t]*\|[^\n]*\n)+(?:[ \t]*deriving instance[^\n]*\n)*", re.MULTILINE,
)
_FIELD_LINE = re.compile(r"^[ \t]+([A-Za-z_][\w']*)[ \t]*:[ \t]*([^:=\n]+?)[ \t]*(?::=.*)?$", re.MULTILINE)
_VEIL_MODULE = re.compile(r"^(veil module (\S+)[ \t]*\n)", re.MULTILINE)


def reuse_declared_types(original: str, text: str, module: str) -> str:
    """Use V0's declaration for unchanged, module-local Veil inductives and structures."""
    _, original = split_prelude(original)
    header, body = split_prelude(text)
    patterns = (_LOCAL_INDUCTIVE, _STRUCTURE_WITH_DOC)

    def declarations(source: str) -> dict[str, re.Match[str]]:
        code = strip_comments(source)
        return {m[1]: m for pattern in patterns for m in pattern.finditer(source)
                if code[m.start(1):m.end(1)] == m[1]
                and not re.match(r'\s*deriving\b', code[m.end():])}

    def declaration_text(match: re.Match[str]) -> str:
        attr = match[0].rfind('@[veil_decl]', 0, match.start(1) - match.start())
        return match[0][attr:].rstrip()

    existing = declarations(original)
    shared = set()
    for name, current in sorted(declarations(body).items(), key=lambda item: item[1].start(), reverse=True):
        if (previous := existing.get(name)) is None:
            continue
        declaration = declaration_text(current)
        if declaration_text(previous) != declaration:
            continue
        if current.re is _LOCAL_INDUCTIVE:
            members = re.findall(r"^[ \t]*\|[ \t]*([A-Za-z_][\w']*)", strip_comments(declaration), re.MULTILINE)
        else:
            members = ['mk', *(m[1] for m in _FIELD_LINE.finditer(strip_comments(declaration)))]
        if not members:
            continue
        aliases = (f'export {module} ({name})\nnamespace {name}\n'
                   f'export {module}.{name} ({" ".join(members)})\nend {name}\n')
        body = body[:current.start()] + aliases + body[current.end():]
        shared.add(name)
    if not shared:
        return text

    def qualify(match: re.Match[str]) -> str:
        command = match[0]
        code = strip_comments(command)
        for ty in reversed(list(re.finditer(r"(?<![.\w'])([A-Za-z_][\w']*)(?![.\w'])", code))):
            if ty[1] in shared and not code[ty.end():].lstrip().startswith(':='):
                command = command[:ty.start(1)] + f'{module}.' + command[ty.start(1):]
        return command

    # The compose command reads the instantiation outside this module's `open` directives.
    body = _PROOF_INSTANTIATION.sub(qualify, body)
    return f'import {module}\n' + header + body


@dataclass(frozen=True)
class Enum:
    name: str
    constants: tuple[str, ...]
    #: `enum`: a Veil enum sort (a class `<Name>_EnumClass` with constants); `inductive`: declared
    #: as an inductive in the module.
    kind: str


@dataclass(frozen=True)
class SequenceInstance:
    name: str
    element: Enum | Struct
    carrier: str
    on_list: bool

    @property
    def default(self) -> str:
        return f"step0Default_{self.element.name}"

    @property
    def default_declaration(self) -> str:
        return f"instantiate {self.default} : TLA.ListSeqDefault {self.element.name}"


@dataclass
class Plan:
    enums: list[Enum]
    shared: str
    #: The model's text with its enum declarations removed and the shared module imported and opened.
    model: str
    #: The step file's helper definitions (the maps), before the step's command.
    helpers: str
    #: The map's overrides by part (`state`, `theory`), as `Store.step` takes them.
    overrides: dict[str, dict[str, str]] = field(default_factory=dict)
    #: The `@[veil_decl] structure`s moved with the enums (after them, in their order).
    structs: list[Struct] = field(default_factory=list)
    sequences: list[SequenceInstance] = field(default_factory=list)


@dataclass(frozen=True)
class Struct:
    """A `@[veil_decl] structure` of version 0: its fields (name, type as written) and its declaration."""
    name: str
    fields: tuple[tuple[str, str], ...]
    text: str


class Unsupported(ValueError):
    """Step 0 cannot be made for this model (the reason is said to the operator, not the agent)."""


def enums(text: str) -> list[Enum]:
    """The enum sorts and enum-like inductives version 0 declares, in order."""
    found: list[tuple[int, Enum]] = []
    for m in _ENUM.finditer(text):
        constants = tuple(c.strip() for c in m.group(2).split(",") if c.strip())
        found.append((m.start(), Enum(m.group(1), constants, "enum")))
    for m in _INDUCTIVE.finditer(text):
        constants = tuple(line.strip().lstrip("|").split()[0] for line in m.group(2).splitlines() if line.strip())
        if all(re.fullmatch(r"[A-Za-z_][\w']*", c) for c in constants):
            found.append((m.start(), Enum(m.group(1), constants, "inductive")))
    return [e for _, e in sorted(found, key=lambda pair: pair[0])]


def enum_sorts(text: str) -> dict[str, tuple[str, ...]]:
    """The enum declarations in a model body, by name and in constructor order."""
    _, body = split_prelude(text)
    return {e.name: e.constants for e in enums(strip_comments(body)) if e.kind == 'enum'}


def structures(text: str, found: Sequence[Enum]) -> list[Struct]:
    """Version 0's `@[veil_decl] structure`s, in order: two versions share them as they share the
    enums. A field may be of a moved enum or structure (converted field by field) or of any type that
    reads neither a sort of the model nor a moved type inside another type; else `Unsupported`."""
    out: list[Struct] = []
    sorts = set(signatures(text).sorts)
    moved = {e.name for e in found}
    for m in _STRUCTURE.finditer(text):
        name = m.group(1)
        fields = tuple((f.group(1), " ".join(f.group(2).split())) for f in _FIELD_LINE.finditer(m.group(2)))
        for fname, ty in fields:
            words = set(_WORD.findall(ty))
            if bad := sorted(words & sorts):
                raise Unsupported(f"structure {name}'s field {fname} is over the sort {bad[0]}: not supported yet")
            if ty not in moved and words & moved:
                raise Unsupported(f"structure {name}'s field {fname} has the shared type {sorted(words & moved)[0]} "
                                  f"inside `{ty}`: not supported yet")
        out.append(Struct(name, fields, m.group(0).strip("\n") + "\n"))
        moved.add(name)
    return out


def shared_module(name: str, found: list[Enum], structs: Sequence[Struct] = (),
                  sequences: Sequence[SequenceInstance] = ()) -> str:
    """The module that declares the enums as inductives, each with Veil's `Enumeration` and an
    `Inhabited` instance, then the structures (which may read them), as declared."""
    blocks = []
    for e in found:
        ctors = "\n".join(f"| {c}" for c in e.constants)
        blocks.append(f"@[veil_decl] inductive {e.name}\n{ctors}\nderiving instance Veil.Enumeration for {e.name}\n"
                      f"deriving instance Inhabited for {e.name}\n")
    blocks += [st.text for st in structs]
    # @[veil_decl] supplies Inhabited for moved structures. The link passes the mapped source
    # default as a local ListSeqDefault, overriding the shared module’s standalone default.
    list_elements = list(dict.fromkeys(s.element.name for s in sequences if s.on_list))
    for element in list_elements:
        blocks.append(f"instance : TLA.ListSeqDefault {element} := ⟨default⟩\n"
                      f"instance (priority := high) [d : TLA.ListSeqDefault {element}] :\n"
                      f"    TLA.TSeq {element} (List {element}) := @TLA.listSeq {element} ⟨d.value⟩\n")
    imports = "import VeilRefinement.Frontend\n"
    if list_elements:
        imports += "import VeilRefinement.TLA.Sequences\n"
    return (f"{imports}\n/-! The enums the chain's versions share (step 0). -/\n"
            f"namespace {name}\n\n" + "\n".join(blocks) + f"\nend {name}\n")


def rewrite_model(text: str, shared: str, found: list[Enum], structs: Sequence[Struct] = (),
                  sequences: Sequence[SequenceInstance] = ()) -> str:
    """The model body with its enum and structure declarations moved to `shared`, imported and opened."""
    names = {e.name for e in found}
    out = _ENUM_WITH_DOC.sub(lambda m: "" if m.group(1) in names else m.group(0), text)
    out = _INDUCTIVE_WITH_DOC.sub(lambda m: "" if m.group(1) in names else m.group(0), out)
    snames = {st.name for st in structs}
    out = _STRUCTURE_WITH_DOC.sub(lambda m: "" if m.group(1) in snames else m.group(0), out)
    defaults = {s.element.name: s.default_declaration for s in sequences if s.on_list}

    def default_before_instance(match: re.Match[str]) -> str:
        element = match['element']
        default = defaults.pop(element, None)
        if default is None:
            return match[0]
        return f"{default}\n{match[0]}"

    if defaults:
        out = _TSEQ.sub(default_before_instance, out)
        out = qualify_sequence_instantiations(out, shared, sequences)
    module = _VEIL_MODULE.search(out)
    if module is None:
        raise Unsupported("the model has no `veil module` line")
    opens = f"open {shared}\n" + "".join(f"open {shared}.{e.name}\n" for e in found)
    return f"import {shared}\n" + out[:module.end()] + opens + out[module.end():]


def _arrow(ty: str) -> list[str]:
    """The parts of an arrow type `A → B → C` (no nesting read)."""
    return [part.strip() for part in ty.split("→")]


def map_name(e: Enum | Struct) -> str:
    return f"step0_{e.name}"


def inv_name(e: Enum | Struct) -> str:
    return f"step0_inv_{e.name}"


def _struct_maps(st: Struct, module: str, shared: str, moved: dict[str, Enum | Struct]) -> str:
    """A structure's map and inverse, field by field through the moved types' maps, and their lemmas
    (`chain_step0`, the `rename_enums` closer's): the map of a constructor (`{ m with f := … }` too) as
    the constructor of the fields' maps, a field of the map as the field's map, the map of an `if`, both
    round trips, and the map's injectivity. Not unfolded: a value read as is on one side (a field not
    updated) then meets the other side's map of it."""
    f, g = map_name(st), inv_name(st)
    src, dst = f"{module}.{st.name}", f"{shared}.{st.name}"

    def conv(fn, value: str, ty: str) -> str:
        return f"{fn(moved[ty])} {value}" if ty in moved else value

    def literal(fn, value) -> str:
        return "{ " + ", ".join(f"{n} := {conv(fn, value(n), ty)}" for n, ty in st.fields) + " }"

    binders = " ".join(f"({n} : {(module + '.' + ty) if ty in moved else ty})" for n, ty in st.fields)
    shared_binders = " ".join(f"({n} : {(shared + '.' + ty) if ty in moved else ty})" for n, ty in st.fields)
    plain = "{ " + ", ".join(f"{n} := {n}" for n, _ in st.fields) + " }"

    def round_trip(ty: str, params: str, record: str, first, second) -> str:
        if not st.fields:
            return "rfl"
        constructor = f"(fun {params} => ({plain} : {ty}))"
        proof = f"(rfl : {constructor} = {constructor})"
        for name, field_type in st.fields:
            if field_type in moved:
                field = moved[field_type]
                equality = f"({first(field)}_{second(field)} {record}.{name})"
            else:
                equality = f"(rfl : {record}.{name} = {record}.{name})"
            proof = f"(congr {proof} {equality})"
        return proof

    out = [
        f"def {f} (m : {src}) : {dst} :=\n  {literal(map_name, lambda n: f'm.{n}')}",
        f"def {g} (m : {dst}) : {src} :=\n  {literal(inv_name, lambda n: f'm.{n}')}",
        f"@[chain_step0] theorem {f}_mk {binders} :\n    {f} ({plain} : {src}) = {literal(map_name, lambda n: n)} := rfl",
        f"@[chain_step0] theorem {g}_mk {shared_binders} :\n    {g} ({plain} : {dst}) = {literal(inv_name, lambda n: n)} := rfl",
    ]
    for n, ty in st.fields:
        out.append(f"@[chain_step0] theorem {f}_{n} (m : {src}) : ({f} m).{n} = {conv(map_name, f'm.{n}', ty)} := rfl")
        out.append(f"@[chain_step0] theorem {g}_{n} (m : {dst}) : ({g} m).{n} = {conv(inv_name, f'm.{n}', ty)} := rfl")
    out.append(f"@[chain_step0] theorem {f}_{g} (b : {dst}) : {f} ({g} b) = b :=\n"
               f"  {round_trip(dst, shared_binders, 'b', map_name, inv_name)}")
    out.append(f"@[chain_step0] theorem {g}_{f} (a : {src}) : {g} ({f} a) = a :=\n"
               f"  {round_trip(src, binders, 'a', inv_name, map_name)}")
    out.append(f"@[chain_step0] theorem {f}_inj (a b : {src}) : {f} a = {f} b ↔ a = b :=\n"
               f"  VeilChain.eq_iff_of_leftInverse {g}_{f} a b")
    # An implicit instance lets simp match the same Decidable used in the goal.
    out.append(f"@[chain_step0] theorem {f}_ite (c : Prop) {{_ : Decidable c}} (a b : {src}) :\n"
               f"    {f} (if c then a else b) = if c then {f} a else {f} b := VeilChain.map_ite {f} c a b")
    return "\n\n".join(out)


def _concrete_values(name: str, type_name: str, constants: tuple[str, ...]) -> str:
    """An ordered list of every constructor, with a recursor branch witnessing each membership."""
    values = ", ".join(f"{type_name}.{c}" for c in constants)
    size = len(constants)
    members = "\n".join(f"      (List.getElem_mem (l := values) (n := {i}) (h := (show {i} < {size} by decide)))"
                        for i in range(size))
    return (f"private def {name} : VeilChain.EnumValues {type_name} :=\n"
            f"  let values : List {type_name} := [{values}]\n"
            "  { values := values\n"
            "    nodup := by decide\n"
            f"    complete := fun x => {type_name}.casesOn (motive := fun a => a ∈ values) x\n"
            f"{members} }}")


def _enum_maps(e: Enum, module: str, shared: str) -> str:
    """Instantiate the list bijection and register the enum closer's rewrite lemmas."""
    f, g = map_name(e), inv_name(e)
    source_values, target_values = f"enumValues_{e.name}_source", f"enumValues_{e.name}_target"
    target = f"{shared}.{e.name}"
    binders = classical = noncomputable = ""
    if e.kind == "enum":
        cls = f"{module}.{e.name}_EnumClass"
        source = "t"
        binders = f" {{t : Type}} [i : {cls} t]"
        source_constants = tuple(f"({cls}.{c} : t)" for c in e.constants)
        source_def = (f"private def {source_values}{binders} : VeilChain.EnumValues t :=\n"
                      f"  VeilChain.EnumValues.ofVeil [{', '.join(source_constants)}] i.distinct i.complete")
        classical = "open Classical in\n"
        noncomputable = "noncomputable "
    else:
        source = f"{module}.{e.name}"
        source_constants = tuple(f"{source}.{c}" for c in e.constants)
        source_def = _concrete_values(source_values, source, e.constants)
    length_eq = f"enumValues_{e.name}_length"
    source_arg = f"({source_values} (t := t))" if binders else source_values
    length_arg = f"({length_eq} (t := t))" if binders else length_eq
    values = f"{source_arg} {target_values} {length_arg}"
    # Give the proof its own declaration with the two lengths in its type. A bare rfl can be
    # elaborated with identical endpoints, which callers then have to compare by reduction.
    out = [
        source_def,
        _concrete_values(target_values, target, e.constants),
        f"private theorem {length_eq}{binders} : {source_arg}.values.length = {target_values}.values.length := rfl",
        f"{classical}{noncomputable}def {f}{binders} : {source} → {target} :=\n"
        f"  VeilChain.enumMap {values}",
        f"def {g}{binders} : {target} → {source} :=\n"
        f"  VeilChain.enumInv {values}",
    ]
    for i, (c, a) in enumerate(zip(e.constants, source_constants, strict=True)):
        b = f"{target}.{c}"
        index_bound = f"(show {i} < {len(e.constants)} by decide)"
        out.append(f"{classical}@[chain_step0] theorem {f}_{c}{binders} : {f} {a} = {b} :=\n"
                   f"  VeilChain.enumMap_get {values} {i} {index_bound}")
        out.append(f"@[chain_step0] theorem {g}_{c}{binders} : {g} {b} = {a} :=\n"
                   f"  VeilChain.enumInv_get {values} {i} {index_bound}")
    out.extend([
        f"{classical}@[chain_step0] theorem {f}_{g}{binders} (b : {target}) : {f} ({g} b) = b :=\n"
        f"  VeilChain.enumMap_enumInv {values} b",
        f"{classical}@[chain_step0] theorem {g}_{f}{binders} (a : {source}) : {g} ({f} a) = a :=\n"
        f"  VeilChain.enumInv_enumMap {values} a",
        f"@[chain_step0] theorem {f}_inj{binders} (a b : {source}) : {f} a = {f} b ↔ a = b :=\n"
        f"  VeilChain.eq_iff_of_leftInverse {g}_{f} a b",
        f"@[chain_step0] theorem {g}_inj{binders} (a b : {target}) : {g} a = {g} b ↔ a = b :=\n"
        f"  VeilChain.eq_iff_of_leftInverse {f}_{g} a b",
        f"@[chain_step0] theorem {f}_eq_iff{binders} (a : {source}) (b : {target}) :\n"
        f"    {f} a = b ↔ a = {g} b := VeilChain.eq_iff_of_inverses {g}_{f} {f}_{g} a b",
        f"@[chain_step0] theorem {f}_eq_iff'{binders} (a : {source}) (b : {target}) :\n"
        f"    b = {f} a ↔ {g} b = a := VeilChain.eq_iff_of_inverses_symm {g}_{f} {f}_{g} a b",
        f"@[chain_step0] theorem {f}_ite{binders} (c : Prop) {{_ : Decidable c}} (a b : {source}) :\n"
        f"    {f} (if c then a else b) = if c then {f} a else {f} b := VeilChain.map_ite {f} c a b",
    ])
    for c, a in zip(e.constants, source_constants, strict=True):
        out.append(f"@[chain_step0] theorem {f}_eq_{c}{binders} (a : {source}) :\n"
                   f"    {f} a = {target}.{c} ↔ a = {a} :=\n"
                   f"  VeilChain.eq_iff_of_image {g}_{f} {f}_{c} a")
        out.append(f"@[chain_step0] theorem {g}_eq_{c}{binders} (b : {target}) :\n"
                   f"    {g} b = {a} ↔ b = {target}.{c} :=\n"
                   f"  VeilChain.eq_iff_of_image {f}_{g} {g}_{c} b")
        out.append(f"@[chain_step0] theorem {g}_eq_{c}'{binders} (b : {target}) :\n"
                   f"    {a} = {g} b ↔ {target}.{c} = b :=\n"
                   f"  eq_comm.trans (({g}_eq_{c} b).trans eq_comm)")
    return "\n\n".join(out)


_GHOST_DEF = re.compile(r"^[ \t]*(?:theory[ \t]+)?ghost[ \t]+(?:relation|function)[ \t]+([A-Za-z_][\w']*)", re.MULTILINE)


def ghost_definitions(text: str) -> list[str]:
    """The model's ghost definitions (`ghost relation`, `theory ghost function`, …), in order."""
    return list(dict.fromkeys(_GHOST_DEF.findall(text)))


def helpers(module: str, shared: str, found: list[Enum], ghosts: Sequence[str] = (), new_module: str = "",
            structs: Sequence[Struct] = ()) -> str:
    """The maps and the declarations the enum closer uses to normalize both sides."""
    defs = [_enum_maps(e, module, shared) for e in found]
    moved: dict[str, Enum | Struct] = {e.name: e for e in found}
    for st in structs:
        defs.append(_struct_maps(st, module, shared, moved))
        moved[st.name] = st
    defs.extend(_map_quantifiers(module, shared, value) for value in moved.values())
    # Not `local`: the gate's file imports step 0's module, and the composition's step-0 closer unfolds them
    # there too (a `local` attribute ends with the step's own file).
    unfold = "".join(f"attribute [chain_step0_unfold] {m}.{g}\n" for g in ghosts for m in (module, new_module) if m)
    return "namespace Step0Maps\n\n" + "\n\n".join(defs) + "\n\nend Step0Maps\n" + (f"\n{unfold}" if unfold else "")


_ACTION = re.compile(r"^[ \t]*action[ \t]+([A-Za-z_][\w']*)([^{]*)\{", re.MULTILINE)
_PARAMS = re.compile(r"\(([^():]+):([^()]+)\)")


def action_params(text: str) -> list[tuple[str, list[tuple[str, str]]]]:
    """Each action's parameters, as (name, type) in order (binder groups `(a b : T)` expanded)."""
    out = []
    for m in _ACTION.finditer(text):
        params = [(n, ty.strip()) for g in _PARAMS.finditer(m.group(2)) for n in g.group(1).split()
                  for ty in [g.group(2)]]
        out.append((m.group(1), params))
    return out


def overrides(text: str, found: Sequence[Enum | Struct],
              sequences: Sequence[SequenceInstance] = ()) -> dict[str, dict[str, str]]:
    """The map's entries for the fields and theory symbols whose type mentions an enum: the result
    through its map, each enum argument through the inverse map; and for each action with a parameter
    of an enum type, that parameter through its map (the new action takes the shared enum)."""
    forward = {e.name: f"Step0Maps.{map_name(e)}" for e in found}
    inverse = {e.name: f"Step0Maps.{inv_name(e)}" for e in found}
    for seq in sequences:
        if seq.on_list:
            forward[seq.carrier] = f"List.map {forward[seq.element.name]}"
            inverse[seq.carrier] = f"List.map {inverse[seq.element.name]}"
    sig = signatures(text)
    out: dict[str, dict[str, str]] = {"state": {}, "theory": {}}
    for part, symbols, var in (("state", sig.fields, "s"), ("theory", sig.theory, "th")):
        for name, ty in symbols:
            parts = _arrow(ty)
            *args, result = parts
            if result not in forward and not any(a in inverse for a in args):
                continue
            if not args:
                out[part][name] = f"{forward[result]} {var}.{name}"
                continue
            passed = [f"({inverse[a]} x{i})" if a in inverse else f"x{i}"
                      for i, a in enumerate(args)]
            applied = " ".join([f"{var}.{name}", *passed])
            body = f"{forward[result]} ({applied})" if result in forward else applied
            out[part][name] = f"fun {' '.join(f'x{i}' for i in range(len(args)))} => {body}"
    out["actions"] = {}
    for name, params in action_params(text):
        if any(ty in forward for _, ty in params):
            passed = [f"({forward[ty]} {p})" if ty in forward else p for p, ty in params]
            out["actions"][name] = " ".join([name, *passed])
    return {part: entries for part, entries in out.items() if entries}


_INSTANTIATED = re.compile(r"^[ \t]*(?:instantiate[ \t]+[^\n]*|prove_on_instantiation[^\n]*)$", re.MULTILINE)
_WORD = re.compile(r"[A-Za-z_][\w']*")
_TSEQ = re.compile(rf"^[ \t]*instantiate[ \t]+(?P<name>{_WORD.pattern})[ \t]*:[ \t]*(?:TLA\.)?TSeq"
                   rf"[ \t]+(?P<element>{_WORD.pattern})[ \t]+(?P<carrier>{_WORD.pattern})[ \t]*(?:--[^\n]*)?$",
                   re.MULTILINE)
_PROOF_INSTANTIATION = re.compile(r"^[ \t]*prove_on_instantiation[ \t]*\{([^{}]*)\}", re.MULTILINE)


def _list_assignment(seq: SequenceInstance) -> str:
    return (rf"(?P<prefix>\b{re.escape(seq.carrier)}\s*:=\s*List\s+)"
            rf"{re.escape(seq.element.name)}(?=\s|,|\}})")


def qualify_sequence_instantiations(text: str, shared: str, sequences: Sequence[SequenceInstance]) -> str:
    """Resolve the shared element type when Lean replays the instantiation outside the model."""
    def qualify(match: re.Match[str]) -> str:
        command = match[0]
        for seq in sequences:
            if seq.on_list:
                command = re.sub(_list_assignment(seq), rf"\g<prefix>{shared}.{seq.element.name}", command)
        return command

    return _PROOF_INSTANTIATION.sub(qualify, text)


def unsupported_instantiation(text: str, moved: Sequence[Enum | Struct],
                              supported: Sequence[SequenceInstance]) -> tuple[Enum | Struct, str] | None:
    """A moved type that parameterises an instantiated class (`instantiate q : C … E …`, or a
    `prove_on_instantiation` term), with the line. Renaming it changes the class instance's type,
    which step 0 cannot carry over: the new version's instance would be a second, unrelated one."""
    names = {e.name: e for e in moved}
    classes = {s.name for s in supported}
    for m in _INSTANTIATED.finditer(text):
        if (seq := _TSEQ.fullmatch(m[0])) and seq['name'] in classes:
            continue
        line = m[0]
        if line.lstrip().startswith("prove_on_instantiation"):
            for s in supported:
                if s.on_list:
                    line = re.sub(_list_assignment(s), "", line)
        for w in _WORD.findall(line):
            if w in names:
                return names[w], " ".join(m.group(0).split())
    return None


def sequence_instances(text: str, moved: Sequence[Enum | Struct]) -> list[SequenceInstance]:
    """Read TSeq instances over moved types and their supported proof interpretations."""
    by_name = {e.name: e for e in moved}
    fixed: dict[str, str] = {}
    for command in _PROOF_INSTANTIATION.finditer(text):
        for item in command[1].split(','):
            name, sep, value = item.partition(':=')
            if sep:
                fixed[name.strip()] = ' '.join(value.split())
    sequences = []
    for m in _TSEQ.finditer(text):
        if (element := by_name.get(m['element'])) is None:
            continue
        carrier, name = m['carrier'], m['name']
        if name in fixed or (carrier in fixed and fixed[carrier] != f"List {element.name}"):
            raise Unsupported(f"TSeq {name} over {element.name} must be abstract or proved on List {element.name}")
        sequences.append(SequenceInstance(name, element, carrier, carrier in fixed))
    return sequences


def _map_source_type(module: str, e: Enum | Struct) -> tuple[str, str]:
    if isinstance(e, Enum) and e.kind == "enum":
        return "{t : Type} [" + f"{module}.{e.name}_EnumClass t]", "t"
    return "", f"{module}.{e.name}"


def _map_quantifiers(module: str, shared: str, e: Enum | Struct) -> str:
    """Normalize quantifiers over the shared element type to the original binder."""
    binders, source = _map_source_type(module, e)
    target = f"{shared}.{e.name}"
    f, g = map_name(e), inv_name(e)
    return f"""@[chain_step0] theorem {f}_forall {binders} (p : {target} → Prop) :
    (∀ x, p x) ↔ ∀ x : {source}, p ({f} x) :=
  VeilChain.forall_of_rightInverse {f}_{g} p

@[chain_step0] theorem {f}_exists {binders} (p : {target} → Prop) :
    (∃ x, p x) ↔ ∃ x : {source}, p ({f} x) :=
  VeilChain.exists_of_rightInverse {f}_{g} p
"""


def list_helpers(module: str, shared: str, e: Enum | Struct) -> str:
    """Lift the generated element bijection to lists and use it in sequence operations."""
    binders, source = _map_source_type(module, e)
    target = f"{shared}.{e.name}"
    f, g = map_name(e), inv_name(e)
    default = f"[Inhabited {source}]" if binders else ""
    return f"""@[chain_step0] theorem {f}_list_inv {binders} (s : List {source}) :
    (s.map {f}).map {g} = s := VeilChain.list_map_inv {g}_{f} s

@[chain_step0] theorem {g}_list_inv {binders} (s : List {target}) :
    (s.map {g}).map {f} = s := VeilChain.list_map_inv {f}_{g} s

@[chain_step0] theorem {f}_list_forall {binders} (p : List {target} → Prop) :
    (∀ xs, p xs) ↔ ∀ xs : List {source}, p (xs.map {f}) :=
  VeilChain.forall_of_rightInverse {g}_list_inv p

@[chain_step0] theorem {f}_list_exists {binders} (p : List {target} → Prop) :
    (∃ ys, p ys) ↔ ∃ xs : List {source}, p (xs.map {f}) :=
  VeilChain.exists_of_rightInverse {g}_list_inv p

@[chain_step0] theorem {f}_list_inj {binders} (s t' : List {source}) :
    s.map {f} = t'.map {f} ↔ s = t' :=
  VeilChain.eq_iff_of_leftInverse {f}_list_inv s t'

@[chain_step0] theorem {f}_list_append {binders} {default} (s : List {source}) (x : {target}) :
    @TLA.TSeq.append {target} (List {target}) (@TLA.listSeq {target} ⟨{f} (default : {source})⟩)
      (s.map {f}) x = (TLA.TSeq.append s ({g} x)).map {f} :=
  TLA.listSeq_map_append_of_rightInverse {f} {f}_{g} s x
"""


def sequence_helpers(module: str, shared: str, sequences: Sequence[SequenceInstance]) -> str:
    if not sequences:
        return ""
    entries: dict[str, str] = {}
    definitions = []
    for seq in sequences:
        e = seq.element
        forward, inverse = map_name(e), inv_name(e)
        if seq.on_list:
            binders, source = _map_source_type(module, e)
            if binders:
                source = e.name
            entries[seq.default] = (f"(show TLA.ListSeqDefault {shared}.{e.name} from "
                                    f"⟨Step0Maps.{forward} (default : {source})⟩)")
            definitions.append(list_helpers(module, shared, e))
        else:
            entries[seq.name] = f"(TLA.TSeq.transport {seq.name} Step0Maps.{forward} Step0Maps.{inverse})"
    mode = " at_instantiation" if any(s.on_list for s in sequences) else ""
    assignments = ', '.join(f'{name} := {term}' for name, term in entries.items())
    attributes = ""
    if mode:
        attributes += ("attribute [chain_step0] List.map_eq_nil_iff TLA.list_empty TLA.listMap_ite "
                       "TLA.listSeq_map_len TLA.listSeq_map_nth TLA.listSeq_map_concat TLA.listSeq_map_head "
                       "TLA.listSeq_map_tail TLA.listSeq_map_subSeq\n")
    if any(not s.on_list for s in sequences):
        attributes += ("attribute [chain_step0] TLA.TSeq.transport_empty TLA.TSeq.transport_len "
                       "TLA.TSeq.transport_nth TLA.TSeq.transport_append TLA.TSeq.transport_concat "
                       "TLA.TSeq.transport_head TLA.TSeq.transport_tail TLA.TSeq.transport_subSeq\n")
    return ("\nnamespace Step0Maps\n\n" + "\n".join(dict.fromkeys(definitions)) + "\nend Step0Maps\n\n"
            + attributes + f"#chain_step0_instances Step0Share{mode} [{assignments}]\n")


def plan(text: str, base: str) -> Plan | None:
    """Step 0 for version 0's Veil module. The store supplies its already shared prelude."""
    _, text = split_prelude(text)
    found = enums(text)
    if not found:
        return None
    structs = structures(text, found)
    moved: list[Enum | Struct] = [*found, *structs]
    sequences = sequence_instances(text, moved)
    if (hit := unsupported_instantiation(text, moved, sequences)) is not None:
        what = "enum" if isinstance(hit[0], Enum) else "structure"
        raise Unsupported(f"{what} {hit[0].name} parameterises an instantiated class (`{hit[1]}`): not supported yet")
    shared = f"{base}Shared"
    module = f"{base}_v0"
    return Plan(enums=found, shared=shared, model=rewrite_model(text, shared, found, structs, sequences),
                helpers=(helpers(module, shared, found, ghost_definitions(text), f"{base}_v1", structs)
                         + sequence_helpers(module, shared, sequences)),
                overrides=overrides(text, moved, sequences), structs=structs, sequences=sequences)
