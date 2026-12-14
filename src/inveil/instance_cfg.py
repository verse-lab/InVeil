"""Compile a data-only model instance configuration to Veil's two instance terms."""

from __future__ import annotations

import re
import sys
from pathlib import Path
from typing import Any

from .falsification import SYMBOLIC_MAX_SIZE

_IDENTIFIER = r"[A-Za-z_][A-Za-z_0-9']*"
_FIELD = re.compile(_IDENTIFIER)
_REFERENCE = re.compile(rf"{_IDENTIFIER}(?:\.{_IDENTIFIER})*")
if sys.version_info >= (3, 11):
    import tomllib
else:
    import tomli as tomllib  # type: ignore[import-not-found]

_MAX_CFG_BYTES = 32768
_MAX_FIELDS = 128


def _table(value: object, path: str) -> dict[str, Any]:
    if not isinstance(value, dict) or len(value) > _MAX_FIELDS or any(
        not isinstance(key, str) or not _FIELD.fullmatch(key) for key in value
    ):
        raise ValueError(f"{path} must be a table with up to {_MAX_FIELDS} identifier keys")
    return value


#: What a cfg's references look like, said in its errors.
SHAPES = ("`bindings` gives one theory field each, `field = \"<declaration>\"`; `theory` and `instantiation` "
          "give a whole record, `\"<declaration>\"` or `{ ref = \"<factory>\", args = [<sort names>] }`. A "
          "declaration is named, not written: define it in the support file and give its name")


def _reference(value: object, path: str) -> str:
    if not isinstance(value, str) or len(value) > 256 or not _REFERENCE.fullmatch(value):
        raise ValueError(f"{path} must name a Lean declaration, not an expression or a table. {SHAPES}")
    return f"_root_.{value.removeprefix('_root_.')}"


def _literal(value: object, path: str) -> str:
    if type(value) is bool:
        return "true" if value else "false"
    if type(value) is int and -(2**63) <= value < 2**63:
        return str(value)
    raise ValueError(f"{path} must be a Boolean or a signed 64-bit integer")


def _record(fields: dict[str, str], base: str = "") -> str:
    entries = ", ".join(f"{key} := {value}" for key, value in fields.items())
    if not entries:
        return f"{{ {base} with }}" if base else "{ }"
    return "{ " + (f"{base} with " if base else "") + entries + " }"


def references(cfg: object) -> set[str]:
    """The Lean declarations a cfg names (``ref`` of its sorts, its theory and instantiation, its
    bindings), without ``_root_.``; a malformed entry is left to the parser to refuse."""
    found: set[str] = set()
    if not isinstance(cfg, dict):
        return found

    def add(value: object) -> None:
        if isinstance(value, dict):
            value = value.get("ref")
        if isinstance(value, str) and _REFERENCE.fullmatch(value):
            found.add(value.removeprefix("_root_."))

    for sort in (cfg.get("sorts") or {}).values() if isinstance(cfg.get("sorts"), dict) else ():
        add(sort)
    for key in ("theory", "instantiation"):
        add(cfg.get(key))
    for value in (cfg.get("bindings") or {}).values() if isinstance(cfg.get("bindings"), dict) else ():
        add(value)
    return found


#: A declaration of a support file: its name, as written.
_DECLARED = re.compile(rf"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected|partial)\s+)*"
                       rf"(?:def|abbrev|instance|structure|inductive)\s+({_IDENTIFIER})", re.MULTILINE)


def qualified(cfg: object, support: str, module: str | None) -> object:
    """``cfg`` with each bare reference to a declaration of ``support`` qualified by ``module``: a support
    file is spliced into the model's module, so its `memberOf` is `<module>.memberOf`, and a reference is
    resolved from the root (`_reference`)."""

    names = set(_DECLARED.findall(support))
    if not isinstance(cfg, dict) or not module or not names:
        return cfg

    def fix(value: object) -> object:
        if isinstance(value, str) and value in names:
            return f"{module}.{value}"
        if isinstance(value, dict) and isinstance(value.get("ref"), str) and value["ref"] in names:
            return {**value, "ref": f"{module}.{value['ref']}"}
        return value

    found = dict(cfg)
    for key in ("theory", "instantiation"):
        if key in found:
            found[key] = fix(found[key])
    for key in ("bindings", "sorts"):
        if isinstance(found.get(key), dict):
            found[key] = {name: fix(value) for name, value in found[key].items()}
    return found


def parse_cfg(data: bytes) -> dict[str, Any]:
    if len(data) > _MAX_CFG_BYTES:
        raise ValueError(f"cfg is longer than {_MAX_CFG_BYTES} bytes")
    return tomllib.loads(data.decode("utf-8"))


def read_cfg(path: Path) -> dict[str, Any]:
    with path.open("rb") as source:
        return parse_cfg(source.read(_MAX_CFG_BYTES + 1))


def instance_terms(cfg: object) -> tuple[str, str]:
    """Compile cfg data. Veil checks the resulting fields and their dependent types."""
    obj = _table(cfg, "cfg")
    if unknown := set(obj) - {"sorts", "constants", "bindings", "instantiation", "theory"}:
        raise ValueError("unknown cfg sections: " + ", ".join(sorted(unknown)))
    sorts = _table(obj.get("sorts", {}), "cfg.sorts")
    constants = _table(obj.get("constants", {}), "cfg.constants")
    bindings = _table(obj.get("bindings", {}), "cfg.bindings")
    if duplicate := constants.keys() & bindings.keys():
        raise ValueError("cfg fields cannot be both constants and bindings: " + ", ".join(sorted(duplicate)))

    compiled: dict[str, str] = {}

    def compile_sort(name: str, stack: tuple[str, ...] = ()) -> str:
        if name in compiled:
            return compiled[name]
        path = f"cfg.sorts.{name}"
        if name in stack:
            raise ValueError("cyclic cfg sort references: " + " -> ".join((*stack, name)))
        if name not in sorts:
            raise ValueError(f"{path} is referenced but not declared")
        sort = _table(sorts[name], path)
        if sort.keys() == {"size"}:
            size = sort["size"]
            if type(size) is not int or not 1 <= size <= SYMBOLIC_MAX_SIZE:
                raise ValueError(f"{path}.size must be an integer in 1..{SYMBOLIC_MAX_SIZE}")
            term = f"Fin {size}"
        elif "ref" in sort and sort.keys() <= {"ref", "args"}:
            ref = _reference(sort["ref"], f"{path}.ref")
            args = sort.get("args", [])
            if not isinstance(args, list) or len(args) > 8 or any(
                not isinstance(arg, str) or not _FIELD.fullmatch(arg) for arg in args
            ):
                raise ValueError(f"{path}.args must list up to eight declared sort names")
            term = " ".join([ref, *(f"({compile_sort(arg, (*stack, name))})" for arg in args)])
        else:
            raise ValueError(f"{path} needs either size or ref (with optional args)")
        if len(term) > 8000:
            raise ValueError(f"{path} expands to more than 8000 characters")
        compiled[name] = term
        return term

    sort_fields = {name: compile_sort(name) for name in sorts}

    def factory(value: object, path: str) -> str:
        if isinstance(value, str):
            return _reference(value, path)
        entry = _table(value, path)
        if entry.keys() != {"ref", "args"}:
            raise ValueError(f"{path} needs ref and args. {SHAPES}")
        args = entry["args"]
        if not isinstance(args, list) or len(args) > 8 or any(
            not isinstance(arg, str) or arg not in sort_fields for arg in args
        ):
            raise ValueError(f"{path}.args must name configured sorts")
        return " ".join([_reference(entry["ref"], path), *(f"({sort_fields[arg]})" for arg in args)])

    theory_fields = {name: _literal(value, f"cfg.constants.{name}") for name, value in constants.items()}
    theory_fields.update({name: _reference(value, f"cfg.bindings.{name}") for name, value in bindings.items()})
    base = factory(obj["theory"], "cfg.theory") if "theory" in obj else ""
    instantiation = (_record({}, factory(obj["instantiation"], "cfg.instantiation"))
                     if "instantiation" in obj else _record(sort_fields))
    return instantiation, _record(theory_fields, base)
