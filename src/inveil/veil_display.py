"""Veil's JSON for the values a trace shows, as text.

A counterexample trace shows its theory, states and transition labels by their
``Display`` (Veil's ``Veil.ValueDisplay``): a state or a theory is a record, a
label a constructor, and sets, maps and multisets are tagged containers:

- ``{"$veil": "record", "type": "State", "fields": [{"name": n, "value": v}, ...]}``
- ``{"$veil": "ctor", "type": "Label", "name": a, "args": [{"name": n, "value": v}, ...]}``
- ``{"$veil": "set", "elements": [...]}``,
  ``{"$veil": "map", "entries": [{"key": k, "value": v}, ...]}``,
  ``{"$veil": "multiset", "entries": [{"element": x, "count": n}, ...]}``

Any other value is a number, a Boolean, an array, or a string: the ``Repr`` of a
value with no structured display (``"(0, 1)"``). This renders them as Veil's
text output does (``renderJson``), for reports.
"""

from __future__ import annotations

import json
from typing import Any


def fields(value: Any) -> list[tuple[str, Any]] | None:
    """The fields of a record in declaration order, or of another object that
    is no tagged value in key order; ``None`` for anything else."""

    if not isinstance(value, dict):
        return None
    tag = value.get("$veil")
    if tag == "record":
        entries = value.get("fields")
        if isinstance(entries, list):
            return [(str(e.get("name")), e.get("value")) for e in entries if isinstance(e, dict)]
        return None
    if tag is not None:
        return None
    return sorted(value.items())


def render(value: Any) -> str:
    """``value`` as Veil's text output shows it: containers in set notation
    (``{a, b}``, ``{k ↦ v}``, ``{a × n}``), records as ``{k: v}``, constructors
    as ``name(k=v, ...)``, strings verbatim."""

    record = fields(value)
    if record is not None:
        return "{" + ", ".join(f"{k}: {render(v)}" for k, v in record) + "}"
    if isinstance(value, dict):
        tag = value.get("$veil")
        if tag == "ctor":
            args = [a for a in value.get("args") or [] if isinstance(a, dict)]
            name = str(value.get("name"))
            if not args:
                return name
            shown = [f"{a['name']}={render(a.get('value'))}" if "name" in a else render(a.get("value"))
                     for a in args]
            return f"{name}({', '.join(shown)})"
        if tag == "set":
            return "{" + ", ".join(render(e) for e in value.get("elements") or []) + "}"
        if tag == "map":
            return "{" + ", ".join(f"{render(e.get('key'))} ↦ {render(e.get('value'))}"
                                   for e in value.get("entries") or [] if isinstance(e, dict)) + "}"
        if tag == "multiset":
            return "{" + ", ".join(f"{render(e.get('element'))} × {render(e.get('count'))}"
                                   for e in value.get("entries") or [] if isinstance(e, dict)) + "}"
    if isinstance(value, list):
        return "[" + ", ".join(render(e) for e in value) + "]"
    if isinstance(value, str):
        return value
    return json.dumps(value)


def record(value: Any) -> dict[str, Any]:
    """The fields of a record (a state or a theory), by name."""

    found = fields(value) if isinstance(value, dict) and value.get("$veil") == "record" else None
    if found is None:
        raise ValueError(f"not a record: {value!r}")
    return dict(found)


def ctor(value: Any) -> tuple[str, dict[str, Any]]:
    """The name of a constructor (a transition label) and its named arguments."""

    if not (isinstance(value, dict) and value.get("$veil") == "ctor"):
        raise ValueError(f"not a constructor: {value!r}")
    args = [a for a in value.get("args") or [] if isinstance(a, dict) and "name" in a]
    return str(value.get("name")), {str(a["name"]): a.get("value") for a in args}


def elements(value: Any) -> list[Any]:
    """The members of a set."""

    if not (isinstance(value, dict) and value.get("$veil") == "set"):
        raise ValueError(f"not a set: {value!r}")
    return list(value.get("elements") or [])


def entries(value: Any) -> list[tuple[Any, Any]]:
    """The entries of a map (a function), as (key, value) pairs."""

    if not (isinstance(value, dict) and value.get("$veil") == "map"):
        raise ValueError(f"not a map: {value!r}")
    return [(e.get("key"), e.get("value")) for e in value.get("entries") or [] if isinstance(e, dict)]
