"""A finite counterpart read in the concrete model's vocabulary (``concrete.finite.port_map``).

A finite counterpart (``concrete.finite``) changes the type of the fields that
made the concrete model unexecutable, and may turn its theory symbols into
definitions of its own, so a refinement map written against the concrete
model does not elaborate against it. The agent writes the map in the concrete
model's vocabulary only; the package's port map, a problem file, says how the
counterpart provides each concrete symbol: ``port_<name>``, with exactly the
concrete type, computed from the counterpart's fields.

What a check of the counterpart compiles in place of its source is
`ported_text`: the counterpart, then the port map inside ``namespace
<module>``, then ``#inveil_port_map`` with the concrete model's sorts, mutable
fields and theory symbols as `signatures` reads them. That command checks
each ``port_`` entry's type and records how every symbol is provided; the
checker's Lean side then reads a map's ``c.X``, ``th.X`` and sorts through it
(`VeilRefinement/PortMap.lean`). Nothing changes when a check runs on the
concrete model itself.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field

from .lean_policy import header_imports, strip_comments
from .manifest import ManifestError

#: A state component's declaration: its mutability, kind and name, and the rest of the line.
_DECLARATION = re.compile(
    r"^(?P<indent>[ \t]*)(?P<immutable>immutable[ \t]+)?(?P<kind>individual|relation|function)[ \t]+"
    r"(?P<name>[^\W\d][\w']*)(?P<rest>.*)$")
_SORT = re.compile(r"^[ \t]*type[ \t]+(?P<name>[^\W\d][\w']*)[ \t]*$")
#: Builds the counterpart's executable model where its source's `open`s still hold: a check file,
#: compiled apart from it, could not resolve the types the counterpart defines in a namespace.
EXTRACT = "#refinement_extract"


@dataclass(frozen=True)
class Signatures:
    """The concrete model's sorts, and its mutable fields and theory symbols, each with its type."""

    sorts: tuple[str, ...] = ()
    fields: tuple[tuple[str, str], ...] = ()
    theory: tuple[tuple[str, str], ...] = field(default=())


def _binders(rest: str) -> tuple[list[str], str] | None:
    """The types of ``rest``'s leading binder groups ``(a b : T)``, one per name, and what follows."""

    types: list[str] = []
    at = 0
    while True:
        while at < len(rest) and rest[at].isspace():
            at += 1
        if at >= len(rest) or rest[at] != "(":
            return types, rest[at:]
        depth, end = 0, at
        for end in range(at, len(rest)):
            depth += {"(": 1, ")": -1}.get(rest[end], 0)
            if depth == 0:
                break
        else:
            return None
        group = rest[at + 1:end]
        names, colon, kind = group.partition(":")
        if not colon or not names.split():
            return None
        kind = kind.strip()
        if "→" in kind or "->" in kind:
            kind = f"({kind})"
        types.extend(kind for _ in names.split())
        at = end + 1


def _type(kind: str, rest: str) -> str | None:
    """A declaration's type, as an arrow type, from what follows its name."""

    parsed = _binders(rest)
    if parsed is None:
        return None
    domain, tail = parsed
    tail = tail.strip()
    codomain = tail[1:].strip() if tail.startswith(":") else ""
    if tail and not tail.startswith(":"):
        return None
    if not domain:
        return codomain or None
    if kind == "relation":
        codomain = codomain or "Bool"
    if not codomain:
        return None
    return " → ".join([*domain, codomain])


def signatures(model: str) -> Signatures:
    """The sorts (``type``), mutable fields and theory symbols (``immutable``) a
    Veil model declares between ``veil module`` and ``#gen_state``, with their
    types as written (binder groups read as arrows). Lexical: a declaration
    continues on the lines below it that are indented further.

    A declaration whose type this cannot read is a `ManifestError`: skipped,
    its symbol would be missing from the port map's check, and a map that
    reads it would not be read through the port map."""

    code = strip_comments(model)
    head = re.search(r"(?<![\w.'])veil\s+module\b", code)
    tail = code.find("#gen_state")
    if head is not None and tail > head.start():
        code = code[head.end():tail]
    lines = code.splitlines()
    sorts: list[str] = []
    fields: list[tuple[str, str]] = []
    theory: list[tuple[str, str]] = []
    for index, line in enumerate(lines):
        sort = _SORT.match(line)
        if sort is not None:
            sorts.append(sort["name"])
            continue
        match = _DECLARATION.match(line)
        if match is None:
            continue
        rest = match["rest"]
        indent = len(match["indent"].expandtabs())
        for following in lines[index + 1:]:
            if not following.strip() or len(following) - len(following.lstrip()) <= indent:
                break
            rest += " " + following.strip()
        declared = _type(match["kind"], rest)
        if declared is None:
            written = " ".join(f"{match['kind']} {match['name']}{rest}".split())
            raise ManifestError(f"cannot read the declaration of {match['name']} in the concrete model: `{written}`")
        entry = (match["name"], " ".join(declared.split()))
        (theory if match["immutable"] else fields).append(entry)
    return Signatures(tuple(dict.fromkeys(sorts)), tuple(fields), tuple(theory))


def marker(found: Signatures) -> str:
    """The ``#inveil_port_map`` command for the concrete model's ``found`` signatures."""

    def entries(items: tuple[tuple[str, str], ...]) -> str:
        return ", ".join(f"({name} : {kind})" for name, kind in items)

    return f"#inveil_port_map [{', '.join(found.sorts)}] [{entries(found.fields)}] [{entries(found.theory)}]"


def _source(name: str, line: int = 1) -> str:
    """A `module_cache.source_marker` line for the package file ``name``."""

    return "-- INVEIL_SOURCE " + json.dumps(name if line == 1 else {"path": name, "line": line})


def ported_text(*, module: str, finite: str, finite_name: str, port_map: str | None = None,
                port_map_name: str = "", concrete: str = "") -> str:
    """The counterpart ``finite``; then, inside its module, its ``port_map``
    and `marker` for the ``concrete`` model's signatures, when it has one; and
    `EXTRACT`: what a check of the counterpart compiles in place of its
    source. Every line keeps its file and line in an error
    (`module_cache.declaration_error`)."""

    lines = [_source(finite_name), finite.rstrip("\n"), "", f"namespace {module}"]
    if port_map is not None:
        imports, body = header_imports(port_map)
        body = body.rstrip("\n")
        lines = [*imports, *lines, _source(port_map_name), body,
                 _source(port_map_name, body.count("\n") + 2), marker(signatures(concrete))]
    return "\n".join([*lines, EXTRACT, f"end {module}", ""])
