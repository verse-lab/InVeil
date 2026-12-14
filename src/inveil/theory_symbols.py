"""Theory symbols of an abstract model that only the refinement map's
``theory_map`` defines: evidence for the abstraction stage's judge.

Every finite check of the abstraction stage runs an instance whose theory the
``theory_map`` derives from the concrete one, so all of them see one
interpretation of each theory function, relation and constant. The symbolic
invariant check of the next stage sees every interpretation the abstract
model's ``assumption`` clauses allow. A theory symbol that the transitions use
and that no assumption mentions may take any value there, and the model can
be unsafe under an interpretation the finite checks never ran.

`unconstrained` lists those symbols, each with its ``theory_map`` entry. It is
evidence, not a refusal: a symbol may be free on purpose (a parameter the
property is meant to hold for every value of). The judge decides.

The reading is lexical (heuristic): a symbol counts as used when its name
occurs as an identifier in the body of an action, a procedure or
``after_init``, or in a definition of the module (``ghost``, ``theory ghost``,
``def``, ``abbrev``) such a body uses, transitively; as mentioned when it
occurs so in an ``assumption`` clause, directly or through such a definition.
A binder that shadows a symbol's name, or a use through a definition outside
the module, is read wrongly.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from .inference import load_inference_manifest
from .lean_policy import strip_comments
from .report import state_maps

#: The section header the judges see, saying how far the list can be trusted.
HEADING = "Theory symbols only theory_map defines (heuristic: lexical)"
#: The longest `theory_map` entry shown.
MAX_ENTRY = 300

#: The start of a top-level Veil or Lean command: each segment of the model runs to the next.
_COMMAND = re.compile(
    r"^[ \t]*(?:(?:theory[ \t]+)?ghost|immutable|individual|relation|function|assumption|action|procedure|"
    r"after_init|safety|invariant|trusted|termination|def|abbrev|theorem|lemma|instance|type|enum|end|"
    r"#[^\W\d][\w']*)(?![\w'])", re.MULTILINE)
_DEFINITION = re.compile(
    r"^[ \t]*(?:(?:theory[ \t]+)?ghost(?:[ \t]+(?:individual|relation|function))?|def|abbrev)[ \t]+"
    r"(?P<name>[^\W\d][\w']*)", re.MULTILINE)
_TRANSITION = re.compile(r"^[ \t]*(?:action|procedure|after_init)(?![\w'])", re.MULTILINE)
_ASSUMPTION = re.compile(r"^[ \t]*assumption(?![\w'])", re.MULTILINE)
_IDENT = re.compile(r"[^\W\d][\w.'!?]*")
_FIELD_START = re.compile(r"(?<![\w.'])(?P<name>[^\W\d][\w']*)\s*:=")


def _names(code: str) -> set[str]:
    """Each identifier in ``code``, and each part of a dotted one."""

    found: set[str] = set()
    for token in _IDENT.findall(code):
        found.add(token)
        found.update(part for part in token.split(".") if part)
    return found


def _segments(code: str) -> list[str]:
    starts = [match.start() for match in _COMMAND.finditer(code)]
    return [code[start:end] for start, end in zip(starts, [*starts[1:], len(code)], strict=True)]


def _closure(names: set[str], definitions: dict[str, set[str]]) -> set[str]:
    """``names`` and every name the definitions among them use, transitively."""

    reached, frontier = set(names), [name for name in names if name in definitions]
    while frontier:
        for name in definitions[frontier.pop()]:
            if name not in reached:
                reached.add(name)
                if name in definitions:
                    frontier.append(name)
    return reached


#: A state field's declaration: its modifiers and its name.
_FIELD = re.compile(r"^[ \t]*(?P<mods>(?:[a-z_]+[ \t]+)*?)(?:individual|relation|function)[ \t]+(?P<name>[^\s:(,]+)",
                    re.MULTILINE)


def state_fields(model: str) -> tuple[list[str], list[str]]:
    """A Veil model's mutable and immutable state fields (``individual``,
    ``relation``, ``function``; ``ghost`` and ``theory ghost`` definitions are
    not state), read between ``veil module`` and ``#gen_state`` when both are there."""

    code = strip_comments(model)
    head = re.search(r"(?<![\w.'])veil\s+module\b", code)
    tail = code.find("#gen_state")
    if head is not None and tail > head.start():
        code = code[head.end():tail]
    mutable: list[str] = []
    immutable: list[str] = []
    for match in _FIELD.finditer(code):
        mods = match.group("mods").split()
        if "ghost" in mods:
            continue
        (immutable if "immutable" in mods else mutable).append(match.group("name"))
    return list(dict.fromkeys(mutable)), list(dict.fromkeys(immutable))


def free_symbols(model: str) -> dict[str, list[str]]:
    """The theory symbols of ``model`` (a Veil module's text) that its
    transitions use and no assumption mentions, each with the transitions that
    use it (lexically: see the module's docstring)."""

    code = strip_comments(model)
    _, theory = state_fields(model)
    definitions: dict[str, set[str]] = {}
    transitions: dict[str, set[str]] = {}
    assumed: set[str] = set()
    for segment in _segments(code):
        if (definition := _DEFINITION.match(segment)) is not None:
            definitions[definition.group("name")] = _names(segment[definition.end():])
        elif _TRANSITION.match(segment):
            header = segment.split(None, 2)
            name = "after_init" if header[0] == "after_init" else header[1].split("(")[0].split("{")[0]
            transitions[name] = _names(segment)
        elif _ASSUMPTION.match(segment):
            assumed |= _names(segment)
    assumed = _closure(assumed, definitions)
    free: dict[str, list[str]] = {}
    for symbol in theory:
        if symbol in assumed:
            continue
        users = sorted(name for name, used in transitions.items() if symbol in _closure(used, definitions))
        if users:
            free[symbol] = users
    return free


def theory_map_entries(refinement: str, map_name: str | None) -> dict[str, str] | str | None:
    """The ``theory_map`` of the refinement map ``map_name`` in ``refinement``
    (the first one when None): its entries by field, or its whole text when it
    gives none (``theory_map th => th``); None when it has no theory_map."""

    maps = [text for text in state_maps(strip_comments(refinement))
            if map_name is None or re.match(rf"refinement_(?:map|relation)\s+{re.escape(map_name)}(?![\w'.])", text)]
    if not maps:
        return None
    clause = re.search(r"(?<![\w.'])theory_map(?![\w'])\s*[^\W\d][\w']*\s*=>\s*", maps[0])
    if clause is None:
        return None
    rest = maps[0][clause.end():]
    if not rest.startswith("{"):
        whole = re.split(r"\n\s*(?:sorts|state_map|action_map|clauses)(?![\w'])", rest, maxsplit=1)[0]
        return whole.strip().rstrip("}").strip()
    depth, end = 0, len(rest)
    for k, ch in enumerate(rest):
        depth += {"{": 1, "}": -1}.get(ch, 0)
        if depth == 0:
            end = k
            break
    body = rest[1:end]
    # A field starts the body, or follows a comma or a line break at bracket
    # depth 0; its entry runs to the next field.
    starts, depth, boundary = [], 0, True
    for k, ch in enumerate(body):
        if depth == 0 and boundary and not ch.isspace():
            if (match := _FIELD_START.match(body, k)) is not None:
                starts.append(match)
            boundary = False
        depth += 1 if ch in "([{⟨" else -1 if ch in ")]}⟩" else 0
        if depth == 0 and ch in ",\n":
            boundary = True
    entries: dict[str, str] = {}
    for match, following in zip(starts, [*starts[1:], None], strict=True):
        text = body[match.end():following.start() if following is not None else len(body)]
        entries[match.group("name")] = " ".join(text.strip().rstrip(",").split())
    return entries or " ".join(body.split())


def unconstrained(package: Path) -> list[dict[str, Any]]:
    """For the package's abstract model: each theory symbol its transitions use
    that no assumption mentions, with the transitions and its ``theory_map``
    entry. Empty when the package has no abstract model or refinement yet."""

    manifest = load_inference_manifest(package / "inference.json", require_files=False)
    abstract = manifest.layer("abstract").model if manifest.abstract is not None else None
    if abstract is None or not abstract.is_file():
        return []
    free = free_symbols(abstract.read_text(encoding="utf-8"))
    refinement = manifest.refinement
    entries = (theory_map_entries(refinement.source.read_text(encoding="utf-8"), refinement.map)
               if refinement is not None and refinement.source.is_file() else None)
    found = []
    for symbol, users in free.items():
        if isinstance(entries, dict):
            entry = entries.get(symbol, "no entry")
        elif isinstance(entries, str):
            entry = f"the whole theory_map: {entries}"
        else:
            entry = "no theory_map"
        found.append({"symbol": symbol, "used_in": users,
                      "theory_map": entry if len(entry) <= MAX_ENTRY else entry[:MAX_ENTRY] + " ..."})
    return found
