"""Refinement with ghost state (`inveil infer-run --pipeline ghost`).

The pipeline builds the proof on a chain of models, levels 0..n, under
``levels/<k>/`` in the package. Level 0 is the most abstract; each level adds
concrete state and keeps the state of the level before it as ghost fields, so
the clauses proved there stay meaningful. The last level is the original model
plus ghost fields, delivered through the ghost route (`ghost_protocol`), or,
when level 0 is the original model itself, the baseline.

This module holds what the driver and the checker read mechanically:

- the erasure check of the last level (`erasure_problems`): its ghost
  declarations sit in marked blocks and each ghost assignment is a line of
  its own, marked; removing them leaves the original model byte for byte;
- a level's ``mapping.json`` (`mapping_problems`): which fields are new or
  ghost, and which earlier action each action refines; and, optionally, the
  clauses the agent renamed or split (`clause_map`), through which
  `restore_certificate` carries the level before's certificate over;
- what carries over from the level before (`carry_plan`): the actions whose
  text is unchanged, and the hand proofs of the earlier level by action.
"""

from __future__ import annotations

import os
import re
from collections.abc import Iterable
from typing import Any

from .lean_policy import strip_comments
from .ledger import digest

LEVELS_DIR = "levels"
DESIGN = "design.md"
MODEL = "model.lean"
MODEL_NOTES = "model-notes.md"
INVARIANTS = "invariants.lean"
INFERENCE_NOTES = "inference-notes.md"
MAPPING = "mapping.json"
#: What the migration agent leaves when the level's model must change, with evidence.
MODEL_PROBLEM = "model-problem.md"
#: What the driver hands the model stage about the last migration of this level.
FEEDBACK = "feedback.md"
#: What the driver hands the migration stage from the level before (`carry_plan`).
CARRY = "carry.json"

#: The level and the attempt the stage now running works on, set by the driver.
LEVEL_ENV = "INVEIL_GHOST_LEVEL"
ATTEMPT_ENV = "INVEIL_GHOST_ATTEMPT"

#: A level's kind: an abstract model of its own, the original model with ghost fields (the last level), or the
#: original model itself (level 0 only: the short circuit, close to `direct`).
ABSTRACT, GHOST, ORIGINAL = "abstract", "ghost", "original"
KINDS = (ABSTRACT, GHOST, ORIGINAL)
STUTTER = "stutter"

#: The lines that open and close the block of ghost declarations, and the comment that marks a ghost
#: assignment's line.
BLOCK_BEGIN, BLOCK_END = "-- ghost begin", "-- ghost end"
_MARK = re.compile(r"--\s*ghost\s*$")
_IDENT = r"[^\W\d][\w'.!?]*"
_FIELD = re.compile(rf"^\s*(?:individual|relation|function)\s+({_IDENT})")
#: A definition in a ghost block: a derived `ghost` relation, function or individual, or a `def`/`abbrev`.
_DEFINITION = re.compile(rf"^\s*(?:ghost\s+(?:individual|relation|function)|def|abbrev)\s+({_IDENT})")
_ACTION = re.compile(rf"^(?:@\[[^\]]*\]\s*)?(?:action|procedure|transition)\s+({_IDENT})", re.MULTILINE)


def level_dir(k: int) -> str:
    return f"{LEVELS_DIR}/{k}"


def layer(k: int) -> str:
    """The checker layer of an abstract level: a sketch layer named after it."""
    return f"sketch:level{k}"


def current() -> tuple[int, int]:
    """The level and attempt the driver set for the stage now running (0, 1 when none)."""
    try:
        return int(os.environ.get(LEVEL_ENV, "0")), int(os.environ.get(ATTEMPT_ENV, "1"))
    except ValueError:
        return 0, 1


# ── erasure ─────────────────────────────────────────────────────────────────


def erase(candidate: str, *, with_definitions: bool = False) -> tuple[str, list[str], list[str]]:
    """``candidate`` without its ghost blocks and its marked lines; with the fields the blocks declare and
    the problems found reading the marks. A marked line must assign one of those fields with ``:=``: a
    marked guard, choice or call would be erased with no trace in the original, so it is refused here."""

    kept: list[str] = []
    fields: list[str] = []
    marked: list[tuple[int, str]] = []
    problems: list[str] = []
    defined: list[str] = []
    inside = False
    for number, line in enumerate(candidate.splitlines(keepends=True), 1):
        bare = line.strip()
        if bare == BLOCK_BEGIN:
            if inside:
                problems.append(f"line {number}: a ghost block opens inside another")
            inside = True
            continue
        if bare == BLOCK_END:
            if not inside:
                problems.append(f"line {number}: `{BLOCK_END}` closes no block")
            inside = False
            continue
        if inside:
            code = strip_comments(line)
            if (field := _FIELD.match(code)) is not None:
                fields.append(field.group(1))
            elif (definition := _DEFINITION.match(code)) is not None:
                defined.append(definition.group(1))
            continue
        if _MARK.search(line) and not bare.startswith("--"):
            marked.append((number, line))
            continue
        kept.append(line)
    if inside:
        problems.append("a ghost block is not closed")
    for number, line in marked:
        # Exactly one assignment, to a ghost field: a `;` or a second `:=` would hide an update of an
        # original field behind the mark, and `←` a call.
        code = strip_comments(line)
        assigned = re.match(rf"\s*({_IDENT})\b[^:]*:=", code)
        if (assigned is None or assigned.group(1) not in fields or code.count(":=") != 1
                or any(token in code for token in (";", "←", "<-"))):
            problems.append(f"line {number}: a marked line must be exactly one assignment, with `:=`, to a field "
                            f"of a ghost block, and call no action: `{line.strip()}`")
    return "".join(kept), [*fields, *defined] if with_definitions else fields, problems


def erasure_problems(original: str, candidate: str) -> list[str]:
    """Why ``candidate`` is not ``original`` plus ghost state: problems with its marks, or a text that
    differs from the original once the ghost blocks and the marked lines are removed. Empty when it is.

    A changed field type always fails here: the original declaration is kept byte for byte. Decision 4 of
    the design (an original field re-declared with an abstract type, mapped back by a
    ``prove_on_instantiation`` instance, checked mechanically) is not implemented. TODO: accept such a
    field once that check exists."""

    erased, names, problems = erase(candidate, with_definitions=True)
    code = strip_comments(original)
    # A ghost field or definition named as something of the original would be what the original lines read.
    problems += [f"ghost name `{name}` is the name of something in the original model: rename it"
                 for name in names if re.search(rf"(?<![\w.']){re.escape(name)}(?![\w'])", code)]
    if erased != original:
        lines = original.splitlines(keepends=True)
        after = erased.splitlines(keepends=True)
        at = next((index for index, (a, b) in enumerate(zip(lines, after, strict=False)) if a != b),
                  min(len(lines), len(after)))
        before_line = lines[at].rstrip("\n") if at < len(lines) else "(end of file)"
        after_line = after[at].rstrip("\n") if at < len(after) else "(end of file)"
        problems.append(f"with the ghost blocks and the marked lines removed, the model differs from the original "
                        f"at line {at + 1} of the original: `{before_line}` there, `{after_line}` here. Keep every "
                        "original line as it is (field types included), declare ghost fields and definitions only "
                        f"in `{BLOCK_BEGIN}` … `{BLOCK_END}` blocks, and put each ghost assignment on a line of its "
                        "own ending in `-- ghost`")
    return problems


# ── mapping.json ────────────────────────────────────────────────────────────


def actions(model: str) -> dict[str, str]:
    """The model's actions by name, each its text from its keyword to the next top-level command, comments
    dropped and whitespace collapsed: what `carry_plan` compares."""

    return {name: " ".join(text.split()) for name, text in action_texts(model).items()}


def action_texts(model: str) -> dict[str, str]:
    """The model's actions by name, each its text from its keyword to the next top-level command, comments
    dropped, lines kept."""

    code = strip_comments(model)
    starts = [(m.start(), m.group(1)) for m in _ACTION.finditer(code)]
    # An action ends at the next command at column 0.
    ends = [m.start() for m in re.finditer(r"^\S", code, re.MULTILINE)]
    found: dict[str, str] = {}
    for start, name in starts:
        end = next((at for at in ends if at > start), len(code))
        found[name] = code[start:end]
    return found


#: The words that make an action's branch structure.
_BRANCHING = re.compile(r"(?<![\w.'])(if|else|match|with|\|)(?![\w'])")

UNCHANGED, ADDED, GUARDS, SAME_BRANCHES, RESTRUCTURED = (
    "unchanged", "added assignments and guards", "guards changed", "same branches, other edits",
    "structure changed")


def guards(text: str) -> list[str]:
    """An action text's guards (its `require` and `assume` lines), whitespace collapsed, in order."""
    found = [" ".join(line.split()) for line in text.splitlines()]
    return [line for line in found if line.startswith(("require ", "assume "))]


def guard_changes(previous: str, now: str) -> dict[str, list[str]]:
    """The guards ``previous`` had that ``now`` lacks, and those ``now`` adds; empty when they are the same."""
    before, after = guards(previous), guards(now)
    found = {"removed": [g for g in before if g not in after], "added": [g for g in after if g not in before]}
    return {key: value for key, value in found.items() if value}


def action_change(previous: str, now: str, new_fields: Iterable[str]) -> str:
    """A hint, never a gate, of how an action changed from ``previous`` to ``now`` (`action_texts`), for
    whoever repairs its earlier proof: `UNCHANGED`; `ADDED` when dropping the lines that assign a field new
    at this level and the `require` lines the earlier text did not have leaves the earlier text (the proof
    is likely edited); with the same if/match skeleton, `GUARDS` when a guard (`require`, `assume`) changed,
    which is what most often breaks an earlier proof, else `SAME_BRANCHES`; else `RESTRUCTURED` (the proof
    is likely rewritten), which is also the answer whenever it is unclear."""

    def normal(text: str) -> str:
        return " ".join(text.split())

    if normal(previous) == normal(now):
        return UNCHANGED
    fields = set(new_fields)
    old_lines = {normal(line) for line in previous.splitlines()}
    kept = []
    for line in now.splitlines():
        bare = normal(line)
        assigned = re.match(rf"({_IDENT})\b[^:]*:=", bare)
        if assigned is not None and assigned.group(1) in fields and line.count(":=") == 1:
            continue  # An assignment of a field this level adds.
        if bare.startswith("require ") and bare not in old_lines:
            continue  # A guard this level adds.
        kept.append(line)
    if normal("\n".join(kept)) == normal(previous):
        return ADDED
    if _BRANCHING.findall(previous) == _BRANCHING.findall(now):
        return GUARDS if guard_changes(previous, now) else SAME_BRANCHES
    return RESTRUCTURED


def mapping_problems(mapping: dict[str, Any], *, k: int, model: str, previous: str | None) -> list[str]:
    """The model stage's part of a level's mapping: its kind, and each action of the level mapped to an
    action of the level before or to a stutter. ``previous``: the model of level k-1 (None at level 0)."""

    problems: list[str] = []
    if mapping.get("level") != k:
        problems.append(f"`level` must be {k}")
    kind = mapping.get("kind")
    if kind not in KINDS:
        problems.append(f"`kind` must be one of {', '.join(KINDS)}")
    elif kind == ORIGINAL and k != 0:
        problems.append("only level 0 may be the original model; a later last level is `ghost`")
    state = mapping.get("state", {})
    if not isinstance(state, dict) or any(not isinstance(state.get(key, []), list) for key in ("new", "ghost")):
        problems.append("`state` must hold the lists `new` and `ghost` (and `functions`, an object)")
    if previous is None:
        return problems
    now, before = actions(model), actions(previous)
    mapped = mapping.get("actions")
    if not isinstance(mapped, dict):
        return [*problems, "`actions` must map each action of this level to one of the level before, or to "
                           f"\"{STUTTER}\""]
    for name in now:
        target = mapped.get(name)
        if target is None:
            problems.append(f"action `{name}` is not mapped")
        elif target != STUTTER and target not in before:
            problems.append(f"action `{name}` maps to `{target}`, which level {k - 1} does not have")
    problems += [f"`actions` names `{name}`, which this level does not have" for name in mapped if name not in now]
    return problems


def clause_map(mapping: dict[str, Any]) -> tuple[dict[str, list[str]], list[str]]:
    """The clauses a level renamed or split, from its mapping's optional ``clauses``
    (``{"A": ["B"], "E": ["F", "G", "H"]}``: A became B, E was split into F, G, H), and warnings about the
    entries that cannot be read, which are left out. A clause it does not name keeps its name, or is gone.
    `restore_certificate` carries the level before's certificate through it; nothing requires it."""

    given = mapping.get("clauses")
    if given is None:
        return {}, []
    if not isinstance(given, dict):
        return {}, ['`clauses` is a map from an old clause to the clauses that replace it, '
                    'like {"E": ["F", "G"]}; it was ignored']
    found: dict[str, list[str]] = {}
    warnings: list[str] = []
    for name, parts in given.items():
        if isinstance(parts, list) and parts and all(isinstance(part, str) and part for part in parts):
            found[name] = list(dict.fromkeys(parts))
        else:
            warnings.append(f"`clauses.{name}` should list the clauses that replace it, like [\"F\", \"G\"]; "
                            "it was ignored")
    return found, warnings


# ── carrying over ───────────────────────────────────────────────────────────


def safeties(model: str) -> dict[str, str]:
    """The model's safety properties: each name, with its formula (comments dropped, whitespace collapsed)."""
    code = strip_comments(model)
    found: dict[str, str] = {}
    for match in re.finditer(rf"(?<![\w.'])safety\s*\[\s*({_IDENT})\s*\]", code):
        end = re.search(r"^\S", code[match.end():], re.MULTILINE)
        found[match.group(1)] = " ".join(code[match.end():match.end() + (end.start() if end else len(code))].split())
    return found


_DERIVE = re.compile(r"derive\s*\[\s*([^\]\s]+)\s*\]\s*from\s*\[([^\]]*)\]")
_CLAUSE_START = re.compile(r"^(?:trusted\s+)?invariant(?![\w'])|^derive(?![\w'])", re.MULTILINE)


def seed(clauses: str, *, before: str, now: str) -> tuple[str, dict[str, Any]]:
    """Level k-1's clause file ``clauses`` made a start for level k, whose model is ``now`` (level k-1's is
    ``before``): a derivation whose target or a source is neither a clause of the file nor a safety property
    of level k is dropped, unless its target is a safety property of level k-1 that level k states with the
    same formula under another name: then it is derived under that name. With what was dropped or retargeted."""

    names = {m.group(1) for m in re.finditer(rf"(?:^|\n)\s*(?:trusted\s+)?invariant\s*\[\s*({_IDENT})\s*\]",
                                               strip_comments(clauses))}
    safety_now, safety_before = safeties(now), safeties(before)
    same_formula = {name: next((other for other, text in safety_now.items() if text == formula), None)
                    for name, formula in safety_before.items()}
    starts = [m.start() for m in _CLAUSE_START.finditer(clauses)]
    pieces: list[str] = []
    dropped: list[str] = []
    retargeted: dict[str, str] = {}
    at = 0
    for index, start in enumerate(starts):
        end = starts[index + 1] if index + 1 < len(starts) else len(clauses)
        piece = clauses[start:end]
        derive = _DERIVE.match(piece)
        if derive is not None:
            target = derive.group(1)
            sources = [s.strip() for s in derive.group(2).split(",") if s.strip()]
            known = names | set(safety_now)
            if target not in known and same_formula.get(target) is not None:
                retargeted[target] = str(same_formula[target])
                piece = piece[:derive.start(1)] + retargeted[target] + piece[derive.end(1):]
                target = retargeted[target]
            if target not in known or any(source not in known for source in sources):
                dropped.append(" ".join(derive.group(0).split()))
                pieces.append(clauses[at:start])
                at = end
                continue
        pieces.append(clauses[at:start] + piece)
        at = end
    pieces.append(clauses[at:])
    return "".join(pieces), {**({"dropped_derivations": dropped} if dropped else {}),
                             **({"retargeted_derivations": retargeted} if retargeted else {})}



def carry_plan(mapping: dict[str, Any], *, model: str, previous: str,
               proofs: Iterable[dict[str, Any]], new_fields: Iterable[str] = ()) -> dict[str, Any]:
    """What the migration of a level starts from: per action of the level, the action of the level before
    it refines, whether its text is unchanged (`action_sha` equal), and the earlier level's hand proofs of
    that action (``proofs``: the earlier layer's ``proof`` rows of the results table). A goal of an
    unchanged action over a kept clause is the earlier goal: its proof is the first thing to try."""

    now, before = actions(model), actions(previous)
    raw_now, raw_before = action_texts(model), action_texts(previous)
    by_action: dict[str, list[dict[str, Any]]] = {}
    for row in proofs:
        if isinstance(row.get("action"), str) and isinstance(row.get("file"), str):
            entry = {"clause": row.get("target"), "file": row["file"]}
            if entry not in by_action.setdefault(row["action"], []):
                by_action[row["action"]].append(entry)
    plan: dict[str, Any] = {}
    given = mapping.get("actions")
    mapped: dict[str, Any] = given if isinstance(given, dict) else {}
    for name, text in now.items():
        refines = mapped.get(name, STUTTER)
        old = before.get(refines)
        change = (action_change(raw_before[refines], raw_now[name], new_fields) if old is not None
                  else RESTRUCTURED if refines != STUTTER else "new (refines a stutter)")
        earlier = by_action.get(refines, []) if old is not None else []
        guarded = guard_changes(raw_before[refines], raw_now[name]) if old is not None else {}
        # Empty fields are left out: a large model has many actions.
        plan[name] = {"refines": refines, "change": change, "action_sha": digest(text.encode()),
                      **({"guards": guarded} if guarded else {}), **({"earlier_proofs": earlier} if earlier else {})}
    unchanged = sorted(name for name, entry in plan.items() if entry["change"] == UNCHANGED)
    # The page to read first: per action, what it refines, how it changed, how many earlier proofs it has
    # (`restore_certificate` adds the goals still open).
    summary = {name: {"refines": entry["refines"], "change": entry["change"],
                      **({"earlier_proofs": len(entry["earlier_proofs"])} if entry.get("earlier_proofs") else {})}
               for name, entry in plan.items()}
    return {"summary": summary, "unchanged": unchanged,
            "changed": sorted(name for name in plan if name not in unchanged), "actions": plan}
