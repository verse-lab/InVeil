"""Compact Lean diagnostics while retaining the goals needed to continue a proof."""

from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable, Collection
from dataclasses import dataclass

#: Upper bound for subprocess output previews used by proof and lemma builds.
MESSAGE_CHARS = 30_000
_HYPOTHESIS = re.compile(r"((?:(?:«[^»]+»|[^\s:⊢()\[\]{}]+) )+):(?: |$)")
_NAME = re.compile(r"«[^»]+»|[\w✝][\w'!?✝]*")
_CONTEXT = re.compile(r"(?:[\w.]+\.)?(?:Type|Sort|DecidableEq|Inhabited|Nonempty|CanonicalField|\w*_EnumClass)\b")
_UNVEIL_NAMED = re.compile(
    r"\bunveil_named\b(?:\s*\[([^\]]*)\])?(?:\s*\(\s*assumptions\s*:=\s*\[([^\]]*)\]\s*\))?"
)
_TYPE_MISMATCH_SECTIONS = re.compile(r"^(has type|but is expected to have type)$", re.MULTILINE)
_GOAL_LIMIT = 2
_HYPOTHESIS_LIMIT = 6
#: Goals whose conclusions differ only in this many names (or literals) fold into one (`compact`'s ``fold``).
_FOLD_NAMES = 2
_TERM_TOKEN = re.compile(r"«[^»]+»|[\w'✝.]+|\S")
#: `abbreviate` names a parenthesised subterm of at least this many characters that occurs more than once.
ABBREVIATE_CHARS = 40
_ABBREVIATIONS = 8


@dataclass
class Block:
    """One block of a goal state: ``hypothesis`` (with its ``names``), ``target`` or ``other``."""

    kind: str
    lines: list[str]
    names: tuple[str, ...] = ()

    @property
    def text(self) -> str:
        return "\n".join(self.lines)

    def type_text(self) -> str:
        """A hypothesis's type, as printed (its lines after ``names :``)."""

        head = self.lines[0].split(" :", 1)[1] if " :" in self.lines[0] else ""
        return "\n".join([head, *self.lines[1:]]).strip()


def parse(text: str) -> list[Block]:
    """``text`` as blocks (see the module docstring); every line is in one of them, in order."""

    blocks: list[Block] = []
    for line in text.split("\n"):
        if not line.strip():
            blocks.append(Block("blank", [line]))
        elif line[:1].isspace() and blocks and blocks[-1].kind != "blank":
            blocks[-1].lines.append(line)
        elif line.startswith("⊢"):
            blocks.append(Block("target", [line]))
        elif match := _HYPOTHESIS.match(line):
            blocks.append(Block("hypothesis", [line], tuple(re.findall(r"«[^»]+»|[^ ]+", match.group(1)))))
        else:
            blocks.append(Block("other", [line]))
    return blocks


def has_target(text: str) -> bool:
    """Whether ``text`` holds a goal: a line that starts with ``⊢``."""

    return text.startswith("⊢") or "\n⊢" in text


def is_omega(text: str) -> bool:
    """Lean's counterexample and its atom legend belong to the same diagnostic."""
    return any(line.lstrip().startswith("omega could not prove the goal:")
               or ": error: omega could not prove the goal:" in line for line in text.splitlines()[:2])


def priority(texts: list[str], limit: int) -> list[int]:
    """Keep the first diagnostic and favor complete goals and arithmetic counterexamples."""
    order = sorted(range(len(texts)), key=lambda i: (
        i != 0, not is_omega(texts[i]), not has_target(texts[i]), i))
    return sorted(order[:limit])


#: The first line of `grind`'s failure report (asserted facts, equivalence classes, thresholds reached), which
#: proof attempts get as plain text (`VeilHarness/PlainGrind.lean`).
GRIND_REPORT = "[grind] Goal diagnostics"
#: The first lines of the other blocks that `grind +verbose` prints after its report: the issues it met and its
#: global counters.
GRIND_EXTRAS = ("[grind] Issues", "[grind] Diagnostics")


def grind_report(text: str) -> str:
    """Of a grind report, the thresholds that stopped `grind` (its `[limits]` section), or a note that it reached
    none, and one line naming the kinds of the other sections (`facts`, `eqc`, `cases`, …).

    The other sections (asserted facts, equivalence classes, case splits, patterns) run to megabytes on a goal
    that holds every action of a model, and a few kilobytes even when shortened; the thresholds say which bound
    stopped `grind` in about a hundred characters. The whole report is in the attempt's details file, and in
    the reply with ``show="all"``."""

    rows = text.splitlines()
    sections: list[list[str]] = []
    for row in rows[1:]:
        if row.startswith("  [") and not row.startswith("   "):
            sections.append([row])
        elif sections:
            sections[-1].append(row)
    out = [rows[0]]
    left_out: dict[str, None] = {}
    for header, *body in sections:
        if header.startswith("  [limits]"):
            out.extend([header, *body])
        else:
            left_out[header.strip()[1:].split("]", 1)[0]] = None
    if len(out) == 1:
        out.append("  (no threshold reached)")
    if left_out:
        out.append(f"  … left out: {', '.join(left_out)}")
    return "\n".join(out)


def preview(text: str, *, lines: int = 8, chars: int = 900) -> str:
    """A bounded preview for ordinary text. Goal targets and omega use their own rendering."""
    rows = text.splitlines()
    if len(rows) > lines:
        half = lines // 2
        rows = [*rows[:half], f"… {len(rows) - lines} lines omitted …", *rows[-half:]]
    text = "\n".join(rows)
    if len(text) > chars:
        half = chars // 2
        text = f"{text[:half]}… {len(text) - 2 * half} characters omitted …{text[-half:]}"
    return text


def _context(block: Block) -> bool:
    # State and theory fields (`st.x`, `th.y`) are signatures, like the sorts and instances.
    return (block.names == ("th",) or any(name.startswith("instNonempty") for name in block.names)
            or bool(block.names) and all(name.startswith(("st.", "th.")) for name in block.names)
            or bool(_CONTEXT.match(block.type_text())))


def _goal(hypotheses: list[Block], target: Block, previous: dict[tuple[str, ...], str],
          references: set[str], show: Collection[str]) -> list[str]:
    # In a Lean context, the type of a local can only refer to earlier locals.
    needed = references | set(_NAME.findall(target.text))
    important: set[int] = set()
    other: list[int] = []
    explicit: set[int] = set()
    omitted: list[str] = []
    shared: list[str] = []
    context = 0
    assumptions: int | None = None
    for i in reversed(range(len(hypotheses))):
        hyp = hypotheses[i]
        names = set(hyp.names)
        if names.intersection(show) or ("context" in show and _context(hyp)):
            explicit.add(i)
        elif _context(hyp):
            context += 1
            continue
        elif hyp.names == ASSUMPTIONS:
            assumptions = i
            continue
        elif previous.get(hyp.names) == hyp.text:
            shared.extend(reversed(hyp.names))
            continue
        elif needed.intersection(names) and len(important) < _HYPOTHESIS_LIMIT:
            important.add(i)
        elif all(not (name.startswith("h_") or name.rstrip("✝") == "has") for name in names):
            other.append(i)
            continue
        else:
            omitted.extend(reversed(hyp.names))
            continue
        needed.update(_NAME.findall(hyp.type_text()))

    room = _HYPOTHESIS_LIMIT - len(important)
    selected = explicit | important | set(other[:room])
    for i in other[room:]:
        omitted.extend(hypotheses[i].names)
    rows = [f"… {context} context declarations omitted"] if context else []
    for label, hidden in (("unchanged hypotheses", shared), ("other hypotheses", omitted)):
        if hidden:
            rows.append(f"… {label} ({len(hidden)}): {preview(', '.join(reversed(hidden)), chars=280)}")
    for i in sorted(selected | ({assumptions} if assumptions is not None else set())):
        hyp = hypotheses[i]
        rows.append(assumptions_row(hyp) if i == assumptions else
                    hyp.text if i in explicit else preview(" ".join(hyp.text.split()), chars=240))
    return rows


_AUTO_HYP = re.compile(r"h(?:_\d+)?")
_HAVE = re.compile(r"\bhave\s+(«[^»]+»|[\w'!?✝]+)\s*(?::(?![=])\s*(.*?))?\s*:=", re.S)
_AT = re.compile(rf"\bat\s+(\*|(?:{_NAME.pattern})(?:[ \t]+(?:{_NAME.pattern}))*)")
_STRUCTURAL_TACTIC = re.compile(r"\b(?:subst(?:_vars|_eqs)?|cases|rcases|rintro|obtain|induction|split)\b")
_TAG_VALUE = re.compile(r"([\w'✝]+) [\w.']+ = \d+")
_TAG_MAP = re.compile(r"List\.map ([\w'✝]+) .+ = List\.range' .+")
_LEAF_LIMIT = 16


@dataclass
class ProofScope:
    """Layer declarations and source evidence up to the diagnostic or probe point."""

    clauses: set[str]
    mentioned_clauses: set[str]
    assumptions: set[str]
    body: dict[str, tuple[int, str]]
    rewrites: dict[str, int]
    contradictions: set[str]
    introduced: set[str]
    structural_line: int = 0

    @classmethod
    def read(cls, proof: str, clauses: Collection[str]) -> ProofScope:
        layer = {f"h_{name}" for name in clauses}
        scope = cls(layer, layer.intersection(_NAME.findall(proof)), set(), {}, {}, set(), set())
        for selected, assumptions in _UNVEIL_NAMED.findall(proof):
            selected_names = {f"h_{n}" for n in _NAME.findall(selected)}
            scope.clauses.update(selected_names)
            scope.mentioned_clauses.update(selected_names)
            scope.assumptions.update(f"h_{n}" for n in _NAME.findall(assumptions))
        for names in re.findall(r"\b(?:intro|rintro|obtain)\s+([^:=;|\n]+)", proof):
            scope.introduced.update(_NAME.findall(names))
        for match in _HAVE.finditer(proof):
            name, annotation = match.groups()
            scope.body[name] = proof.count("\n", 0, match.start()) + 1, annotation or ""
        for location in _AT.finditer(proof):
            line = proof.count("\n", 0, location.start()) + 1
            names = ["*"] if location[1] == "*" else _NAME.findall(location[1])
            scope.rewrites.update(dict.fromkeys(names, line))
        for line, row in enumerate(proof.splitlines(), 1):
            if _STRUCTURAL_TACTIC.search(row):
                scope.structural_line = line
            if re.search(r"\bsimp_all\b", row):
                scope.rewrites["*"] = max(scope.rewrites.get("*", 0), line)
            scope.contradictions.update(re.findall(r"\bby_contra!?\s+([\w'✝]+)", row))
        return scope


def _enum_tags(hypotheses: list[Block]) -> set[int]:
    """Require the enumeration certificate before suppressing a Nat-valued function or its equations."""
    maps: dict[str, list[int]] = {}
    values: dict[str, list[int]] = {}
    functions = {}
    for i, hyp in enumerate(hypotheses):
        ty = " ".join(hyp.type_text().split())
        if match := _TAG_MAP.fullmatch(ty):
            maps.setdefault(match[1], []).append(i)
        elif match := _TAG_VALUE.fullmatch(ty):
            values.setdefault(match[1], []).append(i)
        elif re.fullmatch(r"[\w.']+ → (?:Nat|ℕ)", ty):
            functions.update(dict.fromkeys(hyp.names, i))
    return {i for name in maps.keys() & values.keys() & functions.keys()
            for i in [functions[name], *maps[name], *values[name]]}


def _negated_goal(hypotheses: list[Block], scope: ProofScope, grind: bool, target: Block) -> tuple[int | None, str]:
    """An explicit by_contra binder, or the last anonymous premise in a grind refutation.

    A text diagnostic has no provenance for an anonymous premise. Mark that choice as inferred.
    """
    if target.text == "⊢ False":
        for i in reversed(range(len(hypotheses))):
            if scope.contradictions.intersection(hypotheses[i].names):
                return i, "  ← negated goal"
        if grind:
            named = scope.body.keys() | scope.clauses | scope.assumptions
            for i in reversed(range(len(hypotheses))):
                names = hypotheses[i].names
                if len(names) == 1 and names[0] not in named and _AUTO_HYP.fullmatch(names[0]):
                    return i, "  ← negated goal (inferred)"
    return None, ""


def _leaf_goal(hypotheses: list[Block], target: Block, previous: dict[tuple[str, ...], str],
               scope: ProofScope, show: Collection[str], brief: bool, grind: bool,
               expanded: dict[str, tuple[str, str]]) -> list[str]:
    def display(hyp: Block, row: str) -> str:
        # Keep the raw type too: two different long types can have identical previews.
        entry = (hyp.text, row)
        if all(expanded.get(name) == entry for name in hyp.names):
            return f"{' '.join(hyp.names)} (same as above)"
        expanded.update(dict.fromkeys(hyp.names, entry))
        return row

    named = scope.body.keys() | scope.clauses | scope.assumptions
    # Lean groups adjacent locals of the same type. Classify each name separately
    # when the group contains a clause, a body fact or a requested hypothesis.
    split = named | set(show) | scope.contradictions
    separated: list[Block] = []
    for hyp in hypotheses:
        if len(hyp.names) > 1 and split.intersection(hyp.names):
            separated.extend(Block("hypothesis", [f"{name} : {hyp.type_text()}"], (name,)) for name in hyp.names)
        else:
            separated.append(hyp)
    hypotheses = separated
    enums = _enum_tags(hypotheses)
    sorts = {"Nat", "ℕ", "Int", "ℤ", "Bool", "Fin", "List", "Finset", "Option"}
    sorts.update(name for hyp in hypotheses if hyp.type_text().startswith(("Type", "Sort")) for name in hyp.names)
    variables = {name for hyp in hypotheses if hyp.type_text().partition(" ")[0] in sorts for name in hyp.names}
    locals_ = variables | scope.introduced
    target_names = set(_NAME.findall(target.text))
    needed = target_names.copy()
    dependencies = set()
    for i in reversed(range(len(hypotheses))):
        hyp = hypotheses[i]
        if needed.intersection(hyp.names):
            dependencies.add(i)
            needed.update(_NAME.findall(hyp.type_text()))
    negated, marker = _negated_goal(hypotheses, scope, grind, target)
    groups: dict[str, list[str]] = {}
    rows: list[str] = []
    unmentioned_clauses = 0
    ranked: list[tuple[int, int, int, str]] = []
    context = 0
    for i, hyp in enumerate(hypotheses):
        names = set(hyp.names)
        name = hyp.names[0]
        ty = hyp.type_text()
        mark = marker if i == negated else ""
        if names.intersection(show) or ("context" in show and _context(hyp)):
            rows.append(display(hyp, hyp.text + mark))
        elif mark:
            ranked.append((0, 0, i, preview(" ".join(hyp.text.split()), chars=360) + mark))
        elif name in named:
            line, declared = scope.body.get(name, (0, ""))
            rewrite = max(scope.rewrites.get(name, 0), scope.rewrites.get("*", 0))
            if line:
                # Structural tactics can change dependent body facts. Only explicit
                # locations and whole-context rewrites request expansion of layer clauses.
                rewrite = max(rewrite, scope.structural_line)
            same_type = bool(declared) and declared.split() == ty.split()
            if rewrite and rewrite >= line:
                trivial = re.fullmatch(r"(?:∀ [^,]+,\s*)*[(\s]*True(?:[)\s]*∧[(\s]*True)*[)\s]*", ty)
                status = "current type"
                if trivial:
                    status = "trivial"
                elif scope.rewrites.get(name) == rewrite and declared and not same_type:
                    status = "changed"
                rows.append(display(hyp, f"{hyp.text}  ← {status} after line {rewrite}"))
            elif line and same_type:
                groups.setdefault("body", []).append(f"{name} (line {line}, unchanged)")
            elif line:
                rows.append(display(hyp, hyp.text))
            elif brief and name in scope.clauses and name not in scope.mentioned_clauses:
                unmentioned_clauses += 1
            else:
                group = "clauses" if name in scope.clauses else "assumptions"
                groups.setdefault(group, []).extend(hyp.names)
        elif i in enums:
            groups.setdefault("enum tags omitted", []).extend(hyp.names)
        elif _context(hyp):
            context += 1
        elif hyp.names == ASSUMPTIONS:
            if not brief:
                rows.append(assumptions_row(hyp))
        else:
            shared = locals_.intersection(_NAME.findall(ty)) | (names & locals_)
            overlap = len(shared & target_names)
            if (not overlap and i not in dependencies and previous.get(hyp.names) == hyp.text
                    and all(n in expanded and expanded[n][0] == hyp.text for n in hyp.names)):
                groups.setdefault("unchanged hypotheses", []).extend(hyp.names)
            else:
                ranked.append((overlap, len(shared), i, preview(" ".join(hyp.text.split()), chars=360)))
    ranked.sort(key=lambda item: (item[2] != negated, item[2] not in dependencies, -item[0], -item[1]))
    selected = ranked[:_LEAF_LIMIT]
    # Put local declarations ahead of their uses, then order facts by relevance.
    selected.sort(key=lambda item: not bool(variables.intersection(hypotheses[item[2]].names)))
    rows.extend(display(hypotheses[i], row) for _, _, i, row in selected)
    for _, _, i, _ in ranked[_LEAF_LIMIT:]:
        groups.setdefault("other hypotheses", []).extend(hypotheses[i].names)
    head = [f"… {context} context declarations omitted"] if context and not brief else []
    if unmentioned_clauses:
        head.append(f"… {unmentioned_clauses} unmentioned clause{'s' if unmentioned_clauses != 1 else ''}")
    return head + [f"… {group} ({len(items)}): {preview(', '.join(items), chars=400)}"
                   for group, items in groups.items()] + rows


#: The hypothesis that holds a goal's model assumptions when the proof names none (``unveil_named``
#: without ``(assumptions := [...])``).
ASSUMPTIONS = ("has",)
_BINDER = re.compile(r"(?:∀|∃!?|fun|λ)\s")


def conjuncts(text: str) -> int:
    """How many conjuncts the proposition ``text`` (as Lean prints it) has at its top level: Lean prints
    ``A ∧ B ∧ C`` without parentheses and any binder (``∀ x, …``) as the last conjunct, which takes the rest."""
    depth, count, start = 0, 1, 0
    for at, char in enumerate(text):
        if char in "([{⟨":
            depth += 1
        elif char in ")]}⟩":
            depth -= 1
        elif char == "∧" and depth == 0:
            if _BINDER.match(text[start:at].strip() + " "):
                break
            count += 1
            start = at + 1
    return count


_ASSUMPTIONS_ROW = re.compile(r"<(\d+) model assumptions?; name them")
#: The most characters of assumption names `name_assumptions` writes into one row.
ASSUMPTION_NAMES_CHARS = 1_500


def name_assumptions(text: str, names: list[str]) -> str:
    """``text`` with each `assumptions_row` naming and counting the model's assumptions (``names``, as the model
    declares them), the names cut to about `ASSUMPTION_NAMES_CHARS` characters."""
    if not names:
        return text
    shown: list[str] = []
    for name in names:
        if shown and len(", ".join([*shown, name])) > ASSUMPTION_NAMES_CHARS:
            break
        shown.append(name)
    listed = ", ".join(shown) + (f", … {len(names) - len(shown)} more" if len(shown) < len(names) else "")
    # Counted as the model declares them: Lean's conjunction can have fewer parts (an assumption it simplified).
    count = len(names)
    return _ASSUMPTIONS_ROW.sub(f"<{count} model assumption{'s' if count != 1 else ''}: {listed}; name them", text)


def assumptions_row(hyp: Block) -> str:
    """The `ASSUMPTIONS` hypothesis, by its number of assumptions instead of their text."""
    count = conjuncts(hyp.type_text())
    return (f"{hyp.names[0]} : <{count} model assumption{'s' if count != 1 else ''}; "
            "name them with (assumptions := [...])>")


def compact(text: str, *, proof: str = "", show: Collection[str] | str = (), fold: bool = False,
            last: dict | None = None, brief: bool = False, clauses: Collection[str] | None = None) -> str:
    """Keep full conclusions, with abbreviated hypotheses and repeated conclusions folded.

    With ``fold``, goals whose conclusions are the same up to at most `_FOLD_NAMES` names are
    shown once, with how many there are; otherwise the goals after the first two are counted.
    ``last``, shared across calls (start it as ``{}``), carries the previous goal shown from one
    message to the next. Proof attempts and probes also remember the last row actually displayed
    for each hypothesis in this reply, including its type and annotations.

    ``brief`` (beam_probe's view) shows the hypotheses as `_leaf_goal` does, and folds copies in each
    conclusion (`fold_copies`)."""
    text = text.rstrip()
    if show == "all" or is_omega(text):
        return text
    # Lean prints a trace node of an interactive message as a bare `(trace)`: it carries nothing here.
    text = "\n".join(line for line in text.split("\n") if line.strip() != "(trace)")
    if not has_target(text):
        short = preview(text)
        if short != text:
            sections = _TYPE_MISMATCH_SECTIONS.split(text, maxsplit=2)
            if len(sections) == 5:
                term, actual_label, actual, expected_label, expected = sections
                return "\n".join((preview(term.rstrip(), lines=2, chars=260),
                                  actual_label, preview(actual.strip("\n"), lines=2, chars=260),
                                  expected_label, preview(expected.strip("\n"), lines=2, chars=260)))
        return short

    blocks = parse(text)
    scope = ProofScope.read(proof, clauses or ()) if brief or clauses is not None else None
    references = set(_NAME.findall(proof))
    # Lean prints the selected clauses and model assumptions with the h_ prefix.
    for clauses, assumptions in _UNVEIL_NAMED.findall(proof):
        references.update(f"h_{name}" for name in _NAME.findall(f"{clauses} {assumptions}"))
    # Each goal's blocks, up to and including its conclusion; then what follows the last one.
    segments: list[list[Block]] = []
    tail: list[Block] = []
    for block in blocks:
        tail.append(block)
        if block.kind == "target":
            segments.append(tail)
            tail = []
    out: list[str] = []
    if last is None:
        last = {}
    last.setdefault("hypotheses", {})
    last.setdefault("target", "")

    def render(segment: list[Block]) -> None:
        hypotheses: list[Block] = []
        for block in segment:
            if block.kind == "hypothesis":
                hypotheses.append(block)
            elif block.kind == "target":
                if scope is None:
                    out.extend(_goal(hypotheses, block, last["hypotheses"], references, show))
                else:
                    case = case_name(segment) or ""
                    grind = bool(re.search(r"(?:^|\.)grind(?:\.|$)", case))
                    if grind and (path := re.search(r"(?:^|\.)grind((?:\.[1-9]\d*)+)$", case)):
                        # Grind returns its first stuck leaf in constructor order. Earlier
                        # sibling subtrees closed, and each may contain more than one leaf.
                        closed = sum(int(index) - 1 for index in path[1].split(".")[1:])
                        if closed:
                            out.append(f"At least {closed} earlier grind leaves closed")
                    out.extend(_leaf_goal(hypotheses, block, last["hypotheses"], scope, show, brief, grind,
                                          last.setdefault("expanded", {})))
                target = block.text
                if target == last["target"]:
                    out.append("⊢ (same conclusion as previous goal)")
                elif brief:
                    out.append(fold_copies(target))
                else:
                    out.append(target)
                last["target"] = target
                last["hypotheses"] = {hyp.names: hyp.text for hyp in hypotheses}
                hypotheses.clear()
            elif block.kind == "other":
                out.extend(hyp.text for hyp in hypotheses)
                hypotheses.clear()
                if block.text.startswith(GRIND_REPORT):
                    out.append(grind_report(block.text))
                elif block.text.startswith(GRIND_EXTRAS):
                    out.append(f"{block.text.splitlines()[0]} … (left out)")
                else:
                    out.append(preview(block.text, lines=4))
        out.extend(hyp.text for hyp in hypotheses)

    # `show` chooses goals too: "goals" every one, "case <name>" the goals with that case tag.
    cases = {entry[5:].strip() for entry in show if entry.startswith("case ")}
    if "goals" in show:
        for segment in segments:
            render(segment)
    elif fold:
        groups = _fold_groups([segment[-1].text for segment in segments])
        for group in groups[:_GOAL_LIMIT]:
            render(segments[group[0]])
            if len(group) > 1:
                out.append(f"… {len(group) - 1} more goals with this conclusion, up to at most "
                           f"{_FOLD_NAMES} names (their hypotheses may differ)")
        rest = [i for group in groups[_GOAL_LIMIT:] for i in group]
        if rest:
            _rest(segments, rest, cases, render, out, f"more goals with {len(groups) - _GOAL_LIMIT} other conclusions")
            return "\n".join(out)
    else:
        for segment in segments[:_GOAL_LIMIT]:
            render(segment)
        if len(segments) > _GOAL_LIMIT:
            _rest(segments, list(range(_GOAL_LIMIT, len(segments))), cases, render, out, "more goals")
            return "\n".join(out)
    render(tail)
    return "\n".join(out)


def case_name(segment: list[Block]) -> str | None:
    """The case tag of one goal (its ``case <name>`` line), if Lean printed one."""
    for block in segment:
        if block.kind == "other" and block.lines[0].startswith("case "):
            return block.lines[0][5:].strip()
    return None


def _rest(segments: list[list[Block]], rest: list[int], cases: set[str],
          render: Callable[[list[Block]], None], out: list[str], what: str) -> None:
    """The goals left out by the goal limit: those whose case ``show`` names, rendered; one line for the others,
    with their case tags, so that a later call can ask for them."""
    hidden = []
    for i in rest:
        name = case_name(segments[i])
        if name is not None and name in cases:
            render(segments[i])
        else:
            hidden.append(name)
    if hidden:
        named = [name for name in hidden if name is not None]
        tags = f" (cases {preview(', '.join(named), chars=280)})" if named else ""
        out.append(f"… {len(hidden)} {what}{tags}"
                   + '; show=["case <name>"] or ["goals"] shows them, ["all"] Lean\'s full text')


def _same_up_to_names(first: list[str], second: list[str]) -> bool:
    """Whether two token lists differ only by replacing at most `_FOLD_NAMES` distinct tokens."""

    return (len(first) == len(second)
            and len({pair for pair in zip(first, second, strict=True) if pair[0] != pair[1]}) <= _FOLD_NAMES)


def _fold_groups(targets: list[str]) -> list[list[int]]:
    """``targets``' indices grouped by near-identical conclusion (`_same_up_to_names`), each group
    led by its first member, in order of first appearance."""

    groups: list[tuple[list[str], list[int]]] = []
    for index, target in enumerate(targets):
        tokens = _TERM_TOKEN.findall(target)
        for leader, members in groups:
            if _same_up_to_names(leader, tokens):
                members.append(index)
                break
        else:
            groups.append((tokens, [index]))
    return [members for _, members in groups]


def _parenthesised(text: str) -> list[tuple[int, int]]:
    """The spans of balanced ``( … )`` groups in ``text``."""

    stack: list[int] = []
    spans: list[tuple[int, int]] = []
    for index, char in enumerate(text):
        if char == "(":
            stack.append(index)
        elif char == ")" and stack:
            spans.append((stack.pop(), index + 1))
    return spans


def abbreviate(texts: list[str]) -> tuple[list[str], dict[str, str]]:
    """``texts`` with each long parenthesised subterm that occurs more than once across them
    (compared without line breaks and indentation) replaced by a name, ``$t1``, ``$t2``, …, and
    what each name stands for. The subterm saving the most characters is named first; a later
    name may also shorten what an earlier one stands for."""

    legend: dict[str, str] = {}
    pool = list(texts)
    for number in range(1, _ABBREVIATIONS + 1):
        found: dict[str, list[tuple[int, int, int]]] = {}
        for which, text in enumerate(pool):
            for start, end in _parenthesised(text):
                term = " ".join(text[start:end].split())
                if len(term) >= ABBREVIATE_CHARS:
                    found.setdefault(term, []).append((which, start, end))
        repeated = [term for term, places in found.items() if len(places) > 1]
        if not repeated:
            break
        term = max(repeated, key=lambda candidate: len(candidate) * (len(found[candidate]) - 1))
        name = f"$t{number}"
        # Identical balanced groups never overlap, so replacing from the end keeps the other spans valid.
        for which, start, end in sorted(found[term], reverse=True):
            pool[which] = pool[which][:start] + name + pool[which][end:]
        pool.append(term)
        legend[name] = term
    # The pool is the texts, then what each name stands for, in order.
    return pool[:len(texts)], dict(zip(legend, pool[len(texts):], strict=True))


def collapse(messages: list[dict]) -> tuple[list[dict], bool]:
    """``messages`` with each repeat of a message (same severity, kind and text) merged into its first:
    ``count`` how many, ``lines`` where (the first 20); and whether any was merged."""

    first: dict[tuple, dict] = {}
    out: list[dict] = []
    for message in messages:
        key = (message.get("severity"), message.get("kind"), message.get("text"))
        seen = first.get(key)
        if seen is None:
            first[key] = dict(message)
            out.append(first[key])
            continue
        seen["count"] = seen.get("count", 1) + 1
        lines = seen.setdefault("lines", [seen.get("line")])
        if len(lines) < 20:
            lines.append(message.get("line"))
    return out, len(out) < len(messages)


def compact_errors(texts: list[str]) -> tuple[list[str], int]:
    """A proof check's first error and one more useful diagnostic, with counts for repetitions."""
    counts = Counter(texts)
    unique = list(counts)
    indices = priority(unique, 2)
    shown = []
    for i in indices:
        text = unique[i]
        brief = compact(text)
        shown.append(f"{brief}\n(×{counts[text]})" if counts[text] > 1 else brief)
    return shown, len(unique) - len(indices)



#: A copy of a term folds (`fold_copies`) when it differs from the term in at most this many places, with at
#: most `_FOLD_NAMES` distinct substitutions, and the term has at least `_COPY_TOKENS` tokens.
_COPY_PLACES = 4
_COPY_TOKENS = 12
#: The most tokens on each side of a place a folded copy differs at that its line quotes.
_COPY_CONTEXT = 12
#: The tokens a right operand starts with that make it extend to the end of its parenthesised group.
_OPEN_ENDED = frozenset({"∀", "∃", "∃!", "fun", "λ", "if"})
#: The tokens after which a parenthesised group stands alone as the left operand of a ``∧``.
_OPERAND_START = frozenset({"(", ",", "→", "∧", "∨", "↔", "then", "else", ":=", "⊢"})


def fold_copies(target: str) -> str:
    """The conclusion ``target`` with each right operand of ``(L) ∧ R`` that copies ``L`` (the same tokens but
    for at most `_COPY_PLACES` places: a havoc choice's ``∀``, a Bool havoc's two cases) written as one line
    saying so, with each place it differs at in context. Only an ``R`` that runs to the end of its group (it
    starts with a binder or ``if``) and an ``L`` that is the whole left operand are compared; the outer copy
    folds first, then those left inside the term kept."""
    tokens = [(m.group(), m.start(), m.end()) for m in _TERM_TOKEN.finditer(target)]
    words = [token for token, _, _ in tokens]
    closing: dict[int, int] = {}
    stack: list[int] = []
    for i, word in enumerate(words):
        if word == "(":
            stack.append(i)
        elif word == ")" and stack:
            closing[stack.pop()] = i
    sites = []
    for opened, closed in sorted(closing.items()):
        at = closed + 1
        if at + 1 >= len(words) or words[at] != "∧" or words[at + 1] not in _OPEN_ENDED:
            continue
        if opened > 0 and words[opened - 1] not in _OPERAND_START:
            continue
        # The right operand runs to the end of the innermost group holding this one, or of the conclusion.
        end = min((c for o, c in closing.items() if o < opened and c > closed), default=len(words)) - 1
        sites.append((opened, closed, end))
    folds: list[tuple[int, int, str]] = []
    for opened, closed, end in sites:
        if any(start <= tokens[closed + 2][1] < stop for start, stop, _ in folds):
            continue  # inside a copy folded already
        left, right = words[opened + 1:closed], words[closed + 2:end + 1]
        if len(left) != len(right):
            continue
        places = [i for i, (a, b) in enumerate(zip(left, right, strict=True)) if a != b]
        if (len(left) < _COPY_TOKENS or len(places) > _COPY_PLACES
                or len({(left[i], right[i]) for i in places}) > _FOLD_NAMES):
            continue
        base = closed + 2
        copy = " ".join(target[tokens[base][1]:tokens[end][2]].split())
        said: dict[str, int] = {}
        for i in places:
            # Context around the place, widened until it is found once in the copy (or as wide as allowed).
            for reach in range(4, _COPY_CONTEXT + 1, 2):
                first, last = tokens[base + max(i - reach, 0)][1], tokens[base + min(i + reach, len(right) - 1)][2]
                context = " ".join(target[first:last].split())
                if copy.count(context) == 1:
                    break
            line = f'{right[i]} for {left[i]} in "{context}"'
            if (occurrences := copy.count(context)) > 1:
                # Still not unique at the widest context: say which occurrence in the copy it is.
                prefix = " ".join(target[tokens[base][1]:first].split())
                place, ordinal, found = len(prefix) + (1 if prefix else 0), 0, copy.find(context)
                while 0 <= found <= place:
                    ordinal += 1
                    found = copy.find(context, found + 1)
                line += f" (occurrence {max(ordinal, 1)} of {occurrences})"
            said[line] = said.get(line, 0) + 1
        what = "; ".join(line + (f" ({n} places)" if n > 1 else "") for line, n in said.items())
        folds.append((tokens[base][1], tokens[end][2],
                      f"⟪a copy of the parenthesised term before this ∧{', with ' + what if what else ''}⟫"))
    for start, stop, line in sorted(folds, reverse=True):
        target = target[:start] + line + target[stop:]
    return target


#: The most characters `first_line` gives an error.
ERROR_CHARS = 200


def first_line(text: str, chars: int = ERROR_CHARS) -> str:
    """An error's message on one line of at most about ``chars`` characters: its opening lines, joined, up to
    the goal Lean prints after some errors (never shown: the probe shows the goal) or a blank line (``Hint:``…).
    A type mismatch too long for the line keeps both types, each shortened."""
    rows: list[str] = []
    for row in text.strip().split("\n"):
        stripped = row.strip()
        if not stripped:
            if rows:
                break
            continue
        if rows and (_HYPOTHESIS.match(row) or stripped.startswith(("⊢", "…", "case ", "unsolved goals"))):
            break
        rows.append(stripped)
    flat = " ".join(" ".join(rows).split())
    sections = re.split(r" (has type|but is expected to have type) ", flat, maxsplit=2)
    if len(flat) > chars and len(sections) == 5:
        part = max((chars - 60) // 3, 30)
        flat = " ".join(item if n % 2 else _cut(item, part) for n, item in enumerate(sections))
    return _cut(flat, chars)


def _cut(text: str, chars: int) -> str:
    return text if len(text) <= chars else text[:chars - 1] + "…"
