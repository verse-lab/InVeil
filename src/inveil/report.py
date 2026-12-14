"""A single human-readable document per comparison.

After a run the interesting content is spread across a dozen files in two
directories: the protocol in one concrete model, each arm's answer in its own
clause file, the verdict in a status JSON, the effort in a ledger. Reading the
result means opening all of them and holding the correspondence in your head.

This renders two kinds of artifact instead.

A Markdown document: the protocol as declared, then each pipeline's inductive
invariant verbatim with the comments the agent wrote, then the measured outcome.

And a set of **self-contained Lean files**, each a model with clauses spliced in
and `#check_invariants` at the end. That is the part worth keeping: prose about
an invariant is a claim, whereas the Lean file is the claim in a form anyone can
check, with no manifest, no package layout and no `inveil` needed:

    lake lean <protocol>-direct.lean

The names say which pipeline produced what, and for the indirect one, which
model the file is about:

    <protocol>-direct.lean               concrete model + the direct pipeline's invariant
    <protocol>-indirect-concrete.lean    concrete model + the indirect pipeline's invariant
    <protocol>-indirect-abstract.lean    abstract model + its own invariant

The two files worth comparing are `-direct` and `-indirect-concrete`: same
model, same checker, two invariants.

Nothing here re-derives or re-checks anything — it reads what a run left behind
and lays it out. The verdict shown is whatever `evaluate` computed, which does
re-verify.

Everything is reported as found. A missing file is stated as missing rather
than skipped, because a report that quietly omits an arm reads like a run in
which that arm did not exist.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import safe_io, veil_display
from .arena import Arena, drift_is_verifiable
from .evaluate import Evaluation, PipelineOutcome
from .inductive import materialize_model
from .inference import InferenceManifest, load_inference_manifest
from .stages import anchored

#: A Veil state component or sort declaration.
_DECL = re.compile(
    r"^(?P<kind>immutable\s+(?:relation|function|individual)|relation|function|individual|type|enum)\s+"
    r"(?P<name>[A-Za-z_][\w]*)\s*(?P<rest>.*)$"
)
_ACTION = re.compile(r"^action\s+(?P<name>[A-Za-z_][\w]*)\s*(?P<params>\([^{]*\))?\s*\{")
#: A `safety` or `invariant` clause, which continues until the next declaration.
_CLAUSE_START = re.compile(r"^(?P<kind>safety|invariant)\s*\[(?P<name>[^\]]+)\]\s*(?P<head>.*)$")
_TOP_LEVEL = re.compile(r"^(?:#|end\b|action\b|safety\b|invariant\b|type\b|relation\b|function\b|individual\b|immutable\b|assumption\b|after_init\b|--\s*INVEIL)")
#: The head of a state map's declaration: ``refinement_map NAME c => {``, or the
#: block form's ``refinement_map NAME {`` (`sorts`, `theory_map`, `state_map`).
_STATE_MAP = re.compile(r"^refinement_(?:map|relation)\s+[^\W\d][\w.']*\s+(?:(?:[^\W\d][\w']*\s+)*[^\W\d][\w']*\s*=>\s*)?\{", re.MULTILINE)


@dataclass(frozen=True)
class Clause:
    """One declared `safety` or `invariant`, with the comment that precedes it."""

    kind: str
    name: str
    body: str
    comment: str

    @property
    def lean(self) -> str:
        return f"{self.kind} [{self.name}]\n{self.body}".rstrip()


def _strip_block_comments(text: str) -> str:
    return re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)


def state_maps(text: str) -> list[str]:
    """Each ``refinement_map NAME c => { … }`` or ``refinement_map NAME { … }``
    declaration in ``text``, whole: from its head to the brace that closes it."""

    text = _strip_block_comments(text)
    found: list[str] = []
    for match in _STATE_MAP.finditer(text):
        depth = 0
        for index in range(match.end() - 1, len(text)):
            depth += {"{": 1, "}": -1}.get(text[index], 0)
            if depth == 0:
                found.append(text[match.start():index + 1])
                break
    return found


def parse_clauses(text: str) -> list[Clause]:
    """Extract `safety`/`invariant` declarations, keeping their leading comments."""

    lines = _strip_block_comments(text).splitlines()
    clauses: list[Clause] = []
    pending: list[str] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        start = _CLAUSE_START.match(line)
        if start is None:
            stripped = line.strip()
            if stripped.startswith("--"):
                pending.append(stripped.lstrip("-").strip())
            elif not stripped:
                pending = []
            index += 1
            continue
        body = [start.group("head")] if start.group("head").strip() else []
        index += 1
        while index < len(lines):
            nxt = lines[index]
            if not nxt.strip() or _TOP_LEVEL.match(nxt) or _CLAUSE_START.match(nxt):
                break
            body.append(nxt)
            index += 1
        clauses.append(
            Clause(
                kind=start.group("kind"),
                name=start.group("name"),
                body="\n".join(body).rstrip(),
                comment=" ".join(pending).strip(),
            )
        )
        pending = []
    return clauses


@dataclass(frozen=True)
class ProtocolSummary:
    """What a concrete model declares, as declared."""

    sorts: tuple[str, ...]
    immutables: tuple[str, ...]
    state: tuple[str, ...]
    actions: tuple[str, ...]
    safety: tuple[Clause, ...]


def summarize_protocol(model: Path) -> ProtocolSummary:
    text = _strip_block_comments(model.read_text(encoding="utf-8"))
    sorts: list[str] = []
    immutables: list[str] = []
    state: list[str] = []
    actions: list[str] = []
    for line in text.splitlines():
        action = _ACTION.match(line)
        if action:
            actions.append(action.group("name") + (action.group("params") or "").rstrip())
            continue
        decl = _DECL.match(line)
        if decl is None:
            continue
        kind, rest = decl.group("kind"), decl.group("rest").strip()
        entry = f"{decl.group('name')} {rest}".strip()
        if kind in ("type", "enum"):
            sorts.append(entry)
        elif kind.startswith("immutable"):
            immutables.append(entry)
        else:
            state.append(entry)
    return ProtocolSummary(
        sorts=tuple(sorts),
        immutables=tuple(immutables),
        state=tuple(state),
        actions=tuple(actions),
        safety=tuple(c for c in parse_clauses(text) if c.kind == "safety"),
    )


def _clause_section(title: str, path: Path | None, outcome: PipelineOutcome) -> str:
    lines = [f"### {title}", ""]
    if path is None or not path.is_file():
        lines.append(f"No clause file — this arm produced nothing (`{path}`).")
        return "\n".join(lines) + "\n"
    clauses = [c for c in parse_clauses(path.read_text(encoding="utf-8")) if c.kind == "invariant"]
    if not clauses:
        lines.append("The clause file is empty: this arm proposed no invariant.")
        return "\n".join(lines) + "\n"
    verdict = "verified inductive" if outcome.result and outcome.result.status == "inductive" else "**not** inductive when re-checked"
    lines.append(
        f"{len(clauses)} clause{'s' if len(clauses) != 1 else ''}, {verdict} on the concrete "
        f"model. Source: `{path.name}`."
    )
    lines.append("")
    for clause in clauses:
        if clause.comment:
            lines.append(f"**`{clause.name}`** — {clause.comment}")
        else:
            lines.append(f"**`{clause.name}`**")
        lines.append("")
        lines.append("```lean")
        lines.append(clause.lean)
        lines.append("```")
        lines.append("")
    return "\n".join(lines)


def _metrics_table(evaluation: Evaluation) -> str:
    header = (
        "| Pipeline | Outcome | Clauses | Atoms | Checker calls | To 1st solve | Turns | Cost |\n"
        "|---|---|---|---|---|---|---|---|\n"
    )
    rows = []
    for outcome in (evaluation.abstraction, evaluation.baseline):
        row = outcome.figures()
        cells = [outcome.pipeline, row["outcome"] or "not run", row["clauses"], row["atoms"], row["calls"],
                 row["first"], row["turns"], None if row["cost"] is None else f"${row['cost']:.2f}"]
        rows.append("| " + " | ".join("—" if cell is None else str(cell) for cell in cells) + " |")
    table = header + "\n".join(rows) + "\n"
    if goals := evaluation.baseline.theorem_goals:
        table += f"\ntheorem_goal: {sum(goals.values())}/{len(goals)} proved ({', '.join(goals)}).\n"
    return table


def _value(value: Any) -> str:
    return value if isinstance(value, str) else json.dumps(value, sort_keys=True)


def counterexample_section(outcome: PipelineOutcome) -> list[str]:
    """An arm's disproof, readably: the instance it holds on (and whether it
    is the validation instance or one scaled from it), what found it, the
    violated safety clauses, and the trace state by state. Or, when its
    recorded certificate did not certify again, why."""

    disproof = outcome.disproof
    if disproof is None:
        return []
    if outcome.disproof_method == "lean_refutation":
        return [f"### {outcome.pipeline}: Lean refutation", "",
                f"The kernel checked `{disproof['statement']}`.",
                "Check the package against the upstream specification for missing assumptions or translation errors.", ""]
    if outcome.disproof_method == "judge_reviewed":
        review = disproof["judge_review"]
        lines = [f"### {outcome.pipeline}: judge-reviewed disproof", "",
                 f"- **Instance** with sorts `{review.get('sorts')}` and theory `{review.get('theory')}`",
                 f"- **Judge's reasoning** — {review.get('reasons')}",
                 f"- **Replay blocker** — {review.get('replay_blocker')}", ""]
        trace = review.get("trace")
    elif not outcome.disproved:
        return [f"### {outcome.pipeline}: disproof refused", "",
                f"The run recorded a disproof. Evaluation did not certify it: "
                f"{disproof.get('reason') or _value(disproof.get('replay'))}.", ""]
    else:
        instance = disproof.get("instance") or {}
        if disproof.get("goal_kind") == "temporal":
            lines = [f"### {outcome.pipeline}: certified temporal disproof", "",
                     f"- **Instance** with sorts `{instance.get('sorts')}` and theory `{instance.get('theory')}`", ""]
        else:
            violated = disproof.get("violated") or {}
            lines = [f"### {outcome.pipeline}: counterexample", "",
                     f"Found by the {disproof.get('found_by')} search, and replayed on the original concrete model.", "",
                     f"- **Instance** ({instance.get('note')}): sorts `{instance.get('sorts')}`, "
                     f"theory `{instance.get('theory')}`",
                     f"- **Violated** at state {violated.get('state')}: "
                     + ", ".join(f"`{c}`" for c in violated.get("clauses", [])), ""]
        if instance.get("kind") == "scaled":
            lines += ["The instance is scaled: the validation instance's sorts enlarged, its theory kept. Its theory "
                      "satisfies every assumption of the module, which the replay checks.", ""]
        elif instance.get("kind") == "symbolic":
            lines += ["The instance is symbolic: its sorts and its theory are the ones the solver chose, not the "
                      "validation profile's. Its theory satisfies every assumption of the module, which the replay "
                      "checks. Its states are shown in the model's view encoding.", ""]
        trace = disproof.get("trace")
    evidence = disproof.get("judge_review", disproof)
    if evidence.get("goal_kind") == "temporal" and (lasso := (trace or {}).get("lasso")):
        lines += [f"- **Temporal goal** `{lasso['goal']}`", f"- **Loop entry** — state {lasso['loop_start']}",
                  f"- **Assumptions** — {lasso['assumptions']}", f"- **Fairness** — {lasso['fairness']}",
                  f"- **Violation** — {lasso['violation']}", ""]
        if defect := lasso.get("porting_defect"):
            lines += [f"Reported porting defect: {defect}", ""]
    lines.append("```text")
    for i, state in enumerate((trace or {}).get("states", [])):
        lines.append(f"{state.get('index', i)}. {veil_display.render(state.get('transition'))}")
        for field_name, value in veil_display.fields(state.get("fields")) or []:
            lines.append(f"     {field_name} = {veil_display.render(value)}")
    return [*lines, "```", ""]


def render_arena_report(arena: Arena, evaluation: Evaluation) -> str:
    """One document: the protocol, both arms' invariants, and the outcome."""

    abstraction = load_inference_manifest(arena.abstraction)
    baseline = load_inference_manifest(arena.baseline)
    protocol = summarize_protocol(abstraction.concrete.model)

    out: list[str] = [
        f"# {arena.protocol} — inductive invariants",
        "",
        "Two pipelines were asked for an inductive invariant for the same concrete "
        "model: one via an abstraction and a refinement, one directly. Both are "
        "judged by the same checker on the same file.",
        "",
        f"**Verdict: {evaluation.verdict}.**"
        + ("" if evaluation.leaked else " The two arms ran in isolated packages;"
           " neither arm's artifacts were found in the other's directory.")
        + ("" if evaluation.drift else " Both were checked against the same model"
           " and the same safety properties"
           + ("." if drift_is_verifiable(arena)
              else ", verified arm-against-arm; this arena recorded no source"
                   " digests, so both arms drifting identically would not be"
                   " detected.")),
        "",
    ]
    if evaluation.drift:
        out += [
            "> **Model drift.** The arms were not given the same problem: "
            + ", ".join(f"`{d}`" for d in evaluation.drift)
            + ". An invariant proved against a changed model says nothing about "
            "the other arm's. These results are not a comparison.",
            "",
        ]
    if evaluation.leaked:
        out += [
            "> **Isolation breached.** These files were found where they do not "
            "belong: " + ", ".join(f"`{name}`" for name in evaluation.leaked) + ". "
            "This comparison does not measure independent runs.",
            "",
        ]

    out += ["## The protocol", ""]
    if protocol.sorts:
        out += ["**Sorts**", "", *(f"- `{s}`" for s in protocol.sorts), ""]
    if protocol.immutables:
        out += ["**Immutable theory**", "", *(f"- `{s}`" for s in protocol.immutables), ""]
    if protocol.state:
        out += ["**State**", "", *(f"- `{s}`" for s in protocol.state), ""]
    if protocol.actions:
        out += [
            f"**Actions** ({len(protocol.actions)})",
            "",
            *(f"- `{a}`" for a in protocol.actions),
            "",
        ]
    out += ["**Safety properties** — what had to be proved:", ""]
    for clause in protocol.safety:
        out += ["```lean", clause.lean, "```", ""]
    out += [
        f"Declared in `{abstraction.concrete.model.name}`. None of these is inductive on "
        "its own; that is what makes the protocol a benchmark.",
        "",
    ]

    out += ["## Result", "", _metrics_table(evaluation), ""]
    out += [
        "`Atoms` counts non-whitespace tokens in the clause bodies — a size proxy, "
        "comparable only between files written against the same model. "
        "`Checker calls` is every check the arm's agents ran through the checker "
        "service, including work done after succeeding; `To 1st solve` is how many "
        "it took to first reach an inductive invariant. `Turns` and `Cost` sum the "
        "usage records of every stage of the arm, judges included.",
        "",
    ]

    counterexamples = [line for o in (evaluation.abstraction, evaluation.baseline)
                       for line in counterexample_section(o)]
    if counterexamples:
        out += ["## The counterexample", "", *counterexamples]

    out += ["## The invariants", ""]
    out.append(
        _clause_section(
            "Direct pipeline", baseline.layer("baseline").invariants
            if baseline.baseline else None,
            evaluation.baseline,
        )
    )
    out.append(
        _clause_section(
            "Abstraction pipeline",
            abstraction.concrete.invariants,
            evaluation.abstraction,
        )
    )

    extras = _abstraction_extras(arena, abstraction)
    if extras:
        out += ["## How the abstraction pipeline got there", "", extras]
    return "\n".join(out).rstrip() + "\n"


def _abstraction_extras(arena: Arena, manifest: InferenceManifest) -> str:
    """The abstract model and refinement, when the abstraction arm produced them."""

    package = arena.abstraction.parent
    lines: list[str] = []
    if manifest.abstract is not None and manifest.abstract.model.is_file():
        summary = summarize_protocol(manifest.abstract.model)
        lines += [
            f"It abstracted the model to **{len(summary.state)} state component"
            f"{'s' if len(summary.state) != 1 else ''} and {len(summary.actions)} "
            f"action{'s' if len(summary.actions) != 1 else ''}**:",
            "",
            *(f"- `{s}`" for s in summary.state),
            "",
            "Actions: " + ", ".join(f"`{a.split('(')[0]}`" for a in summary.actions) + ".",
            "",
        ]
        abstract_clauses = [
            c
            for c in parse_clauses(manifest.abstract.invariant_text())
            if c.kind == "invariant"
        ]
        if abstract_clauses:
            lines += [
                f"The abstract model needed {len(abstract_clauses)} added clause"
                f"{'s' if len(abstract_clauses) != 1 else ''}:",
                "",
            ]
            for clause in abstract_clauses:
                lines += ["```lean", clause.lean, "```", ""]
        else:
            lines += [
                "The abstract model's safety property was inductive with **no added "
                "clauses**: the abstraction dissolved the protocol argument entirely, "
                "and all the work moved to transporting it back.",
                "",
            ]
    # The arm's agents wrote the package: read it without following a symlink.
    root, inside = anchored(package)
    try:
        maps = state_maps(safe_io.read_text(root, inside / "Refinement.lean"))
    except (OSError, UnicodeDecodeError):
        maps = []
    if maps:
        lines += ["The projection onto it:", "", "```lean", "\n\n".join(maps), "```", ""]
    for name, title in (
        ("lift-report.md", "First-order lift"),
        ("refinement-result.json", "Refinement verdict (finite check)"),
        ("transfer-report.md", "Transport onto the concrete model"),
        ("lower-report.md", "Lowering the first-order invariant"),
    ):
        if (package / name).is_file():
            lines.append(f"- {title}: `{name}`")
    return "\n".join(lines).rstrip() + "\n" if lines else ""


#: File-name suffixes of the Lean artifacts (`render_lean_artifacts`): which
#: pipeline produced the file, and for the indirect one, which model it is about.
DIRECT = "direct"
INDIRECT_CONCRETE = "indirect-concrete"
INDIRECT_ABSTRACT = "indirect-abstract"


def _lean_header(protocol: str, pipeline: str, subject: str, source: str, verdict: str) -> str:
    return f"""/-!
  {protocol} — {subject}, from the {pipeline} pipeline.

  Self-contained: `{source}` with the clauses spliced in and
  `#check_invariants` appended. Nothing else is needed to check it.

      lake lean <this file>

  {verdict}
-/
"""


def _with_header(body: str, header: str) -> str:
    """Put the header after the imports, so the file still elaborates."""

    lines = body.splitlines()
    cut = 0
    for index, line in enumerate(lines):
        if line.startswith("import "):
            cut = index + 1
    return "\n".join(lines[:cut]) + "\n\n" + header + "\n".join(lines[cut:]) + "\n"


def render_lean_artifacts(arena: Arena, evaluation: Evaluation) -> dict[str, str]:
    """One checkable Lean file per arm: the protocol plus that arm's invariant.

    Built with the same splice the checker itself uses, so the file that ships
    is the file that was verified rather than a transcription of it.
    """

    indirect = load_inference_manifest(arena.abstraction)
    direct = load_inference_manifest(arena.baseline)
    artifacts: dict[str, str] = {}

    def verdict(outcome: PipelineOutcome) -> str:
        return (
            "Verified inductive: `#check_invariants` discharges every obligation."
            if outcome.solved
            else "NOT inductive when last checked — the clauses below do not close "
            "the induction."
        )

    for suffix, manifest, layer, pipeline, subject, outcome in (
        (DIRECT, direct, "baseline", "direct",
         "inductive invariant for the concrete model", evaluation.baseline),
        (INDIRECT_CONCRETE, indirect, "concrete", "indirect",
         "inductive invariant for the concrete model", evaluation.abstraction),
    ):
        try:
            target = manifest.layer(layer)
        except Exception:
            continue
        clauses = target.invariant_text()
        if not clauses.strip():
            continue
        artifacts[f"{arena.protocol}-{suffix}.lean"] = _with_header(
            materialize_model(target.model, invariants=clauses, print_counterexamples=False,
                              proofs='\n\n'.join(p.read_text() for p in target.proofs)),
            _lean_header(
                arena.protocol, pipeline, subject, target.model.name, verdict(outcome)
            ),
        )

    if indirect.abstract is not None and indirect.abstract.model.is_file():
        artifacts[f"{arena.protocol}-{INDIRECT_ABSTRACT}.lean"] = _with_header(
            materialize_model(
                indirect.abstract.model,
                invariants=indirect.abstract.invariant_text(),
                proofs='\n\n'.join(p.read_text() for p in indirect.abstract.proofs),
                print_counterexamples=False,
            ),
            _lean_header(
                arena.protocol, "indirect",
                "the abstract model and its own inductive invariant",
                indirect.abstract.model.name,
                "The invariant the indirect pipeline inferred here is what it then "
                "transported onto the concrete model.",
            ),
        )
    return artifacts


def write_report(
    arena: Arena, evaluation: Evaluation, destination: Path
) -> tuple[Path, ...]:
    """Write the Markdown report and the checkable Lean files."""

    destination.mkdir(parents=True, exist_ok=True)
    written = [destination / "README.md"]
    (destination / "README.md").write_text(
        render_arena_report(arena, evaluation), encoding="utf-8"
    )
    for name, text in sorted(render_lean_artifacts(arena, evaluation).items()):
        (destination / name).write_text(text, encoding="utf-8")
        written.append(destination / name)
    return tuple(written)
