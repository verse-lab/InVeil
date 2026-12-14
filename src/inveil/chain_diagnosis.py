"""Structural metadata and bounded premise-sweep diagnostics for a refinement chain."""

from __future__ import annotations

import dataclasses
import json
import re
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from . import safe_io, smt_cache
from .chain import ChainError, Store
from .lean import VeilRunnerError
from .lean_policy import lex

DRAFT = Path("chain/work/draft-invariants.lean")
STRUCTURE = DRAFT.with_name("structure.md")
STRUCTURE_FAILURES = (OSError, ValueError, VeilRunnerError, KeyError, TypeError)
TARGET_SWEEP_DIGEST = "target_sweep_draft_sha256"
SWEEP_SECONDS = 10
MIN_DRAFT_CLAUSES = 3
SWEEP_CALL = 'check_premises(chain_draft="target", sweep={"goals":"all","related":true,"fmf":"off"}, seconds=10)'
_DIAGNOSTICS = "structure.json"
_INVARIANT = re.compile(r"^\s*invariant\s*\[\s*([^\]\s]+)\s*]", re.MULTILINE)
_DECLARATION = re.compile(r"^\s*(?:invariant\s*\[\s*([^\]\s]+)\s*]|derive\b)", re.MULTILINE)
_IDENTIFIER = re.compile(r"[^\W\d][\w']*")
_OUTCOMES = ("counterexample", "unknown", "timeout", "translation_error")
_UNDISCHARGED = re.compile(r"[0-9]+ verification conditions? could not be discharged automatically")


def target_version(st: Store) -> int:
    """An existing legacy chain may begin on the driver's enum-sharing version."""
    for version in st.state()["versions"][1:]:
        if version.get("step") == "Step0Share" and version.get("closed"):
            return int(version["version"])
    return 0


def draft_names(text: str) -> set[str]:
    return set(_INVARIANT.findall(lex(text).code))


def draft_for_head(text: str, *, declared: set[str], removed: set[str], seeds: str = "") -> str:
    """Keep complete draft declarations whose vocabulary is still present in the head."""
    code = lex(text).code
    starts = list(_DECLARATION.finditer(code))
    unavailable = set(removed)
    duplicate = declared | draft_names(seeds)
    for index, match in enumerate(starts):
        if not match[1]:
            continue
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        if match[1] not in duplicate and unavailable & set(_IDENTIFIER.findall(code[match.end():end])):
            unavailable.add(match[1])
    if not (draft_names(text) & (unavailable | duplicate)):
        return text
    kept = []
    for index, match in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        if match[1] in unavailable | duplicate:
            continue
        if match[1] is None and unavailable & set(_IDENTIFIER.findall(code[match.start():end])):
            continue
        kept.append(text[match.start():end].strip("\n"))
    return "\n\n".join(kept)


def scan(st: Store, version: int) -> dict:
    """Read the already compiled version with the solver-free Lean command."""
    directory = st.version_dir(version)
    cache = directory / _DIAGNOSTICS
    if cache.is_file():
        return json.loads(cache.read_bytes())
    module = st.module(version)
    script = directory / "Structure.lean"
    safe_io.write_text(st.root, script, f"import {module}\nimport VeilChain.Structure\n#chain_structure {module}\n")
    output = st.runner.run(script)
    for line in output.splitlines():
        if line.startswith("{"):
            row = json.loads(line)
            if "fields" in row and "actions" in row:
                safe_io.write_json(st.root, cache, row)
                return row
    raise ChainError(f"could not read the structure of version {version}: {output[-2000:]}")


def field_groups(scan: dict) -> list[tuple[str, ...]]:
    """Fields with the same nonempty writer set or the same nonempty clause-reader set."""
    writers: dict[str, set[str]] = defaultdict(set)
    readers: dict[str, set[str]] = defaultdict(set)
    for row in scan["actions"]:
        for field in row.get("writes") or []:
            writers[field].add(row["name"])
    for row in scan["clauses"]:
        for field in row.get("reads") or []:
            readers[field].add(row["name"])
    groups: set[tuple[str, ...]] = set()
    fields = {row["name"] for row in scan["fields"]}
    for by_field in (writers, readers):
        by_users: dict[frozenset[str], list[str]] = defaultdict(list)
        for field, users in by_field.items():
            by_users[frozenset(users)].append(field)
        groups.update(tuple(sorted(group)) for group in by_users.values() if len(group) > 1)
    grouped = {field for group in groups for field in group}
    return sorted(groups | {(field,) for field in fields - grouped})


def _names(values: Any) -> str:
    return "unknown" if values is None else ", ".join(sorted(values)) or "—"


def _constructs(row: dict) -> str:
    kinds = [title for key, title in (
        ("lambda_update", "lambda-valued update"), ("lambda_definition", "lambda-valued definition"),
        ("subtype_or_set_pick", "subtype or set-comprehension pick")) if row.get(key)]
    kinds.extend("∃ (ground body)" if item["ground"] else "∃ (nested quantifiers)"
                 for item in row.get("exists", []))
    kinds.extend(row.get("opaque_definitions", []))
    return ", ".join(dict.fromkeys(kinds)) or "—"


def render_scan(data: dict) -> str:
    safety = {field for row in data["clauses"] if row["kind"] == "safety" for field in row.get("reads") or []}
    lines = ["# Target structure", "",
             f"Safety reads {_names(safety)}. Replace a safety field through a coupling.",
             "", "| Action | Writes | Guard reads | SMT-sensitive constructs |", "| --- | --- | --- | --- |"]
    lines.extend(f"| {row['name']} | {_names(row['writes'])} | {_names(row['guard_reads'])} | {_constructs(row)} |"
                 for row in data["actions"])
    lines.extend(["", "| Clause | Kind | Reads | SMT-sensitive constructs |", "| --- | --- | --- | --- |"])
    lines.extend(f"| {row['name']} | {row['kind']} | {_names(row['reads'])} | {_constructs(row)} |"
                 for row in data["clauses"])
    sorts = [row["name"] for row in data["fields"] if row["function_to_set"]]
    lines.extend(["", f"Function-to-set fields: {_names(sorts)}.", "", "## Definitions", ""])
    lines.extend(f"- {row['name']}: {_constructs(row)}" for row in data["definitions"])
    lines.extend(["", "## Candidate field groups", ""])
    lines.extend(f"- {_names(group)}" for group in field_groups(data))
    return "\n".join(lines) + "\n"


def scan_target(package: Path, st: Store) -> None:
    safe_io.write_text(package, package / STRUCTURE, render_scan(scan(st, target_version(st))))


def opening_summary(package: Path) -> str:
    """The headline of the driver's structural map, for the opening prompt."""
    try:
        lines = safe_io.read_text(package, package / STRUCTURE).splitlines()
    except OSError:
        return ""
    if len(lines) < 3 or "## Candidate field groups" not in lines:
        return ""
    groups = [line[2:] for line in lines[lines.index("## Candidate field groups") + 1:] if line.startswith("- ")]
    return lines[2] + (" Candidate field groups include " + "; ".join(groups[:8]) + "." if groups else "")


def sweep_finished(payload: dict, *, picked_count: int | None = None) -> bool:
    """Each selected goal must have reached a terminal outcome, including translation errors."""
    rows = payload.get("obligations") or []
    goals = {(row.get("group"), row.get("clause")) for row in rows
             if row.get("status") in ("proven", "failed", "unknown", "timeout", "error")}
    total = picked_count if picked_count is not None else (payload.get("sweep") or {}).get("goals", 0)
    # Veil emits a report footer as a Lean error when any goal stays open.
    errors = [error for error in payload.get("errors") or [] if not _UNDISCHARGED.fullmatch(error)]
    return bool(total and len(goals) == total and not payload.get("partial") and not errors
                and not payload.get("input_errors"))


def _mentions(text: str, fields: set[str], definitions: dict[str, dict]) -> tuple[set[str], set[str]]:
    """Recover field references from source, including reads through known definitions."""
    names = set(_IDENTIFIER.findall(lex(text).code))
    called = names & definitions.keys()
    reads = {field for key in called for field in definitions[key].get("reads") or []}
    opaque = {name for key in called for name in definitions[key].get("opaque_definitions") or []}
    return (names & fields) | reads, opaque


def _cost(row: dict, outcome: str) -> tuple[float, float, int]:
    """Sum solver traces and separately account for timed attempts without a trace."""
    if outcome == "counterexample":
        return 0.0, 0.0, 0
    solver = attempt_wall = 0.0
    missing = 0
    for variant in row.get("dischargers") or [(row.get("timing") or {}).get("dischargers", [])]:
        for attempt in variant:
            if attempt.get("isInteractive") or str(attempt.get("name", "")).endswith("_FRAME"):
                continue
            if times := attempt.get("query_seconds"):
                solver += sum(times)
            elif (seconds := smt_cache._attempt_seconds(attempt)) is not None:
                attempt_wall += seconds
                missing += 1
    return solver, attempt_wall, missing


@dataclasses.dataclass
class _Totals:
    outcomes: Counter[str] = dataclasses.field(default_factory=Counter)
    solver_seconds: float = 0.0
    untraced_attempt_seconds: float = 0.0
    untraced_attempts: int = 0

    def add(self, outcome: str, cost: tuple[float, float, int]) -> None:
        solver, wall, attempts = cost
        self.outcomes[outcome] += 1
        self.solver_seconds += solver
        self.untraced_attempt_seconds += wall
        self.untraced_attempts += attempts

    def to_object(self) -> dict:
        return {**{key: self.outcomes[key] for key in _OUTCOMES},
                "solver_seconds": round(self.solver_seconds, 3),
                "untraced_attempt_seconds": round(self.untraced_attempt_seconds, 3),
                "untraced_attempts": self.untraced_attempts}


def _rank(row: dict) -> float:
    return -(row["solver_seconds"] + row["untraced_attempt_seconds"])


def sweep_summary(data: dict | None, payload: dict) -> dict:
    """Rank each action and its exact sets of shared fields by undecided query and attempt time."""
    actions = {row["name"]: row for row in data["actions"]} if data is not None else {}
    clauses = {row["name"]: row for row in data["clauses"]} if data is not None else {}
    fields = {row["name"] for row in data["fields"]} if data is not None else set()
    definitions = {row["name"]: row for row in data["definitions"]} if data is not None else {}
    safety = {field for row in clauses.values() if row["kind"] == "safety" for field in row.get("reads") or []}
    sources = payload.get("sources") or {}
    action_sources = sources.get("actions") or {}
    clause_sources = sources.get("clauses") or {}

    action_fields = {}
    action_opaque = {}
    for name, row in actions.items():
        # The structural scan resolves guards and writes when it can. The action source
        # also shows reads in update expressions and mentions in unclassified actions.
        reads, opaque = _mentions(action_sources.get(name, ""), fields, definitions)
        action_fields[name] = reads | set(row.get("writes") or []) | set(row.get("guard_reads") or [])
        action_opaque[name] = opaque | set(row.get("opaque_definitions") or [])
    clause_fields = {}
    clause_opaque = {}
    for name in clauses.keys() | clause_sources.keys():
        row = clauses.get(name, {})
        reads, opaque = _mentions(clause_sources.get(name, ""), fields, definitions)
        clause_fields[name] = reads if row.get("reads") is None else set(row["reads"])
        clause_opaque[name] = opaque | set(row.get("opaque_definitions") or [])

    outcomes = {"failed": "counterexample", "unknown": "unknown", "timeout": "timeout", "error": "translation_error"}
    counts: dict[str, _Totals] = defaultdict(_Totals)
    groups: dict[tuple[str, tuple[str, ...]], _Totals] = defaultdict(_Totals)
    group_clauses: dict[tuple[str, tuple[str, ...]], set[str]] = defaultdict(set)
    group_opaque: dict[tuple[str, tuple[str, ...]], set[str]] = defaultdict(set)
    for row in payload.get("obligations") or []:
        name, clause = row["group"], row["clause"]
        totals = counts[name]
        status = outcomes.get(row.get("status"))
        if status is None:
            continue
        if "PREMISES_INSUFFICIENT" in row.get("diagnostics", []):
            status = "counterexample"
        cost = _cost(row, status)
        totals.add(status, cost)
        if name not in action_fields:
            continue
        shared = tuple(sorted(action_fields[name] & clause_fields.get(clause, set())))
        key = (name, shared)
        groups[key].add(status, cost)
        group_clauses[key].add(clause)
        group_opaque[key].update(action_opaque[name] | clause_opaque.get(clause, set()))

    ranked_groups = [
        {"action": name, "fields": list(shared), "clauses": sorted(group_clauses[(name, shared)]),
         "opaque_definitions": sorted(group_opaque[(name, shared)]), "safety": bool(safety.intersection(shared)),
         **totals.to_object()}
        for (name, shared), totals in groups.items()
    ]
    action_totals = [(name, totals.to_object()) for name, totals in counts.items()]
    return {"groups": sorted(ranked_groups, key=lambda row: (_rank(row), row["action"], row["fields"])),
            "actions": dict(sorted(action_totals, key=lambda item: (_rank(item[1]), item[0])))}


def ranked_preview(profile: dict) -> dict:
    """The build author's first choices. The artifact retains every action, group and clause."""
    groups = []
    for group in profile["groups"][:3]:
        row = group.copy()
        for key in ("fields", "clauses", "opaque_definitions"):
            if len(row[key]) > 5:
                row[key + "_omitted"] = len(row[key]) - 5
                row[key] = row[key][:5]
        groups.append(row)
    actions = dict(list(profile["actions"].items())[:3])
    return {"actions": actions, "omitted_actions": len(profile["actions"]) - len(actions),
            "groups": groups, "omitted_groups": len(profile["groups"]) - len(groups)}


def render_sweep(summary: dict) -> str:
    outcomes = " | ".join(k.replace("_", " ").capitalize() for k in _OUTCOMES)
    columns = " | ".join("---" for _ in _OUTCOMES)
    times = "Undecided solver seconds | Untraced attempt wall seconds | Untraced attempts"

    def results(row: dict) -> str:
        counts = " | ".join(str(row[k]) for k in _OUTCOMES)
        return f"{row['solver_seconds']} | {row['untraced_attempt_seconds']} | {row['untraced_attempts']} | {counts}"

    lines = ["# Draft invariant diagnosis", ""]
    if "elapsed_seconds" in summary:
        lines.extend([f"Elapsed wall time {summary['elapsed_seconds']} s.", ""])
    lines.extend([
        "Rows rank by measured solver time plus the wall time of automatic attempts without a solver trace. "
        "Untraced wall time also includes Lean work.", "",
        "## By action", "",
        f"| Action | {times} | {outcomes} |", f"| --- | --- | --- | --- | {columns} |",
    ])
    for action, row in sorted(summary["actions"].items(), key=lambda item: (_rank(item[1]), item[0])):
        lines.append(f"| {action} | {results(row)} |")
    if summary.get("structure_error"):
        lines.extend(["", "The structural scan failed. Use the action table above."])
    elif summary["groups"]:
        lines.extend(["", "## By action and shared fields", "",
                      "An empty field set indicates that no common field was identified for those clauses.", "",
                      f"| Action | Shared fields | {times} | {outcomes} | Clauses | Opaque definitions | Safety reads |",
                      f"| --- | --- | --- | --- | --- | {columns} | --- | --- | --- |"])
        for row in summary["groups"]:
            lines.append(f"| {row['action']} | {_names(row['fields'])} | {results(row)} | {_names(row['clauses'])} | "
                         f"{_names(row['opaque_definitions'])} | {'yes' if row['safety'] else 'no'} |")
    return "\n".join(lines) + "\n"
