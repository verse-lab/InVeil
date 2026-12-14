"""The abstraction author's proposal and the driver's bounded submission checks.

Instances and finite depths live in the declared Lean check files. The optional
proposal selects one file per mode and may lower its budget. It cannot suppress
a mode: missing or invalid selections fall back to the manifest and are reported.
"""

from __future__ import annotations

import json
import math
import re
from dataclasses import dataclass
from typing import Any

from . import safe_io
from .inference import InferenceManifest

KIND = "abstraction_basic_check"
PROPOSAL = "abstraction-checks.json"
AUTHOR_SECONDS = 600
BASIC_SECONDS = 1200
MODE_SECONDS = {"bfs": 600, "walk": 1200, "abstract_model": 600}


@dataclass(frozen=True)
class Run:
    mode: str
    check: str
    seconds: float
    depth: int | None = None


def plan(manifest: InferenceManifest) -> tuple[list[Run], list[str]]:
    """Resolve a proposal without turning a malformed proposal into a gate."""
    notes: list[str] = []
    proposal: dict[str, Any] = {}
    try:
        raw = json.loads(safe_io.read_text(manifest.root, manifest.root / PROPOSAL))
        if (not isinstance(raw, dict) or type(raw.get("schema")) is not int or raw.get("schema") != 1
                or not isinstance(raw.get("checks", {}), dict)):
            raise ValueError("expected schema 1 and a checks object")
        proposal = raw.get("checks", {})
        if "reason" in raw:
            if isinstance(raw["reason"], str):
                notes.append("Author proposal reason: " + raw["reason"])
            else:
                notes.append("Invalid proposal reason: expected a string; ignored.")
        if set(raw) - {"schema", "checks", "reason"} or set(proposal) - MODE_SECONDS.keys():
            notes.append("Unknown proposal fields ignored; only bfs, walk and abstract_model are selected.")
    except FileNotFoundError:
        notes.append("No proposal: using the first declared check of each mode and the fixed budgets.")
    except (OSError, ValueError) as exc:
        notes.append(f"Invalid proposal: {exc}; using the declared checks and fixed budgets.")
    spec = manifest.require_refinement()
    runs = []
    for mode, cap in MODE_SECONDS.items():
        default = spec.first(mode)
        if mode == "bfs" and default is None:
            notes.append("bfs: the verdict is a walk check (its windowed search is too large), so its evidence is "
                         "sampled walks; a proposed bfs check is run if named.")
        chosen = default
        entry = proposal.get(mode, {})
        if not isinstance(entry, dict):
            notes.append(f"{mode}: expected an object; using the default.")
            entry = {}
        if set(entry) - {"check", "minutes", "depth"}:
            notes.append(f"{mode}: unknown options ignored; instances and finite depths belong in the check file.")
        if "check" in entry:
            selected = next((c for c in spec.checks if c.name == entry["check"] and c.mode == mode), None)
            if selected is None:
                notes.append(f"{mode}: proposed check does not name a declared {mode} check; using the default.")
            else:
                chosen = selected
        if chosen is None:
            notes.append(f"{mode}: not run; no check of this mode is declared.")
            continue
        seconds: float = cap
        minutes = entry.get("minutes")
        if minutes is not None:
            if type(minutes) not in (int, float) or not math.isfinite(minutes) or minutes <= 0:
                notes.append(f"{mode}: invalid minutes; using {cap / 60:g} min.")
            else:
                seconds = min(cap, minutes * 60)
                if minutes * 60 > cap:
                    notes.append(f"{mode}: clamped to {cap / 60:g} min including compilation.")
        depth = None
        if "depth" in entry:
            notes.append(f"{mode}: proposal depth ignored; set the finite depth in its Lean check file.")
        runs.append(Run(mode, chosen.name, seconds, depth))
    return runs, notes


def size_comparison(manifest: InferenceManifest) -> dict[str, dict[str, int]]:
    """Lexical size information for review, never an acceptance threshold."""
    result = {}
    for name, model in (("concrete", manifest.concrete), ("abstract", manifest.abstract)):
        if model is None:
            continue
        text = safe_io.read_text(manifest.root, model.model)
        # These are deliberately labelled lexical: comments/macros can affect the counts.
        result[name] = {"lines": len(text.splitlines()),
                        "state_declarations": len(re.findall(r"^\s*(?:individual|function|relation)\s", text, re.M)),
                        "actions": len(re.findall(r"^\s*action\s", text, re.M))}
    return result


def render(report: dict) -> str:
    lines = ["\n\n## Driver basic check", "", f"Submission record: {report.get('run_id', '(unavailable)')}."]
    for note in report.get("notes", []):
        lines.append(f"- {note}")
    for error in report.get("setup_errors", []):
        lines.append(f"- Submission setup error: {error}")
    for row in report.get("runs", []):
        lines.append(f"- {row['mode']} / {row['check']}: {row.get('state', 'unknown')}; "
                     f"run {row.get('job_id', '(none)')}; {row.get('status', '')}{row.get('error', '')}"
                     + (f" (model `{row['model']}`)" if row.get("model") else "")
                     + (f"; {row['workers']} search worker{'s' if row['workers'] != 1 else ''}"
                        if isinstance(row.get("workers"), int) else ""))
        if row.get("ambiguous_steps") is not None:
            lines.append(f"  Ambiguous steps: {row['ambiguous_steps']}; first: {row.get('first_ambiguous_step', 'not recorded')}.")
    if report.get("size"):
        lines.append("Lexical size comparison (information, not a threshold): " + json.dumps(report["size"]))
    critical = report.get("critical_actions")
    if isinstance(critical, dict) and critical.get("error"):
        lines.append("Critical actions: coverage not computed (" + str(critical["error"]) + ").")
    elif isinstance(critical, dict):
        model = f" on `{critical['model']}`" if critical.get("model") else ""
        lines.append(f"Critical actions seen taking place (a walk step or a path step observed as the abstract "
                     f"action the map names, with the abstract state changed){model}: "
                     f"{len(critical.get('covered', {}))} of "
                     f"{len(critical.get('covered', {})) + len(critical.get('uncovered', []))}.")
        for item in critical.get("uncovered", []):
            lines.append(f"- NOT SEEN: {item.get('action')} ({item.get('reason')}"
                         + (f"; maps to {item['abstract_action']}; its steps were observed as "
                            f"{json.dumps(item.get('seen_as', {}))}" if item.get("abstract_action") else "") + ")")
    lines.append("Read the individual current records and their coverage. Distinguish violations from "
                 "timeouts and missing evidence; none is an automatic acceptance or refusal.")
    return "\n".join(lines) + "\n"
