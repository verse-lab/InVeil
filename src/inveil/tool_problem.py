"""A tool problem: an author agent's report that a defect in InVeil, Veil or
the checker blocks its stage (the checker tool ``report_tool_problem``).

The checker service records the report in the evidence store, as a note of
`KIND`. The driver ends the stage of a target whose author reported one in
that stage with `TOOL_PROBLEM`, unless the stage's final check already holds:
no continuation, and the session is kept for ``--resume``
after a fix. The stop follows the agent's report alone: the driver never
takes a lack of progress for a tool problem.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

#: The exit status of a stage, and of its run, that ended on a report
#: (sysexits' EX_SOFTWARE): the target neither failed nor is established.
TOOL_PROBLEM = 70
#: The ledger kind of a report (`inveil.record_kinds`).
KIND = "tool_problem"
#: The report as the operator reads it, in the target's output directory.
FILE = "tool-problem.md"
#: The parts every report has, with their headings.
PARTS = {"broken": "What is broken", "reproduction": "Reproduction", "blocks": "What it blocks"}
#: The most characters of one part, and the most runs cited, that are kept.
PART_CHARS = 8000
MAX_RUNS = 20


def render(record: Mapping[str, Any], *, stage: str, target: str) -> str:
    """The report of ``record``, a ledger record of `KIND`, for the operator."""

    found = record.get("report")
    report: Mapping[str, Any] = found if isinstance(found, Mapping) else {}
    lines = [f"# Tool problem: {target}, stage `{stage}`", "",
             f"The stage's agent reported it with `report_tool_problem` (record {record.get('run_id')}). The run "
             f"stopped there with status {TOOL_PROBLEM}: not failed, and nothing established. After a fix, "
             "`--resume` continues the agent's session."]
    for part, heading in PARTS.items():
        lines += ["", f"## {heading}", "", str(report.get(part) or "(not given)")]
    runs = report.get("runs")
    if runs:
        lines += ["", "## Runs cited", "", *(f"- {run}" for run in runs)]
    return "\n".join(lines) + "\n"
