"""The report session after a pipeline run.

The evaluation counts the final invariant and how many goals are proven, so
the agents write no final report during the run, and the driver gives no
wrap-up turn at its deadline. Once the run has ended, and its outcome is
written (`pipeline.run._infer_run`), the driver gives the last stage's agent
one more session per target, which writes an analysis of the stage's work to
`report_file` beside the stage's files:

- **Outside the run.** It starts after the run's deadline is dropped, so it
  does not count toward the run's time, and it has a limit of its own
  (``--report-minutes``, `DEFAULT_REPORT_MINUTES`), at which the driver ends
  it as the run's watchdog ends a turn (`agents.end_turns`). ``--no-report``
  skips it.
- **Its own files.** It keeps its turn files beside the stage's, under a stem
  of its own (`report_turn_files`), so its usage file is none of the stage's:
  `pipeline.record.report` and `evaluate` sum the stages' usage files only.
  Its time and cost go to ``run.json`` as ``report_session``, apart from the
  run's.
- **The stage's conversation.** It resumes the stage author's session (a copy
  of its session binding, `_resumable`), with the same agent and sandbox, so
  the agent keeps its context. When there is none, or it cannot be resumed,
  the session starts fresh, from the stage's logs and the checker's records,
  and says so in the report.
- **Read only.** Its checker tools are the reporter role's
  (`checker_server.ROLE_TOOLS`): records, no check, search, proof attempt or
  attach. Nothing it writes feeds a gate, a certificate or an outcome.

With ``--feedback`` the same agent then gets a feedback session, alike in all
of the above (its own files, its own limit `DEFAULT_FEEDBACK_MINUTES`, cost
recorded apart as ``feedback_session``): an interview about the tool, not the
problem, written to `feedback_file` for the people who maintain InVeil.
"""

from __future__ import annotations

import os
import threading
import time
from collections.abc import Callable
from dataclasses import replace
from pathlib import Path
from typing import Any

from . import safe_io
from .agents import FAILED, AgentSettings, TurnFiles, end_turns, resume_turns, run_turn, stop_requested
from .agents import usage as usage_records
from .stages import Stage
from .workspace import Workspace

#: How long a report session may take, unless ``--report-minutes`` says otherwise.
DEFAULT_REPORT_MINUTES = 15.0

#: How long a feedback session (``--feedback``) may take.
DEFAULT_FEEDBACK_MINUTES = 10.0


def report_file(stage: Stage, package: Path) -> Path:
    """Where the report session of ``stage`` writes its report: beside the stage's files. Not
    ``<stage>-report.md``: the transfer stage's own working file has that name."""

    return package / f"{stage.command}-run-report.md"


def report_turn_files(stage: Stage, ws: Workspace, name: str) -> TurnFiles:
    """The report session's turn files: beside the stage author's, under a stem of their own."""

    work = ws.work_dir(name)
    return TurnFiles(log=work / f"{stage.log_stem}-report.log", prompt=work / f".{stage.log_stem}-report-prompt.md")


def feedback_file(stage: Stage, package: Path) -> Path:
    """Where the feedback session of ``stage`` writes its answers: beside the stage's files."""

    return package / f"{stage.command}-feedback.md"


def feedback_turn_files(stage: Stage, ws: Workspace, name: str) -> TurnFiles:
    """The feedback session's turn files: beside the stage author's, under a stem of their own."""

    work = ws.work_dir(name)
    return TurnFiles(log=work / f"{stage.log_stem}-feedback.log", prompt=work / f".{stage.log_stem}-feedback-prompt.md")


def _fresh_note(stage: Stage, ws: Workspace, name: str, written: str) -> str:
    """For a session that could not continue the stage's conversation: where to read what happened."""

    package = stage.package_dir(ws, name)
    logs = ", ".join(f"`{package / item}`" for item in stage.produces if item.endswith(".md"))
    return f"""
This session could not continue the stage's conversation, so you start without
its context. Read the stage's agent log `{stage.turn_files(ws, name).log}`,
{f"its working log {logs}, " if logs else ""}and the checker's records first, and
say at the top of the {written} that it was written from them, not from the
conversation.
"""


def _tool_problem_note(stage: Stage, ws: Workspace, name: str, outcome: str | None) -> str:
    """When the run ended on a tool problem whose note the driver or the agent wrote (`tool-problem.md`,
    in the target's output directory): where it is, to read first."""
    from .tool_problem import FILE, KIND

    note = stage.package_dir(ws, name).parent / FILE
    if outcome != KIND or not note.is_file():
        return ""
    return f"\nThe run ended on a tool problem, described in `{note}`: read it first, and say what it blocked.\n"


def report_text(stage: Stage, ws: Workspace, name: str, *, outcome: str | None, minutes: float,
                resumed: bool) -> str:
    """What the report session is asked: the analysis report, and that the run is over."""

    target = report_file(stage, stage.package_dir(ws, name))
    said = f" (outcome: {outcome})" if outcome else ""
    fresh = "" if resumed else _fresh_note(stage, ws, name, "report")
    problem = _tool_problem_note(stage, ws, name, outcome)
    return f"""The run has ended{said}. Its result is fixed: nothing you do now changes it.
This is a separate report session of at most {minutes:g} minutes, outside the
run's time.
{problem}{fresh}
Write `{target}`: an analysis of this stage's work, for the people who study
the run. Give:

- where the work ended: the goals proven and the goals still open, from the
  checker's records (`runs`, `inspect_run`, `smt_results`);
- each open goal, with its classification: clauses insufficient (what is
  missing), or implied but solver-hard (which clauses imply it, and why the
  solver does not find the proof);
- what you tried, and what worked;
- the tool problems you hit, with their run ids;
- where the time went;
- what you would do next.

Start no check, search, proof attempt or attach, and change no other file:
the checker tools in this session only read records. When the report is
written, end your turn.
"""


def feedback_text(stage: Stage, ws: Workspace, name: str, *, outcome: str | None, minutes: float,
                  resumed: bool) -> str:
    """What the feedback session is asked: an interview about the tool, for the people who maintain it."""

    target = feedback_file(stage, stage.package_dir(ws, name))
    said = f" (outcome: {outcome})" if outcome else ""
    fresh = "" if resumed else _fresh_note(stage, ws, name, "answers")
    problem = _tool_problem_note(stage, ws, name, outcome)
    return f"""The run has ended{said}. Its result is fixed: nothing you do now changes it,
and nothing you write here is graded or counted. This is a separate feedback
session of at most {minutes:g} minutes, outside the run's time and cost.
{problem}{fresh}
The people who maintain this tool want to improve it, and to help the agents
that will use it after you. Answer from what you actually met in this run:
name the tool, message, rule or document, and a run id or an example where
you can. Say "nothing to report" for a question rather than invent an answer,
and be candid: criticism is what is useful here.

Write `{target}` with these sections:

1. **Advice for the next agent.** What you would tell an agent starting the
   same kind of task with this tool: what to do first, what to avoid, which
   tools or documents helped most, what you learned too late.
2. **What does not make sense.** Rules, steps, limits, messages or documents
   that were confusing, contradictory, or got in the way of the work, and what
   would be better.
3. **Tools.** For each checker tool (or other tool) that was poorly designed
   for what you needed: what you were trying to do, what went wrong (a missing
   option, output too long or too short, an unclear result or error, too slow,
   two calls where one should do), and what you would change. Tools you missed
   that do not exist belong here too.
4. **Saving tokens.** Where your tokens went with little to show for them (long
   outputs, files read again, checks repeated, retries), and concrete changes,
   to the tool or to how an agent works, that would save them.

Start no check, search, proof attempt or attach, and change no other file:
the checker tools in this session only read records. When the file is
written, end your turn.
"""


def _resumable(stage: Stage, ws: Workspace, name: str, files: TurnFiles) -> int | None:
    """Prepare the report session to resume the stage author's conversation: a copy of its
    session binding, and its usage records (so a figure the agent restates for the whole
    conversation is not counted again). The number of usage records copied; None when there
    is no session to resume."""

    root = ws.target_root(name)
    author = stage.turn_files(ws, name)
    for path in (files.log, files.events, files.session, files.usage):
        safe_io.unlink(root, path)
    if not safe_io.is_regular_file(root, author.session):
        return None
    try:
        safe_io.write_text(root, files.session, safe_io.read_text(root, author.session))
    except (OSError, UnicodeDecodeError):
        return None
    records = usage_records.load(author.usage, root)
    if records:
        safe_io.write_json(root, files.usage, usage_records.compose(records))
    return len(records)


def _own_usage(ws: Workspace, name: str, files: TurnFiles, copied: int) -> float | None:
    """Rewrite the report session's usage file to hold its own records alone (those after the
    ``copied`` ones); their cost, None when one is unpriced."""

    root = ws.target_root(name)
    records = usage_records.load(files.usage, root)[copied:]
    try:
        safe_io.write_json(root, files.usage, usage_records.compose(records))
    except OSError:
        pass
    costs = [record.get("total_cost_usd") for record in records]
    priced = [float(cost) for cost in costs if isinstance(cost, (int, float))]
    return round(sum(priced), 4) if len(priced) == len(costs) else None


def run_report(stage: Stage, ws: Workspace, name: str, settings: AgentSettings, *, minutes: float,
               outcome: str | None = None) -> dict[str, Any]:
    """One report session on ``name``'s last stage, ended at ``minutes``: what it took and cost."""

    return _run_session(stage, ws, name, settings, minutes=minutes, outcome=outcome, kind="report",
                        files=report_turn_files(stage, ws, name),
                        target=report_file(stage, stage.package_dir(ws, name)), text=report_text)


def run_feedback(stage: Stage, ws: Workspace, name: str, settings: AgentSettings, *, minutes: float,
                 outcome: str | None = None) -> dict[str, Any]:
    """One feedback session on ``name``'s last stage, ended at ``minutes``: what it took and cost."""

    return _run_session(stage, ws, name, settings, minutes=minutes, outcome=outcome, kind="feedback",
                        files=feedback_turn_files(stage, ws, name),
                        target=feedback_file(stage, stage.package_dir(ws, name)), text=feedback_text)


def _run_session(stage: Stage, ws: Workspace, name: str, settings: AgentSettings, *, minutes: float,
                 outcome: str | None, kind: str, files: TurnFiles, target: Path,
                 text: Callable[..., str]) -> dict[str, Any]:
    """One session after the run on ``name``'s last stage, resuming its author's conversation
    when it can, read only, ended at ``minutes``; ``kind`` names it in the role and the label."""

    from .turns import _guard

    package = stage.package_dir(ws, name)
    settings = replace(settings, checker_role="reporter", checker_stage=stage.command)
    guarded = _guard(stage, ws, name, {})
    began = time.monotonic()
    resume_turns()
    timer = threading.Timer(max(0.0, minutes) * 60, end_turns)
    timer.daemon = True
    timer.start()
    copied = _resumable(stage, ws, name, files)
    resumed = copied is not None
    label = f"{name} ({kind})"
    try:
        message = text(stage, ws, name, outcome=outcome, minutes=minutes, resumed=resumed)
        status = guarded(kind, run_turn, settings, message, files, cwd=ws.target_root(name), package=package,
                         resume=resumed, follow_up=message if resumed else None, label=label,
                         env=dict(os.environ))
        if resumed and status == FAILED and not stop_requested():
            # The conversation could not be continued (the agent's own records of it are gone, say):
            # a fresh session, from the stage's logs and records.
            _own_usage(ws, name, files, copied or 0)
            copied, resumed = 0, False
            message = text(stage, ws, name, outcome=outcome, minutes=minutes, resumed=False)
            status = guarded(kind, run_turn, settings, message, files, cwd=ws.target_root(name),
                             package=package, label=label, env=dict(os.environ))
    finally:
        timer.cancel()
        resume_turns()
    seconds = time.monotonic() - began
    cost = _own_usage(ws, name, files, copied or 0)
    return {"status": status, "resumed": resumed, "seconds": round(seconds, 1), "cost_usd": cost,
            "file": str(target), "written": target.is_file(), "log": str(files.log)}


def summarize(stage: str, level: str, minutes: float, targets: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """The ``report_session`` (or ``feedback_session``) entry of ``run.json``: per target, and summed."""

    costs = [found.get("cost_usd") for found in targets.values()]
    return {"stage": stage, "level": level, "limit_minutes": minutes,
            "seconds": round(sum(float(found.get("seconds") or 0) for found in targets.values()), 1),
            "cost_usd": round(sum(float(c) for c in costs if c is not None), 4)
            if costs and all(c is not None for c in costs) else None,
            "targets": {name: dict(found) for name, found in targets.items()}}
