"""Running one stage: parse its options, give every target one agent turn, then
judge what the agents left behind.

A target passes a stage only if its agent finished *and* the stage accepts the
result (by default: the next stage's prerequisites would; see
`Stage.accepts`), so an incomplete package is caught here rather than when the
next stage starts. A run starts one checker daemon (`checker_session`)
before the prerequisite check and stops it at the end: the agents' checks go
through it, and the prerequisite checks read its ledger rather than the result
files an agent could have written.
"""

from __future__ import annotations

import os
import sys
from dataclasses import replace
from pathlib import Path

from . import ghost_protocol, run_budget
from .agents import (
    INTERRUPTED,
    RATE_LIMITED,
    AgentSettings,
    command_line,
    stop_requested,
    stoppable,
)
from .agents.backends import subagent_version_problem
from .criteria import abstraction_criterion_problem
from .falsification import DISPROVED
from .problem import NoManifest, TurnRunning
from .refinement_budget import (
    CHECK_MINUTES_ENV,
    CRITERION_EVIDENCE_MINUTES_ENV,
    INVARIANT_MINUTES_ENV,
)
from .review import DialogueOutcome, RecordClient, Reviewed
from .service_session import checker_session
from .stage_options import StageOptions, parse_options, usage_ceiling
from .stages import (
    READ_ONLY,
    STAGES,
    AbstractionStage,
    Stage,
)
from .stages.direct import given_proof
from .tool_problem import FILE as TOOL_PROBLEM_FILE
from .tool_problem import TOOL_PROBLEM
from .turns import _handoff_failures, _judge_settings, _progress, _review_rounds, _run_turns, _say
from .vc_options import SELECTION_OFF_ENV, framing_off, selection_off, vc_mode
from .workspace import Workspace


def _exit_status(statuses: list[int]) -> int:
    """A rate limit is reported only when nothing failed for a worse reason;
    a disproof, only when nothing failed at all."""

    worse = [status for status in statuses if status not in (0, RATE_LIMITED, DISPROVED)]
    if worse:
        return worse[0]
    if RATE_LIMITED in statuses:
        return RATE_LIMITED
    return DISPROVED if DISPROVED in statuses else 0


#: Said at the start and in the results of a stage whose agents run unsandboxed
#: (`--no-sandbox`; the `tlaps` stage): full trust.
NOT_PROTECTED = ("evidence not protected: the agents can write the checker's records, which go to a store "
                 "of their own and count in this run alone")


def _sandbox_problem(agents: set[str]) -> str | None:
    """Why these agents cannot run sandboxed here, or None."""

    from .agents.sandbox import SandboxError, preflight

    try:
        for agent in sorted(agents):
            preflight(agent)
    except SandboxError as exc:
        return str(exc)
    return None


def _summarize_reviews(reviews: dict[str, DialogueOutcome]) -> dict[str, str]:
    """Print each target's review outcome; return the ones the judge did not accept."""

    if not reviews:
        return {}
    print("\nIndependent review:")
    unaccepted: dict[str, str] = {}
    for name, outcome in reviews.items():
        if outcome.accepted:
            print(f"  {name:<20}accepted after {outcome.rounds} round(s)")
            continue
        if outcome.problem is not None:
            message = f"review incomplete: {outcome.problem}"
        else:
            ids = ", ".join([*(f.id for f in outcome.unresolved), *(e.id for e in outcome.pending)])
            message = f"judge did not accept after {outcome.rounds} round(s); open: {ids}"
        print(f"  {name:<20}{message}")
        unaccepted[name] = message
    return unaccepted


def _prerequisites(stage: Stage, ws: Workspace, ledger: RecordClient | None) -> bool:
    print("Prerequisites:")
    if not stage.check(ws, ws.targets, ledger):
        print("\nStopped: prerequisites are not met.")
        return False
    return True


def execute(stage: Stage, options: StageOptions) -> int:
    with vc_mode(selection_off=options.smt_premise_selection_off, framing_off=options.goal_framing_off):
        return _execute_stage(stage, options)


def _execute_stage(stage: Stage, options: StageOptions) -> int:
    # Read by the direct stage (`DirectInferenceStage.ghost_enabled`); the agents' checker server gets it
    # from its arguments (`AgentSettings.with_ghost`), not from this environment.
    if options.with_ghost:
        os.environ[ghost_protocol.WITH_GHOST_ENV] = "1"
    else:
        os.environ.pop(ghost_protocol.WITH_GHOST_ENV, None)
    ws = Workspace(
        list(options.names) or [Path.cwd().name],
        opts={
            "revise": options.revise,
            "given_invariant": given_proof.get() is not None,
            "given_failed_goals": given_proof.get() or "",
            "check_minutes": f"{options.check_minutes:g}",
            "invariant_minutes": f"{options.invariant_minutes:g}",
            "recheck_minutes": f"{options.recheck_minutes:g}",
            "recheck": options.recheck,
            "abstraction_mode": options.abstraction_mode,
            "agent": options.agent,
            "sketch": options.sketch,
            "ghost_review": options.judge_rounds != 0,
            "with_ghost": options.with_ghost,
        },
        level=options.level,
    )
    settings = AgentSettings(
        agent=options.agent,
        model=options.model,
        effort=options.effort,
        retries=options.retries,
        max_wait=options.max_wait * 3600,
        usage_ceiling=usage_ceiling(options),
        sandbox=options.sandbox and stage.sandboxed,
        checker_stage=stage.command,
        sketch=options.sketch,
        with_ghost=options.with_ghost,
    )
    if isinstance(stage, AbstractionStage) and options.abstraction_criterion is not None:
        _say("--abstraction-criterion is legacy: no stage records it; abstract uses abstraction-checks.json")
    print(f"── {stage.title} ──")
    confinement = "sandbox" if settings.sandbox else "NO SANDBOX"
    nested = f"   (child targets: {'/'.join(options.level)})" if options.level else ""
    print(f"targets: {', '.join(ws.targets)}   agent: {settings.agent} ({confinement})   "
          f"parallel: {options.parallel}{nested}")
    if not settings.sandbox:
        print(NOT_PROTECTED)
    print()
    if not (options.check_only or options.dry_run):
        if (problem := subagent_version_problem(settings)) is not None:
            print(f"Stopped: {problem}")
            return 1
        if settings.sandbox:
            problem = _sandbox_problem({settings.agent, _judge_settings(settings, options).agent})
            if problem is not None:
                print(f"Stopped: {problem}")
                return 1
        limits = {CHECK_MINUTES_ENV: options.check_minutes, INVARIANT_MINUTES_ENV: options.invariant_minutes,
                  CRITERION_EVIDENCE_MINUTES_ENV: options.criterion_evidence_minutes}
        with checker_session(limits, sandboxed=settings.sandbox) as ledger:
            # The problem every check of this stage reads (`inveil.problem`), before any runs.
            for name in ws.targets:
                if not stage.unsafe_inputs(stage.package_dir(ws, name)):
                    try:
                        restored = stage.record_problem(stage.package_dir(ws, name))
                    except TurnRunning as exc:
                        print(f"Stopped: {name}: {exc}; its problem is not read while that turn runs")
                        return 1
                    except NoManifest as exc:
                        print(f"Stopped: {name}: {exc}")
                        return 1
                    if restored:
                        _say(f"{name}: RESTORED {', '.join(restored)}, which a turn that did not end changed. "
                             f"They are {READ_ONLY}.")
            if isinstance(stage, AbstractionStage):
                problem = abstraction_criterion_problem(options, ws.targets)
                if problem is not None:
                    print(f"Stopped: {problem}")
                    return 1
            if not _prerequisites(stage, ws, ledger):
                return 1
            return _execute(stage, ws, replace(settings, checker_socket=ledger.socket), options, ledger)
    # Neither runs a check, so no daemon: the prerequisites are read from the package's files.
    if not _prerequisites(stage, ws, None):
        return 1
    if options.dry_run:
        for name in ws.targets:
            files = stage.turn_files(ws, name)
            files.prompt.parent.mkdir(parents=True, exist_ok=True)
            files.prompt.write_text(stage.build_prompt(ws, name), encoding="utf-8")
            command = " ".join(command_line(settings, package=stage.package_dir(ws, name)))
            print(f"\n{name}: {command} < {files.prompt}")
            if _review_rounds(stage, options) and isinstance(stage, Reviewed):
                judge = stage.judge_files(ws.work_dir(name))
                judge.prompt.write_text(stage.judge_prompt(stage.package_dir(ws, name), name), encoding="utf-8")
                judge_settings = _judge_settings(settings, options)
                command = " ".join(command_line(judge_settings, package=stage.package_dir(ws, name)))
                print(f"{name} (judge): {command} < {judge.prompt}")
    return 0


def _execute(stage: Stage, ws: Workspace, settings: AgentSettings, options: StageOptions, ledger: RecordClient) -> int:
    reviews: dict[str, DialogueOutcome] = {}
    changed: dict[str, str] = {}
    statuses = _run_turns(stage, ws, settings, options, reviews, ledger, changed)
    if stop_requested() or INTERRUPTED in statuses.values():
        return INTERRUPTED
    # A target whose agent changed the problem is rejected, whatever else it left.
    finished = [name for name in ws.targets if statuses.get(name) == 0 and name not in changed]
    rejected = [*_handoff_failures(stage, ws, finished, ledger), *changed]
    unpublished: dict[str, str] = {}
    for name in finished:
        if name in rejected:
            continue
        # Under --judge-strict a target the judge has not accepted fails, so its
        # output is not published either.
        if options.judge_strict and name in reviews and not reviews[name].accepted:
            continue
        try:
            stage.after_accepted(ws, name, ledger)
        except (OSError, UnicodeError, ValueError) as exc:
            unpublished[name] = str(exc)

    stage.summarize(ws, ws.targets)
    if not settings.sandbox:
        print(f"  {NOT_PROTECTED}")
    unreviewed = _summarize_reviews(reviews)
    if options.judge_strict:
        rejected = [*rejected, *(name for name in unreviewed if name not in rejected)]
    disproved = [name for name, status in statuses.items() if status == DISPROVED]
    if disproved:
        print("\nDisproved (counterexample; `inveil infer-run` records it): " + ", ".join(disproved))
    reported = [name for name, status in statuses.items() if status == TOOL_PROBLEM]
    if reported:
        print("\nTool problem reported (not failed, nothing established; after a fix, --resume continues the "
              "session):")
        for name in reported:
            print(f"  {name}: {ws.work_dir(name) / TOOL_PROBLEM_FILE}")
    problems = [
        *(f"{name}: agent ended with status {status}" for name, status in statuses.items()
          if status and status not in (DISPROVED, TOOL_PROBLEM) and name not in changed),
        *(f"{name}: {message}" for name, message in changed.items()),
        *(f"{name}: output not accepted by {stage.acceptor_for(ws, name)}" for name in rejected
          if name not in unreviewed and name not in changed),
        *(f"{name}: {message}" for name, message in unreviewed.items() if options.judge_strict),
        *(f"{name}: could not finalize output ({message})" for name, message in unpublished.items()),
    ]
    if problems:
        print("\nProblems:")
        for problem in problems:
            print(f"  {problem}")
    status = _exit_status(list(statuses.values()))
    # Another target's disproof masks no failure here.
    if (rejected or unpublished) and status in (0, DISPROVED):
        return 1
    return status


def run_stage(command: str, argv: list[str]) -> int:
    """Entry point for an inference or TLAPS stage."""
    stage = STAGES[command]
    try:
        options = parse_options(stage, argv)
    except SystemExit as exc:
        return exc.code if isinstance(exc.code, int) else 2
    with stoppable(), run_budget.scope(options.total_minutes):
        checkpoints = []
        ws = Workspace(list(options.names) or [Path.cwd().name], level=options.level)
        saved_by_target = {}
        if options.resume:
            saved_by_target = {name: _progress(stage, ws, options, name).load() for name in ws.targets}
            # A pipeline can resume a stage after its completed checkpoint was retired.
            # In that case the enclosing run has already validated the mode.
            enclosing = {"goal_framing_off": framing_off(), "smt_premise_selection_off": selection_off()}
            try:
                modes = [saved or enclosing for saved in saved_by_target.values()]
                if SELECTION_OFF_ENV in os.environ:
                    modes.append(enclosing)
                options = options.resume_vc_options(modes)
            except ValueError as exc:
                print(exc, file=sys.stderr)
                return 2
        if not (options.check_only or options.dry_run):
            for name in ws.targets:
                progress = _progress(stage, ws, options, name)
                # Keep the old review checkpoint during resumed prerequisites.
                saved = saved_by_target.get(name, {})
                if saved:
                    saved["resume_command"] = progress.value["resume_command"]
                progress.value.update(saved)
                if not saved:
                    progress.root.mkdir(parents=True, exist_ok=True)
                    progress.save(phase='prerequisites', role='checker', state='running')
                checkpoints.append(progress)
        try:
            return execute(stage, options)
        except (KeyboardInterrupt, SystemExit) as error:
            for progress in checkpoints:
                saved = progress.load()
                if saved.get('state') == 'interrupted':
                    continue
                progress.value.update(saved)
                progress.interrupt(error)
                _say(f"{progress.value['target']}: interrupted at {progress.path}; "
                     f"resume: {progress.value['resume_command']}")
            raise
