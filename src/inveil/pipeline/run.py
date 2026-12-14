"""Run invariant inference on one or more targets, with optional sketches."""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import shlex
import sys
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path
from typing import Any

from .. import ghost_protocol, report_session, run_budget, safe_io, veil_display
from .. import problem as problem_record
from ..agents import INTERRUPTED, OUT_OF_TIME, stop_requested
from ..driver import run_stage
from ..falsification import DISPROVED
from ..given_invariant import GIVEN_NOT_INDUCTIVE, REPORT_FILE, GivenInvariant, counterexample_report
from ..inductive import text_digest
from ..lean import VeilRunnerError
from ..refinement_budget import (
    CHECK_MINUTES_ENV,
    CRITERION_EVIDENCE_MINUTES_ENV,
    INVARIANT_MINUTES_ENV,
)
from ..service_session import checker_session
from ..stage_options import options_for, options_from_args, stage_parser, usage_ceiling
from ..stages import STAGES
from ..stages.direct import DirectInferenceStage, given_proof, require_inductive
from ..state import outcome_path, private_directory
from ..tool_problem import TOOL_PROBLEM
from ..vc_options import vc_mode
from ..workspace import RUN_DIR_ENV, Workspace
from . import chain as chain_rounds
from . import ghost as ghost_levels
from . import record, safety_export
from .record import RunRecord


def _record_problems(targets: list[str]) -> bool:
    """Record each target's problem as it stands (`Stage.record_problem`),
    before the trace tools read it. False when another driver's turn still
    runs on one (`problem.TurnRunning`)."""

    stage = STAGES["direct"]
    ws = Workspace(targets)
    for name in targets:
        package = ws.work_dir(name) / "inference"
        if not (package / "inference.json").is_file() or stage.unsafe_inputs(package):
            continue  # nothing to record, or what the first stage stops on (`Stage.input_problem`)
        try:
            restored = stage.record_problem(package)
        except problem_record.TurnRunning as exc:
            print(f"inveil: {name}: {exc}; its problem is not read while that turn runs", file=sys.stderr)
            return False
        if restored:
            print(f"{name}: RESTORED {', '.join(restored)}, which a turn that did not end changed")
    return True


def _render_disproof(name: str, found: dict[str, Any]) -> str:
    """Show a counterexample and the evidence for stopping the run."""

    if refutation := found.get("lean_refutation"):
        return (f"{name}: DISPROVED by Lean refutation (record {found.get('run_id')})\n"
                f"  kernel-checked statement: {refutation['statement']}\n"
                "  Check the package for a porting defect against the upstream specification.")
    if (review := found.get("judge_review")) is not None:
        goal = f" of temporal goal {review['goal']}" if review.get("goal_kind") == "temporal" else ""
        return (f"{name}: DISPROVED by a judge-reviewed counterexample{goal} (record {found.get('run_id')})\n"
                f"  instance: {review['sorts']} {review['theory']}\n"
                f"  replay blocked: {review['replay_blocker']}\n"
                f"  judge: {review['reasons']}")
    certificate = found.get("certificate") or {}
    instance = certificate.get("instance") or {}
    lines = [f"{name}: DISPROVED by a certified counterexample (record {found.get('run_id')})",
             f"  instance: {instance.get('sorts')} {instance.get('theory')} ({instance.get('note')})"]
    if certificate.get("goal_kind") == "temporal":
        lasso = certificate["trace"]["lasso"]
        lines.append(f"  violated temporal goal {lasso['goal']}, loop starts at state {lasso['loop_start']}")
        if defect := lasso.get("porting_defect"):
            lines.append(f"  reported porting defect: {defect}")
    else:
        violated = certificate.get("violated") or {}
        lines.append(f"  violated: {', '.join(violated.get('clauses', []))} at state {violated.get('state')}")
    for state in (certificate.get("trace") or {}).get("states", []):
        lines.append(f"  [{state.get('index')}] {veil_display.render(state.get('transition'))}: "
                     f"{veil_display.render(state.get('fields'))}")
    return "\n".join(lines)


def _certified_disproofs(ledger: Any, outer: Workspace, targets: list[str]) -> dict[str, dict[str, Any]]:
    """The targets an agent's model concern disproved
    (`CheckerService.certification_status`), with each disproof."""

    from ..checker_daemon import DaemonError

    found = {}
    for name in targets:
        package = outer.work_dir(name) / "inference"
        if not (package / "inference.json").is_file():
            continue
        try:
            status = ledger.certification_status(package)
        except (DaemonError, OSError, ValueError, TimeoutError) as exc:
            print(f"{name}: could not read the certification status: {exc}", file=sys.stderr)
            continue
        if isinstance(status.get("disproof"), dict):
            found[name] = status["disproof"]
    return found


@contextlib.contextmanager
def _chain_session(limits: dict[str, Any], options: Any, run: dict[str, Any]) -> Iterator[Any]:
    """The chain's checker session, sandboxed as the run's agents are
    (``options.sandbox``: an unsandboxed one would put the daemon in full
    trust); when the chain ends (not interrupted), the disproofs its agents'
    model concerns certified are taken before the service closes."""

    with checker_session(limits, sandboxed=options.sandbox) as ledger:
        yield ledger
        if not stop_requested() and ledger is not None and "outer" in run:
            for name, disproof in _certified_disproofs(ledger, run["outer"], [
                    name for name in run["targets"] if name not in run["disproved"]]).items():
                run["disproved"][name] = disproof
                print(_render_disproof(name, disproof))


def _write_outcome(work_dir: Path, outcome: str, details: dict[str, Any] | None = None) -> None:
    """A target's run outcome (`state.outcome_path` of the package in
    ``work_dir``): proved, disproved or not_converged, with a disproved run's
    certificate; in the state directory, which no agent reads."""

    path = outcome_path(work_dir / "inference")
    private_directory(path.parent)
    path.write_text(json.dumps({"outcome": outcome, **(details or {})}, indent=2) + "\n", encoding="utf-8")


def _pin_run_dir(outer: Workspace) -> None:
    """Keep a batch's targets where they are once it narrows to one: a
    single-target workspace (every later stage's `Workspace(names)`) roots
    its target at the working directory itself, unless `RUN_DIR_ENV` says
    where the targets are. `_infer_run` puts it back when the run ends."""

    if not outer.single and os.environ.get(RUN_DIR_ENV) is None:
        os.environ[RUN_DIR_ENV] = str(outer.cwd)


def _infer_run(argv: list[str], *, program: str | None = None) -> int:
    """`_infer_chain`, then each target's outcome (`_write_outcome`): disproved
    (an agent's model concern established a counterexample), proved, or not converged. An interrupted run,
    and `--check` or `--dry-run`, which end no run, write none. Exit 0 only when
    every target is proved; a failure keeps its code; otherwise, a disproved
    target makes it `DISPROVED`."""

    run: dict[str, Any] = {"disproved": {}, "program": program}
    previous = os.environ.get(RUN_DIR_ENV)
    try:
        code = _infer_chain(argv, run=run)
    finally:
        if previous is None:
            os.environ.pop(RUN_DIR_ENV, None)
        else:
            os.environ[RUN_DIR_ENV] = previous
    if run.get("targets") is not None and code != INTERRUPTED:
        outer = run["outer"]
        outcomes: dict[str, str] = {}

        def write(name: str, outcome: str, details: dict[str, Any]) -> None:
            outcomes[name] = outcome
            obligations = run.get("obligations", {}).get(name, {})
            _write_outcome(outer.work_dir(name), outcome, {**details, **obligations})

        for name, found in run["disproved"].items():
            write(name, "disproved", found)
        for name in run["targets"]:
            if name in run["disproved"]:
                continue
            if found_report := run.get("given_counterexample"):
                write(name, "given_not_inductive", {"reported_by": "author", "counterexample": found_report})
            elif code == OUT_OF_TIME:
                # The run's total time ran out (`run_budget`): the budget and the stage it was in.
                write(name, "out_of_time", {"exit_code": code, "stage": run.get("stage"),
                                            "total_minutes": run.get("total_minutes")})
            elif code == TOOL_PROBLEM:
                # An author reported a tool problem (`inveil.tool_problem`): the stage it stopped in.
                write(name, "tool_problem", {"exit_code": code, "stage": run.get("stage")})
            elif code == 0 and not run.get("complete", True):
                # A path without a solver: its forward stages ended, and nothing was proved.
                outcomes[name] = "forward_only"
            else:
                write(name, "proved" if code == 0 else "not_converged", {"exit_code": code})
        if run.get("record") is not None:
            for target, groups in run.get("obligations", {}).items():
                if "theorem_goal" in groups:
                    run["record"].data.setdefault("proof_goal_counts", {})[target] = {
                        k: [v["proved_count"], len(v["goals"])] for k, v in groups.items()
                        if isinstance(v, dict) and "proved_count" in v}
            run["record"].finish(outcomes, result_layers={
                name: _result_layer(run.get("obligations", {}).get(name, {})) for name in outcomes})
            # The original verdict and timings describe the inference run. Exporting
            # these sources includes a separate Lean check after the run has ended.
            for name, prepared in run.get("safety_exports", {}).items():
                if outcomes.get(name) != "proved":
                    continue
                try:
                    if isinstance(prepared, Exception):
                        raise prepared
                    print(f"{name}: checking the exported safety theorem", flush=True)
                    proof = safety_export.export(prepared)
                    print(f"{name}: checked Lean safety proof at {proof}")
                except (OSError, ValueError, RuntimeError) as exc:
                    print(f"{name}: inference succeeded, but Lean safety export failed: {exc}", file=sys.stderr)
                    code = 1
            if run.get("report") is not None and not stop_requested():
                # The outcome is written: the report session changes nothing measured.
                _report_session(run, outcomes)
    # The targets left all proved: a disproved one still keeps the run from succeeding.
    return DISPROVED if code == 0 and run["disproved"] else code


def _result_layer(obligations: dict[str, Any]) -> str:
    """The layer a target's result is on: the chain's or the ghost model's when one was delivered."""
    if obligations.get("chain_delivery"):
        return "chain"
    return "ghost" if obligations.get("ghost_delivery") else "baseline"


def _report_session(run: dict[str, Any], outcomes: dict[str, str]) -> None:
    """After the run, the report session of its last stage (`inveil.report_session`), then with
    ``--feedback`` its feedback session: one each per target the stage ran on, under a checker
    service of their own and no deadline, so outside the run's time; recorded as
    ``report_session`` and ``feedback_session`` in the run's record, apart from the run's time
    and cost. A failure of either changes nothing of the run."""

    from ..agents import AgentSettings, stoppable

    found = run["record"].data.get("stages") or []
    if not found:
        return
    last = found[-1]
    command = last["command"]
    stage = STAGES[command]
    stage_label = last["element"] if last.get("element") in ("temporal", "refinement", "theorem_goal") else command
    level = tuple(part for part in str(last.get("level") or "").split("/") if part)
    ws = Workspace(run["targets"], level=level)
    # A target whose stage ran no agent (`--recheck`, a stop before its turn) has nothing to report on.
    names = [name for name in last.get("targets") or [] if name in run["targets"]
             and (stage.turn_files(ws, name).session.is_file() or stage.turn_files(ws, name).log.is_file())]
    if not names:
        return
    report = run["report"]
    options = report["options"]
    settings = AgentSettings(agent=options.agent, model=options.model, effort=options.effort, retries=options.retries,
                             max_wait=options.max_wait * 3600, sandbox=options.sandbox and stage.sandboxed,
                             usage_ceiling=usage_ceiling(options))
    sessions = [(kind, minutes, run_session) for kind, minutes, run_session in (
        ("report", report.get("minutes"), report_session.run_report),
        ("feedback", report.get("feedback"), report_session.run_feedback)) if minutes is not None]
    for kind, minutes, run_session in sessions:
        if stop_requested():
            break
        print(f"\n=== {kind} session: {stage_label}{' on ' + last['level'] if last.get('level') else ''} "
              f"(at most {minutes:g} min each, outside the run's time) ===", flush=True)
        done: dict[str, dict[str, Any]] = {}
        try:
            with stoppable(), checker_session(report["limits"], sandboxed=settings.sandbox) as ledger:
                for name in names:
                    if stop_requested():
                        break
                    done[name] = run_session(stage, ws, name, replace(settings, checker_socket=ledger.socket),
                                             minutes=minutes, outcome=outcomes.get(name))
                    print(f"{name}: {kind} session ended with status {done[name]['status']} "
                          f"({done[name]['seconds']:g} s): {done[name]['file']}"
                          + ("" if done[name]["written"] else " (not written)"), flush=True)
        except Exception as exc:  # the run's outcome is written; a session that fails takes nothing from it
            print(f"inveil: the {kind} session failed: {exc}", file=sys.stderr)
        if done:
            run["record"].post_run_session(kind, report_session.summarize(
                stage_label, str(last.get("level") or ""), minutes, done))


class Chain:
    """One run: its options, its plan, and where it is."""

    def __init__(self, args: argparse.Namespace, options: Any, pipeline: str, targets: list[str],
                 run: dict[str, Any], *, program: str) -> None:
        self.args = args
        self.options = options
        self.pipeline = pipeline
        self.targets = targets
        self.run_state = run
        self.program = program
        self.inert = options.check_only or options.dry_run
        self.ledger: Any = None
        #: The run's record (`inveil.pipeline.record`); none for --check and --dry-run.
        self.record: RunRecord | None = None

    def tlaps_flags(self) -> list[str]:
        return replace(self.options, sketch=False).flags(resume=False)

    def resume_command(self, command: str, names: list[str]) -> str:
        args = self.args
        if command == "tlaps":
            resume = shlex.join(["inveil", "tlaps", "--resume", *self.tlaps_flags(), *names])
        else:
            resume = shlex.join([
                "inveil", self.program, "--from=direct", "--resume", f"--pipeline={self.pipeline}",
                f"--total-minutes={args.total_minutes:g}",
                *([f"--given-invariant={args.given_invariant.resolve()}"] if getattr(args, "given_invariant", None) else []),
                *(["--tlaps"] if args.tlaps else []), *(["--no-report"] if getattr(args, "no_report", False) else []),
                *(["--feedback"] if getattr(args, "feedback", False) else []),
                *([f"--report-minutes={args.report_minutes:g}"]
                  if getattr(args, "report_minutes", report_session.DEFAULT_REPORT_MINUTES)
                  != report_session.DEFAULT_REPORT_MINUTES else []), *self.options.flags(resume=False), *names])
        if os.environ.get(RUN_DIR_ENV):
            resume = shlex.join(["env", f"{RUN_DIR_ENV}={os.environ[RUN_DIR_ENV]}"]) + " " + resume
        return resume

    def launch(self, command: str, arguments: list[str], *, element: str | None = None,
               mode: str = "simplify") -> int:
        if stop_requested():
            return INTERRUPTED
        names = list(self.options.names)
        resume = self.resume_command(command, names)
        run = self.run_state
        run["stage"] = element if element in ("temporal", "refinement", "theorem_goal") else command
        if run_budget.expired():
            return OUT_OF_TIME
        # The stages after this one, for the author's continuation message (`run_budget.ahead`).
        os.environ[run_budget.AHEAD_ENV] = "tlaps" if command != "tlaps" and self.args.tlaps else ""
        if self.record is not None and command != "tlaps":
            # With no named target the stage runs on the current directory's (`self.targets`), which
            # the report and feedback sessions read from the record.
            self.record.began(names or list(self.targets), command=command, element=element, mode=mode)
        try:
            status = run_stage(command, arguments)
        except (KeyboardInterrupt, SystemExit):
            print(f"inveil: interrupted in {command}; resume: {resume}", file=sys.stderr, flush=True)
            raise
        if status == INTERRUPTED or stop_requested():
            print(f"inveil: interrupted in {command}; resume: {resume}", file=sys.stderr, flush=True)
            return INTERRUPTED
        if self.record is not None and command != "tlaps":
            self.record.ended(OUT_OF_TIME if run_budget.expired() else status)
        if status == OUT_OF_TIME or run_budget.expired():
            return OUT_OF_TIME
        # A turn's model concern may have certified a trace.
        newly = (_certified_disproofs(self.ledger, run["outer"], self.targets)
                 if self.ledger is not None and "outer" in run else {})
        for name, found in newly.items():
            run["disproved"][name] = found
            print(_render_disproof(name, found))
            self.targets.remove(name)
        if newly:
            if not self.targets:
                return DISPROVED
            # Keep the remaining targets and their original run directory.
            _pin_run_dir(run["outer"])
            self.options = options_for(self.options, [n for n in self.options.names if n in self.targets])
            if status == DISPROVED:
                return 0
        return status

    # ── the run ─────────────────────────────────────────────────────────────

    def run(self, *, resume: bool, goal_stage: str | None) -> int:
        if self.pipeline == "ghost":
            code = ghost_levels.run(self)
            stage = "the ghost refinement pipeline"
        elif self.pipeline == "chain" and not goal_stage:
            code = chain_rounds.run(self, prior_entries=self.run_state.get("prior_chain_entries", 0))
            stage = "the refinement chain pipeline"
        else:
            stage = goal_stage or "direct"
            print(f"\n=== inveil {stage} ===")
            code = self.launch("direct", [*self.options.flags(resume=resume), *self.options.names],
                               element=goal_stage)
        if code == OUT_OF_TIME:
            print(f"inveil: the run's total time ({self.args.total_minutes:g} min) ran out in {stage}",
                  file=sys.stderr)
        if code or self.inert:
            return code
        ws = Workspace(self.targets)
        for name in self.targets:
            package = ws.work_dir(name) / "inference"
            if self.run_state.get("obligations", {}).get(name, {}).get("chain_delivery"):
                continue  # The chain's gate accepted it (`pipeline.chain`).
            # An accepted ghost model whose full check holds finishes the run in place of the baseline.
            delivery = (DirectInferenceStage.publish_ghost(self.ledger, package)
                        if self.ledger is not None else None)
            if delivery is not None:
                self.run_state.setdefault("obligations", {}).setdefault(name, {})["ghost_delivery"] = delivery
                continue
            try:
                require_inductive(package, ledger=self.ledger, recheck_minutes=self.options.recheck_minutes)
            except (OSError, ValueError) as exc:
                print(f"{name}: inference route not established ({exc})", file=sys.stderr)
                return 1
        if self.args.tlaps:
            print("\n=== inveil tlaps ===")
            return self.launch("tlaps", [*self.tlaps_flags(), *self.options.names])
        return 0


def _recorded(found: list[dict[str, Any] | None]) -> dict[str, Any] | None:
    """The record of the last run on ``targets``, when each has one and they agree on the path and
    on where the run stopped; None otherwise."""

    if not found or any(data is None for data in found):
        return None
    first = found[0]
    assert first is not None
    same = all(data is not None and data.get("pipeline") == first.get("pipeline")
               and record.resume_step(data) == record.resume_step(first) for data in found)
    return first if same else None


def _parser(program: str) -> argparse.ArgumentParser:
    parser = stage_parser(prog=f"inveil {program}")
    parser.description = "Infer an invariant on the target model."
    parser.add_argument("--given-invariant", type=Path, metavar="FILE",
                        help="prove these fixed clauses on one target with the direct pipeline")
    parser.add_argument("--pipeline", choices=("direct", "sketch", "ghost", "chain"),
                        help="sketch first on a scratch model, work directly on the target model, "
                        "refine a chain of models that ends in the target with ghost fields (ghost), or build "
                        "a refinement chain for safety or prove temporal goals directly on the target (chain, default)")
    parser.add_argument("--level-minutes", type=float, default=ghost_levels.DEFAULT_LEVEL_MINUTES, metavar="MINUTES",
                        help="--pipeline ghost: the time of one attempt at a level, its model and its migration "
                        f"(default: {ghost_levels.DEFAULT_LEVEL_MINUTES:g})")
    parser.add_argument("--from", dest="start", metavar="STAGE",
                        help="first stage to run; --resume uses the recorded stage by default")
    parser.add_argument(
        "--tlaps",
        action="store_true",
        help="afterwards, prove the original TLAPS-Bench theorem from the invariant (optional stage)",
    )
    parser.add_argument(
        "--report-minutes", type=float, default=report_session.DEFAULT_REPORT_MINUTES, metavar="MINUTES",
        help="after the run, the last stage's agent writes an analysis report in a session of at most this long, "
        "outside the run's time; its time and cost are recorded apart (run.json report_session; default: "
        f"{report_session.DEFAULT_REPORT_MINUTES:g})")
    parser.add_argument("--no-report", action="store_true", help="no report session after the run")
    parser.add_argument(
        "--feedback", action="store_true",
        help="after the run (and its report session), interview the last stage's agent about the tool: advice for "
        "later agents, what does not make sense, poorly designed tools, ways to save tokens; written to "
        f"<stage>-feedback.md in a session of at most {report_session.DEFAULT_FEEDBACK_MINUTES:g} min, outside the "
        "run's time, its cost recorded apart (run.json feedback_session)")
    return parser


def _infer_chain(argv: list[str], *, run: dict[str, Any]) -> int:
    """Parse a run's options, decide its path and its plan, and run it (`Chain.run`) under one
    checker service and one total time."""

    program = run.get("program") or "infer-run"
    try:
        args = _parser(program).parse_args(argv)
    except SystemExit as exc:
        return exc.code if isinstance(exc.code, int) else 2
    # The run's total time (the stage option, given to the whole run here: `run_budget`).
    if args.total_minutes is None:
        args.total_minutes = run_budget.DEFAULT_TOTAL_MINUTES
    if args.total_minutes <= 0:
        print("--total-minutes must be positive", file=sys.stderr)
        return 2
    run["total_minutes"] = args.total_minutes
    if args.report_minutes <= 0:
        print("--report-minutes must be positive", file=sys.stderr)
        return 2
    try:
        options = options_from_args(args)
    except SystemExit as exc:
        return exc.code if isinstance(exc.code, int) else 2
    targets = list(options.names) or [Path.cwd().name]
    workspace = Workspace(targets)
    if args.given_invariant:
        if (len(targets) != 1 or args.pipeline not in (None, "direct") or options.sketch
                or options.with_ghost or args.tlaps):
            print("--given-invariant needs one direct proof target", file=sys.stderr)
            return 2
        args.pipeline = "direct"
    archived = None
    if args.resume:
        records = [record.load(workspace.work_dir(name) / "inference") for name in targets]
        prior_digest = (records[0] or {}).get("given_invariant_sha256")
        if prior_digest or args.given_invariant:
            try:
                matches = args.given_invariant and text_digest(args.given_invariant.read_text()) == prior_digest
            except OSError:
                matches = False
            if not matches:
                print("--resume needs the original --given-invariant file", file=sys.stderr)
                return 2
        if len(records) == 1 and records[0] is None and args.pipeline in (None, "chain"):
            archived = record.archived_chain(workspace.work_dir(targets[0]) / "inference")
        try:
            options = options.resume_vc_options([r or archived or {} for r in records])
        except ValueError as exc:
            print(exc, file=sys.stderr)
            return 2
    if args.resume and args.start is None:
        # Without a stage this would resume the first one and rerun the rest: the run's record says
        # where it was.
        recorded = _recorded(records) or archived
        if recorded is None:
            print("--resume needs --from=STAGE naming the interrupted stage: these targets have no record of "
                  "one run that says where it stopped", file=sys.stderr)
            return 2
        if recorded.get("sketch") and args.pipeline in (None, recorded["pipeline"]):
            options = replace(options, sketch=True)
        args.start = record.resume_step(recorded)
        if args.start is None:
            print("--resume: the recorded run reached its last stage; name a stage with --from to run it again",
                  file=sys.stderr)
            return 2
        if recorded["pipeline"] not in ("direct", "sketch", "chain", "ghost"):
            print(f"Cannot resume retired pipeline {recorded['pipeline']!r}. Start a direct or sketch run.",
                  file=sys.stderr)
            return 2
        if args.pipeline is None:
            args.pipeline = recorded["pipeline"]
    direct = STAGES["direct"]
    assert isinstance(direct, DirectInferenceStage)
    inert = options.check_only or options.dry_run
    if not inert and not _record_problems(targets):
        return 1
    proof_targets = {
        name for name in targets if direct.proof_goals(direct.package_dir(workspace, name))
    }
    pipeline = args.pipeline or "chain"
    goal_stage = None
    if pipeline == "chain" and len(targets) == 1 and proof_targets:
        goal_stage = direct.proof_kind(direct.package_dir(workspace, targets[0]))
    if goal_stage:
        options = replace(options, sketch=False)
    if args.resume and pipeline == "ghost" and not goal_stage:
        # The ghost pipeline does not record its restart level and round.
        print(f"--resume is not supported for --pipeline {pipeline}: start a new run", file=sys.stderr)
        return 2
    if args.resume and pipeline == "chain" and not goal_stage:
        if len(targets) != 1:
            print("chain resume requires one target", file=sys.stderr)
            return 2
        prior = records[0] or archived or {}
        if prior.get("pipeline", "chain") != "chain":
            print("the recorded run used another pipeline", file=sys.stderr)
            return 2
        try:
            chain_rounds.prepare_resume(workspace, targets[0], agent=options.agent, sandbox=options.sandbox, dry=inert)
        except (OSError, ValueError) as exc:
            print(f"cannot resume the chain author session: {exc}", file=sys.stderr)
            return 2
        entries = [int(match[1]) for s in prior.get("stages", [])
                   if isinstance(s, dict) and (match := re.fullmatch(r"chain([0-9]{1,9})", str(s.get("element"))))]
        run["prior_chain_entries"] = max(entries, default=1)
    options = replace(options, sketch=pipeline == "sketch" or options.sketch)
    # This process publishes a ghost delivery at the end (`DirectInferenceStage.publish_ghost`): the ghost
    # pipeline always, a direct or sketch run only with `--enable-with-ghost` (as its stages).
    if options.with_ghost or pipeline == "ghost":
        os.environ[ghost_protocol.WITH_GHOST_ENV] = "1"
    else:
        os.environ.pop(ghost_protocol.WITH_GHOST_ENV, None)
    if args.start not in (None, "direct"):
        print(f"--from={args.start} is not a stage of this run (direct)", file=sys.stderr)
        return 2
    fixed = None
    if args.given_invariant:
        try:
            fixed = GivenInvariant.prepare(direct.package_dir(workspace, targets[0]), args.given_invariant,
                                           resume=options.resume, dry=inert)
        except (OSError, ValueError, VeilRunnerError) as exc:
            print(f"given invariant: {exc}", file=sys.stderr)
            return 2
    run["complete"] = True
    chain = Chain(args, options, pipeline, targets, run, program=program)
    if not inert:
        outer = Workspace(targets)
        chain.record = run["record"] = RunRecord(
            pipeline, program, {name: outer.base_root(name) for name in targets}, sketch=options.sketch)
        if run.get("prior_chain_entries"):
            if records[0] is not None:
                # Continue the driver's own chronology. A copied display record is only a routing hint.
                chain.record.data["stages"] = list(records[0]["stages"])
                chain.record.data["started_at"] = records[0]["started_at"]
            elif archived:
                work = workspace.work_dir(targets[0])
                try:
                    root = workspace.target_root(targets[0])
                    safe_io.create_bytes(root, work / "run.before-resume.json", safe_io.read_bytes(root, work / record.FILE))
                except FileExistsError:
                    pass
        if fixed:
            chain.record.data["given_invariant_sha256"] = fixed.digest
        chain.record.data["goal_framing_off"] = options.goal_framing_off
        chain.record.data["smt_premise_selection_off"] = options.smt_premise_selection_off
    # One checker service for the whole run. Each stage's own session reuses
    # this one, limits and all, so it must carry the run's check limits; a stage
    # whose agents run unsandboxed makes its records unprotected from then on.
    limits = {CHECK_MINUTES_ENV: options.check_minutes, INVARIANT_MINUTES_ENV: options.invariant_minutes,
              CRITERION_EVIDENCE_MINUTES_ENV: options.criterion_evidence_minutes}
    if not inert and (not args.no_report or args.feedback):
        # The report and feedback sessions after the run (`_report_session`), outside its time.
        run["report"] = {"minutes": None if args.no_report else args.report_minutes,
                         "feedback": report_session.DEFAULT_FEEDBACK_MINUTES if args.feedback else None,
                         "options": options, "limits": limits}
    try:
        with (vc_mode(selection_off=options.smt_premise_selection_off, framing_off=options.goal_framing_off),
              run_budget.scope(args.total_minutes),
              contextlib.nullcontext() if inert else _chain_session(limits, options, run) as ledger):
            chain.ledger = ledger
            if not inert:
                run.update(targets=list(targets), outer=Workspace(targets))
                # An earlier run's outcome does not describe this one.
                for name in targets:
                    package = run["outer"].work_dir(name) / "inference"
                    outcome_path(package).unlink(missing_ok=True)
                    safe_io.unlink(package, package / ghost_protocol.DELIVERY)
            failed: list[str] = []
            if fixed and ledger and not options.resume:
                try:
                    limit = min(options.invariant_minutes * 60, run_budget.left() or 1)
                    precheck = fixed.precheck(ledger, max(1, int(limit)))
                    run["record"].data["given_precheck"] = precheck
                    failed = precheck["failed_goals"]
                    print(f"Given invariant precheck: {precheck['counts']}")
                except (OSError, ValueError, RuntimeError) as exc:
                    print(f"given invariant check failed: {exc}", file=sys.stderr)
                    return 1
                if failed:
                    print("SMT counterexamples for review: " + ", ".join(failed))
            if fixed and not inert:
                safe_io.unlink(fixed.package, fixed.package / REPORT_FILE)
            token = given_proof.set(", ".join(failed) if fixed else None)
            try:
                code = chain.run(resume=options.resume, goal_stage=goal_stage)
            finally:
                given_proof.reset(token)
            if fixed and code == GIVEN_NOT_INDUCTIVE:
                if found_report := counterexample_report(fixed.package):
                    run["given_counterexample"] = found_report
                    print(f"Author confirmed a counterexample for {found_report['action']}/{found_report['clause']}")
                return code
            if fixed and ledger and code == 0:
                try:
                    fixed.verify(max(1, int(min(options.recheck_minutes * 60, run_budget.left() or 1))))
                    certificate = ledger.client.call(fixed.package, "driver", "certificate", {"layer": "baseline"})
                    run["record"].data["given_certificate_entries"] = certificate["entries"]
                except (ValueError, OSError, RuntimeError) as exc:
                    print(f"given invariant refused: {exc}", file=sys.stderr)
                    return 1
            if ledger is not None and code != INTERRUPTED and proof_targets:
                obligations = run.setdefault("obligations", {})
                for name in sorted(proof_targets):
                    obligations.setdefault(name, {}).update(
                        direct.obligation_outcome(ledger, direct.package_dir(workspace, name)))
                if code == 0 and any(
                        direct.pending(obligations[name])
                        for name in proof_targets
                        if name not in run["disproved"]):
                    return 1
            if code == 0 and ledger is not None and run["complete"]:
                for name in targets:
                    if name in run["disproved"]:
                        continue
                    layer = _result_layer(run.get("obligations", {}).get(name, {}))
                    try:
                        prepared = safety_export.prepare(workspace.base_root(name), layer, ledger)
                        if prepared is not None:
                            run.setdefault("safety_exports", {})[name] = prepared
                    except (OSError, ValueError, RuntimeError) as exc:
                        run.setdefault("safety_exports", {})[name] = exc
            return code
    finally:
        # What a stage of this run was told is ahead describes no later run of this process.
        os.environ.pop(run_budget.AHEAD_ENV, None)
