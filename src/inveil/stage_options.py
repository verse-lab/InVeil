"""A stage's options: the parser every stage command shares, and what it parses to."""

from __future__ import annotations

import argparse
import json
import math
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path

from . import run_budget
from .agents import (
    AGENTS,
)
from .agents.ceiling import UsageCeiling, parse_hours
from .refinement_budget import (
    DEFAULT_CHECK_MINUTES,
    DEFAULT_CRITERION_EVIDENCE_MINUTES,
    DEFAULT_INVARIANT_MINUTES,
)
from .review import EXPERIMENT_BUDGET, EXPERIMENT_MINUTES
from .stages import (
    RECHECK_MINUTES,
    Stage,
)

DEFAULT_RETRIES = 20


#: Hours one target's turn may spend in total waiting for usage limits to reset.
DEFAULT_MAX_WAIT_HOURS = 12.0


#: Model and effort used when not given on the command line; an explicit empty
#: value (``--model=``) leaves the choice to the agent CLI's own configuration.
AGENT_DEFAULTS: dict[str, tuple[str | None, str | None]] = {
    "claude-code": ("claude-opus-5-5", "high"),
    "codex": (None, None),
}


@dataclass(frozen=True)
class StageOptions:
    names: tuple[str, ...] = ()
    agent: str = "claude-code"
    model: str | None = None
    effort: str | None = None
    parallel: int = 1
    retries: int = DEFAULT_RETRIES
    #: The total time of a stage run on its own (`run_budget`); a run that launches it sets its own.
    total_minutes: float | None = None
    #: In hours; 0 gives up at the first usage limit.
    max_wait: float = DEFAULT_MAX_WAIT_HOURS
    #: Percent of the provider's five-hour usage window at which turns pause (`inveil.agents.ceiling`);
    #: 0 for none. Only between ``usage_ceiling_hours`` ("8-22"), when given, in ``usage_ceiling_tz``.
    usage_ceiling: float = 0
    usage_ceiling_hours: str | None = None
    usage_ceiling_tz: str = "UTC"
    #: The time limit of one check an agent runs, in minutes.
    check_minutes: float = DEFAULT_CHECK_MINUTES
    invariant_minutes: float = DEFAULT_INVARIANT_MINUTES
    criterion_evidence_minutes: float = DEFAULT_CRITERION_EVIDENCE_MINUTES
    #: Review rounds for stages with a judge; None takes the stage's default.
    judge_rounds: int | None = None
    #: The judge's agent CLI; None uses the author's.
    judge_agent: str | None = None
    #: Whether a judge that never accepts fails the stage.
    judge_strict: bool = False
    #: The abstraction stage's criterion as the operator gives it
    #: (`--abstraction-criterion`), as JSON text (a file is read once, by the parser).
    abstraction_criterion: str | None = None
    abstraction_mode: str = "simplify"
    goal_framing_off: bool = False
    smt_premise_selection_off: bool = False
    #: Whether direct or the component stages offer sketches (`skills/veil-sketch`).
    sketch: bool = False
    #: Whether the direct stage offers the ghost delivery (`submit_ghost_protocol`): off by default.
    with_ghost: bool = False
    #: Review the stage's existing output without running its author first.
    review_only: bool = False
    #: Run no agent: the stage's own check, again, on its output (`Stage.accepts_recheck`).
    recheck: bool = False
    #: Limits, in minutes, on the judge's experiments that the driver runs: each
    #: one, and all of one round's together.
    experiment_minutes: float = EXPERIMENT_MINUTES
    experiment_budget: float = EXPERIMENT_BUDGET
    #: Limit, in minutes, on a check the driver runs itself because a
    #: prerequisite has no current, protected record of it.
    recheck_minutes: float = RECHECK_MINUTES
    resume: bool = False
    check_only: bool = False
    dry_run: bool = False
    revise: bool = False
    #: Run each agent in the OS sandbox (`inveil.agents.sandbox`).
    sandbox: bool = True
    #: Run the stage on each target's child target this many child directories down
    #: (`workspace.child_root`).
    level: tuple[str, ...] = ()

    def resume_vc_options(self, records: Sequence[Mapping[str, object]]) -> StageOptions:
        """Inherit both ablations from the original run. Missing flags default to false."""
        restored = {}
        for field in ("goal_framing_off", "smt_premise_selection_off"):
            flag = "--" + field.replace("_", "-")
            modes = {bool(record.get(field)) for record in records}
            if len(modes) != 1:
                raise ValueError(f"--resume: targets disagree on {flag}; resume them separately")
            enabled = modes.pop()
            if getattr(self, field) and not enabled:
                raise ValueError(f"--resume cannot add {flag}; start a new run to change the ablation mode")
            restored[field] = enabled
        return replace(self, goal_framing_off=restored["goal_framing_off"],
                       smt_premise_selection_off=restored["smt_premise_selection_off"])

    def flags(self, *, resume: bool | None = None) -> list[str]:
        """These options as command-line flags, for handing on to another stage."""

        flags = [f"--agent={self.agent}"]
        if self.model is not None:
            flags.append(f"--model={self.model}")
        if self.effort is not None:
            flags.append(f"--effort={self.effort}")
        flags += [f"--parallel={self.parallel}", f"--retries={self.retries}", f"--max-wait={self.max_wait}"]
        if self.usage_ceiling:
            flags.append(f"--usage-ceiling={self.usage_ceiling:g}")
            if self.usage_ceiling_hours is not None:
                flags.append(f"--usage-ceiling-hours={self.usage_ceiling_hours}")
            flags.append(f"--usage-ceiling-tz={self.usage_ceiling_tz}")
        flags.append(f"--check-minutes={self.check_minutes}")
        flags.append(f"--invariant-minutes={self.invariant_minutes}")
        if self.judge_agent is not None:
            flags.append(f"--judge-agent={self.judge_agent}")
        if self.goal_framing_off:
            flags.append("--goal-framing-off")
        if self.smt_premise_selection_off:
            flags.append("--smt-premise-selection-off")
        if self.sketch:
            flags.append("--sketch")
        if self.with_ghost:
            flags.append("--enable-with-ghost")
        flags.append(f"--recheck-minutes={self.recheck_minutes}")
        if self.resume if resume is None else resume:
            flags.append("--resume")
        if self.check_only:
            flags.append("--check")
        if self.dry_run:
            flags.append("--dry-run")
        if not self.sandbox:
            flags.append("--no-sandbox")
        return flags


def _count(minimum: int) -> Callable[[str], int]:
    def parse(raw: str) -> int:
        if not raw.isdigit() or int(raw) < minimum:
            raise argparse.ArgumentTypeError(f"expected an integer >= {minimum}, got {raw!r}")
        return int(raw)

    return parse


def _positive_minutes(raw: str) -> float:
    try:
        value = float(raw)
    except ValueError:
        value = math.nan
    if not (math.isfinite(value) and value > 0):
        raise argparse.ArgumentTypeError(f"expected a positive number of minutes, got {raw!r}")
    return value


def _hours(raw: str) -> float:
    try:
        value = float(raw)
    except ValueError:
        value = math.nan
    if not (math.isfinite(value) and value >= 0):
        raise argparse.ArgumentTypeError(f"expected a non-negative number of hours, got {raw!r}")
    return value


def stage_parser(stage: Stage | None = None, *, prog: str | None = None) -> argparse.ArgumentParser:
    """Options shared by every stage, plus ``--revise`` where the stage has it."""

    parser = argparse.ArgumentParser(
        prog=prog or f"inveil {stage.command if stage else '<stage>'}",
        description=stage.description.strip() if stage else None,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        allow_abbrev=False,
        epilog=(
            "One target runs in ./.inveil; several run in ./<name>/.inveil "
            "(or $INVEIL_RUN_DIR/<name>/.inveil). Operator notes live in the target's "
            ".inveil/operator/, which sandboxed "
            "agents cannot write: a guidance.md there is appended to every stage's prompt, "
            f"and a guidance.{stage.command if stage else '<stage>'}.md there to this stage's only "
            "(global first); both are re-sent on --resume. guidance*.md in the target's "
            "directory or directly in its .inveil/ is ignored, with a warning."
        ),
    )
    parser.add_argument("names", nargs="*", metavar="name", help="targets (default: the current directory's name)")
    parser.add_argument("--goal-framing-off", action="store_true",
                        help="disable Veil's automatic frame proofs for invariant verification conditions")
    parser.add_argument("--smt-premise-selection-off", action="store_true",
                        help="use all available premises for invariant SMT checks and disable premise sweeps "
                             "and agent-selected premises")
    parser.add_argument("--sketch", action="store_true",
                        help="write and iterate on a sketch before checking the target model")
    parser.add_argument("--enable-with-ghost", dest="with_ghost", action="store_true",
                        help="direct: also allow delivering a model with added ghost state (submit_ghost_protocol)")
    agent = parser.add_argument_group("agent")
    agent.add_argument("--agent", choices=AGENTS, default="claude-code")
    agent.add_argument(
        "--model", help="model for the agent CLI (default: claude-opus-5-5 for claude-code, the CLI's own for codex)"
    )
    agent.add_argument(
        "--effort", help="reasoning effort (default: high for claude-code, the CLI's own for codex)"
    )
    agent.add_argument(
        "--retries",
        type=_count(0),
        default=DEFAULT_RETRIES,
        help=(
            "automatic continuations in a row after agent runs that made no progress (network or provider "
            "errors, refusals); a run that made progress resets the count (default: %(default)s)"
        ),
    )
    agent.add_argument(
        "--total-minutes",
        type=float,
        default=None,
        metavar="MINUTES",
        help=(
            "the stage's total time, every turn and check included, when it runs on its own (an `infer-run` "
            "gives its stages its own): while time is left, an author whose stage's final check does not hold "
            "continues its session; at the end the turn is stopped and the stage ends (default: "
            f"{run_budget.DEFAULT_TOTAL_MINUTES:g})"
        ),
    )
    agent.add_argument(
        "--max-wait",
        type=_hours,
        default=DEFAULT_MAX_WAIT_HOURS,
        metavar="HOURS",
        help=(
            "total time a target may wait for the provider's usage or session limit to reset before giving up "
            "with status 75; 0 gives up at once (default: %(default)g)"
        ),
    )
    agent.add_argument(
        "--usage-ceiling",
        type=float,
        default=0,
        metavar="PERCENT",
        help=(
            "pause a turn when the provider reports its five-hour usage window at or above PERCENT, until the "
            "window resets (or --usage-ceiling-hours end), with the run's clock paused; the wait counts toward "
            "--max-wait (Claude Code only; default: 0, no ceiling)"
        ),
    )
    agent.add_argument(
        "--usage-ceiling-hours",
        default=None,
        metavar="START-END",
        help="apply --usage-ceiling only from hour START to hour END of the day, e.g. 8-22 (default: always)",
    )
    agent.add_argument(
        "--usage-ceiling-tz",
        default="UTC",
        metavar="ZONE",
        help="time zone of --usage-ceiling-hours, e.g. Asia/Singapore (default: %(default)s)",
    )
    checks = parser.add_argument_group("checker budgets")
    checks.add_argument("--check-minutes", type=_positive_minutes, default=DEFAULT_CHECK_MINUTES,
                        metavar="MIN", help="search budget for finite model checks")
    checks.add_argument("--invariant-minutes", dest="invariant_minutes", type=_positive_minutes,
                        default=DEFAULT_INVARIANT_MINUTES, metavar="MIN", help="invariant check budget")
    checks.add_argument("--judge-agent", choices=AGENTS, help="agent CLI for reviewing model concerns")
    ledger = parser.add_argument_group("checker service")
    ledger.add_argument(
        "--recheck-minutes",
        type=_positive_minutes,
        default=RECHECK_MINUTES,
        metavar="MIN",
        help="time limit per check when a prerequisite has no current, protected check record and the driver "
        "runs the check itself (default: %(default)g)",
    )
    run = parser.add_argument_group("run")
    run.add_argument("--parallel", type=_count(1), default=1, help="targets run at once (default: 1)")
    run.add_argument("--resume", action="store_true", help="continue each target's interrupted agent session")
    run.add_argument("--check", dest="check_only", action="store_true", help="only check prerequisites")
    run.add_argument("--dry-run", action="store_true", help="write the prompts and show the agent commands")
    run.add_argument(
        "--no-sandbox",
        dest="sandbox",
        action="store_false",
        help="run the agents without the OS sandbox that confines them to their target's directory and their "
        "provider's API, and without turning off their web tools (not for measured runs)",
    )
    if stage is not None and stage.accepts_recheck:
        run.add_argument(
            "--recheck",
            action="store_true",
            help="run no agent: run the stage's own check on its output as it is, again also when it failed on "
            "these inputs (after a fix to the check), and accept the output if it holds",
        )
    return parser


def _criterion_text(raw: str) -> str:
    """A criterion flag's value as JSON text: the text given, or the file's,
    read here, once, when the driver starts. The options, and the flags handed
    to each later stage, then carry the text, never the path, so a file an
    agent can write cannot change the criterion during the run."""

    try:
        text = raw if raw.lstrip().startswith("{") else Path(raw).expanduser().read_text(encoding="utf-8")
        given = json.loads(text)
    except (OSError, ValueError) as exc:
        raise argparse.ArgumentTypeError(f"neither a JSON object nor a readable JSON file ({exc})") from exc
    if not isinstance(given, dict):
        raise argparse.ArgumentTypeError("give a JSON object")
    return json.dumps(given)


def options_for(options: StageOptions, names: list[str]) -> StageOptions:
    """``options`` for a run on ``names``, some of its targets: a criterion
    given per target keeps only theirs, so that the stage, which wants one
    for each of its targets and no other, takes it."""

    def trimmed(text: str | None, single: str) -> str | None:
        if text is None:
            return None
        given = json.loads(text)
        if not isinstance(given, dict) or single in given:
            return text
        return json.dumps({name: value for name, value in given.items() if name in names})

    return replace(options, names=tuple(names),
                   abstraction_criterion=trimmed(options.abstraction_criterion, "verdict"))


def parse_options(stage: Stage | None, argv: list[str]) -> StageOptions:
    return options_from_args(stage_parser(stage).parse_args(argv))


def options_from_args(args: argparse.Namespace) -> StageOptions:
    options = _options_from_args(args)
    try:
        usage_ceiling(options)
    except ValueError as error:
        print(f"--usage-ceiling: {error}", file=sys.stderr)
        raise SystemExit(2) from error
    return options


def _options_from_args(args: argparse.Namespace) -> StageOptions:
    return StageOptions(
        names=tuple(name.strip() for name in args.names),
        agent=args.agent,
        model=args.model if args.model is not None else AGENT_DEFAULTS[args.agent][0],
        effort=args.effort if args.effort is not None else AGENT_DEFAULTS[args.agent][1],
        parallel=args.parallel,
        retries=args.retries,
        total_minutes=args.total_minutes,
        max_wait=args.max_wait,
        usage_ceiling=args.usage_ceiling,
        usage_ceiling_hours=args.usage_ceiling_hours,
        usage_ceiling_tz=args.usage_ceiling_tz,
        check_minutes=args.check_minutes,
        invariant_minutes=args.invariant_minutes,
        judge_agent=args.judge_agent,
        sketch=args.sketch,
        goal_framing_off=args.goal_framing_off,
        smt_premise_selection_off=args.smt_premise_selection_off,
        with_ghost=getattr(args, "with_ghost", False),
        recheck=getattr(args, "recheck", False),
        recheck_minutes=args.recheck_minutes,
        resume=args.resume,
        check_only=args.check_only,
        dry_run=args.dry_run,
        revise=getattr(args, "revise", False),
        sandbox=args.sandbox,
    )


def usage_ceiling(options: StageOptions) -> UsageCeiling | None:
    """The options' usage ceiling for `AgentSettings`, or None."""

    if not options.usage_ceiling:
        return None
    start, end = (parse_hours(options.usage_ceiling_hours) if options.usage_ceiling_hours is not None
                  else (None, None))
    return UsageCeiling(options.usage_ceiling, start, end, options.usage_ceiling_tz)
