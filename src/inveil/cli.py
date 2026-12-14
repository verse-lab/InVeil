"""Command-line entry point for InVeil (`inveil`)."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from . import __version__
from .agents import AGENTS, stoppable
from .commands import admin, invariants, traces
from .driver import run_stage
from .layers import validate_layer
from .lean import VeilRunnerError
from .pipeline.run import _infer_run
from .refinement_budget import LEAN_RUN_SECONDS
from .stages import STAGE_COMMANDS

#: The agent `sandbox-check` probes when none is named: the pipeline's default.
DEFAULT_SANDBOX_CHECK_AGENT = "claude-code"

STAGE_HELP = {
    "direct": "infer an inductive invariant on the target model",
    "tlaps": "prove the original TLAPS-Bench theorem from a verified invariant",
    "run": "run invariant inference with the refinement chain by default",
    "infer-run": "alias for run",
}


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="inveil")
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    subparsers = parser.add_subparsers(dest="command", required=True)
    for name, help_text in STAGE_HELP.items():
        subparsers.add_parser(name, help=help_text, add_help=False)

    invariants = subparsers.add_parser(
        "check-invariants", help="run #check_invariants on one layer of an inference package"
    )
    invariants.add_argument("manifest", type=Path)
    invariants.add_argument("layer", type=validate_layer, help="concrete, abstract, baseline, ghost, or sketch:<name>")
    invariants.add_argument("--timeout", type=int, default=LEAN_RUN_SECONDS)
    invariants.add_argument("--output", type=Path)
    invariants.add_argument("--action", help="scope the check to this action, initializer, or derive")
    invariants.add_argument("--progress-file", type=Path, help="structured live Veil VC snapshot")
    invariants.add_argument(
        "--incremental",
        type=Path,
        metavar="TABLE",
        help="run only the goals no row of this SMT results table decides (inveil.smt_cache); "
        "never a full check's verdict",
    )
    invariants.add_argument(
        "--premises",
        type=Path,
        metavar="GOALS",
        help="run only these goals ([{action, clause, premises}], JSON), each from only its premises, at "
        "--premise-seconds per attempt (inveil.ladder.picked_goals); never a full check's verdict, never a "
        "counterexample",
    )
    invariants.add_argument(
        "--sweep",
        type=Path,
        metavar="SPEC",
        help="a premise sweep (JSON, inveil.ladder.sweep_spec): one premise selection over many goals, each "
        "from its target clause and the premises the sweep selects, at --premise-seconds per attempt; never "
        "a full check's verdict, never a counterexample",
    )
    invariants.add_argument(
        "--sweep-table",
        type=Path,
        metavar="TABLE",
        help="with --sweep: the SMT results table, which tells the open goals and an earlier check's clauses",
    )
    invariants.add_argument(
        "--premise-seconds",
        type=int,
        metavar="N",
        help="with --premises or --sweep: the seconds per attempt (1..60; default 60, a sweep's 15)",
    )
    invariants.add_argument(
        "--certificate",
        type=Path,
        metavar="TABLE",
        help="the whole check with the layer's certificate, the entries of this SMT results table "
        "(inveil.smt_cache.coverage): a goal with an entry is proven with that entry alone (its premises and "
        "limits, or its hand proof); a goal without one runs as in a check without a table",
    )
    invariants.add_argument(
        "--replayed",
        type=Path,
        metavar="FILE",
        help="with --certificate: the entries proven again before (JSON, by entry key), which are not run again",
    )
    invariants.add_argument(
        "--proof",
        metavar="FILE",
        help="check only this attached proof (its path in the manifest): no SMT goal is run and no other "
        "single-theorem proof is checked; the result's proof verdict is accepted, rejected or timeout",
    )
    invariants.add_argument(
        "--fmf",
        choices=("portfolio", "off", "on"),
        default="portfolio",
        help="each goal's finite-model-find attempts: both, without and then with (portfolio, what checks "
        "use), or one attempt with that setting (for measuring a solver strategy)",
    )
    invariants.add_argument(
        "--rerun-unknown",
        action="store_true",
        help="with --incremental: run the goals a row left unknown again",
    )
    invariants.add_argument(
        "--keep-source",
        type=Path,
        help="also write the spliced Lean source and its -D options (FILE.args.json) for replay with lake lean",
    )

    certifier = subparsers.add_parser(
        "certify-candidate", help="certify one counterexample candidate (the checker service runs it)")
    certifier.add_argument("manifest", type=Path)
    certifier.add_argument("--input", type=Path, required=True, help="the candidate, as JSON")
    certifier.add_argument("--minutes", type=float, default=2.0)
    certifier.add_argument("--output", type=Path)

    model_run = subparsers.add_parser(
        "run-model", help="run a Veil model file with executable support and an instance cfg")
    model_run.add_argument("model", type=Path)
    model_run.add_argument("--support", type=Path, help="Lean definitions, lemmas and instances for execution")
    model_run.add_argument("--invariants", type=Path, help="Lean clause file to load before #gen_spec")
    model_run.add_argument("--cfg", type=Path, help="data-only TOML instance configuration")
    model_run.add_argument("--mode", choices=("bfs", "walk", "guided", "bmc", "replay"))
    model_run.add_argument("--input", type=Path, help="JSON run options, including a guided pattern or replay trace")
    model_run.add_argument("--minutes", type=float, default=5.0)
    model_run.add_argument("--max-depth", type=int, help="depth bound, for bfs and bmc only (bmc default 50)")
    model_run.add_argument("--output", type=Path)

    protocol = subparsers.add_parser(
        "validate-protocol",
        help="finite-check that a benchmark protocol's safety property actually holds",
    )
    protocol.add_argument("manifest", type=Path)
    protocol.add_argument("--timeout", type=int, default=3600)
    protocol.add_argument("--output", type=Path)
    protocol.add_argument(
        "--keep-source", type=Path, help="also write the spliced Lean source that was checked"
    )
    protocol.add_argument(
        "--allow-partial",
        action="store_true",
        help="accept a search that found no violation without exhausting the state space",
    )

    backport = subparsers.add_parser(
        "check-tlaps",
        help="grade a package's TLAPS back-translation with the upstream TLAPS-Bench checker",
    )
    backport.add_argument("manifest", type=Path)
    backport.add_argument("--timeout", type=int, default=1800)
    backport.add_argument("--output", type=Path)
    backport.add_argument("--raw", action="store_true", help="also print the upstream checker's report")

    arena = subparsers.add_parser(
        "arena",
        help="set up an isolated two-arm comparison: one package per pipeline",
    )
    arena.add_argument("protocol", type=Path, help="a validated benchmark protocol directory")
    arena.add_argument("destination", type=Path)
    arena.add_argument(
        "--force", action="store_true", help="overwrite a non-empty destination"
    )

    evaluate = subparsers.add_parser(
        "evaluate",
        help="compare the abstraction and direct pipelines on one or more packages",
    )
    evaluate.add_argument("manifests", type=Path, nargs="*")
    evaluate.add_argument(
        "--arena",
        type=Path,
        action="append",
        default=[],
        help="an arena directory or arena.json; compares its two isolated packages",
    )
    evaluate.add_argument("--timeout", type=int, default=LEAN_RUN_SECONDS)
    evaluate.add_argument("--output", type=Path, help="write the full JSON comparison here")
    evaluate.add_argument("--json", action="store_true", help="print JSON instead of a table")
    evaluate.add_argument(
        "--tlaps",
        action="store_true",
        help="also re-grade each solved arm's TLAPS back-translation, where one exists",
    )

    report = subparsers.add_parser(
        "report",
        help="write a readable report and checkable Lean files for a finished arena",
    )
    report.add_argument("arena", type=Path, nargs="+", help="arena directories or arena.json files")
    report.add_argument(
        "--output-dir",
        type=Path,
        help="where to write; defaults to <arena>/report",
    )
    report.add_argument("--timeout", type=int, default=LEAN_RUN_SECONDS)

    report_run = subparsers.add_parser(
        "report-run",
        help="time, cost and result per level of the last run on a target (inveil run, infer-run)",
    )
    report_run.add_argument("root", type=Path, nargs="?", default=Path("."),
                            help="the target's root (default: the current directory)")
    report_run.add_argument("--json", action="store_true", help="print the report as JSON")

    subparsers.add_parser("doctor", help="check the local Lean, Veil and agent runtime")
    native = subparsers.add_parser(
        "native-setup",
        help="build, once, what native refinement checks link, and check that one runs here",
        description=(
            "Runs a small refinement check natively. The first native check builds the object files of the "
            "modules every native checker links, which takes a minute or so; run this ahead of the checks (at "
            "setup) so that they do not pay it. Exits 1, saying why, when native checks do not work here: checks "
            "then run interpreted, as with INVEIL_NATIVE_CHECKS=0."
        ),
    )
    native.add_argument("--timeout", type=int, default=LEAN_RUN_SECONDS)
    sandbox_check = subparsers.add_parser(
        "sandbox-check",
        help="probe the sandbox the agents run in (what they cannot read or reach, and what they need), "
        "without running an agent",
    )
    sandbox_check.add_argument("--agent", choices=AGENTS, action="append",
                               help=f"repeatable (default: {DEFAULT_SANDBOX_CHECK_AGENT})")

    setup = subparsers.add_parser("setup", help="install the bundled inference skills")
    setup.add_argument(
        "--scope",
        choices=("local", "global"),
        default="local",
        help="install below this repository (default) or ~/.agents/skills",
    )
    setup.add_argument(
        "--target",
        type=Path,
        help="explicit skill directory; overrides --scope",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    raw = sys.argv[1:] if argv is None else argv
    if raw and raw[0] in ('run', 'infer-run', *STAGE_COMMANDS):
        # Covers lift probing, prerequisites and checker startup as well as
        # agent turns. Detached shells may have inherited SIGINT=SIG_IGN.
        with stoppable():
            return _main(raw)
    return _main(raw)


def _main(raw: list[str]) -> int:
    if raw and raw[0] in ("run", "infer-run"):
        return _infer_run(raw[1:], program=raw[0])
    if raw and raw[0] in STAGE_COMMANDS:
        return run_stage(raw[0], raw[1:])
    args = _parser().parse_args(raw)
    commands = {
        "check-invariants": invariants._check_invariants,
        "certify-candidate": traces._certify_candidate,
        "run-model": traces._run_model,
        "validate-protocol": admin._validate_protocol,
        "check-tlaps": admin._check_tlaps,
        "arena": admin._arena,
        "evaluate": admin._evaluate,
        "report": admin._report,
        "report-run": admin._report_run,
        "doctor": admin._doctor,
        "native-setup": admin._native_setup,
        "sandbox-check": admin._sandbox_check,
        "setup": admin._setup,
    }
    try:
        return commands[args.command](args)
    # ManifestError and SkillInstallError are ValueErrors.
    except (VeilRunnerError, OSError, ValueError) as exc:
        print(f"inveil: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
