"""Validation, the two-arm comparison, and setup commands."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

from .. import problem, temporal, theorem_goal
from ..agents.backends import PROGRAMS
from ..agents.sandbox import SRT_ENV
from ..arena import init_arena, load_arena
from ..evaluate import evaluate_arena, evaluate_package, render_json, render_table
from ..inference import (
    InferenceManifest,
    load_inference_manifest,
    validate_protocol,
)
from ..lean import VeilRunnerError, repository_root, resolve_veil_root
from ..lean_policy import strip_comments
from ..manifest import ManifestError
from ..report import write_report
from ..setup import install_skills
from ..tlaps import veil_clauses
from ..validation import render_result as render_validation_result
from .common import _emit, _validation_exit

#: The agent `sandbox-check` probes when none is named: the pipeline's default.
DEFAULT_SANDBOX_CHECK_AGENT = "claude-code"


def _has_state_goals(manifest: InferenceManifest) -> bool:
    # A split liveness package can reuse a model containing state invariants.
    # Its explicit upstream unit selection says what that package will validate.
    units = manifest.upstream.units if manifest.upstream else {}
    if units and set(units).issubset((*manifest.temporal_goals, *manifest.theorem_goals)):
        return False
    model = problem.resolve(manifest.root, manifest.concrete.model)
    return bool(veil_clauses(strip_comments(model.read_text(encoding="utf-8"))))


def _validate_protocol(args: argparse.Namespace) -> int:
    """Gate a benchmark protocol on correctness, exhaustiveness and coverage.

    All three matter. A violation means the property is false and nobody can
    prove it. A truncated search is weak evidence. A dead action means the
    search never exercised part of the protocol, so it would pass just as
    happily on a model whose guards are unsatisfiable.
    """

    manifest = load_inference_manifest(args.manifest)
    theorems = theorem_goal.validate(manifest, args.timeout) if manifest.theorem_goals else {}
    theorem_evidence = {"theorem_goal": theorems} if theorems else {}
    theorem_failed = "false" in theorems.values()
    temporal_goals = temporal.finite_goals(manifest)
    if (theorems and not (manifest.validation or manifest.concrete.finite or manifest.refinement_goal
                          or temporal_goals or _has_state_goals(manifest))):
        _emit(json.dumps(theorem_evidence, indent=2) + "\n", args.output)
        return int(theorem_failed)
    temporal_evidence = None
    if temporal_goals:
        dedicated_profile = manifest.validation.temporal_profile if manifest.validation else None
        if dedicated_profile is None and _has_state_goals(manifest):
            raise ManifestError(
                "mixed safety and temporal validation requires a #model_check safety profile "
                "and a separate validation.temporal_profile"
            )
        temporal_evidence = {"goals": sorted(temporal_goals), "holds": True}
        try:
            temporal.validate(manifest, args.timeout)
        except (ManifestError, VeilRunnerError) as exc:
            temporal_evidence.update(holds=False, error=str(exc))
            print(f"error: {exc}", file=sys.stderr)
        if dedicated_profile is None and manifest.refinement_goal is None:
            if args.output is not None or theorems:
                _emit(json.dumps({"finite_temporal": temporal_evidence, **theorem_evidence}, indent=2) + "\n", args.output)
            elif temporal_evidence["holds"]:
                print("temporal goals hold on the finite profile")
            return int(theorem_failed or not temporal_evidence["holds"])

    result = validate_protocol(manifest, timeout=args.timeout,
                               keep_source=None if manifest.refinement_goal else args.keep_source)
    evidence = result.to_object() if manifest.refinement_goal or temporal_evidence is not None or theorems else None
    if temporal_evidence is not None:
        assert evidence is not None
        evidence["finite_temporal"] = temporal_evidence
    if manifest.refinement_goal:
        from ..refinement_goal import validate as validate_refinement

        assert evidence is not None
        evidence["goal"] = manifest.refinement_goal.name
        evidence["finite_refinement"] = validate_refinement(manifest, args.timeout, args.keep_source)
    if evidence is not None:
        evidence.update(theorem_evidence)
        _emit(json.dumps(evidence, indent=2) + "\n", args.output)
    else:
        _emit(render_validation_result(result), args.output)
    safety_exit = _validation_exit(
        result,
        violated="safety property is VIOLATED; not a usable benchmark",
        partial=None if args.allow_partial else (
            "search did not exhaust the state space; pass --allow-partial "
            "to accept this as weaker evidence"),
    )
    return safety_exit or int(theorem_failed) or int(temporal_evidence is not None and not temporal_evidence["holds"])


def _check_tlaps(args: argparse.Namespace) -> int:
    manifest = load_inference_manifest(args.manifest)
    if manifest.upstream is None:
        raise ManifestError("this package declares no upstream TLAPS-Bench module")
    from ..stages import verified_arm
    from ..tlaps import check as tlaps_check
    from ..tlaps import veil_clauses

    arm = verified_arm(manifest.root)
    texts = [manifest.concrete.model.read_text(encoding="utf-8")]
    if arm is not None:
        texts.append(arm[1].read_text(encoding="utf-8"))
    result = tlaps_check(manifest.root, manifest.upstream, clauses=veil_clauses(*texts), timeout=args.timeout)
    if args.raw:
        print(result.output)
    payload = result.to_object()
    payload["arm"] = arm[0] if arm else None
    _emit(json.dumps(payload, indent=2) + "\n", args.output)
    return 0 if result.status == "confirmed" else 1


def _arena(args: argparse.Namespace) -> int:
    result = init_arena(args.protocol, args.destination, force=args.force)
    print(json.dumps(result.to_object(), indent=2, sort_keys=True))
    print(
        f"\nRun each arm from its own directory, so neither can see the other:\n"
        f"  cd {result.root / 'baseline'} && inveil direct    --agent=claude-code {result.protocol}\n"
        f"  cd {result.root / 'abstraction'} && inveil infer-run --agent=claude-code {result.protocol}\n"
        f"then: inveil evaluate --arena {result.root}",
        file=sys.stderr,
    )
    return 0


def _evaluate(args: argparse.Namespace) -> int:
    evaluations = []
    for path in args.arena:
        arena = load_arena(path)
        evaluations.append(evaluate_arena(arena, timeout=args.timeout, tlaps=args.tlaps))
    for path in args.manifests:
        manifest = load_inference_manifest(path)
        evaluations.append(
            evaluate_package(manifest, timeout=args.timeout, tlaps=args.tlaps)
        )
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(render_json(evaluations), encoding="utf-8")
    sys.stdout.write(render_json(evaluations) if args.json else render_table(evaluations))
    # Exit non-zero only when no pipeline proved or disproved anything
    # anywhere. A split result, or one arm not having run, is a finding rather
    # than a failure of the command.
    return 0 if any(o.outcome in ("proved", "disproved") for e in evaluations
                    for o in (e.abstraction, e.baseline)) else 1


def _report(args: argparse.Namespace) -> int:
    """Re-verify, then lay the result out as prose plus checkable Lean."""

    for path in args.arena:
        arena = load_arena(path)
        evaluation = evaluate_arena(arena, timeout=args.timeout)
        destination = args.output_dir or (arena.root / "report")
        if len(args.arena) > 1 and args.output_dir is not None:
            destination = args.output_dir / arena.protocol
        written = write_report(arena, evaluation, destination)
        print(f"{arena.protocol}: {evaluation.verdict}")
        for item in written:
            print(f"  {item}")
    return 0


def _doctor(args: argparse.Namespace) -> int:
    root = resolve_veil_root()
    # The toolchain that matters is this project's: checks run `lake` here.
    result = subprocess.run(
        ["lake", "env", "lean", "--version"],
        cwd=repository_root(),
        text=True,
        capture_output=True,
        timeout=30,
        check=False,
    )
    python_ready = sys.version_info >= (3, 10)
    lean_ready = result.returncode == 0
    value = {
        "python": sys.version.split()[0],
        "python_ready": python_ready,
        "veil_root": str(root),
        "lean": (result.stdout or result.stderr).strip(),
        "lean_ready": lean_ready,
        "agents": {name: shutil.which(executable) for name, executable in PROGRAMS.items()},
        # The agents' sandbox; `sandbox-check` probes it.
        "sandbox": shutil.which(os.environ.get(SRT_ENV) or "srt"),
        "ready": python_ready and lean_ready,
    }
    print(json.dumps(value, indent=2, sort_keys=True))
    return 0 if value["ready"] else 2


def _native_setup(args: argparse.Namespace) -> int:
    from ..simulation import NativeUnavailableError, prepare_native, record_native_setup

    try:
        result = prepare_native(timeout=args.timeout)
        status = result.status
        execution = result.result.get("execution")
        execution = execution if isinstance(execution, dict) else {}
        ready = result.holds and execution.get("mode") == "native"
        if ready:
            record_native_setup(repository_root())
        reason = result.result.get("reason")
    except NativeUnavailableError as exc:
        # Nothing was built: the reason is the whole report.
        status, ready, reason = "native_unavailable", False, exc.reason
        execution = {"requested": "native", "native_unavailable": exc.reason}
    print(json.dumps({"ready": ready, "status": status, "execution": execution}, indent=2, sort_keys=True))
    if not ready:
        why = (execution.get("build_error") or execution.get("native_error") or execution.get("native_unavailable")
               or reason)
        print("inveil: native refinement checks do not run here; checks run interpreted"
              + (f" ({why})" if why else ""), file=sys.stderr)
    return 0 if ready else 1


def _sandbox_check(args: argparse.Namespace) -> int:
    from ..agents.sandbox import self_check

    held = True
    for agent in args.agent or (DEFAULT_SANDBOX_CHECK_AGENT,):
        print(f"── {agent} ──")
        for what, ok, detail in self_check(agent):
            held = held and ok
            print(f"  {'ok  ' if ok else 'FAIL'} {what}" + (f"  ({detail})" if detail and not ok else ""))
    from ..lean_sandbox import self_check as lean_self_check

    print("── the checker's Lean runs ──")
    for what, ok, detail in lean_self_check():
        held = held and ok
        print(f"  {'ok  ' if ok else 'FAIL'} {what}" + (f"  ({detail})" if detail and not ok else ""))
    return 0 if held else 1


def _setup(args: argparse.Namespace) -> int:
    if args.target is not None:
        target = args.target
    elif args.scope == "global":
        target = Path.home() / ".agents" / "skills"
    else:
        target = repository_root() / ".agents" / "skills"
    result = install_skills(target)
    print(json.dumps(result.to_object(), indent=2, sort_keys=True))
    return 0


def _report_run(args: argparse.Namespace) -> int:
    from ..pipeline import record
    from ..workspace import OUTPUT_DIR, PACKAGE_DIR

    root = args.root.resolve()
    data = record.load(root / OUTPUT_DIR / PACKAGE_DIR)
    source = "the driver's record"
    if data is None:
        # A run directory brought from elsewhere has only the readable copy, which its agents could write.
        try:
            data = json.loads((root / OUTPUT_DIR / record.FILE).read_text(encoding="utf-8"))
        except (OSError, ValueError):
            print(f"inveil: no run record for {root} (no {OUTPUT_DIR}/{record.FILE})", file=sys.stderr)
            return 1
        source = f"{OUTPUT_DIR}/{record.FILE} (the readable copy: no driver's record on this machine)"
    found = record.report(root, data)
    if args.json:
        print(json.dumps({**found, "source": source}, indent=2))
    else:
        print(f"record: {source}")
        print(record.render_report(found), end="")
    return 0
