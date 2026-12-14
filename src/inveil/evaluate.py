"""Head-to-head evaluation of the two invariant-inference pipelines.

Two pipelines target the same goal — an inductive invariant for a concrete Veil
model — by different routes:

- **abstraction**: build a coarser model, establish a refinement, infer the
  invariant there, transport it back, and close the concrete induction.
- **direct** (the baseline): run the counterexample-to-induction loop against
  the concrete model from the start.

Both are judged by the same checker on the same model file, so the comparison is
not about tooling. What differs is only where the search happened.

What is measured, all of it mechanically: whether each arm's invariant is
inductive (re-checked here), its size, the checks its agents ran through the
checker service (from the package's run ledger, `inveil.ledger`), and what its
agents consumed (from the stages' usage files, `inveil.agents.usage`). The
honest headline is *proved / disproved / not proved* plus invariant size;
effort and cost are secondary signals, comparable only when both pipelines ran
to completion on the same problem.
"""

from __future__ import annotations

import json
import math
import re
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

from .agents import usage as usage_records
from .arena import Arena, leakage, model_drift
from .historical_inference import ABSTRACTED_COMMANDS, ABSTRACTION_COMMANDS, DIRECT_COMMANDS, turn_stems
from .inductive import InvariantCheckResult
from .inference import InferenceManifest, check_layer, load_inference_manifest
from .ledger import package_history
from .refinement_budget import LEAN_RUN_SECONDS
from .stages import anchored
from .state import outcome_path
from .workspace import ABSTRACTED_DIR, LIFTED_DIR, OUTPUT_DIR, child_package, lifted_root, package_of

#: Ledger layers charged to each pipeline (`_layer`): an invariant check's
#: layer, a lift check's mode, or the kind of any other check. The abstraction
#: pipeline pays for everything it needed — the refinement, the lift and the
#: proof included — because those are part of its route, not overhead the
#: baseline avoided by being cleverer.
#: ``status``: the aggregate check of an earlier run's ledger (it is gone since).
#: ``draft``, ``final``: the layers of the lift checks earlier runs recorded (the lift stages are gone).
ABSTRACTION_LAYERS = ("abstract", "concrete", "refinement", "draft", "final", "status")
BASELINE_LAYERS = ("baseline",)

#: Whose checks an arm is charged for: its stage agents'. The driver's own
#: (its rechecks after a turn, and the experiments it runs for a judge) and a
#: judge's are not the arm's search.
CHARGED_ROLE = "author"

#: The turn files whose usage records are charged to each pipeline: every
#: stage of its route, and their judges.
#: The turn files of the stages that ran on the abstract layer of a package before the abstract
#: model was a child target (infer, and the component design of that layer): a run directory from
#: then is still charged for them.
LEGACY_PHASES = tuple(f"{stem}{suffix}" for stem in ("invariant-inference", "component-design")
                      for suffix in ("", "-revision-judge", "-concern-judge"))
ABSTRACTION_PHASES = (*turn_stems(ABSTRACTION_COMMANDS), *LEGACY_PHASES)
#: And of what ran on the abstraction's child target (the abstract model as a target of its own),
#: with the layers its checks are of there.
ABSTRACTED_PHASES = turn_stems(ABSTRACTED_COMMANDS)
ABSTRACTED_LAYERS = ("baseline", "concrete")
BASELINE_PHASES = turn_stems(DIRECT_COMMANDS)


@dataclass(frozen=True)
class Arm:
    """One pipeline, as evaluation sees it."""

    pipeline: str
    #: The layer whose inductiveness is the arm's product.
    layer: str
    layers: tuple[str, ...]
    phases: tuple[str, ...]
    #: Whether a first-order lift's nested target belongs to it, and the abstraction's child target
    #: of each (`_targets`).
    lifted: bool

    def charged(self, prefix: str) -> tuple[tuple[str, ...], tuple[str, ...]]:
        """The phases and the layers charged to the arm in the package labelled ``prefix``."""

        if prefix.endswith(f"{ABSTRACTED_DIR}/"):
            return ABSTRACTED_PHASES, ABSTRACTED_LAYERS
        return self.phases, self.layers


ABSTRACTION = Arm("abstraction", "concrete", ABSTRACTION_LAYERS, ABSTRACTION_PHASES, lifted=True)
DIRECT = Arm("direct", "baseline", BASELINE_LAYERS, BASELINE_PHASES, lifted=False)

#: A declared invariant clause, for counting what each pipeline had to write.
_CLAUSE_DECL = re.compile(r"^\s*invariant\s*\[(?P<name>[^\]]+)\]", re.MULTILINE)
_COMMENT = re.compile(r"^\s*--.*$", re.MULTILINE)


def _clause_metrics(text: str) -> dict[str, int]:
    """Size of a candidate invariant file, ignoring comments and layout.

    ``atoms`` is a deliberately crude proxy for how much the author had to say:
    the number of non-whitespace tokens in the clause bodies. It is comparable
    between two files written against the same model, which is all it is used
    for.
    """

    body = _COMMENT.sub("", text)
    clauses = _CLAUSE_DECL.findall(body)
    # Drop the `invariant [name]` headers so only the clause bodies are counted.
    stripped = _CLAUSE_DECL.sub(" ", body)
    return {
        "clauses": len(clauses),
        "atoms": len(stripped.split()),
        "lines": len([line for line in body.splitlines() if line.strip()]),
    }


def _targets(package: Path, *, lifted: bool) -> tuple[Path, list[tuple[str, Path]]]:
    """``root`` for `safe_io`, and the packages an arm's stages ran on below
    it, each with the prefix its figures are labelled with: ``package`` and,
    with ``lifted``, the nested target's package a first-order lift creates
    beside it (``.inveil/lifted/.inveil/inference``), where the stages between
    lift and lower run. The arm's agents can write all of them, so nothing
    below ``root`` is read through a symlink."""

    root, inside = anchored(package)
    targets = [("", inside)]
    if lifted and inside.parent.name == OUTPUT_DIR:
        targets.append((f"{LIFTED_DIR}/", package_of(lifted_root(root))))
        # The abstraction's child target of each: where its leaf, or its split, ran.
        targets += [(f"{prefix}{ABSTRACTED_DIR}/", child_package(target, ABSTRACTED_DIR))
                    for prefix, target in list(targets)]
    return root, targets


def _count(value: object) -> float:
    """A figure from a file an agent can write: a finite, non-negative number, or 0."""

    if isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value) and value >= 0:
        return float(value)
    return 0.0


def _layer(record: dict[str, Any]) -> str | None:
    """What a ledger record's check was, as effort is tallied: an invariant
    check's layer, a lift check's mode, or the kind of any other check."""

    check = record.get("check")
    if not isinstance(check, dict):
        return None
    kind = check.get("kind")
    if kind == "invariants":
        value = check.get("layer")
    elif kind == "lift":
        value = check.get("mode")
    else:
        value = kind
    return value if isinstance(value, str) else None


def _inductive(record: dict[str, Any]) -> bool:
    """Whether a record is a completed full induction check that held."""

    check, outcome = record.get("check"), record.get("outcome")
    return (record.get("state") == "completed" and isinstance(check, dict) and not check.get("action")
            and isinstance(outcome, dict) and outcome.get("status") == "inductive")


def _effort(package: Path, arm: Arm) -> dict[str, Any]:
    """The checker effort charged to ``arm``: the checks its stage agents ran
    through the checker service (`CHARGED_ROLE`) on its layers, as the
    ledgers of its packages record them. A check run any other way (the shell
    CLI, ``lake lean``) leaves no record and is not counted.

    ``calls_to_first_solve`` counts them up to and including the first that
    found the arm's layer inductive in its own package. The total is a poor
    effort measure on its own: an agent that reaches an inductive invariant
    and then keeps going to tidy it up pays for work nobody asked for, and
    looks worse than one that stopped. None when that never happened.
    """

    root, targets = _targets(package, lifted=arm.lifted)
    charged: list[tuple[str, str, dict[str, Any]]] = []
    for prefix, target in targets:
        for record in package_history(target):
            layer = _layer(record)
            if record.get("requested_by") == CHARGED_ROLE and layer in arm.charged(prefix)[1]:
                charged.append((prefix, layer, record))
    # The packages' checks interleaved in the order they ended (a stable sort:
    # one ledger already lists its own that way).
    charged.sort(key=lambda item: _count(item[2].get("finished_at")))
    per_layer: dict[str, int] = {}
    first: int | None = None
    for number, (prefix, layer, record) in enumerate(charged, 1):
        per_layer[prefix + layer] = per_layer.get(prefix + layer, 0) + 1
        if first is None and not prefix and layer == arm.layer and _inductive(record):
            first = number
    return {
        "checker_calls": len(charged),
        "checker_seconds": round(sum(_count(record.get("seconds")) for _, _, record in charged), 1),
        "calls_by_layer": dict(sorted(per_layer.items())),
        "calls_to_first_solve": first,
    }


def _agent_cost(package: Path, arm: Arm) -> dict[str, Any]:
    """Sum the usage records of one arm's stages.

    Every agent turn of a stage, and of its judge, adds a record to
    ``<stem>.usage.json`` beside the stage log, one directory above the
    package (`inveil.agents.usage`). A stage that never ran, or was driven by
    hand, has none and contributes nothing; ``phases`` says which were found,
    so a partial total reads as partial rather than passing for a complete one.
    """

    root, targets = _targets(package, lifted=arm.lifted)
    cost = 0.0
    # Codex reports tokens but no price; one unpriced turn makes the total unknown.
    cost_known = True
    turns = 0
    milliseconds = 0.0
    output_tokens = 0
    found: list[str] = []
    for prefix, target in targets:
        for stem in arm.charged(prefix)[0]:
            records = usage_records.load(target.parent / f"{stem}.usage.json", root)
            if not records:
                continue
            found.append(prefix + stem)
            totals = usage_records.compose(records)
            if totals["total_cost_usd"] is None:
                cost_known = False
            else:
                cost += totals["total_cost_usd"]
            turns += totals["num_turns"]
            milliseconds += totals["duration_ms"]
            output_tokens += int(_count(totals["usage"].get("output_tokens")))
    if not found:
        return {"available": False}
    return {
        "available": True,
        "phases": found,
        "cost_usd": round(cost, 4) if cost_known else None,
        "turns": turns,
        "wall_seconds": round(milliseconds / 1000.0, 1),
        "output_tokens": output_tokens,
    }


@dataclass(frozen=True)
class PipelineOutcome:
    """One pipeline's verified result on one package."""

    pipeline: str
    attempted: bool
    result: InvariantCheckResult | None
    metrics: dict[str, int]
    effort: dict[str, Any]
    #: The usage records of the arm's stages, when any were found.
    agent: dict[str, Any] = field(default_factory=lambda: {"available": False})
    #: The upstream checker's grade of this arm's TLAPS back-translation,
    #: when one was requested and exists.
    tlaps: dict[str, Any] | None = None
    #: The evidence for the arm's disproof or the reason evaluation refused it.
    disproof: dict[str, Any] | None = None

    theorem_goals: dict[str, bool] = field(default_factory=dict)
    proof_replay: bool | None = None

    @property
    def solved(self) -> bool:
        return (self.result is not None and self.result.status == "inductive"
                and self.proof_replay is not False and all(self.theorem_goals.values()))

    @property
    def disproof_method(self) -> str | None:
        if self.disproof is None:
            return None
        if self.disproof.get("certified") is True:
            return "lean_refutation" if self.disproof.get("method") == "Lean refutation" else "certified"
        if isinstance(self.disproof.get("judge_review"), dict):
            return "judge_reviewed"
        return None

    @property
    def disproved(self) -> bool:
        return self.disproof_method is not None

    @property
    def outcome(self) -> str:
        """``proved`` (an inductive invariant), ``disproved`` (an accepted
        counterexample), ``not_proved``, or ``not_attempted``
        (no clauses, no disproof)."""

        if self.solved:
            return "proved"
        if self.disproved:
            return "disproved"
        return "not_proved" if self.attempted else "not_attempted"

    def figures(self) -> dict[str, Any]:
        """What a comparison table shows for this arm; None where nothing was
        recorded (``outcome``: the arm proposed no clauses and disproved nothing)."""

        agent = self.agent if self.agent.get("available") else {}
        outcome = {"proved": "proved", "disproved": "disproved", "not_proved": "no"}.get(self.outcome)
        if outcome == "disproved" and self.disproof_method == "judge_reviewed":
            outcome = "disproved (judge)"
        return {
            "outcome": outcome,
            "clauses": self.metrics.get("clauses", 0),
            "atoms": self.metrics.get("atoms", 0),
            "calls": self.effort.get("checker_calls", 0),
            "first": self.effort.get("calls_to_first_solve"),
            "turns": agent.get("turns"),
            "cost": agent.get("cost_usd"),
        }

    def to_object(self) -> dict[str, Any]:
        return {
            "pipeline": self.pipeline,
            **({"theorem_goal": self.theorem_goals} if self.theorem_goals else {}),
            "attempted": self.attempted,
            "outcome": self.outcome,
            "result": self.result.status if self.result else "not_attempted",
            "clauses": self.metrics.get("clauses", 0),
            "atoms": self.metrics.get("atoms", 0),
            "failures": [o.to_object() for o in self.result.failures] if self.result else [],
            "effort": self.effort,
            "agent": self.agent,
            **({"tlaps": self.tlaps} if self.tlaps is not None else {}),
            **({"disproof": self.disproof, "disproof_method": self.disproof_method}
               if self.disproof is not None else {}),
        }


#: Directory names that identify a package's role rather than its target, and
#: so tell a reader nothing when several packages are listed together.
_ANONYMOUS_DIRS = frozenset({"inference", OUTPUT_DIR, "."})


def package_label(package: Path) -> str:
    """A name for this package that distinguishes it from the others.

    A workspace lays packages out as ``<target>/.inveil/inference``, so
    the directory name is ``inference`` for every target. Walk up to the first
    ancestor that actually names something.
    """

    for candidate in (package, *package.parents):
        if candidate.name and candidate.name not in _ANONYMOUS_DIRS:
            return candidate.name
    return str(package)


@dataclass(frozen=True)
class Evaluation:
    """The comparison for one inference package."""

    package: Path
    abstraction: PipelineOutcome
    baseline: PipelineOutcome
    #: Files belonging to one arm found in the other's directory. Empty when the
    #: arms were run in separate packages and stayed there.
    leaked: tuple[str, ...] = ()
    #: Ways the two arms stopped solving the same problem — a model or a safety
    #: property changed under one of them.
    drift: tuple[str, ...] = ()

    @property
    def verdict(self) -> str:
        """Which pipeline solved the package, stated without embellishment.

        ``invalid`` when the arms were not solving the same problem — that
        outranks every other verdict, because a result comparing two different
        models is not a result at all.

        ``contradictory`` when one arm proved the property the other disproved:
        the results disagree, and neither side wins the comparison.

        ``disproved`` when an arm's run established a violation of the safety
        property: there is no invariant to compare, and the run that found the
        counterexample stopped there.

        ``incomplete`` when either arm proposed no clauses at all.  A pipeline
        that never ran has not lost the comparison, and folding it in with one
        that ran and failed would overstate the other arm's result.
        """

        if self.drift:
            return "invalid"
        arms = (self.abstraction, self.baseline)
        if any(o.disproved for o in arms):
            return "contradictory" if any(o.solved for o in arms) else "disproved"
        if not (self.abstraction.attempted and self.baseline.attempted):
            return "incomplete"
        if self.abstraction.solved and self.baseline.solved:
            return "both"
        if self.abstraction.solved:
            return "abstraction_only"
        if self.baseline.solved:
            return "baseline_only"
        return "neither"

    @property
    def comparable(self) -> bool:
        """Whether this package contributes evidence either way."""

        return self.verdict not in ("incomplete", "invalid", "disproved", "contradictory")

    def to_object(self) -> dict[str, Any]:
        return {
            "package": str(self.package),
            "verdict": self.verdict,
            "comparable": self.comparable,
            "abstraction": self.abstraction.to_object(),
            "baseline": self.baseline.to_object(),
            "isolated": not self.leaked,
            "leaked": list(self.leaked),
            "same_problem": not self.drift,
            "drift": list(self.drift),
        }


def _outcome(manifest: InferenceManifest, arm: Arm, *, timeout: int, tlaps: bool = False,
             disproof: dict[str, Any] | None = None) -> PipelineOutcome:
    effort = _effort(manifest.root, arm)
    agent = _agent_cost(manifest.root, arm)
    try:
        target = manifest.layer(arm.layer)
    except Exception:
        return PipelineOutcome(arm.pipeline, False, None, {}, effort, agent, disproof=disproof)
    text = target.invariant_text()
    theorems = dict.fromkeys(manifest.theorem_goals, False) if arm == DIRECT else {}
    if not text.strip() and not theorems:
        # No clauses proposed: the pipeline did not run, which is different from
        # running and failing.  Do not spend a checker call to discover that.
        return PipelineOutcome(arm.pipeline, False, None, _clause_metrics(text), effort, agent, disproof=disproof)
    # The library call, not the checker service: verification is the
    # evaluator's own work, and leaves no record to charge to either arm.
    result = check_layer(manifest, arm.layer, timeout=timeout)
    replayed = None
    if theorems:
        from .service_session import checker_session
        with checker_session(sandboxed=True) as ledger:
            audit = ledger.client.call(manifest.root, "driver", "check_theorem_goal", {"timeout": timeout},
                                       timeout=timeout + 5)
        replayed = audit.get("proved") is True
        for attempt in audit.get("attempts", []):
            if attempt["goal"] in theorems:
                theorems[attempt["goal"]] = attempt.get("proved") is True
    graded = _tlaps_grade(manifest, arm.layer, timeout) if tlaps and result.status == "inductive" else None
    return PipelineOutcome(arm.pipeline, True, result, _clause_metrics(text), effort, agent, graded, disproof, theorems, replayed)


def _disproof(manifest: InferenceManifest, timeout: int) -> dict[str, Any] | None:
    """Read a judge-reviewed disproof or re-certify the run's certificate."""

    from .falsification import model_sha, recertify
    from .lean import VeilRunnerError

    try:
        recorded = json.loads(outcome_path(manifest.root).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(recorded, dict) or recorded.get("outcome") != "disproved":
        return None
    if isinstance(refutation := recorded.get("lean_refutation"), dict):
        from . import chain_refutation
        from .abstract_child import below_abstraction
        from .checker_server import inputs

        if below_abstraction(manifest.root):
            return {"certified": False, "reason": "refutation requires the original concrete model"}
        try:
            if refutation.get("model_sha") != model_sha(manifest):
                return {"certified": False, "reason": "Lean refutation belongs to another concrete model"}
            return chain_refutation.check(inputs(manifest.root), refutation.get("proof", ""), timeout=timeout,
                                          stage=refutation.get("stage", "chain"), goal=refutation.get("goal"))
        except (OSError, ValueError, VeilRunnerError) as exc:
            return {"certified": False, "reason": f"Lean refutation check failed: {str(exc)[:500]}"}
    if isinstance(review := recorded.get("judge_review"), dict):
        return {"certified": False, "judge_review": review}
    try:
        return recertify(manifest, recorded.get("certificate"), timeout=timeout)
    except (VeilRunnerError, ValueError) as exc:
        return {"certified": False, "reason": f"the replay failed: {str(exc)[:500]}"}


def _tlaps_grade(manifest: InferenceManifest, layer: str, timeout: int) -> dict[str, Any] | None:
    """Re-grade this arm's TLAPS back-translation, if it has one.

    The package's ``tlaps/`` workspace belongs to the arm whose verified
    invariant it was built from; another arm's outcome is not credited with it.
    """

    from . import tlaps
    from .lean import VeilRunnerError
    from .stages import verified_arm

    spec = manifest.upstream
    if spec is None or not (manifest.root / tlaps.WORKSPACE / Path(spec.module).name).is_file():
        return None
    arm = verified_arm(manifest.root)
    if arm is None or arm[0] != layer:
        return None
    texts = [manifest.concrete.model.read_text(encoding="utf-8"), arm[1].read_text(encoding="utf-8")]
    try:
        return tlaps.check(manifest.root, spec, clauses=tlaps.veil_clauses(*texts), timeout=timeout).to_object()
    except VeilRunnerError as exc:
        return {"result": "error", "errors": [str(exc)]}


def evaluate_package(
    manifest: InferenceManifest,
    *,
    timeout: int = LEAN_RUN_SECONDS,
    tlaps: bool = False,
) -> Evaluation:
    """Re-verify both pipelines' invariants against the concrete model.

    Neither side is taken at its word: whatever each wrote is re-checked here,
    so a stage that reported success but left a failing clause file is caught.
    Both arms ran in this one package: each is charged the records of its own
    layers.
    """

    disproof = _disproof(manifest, timeout)
    return Evaluation(
        package=manifest.root,
        abstraction=_outcome(manifest, ABSTRACTION, timeout=timeout, tlaps=tlaps, disproof=disproof),
        baseline=_outcome(manifest, DIRECT, timeout=timeout, tlaps=tlaps, disproof=disproof),
    )


def _pinned(manifest: InferenceManifest, model_file: str) -> InferenceManifest:
    """An arm's manifest, checking the model the arena laid out.

    The manifest is the arm's to write: one naming another file as its
    concrete model would have its invariant checked against that file.
    `model_drift` reports such a manifest and the verdict is ``invalid``; the
    checks here still run on the arm's ``model_file`` (`Arena.model`), the
    file whose digest drift compares.
    """

    model = manifest.root / model_file
    concrete = replace(manifest.concrete, model=model)
    baseline = replace(manifest.baseline, model=model) if manifest.baseline is not None else None
    return replace(manifest, concrete=concrete, baseline=baseline)


def evaluate_arena(
    arena: Arena,
    *,
    timeout: int = LEAN_RUN_SECONDS,
    tlaps: bool = False,
) -> Evaluation:
    """Compare two isolated packages, one per arm.

    Each arm is verified against its own package and charged its own ledger, so
    nothing about the comparison depends on the two having shared a directory.
    """

    abstraction_manifest = _pinned(load_inference_manifest(arena.abstraction), arena.model)
    baseline_manifest = _pinned(load_inference_manifest(arena.baseline), arena.model)
    return Evaluation(
        package=arena.root,
        abstraction=_outcome(abstraction_manifest, ABSTRACTION, timeout=timeout, tlaps=tlaps,
                             disproof=_disproof(abstraction_manifest, timeout)),
        baseline=_outcome(baseline_manifest, DIRECT, timeout=timeout, tlaps=tlaps,
                          disproof=_disproof(baseline_manifest, timeout)),
        leaked=leakage(arena),
        drift=model_drift(arena),
    )


def render_table(evaluations: list[Evaluation]) -> str:
    """A compact comparison table for a terminal."""

    has_judge_review = any(o.disproof_method == "judge_reviewed" for e in evaluations
                           for o in (e.abstraction, e.baseline))
    outcome_width = 18 if has_judge_review else 10
    header = (
        f"{'package':<22}{'pipeline':<13}{'outcome':<{outcome_width}}{'clauses':>8}"
        f"{'atoms':>7}{'calls':>7}{'1st':>6}{'turns':>7}{'USD':>8}"
    )
    graded = any(o.tlaps is not None for e in evaluations for o in (e.abstraction, e.baseline))
    if graded:
        header += f"{'TLAPS':>20}"
    lines = [header, "-" * len(header)]

    def shown(value: object) -> object:
        return "-" if value is None else value

    for evaluation in evaluations:
        name = package_label(evaluation.package)
        for outcome in (evaluation.abstraction, evaluation.baseline):
            row = outcome.figures()
            cost = "-" if row["cost"] is None else f"{row['cost']:.2f}"
            lines.append(
                f"{name:<22}{outcome.pipeline:<13}{row['outcome'] or '--':<{outcome_width}}"
                f"{row['clauses']:>8}{row['atoms']:>7}{row['calls']:>7}"
                f"{shown(row['first']):>6}{shown(row['turns']):>7}{cost:>8}"
                + (f"{(outcome.tlaps or {}).get('result', '-'):>20}" if graded else "")
            )
            name = ""
        if goals := evaluation.baseline.theorem_goals:
            lines.append(f"{package_label(evaluation.package)} theorem_goal: {sum(goals.values())}/{len(goals)} proved")
    lines.append("")
    tally: dict[str, int] = {}
    for evaluation in evaluations:
        tally[evaluation.verdict] = tally.get(evaluation.verdict, 0) + 1
    summary = ", ".join(f"{verdict}: {count}" for verdict, count in sorted(tally.items()))
    lines.append(f"verdicts — {summary}")
    drifted = [package_label(e.package) for e in evaluations if e.drift]
    leaked = [package_label(e.package) for e in evaluations if e.leaked]
    incomplete = [package_label(e.package) for e in evaluations if e.verdict == "incomplete"]
    disproofs = {
        method: [package_label(e.package) for e in evaluations
                 if any(o.disproof_method == method for o in (e.abstraction, e.baseline))]
        for method in ("certified", "lean_refutation", "judge_reviewed")
    }
    contradictory = [package_label(e.package) for e in evaluations if e.verdict == "contradictory"]
    refused = [package_label(e.package) for e in evaluations
               if any(o.disproof is not None and not o.disproved for o in (e.abstraction, e.baseline))]
    lines.append(
        "outcome '--' means the pipeline proposed no clauses, which is not the "
        "same as proposing clauses that failed. 'disproved' means evaluation certified a violation of a declared goal."
    )
    if has_judge_review:
        lines.append("'disproved (judge)' means a judge verified the counterexample while tooling blocked replay.")
    lines.append(
        "'calls' is every check the arm's agents ran through the checker service; "
        "'1st' is how many it took to first reach an inductive invariant."
    )
    lines.append(
        "'turns' and 'USD' sum the usage records of every stage of the arm, judges "
        "included, and read '-' when there are none."
    )
    if graded:
        lines.append(
            "'TLAPS' is the upstream TLAPS-Bench checker's grade of the arm's "
            "back-translation: 'confirmed' proves the original theorem from the "
            "Veil invariant; '-' means none was graded."
        )
    if incomplete:
        lines.append(
            "not comparable (one arm did not run): " + ", ".join(incomplete)
        )
    for method, label in (("certified", "certified disproofs"), ("lean_refutation", "Lean refutations"),
                          ("judge_reviewed", "judge-reviewed disproofs")):
        if names := disproofs[method]:
            lines.append(f"{label} ({len(names)}): " + ", ".join(names))
        temporal_names = [package_label(e.package) for e in evaluations if any(
            o.disproof_method == method and (d := o.disproof) and
            d.get("judge_review", d).get("goal_kind") == "temporal" for o in (e.abstraction, e.baseline))]
        if temporal_names:
            lines.append(f"temporal disproofs ({method}, {len(temporal_names)}): " + ", ".join(temporal_names))
    if contradictory:
        lines.append(
            "CONTRADICTORY — one arm proved what the other disproved: "
            + ", ".join(contradictory)
        )
    if refused:
        lines.append(
            "DISPROOF REFUSED — evaluation could not certify the run's counterexample: "
            + ", ".join(refused)
        )
    if drifted:
        lines.append(
            "MODEL DRIFT — the arms were not given the same problem: "
            + ", ".join(drifted)
            + "; these results compare different models and are not valid"
        )
    if leaked:
        lines.append(
            "ISOLATION BREACHED — one arm's artifacts found in the other's package: "
            + ", ".join(leaked)
            + "; these results do not measure independent runs"
        )
    return "\n".join(lines) + "\n"


def render_json(evaluations: list[Evaluation]) -> str:
    return (
        json.dumps(
            {"evaluations": [e.to_object() for e in evaluations]},
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )
