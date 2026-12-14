"""Direct invariant inference on the concrete model."""

from __future__ import annotations

import json
import math
import os
from collections.abc import Callable
from contextvars import ContextVar
from pathlib import Path
from typing import Any

from .. import ghost_protocol, refinement_goal, run_budget, safe_io, temporal
from ..agents import TurnFiles, sketcher
from ..layers import LAYER_RESULTS
from ..refinement_budget import LEAN_RUN_SECONDS
from ..review import RecordClient, holds
from ..setup import skill_path
from ..workspace import Workspace, parent_package
from .arms import ARM_GATES
from .base import (
    MIN_REPLAY_SECONDS,
    READ_WHOLE,
    RECONSIDER_SKETCH,
    Stage,
    continuation_text,
    latest_record,
    opt_minutes,
)

given_proof: ContextVar[str | None] = ContextVar("given_proof", default=None)


class DirectInferenceStage(Stage):
    command = "direct"
    revisable = False
    title = "InVeil — Direct Invariant Inference"
    skill = "veil-invariant-direct"
    log_stem = "direct-inference"
    description = """
Infer an inductive invariant for the target's concrete model, on that model alone.

Prerequisites:
  inference.json and the concrete model it names.

"""
    requires = ("inference.json",)
    produces = ("baseline-invariants.lean", "baseline-log.md", "baseline-result.json")
    final_result = "baseline-result.json"
    certificate_layer = "baseline"

    @classmethod
    def ghost_enabled(cls) -> bool:
        """Whether the run allows the ghost delivery (`--enable-with-ghost`, set by the driver)."""
        return os.environ.get(ghost_protocol.WITH_GHOST_ENV) == "1"

    @classmethod
    def ghost_available(cls, package: Path) -> bool:
        return (cls.ghost_enabled() and parent_package(package) is None and not cls.proof_goals(package)
                and not run_budget.ahead())

    @classmethod
    def ghost_status(cls, ledger: RecordClient, package: Path) -> dict[str, Any]:
        from ..checker_daemon import DaemonError

        if cls.ghost_available(package):
            try:
                return ledger.client.call(package, "driver", "ghost_status", {})
            except (DaemonError, OSError, ValueError):
                pass
        return {}

    def produced(self, package: Path) -> tuple[str, ...]:
        """With a current ghost delivery (`publish_ghost`), the ghost route's files in place of the
        baseline's clauses and result."""
        try:
            delivery = json.loads(safe_io.read_text(package, package / ghost_protocol.DELIVERY))
        except (OSError, ValueError):
            return self.produces
        if not isinstance(delivery, dict):
            return self.produces
        files = (ghost_protocol.DELIVERY, delivery.get("model"), delivery.get("invariants"),
                 LAYER_RESULTS["ghost"], "baseline-log.md")
        return tuple(dict.fromkeys(item for item in files if isinstance(item, str) and item))

    def ghost_judge_files(self, work_dir: Path) -> TurnFiles:
        return TurnFiles(log=work_dir / f"{self.log_stem}-ghost-judge.log",
                         prompt=work_dir / f".{self.log_stem}-ghost-judge-prompt.md")

    @classmethod
    def publish_ghost(cls, ledger: RecordClient, package: Path) -> dict[str, Any] | None:
        delivery = cls.ghost_status(ledger, package).get("delivery")
        path = package / ghost_protocol.DELIVERY
        if delivery is None:
            safe_io.unlink(package, path)
        else:
            safe_io.write_json(package, path, delivery)
        return delivery

    def after_accepted(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> None:
        package = self.package_dir(ws, name)
        if ledger is not None and self.ghost_available(package) and self.publish_ghost(ledger, package):
            print(f"{name}: ghost model accepted and checked ({package / ghost_protocol.DELIVERY})")

    def acceptor_for(self, ws: Workspace, name: str) -> str | None:
        if self.refinement_goal(self.package_dir(ws, name)):
            return "the protected baseline check and the refinement proof audit"
        if self.named_goals(self.package_dir(ws, name), "theorem_goal"):
            return "the protected baseline check and the theorem_goal proof audit"
        if self.proof_goals(self.package_dir(ws, name)):
            return "the protected baseline check and the temporal proof audit"
        return super().acceptor_for(ws, name)

    @classmethod
    def named_goals(cls, package: Path, field: str) -> tuple[str, ...]:
        concrete = (cls._read_manifest(package) or {}).get("concrete")
        goals = concrete.get(field) if isinstance(concrete, dict) else None
        return tuple(goals) if isinstance(goals, list) and all(isinstance(goal, str) for goal in goals) else ()

    @classmethod
    def temporal_goals(cls, package: Path) -> tuple[str, ...]:
        return cls.named_goals(package, "temporal")

    @classmethod
    def refinement_goal(cls, package: Path) -> str | None:
        concrete = (cls._read_manifest(package) or {}).get("concrete") or {}
        goal = concrete.get("refinement_goal")
        return goal["name"] if isinstance(goal, dict) else None

    @classmethod
    def proof_goals(cls, package: Path) -> tuple[str, ...]:
        goal = cls.refinement_goal(package)
        return cls.temporal_goals(package) + cls.named_goals(package, "theorem_goal") + ((goal,) if goal else ())

    @classmethod
    def proof_kind(cls, package: Path) -> str:
        if cls.refinement_goal(package):
            return "refinement"
        return "theorem_goal" if cls.named_goals(package, "theorem_goal") else "temporal"

    @classmethod
    def proof_tool(cls, package: Path) -> str:
        return "check_refinement_goal" if cls.refinement_goal(package) else "check_" + cls.proof_kind(package)

    def obligation_outcome(self, ledger: RecordClient, package: Path, *, seconds: float | None = None
                           ) -> dict[str, Any]:
        """Use the protected baseline record and a replay bound to its exact input hashes."""
        from ..checker_daemon import DaemonError

        goals = self.proof_goals(package)
        if not goals:
            return {}
        query, expected = self._gate_query(self.final_result)
        replay: dict[str, Any] = {}
        record = None
        try:
            if seconds is not None and seconds > 0 and self.final_holds(ledger, package):
                limit = min(LEAN_RUN_SECONDS, math.ceil(seconds))
                tool = self.proof_tool(package)
                replay = ledger.client.call(package, "driver", tool, {"timeout": limit},
                                            timeout=limit + 5)
            else:
                replay = ledger.client.call(package, "driver", "temporal_status", {})
            # Check currency after the Lean run, including after file edits made during it.
            record = latest_record(ledger, package, query, expected)
        except (DaemonError, OSError, ValueError) as exc:
            replay = {"diagnostics": str(exc)}
        established = record is not None and holds(record)
        same = record is not None and record.get("inputs") == (replay.get("inputs") or {}).get("layer")
        proved = established and same and replay.get("proved") is True
        if not established:
            diagnostics = "The protected baseline full check has not established the current model and clauses."
        elif replay.get("proved") is True and not same:
            diagnostics = "The proof replay and the baseline full check used different inputs."
        else:
            diagnostics = replay.get("diagnostics", "")
        groups = {kind: self.named_goals(package, kind) for kind in ("temporal", "theorem_goal")}
        if refinement := self.refinement_goal(package):
            groups["refinement"] = (refinement,)
        checked = {a["goal"] for a in replay.get("attempts", []) if a.get("proved") and established and same}
        outcome: dict[str, Any] = {"safety": {"established": established, "run_id": (record or {}).get("run_id")}}
        for kind, names in groups.items():
            if names:
                count = len(names) if proved else len(checked.intersection(names))
                outcome[kind] = {"proved": count == len(names), "goals": list(names), "proved_count": count,
                                 "diagnostics": diagnostics, **({"inputs": replay["inputs"]} if count else {})}
        return outcome

    @staticmethod
    def pending(outcome: dict[str, Any]) -> list[dict[str, Any]]:
        return [outcome[k] for k in ("temporal", "theorem_goal", "refinement") if k in outcome
                and not outcome[k]["proved"]]

    def stage_end(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                  seconds: Callable[[], float | None]) -> str | None:
        ghost = self.ghost_status(ledger, package)
        if ghost.get("delivery"):
            return None
        continuation = super().stage_end(ledger, package, left=left, ahead=ahead, seconds=seconds)
        if ghost:
            if self.final_holds(ledger, package):
                return None
            if ghost.get("review_id"):
                ghost_pending = self._finish_ghost(ledger, package, left=left, ahead=ahead, seconds=seconds)
                if ghost_pending is None:
                    return None
                return "\n\n".join(part for part in (continuation, ghost_pending) if part)
            return ((continuation or "") + "\n\nTo deliver your ghost model, submit the current version "
                    "with `submit_ghost_protocol` and finish its full check.")
        if continuation is not None or not self.proof_goals(package):
            return continuation
        outcome = self.obligation_outcome(ledger, package, seconds=seconds())
        pending = self.pending(outcome)
        if not pending or not outcome["safety"]["established"]:
            return None
        result = pending[0]
        refinement = self.refinement_goal(package)
        tool = self.proof_tool(package)
        filename = temporal.submission_file(bool(refinement), bool(self.named_goals(package, "theorem_goal")))
        return (f"The proof obligations have not passed. Time left: {left}.\n\n"
                f"{result['diagnostics']}\n\n"
                f"Continue proving {', '.join(result['goals'])}. Update `{filename}` and use "
                f"`{tool}` to check your proofs. Use the baseline full check after edits to the clauses.")

    def _finish_ghost(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                      seconds: Callable[[], float | None]) -> str | None:
        from ..checker_daemon import DaemonError

        limit = seconds()
        try:
            if (limit is not None and limit >= MIN_REPLAY_SECONDS
                    and ledger.client.call(package, "driver", "certificate", {"layer": "ghost"}).get("complete")):
                ledger.run_tool(package, {"kind": "invariants", "layer": "ghost", "timeout": int(limit)},
                                timeout_seconds=limit, gate=True)
                if self.ghost_status(ledger, package).get("delivery"):
                    return None
            newest = self._newest_whole(ledger, package, "ghost")
        except (DaemonError, OSError, ValueError):
            newest = None
        return continuation_text("the ghost model's full invariant check", package, newest, left=left, ahead=ahead)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        package = self.package_dir(ws, name)
        if not self.proof_goals(package):
            return super().accepts(ws, name, ledger)
        if ledger is None:
            return False
        budget = opt_minutes(ws, "recheck_minutes") * 60
        left = run_budget.left()
        outcome = self.obligation_outcome(ledger, package, seconds=budget if left is None else min(left, budget))
        pending = self.pending(outcome)
        print(f"  {name}: {pending[0]['diagnostics']}" if pending else
              f"  {name}: {len(self.proof_goals(package))} goal(s) proved")
        return not pending

    def _framing(self) -> str:
        return """Work from this model alone, with no abstraction.

## Do not read

Another route's artifacts, if any exist, are off limits for this task:
`Abstract.lean`, `Refinement.lean` and the check files under `Refinement/`,
`abstract-invariants.lean`, `concrete-invariants.lean`, and any report or log
they produced (`abstraction.md`, `refinement-result.json`, `inference-log.md`,
`transfer-report.md`): this stage works from the model alone. If you open
one by accident, say so in your log.

The repository may also contain solved packages for other protocols. Those are
fair game for Veil syntax and idiom. If you find a solved package for this
protocol, do not read it, and record that you found it: the run has to be
discarded."""

    def _sketches(self, ws: Workspace) -> str:
        opts = getattr(ws, "opts", {})
        if not opts.get("sketch"):
            return ""
        if opts.get("agent", "claude-code") == "claude-code" and sketcher.offered(self.command, "author"):
            workflow = (
                f"Delegate each new sketch and every revision to the `{sketcher.NAME}` subagent "
                f"(Agent tool, subagent_type `{sketcher.NAME}`, model field unset). "
                "Start a new Sketcher for every revision; never resume an earlier one with SendMessage. "
                f"The sketch's notes file (`{sketcher.NOTES}` in its directory) carries the earlier design "
                "decisions and rejected candidates; in the revision's assignment, say what to change and why. "
                "For a new sketch, create its directory and files and register its entry under "
                "`sketches` in `inference.json`. Give the Sketcher the target model path, sketch directory, "
                "registered layer, Lean module name and sketch file paths. Tell it to edit files only inside the assigned "
                "sketch directory. "
                "Delegate as soon as you can describe the actors and steps in a specific scenario "
                "and the safety question it should answer. Point to the corresponding actions in the "
                "target as syntax examples. Ask the Sketcher to write a small protocol skeleton first, "
                "extend it in steps, then work out the local argument and propose supporting clauses. "
                "Include a check plan in the assignment. Ask for one SMT check and an assessment of the "
                "open VCs. The Sketcher may check selected premises on a few specific open goals. "
                "Partial results are enough for this handoff. "
                "Ask for the sketch and candidate invariant file paths, SMT counts and open VC review, "
                "scenario test results, and a brief rationale. Do not ask for dependency analysis, "
                "ablation, minimal clause sets, or every VC to be proved. "
                "Scenario tests are optional. If you need one, give the `run_model` mode, instance or bounds, "
                "time budget, and the trace or outcome you want. Ask the Sketcher to report blocked "
                "checks or unexpected results so you can decide what to try next. "
                "Launch independent Sketchers in one batch with run_in_background=true. Immediately call "
                "wait_for_sketches with the agent IDs from that batch. While the batch is pending, wait "
                "instead of working out the safety argument, drafting clauses, or checking the target. "
                "If the wait returns refresh, call it again with batch_id alone. Once it returns finished, "
                "read the candidate invariant files and rationale from the handoff. Use the sketch argument, "
                "the checks, and any counterexamples to select the facts the target safety proof needs. "
                "Adapt or combine candidates and add support for state the sketch omitted. "
                "Check the chosen clauses on the target model and identify which sketch assumptions need justification. "
            )
        else:
            workflow = (
                "Write a sketch and iterate on it before your first invariant check of the target model. "
                "Consider testing the scenario on your sketch with `run_model` when practical. "
            )
        return (
            "## Sketches\n\n"
            f"Read Writing one and Recommended patterns in `{skill_path('veil-sketch')}` now. "
            f"{workflow}"
            "Start with the riskiest mechanism and use focused sketches where they can guide the "
            "safety argument before spending hand proofs. "
            "If SMT cannot translate a goal, try the mechanism in EPR so you can test clauses quickly.\n\n"
            + RECONSIDER_SKETCH + "\n\n"
        )

    def _temporal_section(self, package: Path) -> str:
        """The prompt's temporal obligations, if the package declares temporal goals."""
        goals = self.temporal_goals(package)
        if not goals:
            return ""
        refinement = self.refinement_goal(package)
        filename = temporal.submission_file(bool(refinement), bool(self.named_goals(package, "theorem_goal")))
        proof_goals = self.proof_goals(package)
        submission = json.dumps(dict.fromkeys(proof_goals, "<Lean tactic body>"), indent=2)
        return f"""
## Temporal obligations

When you start the temporal proofs, normally after completing the baseline safety
certificate, read `{skill_path('veil-temporal')}` and its examples as needed. Prove each goal in `concrete.temporal`
on the concrete model in this same turn. Write the proof bodies in
`{package / filename}`. Each temporal body starts after `prove_temporal_by`.

```json
{submission}
```

Pass `goal` to `check_temporal` to check one body while editing. Helper
invariants used through `hInv` belong in the baseline clause file. The driver
checks the complete submission and the baseline on the same inputs.
"""

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        if getattr(ws, "opts", {}).get("given_invariant"):
            failed = ws.opts.get("given_failed_goals")
            review = f"Review these SMT counterexamples from the precheck: {failed}.\n" if failed else ""
            return self._complete_prompt(ws, name, f"""Prove the given invariant on the concrete model in {package}.
Read the proof-only instructions in {skill_path('veil-invariant-direct').with_name('GIVEN.md')}.
{READ_WHOLE}
Start with the baseline clause file named in inference.json. Write baseline-log.md with the outcome,
including each failing action and clause if the given set is not inductive.
{review}{self._framing()}{self._temporal_section(package)}""")
        prompt = f"""# Veil Direct Invariant Inference Task: {name}

Find an inductive invariant for the concrete model, working on that model alone.

{self._sketches(ws)}{self._framing()}

## Inputs

- Manifest: {package}/inference.json
- Concrete model: {package / self.model_file(package)}
- Candidate clauses (you own this file): {package}/baseline-invariants.lean

## Methodology

{self._skill_instruction()}

Consider using `run_model` on the concrete model for protocol scenarios
that would clarify your argument. When you replay an action sequence from a
sketch, record whether the concrete run reaches it and reports a safety violation.

Check the original model through the `veil_checker` MCP tool `check` with
kind=invariants and layer=baseline; only those runs are recorded. The shell CLI
(`{self._cli(f"check-invariants {package}/inference.json baseline")}`) is a fallback only if the checker server is unavailable; its runs leave no record.

## Baseline outputs

- `{package}/baseline-invariants.lean`
- `{package}/baseline-log.md`
- `{package}/baseline-result.json`, which the checker service writes from the
  layer's final check: its full check, which the driver runs when your turn
  ends with every goal covered. You write nothing for it
- a `baseline` entry in `{package}/inference.json`
"""
        if self.ghost_available(package) and getattr(ws, "opts", {}).get("ghost_review", True):
            ghost_doc = skill_path("veil-invariant-direct").parent / "GHOST.md"
            prompt += f"""
## Optional ghost protocol

If auxiliary state would simplify the proof, you can deliver a complete
`WithGhost.lean` model with its own inductive invariant instead of the baseline outputs.
On that route `baseline-invariants.lean` and `baseline-result.json` are not needed: the
run's result is `with-ghost-result.json`. Still write `baseline-log.md`.
Read `{ghost_doc}` first. Use ordinary mutable fields for the added state. Keep the original model read-only.
Keep the added fields out of the original control flow and data flow, and initialize
and update them as part of existing actions. Keep the same splice markers for clauses
and checks in the candidate model. Before any review, the checker refuses a candidate
that changes a safety property, the text before `veil module`, an original sort,
immutable symbol, theory definition, instantiation or assumption, an original definition,
an original action's parameters or an original field's type, or that adds an assumption,
a `trusted` clause, or an `instantiate` over an original sort. New sorts, immutable
symbols and `theory ghost` definitions are allowed.

Declare `ghost` in `inference.json`, for example
`{{"module": "Protocol", "model": "WithGhost.lean", "invariants": "with-ghost-invariants.lean"}}`.
Set `module` to the candidate's Veil module name. Call `submit_ghost_protocol` with an
explanation of the added fields, their initial values and updates, and how they help.
You can check your draft using `check(kind="invariants", layer="ghost")` and use the usual
proof tools on that layer. A delivery needs the judge's acceptance of the current model
and a passing full check. Submit the model again after edits to it. Edits to clauses or
attached proofs only need a fresh check. End your turn when either model is ready for
its final check. The run finishes as soon as one submission passes. Use sketches if they
help your work.
"""
        refinement = self.refinement_goal(package)
        prompt += self._temporal_section(package)
        if theorems := self.named_goals(package, "theorem_goal"):
            filename = temporal.submission_file(bool(refinement), True)
            prompt += f"""
## Theorem goals

Read `{skill_path('veil-theorem-goal')}`. Prove {', '.join(theorems)} under the module assumptions.
The model's `theorem_goal` declarations give the exact predicates. Submit their tactic bodies
in `{filename}` and use `check_theorem_goal` with the goal name while editing.
"""
        if goal := refinement:
            prompt += f"""
## Refinement obligation

Prove `{goal}.ProofObligation` on the original concrete model. The protected
`concrete.refinement_goal` names the abstract model and refinement map. The
conclusion `{goal}.Obligation` is a forward simulation on reachable states
for every symbolic instance.

Start with `intro hInv` to introduce `{goal}.BaselineInvariant`.
Read the fixed-map guide at `{skill_path('veil-temporal').with_name('FIXED-MAP.md')}`
for the generated goals and a complete example. Supply the tactic body under
`{goal}` in `{refinement_goal.PROOFS_FILE}`. Pass `goal: "{goal}"` to
`check_refinement_goal` while editing.
"""
        return self._complete_prompt(ws, name, prompt)


def require_inductive(package: Path, *, ledger: RecordClient | None, recheck_minutes: float) -> None:
    """A direct run's gate: a current, protected record of the baseline layer's whole check holds."""

    item = ARM_GATES["baseline"]
    if ledger is None:
        raise ValueError(f"no checker service to verify the baseline invariant ({item} is unverified)")
    closed = Stage._ledger_gate(ledger, package, item, package.parent.name, recheck_minutes)
    if closed is not None:
        raise ValueError(closed)
