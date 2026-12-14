"""The refinement chain pipeline's one stage (`inveil.pipeline.chain`), one agent session in two phases:

1. **Build.** The agent rewrites the original model (version 0) with the `chain_*` tools: it edits the
   working copy `chain/work/Model.lean` and makes each edit the next version by a step whose
   obligations Lean proves. `chain_ready` on a closed head hands the head over
   (`CheckerService.chain_handoff`): it is registered as layer `sketch:chain`, and the step tools
   refuse from then on. The agent allocates the run’s time between build and proof.
2. **Proof.** The same session finds and proves the head's invariant with direct's check and proof
   tools and provers, on layer `sketch:chain`; done when a whole check of that layer holds.

The driver then runs the gate (`pipeline.chain.gate`); a refusal resumes the same session. A model
concern the judge finds plausible reopens the step tools in the same session (back to build). Both
phases continue under the run's one deadline, as direct does (`stage_end`).
"""

from __future__ import annotations

import json
import os
from collections.abc import Callable
from pathlib import Path

from .. import chain_diagnosis, chain_tools, run_budget
from ..agents.prover import REPORT_MINUTES
from ..lean import repository_root
from ..review import RecordClient, holds
from ..vc_options import selection_off
from ..workspace import Workspace
from .direct import DirectInferenceStage

#: How the session is entered: 1 for its first turn, then once more after each gate refusal (resumed).
ATTEMPT_ENV = "INVEIL_CHAIN_ATTEMPT"
#: The head version's layer.
LAYER = "sketch:chain"
#: What the session reads first when it is resumed after the gate refused: the reasons.
FEEDBACK = Path("chain") / "feedback.md"
#: The head version's clause file (the layer's `invariants`).
INVARIANTS = Path("chain") / "invariants.lean"
#: The build stage's draft, carried into the head's clause file after the seeds.
DRAFT_INVARIANTS = chain_diagnosis.DRAFT
#: Clauses to prove jointly with the head's invariant, and generic lemma modules
#: (`pipeline.chain.register_head`).
SEEDS = Path("chain") / "seeds.lean"
SEED_LEMMAS = Path("chain") / "lemmas"
#: The agent's working log, both phases: the difficulty list of the build, then the proof's log.
NOTES = Path("chain") / "notes.md"


def current_attempt() -> int:
    try:
        return max(1, int(os.environ.get(ATTEMPT_ENV, "1")))
    except ValueError:
        return 1


def _state(package: Path) -> dict:
    """The chain's state (`chain.Store.state`), read without the model; empty before version 0."""
    path = package / chain_tools.STORE / "state.json"
    try:
        found = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return found if isinstance(found, dict) else {}


class _Round:
    command = ""

    def problem_files(self, package: Path) -> tuple[Path, ...]:
        # The chain's store (versions, step files, builds, state) is the tools' and the driver's to
        # write: the sandbox lets the agent read it, not write it.
        store = package / chain_tools.STORE
        own = (store,) if store.is_dir() and not store.is_symlink() else ()
        return (*super().problem_files(package), *own)  # type: ignore[misc]

    def _working(self, package: Path) -> str:
        return f"""
## Working

Time left for this stage: {run_budget.describe(run_budget.left())}.
Checkout root: `{repository_root()}`; resolve repository paths there and do not search outside it.
`/tmp` does not survive between turns: keep what a later session needs under `{package / 'chain'}`.
Use the `veil_checker` MCP tools (in Claude Code, `mcp__veil_checker__<tool>`): only what they record
counts. Run one heavy job at a time (a check of any kind or its continue_check, a model run
or search). Independent light calls (probes, proof attempts, reads) can be sent together in one turn: the
checker may queue them, which costs wall time, not turns. Never poll with sleeps. A tool error is not a pass.
"""


def handed_over(package: Path) -> bool:
    """Whether the chain is closed: its head handed over to the proof phase (`chain_handoff`)."""
    state = _state(package)
    return bool(state.get("closed")) and state.get("ready") == state.get("head")


class ChainStage(_Round, DirectInferenceStage):  # type: ignore[override]
    command = "chain"
    # Its own turn files (`chain.log`, `chain.usage.json`, its judges'), not direct's it would inherit.
    log_stem = "chain"
    title = "InVeil — Refinement Chain"
    skill = "veil-refinement-chain"
    revisable = False
    description = """
Rewrite the target model by proved steps into one that is easier to prove, then find and prove its
invariant, in one session (run by `infer-run --pipeline chain`).
"""
    requires = ("inference.json",)
    produces = ()  # type: ignore[assignment]

    def head_done(self, ledger: RecordClient, package: Path) -> list[str]:
        """Why the proof phase is not done: the chain is not handed over, or the newest current whole
        check of the head's layer does not hold. Empty when it is done."""
        from ..checker_daemon import DaemonError

        if not handed_over(package):
            return ["the chain is not handed over (`chain_ready`)"]
        try:
            newest = self._newest_whole(ledger, package, LAYER)
        except (DaemonError, OSError, ValueError) as exc:
            return [f"the records could not be read: {exc}"]
        if newest is None or not holds(newest):
            return [f"no current whole check of layer `{LAYER}` holds"]
        return []

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        # The driver decides what follows (`pipeline.chain`).
        return True

    def summarize(self, ws: Workspace, names: list[str]) -> None:
        return None

    def stage_end(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                  seconds: Callable[[], float | None]) -> str | None:
        if not handed_over(package):
            return (f"The chain is still open (no `chain_ready`). Time left in the run: {left}.\n\n"
                    "Leave time to prove and certify the head. Review the costliest group, record any remaining "
                    "difficulty, and call `chain_ready` when the head is ready for proof.")
        problems = self.head_done(ledger, package)
        if not problems:
            return None
        return (f"The head's invariant is not established. Time left: {left}.\n\n"
                + "\n".join(f"- {p}" for p in problems)
                + f"\n\nKeep closing its goals, then run `check` with kind=invariants and layer={LAYER}.")

    def _guidance(self, ws: Workspace, name: str) -> str:
        notes = super()._guidance(ws, name)
        if current_attempt() == 1:
            return notes
        package = self.package_dir(ws, name)
        context = (f"Continue the same chain in `{package}`. Resolve paths from the current target directory "
                   f"`{ws.target_root(name)}`. Check the existing head and working copy with `chain_status`. "
                   "For a counterexample on an infinite instance, `refute_target` takes the Lean proof body.\n")
        feedback = package / FEEDBACK
        if feedback.is_file():
            context += f"Read the gate's recorded feedback in `{feedback}`.\n"
        return context + notes

    @staticmethod
    def _working_start(package: Path) -> str:
        """Describe the starting model and the fixed prelude the store supplies."""
        state = _state(package)
        shared = state.get("shared")
        if shared:
            start = f"This stored chain uses `{shared}`. Keep its import and opens."
        else:
            start = ("It starts as the target model. Keep the declarations and constructor order of retained enums. "
                     "You can drop an enum when the new version no longer uses its sort.")
        if prelude := state.get("prelude"):
            start += (f" The store supplies the original prelude from `{prelude}`. "
                      "Keep the original text before `veil module` verbatim or omit it.")
        if isinstance(head := state.get("head"), int):
            start += f" Current head: v{head}."
        return start

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        summary = chain_diagnosis.opening_summary(package)
        structure = (f"{summary} For individual field reads or writes, consult `{package / chain_diagnosis.STRUCTURE}`."
                     if summary else "The structural scan is unavailable. Use the sweep's action counts.")
        no_step_reuse = ": the proof phase reuses the draft sweep's results"
        if selection_off():
            no_step_reuse = ""
            structure = summary or "Inspect the target model to identify costly actions."
            draft_instructions = (f"Write at least three supporting invariants for version 0 in `{DRAFT_INVARIANTS}`. "
                                  "Use the draft and the model structure to choose a step.")
        else:
            draft_instructions = f"""Write at least three supporting invariants for version 0 in `{DRAFT_INVARIANTS}`, then run
`check_premises(chain_draft="target", sweep={{"goals":"all","related":true,"fmf":"off"}}, seconds=10)`.
The first step requires the finished sweep of the current draft. Its reply ranks the costly actions
and groups; open the full report only if you need more rows. Use those groups or action
counts to pick one structural step on the costliest part of the model."""
        prompt = f"""# Refinement chain

One session, two phases. First you rewrite the target model, by steps each proved in Lean, into a
version whose invariant is easier to prove. Then, on that version (the head), you find and prove the
invariant. The driver accepts the result only by a Lean theorem: the steps composed with the head's
invariant give the target's checked clauses (its `invariant` and `safety` clauses), under its
trusted clauses when it has any, as a direct proof. Keep the target's trusted clauses verbatim in
every version, along with the fields and definitions they read. Do not add trusted clauses.

## Inputs

- Manifest: `{package}/inference.json`
- Target model (read-only): `{package / self.model_file(package)}`
- The chain: `{package / 'chain'}` (`chain_status` lists its versions)
- Working copy, which you edit: `{package / chain_tools.WORK}`. {self._working_start(package)}
- Draft invariant, first for the target, which you edit: `{package / DRAFT_INVARIANTS}`
- Seeds for the head's invariant, which you may write: `{package / SEEDS}` (clauses) and
  `{package / SEED_LEMMAS}/<Name>.lean` (generic lemma modules)
- Your notes, both phases: `{package / NOTES}`

## Phase 1: build

{self._skill_instruction()}

{structure}

The goal is a protocol whose invariant is easier to prove: a rewrite pays when it turns goals the
solver cannot close, or whose hand proofs piece facts together from several fields, into goals it
closes or proves directly. Deleting, merging and collapsing state are means to that; shortening alone
does not count.
For a local rewrite, pass edits=[{{"old":"unique model text","new":"replacement"}}] to
`chain_step` to edit and prove in one call. For a larger rewrite you can edit the working copy directly.
Keep the original checked clause names and `prove_on_instantiation` block. The tool renames the module.
{draft_instructions} Keep each rewrite small enough that the tactics close almost all of its leaves
and coupling goals: each leaf they leave needs a hand proof. A rewrite is likely worth it when the
goals are full of existentials or alternating quantifiers that it removes. Let the protocol's size set
how much you rewrite: on a small protocol with few VCs or a mostly automatic proof, rewrite little or
hand over version 0 with no step; on a large one (hundreds or thousands of VCs), a small rewrite can
remove dozens of hand proofs, so consider more abstractions. Facts a short lemma closes
belong to the proof phase. Judge on a draft of the invariant, using the skill's general recipe and
its section on when and how to abstract. Keep the draft current as the model changes
and record which goals each rewrite should simplify.

Leave open goals of a step or coupling set to a prover: by default (`prover` omitted or `basic`)
the driver runs one on them, and the call returns once it has proved them or its time expires (up
to {REPORT_MINUTES} minutes, capped by the run deadline). Start with `basic`; use `advanced` only
after `basic` failed on the same leaves, or for a leaf that clearly needs nonlinear arithmetic or
induction. Choose `self` only when you expect the open goals to
show a modeling problem you need to inspect, such as a wrong witness or a missing coupling. When a
prover fails, the reply lists the closed and open leaves and the Lean goal file holds its partial
proof: read the open goals then, and continue with the single-leaf checks and submission tools from
the skill, or change the model.

Budget both phases and certification against the run's total time. After a rewrite, before `chain_ready`,
record what happened to the costliest part of the proof and why any difficulty stays. When you hand over
version 0 with no step, call `chain_ready` directly, with no notes{no_step_reuse}. `chain_ready` hands over
the head and closes the step tools.

## Phase 2: the head's invariant

{proof_phase()}

A model concern (`raise_model_concern`) with evidence that the head or the protocol is wrong (a
trace, or a failing check that shows it) reopens the step tools if the judge finds it plausible.
"""
        prompt += self._read_only(package) + self._working(package)
        return prompt + self._guidance(ws, name)


#: How long the driver's hand-off call may take (its compile of the head, `HANDOFF_SECONDS`, and slack).
HANDOFF_CALL_SECONDS = 2100

#: What the proof phase is, said at the hand-off and in the prompt.
PROOF_PHASE = (
    f"Find and prove the head's inductive invariant on layer `{LAYER}`: every check and proof tool takes "
    f"layer={LAYER}; its clauses go in `{INVARIANTS}` (it starts from your seeds and draft), and your generic lemmas "
    f"(`{SEED_LEMMAS}`) are the layer's lemma library. Follow the proof phase of the chain skill, which "
    "points to the direct skill's sections for clauses, checks, open goals and hand proofs (where they say "
    f"`baseline-log.md`, write `{NOTES}`); give the goals "
    "the solver leaves open, per action, to prover subagents. A completed check returns proof_targets "
    "for undecided goals with an exportable theorem in this job. Use its job_id and those failure_ids "
    "directly for delegation. Use open_goals for older jobs, omitted goals or other statuses. "
    "Keep using your notes and the difficulty list "
    f"from the build. The phase ends when a whole check of layer `{LAYER}` holds."
)

#: With premise selection on: the build's draft sweeps are recorded for layer `sketch:chain`
#: (`checker_server.chain_head_model_key`), and the proof phase starts from them.
SWEEP_CARRIED = (
    " When the head is a version the build's draft sweep checked (version 0 with no step, say), the "
    "sweep's SMT results are this layer's: start with check(mode=\"incremental\"), which reuses what it "
    "proved, not with a whole check or another sweep."
)


def proof_phase() -> str:
    """What the proof phase is (`PROOF_PHASE`), with `SWEEP_CARRIED` when premise selection is on."""
    return PROOF_PHASE + ("" if selection_off() else SWEEP_CARRIED)
