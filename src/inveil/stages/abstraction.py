"""The abstraction stage, with its judge."""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

from .. import abstract_child, safe_io
from ..abstraction_checks import BASIC_SECONDS
from ..abstraction_checks import KIND as BASIC_CHECK_KIND
from ..abstraction_checks import render as render_basic_check
from ..abstraction_feedback import abstraction_fingerprint, prepare_revision, validate_contracts
from ..agents import TurnFiles
from ..historical_inference import archive_reference
from ..lean import repository_root
from ..refinement_budget import (
    DEFAULT_COMPILE_MINUTES,
)
from ..review import REVIEW_SCHEMA, ExperimentStatus, RecordClient, Review, Reviewed
from ..workspace import Workspace
from .base import READ_WHOLE, Stage, diagnosed


class SubmissionOutOfTime(Exception):
    """The run's total time ended a submission's elaboration check, which then says nothing about the models."""


class _AbstractionHandoff(Stage):
    """The files an abstraction hands on, validated as prerequisites
    (`Stage.check`): what the refine stage, now gone, required of it."""

    requires = (
        "inference.json",
        "Abstract.lean",
        "Refinement.lean",
        "critical-actions.json",
        "abstraction-handoff.md",
        "abstraction-contracts.json",
    )


class _AbstractModel(Stage):
    """What an accepted abstraction leaves besides its handoff: the abstract model. No search
    result is part of it: the refinement checks' records, the verdict check's among them, are the
    judge's evidence (`AbstractionStage.review_evidence`), and only elaboration blocks
    (`AbstractionStage.submit`)."""

    requires = ("inference.json", "Abstract.lean")


class AbstractionStage(Stage, Reviewed):
    command = "abstract"
    #: Its output passes with its handoff's and its abstract model's files (`accepts`): then the
    #: abstract model is exported as a child target. No refinement check gates it.
    next_stage = None

    @property
    def acceptor(self) -> str:
        return "the abstraction's handoff"

    def acceptance(self) -> Stage:
        return _AbstractModel()
    accepts_revise = True
    title = "InVeil — Abstraction"
    skill = "veil-abstraction"
    log_stem = "abstraction"
    judge_skill = "veil-abstraction-judge"
    review_rounds = 3
    description = """
Derive an abstract Veil model and a state projection from a concrete model.

Prerequisites:
  the concrete model, inference.json and critical-actions.json in .inveil/inference/
"""
    requires = ("inference.json", "critical-actions.json")
    produces = (
        "Abstract.lean",
        "Refinement.lean",
        "inference.json",
        "abstraction.md",
        "abstraction-handoff.md",
        "abstraction-contracts.json",
    )

    def before_fresh_turn(self, ws: Workspace, name: str) -> None:
        if ws.opts.get("revise"):
            prepare_revision(self.package_dir(ws, name))

    def hidden_inputs(self, package: Path) -> tuple[Path, ...]:
        """The validation profile and the executable setup (`Stage._problem_scope`):
        submission checks choose their scope from the models alone."""

        return self._problem_scope(package)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        """The handoff's files, then the abstract model's. No ledger gate:
        what the refinement checks found is the judge's to weigh."""

        return _AbstractionHandoff().check(ws, [name]) and super().accepts(ws, name, ledger)

    def after_accepted(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> None:
        """Mark a revision as made, and create (or update) the child target whose concrete model
        is the accepted abstract model (`inveil.abstract_child.export`)."""

        package = self.package_dir(ws, name)
        validate_contracts(package / "abstraction-contracts.json")
        abstract_child.export(package)
        feedback = package / "abstraction-feedback.json"
        if feedback.exists():
            data = json.loads(feedback.read_text())
            if data.get("status") == "in_revision":
                data["status"] = "revised"
                feedback.write_text(json.dumps(data, indent=2) + "\n")

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        prompt = f"""# Veil Abstraction Task: {name}

Derive a coarser Veil model, and the relation or projection onto it, from the
concrete model in this package. This is the abstract stage of invariant
inference by abstraction: the driver's checks test the refinement on finite
instances, and later stages infer the abstract invariant and transport it
back.

## Inputs

- Concrete model: {package / self.model_file(package)}
- If declared, read-only `concrete.finite` names the model for BFS, walks and critical-action paths.
  Write the refinement map in the concrete model's vocabulary only (its fields, theory symbols and
  sorts); checks of the finite model read it through the package's read-only port map
  (`concrete.finite.port_map`). `diagnose_refinement` reports a symbol the port map does not provide.
- Critical actions: {package}/critical-actions.json, selected independently by
  the preceding agent. Map each one to a named abstract action; the checks
  report whether each was seen taking place.
- Output directory: {package}

## Methodology

{self._skill_instruction()}

## Required outputs

- `{package}/Abstract.lean`
- `{package}/Refinement.lean`, and `{package}/Refinement/<Check>.lean` for each declared check
- `{package}/inference.json`
- `{package}/abstraction.md`
- `{package}/abstraction-handoff.md` (modeling motivation, design, and projection)
- `{package}/abstraction-contracts.json` (schema 1, components array)

For every component boundary record name, motivation, hidden_internals,
environment_assumptions, guarantees, phase_boundaries, guarantee_representations,
concrete_support and refinement_lessons. Except name/motivation, these are arrays
of explanatory strings. Explain how guarantees move from messages/flags to
completed effects; do not assume notification bits persist. No extra safety
property is required. Keep full rationale in the handoff Markdown.
If abstraction-feedback.json is present, read its current request, explain the
chosen repair. Edit the existing model, projection and observation paths
where the repair requires it; preserve the useful parts. The archived attempt
records what failed.

## Checks and evidence

`Refinement.lean` holds the shared state map, action map and Config. Declare
one check file per mode under `refinement.checks`: small bfs, walk and
abstract-only safety search. Choose each finite instance and depth in its Lean
file. The shared declaration may be a refinement_relation or refinement_map.

On every submission, including revisions, the driver checks elaboration and,
when review is enabled, runs the basic checks in parallel: bfs at most 10 min, walk 20 min,
abstract-only safety 10 min. These limits include compilation. The bfs gets the
machine's search workers less one for each other check (the report says how
many), about what your own runs get; the walk and the abstract-only search one
each.
The report says which critical actions the walks saw taking place (a step
observed as the abstract action the map names, with the abstract state
changed). For one they did not reach, write `{package}/observation-paths.json`:
an execution that reaches it, each step with its action and parameter values;
the bfs replays it before searching. Every result, including violations,
timeouts and critical actions not seen, goes to the judge, which
weighs it: no search result accepts or rejects the abstraction mechanically,
the verdict bfs's included. Only elaboration blocks mechanically. A search
that finishes is stronger evidence than one its time limit cut off, so choose
instances (and depths, if needed) the bfs can finish.

The concrete model may have a pick Veil cannot enumerate (`let x :| p` over an
infinite type such as `Nat`), or an assumption or clause Lean cannot decide by
itself; a check that executes it then fails with "could not extract executable
choices" or a `Decidable` instance it cannot synthesize. Write your own
executable setup for it (`concrete.exec_setup` in `inference.json`; the
`veil-refinement-check` skill says how): candidate lists and `Decidable`
instances, each with its proof.

If the concrete model has a field over a type with no finite enumeration (such
as `Int`) and no finite counterpart is declared, the explicit checks run
windowed on an instance of the concrete model itself (the `veil-abstraction`
skill says how to write that instance and widen the window): a bfs is
exhaustive within the window only, and its result reports the window, the
steps it disabled and which clauses it evaluated approximately.

Optionally write `abstraction-checks.json` (schema 1): `checks` maps each mode
to an object with `check` (a declared check name), `minutes` (may lower the
fixed limit). Add `reason` explaining the
instances and bounds. Missing or invalid options use the manifest defaults
and are reported. A missing mode is reported, never silently counted as run.
No criterion turn or reachability survey precedes your submission.

Before submitting, run only `diagnose_refinement` and one
`check(check="bfs", scratch=true)` on the small instance (the skill's example,
sections 1 and 2); other checks only for a specific question.
Author-started refinement checks, including walks, auto and probes, have a
ten-minute ceiling. Do not run the walk or every declared check before
finishing: the driver runs the basic check after your turn. Do not poll a
running check with repeated short continue_check calls: wait once with a
large review_after, or for its notification.
Read `evidence_summary` for current evidence and its `theory_symbols` warning;
justify symbols unconstrained by assumptions in `abstraction-handoff.md`.
Never add an assumption merely to make a proof succeed.

After you finish, an independent judge reviews the abstraction and may send
findings back to you in this conversation.
"""
        return self._complete_prompt(ws, name, prompt)

    # ── review ──────────────────────────────────────────────────────────────

    def review_path(self, package: Path) -> Path:
        return package / "abstraction-review.json"

    def review_log_path(self, package: Path) -> Path:
        return package / "abstraction-review-log.jsonl"

    def judge_files(self, work_dir: Path) -> TurnFiles:
        return TurnFiles(log=work_dir / "abstraction-judge.log", prompt=work_dir / ".abstraction-judge-prompt.md")

    def judge_prompt(self, package: Path, name: str) -> str:
        review = package / "review"
        manifest = package / "inference.json"
        return f"""# Veil Abstraction Review: {name}

You are an independent judge. Another agent derived an abstract Veil model,
a projection and an action map from a concrete model, for invariant inference
by abstraction. Decide whether this abstraction is a good basis for the later
stages, and if not, say precisely what must change. You did not write it, and
you must not edit it: the author owns every artifact in the package. Write
only `{self.review_path(package).name}` and files under `{review}/`. The
concrete model (`{self.model_file(package)}`), the files it runs with and their sections of
`inference.json` are read-only for every agent: the driver restores any change
and rejects the stage. If you believe the concrete model is genuinely wrong,
say so in your summary, with evidence, for a human to resolve.

Read the entrypoint `{archive_reference(self.judge_skill)}` once and follow it.
{READ_WHOLE}
Repository-relative references resolve under `{repository_root()}`.
Decide severity when first raising a finding. A reachable unfaithful step is
blocking immediately. Escalate an earlier advisory only with new evidence,
identifying the new trace, changed code or newly demonstrated reasoning error;
"missed before" alone is not evidence. The review file is the record.

## The package

- Concrete model (the input): {package / self.model_file(package)}
- Abstract model: {package}/Abstract.lean
- State map and action map: {package}/Refinement.lean
- The checks, each in its own file (`Refinement/<Check>.lean`): `refinement.checks` in {manifest}
- The author's rationale: {package}/abstraction.md, {package}/abstraction-handoff.md,
  {package}/abstraction-contracts.json
- Critical actions: {package}/critical-actions.json; the author's paths to
  those the walks did not reach, if any: {package}/observation-paths.json
- From round 2 on, the author's answers: {package}/abstraction-response.md

## Evidence: the checker's ledger

The driver runs the bounded basic check after every author submission and
records each search separately. Read `evidence_summary`, `runs`, and
`inspect_run` (Claude Code: `mcp__veil_checker__<tool>`); cite current run ids.
A stale record, or one whose `evidence` is false, is not current evidence. The submission report below includes
fallbacks, missing modes, the critical actions the checks did not see taking
place, and a lexical concrete-versus-abstract size comparison.
Read the models, handoff and coverage alongside it. Size is information, not
a numeric acceptance target.

When the package declares `concrete.finite`, BFS, walks and critical-action
observations are evidence about that finite version. Use the reported model
file to identify what each check covered.

No search result decides your review, and none gates the pipeline after it:
the refinement verdict check (the verdict bfs, which replays the paths) is
evidence like the walk, and nothing but your review stands between a verdict
record that does not hold and invariant inference on this abstraction. For
every search, distinguish a confirmed violation from a timeout or missing
coverage. A search of the concrete model that ran after an executable setup
with a partial candidate list (the author's `concrete.exec_setup`) covers
those candidates' steps only: read what it lists before taking "explored all
reachable states" at its word. Decide which issues block later stages
and explain why. A confirmed counterexample needs resolution; acceptance
cannot turn it into a proof. Abstract safety and mapped invariants are proved
in later stages; transfer re-proves the concrete invariant and target safety.
No finite search establishes those proofs.

You run no checks yourself. Request only experiments that resolve a named
uncertainty, each at most 10 min and within the round's experiment budget.
An abstract-only search or a walk need not close. There is no mandatory criterion,
criterion probe, or reachability review turn.

## Your verdict

Write `{self.review_path(package)}`:

```json
{{
  "schema": {REVIEW_SCHEMA},
  "round": 1,
  "verdict": "accept | revise",
  "summary": "two or three sentences",
  "findings": [
    {{"id": "F1", "severity": "blocking | advisory", "criterion": "which skill criterion",
      "evidence": "the run ids and files you read, and what they showed",
      "request": "the specific change, or the specific question the author must answer"}}
  ],
  "experiments": [
    {{"id": "E1", "check": "walk", "mode": "walk", "minutes": 10, "seed": 7,
      "needs_model_change": false, "blocking": true,
      "request": "what to run", "why": "the finding or criterion it decides"}}
  ]
}}
```

An experiment's `check` names a check declared under `refinement.checks`, and
`mode` is that check's mode. It may set `minutes` and `seed` (walk), `depth`
(bmc) or `classify_depth` (transfer); a record fulfils it when it ran with at
least these, and the same seed if you give one. With `"needs_model_change":
true`, `check` is the check the author must declare (say a walk on
another instance, where none is declared) and `request` says what it must
hold. Ids are unique across findings and experiments.

`revise` needs at least one blocking finding or blocking experiment; `accept`
carries neither, though it may carry advisory findings. A finding of an earlier
round that the revision resolved may stay on the record, with its severity, as
`"resolved": true`: it blocks nothing. An experiment is
blocking when you cannot decide without its result. Keep blocking findings to
problems that would make a later stage fail or prove the wrong thing;
everything else is advisory. Reviews do not carry a `criterion` object.
"""

    def judge_follow_up(
        self, package: Path, round_: int, *, revised: bool, experiments: list[ExperimentStatus]
    ) -> str:
        if revised:
            head = f"""The author has revised the abstraction in response to your round {round_ - 1}
review, and answered each finding in {package}/abstraction-response.md (section
"Round {round_ - 1}")."""
        else:
            head = f"""The author was not asked to change anything after your round {round_ - 1}
review: it had no blocking finding, and the driver ran the experiments you asked for."""
        if experiments:
            head += f"""

Your round {round_ - 1} experiments, as the ledger has them (fulfilled: a current,
verified record finished after your review, with the parameters you asked for;
attempted: records since then, but none qualifies; open: none):

""" + "\n".join(status.line() for status in experiments)
        return f"""{head}

Read the records the changes affect with evidence_summary, runs and
inspect_run; do not run checks. For every earlier finding decide: resolved,
still open, or the author's argument is convincing (then drop it, and say so in
the summary). Look for problems the revision introduced, and ask for a new
experiment where evidence is still missing. Then write
{self.review_path(package)} again, with "round": {round_}. Do not edit the
author's artifacts. Escalate severity only with new evidence, identified in the
finding; "missed before" alone is insufficient."""

    def author_follow_up(self, package: Path, review: Review, ran: list[ExperimentStatus]) -> str:
        ran_ids = {status.experiment.id for status in ran if status.runs}
        sections = []
        if ran_ids:
            sections.append(
                "The driver ran these experiments for the judge; `inspect_run` shows their records:\n\n"
                + "\n".join(status.line() for status in ran if status.runs)
            )
        changes = [e for e in review.experiments if e.needs_model_change]
        if changes:
            sections.append(
                "The judge asks for these experiments, which need a change only you can make. Declare each "
                "check under `refinement.checks` (in its own `Refinement/<Check>.lean`) and run it through "
                "`veil_checker` `check` with `check=NAME`:\n\n"
                + "\n".join(f"- {e.describe()}: {e.request}" for e in changes)
            )
        unrun = [e for e in review.experiments if not e.needs_model_change and e.id not in ran_ids]
        if unrun:
            sections.append(
                "The driver could not run these experiments; run them through `veil_checker` `check` with "
                "`check=NAME`:\n\n" + "\n".join(f"- {e.describe()}: {e.request}" for e in unrun)
            )
        experiments = "".join(f"\n\n{section}" for section in sections)
        return f"""An independent judge has reviewed your abstraction (round {review.round}) and
asks for changes: {self.review_path(package)}. Its summary: {review.summary}{experiments}

For each blocking finding, either change the abstract model, projection, action
map or observation paths to address it, or, if you are convinced the judge is
wrong, argue it with evidence (a check's run id, a trace, a precise reading of
the model). Address advisory findings only when they need a small edit and at
most one check within the default budget. Otherwise explain the remaining
limitation; do not raise budgets or start extra shell checks for an advisory.
Do not weaken a check or remove a critical action to get past a finding.

Then append a section "## Round {review.round}" to {package}/abstraction-response.md
with one entry per finding and experiment id: resolved (what you changed, and
the run ids that show it) or disputed (why). Keep every required output
consistent with your changes and update the rationale documents. Before
finishing, update the basic-check proposal and make sure the models elaborate.
The driver re-runs the basic check after this submission; extra author checks
are needed only to resolve a specific question.

Do not edit or delete the review file."""


    def models_problem(self, ledger: RecordClient, package: Path, seconds: float) -> str | None:
        return diagnosed(ledger, package, "diagnose_refinement", {}, seconds)

    def models_follow_up(self, package: Path, problem: str) -> str:
        return (f"The submitted models in {package} do not elaborate:\n{problem}\n\n"
                "Fix the elaboration errors in the existing models and submit again. "
                "Keep the model design, handoff and observation paths consistent with the repair.")

    @staticmethod
    def _submission_error_path(package: Path) -> Path:
        from ..state import package_key, state_dir

        return state_dir() / "abstraction-submissions" / package_key(package) / "error.json"

    @staticmethod
    def _submission_stamp(package: Path) -> dict[str, str | None]:
        try:
            return abstraction_fingerprint(package)
        except (OSError, ValueError):
            # A malformed/missing referenced source may itself explain why
            # the RPC failed; recording that failure must still work.
            import hashlib

            try:
                value = safe_io.read_bytes(package, package / "inference.json")
            except OSError:
                value = b""
            return {"inference.json": hashlib.sha256(value).hexdigest()}

    def submit(self, ledger: RecordClient, package: Path, *, run_basic: bool = True) -> str | None:
        """Elaboration blocks; bounded search results are evidence for the judge.
        What it returns is why the models do not elaborate. A check the run's
        deadline left no time for, or cut short, is `SubmissionOutOfTime`."""
        from .. import run_budget
        from ..state import private_directory

        def out_of_time() -> bool:
            left = run_budget.left()
            return left is not None and left < 1

        if out_of_time():
            raise SubmissionOutOfTime
        left = run_budget.left()
        seconds = min(DEFAULT_COMPILE_MINUTES * 60, left) if left is not None else DEFAULT_COMPILE_MINUTES * 60
        problem = self.models_problem(ledger, package, seconds)
        if problem is not None:
            if out_of_time():
                raise SubmissionOutOfTime
            return problem
        error_path = self._submission_error_path(package)
        error_path.unlink(missing_ok=True)
        if not run_basic:
            return None
        left = run_budget.left()
        if left is not None and left < 1:
            return None
        try:
            ledger.client.call(package, "driver", "abstraction_basic_check", {},
                               timeout=min(BASIC_SECONDS + 180, left) if left is not None else BASIC_SECONDS + 180)
        except Exception as exc:
            private_directory(error_path.parent)
            error_path.write_text(json.dumps({"error": str(exc), "inputs": self._submission_stamp(package),
                                              "at": time.time()}))
            print(f"Basic submission checks unavailable: {exc}", flush=True)
        return None

    def review_evidence(self, ledger: RecordClient, package: Path) -> str:
        current, unavailable = None, None
        try:
            rows = ledger.records(package, kind=BASIC_CHECK_KIND)
            current = next((row for row in rows if row.get("currency") == "current" and row.get("evidence")), None)
        except Exception as exc:
            unavailable = exc
        try:
            failure = json.loads(self._submission_error_path(package).read_text())
            # A current record made after the failed call is this submission's: the service finished the check.
            finished = current.get("finished_at") if current is not None else None
            later = isinstance(finished, (int, float)) and finished > failure.get("at", math.inf)
            if failure.get("inputs") == self._submission_stamp(package) and not later:
                return f"\n\nThe latest driver basic check could not complete: {failure['error']}. " \
                       "This is missing evidence; earlier records do not fulfil this submission.\n"
        except (OSError, ValueError, TypeError):
            pass
        if current is not None:
            return render_basic_check({**current.get("report", {}), "run_id": current.get("run_id")})
        if unavailable is not None:
            return f"\n\nDriver basic check unavailable: {unavailable}. Inspect the current ledger.\n"
        return "\n\nNo current driver basic-check record. This is missing evidence; decide whether to request an experiment.\n"
