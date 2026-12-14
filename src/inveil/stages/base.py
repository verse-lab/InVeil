"""What every stage shares: the gates, the continuation, the record helpers, and `Stage`."""

from __future__ import annotations

import json
import math
import os
import re
from collections.abc import Callable
from pathlib import Path
from typing import Any, TypeGuard

from .. import problem as problem_record
from .. import safe_io
from ..abstract_child import revision_package
from ..abstraction_feedback import revision_requested, validate_contracts
from ..agents import TurnFiles
from ..historical_inference import archive_reference
from ..inductive import INVARIANT_MARKER
from ..inference import load_inference_manifest
from ..layers import RESULT_LAYERS
from ..lean import CHECK_MARKER, VeilRunnerError, repository_root
from ..lean_policy import code_markers
from ..ledger import NO_VERDICT
from ..manifest import ManifestError
from ..observation_paths import load_critical_actions, load_observation_paths
from ..proof_workspace import problem_scope
from ..refinement_budget import (
    DEFAULT_CHECK_MINUTES,
    DEFAULT_INVARIANT_MINUTES,
    GATE_RUN_SECONDS,
    LEAN_RUN_SECONDS,
)
from ..review import RecordClient, Review, completed, holds
from ..setup import RULES_FILE, SKILLS, skill_path
from ..smt_cache import RLIMIT_REPLAY_FACTOR
from ..vc_options import selection_off
from ..workspace import Workspace
from .guidance import GUIDANCE_FILE, _warn_legacy_guidance, read_guidance, stage_guidance_file

#: The invariant layers behind each gate, whose certificates its check takes (`Stage._ledger_gate`).
GATE_LAYERS = {result: (layer,) for result, layer in RESULT_LAYERS.items()}


#: Default time limit, in minutes, when a gate finds no current, protected record
#: (a daemon cannot verify an earlier process's records) and the driver runs the
#: check itself.
RECHECK_MINUTES = 30.0


#: The minute settings a stage reads from `Workspace.opts` (`opt_minutes`),
#: with their defaults: an agent's check limit and the driver's recheck limit.
MINUTE_OPTS = {"check_minutes": DEFAULT_CHECK_MINUTES, "invariant_minutes": DEFAULT_INVARIANT_MINUTES,
               "recheck_minutes": RECHECK_MINUTES}


#: Appended to a prerequisite line that read a result file instead of a record
#: (``--check``, ``--dry-run``): an agent could have written that file.
UNVERIFIED = "(unverified: no checker service; read from the package's files)"


# The problem every conclusion of the pipeline is about (`inveil.problem`):
# the checker's record of it is the problem, and the package's copy is
# read-only for every agent (`Stage.record_problem`, `Stage.problem_diverged`).
#: Why a protected input is read-only, said wherever the driver puts one back.
READ_ONLY = ("read-only for every agent: an agent that believes the concrete model is wrong must not edit it, "
             "and raises a model concern (`raise_model_concern`) with its evidence instead")


#: Every author stage's prompt: what to do when the agent believes the model violates its property.
MODEL_CONCERN_NOTE = """
If a safety clause or a declared temporal goal fails on the concrete model,
call `raise_model_concern` with your reasons and, if you can, a trace on a
finite instance. The call waits for the outcome. A trace that certifies on the
concrete model disproves the target. End your turn when it does. Otherwise an
independent judge reviews the concern. If the judge finds your concrete trace
credible and confirms a reproducible tooling blocker that prevents replay, the
checker can record a disproof with the judge's review. End your turn when
`raise_model_concern` returns `disproved`.

If replay is blocked, give the exact failing tool call and diagnostic in
`reasons` and explain why the tool cannot replay the trace. Submit a complete
counterexample. Give the concrete instance and explain why its theory satisfies
the model's assumptions. Show how `init` produces the first state. For each
step, give the pre-state, action and all its parameters (including picks), and
post-state. Explain how the pre-state and parameters satisfy the guard, how the
action produces the post-state, and how the step respects the model's
assumptions and state constraints. For a safety clause, show its value in
the final state. For a temporal goal, submit a lasso through the closing step,
explain fairness on the loop and evaluate the failed goal on the infinite run.
If the walkthrough is long, write it to a file and give its path in `reasons`.

Supply any executable instances you can through `choices` or your executable
setup. If your `choices` or executable setup causes the replay failure, fix it
and retry.
For other plausible concerns, follow the judge's pointers and continue working.
`run_model` (bfs or walk on an instance you choose, or bmc) and
`certify_trace` find and check traces. {trace_tools}
"""


def opt_minutes(ws: Workspace, key: str) -> float:
    """One of the `MINUTE_OPTS` the driver passed in ``ws.opts``, or its default."""

    return float(ws.opts.get(key, MINUTE_OPTS[key]))


def anchored(package: Path) -> tuple[Path, Path]:
    """``(root, package)`` for `safe_io`: the target directory a package sits
    in (``<target>/.inveil/inference``), its symlinks resolved, and the
    package below it.

    The agent works in the target directory and may plant a symlink anywhere
    under it, so the driver reads and writes there without following one; it
    cannot replace the directory itself.
    """

    root = Path(os.path.realpath(package.parent.parent))
    return root, root / package.parent.name / package.name


def recorded_result(package: Path, record: dict[str, Any]) -> dict[str, Any]:
    """The full result of a checker record of ``package``: its job's
    ``result.json`` in the evidence store (`inveil.ledger.EvidenceStore`),
    read without following a symlink and checked against the record's
    ``result_sha``. The package's copy is for display: an agent can write it."""

    from ..ledger import digest, stored_result

    run_id = record.get("run_id")
    if not isinstance(run_id, str) or not re.fullmatch(r"[a-f0-9]{32}", run_id):
        raise ValueError(f"invalid run id {run_id!r}")
    data = stored_result(anchored(package)[1], run_id)
    if digest(data) != record.get("result_sha"):
        raise ValueError(f"the result of run {run_id} does not match its record")
    result = json.loads(data)
    if not isinstance(result, dict):
        raise ValueError(f"the result of run {run_id} is not a JSON object")
    return result


def open_obligations(result: object) -> list[str]:
    """``ACTION/CLAUSE (status)`` for each obligation of a checker result that
    is not proven, wherever the result nests its layers' obligations."""

    found: list[str] = []
    if isinstance(result, dict):
        for key, value in result.items():
            if key == "obligations" and isinstance(value, list):
                found += [f"{item.get('group')}/{item.get('clause')} ({item.get('status')})" for item in value
                          if isinstance(item, dict) and item.get("status") not in (None, "proven")]
            elif isinstance(value, (dict, list)):
                found += open_obligations(value)
    elif isinstance(result, list):
        for value in result:
            found += open_obligations(value)
    return found


#: What the evaluation counts: said in the prompts of the stages that close goals, their
#: continuations and their skills, so that no agent spends run time on a final report.
EVALUATION_RULE = ("The evaluation counts only whether the final invariant is correct and how many goals are "
                   "proven. Write no final report or summary during the run, and never stop early to write "
                   "one; keep only a short working log (one or two lines per iteration: the failing "
                   "obligation, the clause you changed).")
#: How the final check replays a goal proven by SMT (`smt_cache.replay_rungs`, `RLIMIT_REPLAY_FACTOR`).
REPLAY_RULE = (f"The final check replays a goal proven by SMT from its certificate entry at {RLIMIT_REPLAY_FACTOR:g} "
               "times the resource limit it was proven under, so a proof near the limit needs no second proof "
               "or consolidation: spend the time on goals still open. A goal without an entry gets no such "
               "margin; it is tried at the normal limits.")
#: Both, as a prompt section.
RUN_EVALUATION_NOTE = f"""
## What counts

{EVALUATION_RULE}

{REPLAY_RULE}
"""


def continuation_text(what: str, package: Path, record: dict[str, Any] | None, *, left: str,
                      ahead: list[str], certificate: str | None = None) -> str:
    """The message that continues an author's session while the run has time
    and the stage's final check, ``what``, does not hold
    (`Stage.continuation_prompt`): the newest record's result, how many
    obligations it left open, what the layer's ``certificate`` lacks (its
    coverage, or the entries that did not prove their goals again, `Stage.stage_end`),
    the time ``left`` in the run and the stages ``ahead``; then that the author
    keeps working, by the next concrete step, until the driver stops its turn,
    with what the evaluation counts (`EVALUATION_RULE`, `REPLAY_RULE`)."""

    if record is None:
        evidence = f"No current, recorded {what} exists yet."
    else:
        try:
            count = len(open_obligations(recorded_result(package, record)))
        except (OSError, ValueError):
            count = 0
        state = record.get("state")
        status = (record.get("outcome") or {}).get("status")
        evidence = (f"The newest {what} (run {record.get('run_id')}) " + (
                        f"did not finish: {status}; it decided nothing" if status in NO_VERDICT else
                        f"ended {state}, {status}, and does not hold")
                    + (f", with {count} open obligation(s) (`inspect_run` lists them)." if count else "."))
        found = input_errors(record)
        if found:
            evidence += ("\n\nIt ended on an error in your clauses or attached proofs; fix it and check "
                         "again:\n" + "\n".join(f"- {error}" for error in found))
    if certificate:
        evidence += "\n\n" + certificate
    later = ", ".join(ahead) if ahead else "none"
    return f"""{evidence}

Time left in this run: {left}. Stages still ahead after this one: {later}.

Continue with the goals still open, as your skill describes. Running short
of time is not a reason to stop: keep working until the driver stops your
turn. Don't estimate whether you can finish; take the next concrete step, for
example add and check a clause you drafted but have not verified, write a hand
proof, or run a check. {EVALUATION_RULE} {REPLAY_RULE} If a reproducible
defect in InVeil, Veil or the checker is what blocks you, report it with the
checker tool `report_tool_problem` instead: that ends the run."""


def sketch_recommendation() -> str:
    return (
        "Sketching is highly recommended. Invariants are often subtler than they look. "
        "Use sketches to settle the whole safety argument before you spend hand proofs on it, "
        "especially before writing an interactive proof: cover every safety property, sketch the riskiest part "
        "first, and keep the sketch up to date as the argument changes. "
        f"Read Writing one and Recommended patterns in `{skill_path('veil-sketch')}` now, before your first check. "
        "Decide whether to sketch and choose the form that best answers your question. "
        "Record whether you sketched and why. In your log, explain why you chose that form for each sketch."
    )


RECONSIDER_SKETCH = (
    "Before writing a hand proof for a goal, name the sketch result that validates the argument for it; "
    "if there is none, go back to the sketch first. Also go back to the sketch when a counterexample, "
    "disproof or model concern shows that an invariant clause, guarantee or rely is wrong (fix the argument "
    "on the sketch first), or when the same group of goals stays open across several model checks. "
    "Whenever the argument gets stuck, work it out on the sketch first, then return to the model. "
    "Record what you did and why in your log."
)


#: The goals a continuation names at most, per list.
SHOWN_GOALS = 30


#: The least run time, in seconds, the driver starts a stage end's check of the layer with.
MIN_REPLAY_SECONDS = 60


def _replay_seconds(otherwise: int) -> int:
    """How long a gate's check of a layer whose certificate is complete may run
    (`Stage._ledger_gate`): as long as a stage's end gives it (`turns`): the limit of a Lean run that
    reuses nothing (`GATE_RUN_SECONDS`: a gate's check proves every entry again), and no
    more than the run has left. ``otherwise``, the gate's own limit per check, when the run's time
    is up: the gate still decides."""

    from .. import run_budget

    rest = run_budget.left()
    if rest is None:
        return GATE_RUN_SECONDS
    return int(min(GATE_RUN_SECONDS, rest)) if rest >= MIN_REPLAY_SECONDS else otherwise


def _named(items: list[str]) -> str:
    shown = ", ".join(items[:SHOWN_GOALS])
    return shown + (f", and {len(items) - SHOWN_GOALS} more" if len(items) > SHOWN_GOALS else "")


#: How an agent reads its skill: a shell command's output is cut off, and the agent then reads the file again.
READ_WHOLE = ("Read it with your file-reading tool, not a shell command such as `cat`: "
              "shell output is cut off at about 30,000 characters.")


def coverage_text(coverage: dict[str, Any]) -> str:
    """The layer's certificate coverage, as the `certificate` tool gives it,
    for a continuation: how many goals have an entry, the uncovered ones,
    those an edit invalidated, with the premises whose text changed, and those
    whose premises were moved into another order."""

    if not coverage.get("check"):
        return str(coverage.get("message") or "No invariant check has run on the current model and clauses.")
    found = coverage.get("actions")
    actions: dict[str, dict[str, Any]] = found if isinstance(found, dict) else {}
    uncovered = [f"{action}/{clause}" for action, entry in actions.items() for clause in entry.get("uncovered") or []]
    lost = [f"{action}/{item.get('clause')} (changed: {', '.join(item.get('changed_premises') or [])})"
            for action, entry in actions.items() for item in entry.get("invalidated") or []
            if item.get("changed_premises")]
    moved = [f"{action}/{item.get('clause')} (moved: {', '.join(item['moved_premises'])})"
             for action, entry in actions.items() for item in entry.get("invalidated") or []
             if item.get("moved_premises")]
    failed = [f"{action}/{item.get('clause')} ({item.get('reason')}, run {item.get('run')})"
              for action, entry in actions.items() for item in entry.get("entry_failed") or []]
    text = f"Coverage: {coverage.get('covered')} of {coverage.get('goals')} goals have entries"
    text += f"; uncovered: {_named(uncovered)}." if uncovered else "."
    if lost:
        text += f" Entries an edit of their premises invalidated: {_named(lost)}."
    if failed:
        method = "an incremental check or a hand proof" if selection_off() else "`check_premises`, or a hand proof"
        text += f" Goals whose entry did not prove them again, to prove anew ({method}): {_named(failed)}."
    if moved:
        text += (f" Entries whose premises were moved into another order, which is another query now: "
                 f"{_named(moved)}. The layer's full check (`check`, mode full) attempts them again.")
    return text


def replay_failures(result: dict[str, Any]) -> list[str]:
    """The goals of a layer's check whose certificate entry did not prove them
    again (`smt_cache.certify`): each with its status, the reason, and the
    entry. A goal without an entry that the check left open is not one."""

    found = []
    for item in result.get("obligations") or []:
        if not isinstance(item, dict) or item.get("status") == "proven" or not isinstance(item.get("entry"), dict):
            continue
        entry: dict[str, Any] = item["entry"]
        premises = entry.get("premises")
        named = ("all clauses" if premises == "all_clauses" else "no clause" if premises in ("none", [])
                 else f"{len(premises)} clauses" if isinstance(premises, list) and len(premises) > 12
                 else ", ".join(premises) if isinstance(premises, list) else str(premises))
        reason = item.get("reason")
        if reason == "replay_timing_failure":
            reason = "replay timing failure of an entry the check accepted"
        found.append(f"{item.get('group')}/{item.get('clause')} ({item.get('status')}"
                     + (f": {reason}" if reason else "")
                     + (f"; entry: {entry.get('method')} from {named}, job {entry.get('job_id')}" if entry else "")
                     + ")")
    return found


def whole_check(check: object) -> TypeGuard[dict[str, Any]]:
    """Whether a record's ``check`` ran the whole check, as a gate takes it:
    the layer's full check (`smt_cache.certify`: a goal with a certificate
    entry proven with it alone, any other on the premise ladder); one action's invariant check is a
    diagnostic, never the full induction, an incremental one (`smt_cache`)
    reused earlier results for goals it did not run, and one of picked
    premises (`check_premises`) ran only its goals, each from some of the
    clauses, and one of a proof (`check_proof`) only that proof."""

    return (isinstance(check, dict) and not check.get("action")
            and check.get("mode") not in ("incremental", "premises", "proof"))


def reused_nothing(check: dict[str, Any]) -> bool:
    """Whether a whole check's record may stand as a verdict of record: an
    invariant check must have proven every certificate entry again, taking
    none as proven from a record (``reused`` 0, `checker_server.record_check`;
    a record that does not say so is taken as having reused some). Any other
    check: True."""

    return check.get("kind") != "invariants" or check.get("reused") == 0


def latest_record(ledger: RecordClient, package: Path, query: dict[str, str],
                  expect: dict[str, Any]) -> dict[str, Any] | None:
    """The newest current, protected, completed record of ``package`` that
    ``query`` selects in the ledger and whose ``check`` says ``expect``, of
    a whole check (`whole_check`) that reused nothing (`reused_nothing`)."""

    for record in ledger.records(package, **query, state="completed"):
        check = record.get("check")
        if (completed(record) and whole_check(check) and reused_nothing(check)
                and all(check.get(key) == value for key, value in expect.items())):
            return record
    return None


def search_seconds(check: dict[str, Any]) -> float | None:
    """How long a check's search may run, as the checker service bounds it
    (`CheckerService._check`): its ``max_seconds``, and an invariant check's
    Lean run limit ``timeout``. None when ``check`` states neither."""

    def number(value: object) -> float | None:
        return float(value) if isinstance(value, (int, float)) and not isinstance(value, bool) else None

    timeout, maximum = number(check.get("timeout")), number(check.get("max_seconds"))
    bounds = [maximum] if maximum is not None else []
    if check.get("kind") == "invariants" and timeout is not None:
        bounds.append(timeout)
    return min(bounds) if bounds else None


def input_errors(record: dict[str, Any] | None) -> list[str]:
    """The errors of an invariant check's record that the agent's clauses or attached proofs
    caused (`ledger.outcome`'s ``input_errors``): a policy refusal, a Lean error in them, the
    axiom audit's refusal. Empty for any other end, an error of Lean or the checker included."""

    outcome = (record or {}).get("outcome")
    found = outcome.get("input_errors") if isinstance(outcome, dict) else None
    return [str(error) for error in found] if isinstance(found, list) else []


def failed_record(ledger: RecordClient, package: Path, query: dict[str, str], expect: dict[str, Any],
                  limits: dict[str, Any]) -> dict[str, Any] | None:
    """The newest current, protected record of ``package`` that ``query``
    selects and whose ``check`` says ``expect``, when its run ended in an
    error that is the check's own verdict (obligations it left undischarged,
    `checker_server.recorded_outcome`), or was stopped by a time limit no
    shorter than the one ``limits`` gives (`search_seconds`): run again on the
    same inputs, the check would end the same way. None otherwise (an error of
    the checker's process, Lean or the service may not recur), and when the
    newest record is another."""

    for record in ledger.records(package, **query):
        check = record.get("check")
        if not whole_check(check) or any(check.get(key) != value for key, value in expect.items()):
            continue
        outcome = record.get("outcome")
        if record.get("state") == "error":
            left = outcome.get("undischarged") if isinstance(outcome, dict) else None
            return record if type(left) is int and left > 0 else None
        if record.get("state") == "timeout" or (record.get("state") == "completed" and isinstance(outcome, dict)
                                                and outcome.get("status") in NO_VERDICT):
            ran, given = search_seconds(check), search_seconds(limits)
            if ran is not None and given is not None and ran >= given:
                return record
        return None
    return None


def check_answers(review: Review, questions: list[str]) -> None:
    """Raise ValueError unless ``review`` answers each of ``questions`` (ids)
    once in ``answers``: ``accept`` with a reason, or ``change`` with a reason
    and the id of a blocking finding of the review that asks for the change."""

    answers = review.raw.get("answers", [])
    if not isinstance(answers, list) or not all(isinstance(a, dict) for a in answers):
        raise ValueError("answers must be a list of objects")
    blocking = {finding.id for finding in review.findings if finding.severity == "blocking"}
    seen: dict[str, dict] = {}
    for answer in answers:
        question = answer.get("question")
        if question not in questions:
            raise ValueError(f"answers: {question!r} is no question of the draft record ({', '.join(questions)})")
        if question in seen:
            raise ValueError(f"answers: {question} is answered twice")
        seen[question] = answer
        if answer.get("answer") not in ("accept", "change"):
            raise ValueError(f"answers: {question}: answer must be accept or change")
        if not isinstance(answer.get("reason"), str) or not answer["reason"].strip():
            raise ValueError(f"answers: {question}: give the reason")
        if answer["answer"] == "change" and answer.get("finding") not in blocking:
            raise ValueError(f"answers: {question}: a change names the blocking finding that asks for it")
    missing = [question for question in questions if question not in seen]
    if missing:
        raise ValueError(f"answers: no answer to {', '.join(missing)}")


class Stage:
    """One agent stage: its prompt, its prerequisites and its deliverables."""

    command = ""
    title = ""
    #: Shown by ``inveil <command> --help``.
    description = ""
    skill = ""
    log_stem = ""
    #: The stage whose prerequisite check must accept this stage's output.
    next_stage: str | None = None
    #: Whether the stage takes ``--revise``.
    accepts_revise = False
    #: Whether the stage takes ``--recheck``: its own check run again on its output, with no agent turn.
    accepts_recheck = False
    #: Files this stage's predecessor must have left behind.
    requires: tuple[str, ...] = ()
    #: Files this stage is responsible for producing.
    produces: tuple[str, ...] = ()
    #: Whether its agent runs in the OS sandbox unless ``--no-sandbox``.
    sandboxed = True
    #: Whether its agent may ask for the abstraction to be revised.
    revisable = True

    def build_prompt(self, ws: Workspace, name: str) -> str:
        raise NotImplementedError

    def before_fresh_turn(self, ws: Workspace, name: str) -> None:
        """Called before a fresh (not resumed) agent turn."""

    def after_accepted(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> None:
        """Called after a turn whose output the stage accepts (`accepts`)."""

    @property
    def acceptor(self) -> str | None:
        """What must accept this stage's output, as the driver reports it;
        None when nothing checks it."""

        return f"`{self.next_stage}`" if self.next_stage else None

    def acceptor_for(self, ws: Workspace, name: str) -> str | None:
        """The acceptance check for this target."""
        return self.acceptor

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        """Whether the output an agent left for ``name`` is complete: by
        default, whether the next stage's prerequisite check accepts it
        (`acceptance`)."""

        gate = self.acceptance()
        if gate is None:
            return True
        if self.revisable and _revision_pending(self.package_dir(ws, name)):
            # The controller revises the abstraction next, whatever the next stage's check would say.
            print(f"  {name:<20}abstraction revision requested; gate skipped")
            return False
        return gate.check(ws, [name], ledger)

    def acceptance(self) -> Stage | None:
        """The prerequisite check that accepts this stage's output: by
        default the next stage's; None when nothing checks it."""

        from .registry import STAGES

        return STAGES.get(self.next_stage) if self.next_stage is not None else None

    def package_dir(self, ws: Workspace, name: str) -> Path:
        return ws.work_dir(name) / "inference"

    def turn_files(self, ws: Workspace, name: str) -> TurnFiles:
        wd = ws.work_dir(name)
        return TurnFiles(log=wd / f"{self.log_stem}.log", prompt=wd / f".{self.log_stem}-prompt.md")

    # ── model concerns, each certified or reviewed by a judge ───────────────

    def concern_judge_files(self, work_dir: Path) -> TurnFiles:
        return TurnFiles(log=work_dir / f"{self.log_stem}-concern-judge.log",
                         prompt=work_dir / f".{self.log_stem}-concern-judge-prompt.md")

    def concern_verdict_path(self, package: Path) -> Path:
        return package / "model-concern-verdict.json"

    def concern_judge_prompt(self, package: Path, name: str, concern: dict[str, Any],
                             certification: dict[str, Any] | None) -> str:
        """The judge's assignment for ``concern``, a model concern of this
        stage's agent that no certified trace settled, with what the
        certifier said of its trace (``certification``, None without one)."""

        if certification is None:
            traced = "The agent gave no trace."
        else:
            traced = (f"The agent gave a trace on `{concern.get('sorts')}` `{concern.get('theory')}`; it did not "
                      f"certify on the concrete model: {certification.get('reason')}")
            if detail := certification.get("detail"):
                traced += f"\n\nReplay diagnostic:\n\n{detail}"
            if isinstance(concern.get("trace"), dict):
                trace = json.dumps(concern["trace"])
                if len(trace) <= 16_000:
                    encoding = concern.get("encoding", "concrete")
                    traced += f"\n\nSubmitted trace ({encoding} encoding)\n\n```json\n{trace}\n```"
                else:
                    traced += "\n\nThe trace is too large to include here. Look for it in the cited runs."
            if choices := concern.get("choices"):
                if len(choices) <= 16_000:
                    traced += f"\n\nSubmitted choices\n\n```lean\n{choices}\n```"
                else:
                    traced += "\n\nThe submitted choices are too large to include here. Ask the author for them."
        runs = ", ".join(f"`{run}`" for run in concern.get("runs") or []) or "none"
        trace_tools = "`certify_trace`"
        return f"""# Veil Model Concern: {name}

You are an independent judge. The agent of the `{self.command}` stage believes
a declared safety or temporal goal fails on the concrete model. Review the recorded evidence.
You wrote neither the model nor the agent's work; do not edit any file but your verdict.

Decide whether the concern is plausible and give the author a next step.
If you find a trace yourself, hand it back with your verdict.
The checker service checks it as it would the agent's. If it certifies, the
target is disproved. Otherwise, your verdict stands with the certifier's reason.

## The concern

Concern id: `{concern.get('id')}`

{str(concern.get('reasons', '')).strip()}

{traced}
Runs it relies on: {runs}.

## Evidence and tools

Read the records with the checker tools (`runs`, `inspect_run`,
`evidence_summary`, `read_artifact`) and the models in `{package}`. You can
look for a trace yourself: `run_model` (bfs or walk on a finite instance
you choose, or bmc), {trace_tools}. Earlier concerns and their outcomes:
`{package / '.proof-workspace' / 'model-concerns.jsonl'}`.

For a bounded symbolic search on this package's concrete model, call
`run_model(model={json.dumps(self.model_file(package))}, mode="bmc", minutes=1)`.

## Deciding

The concern is plausible when the evidence indicates a behaviour of the model
that violates its property: a counterexample that may be realisable, an
argument the model's transitions bear out. Say where to look for a trace: the
instance, the actions and the state to reach. Decline it when the evidence does
not bear it out, for example when the trace breaks a step of the model or its
assumptions, the agent misreads a transition, or the property holds for a
reason the agent missed. Give reasons the agent can act on.

To give a `replay_blocker`, independently check the entire submitted trace
against the original concrete model. Read the author's walkthrough if it
is in a separate file. Check the instance's assumptions and
that `init` produces the first state. At every step, check the recorded action
and its parameters and picks, the guard on the pre-state, and that the action
produces the recorded post-state while respecting the model's assumptions and
state constraints. For a safety goal evaluate the named clause in the final
state. For a temporal goal, independently verify that the named goal is in
`concrete.temporal`, the closing step reaches the exact loop entry, every
state on the lasso satisfies the invariants assumed by the temporal theorem, each
fairness premise (including enabledness over all action successors) holds on
infinite repetition, and the formula is false. An action atom holds when its
relation connects the state pair, including when another action has the same effect.
Give your checks in reasons.
If a discrepancy from the source caused the violation, identify the porting
defect in your verdict. The declared property still fails on this model.
If any state, step, or calculation cannot be justified, withhold `replay_blocker` and tell the author what is missing or incorrect.

Check the failing tool call and its diagnostic. Inspect the submitted
`choices` and the package's executable setup when they could have caused the
failure. If either is wrong or the author can supply a missing instance, tell
the author what to fix and withhold `replay_blocker`. When the entire trace
checks out and a reproducible tooling problem prevents replay, use the
`plausible` verdict. Give your verification in `reasons` and record the
failing call and diagnostic in the separate `replay_blocker` string.

Write your verdict, and nothing else, to `{self.concern_verdict_path(package)}`:

```json
{{"id": "{concern.get('id')}", "verdict": "plausible or decline", "reasons": "..."}}
```

With a trace you found (one `certify_trace` certified, or one `run_model`
found), add it and its instance, as the tool took or gave them:
`"trace": {{...}}, "sorts": "{{ sort := Fin n, ... }}", "theory": "{{ ... }}"`,
and `"encoding": "view"` for a trace a bmc search found.

Finish with one chat sentence naming your verdict.
"""

    # ── abstraction revision requests, each reviewed by a judge ─────────────

    def may_revise(self, ws: Workspace, name: str) -> bool:
        """Whether an abstraction is above this stage's work on ``name``: by default, whether the
        stage is one of an abstraction's package (`revisable`)."""

        return self.revisable

    @property
    def requests_revisions(self) -> bool:
        """Whether this stage's agent may ask for the abstraction to be revised: a
        stage after it that works on the invariant or the refinement."""
        return self.revisable and self.command not in ("abstract", "tlaps")

    def revision_judge_files(self, work_dir: Path) -> TurnFiles:
        return TurnFiles(log=work_dir / f"{self.log_stem}-revision-judge.log",
                         prompt=work_dir / f".{self.log_stem}-revision-judge-prompt.md")

    def revision_verdict_path(self, package: Path) -> Path:
        return package / "abstraction-revision-verdict.json"

    def revision_judge_prompt(self, package: Path, name: str, request: dict[str, Any],
                              evidence: dict[str, Any]) -> str:
        """The judge's assignment for ``request``, an abstraction revision
        request of this stage's agent, with the evidence the checker service
        recorded (`CheckerService.revision_review`)."""

        report = next((package / item for item in self.produces if item.endswith(".md")), None)
        goals = "\n".join(
            f"- `{item['id']}` {item.get('group')}/{item.get('clause')}: {item.get('status')} in the cited check"
            + (f"\n  example: {item['example_preview']}" if item.get("example_preview") else "")
            + (f"\n  diagnostics: {item['diagnostic_preview']}" if item.get("diagnostic_preview") not in
               (None, "", "[]") else "")
            for item in request.get("evidence", []))
        now = "\n".join(f"- {goal['goal']}: {goal.get('status_now') or 'not in the newest full check'}"
                         for goal in evidence.get("goals", []))
        newest = evidence.get("newest_whole_check") or {}
        changed = evidence.get("changed_since_check") or {}

        def files(group: str) -> str:
            return ", ".join(f"`{item}`" for item in changed.get(group, [])) or "none"

        return f"""# Veil Abstraction Revision Request: {name}

You are an independent judge. The agent of the `{self.command}` stage, working
on an inductive invariant through an abstraction, asks for the abstraction to be
revised. You wrote neither the abstraction nor the invariant. Decide, on the
recorded evidence, whether the revision is warranted. Do not edit any file but
your verdict. Both mistakes cost: an unwarranted revision archives the
abstraction and reruns every stage after it; a wrongly declined one leaves the
agent working on obligations the abstraction cannot support.

## The request

Request id: `{request.get('id')}`
Cited check: run `{request.get('job_id')}`, the {request.get('layer')} layer
(full result: `{package / str(request.get('full_evidence', ''))}`).

Diagnosis:
{request.get('diagnosis', '').strip()}

Proposed change:
{request.get('proposed_change', '').strip()}

Cited goals:
{goals}

## What the checker service recorded

The cited goals in the newest full check of that layer (run
`{newest.get('run_id')}`, {newest.get('status')}, {newest.get('currency')}):
{now or '- (none)'}

Changed since the cited check:
- the abstraction's inputs (models, refinement, manifest): {files('abstraction')}
- the requesting stage's own work files: {files('work')}

The requesting agent's log: `{report}`; its notes: `{package / '.proof-workspace' / 'notes'}`;
earlier verdicts on this target's requests: `{package / '.proof-workspace' / 'revision-reviews.jsonl'}`.
Read the records with the checker tools (`runs`, `inspect_run`,
`evidence_summary`, `read_artifact`), and the models and invariants in
`{package}`.

## Deciding

Accept when the evidence indicates that the abstraction lacks state, a phase
or a contract the cited obligations need, or is too fine for the shared
argument the evidence identifies (for example, a counterexample to
induction that depends on information the abstraction dropped), and the
diagnosis explains it. Decline when the cited goals look solvable within the
abstraction (a clause is missing or too weak, or a goal is hard for the solver
and a manual proof or a strengthening could settle it), or when the evidence
does not support the diagnosis. Give reasons the requesting agent can act on:
what it should try, or what evidence would make the case.

Write your verdict, and nothing else, to `{self.revision_verdict_path(package)}`:

```json
{{"request_id": "{request.get('id')}", "verdict": "accept or decline", "reasons": "..."}}
```

Finish with one chat sentence naming your verdict.
"""

    # ── the problem: read-only for every agent ──────────────────────────────

    @staticmethod
    def _read_manifest(package: Path) -> dict[str, Any] | None:
        """The package's manifest, with the problem's sections as recorded (`inveil.problem`)."""

        root, inside = anchored(package)
        try:
            data = json.loads(safe_io.read_text(root, inside / "inference.json"))
            recorded = problem_record.load(package)
        except (OSError, ValueError):
            return None
        if not isinstance(data, dict):
            return None
        return problem_record.overlay(data, recorded) if recorded is not None else data

    def model_file(self, package: Path) -> str:
        """The concrete model's package-relative name, as the manifest names
        it (`problem.model_name`): prompts show the file by this name."""

        return problem_record.model_name(self._read_manifest(package) or {})

    def unsafe_inputs(self, package: Path) -> list[str]:
        """The protected files, and the manifest, that exist but are not
        regular files reached without a symlink."""

        root, inside = anchored(package)
        names = problem_record.file_names(self._read_manifest(package) or {})
        return [item for item in (*names, "inference.json")
                if os.path.lexists(inside / item) and not safe_io.is_regular_file(root, inside / item)]

    def input_problem(self, package: Path) -> str | None:
        """Why no agent may start on ``package``: a protected input that is a
        symlink, or a concrete model without exactly one of each splice
        marker. The markers are the user's to add, since no agent may edit
        the model; None when neither."""

        unsafe = self.unsafe_inputs(package)
        if unsafe:
            # The driver would read, and later restore, through the link.
            return f"BLOCKED {', '.join(unsafe)} must be regular files, not symlinks"
        model = self.model_file(package)
        root, inside = anchored(package)
        try:
            text = safe_io.read_bytes(root, inside / model).decode("utf-8", errors="replace")
        except FileNotFoundError:
            return f"MISSING {model}"
        except OSError as exc:
            return f"BLOCKED cannot read {model} ({exc})"
        # As the splices read them (`inductive.marker_lines`): line comments at code level.
        counts = {marker: len(code_markers(text, marker)) for marker in (INVARIANT_MARKER, CHECK_MARKER)}
        wrong = [f"{count} {marker!r}" for marker, count in counts.items() if count != 1]
        if wrong:
            return (f"BLOCKED {model} needs exactly one of each marker, each a line comment of its own; found "
                    f"{', '.join(wrong)}. Add them "
                    f"yourself (`{INVARIANT_MARKER}` before `#gen_spec`, `{CHECK_MARKER}` after it): "
                    f"{model} is read-only for agents")
        return None

    def problem_files(self, package: Path) -> tuple[Path, ...]:
        """The package's copies of the problem's files, which no agent turn may
        write (the sandbox's ``denyWrite``, `driver._guard`): those that are
        regular files."""

        root, inside = anchored(package)
        names = problem_record.file_names(self._read_manifest(package) or {})
        return tuple(inside / name for name in names if safe_io.is_regular_file(root, inside / name))

    def hidden_inputs(self, package: Path) -> tuple[Path, ...]:
        """Files of the package this stage's agents may not read (the
        sandbox's ``denyRead``, `driver._guard`): in every stage, the
        problem's executable setup (``concrete.setup``), which only an
        operator's validation reads; an agent that needs one to execute the model writes its own
        (``concrete.exec_setup``)."""

        return problem_scope(package, self._read_manifest(package), setup_only=True)

    def _problem_scope(self, package: Path) -> tuple[Path, ...]:
        """The validation profile and the problem's executable setup
        (`problem_scope`). A stage that hides the profile too returns these
        from `hidden_inputs`."""

        return problem_scope(package, self._read_manifest(package))

    def record_problem(self, package: Path) -> list[str]:
        """Record the package's problem as it stands, at stage start: the
        checker's and the driver's reads go to the record (`inveil.problem`).
        After a turn that did not end, what it changed of the copy is put back
        first, and the record stands (`problem.reconcile`): returns that."""

        restored = problem_record.reconcile(package)
        if problem_record.record(package) is None:
            # Unrecorded, a turn could write the manifest and point it at a model of its own,
            # which the next stage would record as the problem.
            raise problem_record.NoManifest(
                f"{package / 'inference.json'} is missing or not a JSON object: a target starts with "
                "its concrete model and its manifest, and no stage writes the manifest")
        return restored

    def problem_diverged(self, package: Path) -> list[str]:
        """What a turn changed of the package's copy of the problem, put back
        from the record. The checker never read the copy; this tells the
        agent that its view diverged. Nothing is followed: a link in a
        protected file's place reads as changed and is replaced by the file."""

        recorded = problem_record.load(package)
        if recorded is None:
            return []
        changed = problem_record.diverged(package, recorded)
        if changed:
            problem_record.restore(package, recorded)
        problem_record.end_turn(package)
        return changed

    def problem_turn(self, package: Path) -> None:
        """Mark a turn on the package as running, until `problem_diverged` checks it."""

        problem_record.begin_turn(package)

    def _skill_instruction(self) -> str:
        entrypoint = skill_path(self.skill) if self.skill in SKILLS else archive_reference(self.skill)
        paths = (f"Read bundled skills and their examples under `{entrypoint.parent.parent}`. "
                 f"Other repository paths are relative to `{repository_root()}`."
                 if selection_off() and self.skill in SKILLS else
                 f"Repository paths in skills (such as `VeilRefinement/...` or `skills/...`) are relative "
                 f"to the checkout root `{repository_root()}`.")
        return (
            f"Read the entrypoint `{entrypoint}` once and follow it. {READ_WHOLE} "
            "Reuse it on resumed turns; open linked references only for the task at hand. "
            + paths
        )

    def _cli(self, command: str) -> str:
        return f"{repository_root() / 'inveil'} {command}"

    def _guidance(self, ws: Workspace, name: str) -> str:
        """The operator's notes for this target: ``guidance.md`` for every
        stage, then `stage_guidance_file` for this stage alone, both from the
        operator directory (`Workspace.operator_dir`), which no sandboxed agent
        can write. Notes where they used to be read from (the target's
        directory, its ``.inveil/``) are ignored with a warning: an agent could
        have written them."""

        _warn_legacy_guidance(ws, name)
        notes = [(GUIDANCE_FILE, "Guidance for this target")]
        if self.command:
            notes.append((stage_guidance_file(self.command), f"Guidance for the {self.command} stage only"))
        sections = []
        for file, heading in notes:
            text = read_guidance(ws, name, file)
            if text is not None:
                sections.append(f"\n## {heading}\n\n" + text)
        return "".join(sections)

    def _read_only(self, package: Path) -> str:
        """The prompt section saying the problem is read-only, without naming
        the validation profile or the executable setup (`_problem_scope`)."""

        return f"""
## The problem is read-only

`{package / self.model_file(package)}`, the files the concrete model runs with, and the
`concrete` and `validation` sections of `{package}/inference.json` state the
problem every result is about. They are read-only: never edit, move, replace
or re-point them. Of the `concrete` section you may write the clause file and
`exec_setup`, an executable setup of your own for the concrete model
(candidate lists and `Decidable` instances), which changes how a check
executes the model, never the model. The checker never reads your copy: it reads the driver's
record of the problem. A turn that changes them fails, they are put back,
and the stage's output is rejected. If you believe the concrete
model is genuinely wrong, do not work around it: raise a model concern with
the checker tool `raise_model_concern` (your reasons and, if you can, a trace
on a finite instance).
"""

    def _complete_prompt(self, ws: Workspace, name: str, prompt: str) -> str:
        package = self.package_dir(ws, name)
        prompt += self._read_only(package)
        prompt += f"""
Checkout root: `{repository_root()}`. Resolve repository-relative references
there; do not search outside it. Keep scripts and notes needed on resumption
in `{package}/.proof-workspace/scratch/` (create it as needed). The sandbox's
temporary directory, including `/tmp`, does not survive between turns.
Scratch files are not check inputs or evidence; do not declare them in the manifest.
The report files are the record: do not repeat them in chat.
"""
        if not self.may_revise(ws, name):
            prompt += """This stage has no abstraction to revise.
"""
        if self.command == "abstract":
            prompt += f"""
For Config fields, manifest keys, observation paths, gap codes and budgets,
use `{archive_reference('veil-refinement-check', RULES_FILE)}`.
It is generated from the checker interfaces; read the relevant section instead
of exploring `src/inveil/` or `VeilRefinement/` for API facts.
"""
        prompt += MODEL_CONCERN_NOTE.format(trace_tools="")
        if self.command in ("events", "tlaps"):
            return prompt + self._guidance(ws, name)
        prompt += """

## Checker tools and working context

The driver connects the package-bound `veil_checker` MCP server to your
session (in Claude Code its tools are named `mcp__veil_checker__<tool>`). Use
its `check` tool for the checks this stage names. Only results the checker
service records count as evidence for the pipeline's gates and its judge.
Run one heavy job at a time (a check of any kind or its continue_check, a
model run or search). Independent light calls (probes, proof attempts on
different goals, file reads) can be sent together in one turn: the checker
may queue them, which costs wall time, not turns. When a check returns a live job ID,
pass that ID to continue_check.
Use job notifications when available; never sleep/tail polling loops.
For a long check, pass wait=false: it returns the job ID at once, and you
wait with continue_check or the job notification. Editing a running job's
inputs makes its result stale for the current files. Reviews are at least
15 minutes apart (a shorter review_after is raised to 900 s). A check
that ends sooner returns at once. Goals that run much longer than usual are
counted in the review (slow_goal_count, with examples in slow_goals). Raise
review_after once the check has run for a while. A review of a running check
lists only what is new since your previous review of it (new_unresolved,
proven_since_last); the reply when it ends has the whole result.
The tool saves the full result and the usual result artifact automatically
when its input snapshot still matches the package. A stale or cancelled job
does not establish the current model. Tool errors must not be treated as passes.

Default responses contain a bounded failure summary and a job ID. Use
`inspect_run` (or its alias `inspect_check`) for one failure ID, or
failure_id=full for paged raw evidence; `runs` and `evidence_summary` list the
recorded checks.
Before launching, read the existing evidence. Reuse current, protected passing
records that meet the required scope and coverage. Re-run only to answer a
specific unresolved question, repair a failure, strengthen insufficient
coverage, or replace stale evidence. Current failures still require diagnosis.
Use `read_artifact` for relevant model/rationale sections. Preserve full design
motivation and projection explanations in their Markdown artifacts; do not
paste all prior logs into the conversation. Use `save_note` for current
candidate rationale, rejected approaches and unresolved CTIs. Use `workspace`
to discover recent jobs and notes on resumption. The tool does not itself reset
conversation history.
"""
        if self.command != "direct":
            prompt += """A refinement auto or walk check runs for a known time.
Use continue_check until it ends. The service waits about a third of the run
between reviews (5 to 30 min), independently of review_after. Use minutes to
cap a refinement check and auto to manage complementary searches.
"""
        if self.command in ("transfer", "direct", "ghost-migrate"):
            method = ("give it to a prover for a hand proof" if selection_off() else
                      "check_premises with the clauses its argument uses, then a hand proof")
            prompt += f"""Use action=ActionName for local diagnostics; action_proven is not full induction.
Use open_goals to find uncovered goals and the job and failure IDs for export_goal.
For a blocked summary, work on the prerequisites listed in blocked_by first.
To inspect a specific blocked goal and its export reference, filter by action
and clause and set expand_blocked=true.
Revise the invariant with incremental checks, and classify each open
obligation you work on, in a line of your log, as clauses-insufficient (a CTI, or the argument that
the clauses do not imply it) or implied-but-solver-hard (which clauses imply
it, and how). Close a solver-hard one as soon as it is classified, as the
skill's "Open obligations" says: {method}. Pass job_id and failure_id to export_goal, beam_probe
and try_proof. For related goals from one job and action that share a case
split or post-state fact, use one joint proof (export_goal with failure_ids and
joint=true) and keep the group with one prover; independent groups can run in
parallel. If joint unveil_named is slow or hits simp max steps, try a smaller
group or separate proofs with a shared lemma. For a batch of independent goals
from one job, pass job_id and failure_ids to export_goal, then submit job_id
and attempts=[{{failure_id, body}}, ...] to try_proof.
A fact several hand proofs need is proven once with add_lemma (the skill's PROOFS.md,
"Lemmas your proofs share"), never copied into each proof or stated as a clause.
A clause, or a safety property of the model, that follows from other clauses in
a single state is derived once in the clause file (derive [D] from [S...]),
not proven at every action. Its own goal, derive/D, is proven by the solver
or by hand.
Valid CTIs require invariant repair; manual proof cannot establish a false
VC. The theorem's statement must stay unchanged, and the layer's checks
reload attached proofs and audit their axioms.
When every goal of the layer has an entry (the `certificate` tool says
complete), finish any declared temporal or refinement obligations and end your turn.
The driver runs the layer's full check.
"""
        if self.requests_revisions and self.may_revise(ws, name):
            prompt += """If repeated CTIs reveal an abstraction contract/phase mismatch, use
request_abstraction_revision with supporting goal IDs and a specific proposed
change. An independent judge reviews the request while the call waits. If it
accepts, finish this stage: the controller returns to abstract. If it declines,
its reasons come back: keep working in this session. A few declined requests
close the tool for this stage. Do not read Direct artifacts to make an
abstraction revision. A revision request asks for a model change; it is not a
proof verdict.
"""
        prompt += """Shell check commands in the skill are fallback syntax only, if the checker
server is unavailable. Report the connection failure; a fallback check leaves
no record and cannot satisfy a gate. Never use it to duplicate a live check.
"""
        if self.command in ("transfer", "direct", "ghost-migrate"):
            prompt += RUN_EVALUATION_NOTE
        return prompt + self._guidance(ws, name)

    def check(self, ws: Workspace, names: list[str], ledger: RecordClient | None = None) -> bool:
        """Print a per-target prerequisite line; return True iff all are met."""

        ok = True
        for name in names:
            package = self.package_dir(ws, name)
            missing = [item for item in self.requires if not (package / item).is_file()]
            if missing:
                print(f"  {name:<20}MISSING {', '.join(missing)}")
                ok = False
                continue
            problem = self.input_problem(package)
            if problem is not None:
                print(f"  {name:<20}{problem}")
                ok = False
                continue
            detail = "inference package OK"
            if "abstraction-contracts.json" in self.requires:
                try:
                    validate_contracts(package / "abstraction-contracts.json")
                except (OSError, ValueError) as exc:
                    print(f"  {name:<20}INVALID abstraction contracts ({exc})")
                    ok = False
                    continue
            if "critical-actions.json" in self.requires:
                try:
                    load_critical_actions(package / "critical-actions.json")
                except VeilRunnerError as exc:
                    print(f"  {name:<20}INVALID critical-actions.json ({exc})")
                    ok = False
                    continue
            # Observation paths are optional: an author names one for a critical action the walks do not reach.
            if "critical-actions.json" in self.requires and (package / "observation-paths.json").is_file():
                try:
                    load_observation_paths(package / "observation-paths.json")
                except VeilRunnerError as exc:
                    print(f"  {name:<20}INVALID observation-paths.json ({exc})")
                    ok = False
                    continue
            if "inference.json" in self.requires:
                # A stage that needs the manifest needs it to be *valid*; a
                # malformed one fails identically in every later command.
                try:
                    load_inference_manifest(package / "inference.json")
                except ManifestError as exc:
                    detail = f"INVALID inference.json ({exc})"
                    ok = False
            print(f"  {name:<20}{detail}")
        return ok

    @staticmethod
    def _gate_name(item: str) -> str:
        if item == "abstract-invariant-result.json":
            return "abstract invariant check"
        if item == "baseline-result.json":
            return "baseline invariant check"
        if item == "concrete-invariant-result.json":
            return "original concrete invariant check"
        raise AssertionError(item)

    @staticmethod
    def _gate_query(item: str) -> tuple[dict[str, str], dict[str, Any]]:
        """The ledger filter selecting the records behind ``item``, and what
        their ``check`` says. No refinement check has a gate: its records are
        the abstraction judge's evidence."""

        layer = RESULT_LAYERS[item]
        return {"kind": "invariants"}, {"kind": "invariants", "layer": layer}

    #: The result file of the full check this stage's author finishes on:
    #: while the run has time and it does not hold, the author's session
    #: continues (`continuation_prompt`). None: the stage has no such contract.
    final_result: str | None = None

    #: The invariant layer whose certificate (`smt_cache.coverage`) can be this
    #: stage's final check: at the end of an author turn, the driver checks its
    #: coverage, then replays it (`stage_end`). None: the stage ends on its
    #: final check alone.
    certificate_layer: str | None = None

    def _newest_whole(self, ledger: RecordClient, package: Path, layer: str | None = None) -> dict[str, Any] | None:
        """The newest current record of the stage's final check, a whole check
        (`whole_check`); with ``layer``, of that invariant layer's check."""
        assert self.final_result is not None
        query, expect = (self._gate_query(self.final_result) if layer is None else
                         ({"kind": "invariants"}, {"kind": "invariants", "layer": layer}))
        found = [record for record in ledger.records(package, **query)
                 if whole_check(record.get("check"))
                 and all(record["check"].get(key) == value for key, value in expect.items())]
        return found[0] if found else None

    def final_holds(self, ledger: RecordClient, package: Path) -> bool:
        """Whether the stage's final check holds as the ledger has it now, the
        way its gate reads it (`_ledger_gate`): the newest current completed
        whole record of it holds, so a later run of it that an error, a time
        limit or a cancellation ended does not unseat it. No check runs.
        False for a stage without a final check."""
        if self.final_result is None:
            return False
        record = latest_record(ledger, package, *self._gate_query(self.final_result))
        return record is not None and holds(record)

    def stage_end(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                  seconds: Callable[[], float | None]) -> str | None:
        """What follows an author turn that ended: None when the
        stage is done (its final check holds, `final_holds`; see
        `continuation_prompt` for the other ends), else the message that
        continues the session. For a stage with a `certificate_layer`, only a
        final check that holds ends the stage before the certificate is looked
        at: one that an error ended, whatever the error, decides nothing about
        a certificate. Then coverage, which runs no Lean:
        while goals are uncovered, the message names them; when every goal
        has an entry, the driver runs the layer's check (a full check: each
        goal proven with its entry alone, `smt_cache.certify`), for at most
        ``seconds()`` (None, or under `MIN_REPLAY_SECONDS`: the run has no
        time for it); one that does not hold gives the author the goals whose
        entries did not prove them again, and why, to close again or to
        report as a tool problem. A check that holds ends the stage: the
        layer's check is the stage's final check. One that the author's own
        clauses or proofs ended (`input_errors`) gives the author the error.
        A check of the driver's that an error of its own ended (the service,
        Lean) ends the author's turns: the stage's gate runs it once more."""

        layer = self.certificate_layer
        if layer is None:
            return self.continuation_prompt(ledger, package, left=left, ahead=ahead)
        if self.final_result is None or (self.revisable and _revision_pending(package)):
            return None
        what = self._gate_name(self.final_result)
        try:
            if self.final_holds(ledger, package):
                return None
            newest = self._newest_whole(ledger, package)
            coverage = ledger.client.call(package, "driver", "certificate", {"layer": layer})
            if not coverage.get("complete"):
                return continuation_text(what, package, newest, left=left, ahead=ahead,
                                         certificate=coverage_text(coverage))
            limit = seconds()
            if limit is None or limit < MIN_REPLAY_SECONDS:
                return continuation_text(what, package, newest, left=left, ahead=ahead,
                                         certificate=coverage_text(coverage) + " The run has too little time "
                                         "left for the driver to run the layer's check.")
            # A gate's check: every entry proven again, none taken from a record, in one Lean run of up to
            # ``limit`` (`GATE_RUN_SECONDS` at most, `turns`).
            ledger.run_tool(package, {"kind": "invariants", "layer": layer, "timeout": int(limit)},
                            timeout_seconds=limit, gate=True)
            replay = self._newest_whole(ledger, package, layer)
            if replay is None:
                return None
            if holds(replay):
                return None
            if input_errors(replay):
                # The author's clauses or proofs ended it (refused, not elaborating, or the audit): theirs to fix.
                return continuation_text(what, package, replay, left=left, ahead=ahead)
            failures = replay_failures(recorded_result(package, replay))
        except Exception:  # the daemon's or its client's error: nothing to show
            return None
        if not failures:
            # The check failed for a reason of its own (the service, Lean): not the author's to fix.
            return None
        method = ("an incremental check or a hand proof" if selection_off() else
                  "`check_premises` with premises that do imply the goal, or a hand proof")
        return continuation_text(what, package, replay, left=left, ahead=ahead,
                                 certificate="Every goal has an entry, and the driver ran the layer's check, "
                                 f"which proves each goal with its entry alone (run {replay.get('run_id')}). These "
                                 f"entries did not prove their goals again: {_named(failures)}. Nothing else was "
                                 f"attempted for those goals. Close each of them again ({method}); if you believe the tool is "
                                 "at fault, report it with `report_tool_problem`.")

    def continuation_prompt(self, ledger: RecordClient, package: Path, *, left: str,
                            ahead: list[str]) -> str | None:
        """The message that continues an author turn that ended without the
        stage's final check (`final_result`) holding: the newest record of
        that check, the time ``left`` in the run, the stages ``ahead``
        (`continuation_text`). None when there is nothing to continue: the
        stage has no final check, the check holds, an abstraction
        revision is pending (the run goes on with it), or the ledger cannot be
        read."""

        if self.final_result is None or (self.revisable and _revision_pending(package)):
            return None
        try:
            if self.final_holds(ledger, package):
                return None
            newest = self._newest_whole(ledger, package)
        except Exception:  # the daemon's or its client's error: nothing to show
            return None
        return continuation_text(self._gate_name(self.final_result), package, newest, left=left, ahead=ahead)

    @staticmethod
    def _ledger_gate(ledger: RecordClient, package: Path, item: str, name: str, minutes: float,
                     rerun_failed: bool = False) -> str | None:
        """None when a current, protected record of the check behind ``item``
        holds; otherwise why the gate is closed.

        A daemon cannot verify records an earlier process made, so a stage
        run as its own command finds none for its predecessor's checks: then
        the driver runs the check itself, for at most ``minutes`` per check it
        makes, and only a run that fails or
        does not finish closes the gate. A check that failed on these inputs
        is not run again (`failed_record`), unless ``rerun_failed`` (the
        operator's ``--recheck``, after a fix to the check).

        An invariant layer's check takes its certificate: a goal with an entry
        is proven with it alone (`smt_cache.certify`), and entries can be
        added without an edit of the inputs. So once every goal of a layer has
        one (`_covered`), no whole check that does not hold, and none that an
        error or a time limit ended, stands in for a fresh check of it: when
        no record holds, the driver runs the layer's check again, for as long
        as a stage's end gives it (`_replay_seconds`), and takes its record.
        """

        # `query` selects records in the ledger; `expect` is what their `check` must say.
        what = Stage._gate_name(item)
        query, expect = Stage._gate_query(item)
        run = dict(expect)
        # An invariant layer's gate check proves every certificate entry again (`CheckerService.check`):
        # its Lean run has the limit of one that reuses nothing.
        per_check = max(1, min(GATE_RUN_SECONDS if run["kind"] == "invariants" else LEAN_RUN_SECONDS,
                               int(minutes * 60)))

        def latest() -> dict[str, Any] | None:
            return latest_record(ledger, package, query, expect)

        # The limits the driver's own run gets (`run_tool`).
        limits = {"kind": expect["kind"], "timeout": per_check, "max_seconds": minutes * 60}
        try:
            record = latest()
            # Under ``rerun_failed`` a newest record that does not hold is run again too; never read back after.
            superseded = record.get("run_id") if rerun_failed and record is not None and not holds(record) else None

            def newer() -> dict[str, Any] | None:
                found = latest()
                return None if found is not None and found.get("run_id") == superseded else found

            covered = [] if record is not None and holds(record) else Stage._covered(ledger, package, item)
            if record is not None and covered:
                # A record that does not hold, of a check whose certificate is complete now: checked afresh.
                superseded = record.get("run_id")
            if superseded is not None:
                record = None
            if record is None:
                failed = None if rerun_failed or covered else failed_record(ledger, package, query, expect, limits)
                if failed is not None:
                    ended = (f"error ({failed['outcome']['undischarged']} obligation(s) not discharged)"
                             if failed.get("state") == "error" else "timeout")
                    return (f"BLOCKED the {what} ended {ended} on these inputs (run {failed.get('run_id')}); "
                            "not run again")
                why = ("no current, protected record" if superseded is None
                       else f"--recheck, its run {superseded} does not hold" if rerun_failed
                       else f"its run {superseded} does not hold, and every goal has a certificate entry now")
                print(f"  {name:<20}re-running the {what}: {why} (at most {minutes:g} min)")
                # An invariant layer's check with a complete certificate: as long as a stage's end gives it.
                seconds = _replay_seconds(per_check) if covered else per_check
                ran = ledger.run_tool(package, {**run, "timeout": seconds},
                                      timeout_seconds=seconds if covered else minutes * 60, gate=True)
                record = newer()
                if record is None:
                    state = ran.get("state") if isinstance(ran, dict) else None
                    return f"BLOCKED the driver's run of the {what} ended {state or 'without a current record'}"
        except Exception as exc:  # the daemon's or its client's error: the gate stays closed
            return f"BLOCKED checker service error ({exc})"
        if not holds(record):
            status = (record.get("outcome") or {}).get("status")
            if status in NO_VERDICT:
                # A time limit stopped it: it decided nothing, and a longer one may (`--recheck`).
                return (f"BLOCKED the {what} did not finish: {status} (run {record.get('run_id')}); "
                        "--recheck with a longer limit")
            return f"BLOCKED the {what} does not hold (run {record.get('run_id')})"
        return None

    @staticmethod
    def _covered(ledger: RecordClient, package: Path, item: str) -> list[str]:
        """The invariant layers behind the gate ``item`` (`GATE_LAYERS`) to
        check afresh: every goal has a certificate entry (`smt_cache.coverage`),
        and no current completed whole record of the layer holds already."""

        found = []
        for layer in GATE_LAYERS.get(item, ()):
            newest = latest_record(ledger, package, {"kind": "invariants"}, {"kind": "invariants", "layer": layer})
            if newest is not None and holds(newest):
                continue
            try:
                complete = ledger.client.call(package, "driver", "certificate", {"layer": layer}).get("complete")
            except Exception:  # no such layer, or no view of it: the check runs it
                complete = False
            if complete:
                found.append(layer)
        return found

    def produced(self, package: Path) -> tuple[str, ...]:
        """The files this stage's run on ``package`` was to produce: `produces` unless its route says otherwise."""
        return self.produces

    def summarize(self, ws: Workspace, names: list[str]) -> None:
        print("\n========================================\n Results\n========================================")
        for name in names:
            package = self.package_dir(ws, name)
            produced = self.produced(package)
            present = [item for item in produced if (package / item).is_file()]
            total = len(produced)
            label = "OK " if len(present) == total else ("~~ " if present else "-- ")
            print(f"  {label} {name} -> {len(present)}/{total} artifacts in {package}")
            for item in produced:
                if item not in present:
                    print(f"        missing: {item}")


def diagnosed(ledger: RecordClient, package: Path, tool: str, arguments: dict, seconds: float) -> str | None:
    """None when the driver's ``tool`` call (an elaboration diagnostic) says
    the models elaborate (status ``checked``); otherwise what it reported."""

    try:
        reply = ledger.client.call(package, "driver", tool, {**arguments, "timeout": max(1, math.ceil(seconds))},
                                   timeout=seconds + 120)
    except Exception as exc:  # the daemon's or its client's error
        return f"the diagnostic did not run: {exc}"
    if reply.get("status") == "checked":
        return None
    errors = "; ".join(str(error)[:600] for error in (reply.get("errors") or [])[:3])
    return f"status {reply.get('status')}" + (f": {errors}" if errors else "")


def _revision_pending(package: Path) -> bool:
    """Whether the package holds an abstraction revision request the controller
    has not taken up yet."""

    try:
        return revision_requested(revision_package(package), new_only=True)
    except (OSError, ValueError, AttributeError):
        return False

