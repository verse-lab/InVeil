"""A stage's agent turns for its targets: the author's, the criterion step, the judges' reviews, and the continuation. Every agent turn of the driver starts here."""

from __future__ import annotations

import json
import os
import shlex
import threading
import time
import uuid
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager, nullcontext
from dataclasses import replace
from functools import partial
from pathlib import Path
from typing import Any

from . import ghost_protocol, run_budget, safe_io
from .agents import (
    FAILED,
    INTERRUPTED,
    OUT_OF_TIME,
    RATE_LIMITED,
    AgentSettings,
    TurnFiles,
    run_turn,
    stop_all,
    stop_requested,
    stoppable,
)
from .criteria import _active_criterion, _criterion_sha, _given_criterion
from .falsification import DISPROVED
from .given_invariant import GIVEN_NOT_INDUCTIVE, counterexample_report
from .problem import TurnRunning
from .refinement_budget import (
    CHECK_MINUTES_ENV,
    DEFAULT_COMPILE_MINUTES,
    GATE_RUN_SECONDS,
    INVARIANT_MINUTES_ENV,
    STAGE_RUN_ENV,
)
from .review import DialogueOutcome, RecordClient, Reviewed, run_dialogue
from .run_progress import RunProgress
from .stage_options import AGENT_DEFAULTS, StageOptions
from .stages import (
    READ_ONLY,
    AbstractionStage,
    CriterionStage,
    DirectInferenceStage,
    Stage,
    SubmissionOutOfTime,
)
from .tool_problem import FILE as TOOL_PROBLEM_FILE
from .tool_problem import KIND as TOOL_PROBLEM_KIND
from .tool_problem import TOOL_PROBLEM, render
from .workspace import OUTPUT_DIR, RUN_DIR_ENV, Workspace


def _say(message: str) -> None:
    print(f"[{time.strftime('%H:%M:%S')}] {message}", flush=True)


def _handoff_failures(stage: Stage, ws: Workspace, names: list[str], ledger: RecordClient | None = None) -> list[str]:
    checks = [(name, check) for name in names if (check := stage.acceptor_for(ws, name)) is not None]
    if not checks:
        return []
    print(f"\nWould {checks[0][1]} accept the result?")
    return [name for name, _ in checks if not stage.accepts(ws, name, ledger)]


def _criterion_step(stage: CriterionStage, *, name: str, package: Path, ledger: RecordClient,
                    guard: Callable[..., int], settings: AgentSettings, judge: AgentSettings | None,
                    given: dict[str, Any] | None, files: Any, prompt: str, cwd: Path, work_dir: Path,
                    env: Callable[[], dict[str, str]], author_turns: bool, minutes: dict[str, float],
                    check_seconds: float) -> int:
    """The stage's criterion (`stages.CriterionStage`), between the author's
    turns: the models must elaborate, the judge then chooses the criterion
    (or the operator gave it, ``given``), the driver records it, and the
    author's next turn gets it."""

    for attempt in (1, 2):
        problem = stage.models_problem(ledger, package, check_seconds)
        if problem is None:
            break
        if attempt == 2 or not author_turns:
            _say(f"{name}: the author's models do not elaborate: {problem}")
            return FAILED
        _say(f"{name}: the author's models do not elaborate; asking the author to fix them")
        status = guard("author", run_turn, settings, prompt, files, cwd=cwd, package=package, resume=True,
                       follow_up=stage.models_follow_up(package, problem), label=name, env=env())
        if status != 0:
            return status
    notes: list[str] = []
    if given is not None:
        chosen: dict[str, Any] = given
        notes = stage.criterion_notes(ledger, package, chosen, check_seconds)
    elif judge is None:
        # Refused at startup (`abstraction_criterion_problem`).
        _say(f"{name}: no judge to fix the criterion, and none was given")
        return FAILED
    else:
        path = stage.criterion_path(package)
        path.unlink(missing_ok=True)
        follow_up = None
        for attempt in (1, 2):
            status = guard("judge", run_turn, judge, stage.criterion_prompt(package, name, minutes=minutes),
                           stage.criterion_files(work_dir), cwd=cwd, package=package, resume=attempt > 1,
                           follow_up=follow_up, label=f"{name}/criterion", env=env())
            if status != 0:
                return status
            try:
                chosen = json.loads(path.read_text(encoding="utf-8"))
                if not isinstance(chosen, dict):
                    raise ValueError("write one JSON object")
                # Refused only when the driver cannot read it or run its text; the rest goes back to the judge.
                stage.check_criterion(ledger, package, chosen, check_seconds)
            except (OSError, ValueError) as exc:
                if attempt == 2:
                    _say(f"{name}: the judge chose no valid criterion: {exc}")
                    return FAILED
                follow_up = stage.criterion_retry(package, str(exc))
                continue
            notes = stage.criterion_notes(ledger, package, chosen, check_seconds)
            if not notes or attempt == 2:
                break
            _say(f"{name}: showing the judge what is wrong with its criterion")
            follow_up = stage.criterion_notes_follow_up(package, notes)
    try:
        recorded = stage.record_criterion(ledger, package, chosen, notes)
    except Exception as exc:  # the daemon refused it
        _say(f"{name}: the criterion cannot be recorded: {exc}")
        return FAILED
    _say(f"{name}: criterion recorded: {stage.criterion_summary(chosen)}"
         + (f" ({len(notes)} note(s) the judge kept: {'; '.join(notes)})" if notes else ""))
    if not author_turns:
        return 0
    return guard("author", run_turn, settings, prompt, files, cwd=cwd, package=package, resume=True,
                 follow_up=stage.criterion_follow_up(package, recorded), label=name, env=env())


def _judge_settings(settings: AgentSettings, options: StageOptions) -> AgentSettings:
    """The author's settings, or another agent's defaults when the judge runs a
    different CLI; either way with the judge's checker tools."""

    agent = options.judge_agent or settings.agent
    if agent == settings.agent:
        return replace(settings, checker_role="judge")
    model, effort = AGENT_DEFAULTS[agent]
    return replace(settings, agent=agent, model=model, effort=effort, checker_role="judge")


#: Whether a stage's author session continues while the run has time and its
#: final check does not hold; tests that script every turn turn it off.
CONTINUE_STAGES = True


#: How often, during an author turn, the driver asks the checker service for an
#: abstraction revision request to have judged.
REVISION_POLL_SECONDS = 5.0

#: How long after a continued turn that changed none of the checker's inputs,
#: started no check and tried no proof the next one may start: an agent
#: that ends such turns at once would otherwise be continued every few seconds,
#: each turn re-reading its whole context. The wait is run time.
IDLE_FOLLOW_UP_SECONDS = 180.0


def _footprint(ledger: RecordClient, package: Path) -> tuple[Any, ...] | None:
    """What a turn that changes no file, starts no check and tries no proof
    leaves as it was: the checker's inputs (the manifest, its clause files,
    attached proofs and lemma modules, `checker_server.inputs`), the package's
    job directories (the checker service makes one when a check starts), the
    ledger's records (one for each check that ended, a cancelled one too) and
    the service's count of `try_proof` attempts, closed or not, the author's
    and its subagents' alike. A manifest the checker refuses stands for the
    inputs by why it is refused. None when the rest cannot be read: then no
    turn counts as idle."""

    from . import refinement_goal, temporal
    from .checker_server import inputs
    from .proof_workspace import WORKSPACE_DIR

    try:
        captured: Any = inputs(package)
        for name in (temporal.PROOFS_FILE, temporal.THEOREM_PROOFS, refinement_goal.PROOFS_FILE):
            submission = package / name
            if safe_io.is_regular_file(package, submission):
                # With the files its bodies name: an edit to one is progress too.
                captured[name] = temporal.resolve_files(package, safe_io.read_bytes(package, submission), name)
    except Exception as exc:  # the same refusal while nothing changes
        captured = repr(exc)
    try:
        jobs = package / WORKSPACE_DIR / "jobs"
        return (captured, sorted(path.name for path in jobs.iterdir()) if jobs.is_dir() else [],
                sorted(str(record.get("run_id")) for record in ledger.records(package)),
                ledger.client.call(package, "driver", "proof_attempts", {}).get("attempts"))
    except Exception:  # the daemon's or its client's error
        return None


def _background_call(ledger: RecordClient, package: Path, tool: str, arguments: dict[str, Any]) -> None:
    """Forward the author's background task events to the checker. Log delivery failures."""
    try:
        ledger.client.call(package, "driver", tool, arguments)
    except Exception as error:  # the daemon's or its client's error: the run goes on
        _say(f"{package.name}: could not tell the checker {tool}: {error!r}")


def _judge_turn(stage: Stage, ws: Workspace, name: str, prompt: str, files: TurnFiles, verdict: Path, key: str,
                answers: dict[str, bool], settings: AgentSettings,
                env: dict[str, str]) -> tuple[bool, str, dict[str, Any]] | None:
    """Run a judge's turn on ``prompt`` (with ``files``), which writes its
    verdict on ``key`` to ``verdict`` as {"id", "verdict", "reasons"}: the
    answer ``answers`` maps its verdict to, its reasons and the whole verdict;
    None when it gave none. The judge runs while the requesting agent's turn waits for it, inside
    that turn's guard: so it gets the problem's files as files it may not write,
    here."""

    package = stage.package_dir(ws, name)
    safe_io.unlink(package, verdict)
    if settings.sandbox:
        settings = replace(settings, read_only=(ws.operator_root(name), *stage.problem_files(package)),
                           hidden=stage.hidden_inputs(package))
    status = run_turn(settings, prompt, files, cwd=ws.target_root(name), package=package, label=f"{name} (judge)",
                      env=env)
    if status != 0:
        _say(f"{name}: the judge finished with status {status}")
        return None
    try:
        data = json.loads(safe_io.read_text(package, verdict))
    except (OSError, ValueError, safe_io.UnsafePath):
        return None
    if (not isinstance(data, dict) or data.get("id", data.get("request_id")) != key
            or data.get("verdict") not in answers
            or not isinstance(data.get("reasons"), str) or not data["reasons"].strip()):
        return None
    return answers[data["verdict"]], data["reasons"].strip(), data


def judge_revision_request(stage: Stage, ws: Workspace, name: str, request: dict[str, Any],
                           evidence: dict[str, Any], settings: AgentSettings,
                           env: dict[str, str]) -> tuple[bool, str] | None:
    """Run the judge on ``request``, an abstraction revision request of
    ``stage``'s agent on ``name``: its verdict (whether it accepts, and its
    reasons), or None when it gave none."""

    package = stage.package_dir(ws, name)
    found = _judge_turn(stage, ws, name, stage.revision_judge_prompt(package, name, request, evidence),
                        stage.revision_judge_files(ws.work_dir(name)), stage.revision_verdict_path(package),
                        str(request.get("id")), {"accept": True, "decline": False}, settings, env)
    return None if found is None else found[:2]


def judge_ghost_protocol(stage: DirectInferenceStage, ws: Workspace, name: str, request: dict[str, Any],
                         evidence: dict[str, Any], settings: AgentSettings,
                         env: dict[str, str]) -> tuple[bool, str] | None:
    """Take the verdict from the judge's CLI stream, outside the author's files."""
    package = stage.package_dir(ws, name)
    answer = ""

    def capture(event: dict[str, Any]) -> None:
        nonlocal answer
        if (text := ghost_protocol.answer_text(event)) is not None:
            answer = text

    if settings.sandbox:
        settings = replace(settings, read_only=(ws.operator_root(name), *stage.problem_files(package),
                                               package / request["model"]),
                           hidden=stage.hidden_inputs(package))
    settings = replace(settings, on_event=capture)
    status = run_turn(settings, ghost_protocol.judge_prompt(package, request, evidence["diff"]),
                      stage.ghost_judge_files(ws.work_dir(name)), cwd=ws.target_root(name), package=package,
                      label=f"{name} (ghost judge)", env=env)
    return ghost_protocol.judge_verdict(answer, request["id"]) if status == 0 else None


def judge_model_concern(stage: Stage, ws: Workspace, name: str, concern: dict[str, Any],
                        certification: dict[str, Any] | None, settings: AgentSettings,
                        env: dict[str, str]) -> tuple[bool, str, dict[str, Any] | None] | None:
    """Run the judge on ``concern``, a model concern of ``stage``'s agent on
    ``name``, with what the certifier said of its trace (``certification``):
    whether it finds it plausible, its reasons, and a trace it found itself
    (``{"trace", "sorts", "theory", "encoding"}``, for the service to certify),
    if it gave one; or None when it gave no verdict."""

    package = stage.package_dir(ws, name)
    found = _judge_turn(stage, ws, name, stage.concern_judge_prompt(package, name, concern, certification),
                        stage.concern_judge_files(ws.work_dir(name)), stage.concern_verdict_path(package),
                        str(concern.get("id")), {"plausible": True, "decline": False}, settings, env)
    if found is None:
        return None
    plausible, reasons, data = found
    evidence: dict[str, Any] = {}
    if isinstance(trace := data.get("trace"), dict):
        evidence.update(trace=trace, sorts=data.get("sorts"), theory=data.get("theory"),
                        encoding=data.get("encoding", "concrete"))
    if isinstance(blocker := data.get("replay_blocker"), str) and blocker.strip():
        evidence["replay_blocker"] = blocker.strip()
    return plausible, reasons, evidence or None


def _give_concern(ledger: RecordClient, package: Path, key: str, plausible: bool, reasons: str, counted: bool,
                  found: dict[str, Any] | None = None) -> object:
    return ledger.decide_model_concern(package, key, plausible=plausible, reasons=reasons, counted=counted,
                                       **(found or {}))


def _give_request(ledger: RecordClient, package: Path, key: str, accept: bool, reasons: str, counted: bool,
                  found: dict[str, Any] | None = None) -> object:
    return ledger.decide_revision_request(package, key, accept=accept, reasons=reasons, counted=counted)


def _run_chain_prover(ws: Workspace, name: str, package: Path, settings: AgentSettings, request: dict,
                      env: dict[str, str], stop: threading.Event, active: Callable[[], bool]) -> str:
    from .agents.prover import CHAIN_STEPS, model_for

    request_id, tier, expires = request['id'], request['tier'], request['expires']
    if time.time() >= expires:
        return 'The prover ran out of time.'
    directory = ws.work_dir(name) / 'chain-provers' / request_id
    safe_io.make_dir(ws.target_root(name), directory)
    advanced = tier == 'advanced'
    next_poll = 0.0
    assigned = True

    def cancelled() -> bool:
        nonlocal next_poll, assigned
        if stop.is_set() or time.time() >= expires:
            return True
        now = time.monotonic()
        if assigned and now >= next_poll:
            next_poll = now + 1
            assigned = active()
        return not assigned

    cli = replace(settings, checker_role='chain-prover', checker_stage='chain', retries=0, max_wait=0, sketch=False,
                  model=model_for(tier) if settings.agent == 'claude-code' else settings.model,
                  effort='xhigh' if advanced and settings.agent == 'codex' else 'high',
                  read_only=(), on_background=None, on_event=None,
                  cancelled=cancelled)
    scope = {'request_id': request_id, **request['target']}
    models = '\n'.join(f'- `{path}`' for path in request['models'])
    intent = request.get('intent', '')
    overview = f'Step intent (the goal file has the full summary):\n{intent}\n' if intent else ''
    prompt = f"""Prove the assigned refinement-chain goals in Lean.

Read `{request['goal_file']}` only when you need more context. With read_artifact, use find="-- Leaf <relative name>\\n"
to page straight to its section, or find="-- Shared leaf context" for shared declarations.
Inspect the saved models through read_artifact as needed.
{models}
{overview}
For a leaf check, call `{request['check']}` with {json.dumps(scope)} and the relative leaf name.
Start with `{request['next_leaf']}`. Its recorded goal is {json.dumps(request.get('next_goal'), ensure_ascii=False)}.
Follow next_leaf in each reply to try each open leaf once
before revisiting one, starting with the laws and assumptions. Spend at most {request['leaf_seconds']}
seconds per leaf and move on when the error or goal stops changing.
{CHAIN_STEPS}
Use `{request['submit']}` with {json.dumps(scope)} to replay once all leaf proofs are saved.
The driver can also replay a complete draft at the end of your turn. On timeout, the author
gets the open leaves and latest obstacles, with the partial proofs saved in the goal file.
End your turn when the replay succeeds or when there is no useful tactic left to try.
"""
    _say(f"{name}: the driver starts a {tier} chain prover")
    code = run_turn(cli, prompt, TurnFiles(directory / 'prover.log', directory / 'prover.prompt.md'),
                    cwd=directory, package=package, label=f'{name} ({tier} chain prover)', env=env)
    if time.time() >= expires:
        return 'The prover ran out of time.'
    if code:
        return f'The prover turn ended with status {code}.'
    return 'The prover returned with open goals.'


@contextmanager
def _reviews(stage: Stage, ws: Workspace, name: str, ledger: RecordClient, judge: AgentSettings | None,
             env: Callable[[], dict[str, str]], author: AgentSettings | None = None) -> Iterator[None]:
    """While an author turn of ``stage`` on ``name`` runs: watch the checker
    service for the model concern or the abstraction revision request its
    agent raises, have ``judge`` review it (None: review is off, and the
    service says so to the agent), and give the service the verdict, which
    the agent's call is waiting for (`CheckerService.raise_model_concern`,
    `CheckerService.request_abstraction_revision`)."""

    package = stage.package_dir(ws, name)
    chain_author = author if stage.command == 'chain' else None
    if chain_author is not None:
        ledger.client.call(package, 'driver', 'watch_chain_prover', {'enabled': True})
    ghost = isinstance(stage, DirectInferenceStage) and stage.ghost_available(package)
    review_options = {"ghost": True} if ghost and judge is not None else {}
    stop = threading.Event()
    # Verdicts not yet given to the service, by id: one whose recording failed
    # is handed out again and given again, without judging it twice.
    verdicts: dict[str, tuple[bool, str, bool, dict[str, Any] | None]] = {}

    def review(what: str, key: str, judged: Callable[[dict[str, str]], tuple[Any, ...] | None],
               give: Callable[..., object]) -> None:
        if key not in verdicts:
            _say(f"{name}: the judge reviews {what} {key}")
            try:
                verdict = judged(env())
                failure = f"The judge gave no verdict on the {what}"
            except Exception as exc:
                # The agent waits for a verdict: a review that fails is one without a verdict.
                _say(f"{name}: the review of {what} {key} failed: {exc}")
                verdict, failure = None, f"The review of the {what} failed ({exc})"
            # (its answer, its reasons, whether it counts, and a trace the judge handed back)
            verdicts[key] = ((verdict[0], verdict[1], True, verdict[2] if len(verdict) > 2 else None)
                             if verdict is not None else
                             (False, f"{failure} (counted apart from the judge's verdicts); raise it again if it "
                                     "still stands.", False, None))
        give(*verdicts[key])
        del verdicts[key]

    def prover_active(request_id: str) -> bool:
        return bool(ledger.client.call(package, 'driver', 'chain_prover_active',
                                       {'request_id': request_id}, timeout=2)['active'])

    def watch() -> None:
        while True:
            try:
                if chain_author is not None and not stop.is_set():
                    proof = ledger.client.call(package, 'driver', 'take_chain_prover')
                    if proof:
                        try:
                            reason = _run_chain_prover(
                                ws, name, package, chain_author, proof, env(), stop,
                                partial(prover_active, proof['id']))
                        except Exception as exc:
                            _say(f"{name}: the chain prover failed: {exc}")
                            reason = 'The driver could not run the prover.'
                        ledger.client.call(package, 'driver', 'finish_chain_prover',
                                           {'request_id': proof['id'], 'reason': reason})
                        continue
                found = ledger.revision_review(package, stage=stage.command, judge=judge is not None, **review_options)
                concern, request = found.get("concern"), found.get("request")
                if judge is not None and isinstance(concern, dict):
                    key = str(concern.get("id"))
                    review("model concern", key,
                           partial(judge_model_concern, stage, ws, name, concern, found.get("certification"), judge),
                           partial(_give_concern, ledger, package, key))
                    continue
                if judge is not None and isinstance(request, dict):
                    key = str(request.get("id"))
                    if request.get("kind") == ghost_protocol.REVIEW and isinstance(stage, DirectInferenceStage):
                        review("ghost protocol", key,
                               partial(judge_ghost_protocol, stage, ws, name, request, found["evidence"], judge),
                               partial(_give_request, ledger, package, key))
                        continue
                    review("abstraction revision request", key,
                           partial(judge_revision_request, stage, ws, name, request, found.get("evidence") or {},
                                   judge),
                           partial(_give_request, ledger, package, key))
                    continue
            except Exception as exc:
                _say(f"{name}: reviewing the agent's requests failed: {exc}")
            if stop.wait(REVISION_POLL_SECONDS):
                # This thread's connection to the service ends with the turn, not with the run.
                release = getattr(getattr(ledger, "client", None), "release", None)
                if release is not None:
                    release()
                return

    thread = threading.Thread(target=watch, name=f"reviews-{name}", daemon=True)
    thread.start()
    try:
        yield
    except BaseException:
        # The turn ended in error: its judge's turn goes with it, as `stoppable` would stop it, before the join.
        stop.set()
        if thread.is_alive():
            stop_all()
        raise
    finally:
        stop.set()
        thread.join()
        if chain_author is not None:
            ledger.client.call(package, 'driver', 'watch_chain_prover', {'enabled': False})


def _guard(stage: Stage, ws: Workspace, name: str, changed: dict[str, str]) -> Callable[..., int]:
    """Run each agent turn of ``name`` with its problem read-only:
    ``guard(role, run_turn, *args, **kwargs)`` returns the turn's status.

    The problem (the concrete model, its setup and validation profile, and
    their manifest sections) is the checker's record of it, taken at stage
    start (`Stage.record_problem`, `inveil.problem`); the package's copy is
    the agents' to read only. A sandboxed turn may not write its files
    (`Stage.problem_files`). A turn after which the copy differs from the
    record, however it ends, fails with ``FAILED``, whatever the agent's
    status, the copy is put back, and ``changed[name]`` says what it changed:
    the target is rejected. A turn is not started on a protected input that
    is a symlink.

    A sandboxed turn (``args[0]`` the `AgentSettings` of `run_turn`) also gets
    the target's operator directory (`Workspace.operator_root`), made here
    if missing, as a directory it may not write (`AgentSettings.read_only`),
    and the stage's hidden inputs (`Stage.hidden_inputs`) as files it may not
    read (`AgentSettings.hidden`).
    A turn after which another directory stands in its place (srt keeps the
    way to it from being renamed, but an older srt on Linux did not) fails the
    same way, and the impostor is renamed aside, so that no later stage reads
    its notes.
    """

    def guarded(role: str, turn: Callable[..., int], /, *args: Any, **kwargs: Any) -> int:
        package = stage.package_dir(ws, name)
        operator: tuple[Path, Path, tuple[int, int]] | None = None
        if args and isinstance(args[0], AgentSettings) and args[0].sandbox:
            root, directory = ws.base_root(name), ws.operator_root(name)
            try:
                operator = (root, directory, safe_io.make_dir(root, directory))
            except OSError as error:
                changed[name] = f"BLOCKED the operator directory {directory}: {error}; {role} not started"
                _say(f"{name}: {changed[name]}")
                return FAILED
            fixed = (package / "inference.json",) if ws.opts.get("given_invariant") else ()
            args = (replace(args[0], read_only=(directory, *fixed, *stage.problem_files(package)),
                            hidden=stage.hidden_inputs(package)), *args[1:])
        if args and isinstance(args[0], AgentSettings) and ws.opts.get("given_invariant"):
            # A given-invariant run compares one agent's proof work with the other prover's: no subagents.
            args = (replace(args[0], subagents=False), *args[1:])
        unsafe = stage.unsafe_inputs(package)
        if unsafe:
            changed[name] = f"BLOCKED {', '.join(unsafe)} must be regular files, not symlinks; {role} not started"
            _say(f"{name}: {changed[name]}")
            return FAILED
        try:
            stage.problem_turn(package)
        except TurnRunning as exc:
            changed[name] = f"BLOCKED {exc}; {role} not started"
            _say(f"{name}: {changed[name]}")
            return FAILED
        replaced = False
        from .debug_runtime import enabled as debug_enabled
        from .debug_runtime import event as debug_event

        began = time.time()
        recording = debug_enabled()
        usage_before = 0
        if recording and len(args) > 2:
            try:
                usage_before = len(json.loads(args[2].usage.read_text()).get("turns", []))
            except (OSError, ValueError, AttributeError):
                pass
        debug_event("agent_start", target=name, stage=stage.command, role=role,
                    package=package, sandbox=bool(args and getattr(args[0], "sandbox", False)),
                    resume=kwargs.get("resume", False))
        try:
            status = turn(*args, **kwargs)
        finally:
            usage = {}
            if recording and len(args) > 2:
                try:
                    from .agents.usage import compose

                    added = json.loads(args[2].usage.read_text()).get("turns", [])[usage_before:]
                    usage = compose(added) if added else {}
                except (OSError, ValueError, AttributeError):
                    pass
            debug_event("agent_end", target=name, stage=stage.command, role=role,
                        package=package, wall_seconds=time.time() - began, usage=usage)
            restored = stage.problem_diverged(package)
            if restored:
                changed[name] = (f"the {role} turn changed {', '.join(restored)}, which are {READ_ONLY}; "
                                 "restored, and the output is rejected")
                _say(f"{name}: RESTORED {', '.join(restored)}, which the {role} turn changed. They are "
                     f"{READ_ONLY}; the turn is rejected.")
            if operator is not None:
                replaced = _operator_replaced(name, role, *operator, changed)
        return FAILED if restored or replaced else status

    return guarded


def _operator_replaced(name: str, role: str, root: Path, directory: Path, before: tuple[int, int],
                       changed: dict[str, str]) -> bool:
    """Whether something other than the operator directory made before the
    turn stands at its path now; if so, rename it aside and reject the turn.
    A directory that is simply gone is not: the next turn makes it again."""

    try:
        now = safe_io.dir_identity(root, directory)
    except OSError:
        now = None if not (directory.exists() or directory.is_symlink()) else (-1, -1)
    if now is None or now == before:
        return False
    aside = f"{directory.name}.replaced-{time.strftime('%Y%m%d-%H%M%S')}-{uuid.uuid4().hex[:6]}"
    try:
        safe_io.rename_aside(root, directory, aside)
        moved = f"moved to {directory.with_name(aside)}"
    except OSError as error:
        moved = f"could not be moved aside ({error}); remove it before the next run"
    changed[name] = (f"the operator directory {directory} was replaced during the {role} turn; the impostor "
                     f"was {moved}, and the output is rejected")
    _say(f"{name}: WARNING: {changed[name]}. If you replaced it yourself, move your notes back.")
    return True


def _review_rounds(stage: Stage, options: StageOptions) -> int:
    if not isinstance(stage, Reviewed):
        return 0
    return stage.review_rounds if options.judge_rounds is None else options.judge_rounds


def _progress(stage: Stage, ws: Workspace, options: StageOptions, name: str) -> RunProgress:
    command = 'abstract' if options.revise else stage.command
    resume = shlex.join(['inveil', command, *options.flags(resume=True),
                         *(['--revise'] if options.revise else []), *options.names])
    if ws.run_dir is not None:
        resume = shlex.join(['env', f'{RUN_DIR_ENV}={ws.run_dir}']) + ' ' + resume
    progress = RunProgress(ws.target_root(name), stage.turn_files(ws, name).log.with_suffix('.run.json'),
                           stage=stage.command, target=name, resume=resume)
    progress.value.update(goal_framing_off=options.goal_framing_off,
                          smt_premise_selection_off=options.smt_premise_selection_off)
    return progress


def _run_turns(
    stage: Stage,
    ws: Workspace,
    settings: AgentSettings,
    options: StageOptions,
    reviews: dict[str, DialogueOutcome] | None = None,
    ledger: RecordClient | None = None,
    changed: dict[str, str] | None = None,
) -> dict[str, int]:
    """Each target's turns; its exit status. ``changed`` collects, per target,
    why a turn's output is rejected for the protected inputs (`_guard`)."""

    settings = replace(settings, checker_stage=stage.command)
    quota_gone = threading.Event()
    changed = {} if changed is None else changed
    rounds = _review_rounds(stage, options)
    # Review is off with --judge-rounds=0: an abstraction revision request then stands as filed.
    revision_judge = _judge_settings(settings, options) if options.judge_rounds != 0 else None

    def turn_env() -> dict[str, str]:
        # The checker reads the check's time limit; the run id marks the turn's records.
        return {
            **os.environ,
            CHECK_MINUTES_ENV: f"{options.check_minutes:g}",
            INVARIANT_MINUTES_ENV: f"{options.invariant_minutes:g}",
            STAGE_RUN_ENV: uuid.uuid4().hex,
        }

    def perform(name: str, progress: RunProgress, saved: dict) -> int:
        if stop_requested():
            return INTERRUPTED
        if quota_gone.is_set():
            _say(f"{name}: not started; the provider's rate limit was reached")
            return RATE_LIMITED
        if options.recheck:
            _say(f"{name}: --recheck: no agent turn; the stage's check runs on its output as it is")
            return 0
        files = stage.turn_files(ws, name)
        package = stage.package_dir(ws, name)
        package.mkdir(parents=True, exist_ok=True)
        if ledger is not None:
            try:
                ledger.client.call(package, "driver", "set_stage", {"stage": stage.command})
            except Exception as exc:
                if not isinstance(stage, AbstractionStage):
                    raise
                # Fail closed: without it, the authors' checks would run under another stage's limits.
                _say(f"{name}: could not set the checker's stage budget policy: {exc}")
                return FAILED
        protected = _guard(stage, ws, name, changed)
        # An earlier run's report describes no problem of this one.
        report_file = ws.work_dir(name) / TOOL_PROBLEM_FILE
        safe_io.unlink(ws.target_root(name), report_file)
        began = time.time()

        def tool_problem() -> dict[str, Any] | None:
            """The tool problem the author reported in this stage (`report_tool_problem`), which ends
            it; None when it reported none, or the stage's final check already holds: such a stage is
            accepted as usual."""
            if ledger is None:
                return None
            try:
                found = next((record for record in ledger.records(package, kind=TOOL_PROBLEM_KIND)
                              if record.get("finished_at", 0) >= began), None)
                return None if found is None or stage.final_holds(ledger, package) else found
            except Exception as exc:
                _say(f"{name}: could not read the tool problem reports: {exc}")
                return None

        # The checker records disproofs from certified traces and judge-reviewed replay blockers.
        certifying = ledger is not None
        # On a child target, the original's: an abstraction's child, whose model has more behaviour,
        # never disproves it.
        original = ws.base_root(name) / OUTPUT_DIR / "inference" if options.level else package

        def disproved() -> bool:
            assert ledger is not None
            try:
                return bool(ledger.certification_status(original).get("disproof"))
            except Exception as exc:
                _say(f"{name}: could not read the certification status: {exc}")
                return False

        def guard(role, turn, *args, **kwargs):
            if stop_requested():
                return INTERRUPTED
            if run_budget.expired():
                return OUT_OF_TIME
            if certifying and (package / "inference.json").is_file() and disproved():
                return DISPROVED
            progress.session = args[2].session
            progress.save(role=role, state='running')
            if role == "author" and ledger is not None and args and isinstance(args[0], AgentSettings):
                # A prover or background command that ends wakes the author's review wait.
                args = (replace(args[0], on_background=partial(_background_call, ledger, package)), *args[1:])
            report = None
            # Each submission, including a judge-requested revision, gets one
            # protected repair turn before an elaboration failure ends it.
            for attempt in range(2):
                reviewing = (_reviews(stage, ws, name, ledger, revision_judge, turn_env,
                                      args[0] if args and isinstance(args[0], AgentSettings) else None)
                             if role == "author" and ledger is not None else nullcontext())
                with reviewing:
                    status = protected(role, turn, *args, **kwargs)
                report = tool_problem() if role == "author" and status == 0 else None
                if (report is not None or status != 0 or role != "author"
                        or not isinstance(stage, AbstractionStage) or ledger is None):
                    break
                if run_budget.expired():
                    return OUT_OF_TIME
                _say(f"{name}: running the bounded submission checks")
                try:
                    problem = stage.submit(ledger, package, run_basic=rounds > 0)
                except SubmissionOutOfTime:
                    return OUT_OF_TIME
                if problem is None:
                    break
                if attempt:
                    _say(f"{name}: the submitted models still do not elaborate: {problem}")
                    return FAILED
                _say(f"{name}: the submitted models do not elaborate; asking the author to fix them")
                kwargs = {**kwargs, "resume": True, "follow_up": stage.models_follow_up(package, problem)}
            if certifying and status != INTERRUPTED and (package / "inference.json").is_file() and disproved():
                return DISPROVED
            if role == "author" and status == 0 and ws.opts.get("given_invariant"):
                if counterexample_report(package) is not None:
                    return GIVEN_NOT_INDUCTIVE
            if report is not None:
                # The stage ends here: the report, printed and written for the operator.
                text = render(report, stage=stage.command, target=name)
                safe_io.write_text(ws.target_root(name), report_file, text)
                _say(f"{name}: the author reported a tool problem; the stage ends here, not established "
                     f"(report: {report_file})")
                print(text, flush=True)
                return TOOL_PROBLEM
            return status

        resume_review = saved.get('review') if saved.get('phase') == 'review' else None
        continuing = options.resume and files.session.is_file()
        if not continuing and not options.review_only and not resume_review:
            stage.before_fresh_turn(ws, name)
        dialogue = resume_review.get('dialogue') if resume_review else uuid.uuid4().hex
        prompt = stage.build_prompt(ws, name)
        # A stage with a criterion fixes it between two author turns, once per checker service (or again).
        criterion_stage = stage if isinstance(stage, CriterionStage) else None
        given = _given_criterion(stage, options, ws.targets, name)
        needs_criterion = False
        if criterion_stage is not None and ledger is not None and not resume_review:
            active = _active_criterion(criterion_stage, ledger, package)
            # The operator's criterion is never ignored for a recorded one: it is recorded in its place.
            replaced = False
            if active is not None and given is not None and \
                    _criterion_sha(given) != _criterion_sha(active.get("criterion")):
                _say(f"{name}: the given criterion replaces the recorded one (run {active.get('run_id')})")
                replaced = True
            needs_criterion = criterion_stage.renews_criterion(options.revise) or active is None or replaced
        first_prompt = (prompt + criterion_stage.models_note(package) if criterion_stage and needs_criterion
                        else prompt)
        if resume_review:
            _say(f"{name}: resuming review round {resume_review['round']} ({resume_review['phase']})")
            status = 0
        elif options.review_only and rounds:
            _say(f"{name}: reviewing the existing output (no author turn first)")
            status = 0
            if isinstance(stage, AbstractionStage) and ledger is not None:
                try:
                    problem = stage.submit(ledger, package)
                except SubmissionOutOfTime:
                    problem, status = None, OUT_OF_TIME
                if problem is not None:
                    _say(f"{name}: the submitted models do not elaborate: {problem}")
                    return FAILED
        else:
            _say(f"{name}: {'resuming' if continuing else 'starting'} {settings.agent} (log: {files.log})")
            status = guard(
                "author",
                run_turn,
                settings,
                first_prompt,
                files,
                cwd=ws.target_root(name),
                package=package,
                resume=options.resume,
                note=stage._guidance(ws, name),
                label=name,
                env=turn_env(),
            )
            _say(f"{name}: agent finished with status {status}")
        if status == 0 and needs_criterion:
            assert ledger is not None and criterion_stage is not None
            status = _criterion_step(criterion_stage, name=name, package=package, ledger=ledger, guard=guard,
                                     settings=settings, judge=_judge_settings(settings, options) if rounds else None,
                                     given=given, files=files, prompt=prompt, cwd=ws.target_root(name),
                                     work_dir=ws.work_dir(name), env=turn_env, author_turns=not options.review_only,
                                     minutes={"check_minutes": options.check_minutes},
                                     check_seconds=DEFAULT_COMPILE_MINUTES * 60)
            _say(f"{name}: criterion step finished with status {status}")
        if status == 0 and rounds and isinstance(stage, Reviewed) and (
                resume_review or not _handoff_failures(stage, ws, [name], ledger)):
            outcome = run_dialogue(
                stage,
                name=name,
                package=package,
                work_dir=ws.work_dir(name),
                author_files=files,
                author_prompt=prompt,
                author_settings=settings,
                judge_settings=_judge_settings(settings, options),
                cwd=ws.target_root(name),
                rounds=rounds,
                env=turn_env,
                say=_say,
                handoff_ok=lambda: not _handoff_failures(stage, ws, [name], ledger),
                ledger=ledger,
                dialogue=dialogue,
                experiment_minutes=options.experiment_minutes,
                experiment_budget=options.experiment_budget,
                guard=guard,
                resume=resume_review,
                save_state=progress.review,
            )
            if reviews is not None:
                reviews[name] = outcome
            status = outcome.author_status
        # While the run has time, a turn that ended without the stage's final check holding continues, with
        # the newest result, the time left and the stages ahead (`Stage.stage_end`); a stage with a
        # certificate first has the driver run the layer's check when every goal has an entry.
        # After a continued turn that changed no file, ran no check and tried no proof.
        idle_until: float | None = None
        while CONTINUE_STAGES and status == 0 and ledger is not None and not resume_review and not options.review_only:
            if stop_requested() or run_budget.expired():
                break
            if idle_until is not None:
                rest = run_budget.left()
                if rest is not None and rest - max(0.0, idle_until - time.time()) < IDLE_FOLLOW_UP_SECONDS:
                    _say(f"{name}: the continued turn changed nothing, ran no check and tried no proof, and too "
                         f"little time would be left after waiting {IDLE_FOLLOW_UP_SECONDS / 60:.0f} min; "
                         "the stage ends")
                    status = OUT_OF_TIME
                    break
                _say(f"{name}: the continued turn changed nothing, ran no check and tried no proof; the next one "
                     f"waits until {IDLE_FOLLOW_UP_SECONDS / 60:.0f} min after it ended")
                while time.time() < idle_until and not stop_requested():
                    time.sleep(min(5.0, idle_until - time.time()))  # a stop request ends the wait within 5 s
                if stop_requested():
                    break
            # The driver's checks at the stage end end by the run's deadline. Each proves every certificate
            # entry again, none taken from a record: one Lean run of a gate's limit (`GATE_RUN_SECONDS`).
            def limit() -> float:
                rest = run_budget.left()
                return GATE_RUN_SECONDS if rest is None else min(GATE_RUN_SECONDS, rest)

            shown = stage.stage_end(ledger, package, left=run_budget.describe(run_budget.left()),
                                    ahead=run_budget.ahead(), seconds=limit)
            if shown is None:
                break
            _say(f"{name}: its final check does not hold; the session continues "
                 f"({run_budget.describe(run_budget.left())} left)")
            before = _footprint(ledger, package)
            status = guard("author", run_turn, settings, prompt, files, cwd=ws.target_root(name), package=package,
                           resume=True, follow_up=shown, label=name, env=turn_env())
            idle = before is not None and _footprint(ledger, package) == before
            idle_until = time.time() + IDLE_FOLLOW_UP_SECONDS if idle else None
            _say(f"{name}: the continued turn finished with status {status}")
        if status in (TOOL_PROBLEM, GIVEN_NOT_INDUCTIVE):
            # No continuation above: the report is what the author leaves.
            return status
        if run_budget.expired() or status == OUT_OF_TIME:
            # The driver stopped the turn at the deadline; what the author wrote to its files stays.
            _say(f"{name}: the run's total time is up")
            return OUT_OF_TIME
        if status == RATE_LIMITED:
            quota_gone.set()
        if certifying and status != INTERRUPTED and disproved():
            _say(f"{name}: a model concern disproved the target")
            return DISPROVED
        return status

    def one(name: str) -> int:
        files = stage.turn_files(ws, name)
        progress = _progress(stage, ws, options, name)
        resume = progress.value['resume_command']
        saved = progress.load() if options.resume else {}
        progress.value.update(saved)
        progress.session = files.session
        if not saved.get('review'):
            progress.save(phase='author', role='author', state='running')
        try:
            status = perform(name, progress, saved)
        except BaseException as error:
            if stop_requested() or isinstance(error, (KeyboardInterrupt, SystemExit)):
                progress.interrupt(error)
                _say(f"{name}: interrupted at {progress.path}; resume: {resume}")
            else:
                progress.fail(error)
            raise
        if status == INTERRUPTED or stop_requested():
            progress.interrupt()
            _say(f"{name}: interrupted at {progress.path}; resume: {resume}")
            return INTERRUPTED
        progress.save(state='completed' if status == 0 else 'failed', status=status)
        return status

    statuses: dict[str, int] = {}
    with stoppable():
        if options.parallel == 1 or len(ws.targets) == 1:
            for name in ws.targets:
                statuses[name] = one(name)
            return statuses
        pool = ThreadPoolExecutor(max_workers=options.parallel)
        try:
            futures = {pool.submit(one, name): name for name in ws.targets}
            for future in as_completed(futures):
                status = future.result()
                statuses[futures[future]] = status
                if status == INTERRUPTED:
                    stop_all()
                    close = (getattr(ledger.client, 'shutdown', None) or getattr(ledger.client, 'close', None)
                             if ledger is not None else None)
                    if close is not None:
                        close()
                    break
        except BaseException:
            # The pool waits for its threads on shutdown; end their agents first.
            stop_all()
            close = (getattr(ledger.client, 'shutdown', None) or getattr(ledger.client, 'close', None)
                     if ledger is not None else None)
            if close is not None:
                close()
            raise
        finally:
            pool.shutdown(wait=True, cancel_futures=True)
    return statuses
