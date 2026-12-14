"""Run a temporal validation profile or check symbolic proofs on the recorded model."""

from __future__ import annotations

import json
import math
import re
import tempfile
import textwrap
import time
from collections.abc import Collection, Sequence
from pathlib import Path
from subprocess import CompletedProcess

from . import goal_text, lemma_library, problem, proof_attempt, proof_beam, run_budget
from .inductive import materialize_model
from .inference import InferenceManifest
from .lake_setup import lean_command
from .lean import VeilTimeoutError, module_path_env, repository_root, run_command
from .lean_policy import strip_comments, temporal_proofs
from .manifest import ManifestError

PROOFS_FILE = "temporal-proofs.json"
THEOREM_PROOFS = "theorem-goal-proofs.json"


def submission_file(refinement: bool, theorems: bool) -> str:
    from .refinement_goal import PROOFS_FILE as refinement_proofs
    if refinement:
        return refinement_proofs
    return THEOREM_PROOFS if theorems else PROOFS_FILE

def resolve_files(package: Path, submission: bytes, filename: str = PROOFS_FILE) -> bytes:
    """``submission`` (a proof file's bytes) with each goal given as ``{"file": "<path>"}`` replaced by that
    file's text (`ProofWorkspace.source_file`: a .lean file of the agent's in the package), so that a body
    from a file is checked, and bound by its digest, exactly as the same text inline. Bytes that are not a
    JSON object, or that name no file, come back unchanged."""
    from .proof_workspace import ProofWorkspace

    try:
        proposals = json.loads(submission)
    except ValueError:
        return submission
    if not isinstance(proposals, dict) or not any(isinstance(body, dict) for body in proposals.values()):
        return submission
    workspace = ProofWorkspace(package)
    resolved = {}
    for goal, body in proposals.items():
        if isinstance(body, dict):
            if set(body) != {"file"}:
                raise ManifestError(f'{filename}: {goal} is a tactic body or {{"file": "<path>"}}')
            try:
                body = workspace.source_file(body["file"], f"{filename}: {goal}")
            except ValueError as exc:
                raise ManifestError(str(exc)) from None
        resolved[goal] = body
    return json.dumps(resolved, ensure_ascii=False).encode()


RESULT_FILE = "temporal-result.json"

_SELECTION = re.compile(r"#temporal_check\s*((?:\[[^\[\]\n]+\]\s*)+)")
_VERIFY_ONLY = re.compile(r"(?m)^[ 	]*temporal\s*\(\s*only\s*:=\s*verify\s*\)\s*\[([^\[\]]+)\]")
_CHECKED = re.compile(r"No liveness violation \(checked (\d+) properties,")
_UNSUPPORTED = re.compile(r"unsupported axioms:\s*\[([^\]]*)\]")
_BODY_LINE = 4  # inductive guard, set_option, prove_temporal_by, then the first tactic line
#: A body line that is only `set_option <name> <value> in`. In the run of them that opens a body, those
#: that set a resource limit also wrap the declaration: Veil's module sets `maxHeartbeats` for the whole
#: declaration, and a tactic-level `set_option` cannot raise that limit. Other options
#: (`veil.temporal.moduleAtoms`, ...) stay in the body: they must not change the declared statement.
_OPTION_LINE = re.compile(r"[ \t]*set_option[ \t]+([\w.]+)[ \t]+[^\s-][^\s]*[ \t]+in[ \t]*")
_LIMIT_OPTIONS = frozenset({"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats",
                            "synthInstance.maxSize"})
#: The least `maxHeartbeats` a body's declaration gets: the model's own value when higher (or none,
#: `0`), and a body's opening `set_option maxHeartbeats N in` in its place (`TryProof.lean`).
BODY_HEARTBEATS = 10_000_000
#: What `inveil_measured` reports at each top-level step of a body: heartbeats used, in
#: `maxHeartbeats` units, and whether the budget ran out in it.
_STEP = re.compile(r"inveil_step (\d+) (ok|ran_out|failed)")
_HEARTBEATS = re.compile(r"maximum number of heartbeats \((\d+)\)")
#: The most steps a failed attempt lists by their heartbeats.
STEP_LIMIT = 5
AUDIT_CONFIRMED = "inveil: temporal proof axiom audit passed"


def _goals(manifest: InferenceManifest) -> tuple[str, ...]:
    if not manifest.temporal_goals:
        raise ManifestError("inference.json declares no concrete.temporal goals")
    return manifest.temporal_goals


def _run(source: str, timeout: int, *, root: Path | None = None) -> CompletedProcess[str]:
    project = root or repository_root()
    deadline = run_budget.deadline()
    if deadline is not None:
        timeout = min(timeout, math.ceil(deadline - time.time()))
    if timeout <= 0:
        raise VeilTimeoutError("no time left to check temporal goals")
    with tempfile.TemporaryDirectory(prefix="inveil-temporal-") as directory:
        stage = Path(directory)
        staged = stage / "Temporal.lean"
        staged.write_text(source, encoding="utf-8")
        end = time.monotonic() + timeout
        argv, env = lean_command(staged, root=project, timeout=timeout)
        remaining = math.ceil(end - time.monotonic())
        if remaining <= 0:
            raise VeilTimeoutError("time limit expired while preparing temporal checking")
        return run_command(argv, cwd=project, env=env, timeout=remaining, confine=[stage])


def _proposals(goals: tuple[str, ...], submission: bytes, filename: str = PROOFS_FILE) -> dict[str, str]:
    """Validated and dedented tactic bodies, one for every declared goal."""

    proposals = json.loads(submission)
    if not isinstance(proposals, dict) or set(proposals) != set(goals):
        raise ManifestError(f"{filename} must give exactly these goals: {', '.join(goals)}")
    found: dict[str, str] = {}
    for goal in goals:
        body = proposals[goal]
        if not isinstance(body, str) or not body.strip():
            raise ManifestError(f"{filename}: {goal} needs a tactic body")
        body = textwrap.dedent(body).strip("\n")
        if any(ord(char) < 32 and char not in "\n\t" for char in body):
            raise ManifestError(f"{filename}: invalid control character in {goal}")
        errors = temporal_proofs(body, f"{filename}:{goal}")
        if errors:
            raise ManifestError("\n".join(errors))
        found[goal] = body
    return found


def _attempt_text(built: proof_attempt.Built, goal: str, body: str, *, refinement: bool = False,
                  theorem: bool = False) -> tuple[str, int, int]:
    """A small cached-model attempt and its line offsets.

    The body is source, not a quoted string: Lean's positions and local
    ``set_option`` scopes therefore point into the user's text directly.
    """

    statement = (f"theorem inveil_refinement_proof : _root_.{goal}.ProofObligation := by" if refinement
                 else f"prove_temporal_by [{goal}]")
    if theorem:
        statement = f"prove_theorem_goal_by [{goal}]"
    guard = "" if theorem else "#harness_require_temporal_inductive"
    # On the line of the checker's own option, so that every body line keeps its number.
    limits = "".join(f"{option} " for option in _limit_options(body))
    command = (f"{guard}\n"
               f"inveil_heartbeats_at_least {BODY_HEARTBEATS} in {limits}set_option veil.smt.trust false in\n"
               f"{statement} inveil_measured\n"
               + textwrap.indent(body, "  "))
    source, offset = proof_attempt.attempt_text(
        built.environment, [module.name for module in built.modules()], command,
        attributes=built.attributes,
        audit_end=f"#harness_audit_new_confirmed {json.dumps(AUDIT_CONFIRMED)}")
    return source, offset, len(command.splitlines())


def _limit_options(body: str) -> list[str]:
    """The resource-limit options among the ``set_option … in`` lines that open ``body``. They stay
    in the body too, where they are harmless."""

    found: list[str] = []
    for row in body.splitlines():
        match = _OPTION_LINE.fullmatch(row)
        if not match:
            break
        if match.group(1) in _LIMIT_OPTIONS:
            found.append(row.strip())
    return found


def _run_attempt(source: str, built: proof_attempt.Built, *, root: Path, end: float,
                 offset: int, lines: int, beam: proof_beam.BeamAttempts) -> list[dict]:
    return beam.messages(source, root=root, end=end, env=module_path_env(*built.folders()),
                         offset=offset, goal_lines=lines, timing={})


def _body_messages(messages: Sequence[dict], goal: str, label: str = "temporal proof") -> list[dict]:
    """Relocate the attempt's diagnostics to the body and explain rejected axioms."""

    found: list[dict] = []
    for original in messages:
        message = dict(original)
        line = message.get("line")
        message["line"] = line - _BODY_LINE + 1 if isinstance(line, int) and line >= _BODY_LINE else None
        match = _UNSUPPORTED.search(message["text"])
        if match:
            names = [name.strip() for name in match.group(1).split(",") if name.strip()]
            if names:
                message["text"] = "; ".join(f"{label} {goal} depends on {name}" for name in names)
        found.append(message)
    return found


def _steps(messages: Sequence[dict]) -> tuple[list[dict], list[dict]]:
    """The body's top-level steps as `inveil_measured` reports them, and the other messages."""

    steps: list[dict] = []
    rest: list[dict] = []
    for message in messages:
        match = _STEP.fullmatch(message["text"].strip()) if message["severity"] == "info" else None
        if match is None:
            rest.append(message)
        else:
            steps.append({"line": message.get("line"), "column": message.get("column"),
                          "heartbeats": int(match.group(1)), "status": match.group(2)})
    return steps, rest


def _heartbeats(errors: list[dict], steps: Sequence[dict], body: str) -> dict | None:
    """Where a heartbeat timeout happened, and the body's costliest steps. Lean reports the timeout
    where the exhausted `whnf` ran, which can be the declaration rather than a body line: it is then
    placed at the step that was running (the budget counts from the declaration's start, so that step
    is where it ran out, not necessarily the costliest)."""

    limits = [int(match.group(1)) for error in errors if (match := _HEARTBEATS.search(error["text"]))]
    if not limits:
        return None
    ran_out = next((step for step in steps if step["status"] == "ran_out" and isinstance(step["line"], int)), None)
    for error in errors:
        if not _HEARTBEATS.search(error["text"]) or isinstance(error.get("line"), int):
            continue
        if ran_out is not None:
            error["line"], error["column"] = ran_out["line"], ran_out["column"]
            error["text"] += ("\n\nThe budget ran out during this step; it counts from the declaration's start. "
                              "The heartbeats of the costliest steps are in `heartbeats`.")
        else:
            error["text"] += ("\n\nThe budget ran out after the body's last step, while Lean completed the "
                              "declaration. The heartbeats of the costliest steps are in `heartbeats`.")
    rows = body.splitlines()
    costliest = sorted((step for step in steps if isinstance(step["line"], int)),
                       key=lambda step: -step["heartbeats"])[:STEP_LIMIT]
    listed = []
    for step in costliest:
        item = {"line": step["line"], "heartbeats": step["heartbeats"]}
        if 1 <= step["line"] <= len(rows) and (source := rows[step["line"] - 1].strip()):
            item["source"] = goal_text.preview(source, chars=120)
        listed.append(item)
    return {"limit": max(limits), "used": sum(step["heartbeats"] for step in steps), "steps": listed}


def _trace_before(body: str, line: int) -> str:
    """Insert a checker-owned ``trace_state`` immediately before a body line."""

    rows = body.splitlines()
    # After the opening options: a line before them would end the run that wraps the declaration.
    opening = next((i for i, row in enumerate(rows) if not _OPTION_LINE.fullmatch(row)), len(rows))
    index = min(max(line - 1, opening if _limit_options(body) else 0, 0), len(rows))
    matched = re.match(r"\s*", rows[index] if index < len(rows) else "")
    assert matched is not None
    indent = matched.group(0)
    rows.insert(index, indent + "trace_state")
    return "\n".join(rows)


#: The most goal states one attempt shows by default: one per distinct `trace_state` line.
TRACE_LIMIT = 4


def _brief(message: dict, body: str, show: Collection[str] | str) -> dict:
    """One message as ``try_proof`` shows it: its place in the body and its compacted text."""

    brief = {key: message[key] for key in ("line", "column", "count", "lines") if key in message}
    rows = body.splitlines()
    if isinstance(line := message.get("line"), int) and 1 <= line <= len(rows):
        if source := rows[line - 1].strip():
            brief["source"] = goal_text.preview(source, chars=160)
    brief["text"] = goal_text.compact(message["text"], proof=body, show=show, fold=show != "all")
    return brief


def _compact(messages: Sequence[dict], body: str, *, limit: int,
             show: Collection[str] | str = ()) -> tuple[list[dict], int]:
    """Deduplicate and fold Lean messages as ``try_proof`` does; ``show="all"`` keeps every one in full."""

    collapsed, _ = goal_text.collapse(list(messages))
    texts = [message["text"] for message in collapsed]
    indices = list(range(len(collapsed))) if show == "all" else goal_text.priority(texts, limit)
    return [_brief(collapsed[index], body, show) for index in indices], len(collapsed) - len(indices)


def _trace_states(messages: Sequence[dict], body: str, show: Collection[str] | str) -> tuple[list[dict], int]:
    """The first goal state at each distinct body line, the first `TRACE_LIMIT` of them, and how many
    states are left out: further lines, and further states at a shown line."""

    collapsed, _ = goal_text.collapse(list(messages))
    if show == "all":
        return [_brief(message, body, show) for message in collapsed], 0
    first: dict[object, dict] = {}
    for message in collapsed:
        first.setdefault(message.get("line"), message)
    chosen = list(first.values())[:TRACE_LIMIT]
    return [_brief(message, body, show) for message in chosen], len(collapsed) - len(chosen)


def _abbreviate(*groups: list[dict]) -> dict[str, str]:
    """Name the long subterms repeated across these messages' texts (`goal_text.abbreviate`), in
    place, and return what each name stands for."""

    messages = [message for group in groups for message in group]
    texts, legend = goal_text.abbreviate([message["text"] for message in messages])
    for message, text in zip(messages, texts, strict=True):
        message["text"] = text
    return legend


def _goal_state(messages: Sequence[dict], body: str, line: int, show: Collection[str] | str) -> list[dict]:
    """One compact goal state from a trace attempt."""

    states = [message for message in messages
              if message.get("severity") == "info" and goal_text.has_target(message["text"])]
    if not states:
        return []
    state = dict(states[0])
    state["line"] = line
    return [_brief(state, body, show)]


def _attempt(built: proof_attempt.Built, goal: str, body: str, *, root: Path, end: float,
             beam: proof_beam.BeamAttempts, show: Collection[str] | str = (), refinement: bool = False,
             theorem: bool = False) -> dict:
    """Check one body and, on failure, obtain the goal before its first error."""

    start = time.monotonic()
    if start >= end:
        return {"goal": goal, "proved": False, "timed_out": True, "seconds": 0}
    def diagnostics_for(tactics: str) -> list[dict]:
        source, offset, lines = _attempt_text(built, goal, tactics, refinement=refinement, theorem=theorem)
        return _body_messages(_run_attempt(source, built, root=root, end=end, offset=offset, lines=lines, beam=beam),
                              goal, "theorem_goal" if theorem else "temporal proof")

    try:
        steps, messages = _steps(diagnostics_for(body))
    except TimeoutError:
        return {"goal": goal, "proved": False, "timed_out": True,
                "seconds": round(time.monotonic() - start, 1)}
    # Too large for Beam: the messages came from batch Lean (`proof_beam.batch_messages`), which says so.
    cut = next((message["text"] for message in messages if message.get("kind") == "outputLimit"), None)
    messages = [message for message in messages if message.get("kind") != "outputLimit"]
    errors = [message for message in messages if message["severity"] == "error"]
    heartbeats = _heartbeats(errors, steps, body)
    sorry = any(message.get("kind") == "hasSorry" for message in messages)
    audit_confirmed = any(message["severity"] == "info" and message.get("line") is None
                          and message["text"] == AUDIT_CONFIRMED for message in messages)
    if not errors and not sorry and not audit_confirmed:
        errors = [{"severity": "error", "line": None, "column": None, "kind": "",
                   "text": "temporal proof axiom audit did not report completion"}]
    raw_states = [message for message in messages
                  if message["severity"] == "info" and goal_text.has_target(message["text"])]
    states, omitted_states = _trace_states(raw_states, body, show)
    at = next((message["line"] for message in errors if isinstance(message.get("line"), int)), None)
    # The axiom audit reports a bare placeholder after the declaration, outside the body.
    if at is None and sorry and body.strip() == "sorry":
        at = next(i for i, row in enumerate(body.splitlines(), 1) if row.strip())
    if at is not None and not states:
        for line in dict.fromkeys((at, 1)):
            if time.monotonic() >= end:
                break
            try:
                states = _goal_state(_steps(diagnostics_for(_trace_before(body, line)))[1], body, line, show)
            except (proof_beam.BeamError, TimeoutError):
                break
            if states:
                break
    compact_errors, omitted = _compact(errors, body, limit=2, show=show)
    warnings = [message for message in messages if message["severity"] == "warning"]
    compact_warnings, omitted_warnings = _compact(warnings, body, limit=1, show=show)
    legend = _abbreviate(compact_errors, states, compact_warnings) if show != "all" else {}
    result = {"goal": goal, "proved": not errors and not sorry and audit_confirmed,
              "audit_confirmed": audit_confirmed, "sorry": sorry,
              "seconds": round(time.monotonic() - start, 1),
              "errors": compact_errors, "goal_states": states, "warnings": compact_warnings}
    if heartbeats is not None:
        result["heartbeats"] = heartbeats
    if omitted:
        result["omitted_errors"] = omitted
    if legend:
        result["abbreviations"] = legend
    if omitted_states:
        result["omitted_goal_states"] = omitted_states
    if omitted_warnings:
        result["omitted_warnings"] = omitted_warnings
    if cut is not None:
        result["output_limit"] = cut
    return result


def diagnostics(attempts: Sequence[dict]) -> str:
    """A concise human-readable summary for stage prompts and reports."""

    out: list[str] = []
    for attempt in attempts:
        if attempt.get("proved"):
            continue
        goal = attempt["goal"]
        label = attempt.get("kind", "temporal proof")
        if attempt.get("timed_out"):
            out.append(f"{goal}: {label} attempt timed out")
        if attempt.get("sorry"):
            out.append(f"{goal}: {label} uses `sorry`")
        for error in attempt.get("errors", []):
            where = f" body line {error['line']}" if error.get("line") else ""
            repeat = f" (repeated {error['count']} times)" if error.get("count", 1) > 1 else ""
            out.append(f"{goal}{where}: {error['text']}{repeat}")
        for state in attempt.get("goal_states", []):
            where = f" at body line {state['line']}" if state.get("line") else ""
            out.append(f"{goal} goal{where}:\n{state['text']}")
        if heartbeats := attempt.get("heartbeats"):
            costs = "; ".join(f"line {step['line']}: {step['heartbeats']}" for step in heartbeats["steps"])
            out.append(f"{goal} heartbeats (limit {heartbeats['limit']}, used {heartbeats['used']}): {costs}")
        if legend := attempt.get("abbreviations"):
            out.append(f"{goal} abbreviations:\n" + "\n".join(f"{name} := {term}" for name, term in legend.items()))
        if omitted := attempt.get("omitted_errors"):
            out.append(f"{goal}: {omitted} more unique error(s) omitted")
        if omitted := attempt.get("omitted_goal_states"):
            out.append(f"{goal}: {omitted} more goal state(s) omitted")
    return "\n\n".join(out)


def check_proofs(model: Path, goals: tuple[str, ...], timeout: int, *, text: str,
                 invariants: str, submission: bytes, root: Path | None = None, refinement: str | None = None,
                 theorems: Collection[str] = (), library: lemma_library.Library = lemma_library.EMPTY,
                 beam: proof_beam.BeamAttempts | None = None, show: Collection[str] | str = ()) -> dict:
    """Audit bodies against one cached snapshot of the model, clauses and lemma library. ``show``
    expands hypotheses as in ``try_proof`` (`goal_text.compact`)."""

    bodies = _proposals(goals, submission, submission_file(bool(refinement), bool(theorems)))
    project = root or repository_root()
    start = time.monotonic()
    deadline = run_budget.deadline()
    if deadline is not None:
        timeout = min(timeout, math.ceil(deadline - time.time()))
    if timeout <= 0:
        raise VeilTimeoutError("no time left to check temporal goals")
    end = start + timeout
    built = proof_attempt.build(model, invariants, root=project, end=end, text=text, library=library)
    environment = "cached" if built.reused else f"built in {round(time.monotonic() - start)} s"
    session = beam if beam is not None else proof_beam.BeamAttempts(proof_beam.executable())
    try:
        attempts = [_attempt(built, goal, bodies[goal], root=project, end=end, beam=session, show=show,
                             refinement=(goal == refinement), theorem=goal in theorems)
                    for goal in goals]
    finally:
        if beam is None:
            session.close()
    for attempt in attempts:
        if attempt["goal"] in theorems:
            attempt["kind"] = "theorem_goal"
    lemma_result = {}
    if library:
        lemmas: dict = {"imported": list(built.lemmas)}
        if built.lemma_errors:
            lemmas["not_built"] = built.lemma_errors
        lemma_result["lemmas"] = lemmas
    return {"proved": all(attempt["proved"] for attempt in attempts), "attempts": attempts,
            "environment": environment, "seconds": round(time.monotonic() - start, 1),
            "diagnostics": diagnostics(attempts), **lemma_result}


def finite_goals(manifest: InferenceManifest) -> set[str]:
    """Declared temporal goals that can run in an executable profile."""
    if not manifest.temporal_goals:
        return set()
    model = problem.resolve(manifest.root, manifest.concrete.model)
    text = strip_comments(model.read_text(encoding="utf-8"))
    proof_only = {name.strip() for name in _VERIFY_ONLY.findall(text)}
    return set(manifest.temporal_goals) - proof_only


def validate(manifest: InferenceManifest, timeout: int, *, root: Path | None = None) -> None:
    """Require the finite profile to check exactly the executable temporal goals."""
    goals = finite_goals(manifest)
    if not goals:
        raise ManifestError("no executable temporal goals to validate")
    model, profile, setup = manifest.validation_target(temporal=True)
    profile = problem.resolve(manifest.root, profile)
    command = profile.read_text(encoding="utf-8")
    selections = _SELECTION.findall(strip_comments(command))
    selected_goals = [{name.strip() for name in re.findall(r"\[([^\]]+)\]", part)} for part in selections]
    if not selected_goals or any(selected != goals for selected in selected_goals):
        raise ManifestError("the temporal validation profile must explicitly select every declared goal")
    prelude = problem.resolve(manifest.root, setup).read_text(encoding="utf-8") if setup else ""
    text = problem.resolve(manifest.root, model).read_text(encoding="utf-8")
    result = _run(materialize_model(model, check=prelude + "\n" + command, text=text), timeout, root=root)
    output = result.stdout + result.stderr
    counts = _CHECKED.findall(output)
    if result.returncode or len(counts) != len(selections) or any(int(count) != len(goals) for count in counts):
        raise ManifestError(f"temporal model check did not establish the finite profile\n{output[-4000:]}")
