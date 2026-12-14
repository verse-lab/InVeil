"""Certify a counterexample of the concrete model's safety property.

Finding a violation is the agents' job: an agent that believes the model is
wrong raises a model concern (`CheckerService.raise_model_concern`), with its
reasons and, if it can, a trace, and the trace tools find and check one
(`search_instance`, `certify`, the realisations below). A disproof recorded on
a judge's review of a blocked replay has no replay certificate.

`certify` replays a candidate trace on the original concrete model
(`Replay.replay`: from one of the instance's initial states, every step a real
transition, every state within the constraints, the instance's theory within
the module's assumptions) and accepts it only if a `safety` clause, the
property, fails on it. A false auxiliary `invariant` clause, an assertion
failure (an exception) or a deadlock is no disproof. A trace found
symbolically (`search_instance`'s bmc) holds on the instance the solver chose
(`instance_problem`: its sorts and its theory, each a term
`terms.term_problems` admits, each `Fin n` in the sorts at most
`SYMBOLIC_MAX_SIZE`), and is replayed in the
view encoding.
"""

from __future__ import annotations

import hashlib
import json
import re
import time
from pathlib import Path
from typing import Any

from . import problem as problem_record
from .inference import EXPLICIT_MODES, InferenceManifest
from .layers import is_sketch
from .lean import VeilRunnerError, VeilTimeoutError
from .lean_policy import model_check_terms
from .refinement_budget import compilation_seconds
from .simulation import note_partial, run_guided_walk
from .terms import term_problems
from .validation import (
    WALK_REPORT_SECONDS,
    NotExecutable,
    cti_reach,
    cut_reason,
    not_executable,
    replay_on_instance,
    run_protocol_validation,
    safety_bmc,
    safety_walk,
)

#: `infer-run`'s exit code when every target was disproved.
DISPROVED = 3
#: The largest sort a symbolic certificate may give: the solver's instances are small.
SYMBOLIC_MAX_SIZE = 64
#: The most traces of a CTI's step certification tries (`Replay.maxCtiSteps`).
CTI_STEPS = 8
#: The least time a certification's replay gets, though the allowance is spent:
#: a found violation is always certified or refused.
MIN_CERTIFY_SECONDS = 60.0
#: What a certification or a search may take beyond its search and its
#: compilation allowance: its run's margin, and its certification's least time.
MARGIN_SECONDS = 2 * (WALK_REPORT_SECONDS + MIN_CERTIFY_SECONDS)
#: The deepest `search_instance`'s bmc goes, if its time lasts.
BMC_MAX_DEPTH = 50
#: Steps per walk of `search_instance`.
WALK_STEPS = 200
#: What a trace search may run for, in minutes, at most and by default.
SEARCH_MINUTES = (30.0, 5.0)
SEARCH_MODES = (*EXPLICIT_MODES, "guided", "bmc")
MAX_PATTERN_STAGES = 32
MAX_PATTERN_BYTES = 64 * 1024


_FIN = re.compile(r"\bFin\s+(\d+)\b")
#: What each kind of certified instance is, as the certificate and the report say it.
INSTANCE_NOTES = {
    "validation": "the validation instance",
    "scaled": "the validation instance's sorts enlarged, its theory kept",
    "symbolic": "an instance and theory the solver chose, within the module's assumptions",
    "reported": "an instance and theory an agent reported, within the module's assumptions",
    "searched": "an instance and theory an agent searched, within the module's assumptions",
    "realised": "the concrete instance of the verdict refinement check, as it declares it",
    # Earlier runs' certificates only: the lift stage, which realised them, is gone.
    "lifted": "the lift stage's criterion instance, realised from a first-order counterexample",
    "cti": "the instance of a counterexample to induction, as the solver gave it",
}
#: How many instances `scaled_instances` makes (an earlier run's certificates may be of one).
MAX_SCALED = 2
#: The kinds whose instance is not the validation profile's: `instance_problem` admits it.
FREE_KINDS = ("symbolic", "reported", "searched", "realised", "lifted", "cti")
#: A candidate's search budget, in minutes: a realisation's search for a concrete trace.
CERTIFY_MINUTES = 2.0


def search_pattern_problem(mode: str, pattern: Any, seed: int) -> str | None:
    """Validate the search options shared by the checker and its worker."""
    if mode != "guided":
        return None if pattern is None else "pattern is only accepted in guided mode"
    if type(seed) is not int or seed < 0:
        return "guided mode needs a nonnegative integer seed"
    stages = pattern.get("stages") if isinstance(pattern, dict) else None
    if not isinstance(stages, list) or not 1 <= len(stages) <= MAX_PATTERN_STAGES:
        return f"guided mode needs a pattern object with 1 to {MAX_PATTERN_STAGES} stages"
    if len(json.dumps(pattern).encode()) > MAX_PATTERN_BYTES:
        return f"pattern exceeds {MAX_PATTERN_BYTES} bytes"
    if unknown := pattern.keys() - {"stages", "goal", "goalWithin", "bfsDepth", "bfsNodes", "bfsStall"}:
        return "unknown pattern fields: " + ", ".join(sorted(unknown))
    for index, stage in enumerate(stages, start=1):
        if not isinstance(stage, dict) or not isinstance(stage.get("action"), str) or not stage["action"]:
            return f"pattern stage {index} needs an action name"
        if unknown := stage.keys() - {"action", "args", "within", "without", "before", "after"}:
            return f"unknown fields in pattern stage {index}: " + ", ".join(sorted(unknown))
        exclusions = stage.get("without")
        if isinstance(exclusions, list):
            for event in exclusions:
                if not isinstance(event, dict) or not isinstance(event.get("action"), str) or not event["action"]:
                    return f"each excluded event in stage {index} needs an action name"
                if unknown := event.keys() - {"action", "args"}:
                    return f"unknown fields in an excluded event of stage {index}: " + ", ".join(sorted(unknown))
    return None


def scaled_instances(sorts: str) -> list[str]:
    """``sorts`` (a `#model_check` sorts term) with every `Fin n` made `n + 1`,
    then `2 n`: at most `MAX_SCALED` instances, none the same as ``sorts``."""

    def grown(match: re.Match[str], doubled: bool) -> str:
        n = int(match.group(1))
        return f"Fin {2 * n if doubled else n + 1}"

    found: list[str] = []
    for doubled in (False, True):
        scaled = _FIN.sub(lambda m: grown(m, doubled), sorts)  # noqa: B023 (used at once)
        if scaled != sorts and scaled not in found:
            found.append(scaled)
    return found[:MAX_SCALED]


#: An occurrence of the identifier `Fin`, qualified or not (`_root_.Fin`, `@Fin`).
_FIN_NAME = re.compile(r"(?<![\w'])Fin(?![\w'])")
#: `Fin` applied to a numeric literal and to nothing more (`Fin 3`, not `Fin 3.succ`).
_FIN_SIZE = re.compile(r"Fin\s+(\d+)(?![\w'.])")


def instance_problem(sorts: Any, theory: Any, *, require_fin: bool = True) -> str | None:
    """Why an instance not the validation profile's (`FREE_KINDS`: the
    solver's, an agent's, a refinement check's) cannot go to Lean, if it
    cannot. Each of ``sorts`` and ``theory`` goes into a generated command as
    a term, so each must be one braced term with no command, comment, string
    or tactic (`terms.term_problems`); the sorts may be any types
    (`OrdList (Fin 3)`, a multiset over a record), and their names are
    Lean's to check, as is whether the instance elaborates. Its size is
    bounded: each `Fin n` in the sorts has ``1 <= n <= SYMBOLIC_MAX_SIZE``.
    Sorts with no `Fin` at all are refused (nothing bounds them), except
    ``{ }``, a model with no sorts; so is an escaped identifier (``«Fin»``),
    which would hide one from this bound. One `Fin` is enough to pass: the
    other sorts are not checked here, so ``{ s := Nat, t := Fin 2 }`` passes
    and can still be refused by the Lean executable check when the remaining
    sorts prevent finite-state execution."""

    if not isinstance(sorts, str):
        return "it has no sorts term"
    found = term_problems("sorts", sorts)
    if found:
        return "; ".join(found)
    if "«" in sorts:
        return "sorts: no escaped identifier (`«...»`) may appear in it"
    names = list(_FIN_NAME.finditer(sorts))
    for name in names:
        size = _FIN_SIZE.match(sorts, name.start())
        if size is None:
            return "sorts: write each `Fin` with a numeric literal, `Fin n`"
        if not 1 <= int(size.group(1)) <= SYMBOLIC_MAX_SIZE:
            return f"sorts: each `Fin n` has 1 <= n <= {SYMBOLIC_MAX_SIZE}"
    if require_fin and not names and sorts.strip()[1:-1].strip():
        return ("sorts: nothing bounds them: give at least one sort as `Fin n` (or a type built from one, such as "
                "`OrdList (Fin 3)`)")
    if not isinstance(theory, str):
        return "it has no theory term"
    found = term_problems("theory", theory)
    return "; ".join(found) if found else None


#: Why a trace was not replayed at all, by `validation.NotExecutable.kind`: nothing is taken on trust.
NOT_EXECUTABLE = {
    "undecidable": "an assumption or a clause of the model cannot be decided on this instance (no `Decidable` "
                   "instance): give one, with its proof, in the executable setup or with the trace's choices",
    "no_candidates": "a pick of the model has no candidate list: give the values the trace picks as candidate "
                     "instances (`MultiExtractor.PartialCandidates`, each with its proof) with the trace's choices, "
                     "or in the executable setup",
}


def lasso_problem(trace: dict, goals: tuple[str, ...]) -> str | None:
    """Structural checks shared by mechanical replay and the blocked-replay judge."""
    lasso = trace.get("lasso")
    if not isinstance(lasso, dict) or lasso.get("goal") not in goals:
        return "the lasso must name a goal in concrete.temporal"
    for field in ("assumptions", "fairness", "violation"):
        if not isinstance(lasso.get(field), str) or not lasso[field].strip():
            return f"the lasso needs a justification for {field}"
    states, start = trace.get("states"), lasso.get("loop_start")
    if not isinstance(states, list) or type(start) is not int or not 0 <= start < len(states) - 1:
        return "loop_start must index a state before the closing transition"
    if any(not isinstance(s, dict) or s.get("fields") is None or s.get("transition") is None
           or s.get("failing") or s.get("index", i) != i for i, s in enumerate(states)):
        return "record the fields and incoming transition of every successful step"
    if states[0]["transition"] != "after_init" or states[-1]["fields"] != states[start]["fields"]:
        return "start at after_init and repeat the loop entry's fields after the closing transition"
    return None


def certify(manifest: InferenceManifest, sorts: str, theory: str, trace: Any, *, kind: str, found_by: str,
            timeout: int = 600, project_root: Path | None = None, choices: str | None = None,
            finite: bool = False, goal: str | None = None) -> dict[str, Any]:
    """Replay a candidate ``trace`` on the concrete model instantiated
    with ``sorts`` and ``theory`` (`validation.replay_on_instance`): certified
    only if it replays and a `safety` clause fails on it. The certificate is
    the instance and its ``kind`` (`INSTANCE_NOTES`), the trace up to the
    violating state, the violated clauses, what found it, and the model it
    holds of (``model_sha``, `model_sha`). ``trace`` is untrusted; a symbolic
    one is in the view encoding. With ``goal``, certify that safety clause
    at the end of the given trace.

    The replay steps the model's executable form, built with the agent's
    executable setup (``concrete.exec_setup``) and ``choices``, candidate
    instances for the trace's own picks; never the problem's setup. Both are
    untrusted and need no trust: each candidate carries the proof that it
    satisfies its pick, each `Decidable` instance is a proof, and Lean's kernel
    checks them (`lean_policy.agent_setup` refuses anything else), so a step
    that replays is a step of the model. What cannot be executed is refused
    (``refused``, `NOT_EXECUTABLE`), not assumed. Only a finite search uses
    ``finite=True`` to replay on its counterpart. Model concerns replay on the
    original model."""

    concrete = manifest.model_for_check("bfs") if finite else manifest.concrete
    # The recorded problem (`inveil.problem`), as every check reads it, not the package's copy.
    model = problem_record.resolve(manifest.root, concrete.model)
    sha = (hashlib.sha256(problem_record.read_bytes(manifest.root, concrete.model)).hexdigest()
           if finite else model_sha(manifest))
    if isinstance(trace, dict) and "lasso" in trace:
        if error := lasso_problem(trace, manifest.temporal_goals):
            return {"certified": False, "replay": {"result": "replay_refused", "reason": error}}
        lasso = trace["lasso"]
        if kind != "reported" or finite:
            return {"certified": False, "replay": {"result": "replay_refused",
                                                  "reason": "submit a concrete lasso on the original model"}}
        try:
            result = replay_on_instance(model, sorts, theory, trace, setup=concrete.exec_setup, choices=choices,
                                        project_root=project_root, timeout=timeout, temporal_goal=lasso["goal"])
        except NotExecutable as exc:
            return {"certified": False, "refused": exc.kind,
                    "replay": {"result": exc.kind, "reason": NOT_EXECUTABLE[exc.kind], "detail": str(exc)}}
        if result.get("result") != "temporal_violation":
            return {"certified": False, "replay": result}
        return {"certified": True, "found_by": found_by, "model_sha": sha, "goal_kind": "temporal",
                "goal": lasso["goal"], "trace": trace, "replay": result,
                "instance": {"sorts": sorts, "theory": theory, "kind": kind, "note": INSTANCE_NOTES[kind]},
                **({"choices": choices} if choices else {})}
    try:
        replayed = replay_on_instance(model, sorts, theory, trace, setup=concrete.exec_setup, choices=choices,
                                      project_root=project_root, timeout=timeout, view=kind == "symbolic",
                                      **({"goal": goal} if goal is not None else {}))
    except NotExecutable as exc:
        reason = NOT_EXECUTABLE[exc.kind]
        return {"certified": False, "refused": exc.kind,
                "replay": {"result": exc.kind, "reason": reason, "detail": str(exc)[-1000:]}}
    violated = replayed.get("safety_violation")
    # A trace that ends in an assertion failure ends where the action stopped, mid-way:
    # no transition reaches that state, so nothing found there is a counterexample.
    if (replayed.get("result") != "replayed" or not isinstance(violated, dict)
            or replayed.get("assertion_failure") is not None):
        return {"certified": False, "replay": replayed}
    states = trace["states"][:violated["state"] + 1]
    return {"certified": True, "found_by": found_by, "model_sha": sha,
            # What the replay needed besides the package's executable setup: a later replay needs it again.
            **({"choices": choices} if choices is not None and choices.strip() else {}),
            "instance": {"sorts": sorts, "theory": theory, "kind": kind, "note": INSTANCE_NOTES[kind]},
            "trace": {**trace, "states": [{k: v for k, v in s.items() if k != "failing"} for s in states]},
            "violated": violated, "replay": {k: v for k, v in replayed.items() if k != "kind"}}


def model_sha(manifest: InferenceManifest) -> str:
    """The SHA-256 of ``manifest``'s concrete model as the checker reads it
    (the recorded problem's, `problem.read_bytes`): what a certificate is a
    counterexample of. No executable setup is part of it: a setup only says
    how the model is executed."""

    return hashlib.sha256(problem_record.read_bytes(manifest.root, manifest.concrete.model)).hexdigest()


def recertify(manifest: InferenceManifest, certificate: Any, *, timeout: int = 600,
              project_root: Path | None = None) -> dict[str, Any]:
    """`certify` again a recorded ``certificate``, which is untrusted: it is
    read from a file the run's agents could have written. Its instance must be
    the validation instance or one `scaled_instances` makes from it, with the
    validation theory, or a symbolic instance `instance_problem` admits:
    anything else is refused before Lean sees it, and so is one of another
    model than the recorded one (``model_sha``). The result is a certificate
    (``certified`` true) or the reason it is not."""

    if not isinstance(certificate, dict) or not isinstance(certificate.get("instance"), dict):
        return {"certified": False, "reason": "no certificate"}
    # A counterexample of the model it was found on: one the operator has edited since is another model.
    if certificate.get("model_sha") != model_sha(manifest):
        return {"certified": False, "reason": "the certificate is of another concrete model than the recorded one "
                                              "(it changed since the run, or the certificate names none)"}
    instance = certificate["instance"]
    kind = instance.get("kind")
    if not isinstance(kind, str) or kind not in (*FREE_KINDS, "validation", "scaled"):
        return {"certified": False, "reason": "the certificate does not match an allowed instance"}
    if kind in FREE_KINDS:
        refused = instance_problem(instance.get("sorts"), instance.get("theory"))
        if refused is not None:
            return {"certified": False, "reason": f"the {kind} instance cannot be replayed: {refused}"}
        theory = instance["theory"]
    else:
        terms = model_check_terms(manifest.require_validation().profile.read_text(encoding="utf-8"))
        if terms is None:
            return {"certified": False, "reason": "the validation profile has no `#model_check { sorts } { theory }`"}
        sorts, theory = terms
        accepted = scaled_instances(sorts) if kind == "scaled" else [sorts]
        if instance.get("theory") != theory or instance.get("sorts") not in accepted:
            return {"certified": False, "reason": "the certificate does not match an allowed instance"}
    found_by = certificate.get("found_by")
    choices = certificate.get("choices")
    try:
        return certify(manifest, instance["sorts"], theory, certificate.get("trace"), kind=kind,
                       found_by=found_by if isinstance(found_by, str) else "unknown", timeout=timeout,
                       project_root=project_root, choices=choices if isinstance(choices, str) else None)
    except VeilRunnerError as exc:
        return {"certified": False, "reason": f"the replay failed: {str(exc)[-500:]}"}


def certify_candidate(manifest: InferenceManifest, candidate: Any, *, minutes: float = CERTIFY_MINUTES,
                      project_root: Path | None = None) -> dict[str, Any]:
    """Certify one counterexample candidate met during a run, for ``minutes`` of
    search: ``{"certified": True, "certificate"}``, or ``{"certified": False,
    "reason"}``, with the seconds spent. ``candidate`` is untrusted:

    - ``{"source": "reported", "sorts", "theory", "trace", "encoding"}``: a
      trace an agent gave (``raise_model_concern``, ``certify_trace``), in the
      concrete encoding (or ``view``, as a bmc search finds it), on the
      instance it gives, which `instance_problem` must admit (kind ``reported``);
    - ``{"source": "abstract_model", "trace"}``: an abstract model's
      counterexample, realised in the verdict check's concrete instance, as
      its file declares it (`inference.realise_abstract_trace`); each
      realisation is replayed (kind ``realised``) until one is certified;
    - ``{"source": "cti", "cti"}``: a counterexample to induction of a `safety`
      clause on the concrete model, certified if its pre-state is reachable
      on its instance (`validation.cti_reach`) and the trace to it and its
      step violates that clause (kind ``cti``).
    """

    from .inference import realise_abstract_trace

    started = time.monotonic()

    def answer(certified: dict[str, Any] | None, reason: str, **details: Any) -> dict[str, Any]:
        seconds = {"seconds": round(time.monotonic() - started, 1)}
        if certified is not None:
            return {"certified": True, "certificate": certified, **seconds}
        return {"certified": False, "reason": reason, **details, **seconds}

    if not isinstance(candidate, dict):
        return answer(None, "not a candidate")
    timeout = round(max(MIN_CERTIFY_SECONDS, compilation_seconds() + WALK_REPORT_SECONDS))
    source = candidate.get("source")
    if source == "reported":
        sorts, theory, trace = candidate.get("sorts"), candidate.get("theory"), candidate.get("trace")
        temporal = isinstance(trace, dict) and "lasso" in trace
        refused = instance_problem(sorts, theory)
        if temporal and refused and all(isinstance(term, str) and term.strip() for term in (sorts, theory)):
            return answer(None, f"temporal instance cannot be passed to replay: {refused}", refused="instance_format")
        if refused is not None or not isinstance(sorts, str) or not isinstance(theory, str):
            return answer(None, f"its instance cannot be replayed: {refused or 'no sorts or theory term'}")
        try:
            # A trace a bmc search found is in the view encoding (`search_instance`).
            kind = "symbolic" if candidate.get("encoding") == "view" else "reported"
            certified = certify(manifest, sorts, theory, trace, kind=kind, found_by="report",
                                timeout=timeout, project_root=project_root,
                                choices=candidate.get("choices") if isinstance(candidate.get("choices"), str) else None)
        except VeilTimeoutError as exc:
            return answer(None, "the replay ran out of resources", detail=str(exc)[-500:],
                          **({"refused": "temporal_timeout"} if temporal else {}))
        except VeilRunnerError as exc:
            # Lean's output, of a run on the validation instance's sorts, is the driver's only (``detail``).
            return answer(None, "the replay failed", refused="replay_error", detail=str(exc)[-500:])
        if certified["certified"]:
            return answer(certified, "")
        replay = certified["replay"]
        if certified.get("refused"):
            return answer(None, f"not replayed: {replay['reason']}", refused=certified["refused"],
                          detail=replay["detail"][-500:])
        if replay.get("result") != "replayed":
            return answer(None, f"the replay refused it at step {replay.get('step')}: {replay.get('reason')}")
        return answer(None, "it replays, but no `safety` clause of the concrete model fails on it")
    def certify_realised(realised: dict[str, Any], kind: str, found_by: str) -> dict[str, Any]:
        # Each realisation replayed on the concrete model until one is certified.
        if realised.get("result") != "realised":
            return answer(None, "not realised in the concrete instance", realisation={
                key: realised.get(key) for key in ("result", "reason", "step", "deepest_abstract_state",
                                                   "expanded")})
        instance = realised.get("concrete_instance") or {}
        sorts, theory = instance.get("sorts"), instance.get("theory")
        refused = instance_problem(sorts, theory)
        if refused is not None or not isinstance(sorts, str) or not isinstance(theory, str):
            return answer(None, f"the concrete instance cannot be replayed: {refused or 'no sorts or theory term'}")
        reasons = []
        for trace in realised.get("realisations") or []:
            try:
                certified = certify(manifest, sorts, theory, trace, kind=kind, found_by=found_by,
                                    timeout=timeout, project_root=project_root)
            except VeilRunnerError as exc:
                reasons.append(f"the replay failed: {str(exc)[-300:]}")
                continue
            if certified["certified"]:
                return answer(certified, "")
            reasons.append(str(certified["replay"].get("reason") or "no `safety` clause fails on it"))
        return answer(None, "no realisation is certified on the concrete model", replays=reasons)

    if source == "abstract_model":
        try:
            realised = realise_abstract_trace(manifest, candidate.get("trace"), seconds=minutes * 60,
                                              timeout=round(minutes * 60 + timeout))
        except (VeilRunnerError, ValueError) as exc:
            return answer(None, f"the realisation failed: {str(exc)[-500:]}")
        return certify_realised(realised, "realised", "realisation")
    if source == "cti":
        concrete = manifest.concrete
        clauses = re.findall(r"^\s*safety\s*\[\s*([^\]\s]+)\s*\]", concrete.model.read_text(encoding="utf-8"),
                             re.MULTILINE)
        if candidate.get("clause") not in clauses:
            return answer(None, "not a counterexample to induction of a `safety` clause")
        # Its sort sizes before the search: an instance too large to replay is not searched either.
        sizes = (candidate.get("cti") or {}).get("instantiation") if isinstance(candidate.get("cti"), dict) else None
        refused = instance_problem("{ " + ", ".join(f"{name} := {kind}" for name, kind in sizes.items())
                                    + " }" if isinstance(sizes, dict) else None, "{ }")
        if refused is not None:
            return answer(None, f"its instance cannot be replayed: {refused}")
        try:
            reached = cti_reach(concrete.model, candidate.get("cti"), seconds=minutes * 60,
                                compile_seconds=compilation_seconds(), setup=concrete.exec_setup,
                                project_root=project_root)
        except VeilRunnerError as exc:
            return answer(None, f"the reachability search failed: {str(exc)[-500:]}")
        if reached.get("result") != "reached":
            return answer(None, "its pre-state was not reached", reach={
                key: reached.get(key) for key in ("result", "reason", "visited", "depth", "assumptions")})
        instance = reached.get("instance") or {}
        sorts, theory = instance.get("sorts"), instance.get("theory")
        refused = instance_problem(sorts, theory)
        if refused is not None or not isinstance(sorts, str) or not isinstance(theory, str):
            return answer(None, f"its instance cannot be replayed: {refused or 'no sorts or theory term'}")
        # One trace per successor with the CTI's label: an action that picks has several.
        traces = reached.get("traces")
        if not isinstance(traces, list) or not traces:
            return answer(None, "the reachability search gave no trace")
        replays = []
        for trace in traces[:CTI_STEPS]:
            try:
                certified = certify(manifest, sorts, theory, trace, kind="cti", found_by="cti",
                                    timeout=timeout, project_root=project_root)
            except VeilRunnerError as exc:
                return answer(None, f"the replay failed: {str(exc)[-500:]}")
            if certified["certified"]:
                return answer(certified, "")
            replays.append(certified["replay"])
        return answer(None, "its pre-state is reachable, but the replay finds no `safety` clause failing",
                      replays=replays)
    return answer(None, f"unknown candidate source: {source!r}")


#: What a sketch's search result says of what it found.
SKETCH_NOTE = ("a search of a sketch checks its invariant clauses as well as its safety clauses; a trace it "
               "finds is the sketch's, not certified, and proves or disproves nothing about the model")


#: At most this much of a failed search's error goes into its reason.
FAILURE_CHARS = 3000


#: Why a search could not build the executable model, by `validation.not_executable` kind.
SEARCH_NOT_EXECUTABLE = {
    "undecidable": "a clause, guard or assumption cannot be decided on this instance: Lean found no "
                   "`Decidable` instance for it (a quantifier over Int, for example). Give one, with its proof, "
                   "in the support file",
    "no_candidates": NOT_EXECUTABLE["no_candidates"],
}


def failure_reason(error: str) -> str:
    """Why a search failed: its cause when Lean's error says the executable model cannot be built, then the
    error's first ``FAILURE_CHARS``, cut at a sentence's end."""
    kind = not_executable(error)
    head = f"the search failed: {SEARCH_NOT_EXECUTABLE[kind]}. Lean's error: " if kind else "the search failed: "
    if len(error) <= FAILURE_CHARS:
        return head + error
    end = error.rfind(". ", 0, FAILURE_CHARS)
    return f"{head}{error[:end + 1 if end > 0 else FAILURE_CHARS]} …"


def memory_reason(details: dict[str, Any]) -> str:
    """What a search stopped by its memory budget (`memory_guard`) tells the agent."""
    from .memory_guard import describe

    used, limit = details.get("resident_bytes"), details.get("memory_limit_bytes")
    size = (f" ({describe(used)} resident, over its {describe(limit)})"
            if isinstance(used, int) and used and isinstance(limit, int) else "")
    return (f"the search exhausted its memory budget{size} and was stopped: the instance's state space is too "
            "large to hold. Use a smaller instance (fewer elements per sort, smaller constants) or a depth "
            "bound (max_depth), or walk instead of bfs.")


def execute_search(model: Path, name: str, sorts: str, theory: str, mode: str, *, minutes: float,
                   seed: int = 1, pattern: Any = None, setup: Path | None = None,
                   project_root: Path | None = None, clauses: str | None = None,
                   max_depth: int | None = None, compile_timeout: float | None = None) -> dict[str, Any]:
    """Run the same Veil backends on an already selected model and instance."""
    started = time.monotonic()
    seconds = minutes * 60
    bmc_depth = max_depth if mode == "bmc" and max_depth is not None else BMC_MAX_DEPTH
    compile_seconds = compilation_seconds() if compile_timeout is None else compile_timeout
    kind = "searched"
    try:
        if mode == "bfs":
            import tempfile

            with tempfile.TemporaryDirectory(prefix="inveil-search-") as work:
                profile = Path(work) / "Search.check.lean"
                depth_option = f" (maxDepth := {max_depth})" if max_depth else ""
                profile.write_text(f"set_option veil.violationIsError false in\n"
                                   f"#model_check {sorts} {theory}{depth_option}\n",
                                   encoding="utf-8")
                validated = run_protocol_validation(model, profile, exec_setup=setup, project_root=project_root,
                                                    timeout=round(seconds + compile_seconds + WALK_REPORT_SECONDS),
                                                    search_seconds=seconds, compile_timeout=compile_timeout,
                                                    invariants=clauses or "",
                                                    omit_empty_theory=re.fullmatch(r"\{\s*\}", theory.strip()) is not None)
            if validated.errors:
                raise VeilRunnerError("\n".join(validated.errors))
            found = dict(validated.result)
            found["exhaustive"] = validated.exhaustive
            if max_depth is not None and validated.holds:
                match found.get("termination_reason"):
                    case {"kind": "early_termination", "condition": {"kind": "reached_depth_bound"}}:
                        # Parallel Veil can report the depth of the partially checked next frontier.
                        found["completed_depth"] = max_depth
            violation = found.get("violation")
            if found.get("result") == "found_violation" and not (
                    isinstance(violation, dict) and violation.get("kind") == "safety_failure"):
                found["result"] = "model_error"
        elif mode == "walk":
            found = safety_walk(model, sorts, theory, seed=seed, seconds=seconds, compile_seconds=compile_seconds,
                                steps=WALK_STEPS, setup=setup, project_root=project_root, invariants=clauses,
                                limit_preparation=compile_timeout is not None)
        elif mode == "guided":
            found = run_guided_walk(model, sorts, theory, pattern, seconds=seconds, seed=seed, steps=WALK_STEPS,
                                    setup=setup, project_root=project_root, invariants=clauses or "")
        else:
            found = safety_bmc(model, seconds=seconds, compile_seconds=compile_seconds, depth=bmc_depth,
                               setup=setup, project_root=project_root, invariants=clauses,
                               limit_preparation=compile_timeout is not None)
            kind = "symbolic"
            solver = found.get("instance")
            sorts = str(solver.get("sorts")) if isinstance(solver, dict) and solver.get("sorts") is not None else ""
            theory = str(solver.get("theory")) if isinstance(solver, dict) and solver.get("theory") is not None else ""
    except VeilTimeoutError as exc:
        if exc.details.get("limit") == "memory":
            return {"result": "budget_exhausted", "model": name, "reason": memory_reason(exc.details),
                    "termination_reason": cut_reason(exc), "seconds": round(time.monotonic() - started, 1),
                    **({"depth_checked": None, "depth_bound": bmc_depth} if mode == "bmc" else {})}
        if exc.details.get("limit") == "search":
            reason = "the search exceeded its time budget"
        elif mode == "guided":
            reason = "the guided walk exceeded its search or compilation budget"
        else:
            reason = "elaborating the model outran the compilation allowance"
        return {"result": "budget_exhausted", "model": name, "reason": reason,
                "seconds": round(time.monotonic() - started, 1),
                **({"depth_checked": None, "depth_bound": bmc_depth} if mode == "bmc" else {}),
                **({"execution": dict(exc.details)} if mode == "guided" else {})}
    except VeilRunnerError as exc:
        return {"result": "error", "model": name, "reason": failure_reason(str(exc)),
                "seconds": round(time.monotonic() - started, 1)}
    kept: tuple[str, ...] = (
        "result", "explored_states", "completed_depth", "exhaustive", "termination_reason", "traces_run",
        "steps", "depth_checked", "depth", "reason", "violation", "trace", "assumptions", "exception_id", "violates",
    )
    if mode == "guided":
        kept += ("best_prefixes", "witness", "trace_index", "window", "bfs_available", "pattern_length",
                 "execution", "workers", "seed", "max_steps", "error", "lean_errors")
    elif mode == "walk":
        kept += ("state_visits", "distinct_states", "distinct_states_capped", "seed", "trace_index", "search_ms")
    elif mode == "bmc":
        kept += ("depth_bound", "instance_error", "extraction_error")
    answer: dict[str, Any] = {key: found[key] for key in kept if key in found}
    cut = found.get("termination_reason")
    if isinstance(cut, dict) and cut.get("kind") == "memory_limit":
        # Cut by its memory budget after its monitor saw some of it: the progress it reports is kept above.
        answer["reason"] = memory_reason(cut)
    if mode == "guided":
        if found.get("error"):
            answer["result"] = "error"
        witness = found.get("witness")
        if isinstance(witness, dict) and isinstance(witness.get("trace"), dict):
            answer["trace"] = witness["trace"]
            if "safety_violation" in witness:
                safety_violation = witness["safety_violation"]
                answer["safety_violation"] = safety_violation
                if isinstance(safety_violation, dict):
                    answer["violates"] = safety_violation["clauses"]
        if found.get("result") == "target_violation":
            answer["violates"] = [pattern["goal"]]
    if found.get("result") == "found_violation":
        if mode == "walk" and isinstance(found.get("clauses"), list):
            answer["violates"] = found["clauses"]
        violation = found.get("violation")
        if mode == "bfs" and isinstance(violation, dict) and isinstance(violation.get("violates"), list):
            answer["violates"] = violation["violates"]
    if mode == "bmc" and "clauses" in found:
        answer["clauses_checked"] = found["clauses"]
    answer.update(mode=mode, model=name, instance={"sorts": sorts, "theory": theory},
                  encoding="view" if kind == "symbolic" else "concrete")
    if mode != "bmc":
        note_partial(answer, setup, (model,))
    answer["seconds"] = round(time.monotonic() - started, 1)
    return answer


def search_instance(manifest: InferenceManifest, sorts: str, theory: str, mode: str, *, minutes: float,
                    seed: int = 1, project_root: Path | None = None, layer: str = "concrete",
                    pattern: Any = None) -> dict[str, Any]:
    """Search ``manifest``'s concrete model for a violation of a `safety`
    clause: ``bfs`` exhaustively and ``walk`` by seeded random walks on the
    instance ``sorts`` and ``theory`` (which `instance_problem` must admit),
    ``bmc`` symbolically, for every size of the sorts, depth after depth (the
    instance is then the solver's). It searches for about ``minutes``; the
    model's elaboration has the compilation allowance on top. The result is
    what the search found (``found_violation``, with its ``trace``, in the view
    encoding for bmc, and the instance it is on) or what it covered, and, of a
    trace found, its certification (`certify`): a trace the search reports is
    a candidate until it certifies.

    ``layer`` ``sketch:<name>``: the same search of that sketch as it stands
    (no executable setup, no finite counterpart), which checks its candidate
    `invariant` clauses as well as its `safety` ones. What it finds is the
    sketch's: returned as found, not certified (`SKETCH_NOTE`)."""

    if mode not in SEARCH_MODES:
        return {"result": "error", "reason": "mode is bfs, walk, guided or bmc"}
    if problem := search_pattern_problem(mode, pattern, seed):
        return {"result": "error", "reason": problem}
    sketch = manifest.layer(layer) if is_sketch(layer) else None
    source_mode = "walk" if mode == "guided" else mode
    concrete = sketch or manifest.model_for_check(source_mode)
    name = str(concrete.model.relative_to(manifest.root))
    finite = manifest.concrete.finite if source_mode in EXPLICIT_MODES and sketch is None else None
    # A sketch's candidate clauses, checked with its safety clauses; the concrete model's search has none.
    clauses = sketch.invariant_text() if sketch else None
    if finite is not None and not sorts.strip():
        profile_text = problem_record.read_bytes(manifest.root, finite.profile).decode("utf-8")
        terms = model_check_terms(profile_text)
        if terms is None:
            return {"result": "error", "model": name,
                    "reason": "concrete.finite.profile needs a #model_check { sorts } { theory }"}
        sorts, theory = terms
    if source_mode in EXPLICIT_MODES:
        refused = instance_problem(sorts, theory)
        if refused is not None:
            return {"result": "error", "model": name, "reason": f"the instance cannot be searched: {refused}"}
    model = problem_record.resolve(manifest.root, concrete.model)
    # The agent's executable setup, never the problem's: what it cannot execute, the search says.
    setup = None if sketch else concrete.exec_setup
    started = time.monotonic()
    answer = execute_search(model, name, sorts, theory, mode, minutes=minutes, seed=seed, pattern=pattern,
                            setup=setup, project_root=project_root, clauses=clauses)
    resolved = answer.get("instance")
    if not isinstance(resolved, dict):
        return answer
    sorts, theory = resolved["sorts"], resolved["theory"]
    kind = "symbolic" if mode == "bmc" else "searched"
    if sketch is not None:
        answer.update(layer=layer, note=SKETCH_NOTE, seconds=round(time.monotonic() - started, 1))
        return answer
    if answer.get("result") in ("found_violation", "target_violation") and isinstance(answer.get("trace"), dict):
        refused = instance_problem(sorts, theory)
        if refused is not None:
            answer["certification"] = {"certified": False, "reason": f"its instance cannot be replayed: {refused}"}
        else:
            try:
                certified = certify(manifest, sorts, theory, answer["trace"], kind=kind, found_by=mode,
                                    project_root=project_root, finite=finite is not None,
                                    timeout=round(max(MIN_CERTIFY_SECONDS, compilation_seconds() + WALK_REPORT_SECONDS)),
                                    **({"goal": pattern["goal"]} if mode == "guided" else {}))
                answer["certification"] = ({"certified": True} if certified["certified"] else
                                           {"certified": False, "replay": certified["replay"]})
            except VeilRunnerError as exc:
                answer["certification"] = {"certified": False, "reason": f"the replay failed: {str(exc)[-300:]}"}
    answer["seconds"] = round(time.monotonic() - started, 1)
    return answer
