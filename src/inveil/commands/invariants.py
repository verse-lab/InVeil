"""`check-invariants` and `check-decomposition`."""

from __future__ import annotations

import argparse
import json
from collections.abc import Callable, Mapping
from typing import TYPE_CHECKING, Any

from ..inference import (
    check_layer,
    load_inference_manifest,
)
from ..lean import VeilMemoryError, VeilRunnerError, VeilTimeoutError
from ..proof_workspace import obligation_id
from ..vc_options import selection_off
from .common import _emit, _warn_shell_duplicate

if TYPE_CHECKING:
    from ..inductive import Selection


# A hand proof's `inveil_smgmt` budget in a certificate replay (VeilHarness: 10 s otherwise).
REPLAY_HAND_SMGMT_SECONDS = 15


def _check_invariants(args: argparse.Namespace) -> int:
    manifest = load_inference_manifest(args.manifest)
    manifest.layer(args.layer)
    if selection_off() and (args.premises is not None or args.sweep is not None):
        raise SystemExit("--smt-premise-selection-off disables --premises and --sweep")
    if args.rerun_unknown and args.incremental is None:
        raise SystemExit("--rerun-unknown needs --incremental")
    if args.premises is not None and (args.incremental is not None or args.action or args.certificate is not None):
        raise SystemExit("--premises runs only the goals it names: not with --incremental, --action or --certificate")
    if args.sweep is not None and (args.premises is not None or args.incremental is not None or args.action
                                   or args.certificate is not None or args.proof is not None):
        raise SystemExit("--sweep runs only the goals it selects: not with --premises, --incremental, --action, "
                         "--certificate or --proof")
    if args.sweep_table is not None and args.sweep is None:
        raise SystemExit("--sweep-table needs --sweep")
    if args.premise_seconds is not None and args.premises is None and args.sweep is None:
        raise SystemExit("--premise-seconds needs --premises or --sweep")
    if args.certificate is not None and (args.incremental is not None or args.action):
        raise SystemExit("--certificate gives the whole check its entries: not with --incremental or --action")
    if args.replayed is not None and args.certificate is None:
        raise SystemExit("--replayed needs --certificate")
    if args.proof is not None and (args.incremental is not None or args.certificate is not None
                                   or args.premises is not None):
        raise SystemExit("--proof checks one attached proof: not with --incremental, --certificate or --premises")
    if (not args.action and args.incremental is None and args.certificate is None and args.premises is None
            and args.sweep is None and args.proof is None):
        _warn_shell_duplicate(manifest, f"the {args.layer} layer's invariant check",
                              lambda job: job.get("kind") == "invariants" and job.get("layer") == args.layer)
    from .. import smt_cache
    from ..checker_server import fingerprint, inputs, layer_fingerprint
    from ..inductive import DERIVATION, InputRefused, Rung, Sources, goal_theorem, text_digest
    from ..lean_policy import strip_comments
    from ..proof_workspace import joint_goal, theorem_name

    captured = inputs(manifest.root)
    decided: dict[tuple[str, str], smt_cache.Reuse] = {}
    select: Callable[[Sources], Selection] | None = None
    deferred: dict[tuple[str, str], tuple[str, ...]] = {}
    # The attached proofs' keys, and what the table says of them: an incremental check leaves out a hand
    # proof whose goal and premises are unchanged since it proved the goal (`smt_cache.reusable_proofs`).
    layer = manifest.layer(args.layer)
    clause_texts = smt_cache.clause_texts(layer.invariant_text()) or {}
    from ..lemma_library import from_captured

    library = from_captured(captured, args.layer)
    # The clauses derived from others (`derive`): each goal of one stands on its sources' goals.
    derived = smt_cache.derivations(layer.invariant_text())
    keys = [proof for path in layer.proofs
            if (proof := smt_cache.proof_key(str(path.relative_to(manifest.root)), path.read_text(), library))
            is not None]
    model_key = smt_cache.model_key(captured, args.layer)
    reused: dict[str, dict] = {}
    omitted: list[str] = []
    if args.incremental is not None:
        table = smt_cache.parse(args.incremental.read_text(encoding="utf-8")) if args.incremental.exists() else []
        reused = smt_cache.reusable_proofs(table, layer=args.layer, model=model_key,
                                           clauses=clause_texts, keys=keys, derived=derived)

        def pick(sources: Sources) -> list[tuple[str, str]]:
            planned = smt_cache.plan(table, layer=args.layer, sources=sources,
                                     rerun_unknown=args.rerun_unknown, derived=derived)
            decided.update({goal: reuse for goal, reuse in planned.items() if reuse.row.get("row") != "derived"})
            for row in reused.values():
                for goal in smt_cache.proof_goals(row):
                    if goal in sources.vcs:
                        decided[goal] = smt_cache.Reuse("proven", row)
            deferred.update(smt_cache.defer_derived(sources, decided))
            needed = {(DERIVATION, goal[1]) for goal in deferred if smt_cache.in_scope(goal, args.action)}
            return [goal for goal in sources.vcs if goal not in decided and goal not in deferred
                    and (smt_cache.in_scope(goal, args.action) or goal in needed)]

        select = pick
    # The whole check with the layer's certificate (`smt_cache.coverage`): a goal with an entry is proven with
    # that entry alone, but one this service proved so before (`--replayed`, by entry key): a ``vc`` entry on
    # its replay rungs, a hand proof entry by its attached proof. A goal with no entry runs as in a check
    # without a table: on the premise ladder (`ladder.with_ladder`), or by its attached proof.
    certified: dict[str, Any] = {}
    if args.certificate is not None:
        table = smt_cache.parse(args.certificate.read_text(encoding="utf-8")) if args.certificate.exists() else []
        replayed = json.loads(args.replayed.read_text(encoding="utf-8")) if args.replayed is not None else {}
        checks = {row["job_id"]: row for row in table if row.get("row") == "check"}
        valid = smt_cache.reusable_proofs(table, layer=args.layer, model=model_key,
                                          clauses=clause_texts, keys=keys, derived=derived)
        proof_keys = {name: smt_cache.entry_key(args.layer, row, None) for name, row in valid.items()}
        proof_entries = {goal: (row, str(proof_keys[name]))
                         for name, row in valid.items() for goal in smt_cache.proof_goals(row)}
        omitted = [proof.file for proof in keys if proof.file in valid and proof_keys[proof.file] in replayed]

        def replay(sources: Sources) -> dict[tuple[str, str], list[Rung]]:
            covered = smt_cache.coverage(table, layer=args.layer, sources=sources, proofs=valid, derived=derived)
            entry_keys = {goal: smt_cache.entry_key(args.layer, row, checks.get(str(row.get("job_id"))))
                          for goal, row in covered.entries.items()}
            certified.update(covered=covered, keys={g: k for g, k in entry_keys.items() if k is not None})
            # Lean needs live witnesses for all of a derived goal's dependencies. If any comes from
            # a replay record, let certify combine it with the results of the goals this run checks.
            outside = {goal for goal, key in entry_keys.items() if key is not None and key in replayed}
            deferred.update(smt_cache.defer_derived(sources, outside))
            # Each entry on its one rung: the query it was proven on (`smt_cache.replay_rungs`).
            entries = {goal: smt_cache.replay_rungs(row, sources.smt_timeout, check=checks.get(str(row.get("job_id"))))
                       for goal, row in covered.entries.items()
                       if row.get("row") == "vc" and goal not in outside and goal not in deferred}
            return {**{goal: [] for goal in sources.vcs if goal not in outside and goal not in deferred and (
                goal not in covered.entries or covered.entries[goal].get("row") == "derived")}, **entries}

        select = replay

    picked: dict[tuple[str, str], tuple[Rung, ...]] | None = None
    if args.premises is not None:
        from ..ladder import declared_assumptions, declared_clauses, picked_goals, picked_rungs, picked_seconds

        model_text = layer.model.read_text(encoding="utf-8")
        declared = declared_clauses(model_text, layer.invariant_text())
        try:
            picked = picked_rungs(picked_goals(json.loads(args.premises.read_text(encoding="utf-8")), declared,
                                               declared_assumptions(model_text),
                                               {target: d.sources for target, d in derived.items()}),
                                  picked_seconds(args.premise_seconds))
        except ValueError as exc:
            raise SystemExit(f"--premises: {exc}") from exc
        chosen = picked

        def pick_premises(sources: Sources) -> dict[tuple[str, str], tuple[Rung, ...]]:
            missing = [f"{action}/{clause}" for action, clause in chosen if (action, clause) not in sources.vcs]
            if missing:
                raise ValueError(f"no goal {', '.join(missing)} in this check")
            return chosen

        select = pick_premises
        # Its goals are SMT's alone, from their premises: no attached proof is checked.
        omitted = [proof.file for proof in keys]
    if args.sweep is not None:
        select, picked = _sweep_selection(args, layer, captured)
        omitted = [proof.file for proof in keys]
    if args.action:
        # Keep derivation proofs for a scoped check. An action's derived goals can depend on them.
        own = {goal_theorem(DERIVATION, target) for target in derived}
        if args.action == DERIVATION:
            own.update(goal_theorem(DERIVATION, target)
                       for target in smt_cache.derivations(layer.model.read_text(encoding="utf-8")))
        else:
            own.update(proof.theorems[0] for proof in keys if proof.theorems[0].startswith(f"{args.action}_"))
        omitted = [*omitted, *(proof.file for proof in keys if proof.theorems[0] not in own
                               and proof.file not in omitted)]

    # Only these goals are needed for the initializer and derivation scopes. The initializer has no
    # action name in `#harness_check`; the derivation scope also filters Lean's report.
    initial = args.action == smt_cache.INITIALIZER
    if args.action in (smt_cache.INITIALIZER, DERIVATION) and select is None:
        select = lambda sources: [goal for goal in sources.vcs if goal[0] == args.action]  # noqa: E731

    proved: str | None = None
    proved_goals: list[str | None] = []
    if args.proof is not None:
        # Only the proof's own goal runs; the other single-theorem proofs are left out. A proof file that
        # declares more is kept: the proof may use what it declares.
        if args.proof not in [str(path.relative_to(manifest.root)) for path in layer.proofs]:
            raise SystemExit(f"--proof: {args.proof} is not attached to the {args.layer} layer")
        code = strip_comments((manifest.root / args.proof).read_text(encoding="utf-8"))
        joint = joint_goal(code)
        # The goals' theorems: the proof's own, or each of a joint proof's (`prove_veil_invariant_goals`).
        proved_goals = [*joint.goals] if joint is not None else [theorem_name(code)]
        proved = joint.theorem if joint is not None else proved_goals[0]
        omitted = [proof.file for proof in keys if proof.file != args.proof]

        def own_goal(sources: Sources) -> list[tuple[str, str]]:
            # The goals Veil names as the proof's theorems (`<action>_<property>`, `<property>_derived`).
            named = {name.removesuffix("_tr") if joint is not None else name for name in proved_goals if name}
            return [goal for goal in sources.vcs if goal_theorem(*goal) in named]

        select = own_goal

    def finish(payload: dict, raw: object) -> dict:
        """With the run's sources, and for an incremental check its reused goals."""
        if not isinstance(raw, dict):
            return payload
        # The derivations Lean elaborated (``derived``), by their text's digest: only these give the
        # certificate derived goals (`smt_cache.coverage`).
        made = raw.get("derived")
        elaborated = ({target: derived[target].sha for target in made if target in derived}
                      if isinstance(made, list) else None)
        payload["sources"] = {**raw, "proof_keys": [proof.to_object() for proof in keys],
                              "model_key": model_key,
                              "clause_shas": {name: text_digest(text) for name, text in clause_texts.items()},
                              **({"elaborated_derivations": elaborated} if elaborated is not None else {})}
        if args.incremental is not None:
            payload = smt_cache.merge(payload, Sources.from_object(raw), decided, action=args.action,
                                      rerun_unknown=args.rerun_unknown, deferred=deferred)
        if args.certificate is not None and "covered" in certified:
            payload = smt_cache.certify(payload, Sources.from_object(raw), certified["covered"],
                                        keys=certified["keys"], proofs=proof_entries, replayed=replayed, deferred=deferred)
        return payload

    try:
        result = check_layer(
            manifest,
            args.layer,
            timeout=args.timeout,
            keep_source=args.keep_source,
            **({"action": args.action} if args.action and not initial else {}),
            **({"progress_file": args.progress_file} if args.progress_file else {}),
            select=select,
            # A derivation goal's proof stays: an action's derived goal that runs stands on that goal.
            omit_proofs=[manifest.root / name for name in [*(name for name, row in reused.items()
                                                             if row.get("action") != DERIVATION), *omitted]],
            fmf=args.fmf,
            compose=False,
            # A replay of a certificate: a hand proof's `inveil_smgmt` gets 15 s, not 10, against machine load.
            hand_smgmt_seconds=REPLAY_HAND_SMGMT_SECONDS if args.certificate is not None else None,
        )
    except InputRefused as exc:
        # The agent's clauses or proofs, refused before Lean ran: a result that says so, not a crash.
        _emit(json.dumps({"result": "error", "errors": [str(exc)], "input_errors": [str(exc)],
                          "obligations": [], "failures": [], "established": False}, indent=2) + "\n", args.output)
        return 1
    except VeilTimeoutError as exc:
        payload = {"result": "timeout", "errors": [str(exc)], "obligations": [], "partial": True}
        if restarts := exc.details.get("worker_restarts"):
            payload["worker_restarts"] = restarts
            payload["worker_restart_log"] = exc.details["worker_restart_log"]
        if isinstance(exc, VeilMemoryError):
            payload["memory_budget"] = {key: exc.details[key] for key in
                                        ("resident_bytes", "memory_limit_bytes", "containment", "killed_by")
                                        if key in exc.details}
        if args.progress_file:
            payload["obligations"] = exc.details.get("obligations", [])
        payload = finish(payload, exc.details.get("sources"))
        if args.incremental is not None:
            payload.setdefault("mode", smt_cache.INCREMENTAL)
            payload["established"] = False
        if picked is not None:
            payload = _picked_only(payload, picked)
        if args.sweep is not None and picked is not None:
            payload = _sweep_summary(payload, picked)
        if args.certificate is not None:
            payload["established"] = False
        if args.proof is not None:
            payload = _proof_only(payload, proved, proved_goals)
        _emit(json.dumps(payload, indent=2) + "\n", args.output)
        return 1
    payload = result.to_object()
    payload = finish(payload, payload.get("sources"))
    if args.incremental is not None:
        # Whatever the run reached, never a full check's verdict.
        payload.update(mode=smt_cache.INCREMENTAL, established=False)
        if payload["result"] == "inductive":
            payload["result"] = "proven_incremental"
    if picked is not None:
        payload = _picked_only(payload, picked)
    if args.sweep is not None and picked is not None:
        payload = _sweep_summary(payload, picked)
    if args.proof is not None:
        payload = _proof_only(payload, proved, proved_goals)
    if args.certificate is not None and "covered" not in certified:
        # The run did not reach the selection: no goal was attempted.
        payload.update(established=False,
                       result=payload["result"] if payload["result"] in ("error", "timeout") else "error")
    layer_hashes = layer_fingerprint(captured, args.layer)
    # Goal ids let a later `request-revision` cite these obligations.
    for key in ("obligations", "failures"):
        items = payload[key]
        if isinstance(items, list):
            for obligation in items:
                if isinstance(obligation, dict):
                    obligation["id"] = obligation_id(obligation)
    payload["evidence"] = {
        "layer": args.layer,
        "input_hashes": fingerprint(captured),
        "layer_hashes": layer_hashes,
        "full_induction": result.status != "error" and not bool(args.action) and args.incremental is None and picked is None
        and args.proof is None,
    }
    unchanged = layer_fingerprint(inputs(manifest.root), args.layer) == layer_hashes
    if args.action:
        payload["scope"] = {"action": args.action, "full_induction": False}
        if payload["result"] == "inductive" and args.proof is None:
            payload["result"] = "action_proven"
    if not unchanged:
        payload.update(result="stale_inputs", established=False)
    _emit(json.dumps(payload, indent=2) + "\n", args.output)
    if args.incremental is not None:
        return 0 if payload["result"] == "proven_incremental" and unchanged else 1
    if picked is not None:
        return 0 if payload["result"] == "premises_proven" and unchanged else 1
    if args.proof is not None:
        return 0 if payload["proof"] == "accepted" and unchanged else 1
    if args.certificate is not None:
        return 0 if payload["result"] == "inductive" and unchanged else 1
    return 0 if result.status == "inductive" and unchanged else 1


def _sweep_selection(args: argparse.Namespace, layer: Any,
                     captured: dict[str, bytes | None]) -> tuple[Callable[[Any], Selection], dict]:
    """A premise sweep's ``select`` (`ladder.sweep_rungs`), and the dict of the goals it ran, with their rungs,
    which it fills once Lean has reported the check's sources. Refuses a malformed sweep before Lean runs."""

    from .. import smt_cache
    from ..ladder import (
        SWEEP_SECONDS,
        clause_components,
        declared_assumptions,
        declared_clauses,
        model_actions,
        picked_seconds,
        sweep_rungs,
        sweep_spec,
    )

    model_text = layer.model.read_text(encoding="utf-8")
    try:
        components = clause_components(layer.invariant_text())
        spec = sweep_spec(json.loads(args.sweep.read_text(encoding="utf-8")),
                          declared_clauses(model_text, layer.invariant_text()), declared_assumptions(model_text),
                          model_actions(model_text), components)
        seconds = picked_seconds(args.premise_seconds, SWEEP_SECONDS)
    except (ValueError, VeilRunnerError) as exc:
        raise SystemExit(f"--sweep: {exc}") from exc
    table = (smt_cache.parse(args.sweep_table.read_text(encoding="utf-8"))
             if args.sweep_table is not None and args.sweep_table.exists() else [])
    since: dict[str, str] | None = None
    if spec["since_job"] is not None:
        row = next((row for row in table if row.get("row") == "check" and row.get("layer") == args.layer
                    and row.get("job_id") == spec["since_job"] and isinstance(row.get("clauses"), dict)), None)
        if row is None:
            raise SystemExit(f"--sweep: no check {spec['since_job']} of the {args.layer} layer in the SMT results table")
        since = row["clauses"]
    ran: dict[tuple[str, str], tuple[Any, ...]] = {}

    def pick_sweep(sources: Any) -> dict[tuple[str, str], tuple[Any, ...]]:
        # The goals `certificate` lists as uncovered: the same computation (`smt_cache.layer_coverage`).
        open_goals = (smt_cache.layer_coverage(table, layer=args.layer, sources=sources, captured=captured).uncovered
                      if spec["goals"] == "open" else None)
        ran.update(sweep_rungs(spec, sources, components, seconds, open_goals=open_goals, since=since))
        return ran

    return pick_sweep, ran


def _sweep_summary(payload: dict, ran: Mapping[tuple[str, str], object]) -> dict:
    """A sweep's reply besides its goals' rows: how many goals it ran, how many it proved, and those
    left (each ``action/clause``), which a next sweep or the full check takes."""
    statuses = {(o.get("group"), o.get("clause")): o.get("status") for o in payload.get("obligations") or []
                if isinstance(o, dict)}
    left = sorted(f"{action}/{clause}" for action, clause in ran if statuses.get((action, clause)) != "proven")
    payload["sweep"] = {"goals": len(ran), "proven": len(ran) - len(left), "left": left}
    return payload


def _picked_only(payload: dict, picked: Mapping[tuple[str, str], object]) -> dict:
    """A picked-premises check's result (`--premises`): its goals only, never a full check's verdict:
    ``premises_proven`` when each is proven from its premises, else ``premises_unknown`` (a goal they
    do not suffice for is undecided, never a counterexample). A run that did not reach every goal (a
    Lean error, its time limit) keeps its status."""

    def wanted(item: object) -> bool:
        return isinstance(item, dict) and (str(item.get("group")), str(item.get("clause"))) in picked

    for key in ("obligations", "failures"):
        if isinstance(payload.get(key), list):
            payload[key] = [item for item in payload[key] if wanted(item)]
    statuses = {(o["group"], o["clause"]): o.get("status") for o in payload.get("obligations") or []}
    # No goal picked (a sweep that matched none ends in error): nothing proven to say so.
    if picked and payload.get("result") not in ("error", "timeout") and all(
        statuses.get(goal) in ("proven", "unknown") for goal in picked
    ):
        payload["result"] = ("premises_proven" if all(statuses[goal] == "proven" for goal in picked)
                             else "premises_unknown")
    from ..ladder import PREMISES

    payload.update(mode=PREMISES, established=False)
    return payload


def _proof_only(payload: dict, theorem: str | None, goals: list[str | None] | None = None) -> dict:
    """A proof check's result (`--proof`): the proof's own verdict, ``proof``, apart from the action's other
    goals, which it did not run: ``accepted`` when its goal (each of a joint proof's ``goals``) is proven by
    the attached proof (no ``sorry``) in a run with no Lean error, ``timeout`` when the run hit its limit, else
    ``rejected`` with Lean's errors (``proof_errors``). Never a full check's verdict."""

    from .. import smt_cache

    wanted = goals if goals is not None else [theorem]
    found = [next((o for o in payload.get("obligations") or []
                   if isinstance(o, dict) and name is not None and o.get("vc_name") == name), None) for name in wanted]
    errors = [str(error) for error in payload.get("errors") or []]
    goal = next((o for o in found if o is None or o.get("status") != "proven" or not smt_cache._interactive(o)),
                found[0] if found else None)
    if payload.get("result") == "timeout":
        verdict, reason = "timeout", "the run reached its time limit before the proof was checked"
    elif found and all(o is not None and o.get("status") == "proven" and smt_cache._interactive(o) for o in found) \
            and not errors:
        verdict, reason = "accepted", None
    else:
        verdict = "rejected"
        reason = ("Lean reported errors" if errors else
                  "the proof does not prove its goal" + (f" ({goal.get('status')}: "
                  f"{'; '.join(map(str, goal.get('diagnostics') or []))})" if goal is not None else ""))
    payload.update(mode=smt_cache.PROOF, established=False, proof=verdict, proof_theorem=theorem,
                   **({"proof_reason": reason} if reason else {}), **({"proof_errors": errors} if errors else {}))
    if verdict != "timeout":
        payload["result"] = f"proof_{verdict}"
    return payload


def _check_decomposition(args: argparse.Namespace) -> int:
    from .. import composition

    manifest = load_inference_manifest(args.inference_manifest)
    layer = manifest.layer(composition.load(args.manifest).layer)
    result = composition.run(args.manifest, phase=args.phase, module=layer.module, model_path=layer.model,
                             invariants_file=layer.invariants,
                             validation_profile=manifest.validation.profile if manifest.validation else None,
                             walkable=layer.layer == "concrete", component=args.component,
                             obligation=args.obligation, depth=args.depth, seed=args.seed, walks=args.walks,
                             steps=args.steps, tactic=args.tactic, timeout=args.timeout)
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output is not None:
        args.output.write_text(rendered)
    print(rendered, end="")
    return 0 if result.get("status") in ("checked", "unsat", "tested") else 1
