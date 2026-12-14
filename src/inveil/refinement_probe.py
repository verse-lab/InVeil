"""A cost estimate for a candidate entry of the abstraction stage's criterion
(`inveil.abstraction_criterion`): what the stage's judge sizes the
criterion's instances with. It runs the entry's generated check for a short
time and extrapolates; nothing is checked or recorded, and it is never
evidence.

* ``bfs``: the search's layers (`Config.probeLayers`: when the search was first
  seen past each depth, and the states found by then), extrapolated by the
  last observed growth ratio to the depth (or, with none, until the budget)
  that fits the verdict bfs's share of an auto check at the check limit
  (`refinement_budget.verdict_bfs_seconds`). A search that closed within the
  probe is exact.
* ``walk``: the walks' throughput (traces and steps per minute) and the
  coverage of the prefix. A walk never closes: no coverage is extrapolated,
  and an action the prefix did not fire may fire later.
* ``abstract_model``: whether the abstract model's search closed within the
  probe, and how far it got. Veil's own model checker reports no layers: no
  extrapolation.

A bfs or walk entry's estimate also gives both instances' sizes (`sizes`),
computed before any search from the instances the criterion declares: each
sort's cardinality, each immutable theory field's table size, and an upper
bound on the state space (`sizes_estimate`).
"""

from __future__ import annotations

import math
from typing import Any

from .abstraction_criterion import Entry, config_overrides, declaration_name
from .inference import (
    CheckSpec,
    InferenceManifest,
    agent_parts,
    bound_source,
    bundle_setup,
    check_abstract_model,
    check_parts,
    refuse_agent_sources,
)
from .lean import VeilRunnerError
from .refinement_budget import verdict_bfs_seconds, walk_minutes
from .simulation import run_refinement_check, run_refinement_sizes

#: The most layers an estimate extrapolates past the probed prefix.
MAX_ESTIMATED_LAYERS = 64


def _number(value: object) -> float | None:
    return float(value) if isinstance(value, (int, float)) and not isinstance(value, bool) else None


def bfs_estimate(result: dict[str, Any], *, budget_seconds: float, target_depth: int | None) -> dict[str, Any]:
    """How deep a search of ``budget_seconds`` is likely to get, from a probe's
    sampled ``layers`` (cumulative states and milliseconds by depth). The
    samples are as coarse as the search's progress: one may span several
    layers (``layers_spanned``), whose states it averages. Per layer beyond
    the prefix the states grow by the last two samples' per-layer ratio, each
    taking the last sample's time per state. ``fits_depth`` is the deepest
    layer likely to complete in the budget, at most ``target_depth``;
    ``closes`` whether the probe's own search closed."""

    closed = (result.get("termination_reason") or {}).get("kind") == "explored_all_reachable_states"
    samples = [(int(layer["depth"]), _number(layer.get("states")) or 0., _number(layer.get("elapsed_ms")) or 0.)
               for layer in result.get("layers") or [] if isinstance(layer, dict)
               and isinstance(layer.get("depth"), int)]
    layers: list[dict[str, Any]] = []
    previous_depth, previous_states, previous_ms = -1, 0., 0.
    for depth, states, elapsed in samples:
        layers.append({"depth": depth, "layers_spanned": depth - previous_depth,
                       "states": round(states - previous_states), "seconds": round((elapsed - previous_ms) / 1000, 3),
                       "cumulative_seconds": round(elapsed / 1000, 3), "observed": True})
        previous_depth, previous_states, previous_ms = depth, states, elapsed
    basis = f"{len(samples)} sampled layer(s)"
    if closed:
        explored = _number(result.get("explored_states"))
        seconds = (_number(result.get("elapsed_ms")) or previous_ms) / 1000
        return {"closes": True, "explored_states": explored, "seconds": round(seconds, 3),
                "fits": seconds <= budget_seconds, "fits_depth": None, "layers": layers,
                "estimate_basis": "the probe's search closed: exact"}
    fits_depth = max((layer["depth"] for layer in layers if layer["cumulative_seconds"] <= budget_seconds),
                     default=None)
    if len(layers) >= 2 and layers[-2]["states"] > 0 and layers[-1]["states"] > 0:
        last_sample, before = layers[-1], layers[-2]
        # Per layer: each sample's states averaged over the layers it spans,
        # the ratio between them spread over the layers between their middles.
        mean = last_sample["states"] / last_sample["layers_spanned"]
        earlier = before["states"] / before["layers_spanned"]
        ratio = (mean / earlier) ** (2 / (last_sample["layers_spanned"] + before["layers_spanned"]))
        per_state = last_sample["seconds"] / last_sample["states"]
        states, total = mean, last_sample["cumulative_seconds"]
        last = layers[-1]["depth"] + MAX_ESTIMATED_LAYERS if target_depth is None else target_depth
        for depth in range(layers[-1]["depth"] + 1, last + 1):
            states *= ratio
            if states < 1:
                basis += "; the extrapolated layers shrink to nothing: the search likely closes"
                break
            total += states * per_state
            layers.append({"depth": depth, "states": round(states), "seconds": round(states * per_state, 3),
                           "cumulative_seconds": round(total, 3), "observed": False})
            if total > budget_seconds:
                break
            fits_depth = depth
        basis += f"; growth ratio {ratio:.3g} per layer and {per_state * 1000:.3g} ms per state, from the last layer"
    else:
        basis += "; too few to extrapolate"
    if target_depth is not None and fits_depth is not None:
        fits_depth = min(fits_depth, target_depth)
    return {"closes": False, "fits_depth": fits_depth, "layers": layers, "estimate_basis": basis}


def walk_estimate(result: dict[str, Any], *, seconds: float, minutes: float | None) -> dict[str, Any]:
    """The walks' throughput over the probe's ``seconds``, and what it would
    run in the entry's ``minutes``. Coverage is the prefix's alone."""

    elapsed = (_number(result.get("elapsed_ms")) or seconds * 1000) / 1000 or seconds
    traces = _number(result.get("traces_run")) or 0.
    steps = sum(_number(v) or 0. for v in (result.get("transitions_checked") or {}).values())
    coverage = result.get("action_coverage") or {}
    estimate: dict[str, Any] = {
        "traces_per_minute": round(traces / elapsed * 60, 1), "steps_per_second": round(steps / elapsed, 1),
        "max_steps": result.get("max_steps"), "action_coverage": coverage,
        "never_fired": sorted(name for name, count in coverage.items() if not count),
        "estimate_basis": f"{elapsed:.3g} s of walks; coverage is the prefix's and is not extrapolated"}
    if minutes is not None:
        estimate["traces_in_minutes"] = round(traces / elapsed * minutes * 60)
    return estimate


def _product(values: list[Any]) -> int | None:
    product = 1
    for value in values:
        if not isinstance(value, int):
            return None
        product *= value
    return product


def sizes_estimate(side: dict[str, Any]) -> dict[str, Any]:
    """One instance's sizes, from its cardinalities (`#refinement_sizes`): each
    sort's; each immutable (theory) field's table, the entries of its domain;
    and the state space's upper bound in bits, the sum over mutable fields of
    entries × log2(codomain), counting every function of the fields' types
    (reachable or not). A field with a domain or codomain of unknown size (no
    finite size, or more than 2^64 values) makes the bound unknown
    (`unbounded_fields`)."""

    tables: dict[str, int | None] = {}
    bits = 0.0
    unbounded = []
    for field in side.get("fields", []):
        entries = _product(field.get("domain", []))
        if not field.get("mutable"):
            tables[field["name"]] = entries
            continue
        codomain = field.get("codomain")
        if entries is None or not isinstance(codomain, int):
            unbounded.append(field["name"])
        elif codomain > 1:
            bits += entries * math.log2(codomain)
    return {"instance": side.get("instance"), "sorts": side.get("sorts", {}), "theory_tables": tables,
            "state_space_bits": None if unbounded else round(bits, 2), "unbounded_fields": unbounded}


def run_entry(manifest: InferenceManifest, entry: Entry, *, seconds: float,
              execution: str | None = None) -> dict[str, Any]:
    """Run a bfs or walk ``entry``'s generated check for about ``seconds``
    under the verdict check's Config, and return its result: a bfs's with its
    sampled layers and its actions' `first_fired` (`Config.probeLayers`).
    ``execution``: as `run_refinement_check`'s."""

    refinement = manifest.require_refinement()
    verdict = refinement.check(refinement.verdict)
    check = CheckSpec(name=entry.check, mode=entry.mode, source=bound_source(manifest, entry), config=verdict.config)
    parts = check_parts(manifest, check, recorded=True)
    refuse_agent_sources(agent_parts(manifest, check, bound=True))
    overrides = config_overrides(entry) + (["probeLayers := true"] if entry.mode == "bfs" else [])
    result = run_refinement_check(parts[-1], models=parts[:-1], setup=bundle_setup(manifest, check),
                                  name=declaration_name(entry.check),
                                  config=verdict.config, overrides=overrides, mode=entry.mode,
                                  time_limit=round(seconds) if entry.mode == "walk" else None,
                                  timeout=lean_seconds(seconds), execution=execution).result
    return {**result, "model": manifest.check_model_name(entry.mode)}


def lean_seconds(seconds: float) -> int:
    """A probe's Lean run limit: the search's seconds and its reporting
    margins (`refinement_budget.lean_seconds`), which leave a run under 50 s
    no search."""

    return max(round(seconds) + 12, 50)


def probe_entry(manifest: InferenceManifest, entry: Entry, *, seconds: float) -> dict[str, Any]:
    """Run ``entry``'s generated check for about ``seconds`` and estimate
    (`bfs_estimate`, `walk_estimate`, or the abstract model's search as far as
    it got). bfs and walk entries run under the verdict check's Config."""

    refinement = manifest.require_refinement()
    timeout = lean_seconds(seconds)
    if entry.mode == "abstract_model":
        # As the check runs it: the search for the probe's seconds, beside the compilation allowance.
        validation = check_abstract_model(manifest, bound_source(manifest, entry), timeout=lean_seconds(seconds))
        found = validation.to_object()
        return {"mode": entry.mode, "result": found, "estimate": {
            "closes": bool(found.get("exhaustive")), "explored_states": found.get("explored_states"),
            "estimate_basis": "the abstract model's search within the probe; no layers to extrapolate"}}
    verdict = refinement.check(refinement.verdict)
    generated = bound_source(manifest, entry)
    check = CheckSpec(name=entry.check, mode=entry.mode, source=generated, config=verdict.config)
    parts = check_parts(manifest, check, recorded=True)
    refuse_agent_sources(agent_parts(manifest, check, bound=True))
    # Before any search: both instances' sizes, as the criterion declares them.
    try:
        raw = run_refinement_sizes(parts[-1], models=parts[:-1], setup=bundle_setup(manifest, check),
                                   name=declaration_name(entry.check),
                                   concrete=manifest.model_for_check(entry.mode).module,
                                   abstract=manifest.layer("abstract").module,
                                   timeout=timeout)
        sizes: dict[str, Any] = ({side: sizes_estimate(raw[side]) for side in ("concrete", "abstract")}
                                 if "concrete" in raw else {"error": raw.get("error") or "no sizes reported"})
    except VeilRunnerError as exc:
        sizes = {"error": str(exc)}
    result = run_entry(manifest, entry, seconds=seconds)
    if entry.mode == "bfs":
        estimate = bfs_estimate(result, budget_seconds=verdict_bfs_seconds(), target_depth=entry.depth)
    else:
        estimate = walk_estimate(result, seconds=seconds,
                                 minutes=walk_minutes(entry.minutes) if entry.minutes is not None else None)
    estimate["sizes"] = sizes
    return {"mode": entry.mode, "result": {k: v for k, v in result.items() if k != "layers"}, "estimate": estimate}
