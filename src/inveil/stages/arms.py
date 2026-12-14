"""The arms a package's verified invariant can come from, and the gate behind each."""

from __future__ import annotations

import json
from pathlib import Path

from ..inference import load_inference_manifest
from ..layers import LAYER_RESULTS
from ..manifest import ManifestError
from ..review import RecordClient, holds
from .base import Stage, latest_record

#: The result file each arm's verdict is written to, and the gate behind it
#: (`Stage._ledger_gate`): the full check of the layer the arm's invariant is on.
ARM_GATES = {"baseline": LAYER_RESULTS["baseline"], "concrete": LAYER_RESULTS["concrete"],
             "components": LAYER_RESULTS["concrete"]}


#: The layer of each arm's invariant in the nested package.
ARM_LAYERS = {"baseline": "baseline", "concrete": "concrete", "components": "concrete"}


def _claimed_arms(package: Path) -> list[tuple[str, Path, bool]]:
    """Each arm with a clause file on disk, in order of preference, and
    whether its result file claims a verified invariant."""

    try:
        manifest = load_inference_manifest(package / "inference.json")
    except ManifestError:
        return []

    def claim(item: str, key: str, value: object) -> bool:
        try:
            result = json.loads((package / item).read_text())
        except (OSError, UnicodeError, json.JSONDecodeError):
            return False
        return isinstance(result, dict) and result.get(key) == value

    arms: list[tuple[str, Path, bool]] = []
    baseline = manifest.baseline
    if baseline is not None and baseline.invariants is not None and baseline.invariants.is_file():
        arms.append(("baseline", baseline.invariants, claim(ARM_GATES["baseline"], "result", "inductive")))
    concrete = manifest.concrete.invariants
    if concrete is not None and concrete.is_file():
        arms.append(("concrete", concrete, claim(ARM_GATES["concrete"], "result", "inductive")))
    return arms


def verified_arm(package: Path, ledger: RecordClient | None = None) -> tuple[str, Path] | None:
    """The arm whose verified invariant a TLAPS back-translation starts from.

    An arena package holds one arm, so there is at most one candidate; a
    package holding both prefers the direct arm's clauses, which are stated on
    the concrete model as they stand. ``None`` when neither arm has a verified
    result.

    With a ``ledger``, an arm is verified only by a current, protected record
    of its check that holds; without one, by its result file, which an agent
    could have written (the caller says so).
    """

    for arm, clauses, claimed in _claimed_arms(package):
        if ledger is None:
            if claimed:
                return arm, clauses
            continue
        item = ARM_GATES[arm]
        query, expect = Stage._gate_query(item)
        record = latest_record(ledger, package, query, expect)
        if record is not None and holds(record):
            return arm, clauses
    return None
