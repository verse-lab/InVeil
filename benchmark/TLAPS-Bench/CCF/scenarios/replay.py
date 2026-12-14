"""Replay the pinned TLAPS-Bench CCF schedules on the shared Veil model."""

from __future__ import annotations

import json
import subprocess
from collections.abc import Iterator
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from inveil.instance_cfg import instance_terms, read_cfg

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent
ROOT = PACKAGE.parents[2]
NAMES = ("reconfiguration", "rollback", "retirement")


def results(output: str) -> Iterator[dict[str, Any]]:
    """Read the guided walk's JSON records from Lean's output."""
    decoder = json.JSONDecoder()
    index = 0
    while (start := output.find("{", index)) >= 0:
        try:
            row, end = decoder.raw_decode(output, start)
        except json.JSONDecodeError:
            index = start + 1
            continue
        index = end
        if isinstance(row, dict) and row.get("kind") == "guided_walk":
            yield row


def main() -> None:
    subprocess.run(
        ["lake", "build", "VeilRefinement.GuidedWalk", "VeilRefinement.TLA",
         "VeilRefinement.TLA.FinMap", "VeilRefinement.TLA.FinSetOfTSet"],
        cwd=ROOT, check=True,
    )
    model = (PACKAGE / "CCFProof.lean").read_text(encoding="utf-8")
    support = (PACKAGE / "Support.lean").read_text(encoding="utf-8")
    sorts, theory = instance_terms(read_cfg(PACKAGE / "instance.toml"))
    predicates = (HERE / "Predicates.lean").read_text(encoding="utf-8")
    join = json.loads((HERE / "reconfiguration.json").read_text(encoding="utf-8"))

    with TemporaryDirectory(prefix="inveil-ccf-guided-") as work:
        workdir = Path(work)
        checks = [support, 'set_option refinement.execution "interpreted"',
                  "set_option refinement.requireExact true", predicates]
        lengths = []
        for name in NAMES:
            stages = join
            if name != "reconfiguration":
                stages = join + json.loads((HERE / f"{name}.json").read_text(encoding="utf-8"))
            lengths.append(len(stages))
            pattern = workdir / f"{name}.json"
            pattern.write_text(json.dumps({"bfsStall": 0, "bfsDepth": 1, "stages": stages}), encoding="utf-8")
            checks.append(
                f"#guided_walk {sorts} {theory} {json.dumps(str(pattern))} "
                f"(seed := 42) (numTraces := 40) (maxSteps := {len(stages)}) (timeLimit := 40)"
            )
        source = workdir / "Scenarios.lean"
        source.write_text(
            "import VeilRefinement.GuidedWalk\n" + model.replace("-- INVEIL_CHECK", "\n".join(checks), 1),
            encoding="utf-8",
        )
        run = subprocess.run(
            ["lake", "env", "lean", "-j2", str(source)],
            cwd=ROOT, text=True, capture_output=True, timeout=600,
        )

    if run.returncode:
        raise SystemExit(run.stderr + run.stdout[-6000:])
    rows = list(results(run.stdout))
    if len(rows) != len(NAMES):
        raise SystemExit(f"Expected {len(NAMES)} guided walk results, got {len(rows)}")
    for index, name in enumerate(NAMES):
        length = lengths[index]
        row = rows[index]
        witness = row.get("witness", {})
        if row["result"] != "pattern_found" or witness.get("matched_steps") != list(range(1, length + 1)):
            raise SystemExit(f"{name}: no replay of all {length} scheduled steps ({row['result']})")
        if (violation := witness["safety_violation"]) is not None:
            raise SystemExit(f"{name}: safety violation at state {violation['state']}: {violation['clauses']}")
        if name == "rollback":
            step = witness["trace"]["states"][34]["transition"]
            if not any(arg["name"] == "d" and arg["value"] == "AEConflictThenNoConflict" for arg in step["args"]):
                raise SystemExit("rollback: step 34 did not take AEConflictThenNoConflict")
        print(f"{name}: replayed {length} scheduled steps")


if __name__ == "__main__":
    main()
