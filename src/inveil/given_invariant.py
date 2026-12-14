"""Driver-owned input and acceptance for a fixed-invariant proof run."""
from __future__ import annotations

import copy
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import safe_io
from .inductive import text_digest
from .inference import check_layer, load_inference_manifest
from .lean_policy import clauses_only
from .ledger import stored_result
from .problem import file_names
from .review import RecordClient

REPORT_FILE = "given-counterexample.json"
GIVEN_NOT_INDUCTIVE = 71


def counterexample_report(package: Path) -> dict[str, str] | None:
    """Read an author's diagnosis, with explicit provenance in the run outcome."""
    try:
        data = json.loads(safe_io.read_text(package, package / REPORT_FILE))
    except (OSError, ValueError):
        return None
    fields = ("action", "clause", "evidence")
    if not isinstance(data, dict) or any(
        not isinstance(data.get(key), str) or not data[key].strip() for key in fields
    ):
        return None
    return {key: data[key].strip() for key in fields}


def _manifest(package: Path) -> dict[str, Any]:
    data = json.loads(safe_io.read_text(package, package / "inference.json"))
    return data


def _problem(data: dict[str, Any]) -> dict[str, Any]:
    # The checker registers checked proof and lemma files in these two fields.
    data = copy.deepcopy(data)
    for key in ("proofs", "lemmas"):
        data["baseline"].pop(key, None)
    return data


@dataclass
class GivenInvariant:
    package: Path
    clauses: str
    manifest: dict[str, Any]

    @classmethod
    def prepare(cls, package: Path, source: Path, *, resume: bool, dry: bool) -> GivenInvariant:
        clauses = source.read_text(encoding="utf-8")
        problems = clauses_only(clauses, "given invariant")
        if problems or not clauses.strip():
            raise ValueError("; ".join(problems) or "empty given invariant")
        data = _manifest(package)
        if "baseline" not in data:
            data["baseline"] = {"invariants": "baseline-invariants.lean"}
            if not dry:
                safe_io.write_json(package, package / "inference.json", data)
        if not dry:
            target = load_inference_manifest(package / "inference.json").layer("baseline")
            if target.invariants is None:
                raise ValueError("baseline needs a clause file")
            if target.invariants.relative_to(package).as_posix() in {"inference.json", *file_names(data)}:
                raise ValueError("baseline clause file overlaps a protected input")
            if not resume:
                safe_io.write_text(package, target.invariants, clauses)
        return cls(package, clauses, _problem(data))

    @property
    def digest(self) -> str:
        return text_digest(self.clauses)

    def precheck(self, ledger: RecordClient, timeout: int) -> dict[str, Any]:
        """Run the seed through the checker before the proof author starts.
        The usual incremental table keeps the SMT work for the author's turn."""
        check = ledger.run_tool(self.package, {"kind": "invariants", "layer": "baseline",
                                               "mode": "incremental", "wait": True}, timeout_seconds=timeout)
        if not check.get("inputs_unchanged"):
            raise ValueError("the checker could not establish the seed's input snapshot")
        result = json.loads(stored_result(self.package, check["job_id"]))
        if result.get("input_errors"):
            raise ValueError("\n".join(result["input_errors"]))
        obligations = result.get("obligations", [])
        counts = dict.fromkeys(("proven", "unknown", "failed"), 0)
        counts.update(Counter(o["status"] for o in obligations))
        return {
            "job_id": check["job_id"],
            "state": check["state"],
            "counts": counts,
            "errors": result.get("errors", []),
            "failed_goals": [f"{o['group']}/{o['clause']}" for o in obligations if o["status"] == "failed"],
        }

    def verify(self, timeout: int) -> None:
        if _problem(_manifest(self.package)) != self.manifest:
            raise ValueError("the input manifest changed")
        manifest = load_inference_manifest(self.package / "inference.json")
        # The protected gate has checked every VC. Elaborate the same clauses and
        # attachments, comparing the non-derived predicates before solver work.
        result = check_layer(manifest, "baseline", given=self.clauses, timeout=timeout, select=lambda _: {})
        if result.errors or result.sources is None:
            raise ValueError("\n".join(result.errors) or "missing elaborated clauses")
