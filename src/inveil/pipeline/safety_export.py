"""Export each proved safety target after its inference run has finished."""

from __future__ import annotations

import json
import os
import re
import secrets
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .. import chain, chain_tools, safe_io
from ..inductive import text_digest
from ..inference import CHAIN_LAYER, load_inference_manifest
from ..lean import repository_root, run_command, smgmt_environment
from ..lean_policy import strip_comments
from ..workspace import package_of
from .chain import RESULT, safety_clauses


@dataclass(frozen=True)
class SafetyExport:
    root: Path
    name: str
    layer: str
    premises: str


def prepare(root: Path, result_layer: str, ledger: Any) -> SafetyExport | None:
    """Snapshot solver inputs while the driver still owns its checker session."""
    if result_layer not in ("chain", "baseline", "ghost"):
        return None
    package = package_of(root)
    concrete = load_inference_manifest(package / "inference.json").concrete
    if not safety_clauses(strip_comments(safe_io.read_text(package, concrete.model))):
        return None
    name = re.sub(r"[^A-Za-z0-9_]", "_", concrete.module)
    name = name.removesuffix("Concrete") or name
    if not name[0].isalpha():
        name = "Model" + name
    if result_layer == "chain":
        gate = json.loads(safe_io.read_text(package, Path(RESULT)))
        premises = safe_io.read_text(
            package, chain_tools.STORE / chain.CERTIFICATE_DIR / "rungs.json"
        )
        if gate.get("accepted") is not True or gate.get("certificate", {}).get(
            "rungs_sha"
        ) != text_digest(premises):
            raise ValueError(
                "solver selections do not match the accepted chain certificate"
            )
        layer = CHAIN_LAYER
    else:
        # Read the same checker-owned replay selections used for a chain head.
        selection = ledger.client.call(
            package, "driver", "safety_premises", {"layer": result_layer}
        )
        if not isinstance(selection.get("rungs"), dict):
            raise ValueError(f"missing {result_layer} replay selections")
        premises = json.dumps(selection, sort_keys=True)
        layer = result_layer
    return SafetyExport(root, name, layer, premises)


def _publish(root: Path, source: Path) -> Path:
    """Only the checked Lean modules and their solver inputs belong in the run."""
    files = [Path("Original.lean"), Path("Safety.lean")]
    files.extend(f.relative_to(source) for f in source.glob("V[0-9]*.lean"))
    files.extend(f.relative_to(source) for f in source.glob("Steps/*.lean"))
    if safe_io.is_regular_file(source, Path("Premises.json")):
        files.append(Path("Premises.json"))
    output = root / "Proofs" / source.name
    nonce = secrets.token_hex(12)
    staged = output.with_name(".building-" + nonce)
    safe_io.make_dir(root, staged)
    for path in files:
        safe_io.create_bytes(root, staged / path, safe_io.read_bytes(source, path))
    # Keep an earlier export intact on resume. Never merge old steps into the new chain.
    backup = output.with_name(f".{source.name}-previous-{nonce}")
    existing = safe_io.dir_identity(root, output)
    if existing is not None:
        safe_io.rename_aside(root, output, backup.name)
    try:
        safe_io.rename_aside(root, staged, output.name)
    except OSError:
        if existing is not None:
            safe_io.rename_aside(root, backup, output.name)
        raise
    return output / "Safety.lean"


def export(proof: SafetyExport) -> Path:
    """Generate and check a fresh proof in isolation, then publish its source."""
    repo = repository_root()
    with tempfile.TemporaryDirectory(prefix="inveil-safety-") as temp:
        work = Path(temp).resolve()
        recipe = work / "rungs.json"
        recipe.write_text(proof.premises, encoding="utf-8")
        source = work / "Proofs" / proof.name
        manifest = package_of(proof.root) / "inference.json"
        layer = proof.layer
        if layer == "ghost":
            from .ghost_export import stage_ghost

            staging = work / "ghost"
            staging.mkdir()
            manifest = stage_ghost(manifest.parent, staging, proof.name)
            layer = CHAIN_LAYER
        argv = [
            sys.executable,
            str(repo / "scripts/export-safety"),
            "--manifest",
            str(manifest),
            "--layer",
            layer,
            "--premises",
            str(recipe),
            "--name",
            proof.name,
            "--out",
            str(source),
        ]
        env = smgmt_environment(repo)
        env["PATH"] = (
            str(Path(env["SMT_CVC5_PATH"]).parent)
            + os.pathsep
            + os.environ.get("PATH", os.defpath)
        )
        result = run_command(argv, cwd=repo, timeout=7200, env=env)
        if result.returncode:
            raise ValueError(
                (result.stderr or result.stdout or "safety export failed").strip()[
                    -2000:
                ]
            )
        summary = json.loads(result.stdout.strip().split("\n")[-1])
        audit = summary.get("audit") if isinstance(summary, dict) else None
        if (
            not isinstance(audit, dict)
            or summary.get("accepted") is not True
            or summary.get("theorem") != proof.name + "Safety"
            or audit.get("kind") != "chain_audit"
            or audit.get("theorem") != summary["theorem"]
            or audit.get("accepted") is not True
            or audit.get("rejected") != []
            or "unchecked" in audit
        ):
            raise ValueError("the final safety theorem has no accepted chain audit")
        return _publish(proof.root, source)
