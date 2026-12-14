"""Stage a ghost delivery as a single checked erasure step."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from .. import chain, safe_io
from ..chain_step0 import reuse_declared_types
from ..inductive import execution_source
from ..inference import CHAIN_STORE, load_inference_manifest
from ..lean_policy import strip_comments


def stage_ghost(package: Path, dest: Path, name: str) -> Path:
    """The model review alone cannot transport safety to the original model.

    Reuse the original declarations and give #chain_ghost the full set of
    original invariants and safety properties. A delivery with no provable
    erasure fails the same Lean check as any other exported chain.
    """
    manifest = load_inference_manifest(package / "inference.json")
    target = manifest.ghost_layer()
    original = execution_source(safe_io.read_text(package, manifest.concrete.model))
    candidate = execution_source(safe_io.read_text(package, target.model))
    prelude, _ = chain.split_prelude(original)
    ghost_prelude, body = chain.split_prelude(candidate)
    if ghost_prelude != prelude:
        raise ValueError("the ghost model does not share the original Lean prelude")
    v0, v1 = name + "_v0", name + "_v1"
    first = chain.rename_module(original, v0)
    if not re.search(r"^#register_module\b", strip_comments(first), re.MULTILINE):
        first = first.replace("-- INVEIL_CHECK", "#register_module")
    props = re.findall(
        r"^(?:invariant|safety)\s+\[([A-Za-z_]\w*)\]",
        strip_comments(first),
        re.MULTILINE,
    )
    if not props:
        raise ValueError("no original property for the ghost erasure")
    start = CHAIN_STORE / "v0" / (v0 + ".lean")
    head = CHAIN_STORE / "v1" / (v1 + ".lean")
    safe_io.write_text(dest, start, first)

    def rename(text: str) -> str:
        return re.sub(r"\b" + re.escape(target.module) + r"\b", v1, text)

    second = chain._prelude_scope(prelude) + body
    second = reuse_declared_types(first, second, v0)
    safe_io.write_text(dest, head, rename(second))
    copied: dict[str, Any] = {
        "module": v1,
        "model": str(head),
        "invariants": "clauses.lean",
    }
    safe_io.write_text(dest, Path("clauses.lean"), rename(target.invariant_text()))
    for i, path in enumerate(target.proofs):
        path_out = Path("proofs") / f"proof{i}.lean"
        safe_io.write_text(dest, path_out, rename(safe_io.read_text(package, path)))
        copied.setdefault("proofs", []).append(str(path_out))
    for kind, path in target.lemmas:
        path_out = Path("lemmas") / kind / path.name
        safe_io.write_text(dest, path_out, rename(safe_io.read_text(package, path)))
        copied.setdefault("lemmas", {}).setdefault(kind, []).append(str(path_out))
    clauses = ", ".join(props)
    step = (
        f"import {v0}\nimport {v1}\n\nset_option veil.smt.trust false\n"
        f"#chain_ghost AddGhostState : {v0} => {v1}\n"
        f"  preserve [{clauses}] from [{clauses}]\n"
    )
    safe_io.write_text(dest, CHAIN_STORE / "steps/AddGhostState.lean", step)
    output = dest / "inference.json"
    safe_io.write_json(
        dest,
        output,
        {
            "schema": 1,
            "backend": "veil",
            "kind": "inference",
            "concrete": {"module": v0, "model": str(start)},
            "sketches": {"chain": copied},
        },
    )
    return output
