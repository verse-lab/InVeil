"""Kernel-check a proof against the negation of a registered target on the original model."""

from __future__ import annotations

import json
import re
import secrets
import tempfile
import time
from pathlib import Path
from textwrap import indent

from . import chain, problem
from .chain_tools import model_base_name
from .lean_policy import forbidden
from .ledger import digest
from .module_cache import export_models
from .pipeline.chain import target_property
from .simulation import bundle_sources


def check(captured: dict[str, bytes | None], proof: str, *, timeout: int, stage: str = "chain",
          goal: str | None = None) -> dict:
    if not isinstance(proof, str) or not proof.strip():
        raise ValueError("supply the Lean tactics proving the negated target")
    if problems := forbidden(proof, "refutation"):
        return {"certified": False, "reason": "\n".join(problems)}
    data = json.loads(captured["inference.json"] or b"{}")
    concrete = data["concrete"]
    if stage not in ("chain", "direct"):
        raise ValueError("refutation requires the chain or direct stage")
    if goal is not None and (stage != "direct" or not isinstance(goal, str)
                             or not re.fullmatch(r"[A-Za-z_][\w']*", goal) or goal not in concrete.get("theorem_goal", [])):
        raise ValueError("goal must name a declared concrete.theorem_goal in the direct stage")
    if stage == "chain" and any(concrete.get(k) for k in ("temporal", "refinement_goal", "theorem_goal")):
        raise ValueError("named proof obligations run in the direct stage")
    model = captured[problem.model_name(data)]
    if model is None:
        raise ValueError("missing original model")
    original = model.decode()
    with tempfile.TemporaryDirectory(prefix="inveil-refutation-") as tmp:
        root = Path(tmp)
        runner = chain.LeanRunner(root, deadline=time.monotonic() + timeout)
        if stage == "chain":
            # Rebuild the gate's version zero even after the working chain is gone.
            store = chain.Store(root, model_base_name(original), runner)
            store.snapshot(original)
            clauses = target_property(store.signature(0), original)
            if isinstance(clauses, str):
                raise ValueError(clauses)
            module = store.module(0)
            statement = chain.refutation_statement(module, clauses)
            header = f'import {module}\nimport VeilChain'
        else:
            module = concrete["module"]
            if not re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", module):
                raise ValueError("invalid concrete module name")
            model_path = root / "Model.lean"
            model_path.write_text(original)
            model_path.write_text(export_models(bundle_sources([model_path], extra_imports=("import VeilRefinement.Registry",))))
            output = runner.compile(model_path, "Model")
            if chain.lean_errors(output) or chain.run_stopped(output) or not (runner.build / "Model.olean").is_file():
                return {"certified": False, "reason": output[-4000:] or "model did not compile"}
            header = "import Model\nimport VeilChain\nimport VeilRefinement.Frontend"
            statement = (f"¬ (theorem_goal_type {module} {goal})" if goal is not None
                         else f"¬ (direct_safety_type {module})")
        nonce = secrets.token_hex(16)
        source = root / "Refutation.lean"
        source.write_text(f'{header}\n\n'
                          f'theorem ChainRefutation : {statement} := by\n{indent(proof, "  ")}\n\n'
                          f'set_option chain.auditNonce "{nonce}"\n#chain_audit ChainRefutation\n')
        output = runner.run(source)
        verdict = chain.verdict(output, nonce=nonce, theorems=["ChainRefutation"])
        if not verdict.accepted or chain.run_stopped(output):
            return {"certified": False, "reason": output[-4000:] or "missing kernel audit"}
        return {"certified": True, "method": "Lean refutation", "statement": statement,
                "model_sha": digest(model), "proof": proof, "stage": stage, "module": module,
                **({"goal": goal, "goal_kind": "theorem_goal"} if goal is not None else {})}
