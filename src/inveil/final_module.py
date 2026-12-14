"""A layer's module as a final check compiles it: its clauses, its hand proofs (spliced and audited),
and ``#inveil_gen_theorems``, which declares one theorem per VC (a hand proof's, or the solver's as a
registered SMT VC axiom). With ``#shrink_vc_premises`` before it, each goal the certificate decides by
SMT is attempted on the rung its entry recorded.

Neutral ground for the final checks that need the module itself (its olean), not only a verdict:
the refinement chain's gate (`inveil.pipeline.chain`) imports the certified head version, and the
lower stage's final check (`inveil.lift`) imports the first-order module.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

from .inductive import COMPOSE_LIBRARY, Composed, materialize_model, with_gen_spec_limits
from .simulation import _strip_imports

#: The check that declares the VC theorems, and its report.
GEN_THEOREMS = "#inveil_gen_theorems (json := true)"
#: The source of ``#shrink_vc_premises``, spliced into a final check's module.
SHRINK_VC_PREMISES = Path(__file__).with_name("lean") / "ShrinkVCPremises.lean"


def shrink_vc_premises_command(rungs: Path) -> str:
    """``#shrink_vc_premises`` with its definition (`SHRINK_VC_PREMISES`, but
    its imports, which the module's cover): before ``#inveil_gen_theorems``,
    each goal's attempts as ``rungs`` (`VeilHarness.awaitSelection`'s format)
    names them, from the clauses the certificate proved it from."""

    source = [line for line in SHRINK_VC_PREMISES.read_text(encoding="utf-8").splitlines()
              if not line.startswith("import ")]
    return "\n".join(source).strip() + f"\n#shrink_vc_premises {json.dumps(str(rungs))}"


def stage(model: Path, invariants: str, *, check: str = GEN_THEOREMS, text: str | None = None, proofs: str = "",
          composed: Composed | None = None, model_lemmas: str = "", clause_lemmas: str = "") -> str:
    """``model`` (its ``text``, when the caller has read it) as a final check compiles it:
    ``invariants`` at its invariant marker, ``check`` at its check marker, preceded by the hand
    ``proofs`` (and the lemma library), every declaration they make audited for axioms
    (`materialize_model`), each ``#gen_spec`` under the harness's limits, and ``VeilRefinement``
    imported (``#inveil_gen_theorems`` lives there, and ``VeilHarness`` with it). The module imports
    the same Mathlib preamble as the layer's invariant checks. ``composed``: a
    rely–guarantee split, spliced with the proofs under the same audit."""

    text = with_gen_spec_limits(materialize_model(model, invariants=invariants, check=check,
                                                  print_counterexamples=False, text=text, proofs=proofs,
                                                  audit=True, composed=composed, model_lemmas=model_lemmas,
                                                  clause_lemmas=clause_lemmas, mathlib=True))
    imports, body = _strip_imports(text)
    if not {"import VeilRefinement", "import VeilRefinement.GenTheorems"} & set(imports):
        imports.append("import VeilRefinement")
    if composed is not None:
        imports.append(f"import {COMPOSE_LIBRARY}")
    return "\n".join(imports) + "\n" + body + "\n"


def certified(model: Path, invariants: str, *, rungs: Path | None, text: str | None = None, proofs: str = "",
              model_lemmas: str = "", clause_lemmas: str = "") -> str:
    """The certified module of a layer: `stage` with ``#shrink_vc_premises rungs`` (when given) and
    `GEN_THEOREMS`, and the module's registration after them when the model has none."""

    check = (shrink_vc_premises_command(rungs) + "\n" if rungs is not None else "") + GEN_THEOREMS
    source = model.read_text(encoding="utf-8") if text is None else text
    if not re.search(r"^#register_module\b", source, re.M):
        # What imports the module reads it by its registration (`#chain_certificate`).
        check += "\n#register_module"
    return stage(model, invariants, check=check, text=text, proofs=proofs, model_lemmas=model_lemmas,
                 clause_lemmas=clause_lemmas)


def compile_certified(text: str, module: str, build_dir: Path, *, root: Path, timeout: int,
                      env: dict[str, str] | None = None, options: tuple[str, ...] = ()) -> tuple[Path, str]:
    """Compile a certified module's ``text`` as ``module`` into ``build_dir`` (private to this user,
    out of every agent's reach: `lean.compile_module`); its olean and what Lean printed. ``env``: the
    search path of modules the text imports from outside the project (`ModelLayer.module_env`)."""

    from .lean import compile_module

    source = build_dir / f"{module}.lean"
    source.write_text(text, encoding="utf-8")
    return compile_module(source, build_dir, root=root, timeout=timeout, env=env, options=options)


def report(output: str) -> dict | None:
    """``#inveil_gen_theorems``'s JSON report among ``output``'s lines; None when it printed none."""

    for line in output.splitlines():
        if line.startswith("{") and '"gen_theorems"' in line:
            try:
                found = json.loads(line)
            except ValueError:
                continue
            if isinstance(found, dict) and found.get("kind") == "gen_theorems":
                return found
    return None


# Both the harness's whole-attempt timeout and cvc5's per-query timeout end a replay
# on wall time. Only count the timeout of the recorded replay itself.
_REPLAY_TIMEOUT = re.compile(r"_ra_fmf_(?:off|on) unknown \([^)]*\b(?:TIME_LIMIT|TIMEOUT)\b")


def replay_timing_failures(report: dict | None, rungs: dict) -> list[dict]:
    """The failed declarations whose recorded resource-limited replay hit a wall guard."""
    found = []
    for item in (report or {}).get("not_generated") or []:
        key = f"{item.get('action')}\0{item.get('clause')}"
        if (item.get("reason") == "not_proved" and _REPLAY_TIMEOUT.search(item.get("detail", ""))
                and any(rung.get("rlimit") for rung in rungs.get(key, []))):
            found.append(item)
    return found
