"""The refinement chain pipeline: one agent session, build then proof.

The driver makes version 0 (the original model), scans its structure, and starts the one session (`stages.chain.ChainStage`). The agent rewrites the
model by proved steps; ``chain_ready`` hands the head over (`CheckerService.chain_handoff`: layer
``sketch:chain``, the seeds and draft as its first clauses, one compile under the checker's setup)
and closes the step tools. The same session finds and proves the head's invariant. A model concern the judge
finds plausible reopens the chain in the same session (a certified trace disproves the target and
ends the run).

Then the gate: the head compiled once with its clauses and VC theorems by the checker service
(``chain_certificate``, under the head's own module name, first on the final file's path), and the
final file: every step replayed, the certificate, the composition back to the original model's checked
clauses, doesNotThrow of the original's actions, and the audits. Accepted only if the certificate's
report says ``proved`` and every audit accepts (`chain.verdict`). A refusal resumes the same session
with its reasons in ``chain/feedback.md``. A failure of the gate's own machinery (the certificate does
not compile, or is not the head's) is a tool problem: the driver records why (``tool-problem.md``, the
chain's feedback), and the gate's evidence is kept (``chain/store/gate/``).
"""

from __future__ import annotations

import json
import os
import re
import secrets
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .. import chain as chain_store
from .. import chain_diagnosis, chain_tools, run_budget, safe_io
from ..agents import INTERRUPTED, OUT_OF_TIME, stop_requested
from ..lean_policy import clauses_only
from ..stages.chain import (  # noqa: F401
    ATTEMPT_ENV,
    DRAFT_INVARIANTS,
    FEEDBACK,
    INVARIANTS,
    SEED_LEMMAS,
    SEEDS,
    ChainStage,
)
from ..tool_problem import TOOL_PROBLEM
from ..workspace import Workspace

#: The gate's result, beside the other layers' (`layers.LAYER_RESULTS`).
RESULT = "with-chain-result.json"
#: The gate's file (in the store, out of the agent's reach), and its certificate compile's limit.
FINAL_NAME = "final.lean"
CERTIFICATE_SECONDS = 3600
_SAFETY = re.compile(r"^\s*safety\s*\[\s*([^\]\s]+)\s*\]", re.MULTILINE)


@dataclass
class GateResult:
    accepted: bool
    #: Whose the failure is: the agent's (`agent`: inference gets it again) or the tool's (`tool`).
    fault: str | None = None
    reasons: list[str] = field(default_factory=list)
    details: dict[str, Any] = field(default_factory=dict)
    #: The last step's and final file's Lean output, kept in the gate's evidence.
    output: str = ""


def register_head(package: Path, st: chain_store.Store) -> list[str]:
    """The head version as layer `sketch:chain` in `inference.json`, with the chain's clause file and
    the build stage's seeds: its clauses (`SEEDS`, clauses only), then the build's draft invariant
    (`DRAFT_INVARIANTS`, clauses only), start an empty clause file, and its
    generic lemma modules (`SEED_LEMMAS/<Name>.lean`) are the layer's clause lemmas (law bundles as
    `Prop` structures, definitions, namespaces and imports of one another allowed), which the
    certificate's hand proofs may use; each passes the lemma policy here and the proofs' audit when
    it is compiled. No proof text carries over: the head's VCs are not a step's leaves. What the
    policy refuses (nothing is registered then)."""
    from ..lemma_library import CLAUSE
    from ..lemma_library import problems as lemma_problems

    seeds = package / SEEDS
    seed_text = safe_io.read_text(package, seeds) if seeds.is_file() else ""
    draft = package / DRAFT_INVARIANTS
    draft_text = safe_io.read_text(package, draft) if draft.is_file() and not draft.is_symlink() else ""
    folder = package / SEED_LEMMAS
    modules = sorted(p for p in folder.glob("*.lean") if p.is_file() and not p.is_symlink()) if folder.is_dir() else []
    refused = list(clauses_only(seed_text, str(SEEDS))) + list(clauses_only(draft_text, str(DRAFT_INVARIANTS)))
    for module in modules:
        refused += lemma_problems(safe_io.read_text(package, module), str(module.relative_to(package)), CLAUSE)
    if refused:
        return refused
    head = st.head()
    manifest_path = package / "inference.json"
    manifest = json.loads(safe_io.read_text(package, manifest_path))
    model = st.version_dir(head) / f"{st.module(head)}.lean"
    entry: dict[str, Any] = {"module": st.module(head), "model": str(model.relative_to(package)),
                             "invariants": str(INVARIANTS)}
    if modules:
        entry["lemmas"] = {CLAUSE: [str(m.relative_to(package)) for m in modules]}
    manifest.setdefault("sketches", {})["chain"] = entry
    clauses = package / INVARIANTS
    starting_clauses = None
    if not clauses.exists() or not safe_io.read_text(package, clauses).strip():
        if draft_text.strip():
            draft_text = _draft_at_head(st, head, draft_text, seed_text)
        # Every proved coupling on the current head is already a checked clause of its
        # module. Its declarations travel with the model, with no duplicate clause at splice.
        start = seed_text.rstrip() + ("\n\n-- The build's draft invariant\n" + draft_text.strip() + "\n"
                                      if draft_text.strip() else "\n")
        starting_clauses = start.lstrip("\n") if not seed_text.strip() else start
    if starting_clauses is not None:
        safe_io.write_text(package, clauses, starting_clauses)
    safe_io.write_json(package, manifest_path, manifest)
    return []


def _draft_at_head(st: chain_store.Store, head: int, draft: str, seeds: str) -> str:
    known, declared = _version_vocabulary(st, head)
    target = chain_diagnosis.target_version(st)
    removed = _version_vocabulary(st, target)[0] - known if head != target else set()
    return chain_diagnosis.draft_for_head(draft, declared=declared, removed=removed, seeds=seeds)


def _version_vocabulary(st: chain_store.Store, version: int) -> tuple[set[str], set[str]]:
    """The fields, ghost definitions and clauses that a draft may refer to."""
    try:
        structure = chain_diagnosis.scan(st, version)
    except chain_diagnosis.STRUCTURE_FAILURES:
        from ..ladder import StateFields, declared_clauses
        from ..lean_policy import lex

        model = st.version_dir(version) / f"{st.module(version)}.lean"
        source = lex(safe_io.read_text(st.root, model)).code
        fields = StateFields.of(source)
        return set(fields.mutable | fields.immutable | fields.ghosts.keys()), declared_clauses(source)
    return ({row["name"] for key in ("fields", "definitions") for row in structure[key]},
            {row["name"] for row in structure["clauses"]})


#: Where a failed hand-off compile leaves its report, in the chain's store, and that compile's limit.
HANDOFF_REPORT = "handoff-report.json"
HANDOFF_SECONDS = 1800


def handoff_problem(package: Path, compile_head: Any = None) -> str | None:
    """Whether inference's checker can take the registered head, as its jobs take it: from a snapshot
    of the package's inputs (`checker_server.inputs`, written as a job writes it), the head model as
    layer `sketch:chain` gives it there, held to the checker's own policy
    (`inference.refuse_layer_model`) and compiled once under the checker's setup
    (`ModelLayer.module_env`: the chain's shared module on the search path). None when it can;
    otherwise why not, a tool problem: the head is the build's closed version, which no agent of
    inference may change. ``compile_head(model, env)`` is the compile (`lean.compile_module` into a
    fresh directory)."""
    import tempfile

    from ..checker_server import inputs, write_snapshot
    from ..inference import CHAIN_LAYER, load_inference_manifest, refuse_layer_model
    from ..lean import VeilRunnerError, compile_module, repository_root
    from ..manifest import ManifestError

    def compile_default(model: Path, env: dict[str, str] | None) -> None:
        with tempfile.TemporaryDirectory(prefix="inveil-chain-handoff-") as work:
            source = Path(work) / model.name
            source.write_text(model.read_text(encoding="utf-8"), encoding="utf-8")
            compile_module(source, Path(work), root=repository_root(), timeout=HANDOFF_SECONDS, env=env)

    with tempfile.TemporaryDirectory(prefix="inveil-chain-handoff-inputs-") as staged:
        snapshot = Path(staged) / "inputs"
        try:
            write_snapshot(inputs(package), snapshot)
            manifest = load_inference_manifest(snapshot / "inference.json")
            target = manifest.layer(CHAIN_LAYER)
            refuse_layer_model(manifest, CHAIN_LAYER)
        except (ManifestError, VeilRunnerError, OSError, ValueError) as exc:
            return f"the checker refuses the head: {exc}"
        try:
            (compile_head or compile_default)(target.model, target.module_env())
        except (VeilRunnerError, OSError) as exc:
            return f"the head does not compile under the checker's setup: {str(exc)[-3000:]}"
    return None


def safety_clauses(text: str) -> list[str]:
    return _SAFETY.findall(text)


def target_property(signature: chain_store.Signature, original: str) -> list[str] | str:
    """The registered `invariant` and `safety` clauses that version 0 checks, or a reason the
    gate cannot use them. The registered safety clauses must match the recorded problem model
    and there must be at least one. The final theorem assumes trusted clauses on reachable states.
    These assumptions and the checked clauses supply the precondition of doesNotThrow."""
    registered = list(signature.safety)
    declared = safety_clauses(original)
    if not registered:
        return "version 0 registers no safety clause: the final theorem would say nothing"
    if sorted(registered) != sorted(declared):
        return (f"version 0 registers the safety clauses {sorted(registered)}, the problem model declares "
                f"{sorted(declared)}")
    if not set(registered) <= set(signature.clauses):
        return f"version 0's checked clauses ({sorted(signature.clauses)}) leave out a safety clause"
    return list(signature.clauses)


#: A clause declaration (`invariant [name] …`, `safety [name] …`): its name and text (to the line's end).
_CLAUSE = re.compile(r"^\s*(?:trusted\s+)?(?:invariant|safety)\s*\[\s*([^\]\s]+)\s*\]\s*(.*?)\s*$", re.MULTILINE)


def clause_texts(source: str) -> dict[str, str]:
    """Each clause a model's source declares, by name, with its text (whitespace collapsed)."""
    return {m.group(1): " ".join(m.group(2).split()) for m in _CLAUSE.finditer(source)}


def _verdict_reasons(verdict: chain_store.Verdict) -> list[str]:
    return ([f"the audits refused: {'; '.join(verdict.rejected)}"] if verdict.rejected else []) + \
           ([f"residual leaves: {', '.join(verdict.residuals)}"] if verdict.residuals else []) + \
           ([f"Lean errors: {' | '.join(verdict.errors[:5])}"] if verdict.errors else [])


_FINAL_ERROR = re.compile(rf"^(?:.*/)?{re.escape(FINAL_NAME)}:(\d+):\d+: error(?:\([^)]+\))?:")
_GATE_COMMANDS = {"#chain_certificate", "#chain_compose", "#chain_no_throw"}


def _gate_command_errors(source: str, errors: list[str]) -> list[str]:
    """Identify errors by their location in the generated file."""
    commands = {i for i, line in enumerate(source.splitlines(), 1) if line.partition(" ")[0] in _GATE_COMMANDS}
    return [error for error in errors if (match := _FINAL_ERROR.match(error)) and int(match[1]) in commands]


def judge(certificate: dict[str, Any], output: str, *, nonce: str = "", theorems: list[str] | None = None,
          kept: frozenset[str] = frozenset(), last_step: str | None = None,
          step_theorems: tuple[str, ...] = (), final_source: str = "") -> GateResult:
    """The gate's verdict from the certificate's compile (`chain_certificate`'s result) and the final
    file's output: accepted only if the certificate's report says `proved` and every theorem the file
    audits (the final theorem and each action's doesNotThrow) has one audit verdict, with this run's
    ``nonce``, that accepts (`chain.verdict`). The last step's recompile must also pass its own audits
    with the empty nonce. A failure replaying an admitted step is a tool problem unless its audit
    rejects an axiom. A final-file refusal is the agent's, unless every residual is a
    property leaf (`<final>/property/<clause>`) of a clause in ``kept``, the clauses the head declares with
    the target's own text, which the head's certificate proves: then the gate's own closers missed it.
    An error at a generated gate command or declaring a proved VC is also a tool problem."""
    report = certificate.get("report") or {}
    if report.get("result") != "proved":
        failures = report.get("not_generated") or []
        missing = []
        timing = certificate.get("replay_timing_failures") or []
        fault = "agent"
        for item in failures:
            reason = item.get("reason")
            vc = f"{item.get('action')} / {item.get('clause')} ({reason})"
            if reason == "not_declared":
                fault = "tool"
                if detail := item.get("detail"):
                    vc += f": {detail}"
            if item in timing:
                vc += f": replay timing failure of an entry the check accepted ({item['detail']})"
            elif reason == "not_proved" and (said := [str(e) for e in item.get("errors") or []]):
                # What the attempt that threw said: a translation failure reads differently from a solver's.
                first = said[0].splitlines()[0] if said[0].strip() else said[0]
                vc += f": {first[:400]}" + (f" (and {len(said) - 1} more)" if len(said) > 1 else "")
            missing.append(vc)
        return GateResult(False, fault, ["the head's certificate is incomplete: these VCs have no theorem: "
                                           + (", ".join(missing) or "(no report)")], {"certificate": certificate})
    details = {"certificate": certificate}
    if last_step is not None:
        step = chain_store.verdict(last_step, nonce="", theorems=step_theorems)
        details["step_verdict"] = step.__dict__
        if not step.accepted:
            fault = "agent" if step.rejected_axiom else "tool"
            return GateResult(False, fault, [f"the last step: {r}" for r in _verdict_reasons(step)], details)
    verdict = chain_store.verdict(output, nonce=nonce, theorems=theorems or [chain_store.FINAL_THEOREM])
    details["verdict"] = verdict.__dict__
    if not verdict.accepted:
        reasons = _verdict_reasons(verdict)
        prefix = f"{chain_store.FINAL_THEOREM}/property/"
        missed = [r for r in verdict.residuals if r.startswith(prefix) and r[len(prefix):] in kept]
        unkept = any(r.startswith(prefix) and r[len(prefix):] not in kept for r in verdict.residuals)
        if not unkept and (errors := _gate_command_errors(final_source, verdict.errors)):
            return GateResult(False, "tool", ["Lean errors in the gate's generated commands: " + " | ".join(errors[:5]),
                                              *reasons[:-1]], details)
        # Only what those residuals cause besides: `sorryAx` in the audits, and the audit's own error line.
        consequence = (all("sorry" in r for r in verdict.rejected)
                       and all("#chain_audit" in e for e in verdict.errors))
        if missed and len(missed) == len(verdict.residuals) and consequence:
            return GateResult(False, "tool", reasons + [
                "the property leaves left open are clauses the head declares with the target's own text, which "
                "the head's certificate proves: the gate's closers missed them (" + ", ".join(missed) + ")"],
                details)
        return GateResult(False, "agent", reasons or ["the final file was not accepted"], details)
    return GateResult(True, None, [], details)


class GateToolProblem(Exception):
    """The gate's own machinery failed before the final file ran."""


@dataclass(frozen=True)
class CompositionOutput:
    """The outputs of the separate Lean invocations, before adding evidence headers."""

    last_step: str | None = None
    final: str | None = None
    final_source: str = ""
    no_throw: str = ""

    def render(self) -> str:
        parts = []
        if self.last_step is not None:
            parts.append(f"{LAST_STEP_HEADER}\n{self.last_step}")
        if self.no_throw:
            parts.append(f"{NO_THROW_HEADER}\n{self.no_throw}")
        if self.final is not None:
            parts.append(f"{FINAL_HEADER}\n{self.final}")
        return "\n".join(parts)


def final_output(package: Path, st: chain_store.Store, *, prop: list[str], actions: list[str],
                 nonce: str) -> CompositionOutput:
    """The gate's Lean output, with the head's certificate in the store's certificate directory: the
    steps' and used coupling sets' modules (compiled if missing), the last step compiled again
    against the certificate, the no-throw VCs compiled against version zero, then the final file
    (`chain_store.render_final`), written to `chain/store/final.lean`."""
    text = chain_store.render_final(st, property_clauses=prop, actions=actions, nonce=nonce)
    return _composed_output(package, st, st.root / chain_store.CERTIFICATE_DIR, FINAL_NAME, text,
                            compile_no_throw=True)


def _compile_no_throw(package: Path, st: chain_store.Store, first: Path, runner: chain_store.Runner) -> str:
    v0 = st.module(0)
    module = chain_store.no_throw_module(v0)
    source = first / f"{module}.lean"
    artifact = first / f"{module}.olean"
    safe_io.write_text(package, source, chain_store.render_no_throw(v0))
    artifact.unlink(missing_ok=True)
    output = runner.compile(source, module, into=first)
    errors = chain_store.lean_error_lines(output)
    if errors or not artifact.is_file():
        detail = " | ".join(errors[:5]) or output[-2000:] or "Lean produced no module"
        raise GateToolProblem(f"could not compile the gate's no-throw VCs in {module}: {detail}")
    return output


def _composed_output(package: Path, st: chain_store.Store, first: Path, name: str, text: str,
                     *, compile_no_throw: bool = False) -> CompositionOutput:
    """``text`` (the gate's file or the dry run's) run as ``chain/store/<name>`` with ``first`` (the
    directory of the head module it stands on) first on the path, after the steps' modules: the
    earlier ones as they were made (compiled now when missing), the last one compiled again into
    ``first`` (it imports the head; Lean does not check a module's imports when it loads it, and
    the step compiled against the store's head would stand for one against ``first``'s). The
    file does not run when the last step does not compile. With V0 as the head, the file runs on V0
    directly."""
    path, head = st.path(), st.head()
    for link in st.links():
        for coupling in link.batches:
            st.ensure_coupling_built(coupling)
    for k in path[1:-1]:
        if not st.step_built(k):
            built = st.compile_step(k)
            if ": error" in built:
                raise GateToolProblem(f"the step that made version {k} no longer compiles: {built[-2000:]}")
    final = st.root / name
    safe_io.write_text(package, final, text)
    runner = st.runner.with_first(first)
    last = None
    if len(path) > 1:
        stale = first / f"{st.step_module(head)}.olean"
        stale.unlink(missing_ok=True)
        last = st.compile_step(head, runner=runner, into=first)
        if chain_store.lean_error_lines(last):
            return CompositionOutput(last_step=last)
    no_throw = _compile_no_throw(package, st, first, runner) if compile_no_throw else ""
    return CompositionOutput(last_step=last, final=runner.run(final), final_source=text, no_throw=no_throw)


#: The hand-off's dry run of the gate (`dry_run`): the head with its starting clauses, compiled into
#: this directory of the store, and the file run on it. Nothing reads either for the chain's verdict.
DRY_RUN_DIR = "dryrun"
DRY_RUN_NAME = "dryrun.lean"
#: The dry run's verdicts: never an acceptance.
DRY_OK, DRY_TOOL, DRY_SKIPPED = "ok", "tool problem", "skipped"


@dataclass
class DryRun:
    #: `DRY_OK`, `DRY_TOOL` (the gate's own machinery fails on this chain: the run stops before the
    #: proof phase), or `DRY_SKIPPED` (the dry run could not be made; it says nothing).
    verdict: str
    problems: list[str] = field(default_factory=list)
    #: Property clauses the composition left open that the head does not declare yet in the target's
    #: text: the proof phase's head must end up proving them (or what the maps carry to them).
    pending: list[str] = field(default_factory=list)
    output: str = ""


def dry_run(package: Path, compile_head: Any = None) -> DryRun:
    """The gate's file before any certificate, at the hand-off: the head with its starting clauses
    (the registered layer's: seeds and draft) compiled under its own module name into
    `chain/store/dryrun/`, and the composition with the head's certificate statement as its
    hypothesis, and doesNotThrow, run on it (`chain.render_dry_run`, in `dryrun.lean`, never the
    gate's file). A Lean
    error or an open doesNotThrow leaf is a tool problem; so is an open property leaf of a clause the
    starting clauses declare with the target's own text (the property does not carry through the
    maps, though the head will prove that clause: as `judge`'s rule). Any other open property
    leaf is pending: the head does not have that clause yet. ``compile_head(text, module, env)``
    compiles the head's text into a directory and returns it (tests)."""
    import shutil
    import tempfile

    from .. import final_module
    from ..inference import CHAIN_LAYER, load_inference_manifest
    from ..lean import VeilRunnerError, compile_module, repository_root

    st = chain_tools.store(package)
    head = st.head()
    v0 = st.signature(0)
    prop = target_property(v0, chain_tools.model_path(package).read_text())
    if isinstance(prop, str):
        return DryRun(DRY_SKIPPED, [prop])
    target = load_inference_manifest(package / "inference.json").layer(CHAIN_LAYER)
    module = st.module(head)
    source = target.model.read_text()
    check = "" if re.search(r"^#register_module\b", source, re.M) else "#register_module"
    try:
        text = final_module.stage(target.model, target.invariant_text(), check=check, text=source)
    except Exception as exc:  # the starting clauses refused: the proof phase's checks say so to the agent
        return DryRun(DRY_SKIPPED, [f"the head with its starting clauses could not be staged: {exc}"])
    directory = st.root / DRY_RUN_DIR

    def compile_default(text: str, module: str, env: dict[str, str] | None) -> Path:
        work = Path(tempfile.mkdtemp(prefix="inveil-chain-dryrun-"))
        (work / f"{module}.lean").write_text(text)
        compile_module(work / f"{module}.lean", work, root=repository_root(), timeout=HANDOFF_SECONDS, env=env,
                       options=chain_store.PARALLEL_OPTIONS)
        return work

    try:
        built = (compile_head or compile_default)(text, module, target.module_env())
    except (VeilRunnerError, OSError) as exc:
        return DryRun(DRY_SKIPPED, [f"the head with its starting clauses does not compile: {str(exc)[-2000:]}"])
    shutil.rmtree(directory, ignore_errors=True)
    directory.mkdir(parents=True)
    for suffix in (".olean", ".ilean"):
        made = built / f"{module}{suffix}"
        if made.is_file():
            shutil.copyfile(made, directory / made.name)
    (directory / f"{module}.lean").write_text(text)
    try:
        output = _composed_output(package, st, directory, DRY_RUN_NAME,
                                  chain_store.render_dry_run(st, property_clauses=prop)).render()
    except (GateToolProblem, chain_store.ChainError) as exc:
        return DryRun(DRY_TOOL, [str(exc)])
    target_text = clause_texts(chain_tools.version0_text(st.root))
    starting = clause_texts(text)
    kept = {c for c in prop if c in target_text and starting.get(c) == target_text[c]}
    return dry_verdict(output, kept)


def gate(chain: Any, package: Path) -> GateResult:
    """The gate on the chain as it stands: the property, the versions' policy, the certificate, the
    final file (the certificate first on its path) with a fresh audit nonce."""
    st = chain_tools.store(package)
    state = st.state()
    head = st.head()
    if state.get("ready") != head:
        return GateResult(False, "agent", [f"the head (version {head}) is not the version marked ready "
                                           f"({state.get('ready')})"])
    if chain.ledger is None:
        return GateResult(False, "tool", ["no checker service"])
    v0 = st.signature(0)
    prop = target_property(v0, chain_tools.model_path(package).read_text())
    if isinstance(prop, str):
        return GateResult(False, "tool", [prop])
    # Every version the final file imports, the agent's, as a step admitted it (defence in depth: the
    # store is not the agent's to write).
    for k in st.path()[1:]:
        source = st.version_dir(k) / f"{st.module(k)}.lean"
        text = source.read_text()
        problems = chain_tools.policy_problems(text, str(source.relative_to(package)),
                                               state.get("shared"), chain_tools.version0_text(st.root),
                                               prelude=state.get("prelude"),
                                               original_module=state.get("original_module"),
                                               audit_gaps=chain_store.version_audited(source, text))
        if problems:
            return GateResult(False, "agent", [f"version {k}: " + "; ".join(problems)])
    left = run_budget.left()
    seconds = int(min(CERTIFICATE_SECONDS, left)) if left is not None else CERTIFICATE_SECONDS
    try:
        certificate = chain.ledger.client.call(package, "driver", "chain_certificate", {"timeout": seconds},
                                               timeout=seconds + 120)
    except Exception as exc:  # the service's error, not the agent's
        return GateResult(False, "tool", [f"the certificate could not be made: {exc}"])
    if not certificate.get("compiled"):
        if certificate.get("refused_by") in ("proof_audit", "policy"):
            return GateResult(False, "agent", [f"a hand proof or clause was refused ({certificate['refused_by']}): "
                                               f"{certificate.get('error')}"], {"certificate": certificate})
        return GateResult(False, "tool", [f"the certificate did not compile: {certificate.get('error')}"],
                          {"certificate": certificate})
    if certificate.get("from") != head:
        return GateResult(False, "tool", [f"the certificate was made from version {certificate.get('from')}, "
                                          f"not the head {head}"], {"certificate": certificate})
    if certificate.get("module") != st.module(head):
        return GateResult(False, "tool", [f"the certificate is module {certificate.get('module')}, not the head's "
                                          f"{st.module(head)}"], {"certificate": certificate})
    report = certificate.get("report") or {}
    if report.get("result") != "proved":
        return judge(certificate, "")
    nonce = secrets.token_hex(16)
    actions = [a for a, _ in v0.actions]
    try:
        step_theorems = st.step_audits(head) if head else ()
        output = final_output(package, st, prop=prop, actions=actions, nonce=nonce)
    except (GateToolProblem, chain_store.ChainError) as exc:
        return GateResult(False, "tool", [str(exc)], {"certificate": certificate})
    # The clauses the head declares with the target's own text (a property leaf of one left open is a tool gap).
    target = clause_texts(chain_tools.version0_text(st.root))
    try:
        head_text = clause_texts((st.version_dir(head) / f"{st.module(head)}.lean").read_text())
    except OSError:
        head_text = {}
    kept = frozenset(c for c in prop if c in target and head_text.get(c) == target[c])
    final = "\n".join((output.no_throw, output.final or ""))
    result = judge(certificate, final, nonce=nonce, theorems=chain_store.audited_theorems(actions),
                   kept=kept, last_step=output.last_step, step_theorems=step_theorems, final_source=output.final_source)
    result.output = output.render()
    return result


#: The gate's output: the last step's compile against the certificate, then the final file's run.
LAST_STEP_HEADER = "-- the last step, compiled against the head's certificate"
NO_THROW_HEADER = "-- version zero's no-throw VCs"
FINAL_HEADER = "-- the final file"

#: Where a gate's evidence is kept, in the chain's store: one directory per gate.
GATE_DIR = "gate"
#: The gate's Lean output, in its evidence directory.
LEAN_OUTPUT = "lean-output.txt"


def keep_gate_evidence(package: Path, result: GateResult) -> Path:
    """A gate's evidence, accepted or refused, for the people who read or debug it: the verdict and its
    details, the certificate's source (the head with its clauses and proofs, as compiled), the final
    file, its whole Lean output (`lean-output.txt`, on every gate: the final file's run, else the certificate
    compile's), the certificate compile's own output (`certificate-output.txt`) and its audit lines
    (`audit.jsonl`: each theorem's accepted axioms, the certificate's SMT-proved VCs), in
    ``chain/store/gate/<time>/``. Returns the directory."""
    store = package / chain_tools.STORE
    where = store / GATE_DIR / time.strftime("%Y%m%dT%H%M%S")
    safe_io.write_json(package, where / "result.json", {"accepted": result.accepted, "fault": result.fault,
                                                         "reasons": result.reasons, **result.details,
                                                         "lean_output": str(where / LEAN_OUTPUT)})
    certificate = result.details.get("certificate") or {}
    # This gate's certificate compile output; the directory holds an older gate's when this one did not compile.
    printed = store / chain_store.CERTIFICATE_DIR / chain_store.CERTIFICATE_OUTPUT
    compiled = (printed.read_text() if certificate.get("compiled") and printed.is_file() and not printed.is_symlink()
                else "")
    if compiled:
        safe_io.write_text(package, where / chain_store.CERTIFICATE_OUTPUT, compiled)
    # Kept on every gate: the final file's run, else the certificate's compile (a refused certificate stops
    # before the final file runs), else why there is none.
    kept = result.output or compiled or str(certificate.get("error") or "")
    safe_io.write_text(package, where / LEAN_OUTPUT, kept or "(no Lean output: the gate stopped before Lean ran)\n")
    for source in ([store / chain_store.CERTIFICATE_DIR / f"{certificate['module']}.lean"] if certificate.get("module") else []) \
            + [store / FINAL_NAME]:
        if source.is_file() and not source.is_symlink():
            safe_io.write_text(package, where / source.name, source.read_text())
    if certificate.get("error"):
        safe_io.write_text(package, where / "certificate-compile.txt", str(certificate["error"]))
    if result.output:
        audits = [line for line in result.output.splitlines() if line.startswith("{") and "chain_audit" in line]
        safe_io.write_text(package, where / "audit.jsonl", "".join(f"{line}\n" for line in audits))
    return where


def dry_verdict(output: str, kept: set[str] | frozenset[str]) -> DryRun:
    """The dry run's verdict from its ``output``: a Lean error or an open leaf is a tool problem, but
    an open property leaf of a clause not in ``kept`` (the property clauses the head's starting
    clauses declare with the target's own text), which is pending: the head does not have it yet."""
    problems = chain_store.lean_error_lines(output)
    pending: list[str] = []
    prefix = f"{chain_store.DRY_THEOREM}/property/"
    for ob in chain_store.obligations(output):
        for leaf in ob.residuals:
            clause = leaf.name[len(prefix):] if leaf.name.startswith(prefix) else None
            if clause is not None and clause not in kept:
                pending.append(clause)
            elif clause is not None:
                problems.append(f"the property leaf {leaf.name} is open, though the head declares {clause} with "
                                f"the target's own text: the maps do not carry it")
            else:
                problems.append(f"the leaf {leaf.name} is open")
    return DryRun(DRY_TOOL if problems else DRY_OK, problems, sorted(set(pending)), output)


def keep_dry_run_evidence(package: Path, found: DryRun) -> Path:
    """The hand-off dry run's evidence, apart from every gate's: its verdict, its file and its whole
    Lean output, in ``chain/store/gate/<time>-dryrun/``. Returns the directory."""
    store = package / chain_tools.STORE
    where = store / GATE_DIR / (time.strftime("%Y%m%dT%H%M%S") + "-dryrun")
    safe_io.write_json(package, where / "dry-run.json", {"verdict": found.verdict, "problems": found.problems,
                                                         "pending": found.pending})
    source = store / DRY_RUN_NAME
    if source.is_file() and not source.is_symlink():
        safe_io.write_text(package, where / DRY_RUN_NAME, source.read_text())
    if found.output:
        safe_io.write_text(package, where / "lean-output.txt", found.output)
    return where


def record_gate_tool_problem(package: Path, name: str, result: GateResult, kept: Path) -> None:
    """The gate's tool problem, said where the run's readers look: the target's `tool-problem.md` (the
    run report and the after-run sessions point to it) and the chain's feedback."""
    from .. import tool_problem

    why = "\n".join(f"- {r}" for r in result.reasons)
    note = (f"# Tool problem: {name}, the chain's gate\n\nThe gate's own machinery failed, not the chain: the run "
            f"stopped with status {TOOL_PROBLEM}, nothing established.\n\n## What is broken\n\n{why}\n\n"
            f"## Evidence\n\n`{kept}`: the verdict, the certificate's source, its compile output and the final "
            f"file.\n")
    safe_io.write_text(package.parent, package.parent / tool_problem.FILE, note)
    _feedback(package, "The gate failed on a tool problem (not the chain's fault)", why)


def _feedback(package: Path, why: str, text: str) -> None:
    """What the next stage reads first (`FEEDBACK`): why it was entered again, with the evidence."""
    safe_io.write_text(package, package / FEEDBACK, f"# {why}\n\n{text}\n")


def _launch(chain: Any, command: str, n: int) -> int:
    """The ``n``-th entry of the one session: the first starts it, each later one (after a gate refusal)
    resumes it, with `FEEDBACK` to read."""
    os.environ[ATTEMPT_ENV] = str(n)
    arguments = [*chain.options.flags(resume=n > 1), *chain.options.names]
    element = f"{command}{n}"
    return int(chain.launch(command, arguments, element=element, mode=f"a{n}"))


def _ended(code: int) -> int | None:
    """The run's exit code when a stage's ``code`` ends the run, else None."""
    if code == INTERRUPTED or stop_requested():
        return INTERRUPTED
    if code == OUT_OF_TIME or run_budget.expired():
        return OUT_OF_TIME
    if code not in (0, 1):
        return code  # a rate limit, a reported tool problem, a disproof: the run's
    return None


def mark_ready(package: Path) -> int:
    """The head is the version the proof phase runs on: the one the agent marked ready, else the head
    as it stands (closed by construction; version 0 when no step was made, which is direct on the
    original)."""
    st = chain_tools.store(package)
    state = st.state()
    if state.get("ready") != state.get("head"):
        state["ready"] = state["head"]
        st._save(state)
    return int(state["head"])


def prepare_resume(ws: Workspace, name: str, *, agent: str, sandbox: bool, dry: bool) -> None:
    """Locate the existing author session, including a private Claude home moved with a target."""
    from ..agents.backends import claude_project, valid_session_id
    from ..agents.sandbox import home_for

    root = ws.target_root(name)
    work = ws.work_dir(name)
    session = ChainStage().turn_files(ws, name).session
    binding = json.loads(safe_io.read_text(root, session))
    if not isinstance(binding, dict) or not valid_session_id(binding.get("session_id")):
        raise ValueError(f"{session} has no valid chain author session ID")
    if binding.get("agent") != agent:
        raise ValueError(f"the saved chain session belongs to {binding.get('agent')}; choose its --agent")
    if not safe_io.is_regular_file(root, work / "inference" / chain_tools.STORE / "state.json"):
        raise ValueError("the saved session is missing its chain store")
    old = binding.get("cwd")
    if not (sandbox and agent == "claude-code" and isinstance(old, str) and old != str(root.resolve())):
        return
    projects = home_for(work, agent) / "claude" / "projects"
    filename = binding["session_id"] + ".jsonl"
    destination = projects / claude_project(str(root.resolve())) / filename
    if safe_io.is_regular_file(root, destination):
        return
    transcript = safe_io.read_bytes(root, projects / claude_project(old) / filename)
    if not dry:
        try:
            safe_io.create_bytes(root, destination, transcript, mode=0o600)
        except FileExistsError:
            if not safe_io.is_regular_file(root, destination):
                raise


def run(chain: Any, *, prior_entries: int = 0) -> int:
    """Build, prove and certify the refinement chain in one session under the run's deadline."""
    if len(chain.targets) != 1:
        print("--pipeline chain runs on one target at a time", file=sys.stderr)
        return 2
    [name] = chain.targets
    package = Workspace(chain.targets).work_dir(name) / "inference"
    if chain.inert:
        return 0
    if prior_entries:
        print("\n=== inveil chain: resume ===")
    else:
        print("\n=== inveil chain: build ===")
        if (refused := opening_problems(package)):
            # The working copy starts from the target: the agent's first step would
            # be refused for what it did not write.
            report = package / chain_tools.STORE / OPENING_REPORT
            safe_io.write_json(package, report, {"problems": refused})
            print(f"{name}: the working copy failed its opening check, a tool problem: "
                  f"{'; '.join(refused)[:400]} (report: {report})", file=sys.stderr)
            return TOOL_PROBLEM
        try:
            chain_diagnosis.scan_target(package, chain_tools.store(package))
        except chain_diagnosis.STRUCTURE_FAILURES as exc:
            report = package / chain_tools.STORE / "structure-problem.json"
            problem = {"stage": "chain build", "goal": "target structural scan",
                       "reason": "structural scan failed", "detail": str(exc), "evidence": str(report)}
            chain.run_state.setdefault("tool_problems", []).append(problem)
            try:
                safe_io.write_json(package, report, problem)
            except OSError as report_error:
                problem["evidence"] = f"run report (could not write {report}: {report_error})"
            print(f"{name}: structural scan failed, continuing with the target model. {exc}", file=sys.stderr)
    entries = prior_entries
    while True:
        entries += 1
        code = _launch(chain, "chain", entries)
        if (ended := _ended(code)) is not None:
            return ended
        if chain.ledger is None:
            return 1
        # As direct's inference: the stage's own continuation (`stage_end`) keeps the session going until
        # the head is handed over and established, or the run's time ends; a session that returns short
        # of it ends the run.
        open_items = ChainStage().head_done(chain.ledger, package)
        if open_items:
            print(f"{name}: the session ended without establishing the head: {'; '.join(open_items)}",
                  file=sys.stderr)
            return 1
        print("\n=== inveil chain: gate ===")
        result = gate(chain, package)
        safe_io.write_json(package, package / RESULT, {"accepted": result.accepted, "fault": result.fault,
                                                       "reasons": result.reasons, **result.details})
        kept = keep_gate_evidence(package, result)
        timing = (result.details.get("certificate") or {}).get("replay_timing_failures") or []
        for item in timing:
            chain.run_state.setdefault("tool_problems", []).append({
                "stage": "chain gate", "goal": f"{item['action']}/{item['clause']}",
                "reason": "replay timing failure of an entry the check accepted",
                "detail": item["detail"], "evidence": str(kept)})
        if result.accepted:
            print(f"{name}: the chain is accepted (evidence: {kept})")
            chain.run_state.setdefault("obligations", {}).setdefault(name, {})["chain_delivery"] = RESULT
            return 0
        print(f"{name}: the gate refused: {'; '.join(result.reasons)[:400]}")
        if result.fault == "tool":
            print(f"{name}: the gate's own machinery failed: a tool problem (evidence: {kept})", file=sys.stderr)
            record_gate_tool_problem(package, name, result, kept)
            return TOOL_PROBLEM
        # The certificate's hand proofs and clauses: the same session fixes them.
        _feedback(package, "The gate refused the chain", "\n".join(f"- {p}" for p in result.reasons)
                  + f"\n\nThe gate's whole Lean output: `{kept / LEAN_OUTPUT}`; its verdict: `{kept / 'result.json'}`.")


#: Where a working copy that fails the versions' policy when the chain opens leaves its report.
OPENING_REPORT = "opening-report.json"


def opening_problems(package: Path) -> list[str]:
    """Compile the opening version and check the working copy's source policy before starting the agent."""
    try:
        chain_tools.start(package)
    except chain_store.ChainError as exc:
        return [str(exc)]
    st = chain_tools.store(package)
    work = package / chain_tools.WORK
    return chain_tools.working_problems(st, safe_io.read_text(package, work))
