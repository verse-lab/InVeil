"""The optional TLAPS back-translation stage."""

from __future__ import annotations

import os
from pathlib import Path

from .. import safe_io, tlaps
from ..inference import load_inference_manifest
from ..lean import VeilRunnerError, repository_root
from ..manifest import ManifestError
from ..review import RecordClient
from ..workspace import Workspace
from .arms import ARM_GATES, _claimed_arms, verified_arm
from .base import UNVERIFIED, Stage, anchored, opt_minutes


class TlapsBackportStage(Stage):
    command = "tlaps"
    title = "InVeil — TLAPS Back-Translation (optional)"
    skill = "veil-tlaps-backport"
    log_stem = "tlaps-backport"
    description = """
Translate a verified Veil invariant back into TLA+ and prove the original
TLAPS-Bench theorem with TLAPS, graded by the upstream checker.

Prerequisites:
  an `upstream` entry in inference.json, a verified invariant from either arm
  (baseline-result.json or concrete-invariant-result.json inductive), and
  a TLAPS-Bench checkout at the pinned commit (see `TLAPS_BENCH_ROOT`).

Optional: neither inference arm depends on it. A pass proves the TLA+ theorem
whatever the faults of the Veil translation.
"""
    requires = ("inference.json",)
    produces = (f"tlaps/{tlaps.TRANSLATION_FILE}", tlaps.RESULT_FILE, "tlaps-log.md")
    # Grading runs upstream's checker (uv, a JDK, tlapm) from the TLAPS-Bench
    # checkout in the agent's shell; the stage comes after inference is decided.
    # This stage runs outside the agent sandbox and requires a trusted checkout.
    sandboxed = False

    @property
    def acceptor(self) -> str | None:
        return "the driver's own TLAPS grade"

    def check(self, ws: Workspace, names: list[str], ledger: RecordClient | None = None) -> bool:
        # The arm's verified result only picks the clauses to translate: the
        # upstream TLAPS checker grades the proof whatever the files claim.
        # Still, the stage's agent runs unsandboxed, so it is launched only on
        # an invariant the checker service stands behind.
        if not super().check(ws, names, ledger):
            return False
        ok = True
        minutes = opt_minutes(ws, "recheck_minutes")
        for name in names:
            package = self.package_dir(ws, name)
            manifest = load_inference_manifest(package / "inference.json")
            if manifest.upstream is None:
                print(f"  {name:<20}BLOCKED inference.json has no upstream entry")
                ok = False
                continue
            arm = verified_arm(package, ledger)
            if arm is None and ledger is not None:
                arm = self._verify_arm(ledger, package, name, minutes)
            if arm is None:
                print(f"  {name:<20}BLOCKED no verified invariant from either arm")
                ok = False
            elif ledger is None:
                print(f"  {name:<20}{arm[0]} arm verified {UNVERIFIED}")
        return ok

    @staticmethod
    def _verify_arm(ledger: RecordClient, package: Path, name: str, minutes: float) -> tuple[str, Path] | None:
        """With no current record (a daemon cannot verify an earlier
        process's), run the check of each arm whose result file claims a
        verified invariant, as the other gates do."""

        for arm, _, claimed in _claimed_arms(package):
            if not claimed:
                continue
            problem = Stage._ledger_gate(ledger, package, ARM_GATES[arm], name, minutes)
            if problem is not None:
                print(f"  {name:<20}{problem}")
                continue
            found = verified_arm(package, ledger)
            if found is not None:
                return found
        return None

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        """Whether the driver graded the back-translation itself.

        The agent's ``tlaps-result.json`` is only its claim: the driver runs
        upstream's grader on the module the agent left and writes its own
        result in the file's place. A grade of any verdict is accepted (a
        theorem TLAPS cannot prove from the invariant is a result); a grader
        that reaches none is not.
        """

        root, package = anchored(self.package_dir(ws, name))
        try:
            manifest = load_inference_manifest(package / "inference.json")
        except ManifestError as exc:
            print(f"  {name:<20}INVALID inference.json ({exc})")
            return False
        spec = manifest.upstream
        arm = verified_arm(package, ledger)
        if spec is None or arm is None:
            print(f"  {name:<20}BLOCKED " + ("no upstream entry" if spec is None else "no verified invariant"))
            return False
        workspace = package / tlaps.WORKSPACE
        inputs = (workspace / Path(spec.module).name, workspace / tlaps.TRANSLATION_FILE)
        unsafe = [str(path.relative_to(package)) for path in inputs
                  if os.path.lexists(path) and not safe_io.is_regular_file(root, path)]
        if unsafe:
            print(f"  {name:<20}BLOCKED {', '.join(unsafe)} must be regular files, not symlinks")
            return False
        try:
            texts = [safe_io.read_text(root, package / path.relative_to(manifest.root))
                     for path in (manifest.concrete.model, arm[1])]
        except (OSError, ValueError) as exc:
            print(f"  {name:<20}BLOCKED cannot read the model or the {arm[0]} clauses ({exc})")
            return False
        minutes = opt_minutes(ws, "recheck_minutes")
        print(f"  {name:<20}grading the back-translation (at most {minutes:g} min)")
        try:
            result = tlaps.check(package, spec, clauses=tlaps.veil_clauses(*texts), timeout=int(minutes * 60))
        except VeilRunnerError as exc:
            print(f"  {name:<20}BLOCKED the driver's TLAPS grade did not finish ({exc})")
            return False
        safe_io.write_json(root, package / tlaps.RESULT_FILE,
                           {**result.to_object(), "arm": arm[0], "graded_by": "driver"})
        print(f"  {name:<20}TLAPS grade (driver): {result.status}")
        return result.status != "error"

    def before_fresh_turn(self, ws: Workspace, name: str) -> None:
        package = self.package_dir(ws, name)
        manifest = load_inference_manifest(package / "inference.json")
        assert manifest.upstream is not None
        tlaps.prepare_workspace(package, manifest.upstream)

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        # `check` refuses a package without an upstream entry or a verified
        # arm before any turn runs; the prompt still renders without them.
        try:
            manifest = load_inference_manifest(package / "inference.json")
        except ManifestError:
            manifest = None
        spec = manifest.upstream if manifest is not None else None
        arm = verified_arm(package)
        layer, clauses = arm if arm is not None else ("(none verified)", package / "baseline-invariants.lean")
        module_name = Path(spec.module).name if spec is not None else "<Module>.tla"
        module = package / tlaps.WORKSPACE / module_name
        notes = repository_root() / spec.notes if spec is not None and spec.notes else None
        units = (
            "\n".join(
                f"- `{clause}` → proof unit{'s' if len(ids) > 1 else ''} " + ", ".join(f"`{u}`" for u in ids)
                for clause, ids in spec.units.items()
            )
            if spec is not None
            else "- (inference.json declares no upstream entry)"
        )
        model = manifest.concrete.model if manifest is not None else package / self.model_file(package)
        notes_line = (
            f"- The forward translation's notes (state, action and property mapping): {notes}"
            if notes and notes.is_file()
            else "- No translation notes are recorded; recover the mapping from the model's comments."
        )
        prompt = f"""# TLAPS Back-Translation Task: {name}

A Veil invariant for this package has been verified. The Veil model is a hand
translation of a TLAPS-Bench module, so that proof covers the TLA+ theorem only
if the translation is faithful. Prove the **original** theorem with TLAPS,
using the Veil invariant translated back into TLA+.

## Inputs

- Veil model: {model}
- Verified invariant clauses ({layer} arm): {clauses}
  (include the model's own `safety` and `invariant` clauses as well)
{notes_line}
- Upstream module task, flattened with its context: {module.parent}/
- The module you edit: {module}
- Targets (Veil safety clause → upstream proof unit):
{units}

## Rules

- Edit only the `AGENT HELPERS` region and the `AGENT PROOF` regions of the
  target units in {module.name}. Everything else is locked by the upstream
  checker; proof regions of other units stay `PROOF OMITTED`.
- Translate **every** Veil clause, safety and invariant, into its own TLA+
  definition over the upstream variables, undoing the encodings the notes
  describe. One Veil clause, one definition.
- The only other conjuncts allowed are type facts that Veil's sorts provided
  for free (TypeOK-style membership and domain facts). Do not otherwise
  strengthen, weaken or repair the invariant: if TLAPS cannot prove the
  theorem from it, that is the result, and the log says which obligation
  failed and why.
- Define `{tlaps.INVARIANT_NAME} ==` as a conjunction of those definition names
  and nothing else, and prove each target with the inductive-invariant
  skeleton: `Init => {tlaps.INVARIANT_NAME}`,
  `{tlaps.INVARIANT_NAME} /\\ [Next]_vars => {tlaps.INVARIANT_NAME}'` (split by
  action), `{tlaps.INVARIANT_NAME} => P`, then `PTL`. Helper lemmas are fine;
  `PROOF OMITTED`, `OBVIOUS` on a hard step that fails, and new axioms are not.
- Write `{module.parent}/{tlaps.TRANSLATION_FILE}`:
  `{{"invariant": "{tlaps.INVARIANT_NAME}", "clauses": {{"<veil clause>": "<TLA+ name>"}},
  "types": {{"<TLA+ name>": "<which Veil sort made it free>"}}}}`.

## Methodology

{self._skill_instruction()}

Check with the upstream grader (add `--raw` to see tlapm's obligations):

```bash
{self._cli(f"check-tlaps {package}/inference.json --output {package}/{tlaps.RESULT_FILE}")}
```

## Required outputs

- `{module}` with the helpers and proofs
- `{module.parent}/{tlaps.TRANSLATION_FILE}`
- `{package}/{tlaps.RESULT_FILE}` (`--output` from the final run; the driver
  grades the module again after your turn and replaces it with its own grade)
- `{package}/tlaps-log.md`: the clause-by-clause translation with each
  encoding undone, the type conjuncts and why, and the final verdict
"""
        return prompt + self._read_only(package) + self._guidance(ws, name)
