"""The component stages: the design of a split, and inference on it."""

from __future__ import annotations

import json
from pathlib import Path

from .. import safe_io
from ..abstract_child import is_child
from ..inference import load_inference_manifest
from ..lean import VeilRunnerError
from ..review import RecordClient
from ..vc_options import selection_off
from ..workspace import Workspace
from .base import RECONSIDER_SKETCH, RUN_EVALUATION_NOTE, Stage, _revision_pending, opt_minutes, sketch_recommendation


class ComponentDesignStage(Stage):
    """The decomposition arm shares abstract's input lock and agent runner.

    Its acceptance check is recomputed from Lean sources by the driver, never
    read from an agent-written status file or treated as a legacy SMT record.
    """

    command = "abstract"
    title = "InVeil — Component Design"
    log_stem = "abstraction"
    skill = "veil-component-inference"
    #: On an abstraction's child target the split model is the abstraction's (`may_revise`).
    revisable = True
    next_stage: str | None = "infer-components"
    requires: tuple[str, ...] = ("inference.json",)
    produces: tuple[str, ...] = ("decomposition.json", "abstraction-handoff.md")

    #: The layer the split composes into: its model is the one the spec splits, its clause file
    #: the one the spec writes, its original check the acceptance. The decompose route splits the
    #: concrete (original) model; simplify-decompose the abstract one (`AbstractComponent…`).
    layer = "concrete"
    #: The run's mode this stage belongs to, and the design handoff it writes.
    mode = "decompose"
    handoff = "abstraction-handoff.md"

    def may_revise(self, ws: Workspace, name: str) -> bool:
        return is_child(self.package_dir(ws, name))

    def _revision_text(self, ws: Workspace, name: str, otherwise: str) -> str:
        """What the prompt says of abstraction revision requests: none where no abstraction is
        above the split model; where one is, when a request is justified."""
        if not self.may_revise(ws, name):
            return f"This stage has no abstraction to revise; {otherwise}."
        return f"""Repair the split first: {otherwise}. When the evidence shows the abstract model
itself cannot support it, file request_abstraction_revision with supporting goal
IDs from a recorded check of the split model, a diagnosis and a specific
proposed model change. The evidence that justifies one: the same clause family
needed once per store or per copy of a fact (the abstraction kept a duplicate
it should merge); an abstract fact the split needs and the model does not have
(a guard or an import you can only state as the property); or many goals the
solver leaves unknown that no obligation closes. Say in the request why the
abstraction, not the split, is at fault. An independent judge reviews the
request while the call waits. If it accepts, end this stage: the run goes back
to abstract, checks the revised refinement, then returns to the component
stages. If it declines, its reasons come back: keep working in this session.
A few declined requests close the tool for this stage."""

    def _sketches(self, ws: Workspace) -> str:
        opts = getattr(ws, "opts", {})
        if not opts.get("sketch"):
            return ""
        choice = sketch_recommendation() + (
            " Use sketches as analysis aids for the split. Check the obligations on the protected model."
            " Record what each round taught you in your log.")
        return f"## Sketches\n\n{choice}\n\n{RECONSIDER_SKETCH}\n\n"

    def _layer_text(self) -> str:
        """What differs on this stage's layer, for its prompt."""
        if self.layer == "concrete":
            return ("The protected model is the original (concrete) model; the split composes into the "
                    "concrete layer's original invariant check.")
        return ("This run is the simplify pipeline: the abstraction and its refinement check are done, and "
                "the transfer stage after this one moves the abstract invariant to the original model. The "
                "protected model is the abstract model (Abstract.lean), read-only from here on; set "
                '"layer": "abstract" in the spec. The split composes into the abstract layer\'s original '
                "invariant check, which is what accepts it.")

    @property
    def acceptor(self) -> str:
        return "decomposition spec check"

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        cli = self._cli("check-decomposition")
        bound = f"--inference-manifest {package}/inference.json"
        return f"""# Component design: {name}

Mode: {self.mode}. {self._layer_text()}

{self._skill_instruction()}

{self._sketches(ws)}Work in {package}. Write decomposition.json, schema 3: a decomposition spec.
The skill's REFERENCE.md gives the format, its example a complete one. The
spec states the split as data:

- the components, and the actions each owns: every action of the model has
  exactly one owner;
- each component's view: the fields of the model's state it reads or writes;
- its invariant, as clauses in the model's own clause syntax over those fields
  (or the name of a safety clause of the model); which of them it exports, and
  which exported clauses of other components it imports;
- the names of its required relations: initial and guarantee, and optionally
  rely and frame. There is no own relation: owned actions are used directly.
  Write the relations in the listed Lean sources, over the generated views.

From the spec the tool generates the views, the {self.layer} layer's clause file
and the statement of every obligation. Never write clauses into that file by
hand, and do not edit the protected model. Keep every relation first-order
over the fields of its view: quantifiers, equalities and the model's own
functions; no lists, no `decide`, no structure updates. The solver takes
nothing else.

{self._revision_text(ws, name, "repair the component design within this task")}

The guarantee is the component's promise on its owned actions, checked on
those actions and tested by walks. Leave rely out unless a coarser assumption
than the other components' guarantees helps.

Write {self.handoff} explaining ownership, each view, imports and exports,
and which obligations need further checking. Use {{"smt": []}} for any
obligations you try at this stage. The next stage checks the obligations and
finishes the protected model's full invariant check. Validate with:

{cli} {package}/decomposition.json {bound} --phase validate

It checks the spec against the protected model and writes the clause file.
The driver repeats it from source.
""" + self._read_only(package) + self._guidance(ws, name)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        if self._revision_requested(ws, name):
            return False
        return self._check_package(ws, name, "validate")

    def _revision_requested(self, ws: Workspace, name: str) -> bool:
        """An accepted abstraction revision request ends a revisable component stage: the controller
        revises the abstraction next, whatever this stage's gate would say (as plain infer)."""
        if self.revisable and _revision_pending(self.package_dir(ws, name)):
            print(f"  {name:<20}abstraction revision requested; gate skipped")
            return True
        return False

    def _require_spec(self, ws: Workspace, path: Path) -> None:
        """The run is in this stage's mode, and ``path`` is a decomposition spec of its layer."""
        from .. import composition

        mode = ws.opts.get("abstraction_mode", "simplify")
        if mode != self.mode:
            raise ValueError(f"this component stage takes --abstraction-mode={self.mode}, not {mode}")
        if not composition.is_spec(path):
            raise ValueError("component stages take a decomposition spec: decomposition.json with schema 3; schema 2 is no longer supported: "
                             "own was removed, guarantee is required, rely is optional")
        layer = composition.load(path).layer
        if layer != self.layer:
            raise ValueError(f'the spec composes into the {layer} layer; in this mode it is "layer": "{self.layer}"')

    def _check_package(self, ws: Workspace, name: str, phase: str) -> bool:
        from .. import composition, run_budget

        package = self.package_dir(ws, name)
        try:
            manifest = load_inference_manifest(package / "inference.json")
            path = package / composition.FILE
            self._require_spec(ws, path)
            timeout = float(ws.opts.get("check_minutes", 5)) * 60
            remaining = run_budget.left()
            if remaining is not None:
                timeout = min(timeout, remaining)
            if timeout < 1:
                raise ValueError("no time left for the source check")
            layer = manifest.layer(self.layer)
            report = composition.run(path, phase=phase, timeout=int(timeout), module=layer.module,
                                     model_path=layer.model, invariants_file=layer.invariants)
            safe_io.write_text(package, package / "decomposition-result.json", json.dumps(report, indent=2) + "\n")
            if report.get("status") != "checked":
                print(f"  {name:<20}component {phase}: {report.get('error', report.get('status'))}")
                return False
            return True
        except (OSError, ValueError, VeilRunnerError) as exc:
            print(f"  {name:<20}component {phase}: {exc}")
            return False


class ComponentInferenceStage(ComponentDesignStage):
    command = "infer-components"
    title = "InVeil — Local Invariant Inference"
    log_stem = "component-inference"
    next_stage: str | None = None
    requires = ("inference.json", "decomposition.json", "abstraction-handoff.md")
    produces = ("concrete-invariants.lean", "concrete-invariant-result.json", "component-inference.md")
    final_result = "concrete-invariant-result.json"
    certificate_layer = "concrete"

    @property
    def acceptor(self) -> str:
        return "protected original concrete invariant check"

    def check(self, ws: Workspace, names: list[str], ledger: RecordClient | None = None) -> bool:
        if ws.opts.get("abstraction_mode", "simplify") != self.mode:
            print(f"  BLOCKED this infer-components requires --abstraction-mode={self.mode}")
            return False
        return super().check(ws, names, ledger)

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        cli = self._cli("check-decomposition") + f" --inference-manifest {package}/inference.json"
        # A walk runs the original model on its validation instance: the concrete layer only.
        walk = f"{cli} {package}/decomposition.json --phase walk --seed 7\n" if self.layer == "concrete" else ""
        walk_text = (" `walk` reads exports and guarantees on real executions of the model (a check under "
                     "`unchecked` was not tested).") if self.layer == "concrete" else ""
        method = ("use the existing proof tools" if selection_off() else
                  "try `check_premises` with the relevant clauses, then use the existing proof tools")
        return f"""# Local invariant inference: {name}

Mode: {self.mode}. {self._layer_text()}

{self._skill_instruction()}

{self._sketches(ws)}Read {package}/decomposition.json (the decomposition spec) and the design
handoff, {package}/{self.handoff}. Your job: find each component's invariant,
and check the local and connection obligations of the split. Use them to
analyze the split. The tool composes solver-proved obligations into proofs of
the protected model's verification conditions.
{self._revision_text(ws, name, "update the spec and the relations as needed")}

Change a clause, a view, an import or a relation in the spec and its sources,
then validate again: it rewrites the generated clauses of the {self.layer} clause
file. Clauses you add below its generated part stay; the tool does not compose
them, the solver checks them as before.

{cli} {package}/decomposition.json --phase validate
{cli} {package}/decomposition.json --phase local --component NAME [--obligation initial|own|environment|guarantee]
{cli} {package}/decomposition.json --phase connections [--obligation cover:initializer|step:MOVER>OBSERVER|safety:CLAUSE]
{cli} {package}/decomposition.json --phase bmc --component NAME --depth 3
{walk}
Use {{"smt": []}} for each obligation in the spec and run the local and
connection checks. Do not write hand proofs of component obligations.
When SMT leaves an obligation undecided, search carefully for counterexamples:

- Check with SMT using suitable premises from the generated statement under
  both finite-model-find settings (`false` and `true`). Inspect the solver's
  recorded attempts to see which checks it already ran. A `veil_smt` or
  `veil_bmc` you write yourself runs with finite model finding off by default.
  In a few cases, setting it to `true` (`set_option veil.smt.finiteModelFind
  true in`) proves what `false` cannot.
- Run `--phase bmc` on the relevant components. Choose a depth that exercises
  the behavior in question and record the depth reached. BMC explores a
  component under its rely or the other components' guarantees.{walk_text}
- When sketching is enabled, use sketches where they help test the clause,
  relation or split.

A counterexample means a clause, guarantee, rely or split to repair. Record
each obligation in your log as `proved`, `checked-not-proved` (with the premises,
SMT outcomes, BMC depth and result, and any other checks run), or `refuted`
(with a counterexample to the obligation's statement). An undecided solver
result alone is inconclusive.

The proof is the protected model's full invariant check through
veil_checker.check with kind=invariants, layer={self.layer}, mode=full.
Its `composition` report shows the goals proved by composition and which
obligation kept each affected goal open. Every goal that composition leaves
open, including `doesNotThrow`, goes through the ordinary per-clause check
as in direct inference. Repair clauses when those goals produce counterexamples.
For a goal implied by the current clauses that SMT cannot close, {method}
to hand-prove that protected-model goal if needed.

Your log is {package}/component-inference.md: a line or two per iteration
(the obligation or goal, the clause or relation changed), and each
obligation's status as above. The stage ends when the full check has a
current protected ledger record that it holds.
""" + RUN_EVALUATION_NOTE + self._read_only(package) + self._guidance(ws, name)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        package = self.package_dir(ws, name)
        if self._revision_requested(ws, name):
            return False
        if ledger is None:
            print(f"  {name:<20}BLOCKED the original invariant check requires the checker service")
            return False
        try:
            self._require_spec(ws, package / "decomposition.json")
            target = load_inference_manifest(package / "inference.json").layer(self.layer)
            if target.invariants is None:
                # The section is read-only: no turn can add it.
                raise ValueError(f"inference.json declares no {self.layer}.invariants file, so no original "
                                 "check can pass")
            if not target.invariants.is_file():
                raise ValueError("validate the spec: it writes the clause file")
            problem = self._ledger_gate(ledger, package, self.final_result, name,
                                        opt_minutes(ws, "recheck_minutes"))
            if problem is not None:
                print(f"  {name:<20}{problem}")
                return False
            return True
        except (OSError, ValueError, VeilRunnerError) as exc:
            print(f"  {name:<20}BLOCKED original invariant check: {exc}")
            return False
