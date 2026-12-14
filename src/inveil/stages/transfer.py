"""The transfer stage: the abstract invariant onto the concrete model."""

from __future__ import annotations

from .. import abstract_child
from ..review import RecordClient
from ..workspace import Workspace
from .base import Stage, _revision_pending, opt_minutes


class InvariantTransferStage(Stage):
    command = "transfer"
    #: The last stage of the abstraction route: its output passes the concrete layer's full check.
    next_stage = None

    @property
    def acceptor(self) -> str:
        return "the concrete invariant check"

    title = "InVeil — Invariant Transfer"
    skill = "veil-invariant-transfer"
    log_stem = "invariant-transfer"
    description = """
Transport the abstract invariant onto the concrete model and close the induction.

Prerequisites:
  the abstract invariant (abstract-invariants.lean), brought back from the
  abstract model's child target when there is one.
"""
    requires = (
        "inference.json",
        "Refinement.lean",
        "abstract-invariants.lean",
        "abstraction-handoff.md",
        "abstraction-contracts.json",
    )
    produces = ("concrete-invariants.lean", "transfer-report.md", "concrete-invariant-result.json")
    #: What the route delivers is the concrete invariant: the concrete layer's check, on the concrete
    #: model and its clauses alone, is the stage's final check and the route's gate. The abstract
    #: layer is an intermediate product, checked where it was produced and not again here.
    final_result = "concrete-invariant-result.json"
    certificate_layer = "concrete"

    def check(self, ws: Workspace, names: list[str], ledger: RecordClient | None = None) -> bool:
        """Before its own prerequisites: for a package whose abstract model has a child target,
        the child's result is brought back (`inveil.abstract_child.bring_back`): copies of files,
        no check. The child's invariant was checked where it was produced (the gate of the path's
        element that ran there, `inveil.pipeline.run`), and nothing here depends on it holding:
        the concrete layer's check decides the route."""

        ok = True
        for name in names:
            package = self.package_dir(ws, name)
            child = abstract_child.child_of(package)
            if not (child / "inference.json").is_file():
                continue  # No child (an older package): its abstract invariant is its own.
            try:
                abstract_child.bring_back(package, abstract_child.result_kind(child))
            except (OSError, UnicodeError, ValueError) as exc:
                print(f"  {name:<20}BLOCKED cannot bring back the child target's result ({exc}) "
                      f"(child target {child.parent.parent})")
                ok = False
        return ok and super().check(ws, names, ledger)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        """The copies of the child target's result are frozen in this stage; then the concrete
        layer's full check: a current, protected record of it holds."""

        package = self.package_dir(ws, name)
        problem = abstract_child.frozen_problem(package)
        if problem is None and self.revisable and _revision_pending(package):
            # The controller revises the abstraction next, whatever the check would say.
            problem = "abstraction revision requested; gate skipped"
        if problem is None and ledger is None:
            problem = "BLOCKED the concrete invariant check requires the checker service"
        if problem is None:
            assert ledger is not None
            problem = self._ledger_gate(ledger, package, self.final_result, name, opt_minutes(ws, "recheck_minutes"))
        if problem is not None:
            print(f"  {name:<20}{problem}")
            return False
        print(f"  {name:<20}inference package OK")
        return True

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        prompt = f"""# Veil Invariant Transfer Task: {name}

Push the abstract inductive invariant through the projection and close the
induction on the concrete model.

## Inputs

- Manifest: {package}/inference.json
- Concrete model: {package / self.model_file(package)}
- Abstract invariant: {package}/abstract-invariants.lean
- Projection: {package}/Refinement.lean
- Finite refinement result, if the verdict check ran: {package}/refinement-result.json
- Abstraction design handoff: {package}/abstraction-handoff.md
- Component contracts and support expectations: {package}/abstraction-contracts.json
- Transported clauses (you own this file): {package}/concrete-invariants.lean

Use the formal models and the design handoff for this stage. Do not read
`abstraction.md`, `inference-log.md`, or earlier agent session logs; their
detailed iteration history is not a transfer input.

## Methodology

{self._skill_instruction()}

Run each check through the `veil_checker` MCP tool `check` with
kind=invariants and layer=concrete. Only those runs are recorded, and the
record is what counts: the pipeline's gate reads the latest record of the
concrete layer's full check, not a result file, and runs that check itself
when no current record exists. The shell CLI
(`{self._cli(f"check-invariants {package}/inference.json concrete")}`) is a fallback only if the checker server is unavailable;
its runs leave no record.

## Required outputs

- `{package}/concrete-invariants.lean`
- `{package}/transfer-report.md`
- `{package}/concrete-invariant-result.json`, which the checker service writes
  from the concrete layer's full check
"""
        return self._complete_prompt(ws, name, prompt)
