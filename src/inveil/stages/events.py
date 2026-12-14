"""The critical-events stage."""

from __future__ import annotations

from ..workspace import Workspace
from .base import Stage


class CriticalEventsStage(Stage):
    command = "events"
    next_stage = "abstract"
    #: It runs before any abstraction exists.
    revisable = False
    title = "InVeil — Critical Actions"
    skill = "veil-critical-events"
    log_stem = "critical-events"
    description = """
Decide which concrete actions the abstract model must observe.

Prerequisites:
  the concrete model in .inveil/inference/ and its inference.json
"""
    requires = ("inference.json",)
    produces = ("critical-actions.json", "critical-actions.md")

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        prompt = f"""# Veil Critical Events Task: {name}

Identify the concrete actions that must occur as observational events on
paths supplied later by the abstraction agent. Do not select paths or read
any abstract artifact.

## Inputs

- Concrete model: {package / self.model_file(package)}
- Output directory: {package}

Work from the concrete model and its safety property alone. Do not read
`Abstract.lean`, `Refinement.lean`, the check files under `Refinement/` or
`abstraction.md` if an earlier attempt left them in this package: a list
written to fit an existing abstraction constrains nothing.

## Methodology

{self._skill_instruction()}

## Required outputs

- `{package}/critical-actions.json`
- `{package}/critical-actions.md`
- the `critical_actions` key added to `{package}/inference.json`
"""
        return self._complete_prompt(ws, name, prompt)
