"""The two stages of a level in the ghost refinement pipeline (`inveil.ghost_refinement`).

Each runs as a new session, its state in files under ``levels/<k>/``; the
driver (`inveil.pipeline.ghost`) sets the level and the attempt
(`ghost_refinement.LEVEL_ENV`) and alternates them:

- ``ghost-model``: the main agent designs and writes level k's model, its
  ``design.md``, and the state and action parts of ``mapping.json``;
- ``ghost-migrate``: the migration agent, which sees levels k-1 and k only,
  carries the clauses over (with an optional map of renames and splits), and
  closes the level's goals with per-action provers, or reports a model
  problem (`ghost_refinement.MODEL_PROBLEM`).
"""

from __future__ import annotations

import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

from .. import ghost_refinement as ghost
from .. import run_budget, safe_io, smt_cache
from ..agents import TurnFiles
from ..lean import repository_root
from ..review import RecordClient, holds
from ..vc_options import selection_off
from ..workspace import Workspace
from .base import RUN_EVALUATION_NOTE, Stage, anchored, continuation_text, coverage_text
from .direct import DirectInferenceStage

#: The model stage's files of a level, which the migration stage may not change.
MODEL_FILES = (ghost.MODEL, ghost.DESIGN, ghost.MODEL_NOTES)


def model_snapshot(package: Path, k: int) -> dict[str, bytes | None]:
    """The model stage's files of level k as they are (None: missing), read without following a link."""
    found: dict[str, bytes | None] = {}
    for name in MODEL_FILES:
        try:
            found[name] = safe_io.read_bytes(package, _level_files(package, k) / name)
        except OSError:
            found[name] = None
    return found


def restore_model(package: Path, k: int, snapshot: dict[str, bytes | None]) -> list[str]:
    """Put back the model stage's files of level k as ``snapshot`` has them; the names of those that differed."""
    changed = [name for name, data in model_snapshot(package, k).items() if data != snapshot.get(name)]
    for name in changed:
        path = _level_files(package, k) / name
        data = snapshot[name]
        if data is None:
            safe_io.unlink(package, path)
        else:
            safe_io.write_bytes(package, path, data)
    return changed


def _level_files(package: Path, k: int) -> Path:
    return package / ghost.level_dir(k)


def _read(path: Path, package: Path) -> str | None:
    """``path`` in ``package``, never through a link: the level files are the agents' to write."""
    try:
        return safe_io.read_text(package, path)
    except (OSError, UnicodeError):
        return None


def mapping(package: Path, k: int) -> dict[str, Any] | None:
    try:
        found = json.loads(_read(_level_files(package, k) / ghost.MAPPING, package) or "null")
    except ValueError:
        return None
    return found if isinstance(found, dict) else None


def model_problems(package: Path, k: int) -> list[str]:
    """What keeps level k's model stage from being done, the driver's only conditions on it: a readable
    `mapping.json` with a kind (which says whether the level is the last), the level's model, its registration
    in `inference.json` (its checker layer), and, on the last level, the erasure check. The rest of the
    mapping and the design note are guidance (`model_warnings`)."""

    level = _level_files(package, k)
    found = mapping(package, k)
    if found is None:
        return [f"{ghost.level_dir(k)}/{ghost.MAPPING} is missing or not a JSON object"]
    kind = found.get("kind")
    if kind not in ghost.KINDS:
        return [f"`kind` in {ghost.level_dir(k)}/{ghost.MAPPING} must be one of {', '.join(ghost.KINDS)}"]
    if kind == ghost.ORIGINAL:
        return []
    manifest = json.loads(_read(package / "inference.json", package) or "{}")
    model = _read(level / ghost.MODEL, package)
    if model is None:
        return [f"{ghost.level_dir(k)}/{ghost.MODEL} is missing"]
    problems: list[str] = []
    expected = {"model": f"{ghost.level_dir(k)}/{ghost.MODEL}", "invariants": f"{ghost.level_dir(k)}/{ghost.INVARIANTS}"}
    if kind == ghost.ABSTRACT:
        entry = (manifest.get("sketches") or {}).get(f"level{k}") or {}
        if any(entry.get(key) != value for key, value in expected.items()) or not entry.get("module"):
            problems.append(f"register the level in inference.json: \"sketches\": {{\"level{k}\": "
                            f"{{\"module\": \"<its veil module>\", \"model\": \"{expected['model']}\", "
                            f"\"invariants\": \"{expected['invariants']}\"}}}}")
    else:
        entry = manifest.get("ghost") or {}
        if any(entry.get(key) != value for key, value in expected.items()) or not entry.get("module"):
            problems.append(f"register the level in inference.json: \"ghost\": {{\"module\": \"<its veil module>\", "
                            f"\"model\": \"{expected['model']}\", \"invariants\": \"{expected['invariants']}\"}}")
        original = _read(package / str(manifest.get("concrete", {}).get("model", "")), package)
        problems += ghost.erasure_problems(original or "", model)
    return problems


def model_warnings(package: Path, k: int) -> list[str]:
    """What the guide asks of level k's model stage that the driver does not require: the design note, and
    the mapping's level, state and action map (which `carry.json`'s hints use)."""

    level = _level_files(package, k)
    found = mapping(package, k)
    if found is None:
        return []
    warnings = [] if (level / ghost.DESIGN).is_file() else [f"{ghost.level_dir(k)}/{ghost.DESIGN} is missing"]
    previous = level_model(package, k - 1) if k > 0 else None
    return warnings + ghost.mapping_problems(found, k=k, model=level_model(package, k), previous=previous)


class _Level:
    """What both stages share: the level and attempt the driver set, per-level turn files."""

    command = ""

    @property  # type: ignore[override]
    def log_stem(self) -> str:
        k, attempt = ghost.current()
        return f"{self.command}-l{k}-a{attempt}"

    def turn_files(self, ws: Workspace, name: str) -> TurnFiles:
        wd = ws.work_dir(name)
        return TurnFiles(log=wd / f"{self.log_stem}.log", prompt=wd / f".{self.log_stem}-prompt.md")

    def _complete_prompt(self, ws: Workspace, name: str, prompt: str) -> str:
        """The ghost stages' own end of the prompt: what they use of the checker and nothing of the other
        stages' (refinement walks, lifts, temporal goals, abstraction revisions)."""

        package = self.package_dir(ws, name)  # type: ignore[attr-defined]
        model = package / self.model_file(package)  # type: ignore[attr-defined]
        prompt += f"""
## The problem is read-only

`{model}` and the `concrete` and `validation` sections of
`{package}/inference.json` state the problem. Never edit, move or re-point them: a turn that does fails,
and they are put back. If you believe the original model is wrong, raise a model concern with
`raise_model_concern` (your reasons and, if you can, a trace on a finite instance).

## Working

Time left for this level (its model and its migration together): {run_budget.describe(run_budget.left())}.
Checkout root: `{repository_root()}`; resolve repository paths there and do not search outside it.
`/tmp` does not survive between turns: keep what a later session needs in the level's directory.
Use the `veil_checker` MCP tools (in Claude Code, `mcp__veil_checker__<tool>`): only what they record
counts. Run one heavy job at a time (a check of any kind or its continue_check, a model run
or search). Independent light calls (probes, proof attempts, reads) can be sent together in one turn: the
checker may queue them, which costs wall time, not turns. For a long check pass wait=false and follow it with `continue_check`;
never poll with sleeps. A tool error is not a pass.
"""
        if self.command == "ghost-migrate":
            method = "" if selection_off() else "`check_premises` with the clauses its argument uses, then "
            prompt += f"""Revise the clauses with incremental checks (`check` with mode="incremental");
`open_goals` lists the goals without an entry, with their job and failure ids. A goal you believe the
clauses imply: {method}a hand proof (`export_goal`,
`beam_probe`, `try_proof`; joint=true for goals of one action that share reasoning). A fact several proofs
need goes in the lemma library (`add_lemma`). A clause that follows from others in one state is derived
(`derive [D] from [S...]`). A valid counterexample to induction needs a clause change, not a proof.
""" + RUN_EVALUATION_NOTE
        return prompt + self._guidance(ws, name)  # type: ignore[attr-defined]


class GhostModelStage(_Level, Stage):  # type: ignore[override]
    command = "ghost-model"
    title = "InVeil — Ghost Refinement: Level Model"
    skill = "veil-ghost-refinement"
    revisable = False
    description = """
Design and write one level's model in the ghost refinement pipeline (run by `infer-run --pipeline ghost`).
"""
    requires = ("inference.json",)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        k, _ = ghost.current()
        problems = model_problems(self.package_dir(ws, name), k)
        for problem in problems:
            print(f"  {name:<20}{problem}")
        return not problems

    def stage_end(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                  seconds: Callable[[], float | None]) -> str | None:
        k, _ = ghost.current()
        problems = model_problems(package, k)
        if not problems:
            return None
        return ("The level is not ready for its migration:\n" + "\n".join(f"- {p}" for p in problems)
                + f"\n\nFix these and end your turn. Time left: {left}.")

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        k, attempt = ghost.current()
        level = _level_files(package, k)
        before = (f"- Level {k - 1}: `{_level_files(package, k - 1)}` (its design.md, model, mapping, notes)\n"
                  if k > 0 else "")
        feedback = level / ghost.FEEDBACK
        again = (f"\nThis is attempt {attempt} at level {k}. The last migration of this level did not finish; "
                 f"read `{feedback}` first: it says why, with the migration agent's evidence.\n"
                 if feedback.is_file() else "")
        prompt = f"""# Ghost refinement, level {k}: the model

You design and write level {k} of a chain of models that ends in the original
model with ghost fields. Another agent then carries the invariant over to this
level and closes its goals; you only write the model.
{again}
## Inputs

- Manifest: `{package}/inference.json`
- Original model (read-only): `{package / self.model_file(package)}`
{before}- This level's directory: `{level}`

## What you write in `{level}`

- `{ghost.DESIGN}`: what this level adds; each field classified as history
  (kept as ghost), a function of the concrete state (with the function), or
  neither (then redesign it)
- `{ghost.MODEL}`: the level's model (not for `kind: original`)
- `{ghost.MODEL_NOTES}`: decisions for the next session at this level
- `{ghost.MAPPING}`: `level`, `kind`, `state`, `actions` (the skill gives the schema)
- the level's registration in `inference.json` (the skill says where)

## Methodology

{self._skill_instruction()}

Scenario tests with `run_model` are yours to choose (recommended: `bfs` on a small instance,
and `walk` or `guided`), on the level's model itself and within a budget: a few minutes in all
for a small model, at most half an hour for a large one. Make the model compile, and call
`check_level` with level={k} before you end your turn: it runs the checks the driver runs when
your turn ends.
"""
        return self._complete_prompt(ws, name, prompt)


class GhostMigrationStage(_Level, DirectInferenceStage):  # type: ignore[override]
    @classmethod
    def ghost_enabled(cls) -> bool:
        # The ghost pipeline's migration delivers a ghost model whatever the direct stage's option.
        return True

    command = "ghost-migrate"
    title = "InVeil — Ghost Refinement: Migration"
    skill = "veil-ghost-migration"
    description = """
Carry one level's invariant over and close its goals in the ghost refinement pipeline (run by `infer-run
--pipeline ghost`).
"""
    requires = ("inference.json",)
    # The log of a ghost level is its inference-notes.md, never baseline-log.md (the short circuit too).
    produces = ("baseline-invariants.lean", "baseline-result.json")  # type: ignore[assignment]

    @staticmethod
    def kind(package: Path) -> str | None:
        k, _ = ghost.current()
        return (mapping(package, k) or {}).get("kind")

    def level_done(self, ledger: RecordClient, package: Path) -> list[str]:
        """Why an abstract level is not done: the newest current whole check of its layer does not hold (a
        whole check proves each goal with its certificate entry). Empty when it is done. An abstract level is a step towards
        the last one, whose full check is the run's gate. The clause map is never a condition (`clause_map`)."""

        from ..checker_daemon import DaemonError

        k, _ = ghost.current()
        layer = ghost.layer(k)
        try:
            newest = self._newest_whole(ledger, package, layer)
        except (DaemonError, OSError, ValueError) as exc:
            return [f"the records could not be read: {exc}"]
        if newest is None or not holds(newest):
            return [f"no current whole check of layer `{layer}` holds: run `check` with kind=invariants "
                    f"and layer={layer} once every goal is closed"]
        return []

    def problem_files(self, package: Path) -> tuple[Path, ...]:
        # The level's model is the model stage's: the sandbox lets the migration agent read it, not write it.
        # (`pipeline.ghost` also puts back a change an unsandboxed turn made, as a model problem.)
        k, _ = ghost.current()
        root, inside = anchored(package)
        level = inside / ghost.level_dir(k)
        return (*super().problem_files(package),
                *(level / name for name in MODEL_FILES if safe_io.is_regular_file(root, level / name)))

    def stage_end(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                  seconds: Callable[[], float | None]) -> str | None:
        k, _ = ghost.current()
        if (_level_files(package, k) / ghost.MODEL_PROBLEM).is_file():
            return None  # The driver goes back to the model stage with the report.
        kind = self.kind(package)
        if kind == ghost.ORIGINAL:
            return super().stage_end(ledger, package, left=left, ahead=ahead, seconds=seconds)
        if kind == ghost.GHOST:
            return self._last_level_end(ledger, package, left=left, ahead=ahead, seconds=seconds)
        problems = self.level_done(ledger, package)
        if not problems:
            return None
        return (f"Level {k} is not done. Time left: {left}.\n\n" + "\n".join(f"- {p}" for p in problems)
                + f"\n\nKeep closing its goals, or, if the model is wrong, write `{ghost.MODEL_PROBLEM}` with the "
                "evidence and end your turn.")

    def _last_level_end(self, ledger: RecordClient, package: Path, *, left: str, ahead: list[str],
                        seconds: Callable[[], float | None]) -> str | None:
        """The continuation of the last level's migration: about its own layer (`ghost`), never the baseline."""

        from ..checker_daemon import DaemonError

        status = self.ghost_status(ledger, package)
        if status.get("delivery"):
            return None
        if status.get("review_id"):
            return self._finish_ghost(ledger, package, left=left, ahead=ahead, seconds=seconds)
        try:
            newest = self._newest_whole(ledger, package, "ghost")
            coverage = ledger.client.call(package, "driver", "certificate", {"layer": "ghost"})
        except (DaemonError, OSError, ValueError):
            newest, coverage = None, None
        return (continuation_text("full invariant check of the last level (layer `ghost`)", package, newest, left=left,
                                  ahead=ahead, certificate=coverage_text(coverage) if coverage else None)
                + "\n\nSubmit the current model with `submit_ghost_protocol` and close every goal of layer `ghost`; "
                f"if the model is wrong, write `{ghost.MODEL_PROBLEM}` with the evidence and end your turn.")

    def summarize(self, ws: Workspace, names: list[str]) -> None:
        # The baseline outputs are this stage's only when the level is the original model itself.
        if all(self.kind(self.package_dir(ws, name)) == ghost.ORIGINAL for name in names):
            super().summarize(ws, names)

    def accepts(self, ws: Workspace, name: str, ledger: RecordClient | None = None) -> bool:
        # The driver decides what follows (`pipeline.ghost`): the next level, the model stage again, or delivery.
        return True

    def build_prompt(self, ws: Workspace, name: str) -> str:
        package = self.package_dir(ws, name)
        k, attempt = ghost.current()
        level = _level_files(package, k)
        kind = self.kind(package)
        if kind == ghost.ORIGINAL:
            where = (f"Level {k} is the original model itself. Find its invariant on layer `baseline`, clauses "
                     f"in `{package}/baseline-invariants.lean`.")
        elif kind == ghost.GHOST:
            where = (f"Level {k} is the last: the original model with ghost fields, layer `ghost`, clauses in "
                     f"`{level / ghost.INVARIANTS}`. Deliver it with `submit_ghost_protocol` (the judge reviews "
                     "every submission) and close every goal; the driver then runs its full check.")
        else:
            where = f"Level {k} is layer `{ghost.layer(k)}`, clauses in `{level / ghost.INVARIANTS}`."
        notes = level / ghost.INFERENCE_NOTES
        clause_file = package / "baseline-invariants.lean" if kind == ghost.ORIGINAL else level / ghost.INVARIANTS
        ends = ("a whole check of its layer holds" if kind == ghost.ABSTRACT else
                "`certificate` says complete" + (" and the judge accepted it" if kind == ghost.GHOST else ""))
        if k == 0:
            # Nothing to carry: no level before, no carry.json, no clause map, no earlier proofs.
            prompt = f"""# Ghost refinement, level 0: the invariant (attempt {attempt})

{where}

## Inputs

- Manifest: `{package}/inference.json`
- Level 0: `{level}` (`{ghost.DESIGN}`{'' if kind == ghost.ORIGINAL else f', `{ghost.MODEL}`'}, `{ghost.MAPPING}`)

There is no level before: find the invariant from scratch. Create `{clause_file}`
if it is missing. `{ghost.MODEL}`, `{ghost.DESIGN}` and `{ghost.MODEL_NOTES}` are the model stage's: do not
change them; a model change goes through `{ghost.MODEL_PROBLEM}`, which ends the stage.

## What you write

- `{clause_file}`
- `{notes}`: your working log (where the guides say `baseline-log.md`, write here):
  one or two lines per iteration, and rejected candidates with why (job id, failing goal or trace)
- `{level / ghost.MODEL_PROBLEM}`, only if the model must change: what, why, and the evidence

## Methodology

{self._skill_instruction()} At level 0, skip its parts about the level before.

Give the goals the solver leaves open, per action, to prover subagents. End your turn when
{ends}, or when you have written `{ghost.MODEL_PROBLEM}`.
"""
            return self._complete_prompt(ws, name, prompt)
        prompt = f"""# Ghost refinement, level {k}: migration (attempt {attempt})

{where}

## Inputs

- Manifest: `{package}/inference.json`
- Level {k}: `{level}` (`{ghost.DESIGN}`, `{ghost.MODEL}`, `{ghost.MAPPING}`)
- Level {k - 1}: `{_level_files(package, k - 1)}` (model, invariants, mapping, notes)
- What the driver carried over: `{level / ghost.CARRY}` (the action map, the seeded clauses, and what
  `restore_certificate` restored of level {k - 1}'s certificate)

Read levels {k - 1} and {k} only. Do not read other levels{' or the original model' if kind == ghost.ABSTRACT else ''}.
The level's `{ghost.MODEL}`, `{ghost.DESIGN}` and `{ghost.MODEL_NOTES}` are the model stage's:
do not change them. A model change goes through `{ghost.MODEL_PROBLEM}`, which ends the stage.

## What you write in `{level}`

- `{ghost.INVARIANTS}`: it starts as level {k - 1}'s clauses
- optionally, a `clauses` map in `{ghost.MAPPING}` of the clauses you renamed or split (a help, never required)
- `{ghost.INFERENCE_NOTES}`: your working log (where the guides say `baseline-log.md`, write here): one or
  two lines per iteration, and rejected candidates with why (job id, failing goal or trace)
- `{ghost.MODEL_PROBLEM}`, only if the model must change: what, why, and the evidence (job or run ids)

## Methodology

{self._skill_instruction()}

After renaming or splitting clauses, record it in the map and call `restore_certificate` with level={k}.
Give each action whose goals are still open to a prover subagent of its own. Say which situation it
is in, from `{ghost.CARRY}` (the earlier proof failed here; the action only gained assignments or guards:
edit the earlier proof; its structure changed: rewrite it), and pass the earlier proof's file, the
action's diff and your clause map. End your turn when
{ends}, or when you have written `{ghost.MODEL_PROBLEM}`.
"""
        return self._complete_prompt(ws, name, prompt)


def write_carry(package: Path, k: int) -> dict[str, Any] | None:
    """Level k's `ghost_refinement.CARRY`, from level k-1's model and its hand proofs; None at level 0 or
    when level k-1 is not an abstract level."""

    if k == 0 or (mapping(package, k - 1) or {}).get("kind") != ghost.ABSTRACT:
        return None
    found = mapping(package, k) or {}
    manifest = json.loads(_read(package / "inference.json", package) or "{}")
    model = (_read(package / str(manifest.get("concrete", {}).get("model", "")), package) if found.get("kind") == ghost.ORIGINAL
             else _read(_level_files(package, k) / ghost.MODEL, package)) or ""
    previous = _read(_level_files(package, k - 1) / ghost.MODEL, package) or ""
    rows = [row for row in smt_cache.read(package) if row.get("row") == "proof" and row.get("layer") == ghost.layer(k - 1)]
    plan = ghost.carry_plan(found, model=model, previous=previous, proofs=rows,
                            new_fields=set(_fields(model)) - set(_fields(previous)))
    safe_io.write_json(package, _level_files(package, k) / ghost.CARRY, plan)
    return plan


def _fields(model: str) -> dict[str, str]:
    """The mutable fields a model declares; none when they cannot be read."""
    from ..manifest import ManifestError
    from ..port_map import signatures

    try:
        return dict(signatures(model).fields)
    except (ManifestError, ValueError):
        return {}


def level_layer(package: Path, k: int) -> str | None:
    """The checker layer of level k, by its kind; None before its model stage wrote the mapping."""
    kind = (mapping(package, k) or {}).get("kind")
    return {ghost.ABSTRACT: ghost.layer(k), ghost.GHOST: "ghost", ghost.ORIGINAL: "baseline"}.get(str(kind))


def seed_clauses(package: Path, k: int) -> bool:
    """Start level k's clause file from level k-1's, when it is empty and level k-1 is an abstract level:
    each earlier clause is then kept until the migration agent changes it. A derivation that names something
    level k does not have is dropped or retargeted (`ghost_refinement.seed`), as `carry.json`'s ``seeded``
    says. Whether it was seeded."""

    if k == 0 or (mapping(package, k - 1) or {}).get("kind") != ghost.ABSTRACT:
        return False
    path = _level_files(package, k) / ghost.INVARIANTS
    if (_read(path, package) or "").strip():
        return False
    before = _read(_level_files(package, k - 1) / ghost.INVARIANTS, package)
    if not before:
        return False
    text, changes = ghost.seed(before, before=_read(_level_files(package, k - 1) / ghost.MODEL, package) or "",
                               now=level_model(package, k))
    safe_io.write_text(package, path, text)
    carry = _level_files(package, k) / ghost.CARRY
    try:
        plan = json.loads(_read(carry, package) or "{}")
    except ValueError:
        plan = {}
    safe_io.write_json(package, carry, {**(plan if isinstance(plan, dict) else {}),
                                        "seeded": {"from": f"{ghost.level_dir(k - 1)}/{ghost.INVARIANTS}", **changes}})
    return True


def level_model(package: Path, k: int) -> str:
    """Level k's model text: its own, or the original's when the level is the original model."""
    if (mapping(package, k) or {}).get("kind") == ghost.ORIGINAL:
        manifest = json.loads(_read(package / "inference.json", package) or "{}")
        return _read(package / str(manifest.get("concrete", {}).get("model", "")), package) or ""
    return _read(_level_files(package, k) / ghost.MODEL, package) or ""
