"""Path and filename conventions used by pre-sketch inference records."""

from __future__ import annotations

from pathlib import Path

from .lean import repository_root

ABSTRACTION_COMMANDS = ("lift", "events", "abstract", "transfer", "lower", "infer-components")
ABSTRACTED_COMMANDS = ("direct", "abstract", "infer-components")
DIRECT_COMMANDS = ("direct",)

_LOG_STEMS = {
    "events": ("critical-events", "critical-events-concern-judge"),
    "abstract": ("abstraction", "abstraction-judge", "abstraction-revision-judge", "abstraction-concern-judge"),
    "transfer": ("invariant-transfer", "invariant-transfer-revision-judge", "invariant-transfer-concern-judge"),
    "lift": ("first-order-lift", "first-order-lift-criterion", "first-order-lift-judge",
             "first-order-lift-concern-judge"),
    "lower": ("first-order-lower", "first-order-lower-concern-judge"),
    "direct": ("direct-inference", "direct-inference-ghost-judge", "direct-inference-revision-judge",
               "direct-inference-concern-judge"),
    "tlaps": ("tlaps-backport", "tlaps-backport-concern-judge"),
    "infer-components": ("component-inference", "component-inference-revision-judge",
                         "component-inference-concern-judge"),
}


def stems(command: str, mode: str = "simplify") -> tuple[str, ...]:
    """Find usage files for a recorded stage without instantiating a stage."""

    if command == "abstract" and mode == "decompose":
        return ("abstraction", "abstraction-revision-judge", "abstraction-concern-judge")
    if command in ("ghost-model", "ghost-migrate"):
        # One turn file per level and attempt (`stages.ghost`): the mode names them, `l<k>-a<n>`.
        base = f"{command}-{mode}"
        return (base, f"{base}-ghost-judge", f"{base}-concern-judge")
    if command == "chain":
        # One session (`stages.chain.ChainStage`): one turn file, and its judges' beside it, across every
        # entry. The first entry's row carries the whole session, so that a resumed one is not counted twice.
        # Runs before the stage had its own stem wrote direct's turn files (`direct-inference*`).
        return ("chain", "chain-ghost-judge", "chain-revision-judge", "chain-concern-judge",
                "direct-inference", "direct-inference-ghost-judge", "direct-inference-revision-judge",
                "direct-inference-concern-judge") if mode == "a1" else ()
    if command in ("chain-build", "chain-infer"):
        # Earlier runs' two stages.
        # One turn file per attempt (`stages.chain`, `<command>-a<n>`): the mode names it, `a<n>`; its
        # judges' files follow the stage's (`<stem>-<kind>-judge`).
        base = f"{command}-{mode}"
        return (base, f"{base}-ghost-judge", f"{base}-revision-judge", f"{base}-concern-judge")
    return _LOG_STEMS.get(command, ())


def turn_stems(commands: tuple[str, ...]) -> tuple[str, ...]:
    return tuple(dict.fromkeys(stem for command in commands for stem in stems(command)))


def archive_reference(name: str, filename: str = "SKILL.md", *, root: Path | None = None) -> Path:
    return (root or repository_root()) / "docs" / "archive" / "skills" / name / filename
