"""Critical actions, the executions an author names for them, and whether
the checks saw each critical action take place.

A critical action is covered when some step of it was observed as the abstract
action the map names for it, with the abstract state changed: in a random walk
(`transition_classes`) or in a replayed observation path
(`observation_path_steps`). A path is how an author covers an action the walks
do not reach; it is optional."""

from __future__ import annotations

import json
import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .lean import VeilRunnerError, nat_literal

_ACTION = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


#: The most paths in a file, and steps in a path.
MAX_PATHS = 64
MAX_STEPS = 256


@dataclass(frozen=True)
class PathStep:
    action: str
    #: Parameter values by name, and fields of the state the step leads to: JSON, as a trace shows them.
    args: tuple[tuple[str, Any], ...] = ()
    post: tuple[tuple[str, Any], ...] = ()


@dataclass(frozen=True)
class ObservationPath:
    name: str
    #: Fields of the initial state, by name.
    initial: tuple[tuple[str, Any], ...]
    steps: tuple[PathStep, ...]


@dataclass(frozen=True)
class CriticalAction:
    action: str
    reason: str


def load_critical_actions(source: Path) -> tuple[CriticalAction, ...]:
    try:
        data = json.loads(source.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise VeilRunnerError(f"cannot read critical actions {source}: {exc}") from exc
    if not isinstance(data, dict) or data.get("schema") != 1 or data.get("kind") != "critical-actions":
        raise VeilRunnerError(f"{source}: expected schema-1 critical-actions")
    raw_actions = data.get("actions")
    if not isinstance(raw_actions, list) or not raw_actions:
        raise VeilRunnerError(f"{source}: actions must be a non-empty list")
    actions: list[CriticalAction] = []
    seen: set[str] = set()
    for raw in raw_actions:
        if not isinstance(raw, dict):
            raise VeilRunnerError(f"{source}: each critical action must be an object")
        action, reason = raw.get("action"), raw.get("reason")
        if not isinstance(action, str) or not _ACTION.fullmatch(action) or action in seen:
            raise VeilRunnerError(f"{source}: each critical action needs a unique concrete name")
        if not isinstance(reason, str) or not reason.strip():
            raise VeilRunnerError(f"{source}: action {action!r} needs a reason")
        actions.append(CriticalAction(action, reason))
        seen.add(action)
    return tuple(actions)


def _values(source: Path, where: str, raw: object) -> tuple[tuple[str, Any], ...]:
    """A JSON object of values by name (absent: none)."""

    if raw is None:
        return ()
    if not isinstance(raw, dict) or any(not isinstance(key, str) or not key for key in raw):
        raise VeilRunnerError(f"{source}: {where} gives values by name")
    for value in raw.values():
        _json_term(value)
    return tuple(raw.items())


def load_observation_paths(source: Path) -> tuple[ObservationPath, ...]:
    try:
        data = json.loads(source.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise VeilRunnerError(f"cannot read observation paths {source}: {exc}") from exc
    if not isinstance(data, dict) or data.get("schema") != 2 or data.get("kind") != "observation-paths":
        raise VeilRunnerError(f"{source}: expected schema-2 observation-paths (steps with `action`, `args`, `post`)")
    raw_paths = data.get("paths")
    if not isinstance(raw_paths, list) or len(raw_paths) > MAX_PATHS:
        raise VeilRunnerError(f"{source}: paths must be a list of at most {MAX_PATHS}")
    paths: list[ObservationPath] = []
    seen: set[str] = set()
    for raw in raw_paths:
        if not isinstance(raw, dict):
            raise VeilRunnerError(f"{source}: each path must be an object")
        name = raw.get("name")
        if not isinstance(name, str) or not name.strip() or name in seen:
            raise VeilRunnerError(f"{source}: each path needs a unique non-empty name")
        if set(raw) - {"name", "initial", "steps"}:
            raise VeilRunnerError(f"{source}: path {name!r} has keys other than name, initial, steps")
        raw_steps = raw.get("steps")
        if not isinstance(raw_steps, list) or not raw_steps or len(raw_steps) > MAX_STEPS:
            raise VeilRunnerError(f"{source}: path {name!r} needs 1 to {MAX_STEPS} steps")
        steps: list[PathStep] = []
        for index, step in enumerate(raw_steps):
            where = f"path {name!r} step {index}"
            if not isinstance(step, dict) or set(step) - {"action", "args", "post"}:
                raise VeilRunnerError(f"{source}: {where} is an object with action, args, post")
            action = step.get("action")
            if not isinstance(action, str) or not _ACTION.fullmatch(action):
                raise VeilRunnerError(f"{source}: {where} needs a concrete action name")
            steps.append(PathStep(action, _values(source, f"{where} `args`", step.get("args")),
                                  _values(source, f"{where} `post`", step.get("post"))))
        paths.append(ObservationPath(name, _values(source, f"path {name!r} `initial`", raw.get("initial")),
                                     tuple(steps)))
        seen.add(name)
    return tuple(paths)


_ESCAPES = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\t": "\\t", "\r": "\\r"}


def _string(text: str) -> str:
    """``text`` as a Lean string literal, with only escapes Lean reads."""

    return '"' + "".join(_ESCAPES.get(c) or (f"\\x{ord(c):02x}" if ord(c) < 0x20 or ord(c) == 0x7f else c)
                         for c in text) + '"'


def _json_term(value: Any) -> str:
    """``value`` (parsed JSON) as a Lean `Json` term built from constructors
    and literals alone: nothing an agent's value says is elaborated."""

    if value is None:
        return "Lean.Json.null"
    if isinstance(value, bool):
        return f"(Lean.Json.bool {'true' if value else 'false'})"
    if isinstance(value, int):
        number = (f"Lean.JsonNumber.fromNat {nat_literal(value)}" if value >= 0
                  else f"Lean.JsonNumber.fromInt (Int.negSucc {nat_literal(-value - 1)})")
        return f"(Lean.Json.num ({number}))"
    if isinstance(value, str):
        return f"(Lean.Json.str {_string(value)})"
    if isinstance(value, list):
        return "(Lean.Json.arr #[" + ", ".join(_json_term(item) for item in value) + "])"
    if isinstance(value, dict) and all(isinstance(key, str) for key in value):
        return _object_term(tuple(value.items()))
    raise VeilRunnerError(f"a path value is JSON without fractions: {value!r}")


def _object_term(entries: tuple[tuple[str, Any], ...]) -> str:
    if not entries:
        return "Lean.Json.null"
    return "(Lean.Json.mkObj [" + ", ".join(
        f"({_string(key)}, {_json_term(value)})" for key, value in entries) + "])"


def lean_paths(paths: tuple[ObservationPath, ...]) -> str:
    """Render only validated names, literals and JSON constructors into a Lean term."""

    entries = []
    for path in paths:
        steps = ", ".join(
            f"Veil.ModelChecker.Refinement.PathStep.mk `{step.action} {_object_term(step.args)} "
            f"{_object_term(step.post)}" for step in path.steps)
        entries.append("Veil.ModelChecker.Refinement.ObservationPath.mk "
                       f"{_string(path.name)} {_object_term(path.initial)} [{steps}]")
    return "[" + ", ".join(entries) + "]"


def critical_coverage(critical: Iterable[str], outcomes: Iterable[Mapping[str, Any]]) -> dict[str, Any]:
    """Whether the runs with these ``outcomes`` (ledger summaries: a walk's
    `transition_classes`, a check's `observation_path_steps`, their
    `search_scope.namedTargets`) saw each of the ``critical`` actions take place.

    ``covered``: per action, the abstract action the map names for it, the walk
    steps observed as that action and the paths with such a step.
    ``uncovered``: per action, why: the map names no abstract action for it
    (``not_named``), or no step of it was observed as the one it names with the
    abstract state changed (``not_observed``; ``seen_as``: what its steps were
    observed as instead)."""

    targets: dict[str, str] = {}
    steps: dict[str, dict[str, int]] = {}
    in_paths: dict[str, dict[str, list[str]]] = {}
    for outcome in outcomes:
        scope = outcome.get("search_scope")
        named = scope.get("namedTargets") if isinstance(scope, Mapping) else None
        if isinstance(named, Mapping):
            targets.update({str(action): str(target) for action, target in named.items()})
        classes = outcome.get("transition_classes")
        if isinstance(classes, Mapping):
            for action, counts in classes.items():
                if isinstance(counts, Mapping):
                    seen = steps.setdefault(str(action), {})
                    for cls, count in counts.items():
                        seen[str(cls)] = seen.get(str(cls), 0) + (count if type(count) is int else 0)
        replayed = outcome.get("observation_path_steps")
        for path in replayed if isinstance(replayed, list) else []:
            if not isinstance(path, Mapping) or not isinstance(path.get("steps"), list):
                continue
            for step in path["steps"]:
                if isinstance(step, Mapping):
                    names = in_paths.setdefault(str(step.get("action")), {}).setdefault(str(step.get("class")), [])
                    if str(path.get("path")) not in names:
                        names.append(str(path.get("path")))
    covered: dict[str, Any] = {}
    uncovered: list[dict[str, Any]] = []
    for action in critical:
        target = targets.get(action)
        if target is None:
            uncovered.append({"action": action, "reason": "not_named"})
            continue
        walked = steps.get(action, {}).get(target, 0)
        paths = in_paths.get(action, {}).get(target, [])
        if walked or paths:
            covered[action] = {"abstract_action": target, "walk_steps": walked, "paths": paths}
            continue
        seen_as = {cls: count for cls, count in steps.get(action, {}).items() if count}
        for cls in in_paths.get(action, {}):
            seen_as.setdefault(cls, 0)
        uncovered.append({"action": action, "reason": "not_observed", "abstract_action": target, "seen_as": seen_as})
    return {"covered": covered, "uncovered": uncovered}
