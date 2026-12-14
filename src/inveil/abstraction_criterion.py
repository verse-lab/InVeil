"""The abstraction stage's check criterion: the instances and bounds of its
finite refinement checks.

The stage's judge states it once the abstract model, the refinement map and
the checks elaborate, before the author iterates on them: the instances and
bounds of the finite checks (`BOUND_MODES`: the verdict ``bfs``, the ``walk``
checks and the ``abstract_model`` check) it expects would convince it. The
checker records it in its ledger (kind `KIND`) as the judge's reference:
those checks run the author's own files, each record keeps what it ran, and
`evidence_summary` shows the runs beside it; nothing is refused for it. Its
entries' Lean text (`declarations`, `config_overrides`, `abstract_profile`)
is what the refinement probe runs. ``bmc``
and ``transfer`` checks have no finite instance and no entry.

A bfs or walk entry names an instance of the concrete model used for explicit
search, which is the finite counterpart when declared. When the verdict check
is a walk (a windowed model whose search within its window is too large), the
verdict entry is a walk entry (it gives ``minutes``). The abstract instance is
the image of it through the refinement map's ``sorts`` and ``theory_map``
(``#refinement_criterion``, ``VeilRefinement/Criterion.lean``), which the
author declares once in `refinement.map`. The abstract_model entry names an
abstract instance: that check runs the abstract model alone.

The validation profile, whose instance and depth are the benchmark's, sets
nothing of it.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass
from typing import Any

from .lean import nat_literal
from .terms import term_problems

KIND = "abstraction_criterion"
#: The check modes a criterion binds.
BOUND_MODES = ("bfs", "walk", "abstract_model")
#: The deepest verdict depth, the longest walk and the longest walk trace a criterion may name.
MAX_DEPTH = 1000
MAX_WALK_MINUTES = 600
MAX_STEPS = 100_000
_CHECK_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_-]*")
_IDENT = re.compile(r"[^\W\d][\w.']*")


class CriterionError(ValueError):
    """A criterion that cannot be recorded or run, with why."""


@dataclass(frozen=True)
class Entry:
    """One bound check: ``#refinement_criterion`` (bfs, walk) or
    ``#model_check`` (abstract_model) on ``instance`` and ``theory``
    (``{ }`` when None). bfs: ``depth`` (None: unbounded, the search must
    close); walk: ``minutes``, and ``max_steps`` (None: the Config's)."""

    check: str
    mode: str
    instance: str
    theory: str | None
    depth: int | None = None
    minutes: float | None = None
    max_steps: int | None = None

    def to_object(self) -> dict[str, Any]:
        found: dict[str, Any] = {"check": self.check, "mode": self.mode, "instance": self.instance,
                                 "theory": self.theory}
        if self.mode == "bfs":
            found["depth"] = self.depth
        elif self.mode == "walk":
            found["minutes"] = self.minutes
            if self.max_steps is not None:
                found["max_steps"] = self.max_steps
        return found

    @property
    def sha(self) -> str:
        """What a record of this check binds: a new criterion that keeps the
        entry leaves the check's records current."""

        return _digest(self.to_object())


@dataclass(frozen=True)
class AbstractionCriterion:
    verdict: Entry
    walks: tuple[Entry, ...]
    abstract_model: Entry

    @property
    def entries(self) -> tuple[Entry, ...]:
        return (self.verdict, *self.walks, self.abstract_model)

    def entry(self, check: str) -> Entry | None:
        return next((entry for entry in self.entries if entry.check == check), None)

    def to_object(self) -> dict[str, Any]:
        """The criterion as the judge writes it, without its reason."""

        def plain(entry: Entry, *, named: bool) -> dict[str, Any]:
            found = {k: v for k, v in entry.to_object().items() if k != "mode"}
            return found if named else {k: v for k, v in found.items() if k != "check"}

        return {"verdict": plain(self.verdict, named=True),
                "walks": {walk.check: plain(walk, named=False) for walk in self.walks},
                "abstract_model": plain(self.abstract_model, named=True)}

    @property
    def sha(self) -> str:
        return _digest(self.to_object())

    @classmethod
    def from_object(cls, data: object) -> AbstractionCriterion:
        if not isinstance(data, dict):
            raise CriterionError("a criterion is an object with verdict, walks and abstract_model")
        unknown = set(data) - {"verdict", "walks", "abstract_model", "reason"}
        if unknown:
            raise CriterionError(f"unknown keys: {', '.join(sorted(unknown))}")
        walks = data.get("walks", {})
        if not isinstance(walks, dict):
            raise CriterionError("walks maps each walk check's name to its entry")
        # The verdict entry is a walk's (it gives minutes) when the verdict check is a walk.
        verdict = data.get("verdict")
        verdict_mode = "walk" if isinstance(verdict, dict) and "minutes" in verdict else "bfs"
        criterion = cls(_entry("verdict", verdict_mode, verdict),
                        tuple(_entry(f"walks.{name}", "walk", value, name=name) for name, value in walks.items()),
                        _entry("abstract_model", "abstract_model", data.get("abstract_model")))
        names = [entry.check for entry in criterion.entries]
        if len(set(names)) != len(names):
            raise CriterionError("each check is named once")
        return criterion


def _digest(value: object) -> str:
    canonical = json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(canonical.encode()).hexdigest()


def _entry(label: str, mode: str, data: object, *, name: str | None = None) -> Entry:
    if not isinstance(data, dict):
        raise CriterionError(f"{label}: give an object")
    allowed = {"instance", "theory", *({"check"} if name is None else ()),
               *{"bfs": ("depth",), "walk": ("minutes", "max_steps"), "abstract_model": ()}[mode]}
    unknown = set(data) - allowed
    if unknown:
        raise CriterionError(f"{label}: unknown keys: {', '.join(sorted(unknown))}")
    check = data.get("check") if name is None else name
    if not isinstance(check, str) or not _CHECK_NAME.fullmatch(check):
        raise CriterionError(f"{label}: name the check, as refinement.checks does (letters, digits, - and _)")
    instance, theory = data.get("instance"), data.get("theory")
    if not isinstance(instance, str) or (theory is not None and not isinstance(theory, str)):
        raise CriterionError(f"{label}: instance (and theory, when given) must be Lean text")
    theory = theory.strip() if isinstance(theory, str) and theory.strip() else None
    entry = Entry(check, mode, instance.strip(), theory)
    if mode == "bfs":
        depth = data.get("depth")
        if depth is not None and (type(depth) is not int or not 1 <= depth <= MAX_DEPTH):
            raise CriterionError(f"{label}: depth must be null (the search must close) or an integer 1..{MAX_DEPTH}")
        return Entry(check, mode, entry.instance, theory, depth=depth)
    if mode == "walk":
        minutes, steps = data.get("minutes"), data.get("max_steps")
        if (isinstance(minutes, bool) or not isinstance(minutes, (int, float)) or not math.isfinite(minutes)
                or not 0 < minutes <= MAX_WALK_MINUTES):
            raise CriterionError(f"{label}: minutes must be a number of minutes, more than 0 and at most "
                                 f"{MAX_WALK_MINUTES}")
        if steps is not None and (type(steps) is not int or not 1 <= steps <= MAX_STEPS):
            raise CriterionError(f"{label}: max_steps must be an integer 1..{MAX_STEPS}")
        return Entry(check, mode, entry.instance, theory, minutes=float(minutes), max_steps=steps)
    return entry


def probed_entry(data: object) -> Entry:
    """A candidate entry to probe, named ``probe``: ``{mode, instance, theory,
    depth}`` (bfs), ``{…, minutes, max_steps}`` (walk; minutes default 1) or
    ``{mode, instance, theory}`` (abstract_model)."""

    if not isinstance(data, dict) or data.get("mode") not in BOUND_MODES:
        raise CriterionError(f"a probed entry names its mode: one of {', '.join(BOUND_MODES)}")
    given = {key: value for key, value in data.items() if key != "mode"}
    if data["mode"] == "walk" and given.get("minutes") is None:
        given["minutes"] = 1
    return _entry("probe", data["mode"], given, name="probe")


def problems(criterion: AbstractionCriterion) -> list[str]:
    """Why some entry's Lean text cannot go into its generated command
    (`terms.term_problems`)."""

    return [problem for entry in criterion.entries
            for name, text in ((f"{entry.check}: instance", entry.instance), (f"{entry.check}: theory", entry.theory))
            if text is not None for problem in term_problems(name, text)]


def declaration_name(check: str) -> str:
    """The refinement a bound bfs or walk check's generated text declares: one
    per check name, so that an auto session can bundle them all."""

    plain = check.replace("-", "_")
    return f"InVeilCriterion_{plain}" + (f"_{hashlib.sha256(check.encode()).hexdigest()[:8]}" if plain != check else "")


def entry_problems(entry: Entry) -> list[str]:
    """Why ``entry``'s Lean text cannot go into its generated command."""

    return [problem for name, text in (("instance", entry.instance), ("theory", entry.theory))
            if text is not None for problem in term_problems(name, text)]


def _checked(entry: Entry) -> None:
    found = entry_problems(entry)
    if found:
        raise CriterionError(f"{entry.check}: " + "; ".join(found))


def declarations(entry: Entry, *, concrete: str, abstract: str, refinement_map: str) -> str:
    """A bound bfs or walk check's declarations, generated from its entry
    alone: its concrete instance, the abstract instance ``refinement_map``
    derives from it, and the refinement between them (`declaration_name`)."""

    if entry.mode not in ("bfs", "walk"):
        raise ValueError(f"{entry.check} is a {entry.mode} entry; only bfs and walk declare a refinement")
    for label, name in (("concrete module", concrete), ("abstract module", abstract), ("refinement.map", refinement_map)):
        if not _IDENT.fullmatch(name):
            raise CriterionError(f"{label}: `{name[:48]}` is not a declaration name")
    _checked(entry)
    return ("import VeilRefinement.Criterion\n\n"
            f"#refinement_criterion {declaration_name(entry.check)} : {concrete} => {abstract} "
            f"{entry.instance} {entry.theory or '{ }'} using {refinement_map}\n")


#: `Config.stallSteps`'s default (VeilRefinement/Checker.lean): a probed walk entry keeps it, whatever the verdict's Config says.
DEFAULT_STALL_STEPS = 1048576


def config_overrides(entry: Entry) -> list[str]:
    """The Config fields a bound bfs or walk check sets over the author's
    Config: its depth or trace length, and no action limits. The author's
    Config keeps the action map."""

    if entry.mode == "bfs":
        return ["mode := .bfs", f"maxDepth := {nat_literal(entry.depth or 0)}", "actionLimits := []"]
    if entry.mode == "walk":
        # No depth bound under the walk's steps, and no early stop on stalling: the criterion's walks.
        return ["mode := .simulate", "actionLimits := []", f"numTraces := {nat_literal(0)}",
                f"maxDepth := {nat_literal(0)}", f"stallSteps := {nat_literal(DEFAULT_STALL_STEPS)}",
                *([f"maxSteps := {nat_literal(entry.max_steps)}"] if entry.max_steps is not None else [])]
    raise ValueError(f"{entry.check} is a {entry.mode} entry; only bfs and walk run a Config")


def abstract_profile(entry: Entry) -> str:
    """The abstract_model check's profile, generated from its entry alone: the
    abstract model's exhaustive search on the entry's instance."""

    if entry.mode != "abstract_model":
        raise ValueError(f"{entry.check} is a {entry.mode} entry, not abstract_model")
    _checked(entry)
    return f"set_option veil.violationIsError false in\n#model_check {entry.instance} {entry.theory or '{ }'}\n"
