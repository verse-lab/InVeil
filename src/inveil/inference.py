"""Artifact contract and orchestration for abstraction-based invariant inference.

The pipeline infers an inductive invariant for a concrete Veil model by way of
a coarser one:

1. **events** — decide which concrete actions the abstraction may not hide;
2. **abstract** — write a smaller model that keeps the property of interest;
   its refinement checks (a forward simulation from concrete to abstract on
   finite instances) are evidence for its judge;
3. **infer** — find an inductive invariant of the abstract model;
4. **transfer** — push it through the projection and close the induction on the
   concrete model.

The verdict check enumerates a finite instantiation: fast, returns a shortest
counterexample trace, and is how the simulation is debugged — but it speaks only
for that instantiation. The result the pipeline sets out to produce, the
concrete inductive invariant, does not rest on it: its induction is checked on
the concrete model itself.

The intermediate state lives in ``inference.json`` beside the Lean sources, so
each stage can run, be reviewed, and be re-run independently.

What the refinement buys, and what it does not: if the simulation holds and
``InvA`` is inductive on the abstract model, then ``InvA ∘ project`` is *true of
every reachable concrete state*.  It need not be *inductive* on the concrete
model, because the projection is generally not injective — several concrete
states share an abstract image, and the concrete model can step between them in
ways the abstract model never sees.  Stage 4 exists precisely to supply the
representation invariants that close that gap.
"""

from __future__ import annotations

import dataclasses
import json
import os
import re
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import safe_io
from .abstraction_criterion import (
    Entry,
    abstract_profile,
    declarations,
)
from .inductive import (
    DEFAULT_SMT_RLIMIT,
    DEFAULT_SMT_SECONDS,
    InvariantCheckResult,
    Selection,
    Sources,
    run_invariant_check,
    wall_ceiling,
)
from .ladder import with_ladder
from .layers import LAYERS, agent_model, is_sketch, sketch_sections, validate_layer
from .lean import VeilRunnerError
from .lean_policy import agent_source, strip_comments
from .manifest import ManifestError, mapping, relative_file
from .observation_paths import load_observation_paths
from .problem import load as load_problem
from .problem import overlay as overlay_problem
from .problem import resolve as resolve_problem
from .refinement_budget import (
    LEAN_RUN_SECONDS,
    WALK_CEILING_MINUTES,
    Deadline,
    auto_steps,
    coverage_stall_ms,
    walk_minutes,
    walk_seconds,
)
from .simulation import (
    EXECUTION_MODES,
    RefinementCheckResult,
    run_bmc_check,
    run_refinement_check,
    run_refinement_replay,
    run_transfer_check,
)
from .tlaps import UpstreamSpec, parse_upstream
from .validation import ValidationResult, run_model_replay, run_model_safety, run_protocol_validation
from .vc_options import selection_off


@dataclass(frozen=True)
class FiniteModel:
    """The problem's executable counterpart of the concrete model."""

    model: Path
    profile: Path
    #: How the counterpart provides the concrete model's vocabulary
    #: (`inveil.port_map`): the refinement map is written against the
    #: concrete model and read through it on the counterpart. None: the
    #: counterpart declares every symbol the map reads as the concrete model does.
    port_map: Path | None = None


@dataclass(frozen=True)
class ModelLayer:
    """One side of the abstraction: a Veil model plus its candidate invariants."""

    layer: str
    module: str
    model: Path
    invariants: Path | None
    proofs: tuple[Path, ...] = ()
    #: The problem's executable setup (``concrete.setup``): what the
    #: validation profile's search needs besides the model. Only an operator's
    #: `validate_protocol` reads it, to check the model against its source; no
    #: check an agent runs or is judged by does, and no agent turn can read it.
    setup: Path | None = None
    #: The agent's own executable setup (``concrete.exec_setup``): candidate
    #: lists for the picks Veil cannot enumerate and `Decidable` instances
    #: (`lean_policy.agent_setup`). Every execution of the concrete model a
    #: tool runs has it spliced at the model's check marker
    #: (`simulation.bundle_sources`). None: the model executes as it stands.
    exec_setup: Path | None = None
    finite: FiniteModel | None = None
    #: The layer's lemma library (``lemmas``, `inveil.lemma_library`): (kind, file), model lemmas first.
    lemmas: tuple[tuple[str, Path], ...] = ()
    #: The refinement chain's shared module (step 0's enums, `chain_step0`), which the chain's
    #: versions import: named by the chain's store, which no agent can write, never by the manifest.
    #: Set for a chain layer whose model is a version in the store.
    shared: str | None = None
    #: The same chain's module of Lean declarations before the original `veil module`.
    prelude: str | None = None
    #: The original model when a chain version imports its module-local types.
    original_module: str | None = None
    #: Where Lean finds the support modules' builds (the store's build directory), for every Lean run on
    #: the layer's model (`module_env`).
    module_dirs: tuple[Path, ...] = ()

    def module_env(self) -> dict[str, str] | None:
        """The environment under which a Lean run of this layer's model resolves its imports of
        `module_dirs` (`lean.module_path_env`); None when it has none."""

        from .lean import module_path_env

        return module_path_env(*self.module_dirs) if self.module_dirs else None

    def external_modules(self) -> tuple[Path, ...]:
        """The builds (oleans) of what the model imports from outside the project,
        for a cached build of the model (`module_cache.compile_cached`'s ``external_modules``)."""

        return tuple(folder / f"{name}.olean" for folder in self.module_dirs
                     for name in (self.prelude, self.shared, self.original_module) if name is not None)

    def lemma_texts(self) -> tuple[str, str]:
        """The model lemmas and the clause lemmas, as the full check splices them."""

        from .lemma_library import CLAUSE, MODEL, LemmaModule, splice_text

        modules = [LemmaModule(path.stem, kind, str(path), path.read_text(encoding="utf-8"))
                   for kind, path in self.lemmas]
        return (splice_text(m for m in modules if m.kind == MODEL),
                splice_text(m for m in modules if m.kind == CLAUSE))

    def invariant_text(self) -> str:
        """The clauses to splice, or the empty string before any are proposed.

        A declared-but-absent file is the normal state of a fresh package, and
        means exactly what an empty one means: this layer has proposed nothing
        yet.  Absence is the spelling to prefer — a placeholder file satisfies
        a later stage's ``requires`` gate without any stage having run.
        """

        if self.invariants is None or not self.invariants.is_file():
            return ""
        return self.invariants.read_text(encoding="utf-8")


@dataclass(frozen=True)
class RefinementGoal:
    """The fixed abstract system and map of a benchmark theorem."""

    name: str
    abstract_module: str
    abstract_model: Path
    map: Path


@dataclass(frozen=True)
class ValidationSpec:
    """A finite safety profile establishing that the protocol is correct.

    A benchmark is only meaningful if the property it asks for is true; without
    this, a broken protocol and a hard one are indistinguishable, since both
    report ``not_inductive``.
    """

    profile: Path
    temporal_profile: Path | None = None
    temporal_model: Path | None = None
    refinement_execution: str | None = None
    theorem_goal_setup: Path | None = None


#: What a declared check runs: the exhaustive finite search (``bfs``, the
#: refinement verdict), random walks, symbolic BMC, property transfer, or the
#: abstract model checked on its own.
CHECK_MODES = ("bfs", "walk", "bmc", "transfer", "abstract_model")
EXPLICIT_MODES = ("bfs", "walk")
_CHECK_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_-]*")


@dataclass(frozen=True)
class CheckSpec:
    """One check of the refinement, declared under ``refinement.checks``.

    ``refinement.source`` holds only what every check shares (the state map,
    the action map, the Config); each check's own file holds what is particular
    to it (the instance, the `refinement` or `symbolic_refinement` declaration,
    a `#model_check` profile).  Splitting them is what lets a check's evidence
    stay current when another check is added or changed.
    """

    name: str
    mode: str
    #: The check's own file.
    source: Path
    #: The ``refinement`` declaration (bfs, walk) or ``symbolic_refinement``
    #: declaration (bmc, transfer) in ``source``; None for abstract_model.
    declaration: str | None = None
    #: bfs, walk: the Config to check with.
    config: str | None = None
    #: Defaults for a run that names none: walk minutes, BMC depth, transfer
    #: classify depth.
    minutes: float | None = None
    depth: int | None = None
    classify_depth: int | None = None

    def to_object(self, root: Path) -> dict[str, Any]:
        """The manifest entry, as it would be written in ``inference.json``."""

        entry: dict[str, Any] = {"mode": self.mode}
        entry["source"] = str(self.source.relative_to(root))
        for key in ("declaration", "config", "minutes", "depth", "classify_depth"):
            value = getattr(self, key)
            if value is not None:
                entry[key] = value
        return entry


_SCOPE = re.compile(r"^[ \t]*(namespace|section|end|refinement_relation)\b[ \t]*([^\W\d][\w'.]*)?", re.MULTILINE)


def _relations(text: str) -> set[str]:
    """The `refinement_relation`s of ``text`` (comments stripped), each under the
    name it is written with and the name Lean registers: that one, inside the
    namespaces open where it is declared."""

    names: set[str] = set()
    scopes: list[tuple[str, str]] = []
    for word, name in _SCOPE.findall(text):
        if word in ("namespace", "section"):
            scopes.append((word, name))
        elif word == "end":
            if scopes and scopes[-1][1] == name:
                scopes.pop()
        elif name:
            names.update((name, ".".join([*(n for kind, n in scopes if kind == "namespace"), name])))
    return names


@dataclass(frozen=True)
class RefinementSpec:
    #: What every check shares: the state map, the action map, the Config.
    source: Path
    #: Every check declared under ``refinement.checks``.
    checks: tuple[CheckSpec, ...]
    #: The check whose result is the refinement verdict: the abstraction judge's evidence, no gate.
    #: A bfs check; or, as a fallback for a windowed model whose search within its window is too
    #: large, a walk check: its evidence is then sampled walks (`verdict_is_sampled`).
    verdict: str = "bfs"
    #: The `refinement_map` or `refinement_relation` in ``source`` whose ``sorts`` and ``theory_map``
    #: derive a bound bfs or walk check's abstract instance (``#refinement_criterion``).
    map: str | None = None

    @property
    def relational(self) -> bool:
        """Whether the shared source declares the selected relation."""
        if not self.source.is_file():
            return False
        declared = _relations(strip_comments(self.source.read_text(encoding="utf-8")))
        return bool(declared) if self.map is None else self.map in declared

    def check(self, name: str) -> CheckSpec:
        for check in self.checks:
            if check.name == name:
                return check
        known = ", ".join(c.name for c in self.checks) or "none"
        raise ManifestError(f"refinement.checks declares no check {name!r} (declared: {known})")

    def first(self, mode: str) -> CheckSpec | None:
        """The verdict check for bfs (None when the verdict is a walk); otherwise the
        first declared check of ``mode``."""

        if mode == "bfs":
            verdict = self.check(self.verdict)
            return verdict if verdict.mode == "bfs" else None
        return next((c for c in self.checks if c.mode == mode), None)

    @property
    def verdict_is_sampled(self) -> bool:
        """Whether the verdict check is a walk: sampled evidence, no exhaustive search."""
        return self.check(self.verdict).mode == "walk"


@dataclass(frozen=True)
class InferenceManifest:
    root: Path
    concrete: ModelLayer
    #: The coarser model and the projection onto it.  Both are absent from a
    #: fresh benchmark package: the abstract stage (stage 2) creates them.  Keeping them optional is
    #: what lets the baseline arm run against a package the abstraction arm has
    #: not touched, so neither pipeline has to wait for the other.
    abstract: ModelLayer | None = None
    refinement: RefinementSpec | None = None
    critical_actions: Path | None = None
    observation_paths: Path | None = None
    #: Clauses proposed directly against the concrete model, with no
    #: abstraction, by the baseline pipeline.  Optional.
    baseline: ModelLayer | None = None
    #: Evidence that the concrete model's safety property actually holds.
    #: Required of a benchmark protocol; optional elsewhere.
    validation: ValidationSpec | None = None
    #: The TLAPS-Bench module task the concrete model was translated from,
    #: for the optional TLAPS back-translation (`tlaps`). Optional.
    upstream: UpstreamSpec | None = None

    #: Scratch models: never inputs to a protocol verdict.
    sketches: dict[str, ModelLayer] = field(default_factory=dict)
    #: Names of symbolic temporal goals on this package's concrete model.
    temporal_goals: tuple[str, ...] = ()
    theorem_goals: tuple[str, ...] = ()
    refinement_goal: RefinementGoal | None = None
    #: Candidate with auxiliary state for the direct or sketch route.
    ghost_entry: object = None

    def model_for_check(self, mode: str) -> ModelLayer:
        """Select the model whose transitions a check uses."""
        if mode == "abstract_model":
            return self.layer("abstract")
        finite = self.concrete.finite
        if mode in EXPLICIT_MODES and finite is not None:
            return ModelLayer("concrete", self.concrete.module, finite.model, invariants=None)
        return self.concrete

    def check_model_name(self, mode: str) -> str:
        return str(self.model_for_check(mode).model.relative_to(self.root))

    def validation_target(self, *, temporal: bool = False) -> tuple[Path, Path, Path | None]:
        """The model the package's validation searches, its profile and its executable setup:
        the finite counterpart with its own profile when declared (it runs as it stands), the
        concrete model with the validation profile and the problem's setup otherwise.
        The temporal profile may use a separate executable model."""

        validation = self.validation if temporal else None
        temporal_profile = validation.temporal_profile if validation else None
        if validation and validation.temporal_model is not None:
            assert temporal_profile is not None
            return validation.temporal_model, temporal_profile, None
        finite = self.concrete.finite
        if finite is not None:
            return finite.model, temporal_profile or finite.profile, None
        return self.concrete.model, temporal_profile or self.require_validation().profile, self.concrete.setup

    def require_validation(self) -> ValidationSpec:
        if self.validation is None:
            raise ManifestError(
                "this package declares no validation profile; a benchmark protocol "
                "must carry one, so that a false property cannot be mistaken for a "
                "hard one"
            )
        return self.validation

    def layer(self, name: str) -> ModelLayer:
        validate_layer(name)
        if is_sketch(name):
            if name[7:] not in self.sketches:
                raise ManifestError(f"inference.json declares no {name} layer")
            return self.sketches[name[7:]]
        if name == "baseline":
            if self.baseline is None:
                raise ManifestError(
                    "this package declares no baseline invariant file; add a 'baseline' entry to inference.json"
                )
            return self.baseline
        if name == "concrete":
            return self.concrete
        if name == "ghost":
            return self.ghost_layer()
        if self.abstract is None:
            raise ManifestError(
                "this package declares no abstract model"
            )
        return self.abstract

    def ghost_layer(self, *, require_files: bool = True) -> ModelLayer:
        """Validate the candidate when a caller selects it."""
        if self.ghost_entry is None:
            raise ManifestError("inference.json declares no ghost layer")
        target = _layer(self.root, self.ghost_entry, "ghost")
        required = [target.model, *target.proofs, *(path for _, path in target.lemmas)]
        if self.concrete.model in (*required, target.invariants):
            raise ManifestError("the ghost layer must use files separate from the concrete model")
        if require_files:
            missing = [str(path) for path in required if not path.is_file()]
            if missing:
                raise ManifestError("ghost layer references missing files: " + ", ".join(missing))
        return target

    def require_refinement(self) -> RefinementSpec:
        if self.refinement is None:
            raise ManifestError(
                "this package declares no refinement"
            )
        return self.refinement


def _optional_name(raw: dict[str, Any], key: str, label: str) -> str | None:
    value = raw.get(key)
    if value is not None and (not isinstance(value, str) or not value.strip()):
        raise ManifestError(f"{label}.{key} must be a non-empty string when present")
    return value.strip() if value is not None else None


def _refinement(root: Path, raw: dict[str, Any]) -> RefinementSpec:
    source = relative_file(root, raw.get("source"), "refinement.source")
    assert source is not None
    for key in ("name", "config", "symbolic"):
        if key in raw:
            raise ManifestError(
                f"refinement.{key} is not supported: declare each check under refinement.checks, "
                "with its own declaration and config"
            )
    entries = mapping(raw.get("checks"), "refinement.checks")
    checks = tuple(_check(root, name, entry) for name, entry in entries.items())
    if not checks:
        raise ManifestError("refinement.checks must declare at least one check")
    if len({c.name for c in checks}) != len(checks):
        raise ManifestError("refinement.checks declares a check name twice")
    verdict = _optional_name(raw, "verdict", "refinement")
    if verdict is None:
        bfs = [c.name for c in checks if c.mode == "bfs"]
        if not bfs:
            raise ManifestError("refinement.checks needs a bfs check: its result is the refinement verdict "
                                "(or name a walk check in refinement.verdict, when even a search within the "
                                "window is too large)")
        if "bfs" not in bfs and len(bfs) > 1:
            raise ManifestError("several bfs checks: name the verdict in refinement.verdict")
        verdict = "bfs" if "bfs" in bfs else bfs[0]
    spec = RefinementSpec(source=source, checks=checks, verdict=verdict, map=_optional_name(raw, "map", "refinement"))
    target = spec.check(verdict)
    if target.mode not in EXPLICIT_MODES:
        raise ManifestError(f"refinement.verdict must name a bfs check (or a walk check, when even a search "
                            f"within the window is too large); {verdict!r} is {target.mode}")
    return spec


def _check(root: Path, name: object, value: object) -> CheckSpec:
    if not isinstance(name, str) or not _CHECK_NAME.fullmatch(name):
        raise ManifestError(f"refinement.checks: {name!r} is not a valid check name (letters, digits, - and _)")
    label = f"refinement.checks.{name}"
    raw = mapping(value, label)
    unknown = set(raw) - {"mode", "source", "declaration", "config", "minutes", "depth", "classify_depth"}
    if unknown:
        raise ManifestError(f"{label} has unknown keys: {', '.join(sorted(unknown))}")
    mode = raw.get("mode")
    if mode not in CHECK_MODES:
        raise ManifestError(f"{label}.mode must be one of {', '.join(CHECK_MODES)}")
    source = relative_file(root, raw.get("source"), label + ".source")
    declaration = _optional_name(raw, "declaration", label)
    if mode == "abstract_model":
        if declaration is not None:
            raise ManifestError(f"{label}: an abstract_model check has no declaration; its source is the profile")
    elif declaration is None:
        kind = "refinement" if mode in ("bfs", "walk") else "symbolic_refinement"
        raise ManifestError(f"{label}.declaration must name the `{kind}` declaration in its source")
    allowed = {"bfs": {"config"}, "walk": {"config", "minutes"}, "bmc": {"depth"},
               "transfer": {"classify_depth"}, "abstract_model": set()}[mode]
    for key in ("config", "minutes", "depth", "classify_depth"):
        if raw.get(key) is not None and key not in allowed:
            raise ManifestError(f"{label}.{key} does not apply to a {mode} check")
    minutes = raw.get("minutes")
    if minutes is not None and (isinstance(minutes, bool) or not isinstance(minutes, (int, float)) or minutes <= 0):
        raise ManifestError(f"{label}.minutes must be a positive number")
    for key in ("depth", "classify_depth"):
        number = raw.get(key)
        if number is not None and (isinstance(number, bool) or not isinstance(number, int) or number < 0):
            raise ManifestError(f"{label}.{key} must be a non-negative integer")
    return CheckSpec(
        name=name, mode=mode, source=source, declaration=declaration,
        config=_optional_name(raw, "config", label),
        minutes=float(minutes) if minutes is not None else None,
        depth=raw.get("depth"), classify_depth=raw.get("classify_depth"),
    )


def check_parts(manifest: InferenceManifest, check: CheckSpec, *, generated: Path | None = None,
                recorded: bool = False) -> list[Path]:
    """The Lean sources a check bundles, in order: ``generated`` (a
    candidate criterion entry's text, `bound_source`, which the refinement
    probe runs) in place of the check's own file.

    The candidate invariants are never among them: a check of the models must
    not depend on unproven clauses. The agent's executable setup is not a
    part of its own: it runs inside the concrete model (`bundle_setup`).
    For execution, ``recorded`` selects the checker's copy of the problem model.
    """

    own = generated or check.source
    abstract = manifest.layer("abstract").model
    if check.mode == "abstract_model":
        return [abstract, own]
    model = check_model_source(manifest, check.mode) if recorded else manifest.model_for_check(check.mode).model
    parts = [model, abstract, manifest.require_refinement().source]
    if own not in parts:
        parts.append(own)
    return parts


def finite_for(manifest: InferenceManifest, mode: str) -> FiniteModel | None:
    """The finite counterpart a ``mode`` check runs on, if it runs on one."""

    finite = manifest.concrete.finite
    return finite if finite is not None and manifest.model_for_check(mode).model == finite.model else None


def ported(manifest: InferenceManifest, mode: str) -> Path | None:
    """The port map of the finite counterpart a ``mode`` check runs on, when it has one."""

    finite = finite_for(manifest, mode)
    return finite.port_map if finite is not None else None


def check_model_source(manifest: InferenceManifest, mode: str) -> Path:
    """The concrete source a ``mode`` check compiles: the checker's copy of
    the problem model, or, for a finite counterpart, `write_ported`'s text,
    below `GENERATED_DIR`."""

    finite = finite_for(manifest, mode)
    if finite is None:
        return resolve_problem(manifest.root, manifest.model_for_check(mode).model)
    directory = manifest.root / GENERATED_DIR
    directory.mkdir(exist_ok=True)
    return write_ported(manifest, directory / f"{finite.model.stem}.ported.lean")


def write_ported(manifest: InferenceManifest, path: Path) -> Path:
    """Write the finite counterpart, with its port map read in the concrete
    model's vocabulary when it has one, and its executable model built where
    its own `open`s hold (`port_map.ported_text`), all as recorded
    (`inveil.problem`), to ``path``."""

    finite = manifest.concrete.finite
    if finite is None:
        raise ManifestError("concrete.finite is not declared")
    from . import problem as problem_record
    from .port_map import ported_text

    rel = lambda p: str(p.relative_to(manifest.root))  # noqa: E731
    read = lambda p: problem_record.read_bytes(manifest.root, p).decode("utf-8")  # noqa: E731
    port_map = finite.port_map
    text = ported_text(module=manifest.concrete.module, finite=read(finite.model), finite_name=rel(finite.model),
                       port_map=read(port_map) if port_map is not None else None,
                       port_map_name=rel(port_map) if port_map is not None else "",
                       concrete=read(manifest.concrete.model) if port_map is not None else "")
    path.write_text(text, encoding="utf-8")
    return path


def bundle_setup(manifest: InferenceManifest, check: CheckSpec) -> Path | None:
    """The agent's executable setup (``concrete.exec_setup``), which a bundle
    that elaborates the concrete model runs inside it
    (`simulation.bundle_sources`); None when the package declares none, or
    ``check`` reads the finite counterpart or the abstract model alone. Never
    the problem's (``concrete.setup``)."""

    return manifest.model_for_check(check.mode).exec_setup


def agent_parts(manifest: InferenceManifest, check: CheckSpec, *, bound: bool = False) -> list[tuple[Path, str]]:
    """The agent-written parts of :func:`check_parts`, each with its kind for
    `lean_policy.agent_source`: every part but the concrete model, which is
    the problem's input, not the agent's. With ``bound``, the check's own text
    is a criterion entry's generated text (`bound_source`), not the agent's:
    only the models and the shared refinement source."""

    setup = bundle_setup(manifest, check)
    own = [] if setup is None else [(setup, "setup")]
    if bound:
        if check.mode == "abstract_model":
            return [(manifest.layer("abstract").model, "model")]
        return [*own, (manifest.layer("abstract").model, "model"), (manifest.require_refinement().source, "refinement")]
    parts = check_parts(manifest, check)
    if check.mode == "abstract_model":
        return [(parts[0], "model"), (parts[1], "profile")]
    return [*own, (parts[1], "model"), *((part, "refinement") for part in parts[2:])]


def refuse_agent_sources(sources: list[tuple[Path, str]]) -> None:
    """Fail closed, before any Lean process runs, when an agent-written
    source holds what `lean_policy` refuses for its kind: an `axiom`, a
    `sorry`, code run at elaboration time (an `#eval` could read the staged
    file and forge the checker's fenced report), a `trusted` clause, an
    import outside Veil and VeilRefinement."""

    problems: list[str] = []
    for path, kind in dict.fromkeys(sources):
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as exc:
            raise VeilRunnerError(f"cannot read {path.name}: {exc}") from exc
        problems += agent_source(text, path.name, kind)
    if problems:
        raise VeilRunnerError(f"refused to compile (lean_policy, {len(problems)} problem(s)): " + "; ".join(problems))


def refuse_layer_model(manifest: InferenceManifest, layer: str) -> None:
    """Apply the policy for ``layer``'s model. Chain versions and the ghost model may keep the
    original model's trusted clauses verbatim."""

    if not agent_model(layer):
        return
    target = manifest.layer(layer)
    model = target.model
    chain_store = manifest.root / CHAIN_STORE
    if layer == CHAIN_LAYER and model.is_relative_to(chain_store):
        from .chain import version_audited
        from .chain_tools import policy_problems, version0_text

        try:
            text = model.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as exc:
            raise VeilRunnerError(f"cannot read {model.name}: {exc}") from exc
        if problems := policy_problems(text, model.name, target.shared,
                                       version0_text(chain_store), prelude=target.prelude,
                                       original_module=target.original_module,
                                       audit_gaps=version_audited(model, text)):
            raise VeilRunnerError(f"refused to compile (lean_policy, {len(problems)} problem(s)): "
                                  + "; ".join(problems))
        return
    if layer != "ghost":
        refuse_agent_sources([(model, "model")])
        return
    from . import ghost_protocol

    try:
        text = model.read_text(encoding="utf-8")
        original = manifest.concrete.model.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as exc:
        raise VeilRunnerError(f"cannot read {model.name}: {exc}") from exc
    if problems := ghost_protocol.model_problems(original, text, model.name):
        raise VeilRunnerError(f"refused to compile (lean_policy, {len(problems)} problem(s)): " + "; ".join(problems))


def check_dependencies(manifest: InferenceManifest, check: CheckSpec) -> dict[str, Path]:
    """Every package file whose content can change the check's result, by
    package-relative name, the check's own file among them.  ``inference.json``
    is not among them: hash :func:`check_manifest_view` of it instead, so that
    declaring another check does not touch this one's evidence."""

    files = list(check_parts(manifest, check))
    setup = bundle_setup(manifest, check)
    if setup is not None:
        files.append(setup)
    port_map = ported(manifest, check.mode)
    if port_map is not None:
        # The port map, and the concrete model whose signatures it is checked against.
        files += [port_map, manifest.concrete.model]
    if check.mode in ("bfs", "walk"):
        files += [p for p in (manifest.critical_actions, manifest.observation_paths) if p is not None]
    return {str(p.relative_to(manifest.root)): p for p in files}


def check_manifest_view(manifest: InferenceManifest, check: CheckSpec) -> dict[str, Any]:
    """The part of ``inference.json`` that determines what ``check`` runs, as a
    canonical object: the two models, the shared refinement source, the check
    itself, and the observation files a finite search reads."""

    rel = lambda p: str(p.relative_to(manifest.root))  # noqa: E731
    abstract = manifest.layer("abstract")
    entry = check.to_object(manifest.root)
    view: dict[str, Any] = {
        "abstract": {"module": abstract.module, "model": rel(abstract.model)},
        "check": {"name": check.name, **entry},
    }
    if check.mode != "abstract_model":
        concrete = manifest.model_for_check(check.mode)
        view["concrete"] = {"module": concrete.module, "model": rel(concrete.model)}
        port_map = ported(manifest, check.mode)
        if port_map is not None:
            view["concrete"]["port_map"] = rel(port_map)
        if concrete.exec_setup is not None:
            view["concrete"]["exec_setup"] = rel(concrete.exec_setup)
        view["refinement"] = {"source": rel(manifest.require_refinement().source)}
    if check.mode in ("bfs", "walk"):
        for key in ("critical_actions", "observation_paths"):
            path = getattr(manifest, key)
            view[key] = rel(path) if path is not None else None
    return view


def _layer(root: Path, value: object, layer: str) -> ModelLayer:
    data = mapping(value, layer)
    module = data.get("module")
    if not isinstance(module, str) or not module.strip():
        raise ManifestError(f"{layer}.module must be a non-empty string")
    model = relative_file(root, data.get("model"), f"{layer}.model")
    assert model is not None
    for key in ("setup", "exec_setup"):
        if layer != "concrete" and data.get(key) is not None:
            raise ManifestError(f"{layer}.{key}: only the concrete model has an executable setup")
    finite = None
    if data.get("finite") is not None:
        if layer != "concrete":
            raise ManifestError(f"{layer}.finite: only the concrete model can declare a finite counterpart")
        entry = mapping(data["finite"], "concrete.finite")
        if set(entry) - {"model", "profile", "port_map"}:
            raise ManifestError("concrete.finite accepts only model, profile and port_map")
        finite = FiniteModel(
            model=relative_file(root, entry.get("model"), "concrete.finite.model"),
            profile=relative_file(root, entry.get("profile"), "concrete.finite.profile"),
            port_map=relative_file(root, entry.get("port_map"), "concrete.finite.port_map", required=False),
        )
    if is_sketch(layer) and (set(data) - {"module", "model", "invariants", "proofs", "lemmas"}
                             or not data.get("invariants")):
        raise ManifestError(f"{layer}: a sketch has module, model, invariants, proofs and lemmas only: no setup or "
                            "finite counterpart")
    modules = _chain_imports(root, model) if layer == CHAIN_LAYER else {}
    return ModelLayer(
        layer=layer,
        module=module.strip(),
        model=model,
        invariants=relative_file(root, data.get("invariants"), f"{layer}.invariants", required=False),
        proofs=_proof_files(root, data, layer),
        lemmas=_lemma_files(root, data, layer),
        setup=relative_file(root, data.get("setup"), f"{layer}.setup", required=False),
        exec_setup=relative_file(root, data.get("exec_setup"), f"{layer}.exec_setup", required=False),
        finite=finite,
        shared=modules.get("shared"),
        prelude=modules.get("prelude"),
        original_module=modules.get("original_module"),
        module_dirs=(root / CHAIN_STORE / "build",) if modules else (),
    )


#: The refinement chain's layer (`pipeline.chain.register_head`) and its store (`chain_tools.STORE`).
CHAIN_LAYER = "sketch:chain"
CHAIN_STORE = Path("chain") / "store"


def chain_imports(state: object) -> dict[str, str]:
    """Names of the chain's driver-owned support modules, as recorded in its store."""
    if not isinstance(state, dict):
        return {}
    return {key: name for key in ("prelude", "shared", "original_module") if isinstance(name := state.get(key), str)
            and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name)}


def _chain_imports(root: Path, model: Path) -> dict[str, str]:
    """Support modules the store records for a version registered as a chain layer."""

    store = root / CHAIN_STORE
    try:
        if not model.resolve().is_relative_to(store.resolve()):
            return {}
        return chain_imports(json.loads(safe_io.read_text(store, store / "state.json")))
    except (OSError, UnicodeError, ValueError):
        return {}


def _proof_files(root: Path, data: dict, layer: str) -> tuple[Path, ...]:
    values = data.get('proofs', [])
    if not isinstance(values, list) or not all(isinstance(v, str) for v in values):
        raise ManifestError(f'{layer}.proofs must be an array of relative file paths')
    paths = tuple(relative_file(root, v, f'{layer}.proofs') for v in values)
    if any(p.suffix != '.lean' for p in paths):
        raise ManifestError(f'{layer}.proofs must contain Lean files')
    return paths


def _lemma_files(root: Path, data: dict, layer: str) -> tuple[tuple[str, Path], ...]:
    from .lemma_library import manifest_files

    try:
        files = manifest_files(data)
    except ValueError as exc:
        raise ManifestError(f"{layer}.{exc}") from exc
    found = []
    for kind, value in files:
        path = relative_file(root, value, f"{layer}.lemmas.{kind}")
        assert path is not None
        found.append((kind, path))
    return tuple(found)


def _baseline_layer(root: Path, value: object, concrete_model: Path) -> ModelLayer | None:
    """The baseline layer reuses the concrete model, with its own clause file."""

    if value is None:
        return None
    data = mapping(value, "baseline")
    invariants = relative_file(root, data.get("invariants"), "baseline.invariants")
    if invariants is None:
        raise ManifestError("baseline.invariants must be a non-empty relative path")
    return ModelLayer(layer="baseline", module="", model=concrete_model, invariants=invariants,
                      proofs=_proof_files(root, data, 'baseline'), lemmas=_lemma_files(root, data, 'baseline'))


def load_inference_manifest(path: Path, *, require_files: bool = True) -> InferenceManifest:
    """Load and validate one ``inference.json``."""

    manifest_path = path.expanduser().resolve()
    try:
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise ManifestError(f"cannot read inference manifest {manifest_path}: {exc}") from exc
    data = mapping(raw, "manifest")
    # The problem's sections are the driver's record, not what the agents' copy says (`inveil.problem`).
    try:
        problem = load_problem(manifest_path.parent)
    except OSError as exc:
        raise ManifestError(str(exc)) from exc
    if problem is not None:
        data = overlay_problem(data, problem)
    if data.get("schema") != 1:
        raise ManifestError("manifest.schema must be 1")
    if data.get("backend") != "veil":
        raise ManifestError("manifest.backend must be 'veil'")
    if data.get("kind") != "inference":
        raise ManifestError("manifest.kind must be 'inference'")

    root = manifest_path.parent.resolve()
    refinement: RefinementSpec | None = None
    if data.get("refinement") is not None:
        refinement = _refinement(root, mapping(data.get("refinement"), "refinement"))

    validation: ValidationSpec | None = None
    if data.get("validation") is not None:
        validation_raw = mapping(data.get("validation"), "validation")
        profile = relative_file(root, validation_raw.get("profile"), "validation.profile")
        assert profile is not None
        temporal_profile = relative_file(
            root, validation_raw.get("temporal_profile"), "validation.temporal_profile", required=False
        )
        temporal_model = relative_file(
            root, validation_raw.get("temporal_model"), "validation.temporal_model", required=False
        )
        if temporal_model is not None and temporal_profile is None:
            raise ManifestError("validation.temporal_model requires validation.temporal_profile")
        refinement_execution = validation_raw.get("refinement_execution")
        if refinement_execution is not None and refinement_execution not in EXECUTION_MODES:
            raise ManifestError("validation.refinement_execution must be interpreted, handoff, or native")
        validation = ValidationSpec(
            profile=profile,
            temporal_profile=temporal_profile,
            temporal_model=temporal_model,
            refinement_execution=refinement_execution,
            theorem_goal_setup=relative_file(root, validation_raw.get("theorem_goal_setup"),
                                             "validation.theorem_goal_setup", required=False),
        )

    sketches = {}
    for name, entry in sketch_sections(data).items():
        validate_layer(f"sketch:{name}")
        sketches[name] = _layer(root, entry, f"sketch:{name}")
    concrete = _layer(root, data.get("concrete"), "concrete")
    temporal = mapping(data.get("concrete"), "concrete").get("temporal", [])
    if (not isinstance(temporal, list) or any(
            not isinstance(goal, str) or not re.fullmatch(r"[A-Za-z_][\w']*", goal) for goal in temporal)
            or len(set(temporal)) != len(temporal)):
        raise ManifestError("concrete.temporal must list distinct temporal property identifiers")
    goal = None
    theorems = data["concrete"].get("theorem_goal", [])
    if (not isinstance(theorems, list) or any(
            not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][\w']*", name) for name in theorems)
            or len(set(theorems)) != len(theorems) or set(theorems).intersection(temporal)):
        raise ManifestError("concrete.theorem_goal must list distinct identifiers separate from temporal goals")

    raw_goal = data["concrete"].get("refinement_goal")
    if raw_goal is not None:
        entry = mapping(raw_goal, "concrete.refinement_goal")
        for key in ("name", "abstract_module"):
            if not isinstance(entry.get(key), str) or not re.fullmatch(r"[A-Za-z_][\w']*", entry[key]):
                raise ManifestError(f"concrete.refinement_goal.{key} must be a Lean identifier")
        goal = RefinementGoal(entry["name"], entry["abstract_module"],
                              relative_file(root, entry.get("abstract_model"), "refinement_goal.abstract_model"),
                              relative_file(root, entry.get("map"), "refinement_goal.map"))
        if goal.name in theorems:
            raise ManifestError("refinement and theorem_goal must have distinct names")
        if temporal and goal.name in temporal:
            raise ManifestError("refinement and temporal goals must have distinct names")
    concrete_model = concrete.model
    from .stages.registry import model_name_problem

    clash = model_name_problem(os.path.relpath(concrete_model, root),
                               {key: value for key, value in data.items() if key != "ghost"})
    if clash is not None:
        raise ManifestError(f"manifest.concrete.model: {clash}")
    critical_actions: Path | None = None
    if data.get("critical_actions") is not None:
        critical_raw = mapping(data.get("critical_actions"), "critical_actions")
        critical_actions = relative_file(
            root, critical_raw.get("source"), "critical_actions.source"
        )
    observation_paths: Path | None = None
    if data.get("observation_paths") is not None:
        observation_raw = mapping(data.get("observation_paths"), "observation_paths")
        observation_paths = relative_file(
            root, observation_raw.get("source"), "observation_paths.source"
        )
    result = InferenceManifest(
        root=root,
        concrete=concrete,
        temporal_goals=tuple(temporal),
        theorem_goals=tuple(theorems),
        refinement_goal=goal,
        abstract=(
            _layer(root, data.get("abstract"), "abstract") if data.get("abstract") is not None else None
        ),
        refinement=refinement,
        critical_actions=critical_actions,
        observation_paths=observation_paths,
        baseline=_baseline_layer(root, data.get("baseline"), concrete_model),
        sketches=sketches,
        ghost_entry=data.get("ghost"),
        validation=validation,
        upstream=parse_upstream(data["upstream"]) if data.get("upstream") is not None else None,
    )
    if require_files:
        referenced = [result.concrete.model, *(sketch.model for sketch in result.sketches.values())]
        if concrete.finite is not None:
            referenced.extend((concrete.finite.model, concrete.finite.profile))
            if concrete.finite.port_map is not None:
                referenced.append(concrete.finite.port_map)
        if result.refinement_goal is not None:
            referenced.extend((result.refinement_goal.abstract_model, result.refinement_goal.map))
        if result.abstract is not None:
            referenced.append(result.abstract.model)
        if result.refinement is not None:
            referenced.append(result.refinement.source)
            referenced.extend(c.source for c in result.refinement.checks
                              if c.source not in referenced)
        if result.critical_actions is not None:
            referenced.append(result.critical_actions)
        if result.observation_paths is not None:
            referenced.append(result.observation_paths)
        if result.validation is not None:
            referenced.append(result.validation.profile)
            if result.validation.temporal_profile is not None:
                referenced.append(result.validation.temporal_profile)
            if result.validation.temporal_model is not None:
                referenced.append(result.validation.temporal_model)
        # Not the problem's setup (``concrete.setup``): only `validate_protocol` reads it; a check's snapshot holds none.
        if result.concrete.exec_setup is not None:
            referenced.append(result.concrete.exec_setup)
        missing = [str(item) for item in referenced if not item.is_file()]
        for layer_name in LAYERS:
            if layer_name == "ghost":
                continue
            try:
                target = result.layer(layer_name)
            except ManifestError:
                continue
            missing.extend(str(p) for p in target.proofs if not p.is_file())
            missing.extend(str(p) for _, p in target.lemmas if not p.is_file())
        if missing:
            raise ManifestError("manifest references missing files: " + ", ".join(missing))
    return result


def check_layer(
    manifest: InferenceManifest,
    layer: str,
    *,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    action: str | None = None,
    progress_file: Path | None = None,
    select: Callable[[Sources], Selection] | None = None,
    omit_proofs: Iterable[Path] = (),
    fmf: str = "portfolio",
    smt_timeout: int | None = None,
    smt_rlimit: int | None = DEFAULT_SMT_RLIMIT,
    compose: bool = True,
    lemma_table: list[dict] | None = None,
    given: str | None = None,
    hand_smgmt_seconds: int | None = None,
) -> InvariantCheckResult:
    """Run ``#check_invariants`` on one layer with its candidate clauses.
    The abstract model is the agent's: refused (`lean_policy`)
    if they hold what may not be compiled. The concrete model (also the
    baseline's) is the problem's input. ``select``: run only the goals it
    picks (`run_invariant_check`); ``omit_proofs``: attached proofs left out
    (an incremental check reuses what they proved, `smt_cache`); ``fmf``: the
    finite-model-find setting of each goal's attempts (`run_invariant_check`);
    ``smt_rlimit``: the solver's resource limit per query, `DEFAULT_SMT_RLIMIT`
    unless the caller sets another (None: none); ``smt_timeout``: its limit per
    attempt, by default the resource limit's wall-clock ceiling
    (`inductive.wall_ceiling`), or `DEFAULT_SMT_SECONDS` without a resource
    limit (`run_invariant_check`). Its goals run on the premise ladder
    (`ladder.with_ladder`), tagged or not.
    The layer a package's decomposition spec composes into (its ``layer``) is
    checked with the spec's split composed into it
    (`composition.package_composition`), its solver-proved obligations replaying
    the configurations ``lemma_table``'s ``lemma`` rows recorded (the package's
    SMT results table, when None), unless ``compose`` is off (a check of goals from picked premises, or of one
    attached proof, is the solver's or that proof's alone). The layer's lemma library is spliced in
    (`inductive.materialize_model`) when an attached proof is checked: only a proof uses it."""

    target = manifest.layer(layer)
    refuse_layer_model(manifest, layer)
    omitted = {p.resolve() for p in omit_proofs}
    invariants = target.invariant_text()
    # A package with a decomposition spec: its split, composed into the check of its layer.
    composed = None
    if compose and not is_sketch(layer):
        from .composition import package_composition

        composed = package_composition(manifest.root, layer, target.module, target.model, invariants,
                                       lemma_table)
    proofs = '\n\n'.join(p.read_text() for p in target.proofs if p.resolve() not in omitted)
    model_lemmas, clause_lemmas = target.lemma_texts() if proofs.strip() else ("", "")
    return run_invariant_check(
        target.model,
        invariants=invariants,
        timeout=timeout,
        keep_source=keep_source,
        proofs=proofs,
        model_lemmas=model_lemmas,
        clause_lemmas=clause_lemmas,
        action=action or None,
        progress_file=progress_file,
        select=select if selection_off() else with_ladder(select, invariants),
        fmf=fmf,
        smt_timeout=smt_timeout if smt_timeout is not None
        else wall_ceiling(smt_rlimit) if smt_rlimit else DEFAULT_SMT_SECONDS,
        smt_rlimit=smt_rlimit,
        hand_smgmt_seconds=hand_smgmt_seconds,
        composed=composed,
        mathlib=True,
        given=given,
        env=target.module_env(),
    )


def _symbolic_check(refinement: RefinementSpec, mode: str) -> CheckSpec:
    """The bmc or transfer check a call that names no check runs."""

    found = refinement.first(mode) or refinement.first("bmc") or refinement.first("transfer")
    if found is None:
        raise ManifestError(
            "inference.json declares no symbolic refinement: write a `symbolic_refinement` "
            "declaration and name it in a transfer or bmc check under refinement.checks"
        )
    return found


def check_refinement(
    manifest: InferenceManifest,
    *,
    check: CheckSpec | None = None,
    time_limit: int | None = None,
    seed: int | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    progress_file: Path | None = None,
) -> RefinementCheckResult:
    """Run a forward-simulation check declared by the manifest: ``check``, a
    bfs or walk check, by default the verdict check, as its own file declares
    it. ``time_limit`` and ``seed`` apply to a walk; ``progress_file`` as for
    `run_refinement_check`.

    The models are bundled *without* their candidate invariants: the simulation
    is a property of the two transition systems, and splicing unproven clauses
    in would let a wrong candidate silently prune concrete states.
    """

    refinement = manifest.require_refinement()
    if (manifest.root / "critical-actions.json").is_file() and manifest.critical_actions is None:
        raise ManifestError(
            "critical-actions.json exists but inference.json does not declare critical_actions.source"
        )
    if (manifest.root / "observation-paths.json").is_file() and manifest.observation_paths is None:
        raise ManifestError(
            "observation-paths.json exists but inference.json does not declare observation_paths.source"
        )
    paths = (
        load_observation_paths(manifest.observation_paths)
        if manifest.observation_paths is not None else ()
    )
    target = check or refinement.check(refinement.verdict)
    parts = check_parts(manifest, target, recorded=True)
    refuse_agent_sources(agent_parts(manifest, target))
    checked = _mode_checked(target.mode, run_refinement_check(
        parts[-1],
        models=parts[:-1],
        setup=bundle_setup(manifest, target),
        name=target.declaration or "",
        config=target.config,
        # A path's values are those of one instance: the verdict check's.
        observation_paths=paths if target.name == refinement.verdict else (),
        mode=target.mode,
        time_limit=time_limit,
        seed=seed,
        timeout=timeout,
        keep_source=keep_source,
        progress_file=progress_file,
        # Every recorded walk stops once its coverage stops growing.
        coverage_stall_ms=coverage_stall_ms() if target.mode == "walk" else 0,
    ))
    checked.result["model"] = manifest.check_model_name(target.mode)
    return checked


def _mode_checked(mode: str, checked: RefinementCheckResult) -> RefinementCheckResult:
    """``checked``, unless a bfs check's result is a walk's (its Config's mode
    forced over, `simulation._config_term`; checked here too): then an error,
    never a pass."""

    result = checked.result
    if mode == "bfs" and isinstance(result, dict) and ("traces_run" in result or result.get("mode") == "simulate"):
        return dataclasses.replace(checked, result={
            "result": "error", "errors": ["the bfs check ran random walks, not the exhaustive search"]})
    return checked


#: Where a criterion entry's generated text is written, below the package root
#: (`bound_source`): a fixed place, so that the module cache, which names its
#: parts by path, keys it by content alone. The refinement probe runs it in
#: the checker service's private snapshot of the package; only a command-line
#: run writes it into the package itself.
GENERATED_DIR = ".inveil-criterion"


def bound_source(manifest: InferenceManifest, entry: Entry) -> Path:
    """Write the Lean text a criterion ``entry`` describes (`abstraction_criterion`),
    for the refinement probe, and return its
    path: for bfs and walk, the declarations of its instance; for
    abstract_model, its profile. No check file is read; no recorded check runs it."""

    if entry.mode == "abstract_model":
        text = abstract_profile(entry)
    else:
        refinement = manifest.require_refinement()
        if refinement.map is None:
            raise ManifestError("refinement.map must name the refinement_map or refinement_relation whose sorts and theory_map "
                                "derive the abstract instance of the criterion's checks")
        text = declarations(entry, concrete=manifest.model_for_check(entry.mode).module,
                            abstract=manifest.layer("abstract").module,
                            refinement_map=refinement.map)
    directory = manifest.root / GENERATED_DIR
    directory.mkdir(exist_ok=True)
    path = directory / f"{entry.check}.lean"
    path.write_text(text, encoding="utf-8")
    return path


def diagnose_refinement(manifest: InferenceManifest, *, instances: tuple[tuple[str, str | None], ...] = (),
                        timeout: int = LEAN_RUN_SECONDS) -> dict[str, Any]:
    """Elaborate the shared refinement source with each concrete model and,
    for each ``instances`` entry (instance, theory) of the explicit-state model, check whether
    `refinement.map` derives an abstract instance from it that elaborates
    (``#refinement_criterion``). No search runs and nothing is recorded: a
    diagnostic, never evidence.

    On a finite counterpart with a port map (`port_map`), the counterpart is
    read in the concrete model's vocabulary, and each symbol `refinement.map`
    reads that the port map does not provide is an error ("port_map does not
    define port_X"), instances or not.

    Without ``instances``, the verdict check's own file (its instances and its
    `refinement … using` declaration) is elaborated on the model used for BFS,
    so that the map is elaborated as a finite check elaborates it at least
    once: a refinement_map stores its bodies as syntax, which the shared source
    alone never elaborates.

    Reports the model used for optional instances and both elaboration inputs."""

    import time

    from .lean import repository_root
    from .module_cache import DeclarationError, prepare_sources
    from .simulation import REFINEMENT_MARKER, WINDOW_PRELUDE

    refinement = manifest.require_refinement()
    abstract = manifest.layer("abstract")
    refuse_agent_sources([(abstract.model, "model"), (refinement.source, "refinement")])
    concrete = manifest.model_for_check("bfs")
    port_map = ported(manifest, "bfs")
    generated = None
    commands: list[str] = []
    if instances:
        if refinement.map is None:
            raise ManifestError("refinement.map must name the refinement_map or refinement_relation whose sorts and theory_map "
                                "derive the abstract instance")
        commands += [declarations(Entry(f"diagnose{index}", "bfs", instance.strip(), theory),
                                  concrete=concrete.module,
                                  abstract=abstract.module, refinement_map=refinement.map)
                     for index, (instance, theory) in enumerate(instances)]
    if port_map is not None and refinement.map is not None and re.fullmatch(r"[^\W\d][\w.']*", refinement.map):
        # Every symbol the map reads that the port map lacks, before any instance elaborates it.
        commands.insert(0, f"#inveil_port_map_check {concrete.module} {refinement.map}\n")
    # Without instances, the verdict check's declarations elaborate the map along a finite check's path.
    try:
        verdict = refinement.check(refinement.verdict) if not instances else None
    except ManifestError:
        verdict = None
    declared = (verdict.source if verdict is not None and verdict.mode in EXPLICIT_MODES and verdict.source.is_file()
                else None)
    if declared is not None:
        refuse_agent_sources([(declared, "refinement")])
    if commands:
        directory = manifest.root / GENERATED_DIR
        directory.mkdir(exist_ok=True)
        generated = directory / "diagnose.lean"
        # One import line: the others are the same import, after a declaration.
        generated.write_text("import VeilRefinement.Criterion\n\n"
                             + "\n".join(commands).replace("import VeilRefinement.Criterion\n\n", ""),
                             encoding="utf-8")
    end = time.monotonic() + timeout
    models = [concrete] if manifest.concrete.finite is None else [concrete, manifest.concrete]
    errors: list[str] = []
    for model in models:
        name = str(model.model.relative_to(manifest.root))
        source = check_model_source(manifest, "bfs") if model is concrete else resolve_problem(manifest.root,
                                                                                               model.model)
        parts = [source, abstract.model, refinement.source]
        if model is concrete and generated is not None:
            parts.append(generated)
        if model is concrete and declared is not None and declared not in parts:
            parts.append(declared)
        setup = model.exec_setup
        try:
            if setup is not None:
                refuse_agent_sources([(setup, "setup")])
            prepare_sources(parts, root=repository_root(), end=end, marker=REFINEMENT_MARKER,
                            native=False, setup=setup, prelude=WINDOW_PRELUDE)
        except DeclarationError as exc:
            errors.extend(f"{name}: {error}" for error in (exc.lean_errors or [str(exc)]))
    return {"status": "error" if errors else "checked", "errors": errors,
            "model": manifest.check_model_name("bfs"),
            "models": [str(model.model.relative_to(manifest.root)) for model in models],
            **({"port_map": str(port_map.relative_to(manifest.root))} if port_map is not None else {})}


def auto_schedule(refinement: RefinementSpec) -> list[CheckSpec]:
    """The checks an auto check runs, in order (`refinement_budget.auto_steps`)."""

    return auto_steps(refinement)


def check_refinement_auto(manifest: InferenceManifest, *, timeout: int = LEAN_RUN_SECONDS,
                           keep_source: Path | None = None,
                           progress_file: Path | None = None) -> RefinementCheckResult:
    """The auto schedule (`refinement_budget.auto_steps`), each step as its
    own file declares it. A walk gets at least its declared minutes of the
    session when they fit (`walk_minutes`), no walk more than
    `WALK_CEILING_MINUTES`, and each stops once its coverage stops growing
    (`WALK_STALL_MINUTES`). A verdict step that gives no verdict ends the
    session (``incomplete``)."""
    from .simulation import run_auto_check

    refinement = manifest.require_refinement()
    checks = auto_schedule(refinement)
    minimums = {check.name: round(walk_minutes(check.minutes) * 60_000)
                for check in checks if check.mode == "walk" and check.minutes is not None}
    # Apply exactly the same source policy and observational obligations as a
    # single finite check before compiling or importing anything.
    for target in checks:
        refuse_agent_sources(agent_parts(manifest, target))
    if (manifest.root / "critical-actions.json").is_file() and manifest.critical_actions is None:
        raise ManifestError("critical-actions.json exists but inference.json does not declare critical_actions.source")
    if (manifest.root / "observation-paths.json").is_file() and manifest.observation_paths is None:
        raise ManifestError("observation-paths.json exists but inference.json does not declare observation_paths.source")
    paths = load_observation_paths(manifest.observation_paths) if manifest.observation_paths is not None else ()
    verdict = refinement.check(refinement.verdict)
    common = [check_model_source(manifest, verdict.mode), manifest.layer("abstract").model, refinement.source]
    checked = run_auto_check(common, checks, observation_paths=paths, verdict=refinement.verdict, timeout=timeout,
                             keep_source=keep_source, progress_file=progress_file, concurrent=True,
                             minimums=minimums, coverage_stall_ms=coverage_stall_ms(),
                             walk_ceiling_ms=round(WALK_CEILING_MINUTES * 60_000),
                             setup=bundle_setup(manifest, verdict))
    checked.result["model"] = manifest.check_model_name(verdict.mode)
    for step in checked.result.get("steps", []):
        if step.get("state") != "skipped":
            step["model"] = checked.result["model"]
    return checked


def check_refinement_bmc(
    manifest: InferenceManifest,
    *,
    depth: int,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    check: CheckSpec | None = None,
) -> RefinementCheckResult:
    """Symbolic bounded check of a ``symbolic_refinement`` declaration: ``check``'s,
    by default the first bmc check's.

    It complements the finite check rather than replacing it: every size of the
    sorts, but only executions of up to ``depth`` steps.
    """

    target = check or _symbolic_check(manifest.require_refinement(), "bmc")
    parts = check_parts(manifest, target)
    refuse_agent_sources(agent_parts(manifest, target))
    return run_bmc_check(
        parts[-1],
        models=parts[:-1],
        setup=bundle_setup(manifest, target),
        name=target.declaration or "",
        depth=depth,
        timeout=timeout,
        keep_source=keep_source,
    )


def check_refinement_transfer(
    manifest: InferenceManifest,
    *,
    classify_depth: int = 4,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    check: CheckSpec | None = None,
) -> RefinementCheckResult:
    """Property transfer for a ``symbolic_refinement`` declaration (as for
    :func:`check_refinement_bmc`): do the abstract safety clauses, through the
    projection, imply the concrete ones?
    """

    target = check or _symbolic_check(manifest.require_refinement(), "transfer")
    parts = check_parts(manifest, target)
    refuse_agent_sources(agent_parts(manifest, target))
    return run_transfer_check(
        parts[-1],
        models=parts[:-1],
        setup=bundle_setup(manifest, target),
        name=target.declaration or "",
        classify_depth=classify_depth,
        timeout=timeout,
        keep_source=keep_source,
    )


#: The run parameters that apply to each check mode, wherever a run of a
#: declared check is asked for: here, the checker service and a judge's
#: experiments.
CHECK_PARAMETERS: dict[str, tuple[str, ...]] = {
    "bfs": (),
    "walk": ("minutes", "seed"),
    "bmc": ("depth",),
    "transfer": ("classify_depth",),
    "abstract_model": (),
}


def recorded_trace(recorded: Any) -> Any:
    """The counterexample trace a recorded result (or a trace itself) holds:
    ``states`` at the top, or a ``trace`` there or under ``result``; None if none."""

    if not isinstance(recorded, dict):
        return None
    if "states" in recorded:
        return recorded
    for holder in (recorded, recorded.get("result")):
        if isinstance(holder, dict) and isinstance(holder.get("trace"), dict):
            return holder["trace"]
    return None


def _instance_parts(manifest: InferenceManifest, target: CheckSpec) -> tuple[list[Path], str]:
    """The sources a bfs or walk check's instance is declared in (the check's
    own file), and its refinement's name."""

    refuse_agent_sources(agent_parts(manifest, target))
    return check_parts(manifest, target, recorded=True), target.declaration or ""


def replay_trace(manifest: InferenceManifest, check_name: str, trace: Any, *,
                 timeout: int = 600) -> dict[str, Any]:
    """Replay a counterexample ``trace`` of the declared check ``check_name`` on
    that check's finite instance (`Replay.replay`) and read it: the refinement
    obligation along it for a bfs or walk check (`Replay.refinement`), the
    abstract model's clauses at each state for an abstract_model check
    (`Replay.clauses`). The trace is untrusted: the replay refuses it at the
    first step that is not an execution of the instance."""

    target = manifest.require_refinement().check(check_name)
    if target.mode in ("bfs", "walk"):
        parts, name = _instance_parts(manifest, target)
        result = run_refinement_replay(parts[-1], models=parts[:-1], setup=bundle_setup(manifest, target), name=name,
                                       config=target.config, trace=trace, timeout=timeout).result
        return {**result, "model": manifest.check_model_name(target.mode)}
    if target.mode == "abstract_model":
        refuse_agent_sources(agent_parts(manifest, target))
        result = run_model_replay(manifest.layer("abstract").model, target.source, trace, timeout=timeout)
        return {**result, "model": manifest.check_model_name(target.mode)}
    raise ValueError(f"a {target.mode} check records no trace to replay: {check_name}")


def realise_abstract_trace(manifest: InferenceManifest, trace: Any, *, seconds: float, check: str | None = None,
                           timeout: int = 600) -> dict[str, Any]:
    """Realise an abstract counterexample ``trace`` in the concrete instance of
    ``check``, by default the verdict check, through its refinement map, for
    ``seconds`` (`Replay.realise`): concrete executions whose projections follow
    it, each with the concrete instance's sorts and theory as written. A
    realisation is a candidate: replaying it on the concrete model says what
    it violates."""

    refinement = manifest.require_refinement()
    target = refinement.check(check or refinement.verdict)
    if target.mode not in ("bfs", "walk"):
        raise ValueError(f"a realisation needs a finite instance, not a {target.mode} check")
    parts, name = _instance_parts(manifest, target)
    result = run_refinement_replay(parts[-1], models=parts[:-1], setup=bundle_setup(manifest, target), name=name,
                                   config=target.config, realise=trace, search_seconds=seconds,
                                   timeout=timeout).result
    return {**result, "model": manifest.check_model_name(target.mode)}


def run_check(
    manifest: InferenceManifest,
    check_name: str,
    *,
    minutes: float | None = None,
    depth: int | None = None,
    seed: int | None = None,
    classify_depth: int | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    deadline: Deadline | None = None,
    progress_file: Path | None = None,
) -> RefinementCheckResult | ValidationResult:
    """Run the check declared as ``refinement.checks.<check_name>``.

    Parameters left out take the check's manifest values: walk minutes
    (default 20, cut to end within ``deadline``, by default
    ``$INVEIL_CHECK_MINUTES`` from now, and within ``timeout``), BMC depth, and
    transfer classify depth (default 4).  A parameter that does not apply to
    the check's mode is refused rather than ignored.  An ``abstract_model``
    check returns the validation of the abstract model under its profile.
    Every check runs as its own file declares it.

    A bfs, walk or abstract_model check says what it is doing beside
    ``progress_file`` (`run_refinement_check`).
    """

    check = manifest.require_refinement().check(check_name)
    given = {"minutes": minutes, "depth": depth, "seed": seed, "classify_depth": classify_depth}
    extra = [key for key, value in given.items()
             if value is not None and key not in CHECK_PARAMETERS[check.mode]]
    if extra:
        flags = ", ".join("--" + key.replace("_", "-") for key in extra)
        raise ValueError(f"{flags} does not apply to {check_name}, a {check.mode} check")
    if check.mode == "abstract_model":
        return check_abstract_model(manifest, profile=check.source, timeout=timeout, keep_source=keep_source,
                                    progress_file=progress_file)
    if check.mode == "bmc":
        depth = depth if depth is not None else check.depth
        if depth is None:
            raise ValueError(f"{check_name} declares no depth; give one (--depth)")
        return check_refinement_bmc(manifest, depth=depth, check=check, timeout=timeout,
                                    keep_source=keep_source)
    if check.mode == "transfer":
        classify = next((v for v in (classify_depth, check.classify_depth) if v is not None), 4)
        return check_refinement_transfer(manifest, classify_depth=classify, check=check,
                                         timeout=timeout, keep_source=keep_source)
    if check.mode == "walk":
        seconds, _, _ = walk_seconds(minutes if minutes is not None else check.minutes, deadline, timeout=timeout)
        return check_refinement(manifest, check=check, time_limit=seconds, seed=seed,
                                timeout=timeout, keep_source=keep_source, progress_file=progress_file)
    return check_refinement(manifest, check=check, timeout=timeout, keep_source=keep_source,
                            progress_file=progress_file)


def validate_protocol(
    manifest: InferenceManifest,
    *,
    timeout: int = 3600,
    keep_source: Path | None = None,
    layer: str = "concrete",
    profile: Path | None = None,
) -> ValidationResult:
    """Finite-check one model's safety properties, with no invariants.

    The concrete model uses the manifest's validation profile unless another is
    given; a package with a finite counterpart (``concrete.finite``) validates
    that, under its own profile (`validation_target`). Any other layer needs
    ``profile``: checking the abstract model on its own shows whether its
    property can hold at all before anyone tries to prove it.
    """

    model = manifest.layer(layer).model
    setup = manifest.concrete.setup if layer in ("concrete", "baseline") else None
    if profile is None:
        if layer != "concrete":
            raise ManifestError(f"validating the {layer} model needs a profile (--profile)")
        model, profile, setup = manifest.validation_target()
    _refuse_validation_sources(manifest, layer, profile)
    # An operator's validation of the problem: its profile after its own executable setup.
    return run_protocol_validation(model, profile, setup=setup, timeout=timeout, keep_source=keep_source)


def _refuse_validation_sources(manifest: InferenceManifest, layer: str, profile: Path) -> None:
    """The concrete model and its declared profile are the problem's input;
    any other model or profile is the agent's (`refuse_agent_sources`)."""

    declared = {p.resolve() for p in (
        manifest.validation.profile if manifest.validation is not None else None,
        manifest.concrete.finite.profile if manifest.concrete.finite is not None else None) if p is not None}
    refuse_agent_sources([
        *([(manifest.layer(layer).model, "model")] if layer not in ("concrete", "baseline") else []),
        *([(profile, "profile")] if profile.resolve() not in declared else []),
    ])


def check_abstract_model(manifest: InferenceManifest, profile: Path, *, timeout: int = LEAN_RUN_SECONDS,
                         keep_source: Path | None = None, progress_file: Path | None = None) -> ValidationResult:
    """An abstract_model check: the abstract model's own safety search under
    ``profile`` (`validation.run_model_safety`), with no invariants. Natively,
    as a bfs check runs, for a profile of the shape the criterion generates:
    ``timeout`` is its search's time limit, beside the compilation allowance."""

    _refuse_validation_sources(manifest, "abstract", profile)
    return run_model_safety(manifest.layer("abstract").model, profile, timeout=timeout,
                            keep_source=keep_source, progress_file=progress_file)
