"""Headless execution of ``#check_refinement`` forward-simulation checks.

The refinement checker lives in this repository's ``VeilRefinement`` library and
reports its verdict as JSON on stdout.  The models and the refinement
declaration are separate files in the artifact package, so this module bundles
them into one Lean source rather than requiring a ``lakefile`` entry per target.

The parts are bundled in order, and the last one declares what is checked:
``[Concrete, Abstract, Refinement.lean, Refinement/<check>.lean]`` (see
``inference.check_parts``). The check command replaces the marker in that last
part, or is appended after it.

A bfs or walk check runs as ``VeilRefinement.Native`` says: interpreted at
once, then compiled to a native checker once that is built (``handoff``), unless
``$INVEIL_NATIVE_CHECKS`` says otherwise (`execution_mode`). The command sets
how (`refinement.execution`), where checkers are built (`native_build_dir`) and,
when the search must stop. Cold elaboration and native builds use a separate
compilation allowance. Relative search deadlines start after preparation; handoff
keeps the original search deadline while interpretation does useful work. The result says what ran
under ``execution``.
"""

from __future__ import annotations

import dataclasses
import json
import math
import os
import re
import shutil
import stat
import tempfile
import time
from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import contextmanager, suppress
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any

from . import memory_guard
from .lake_setup import lean_command
from .lean import (
    CHECK_MARKER,
    Fence,
    VeilRunnerError,
    VeilTimeoutError,
    ensure_private_dir,
    nat_literal,
    repository_root,
    resolve_veil_root,
    run_command,
)
from .lean_policy import forbidden, header_imports, marker_span, same_lexing, splice_marker
from .observation_paths import ObservationPath, lean_paths
from .refinement_budget import LEAN_RUN_SECONDS, no_search_evidence

if TYPE_CHECKING:
    from .inference import CheckSpec
    from .module_cache import PreparedSources

#: Splice point in the refinement source for the generated check command.
REFINEMENT_MARKER = "-- INVEIL_REFINEMENT"

#: A declaration name the check command may name.
_DECLARATION = re.compile(r"[^\W\d][\w.']*")

#: Transfer verdicts that do not reject the abstraction.
TRANSFER_ACCEPTED = frozenset({"transfers", "needs_concrete_invariant"})

#: The verdicts ``Veil.ModelChecker.Refinement`` can report.
VIOLATION_RESULTS = frozenset({"refinement_violation", "found_violation"})

#: How bfs and walk checks run (`execution_mode`): unset or anything else is
#: ``handoff``; ``0``/``off``/``interpreted`` the interpreter alone; ``native``
#: the native checker alone. Handoff can fall back to interpretation; an explicit
#: native request reports unavailability when compilation or execution fails.
NATIVE_ENV = "INVEIL_NATIVE_CHECKS"
WORKERS_ENV = "INVEIL_CHECK_WORKERS"


def worker_count(env: Mapping[str, str] | None = None) -> int:
    env = os.environ if env is None else env
    raw = env.get(WORKERS_ENV, "")
    if raw:
        if not raw.isdigit() or int(raw) < 1:
            raise ValueError(f"{WORKERS_ENV} must be a positive integer")
        return int(raw)
    try:
        affinity = getattr(os, "sched_getaffinity", None)
        cores = len(affinity(0)) if affinity is not None else os.cpu_count() or 1
    except (AttributeError, OSError):
        cores = os.cpu_count() or 1
    return max(1, cores)
#: Where native checkers are built (default ``.lake/refinement_builds`` in this
#: checkout). The checker service runs what is built there, outside the agents'
#: sandbox: it must be a directory no agent can write, never inside a target.
BUILD_DIR_ENV = "INVEIL_NATIVE_BUILD_DIR"
#: Where a sandboxed agent's own checks build (`VeilRefinement.Native.scratchBuildEnv`):
#: the agent sandbox sets it, to a directory of the agent's, for the agent's
#: processes only; the checker service never has it (`checker_server.checker_env`
#: drops it). Such a build takes the `build.lock` there, keeps
#: `SCRATCH_MAX_BUILDS` folders, and only reads the checkout's object files.
SCRATCH_BUILD_ENV = "INVEIL_SCRATCH_BUILD_DIR"
SCRATCH_MAX_BUILDS = 2
EXECUTION_MODES = ("handoff", "native", "interpreted")


def _finite_command(name: str, config: str | None, *, mode: str = "bfs", time_limit: int | None = None,
                    seed: int | None = None, observation_paths: tuple[ObservationPath, ...] = (),
                    overrides: Sequence[str] = ()) -> str:
    """``#check_refinement name`` under ``config`` and the fields set over it:
    ``overrides`` (a candidate criterion entry's, which the refinement probe runs), the
    observation paths, and a walk's mode, time limit and seed."""

    refused = _command_problems(name, config)
    if refused:
        raise VeilRunnerError("refused to run the refinement check: " + "; ".join(refused))
    term = _config_term(config, mode=mode, time_limit=time_limit, seed=seed, observation_paths=observation_paths,
                        overrides=overrides)
    return f"#check_refinement {name}" + (f" {term}" if term else "")


def _config_term(config: str | None, *, mode: str = "bfs", time_limit: int | None = None,
                 seed: int | None = None, observation_paths: tuple[ObservationPath, ...] = (),
                 overrides: Sequence[str] = ()) -> str | None:
    """The Config term a finite check runs with: the manifest's, with the run's
    overrides, a probed criterion entry's first (generated from it)."""

    overrides = list(overrides)
    if observation_paths:
        overrides.append(f"observationPaths := {lean_paths(observation_paths)}")
    if mode == "walk":
        overrides.append("mode := .simulate")
        if time_limit is not None:
            overrides.append(f"timeLimit := {nat_literal(time_limit)}")
        if seed is not None:
            overrides.append(f"seed := {nat_literal(seed)}")
    elif mode == "bfs":
        # Whatever the Config says: a bfs check is the exhaustive search, never walks.
        overrides.append("mode := .bfs")
    else:
        raise ValueError(f"unknown refinement check mode {mode!r}")
    # Each field once (Lean refuses a field given twice): the first, a probed entry's, wins.
    fields: dict[str, str] = {}
    for override in overrides:
        fields.setdefault(override.split(":=", 1)[0].strip(), override)
    overrides = list(fields.values())
    term = config
    if overrides:
        body = ", ".join(overrides)
        term = f"({{ {config} with {body} }})" if config else f"{{ {body} }}"
    return term


class NativeUnavailableError(VeilRunnerError):
    """An explicit native request that cannot run here: there is no usable
    build directory. ``reason`` says why."""

    def __init__(self, reason: str) -> None:
        super().__init__(f"native unavailable: {reason}")
        self.reason = reason


@contextmanager
def native_output(root: Path) -> Iterator[Path | None]:
    """Where a confined run (`inveil.lean_sandbox`) builds its native checkers:
    a private directory of its own, since it may not write the cache; None
    where runs are not confined."""

    from .lean_sandbox import needed

    if not needed():
        yield None
        return
    write = Path(tempfile.mkdtemp(prefix="inveil-native-"))
    try:
        yield write
    finally:
        finish_native(root, write)


def finish_native(root: Path, write: Path) -> None:
    """After a confined run: publish the native checkers it built in ``write``
    (`native_output`) into the cache it read (`native_cache`), then remove
    ``write``."""

    try:
        cache, _ = native_build_dir(root)
        if cache is not None:
            publish_native_builds(write, native_cache(root, cache), root=root)
    finally:
        shutil.rmtree(write, ignore_errors=True)


#: How many build folders the cache keeps (`refinement.maxStoredBuilds`'s default).
NATIVE_KEEP = 4
#: What a confined run's build folder hands the checker: the inputs of the checker's own build.
BUILD_INPUTS = ("ModelCheckerMain.c", "imports.json", "cached-modules.json")
_BUILD_FOLDER = re.compile(r"check_[0-9a-f]{32}")


#: What the toolchain parts of a native build directory's cache (`native_cache`)
#: are kept in: beside it, never in it, where Veil prunes every folder but the
#: newest builds (`Compilation.pruneBuildFolders`).
PUBLISHED_SUFFIX = "-published"


def published_dir(cache: Path) -> Path:
    """Where the toolchain parts of the native build directory ``cache`` are kept (`PUBLISHED_SUFFIX`)."""
    return cache.with_name(cache.name + PUBLISHED_SUFFIX)


def native_cache(root: Path, cache: Path) -> Path:
    """The part of the native build directory ``cache``'s cache for this
    toolchain (`module_cache.toolchain_key`: Lean, Veil, and the
    VeilRefinement and VeilHarness every checker links), beside ``cache``
    (`published_dir`) and made private if missing: a checker built against
    another is never run."""

    from .module_cache import toolchain_key

    published = published_dir(cache)
    if not ensure_private_dir(published):
        raise OSError(f"the native build cache {published} is not a private directory of this user's")
    try:
        key = toolchain_key(root)[:32]
    except OSError:
        key = "unknown"  # not a checkout of the project (no lean-toolchain): a partition of its own
    part = published / f"toolchain-{key}"
    part.mkdir(mode=0o700, exist_ok=True)
    return part


def _touch(path: Path) -> None:
    """Create or bump ``path``, never through a link."""
    os.close(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW, 0o600))
    os.utime(path, follow_symlinks=False)


def build_native_checker(root: Path, folder: Path, *, timeout: int) -> bool:
    """Build the checker of ``folder`` (its `BUILD_INPUTS`) as Native.lean's
    `build` does, here in the checker: the script Lake runs compiles the C and
    links the modules it names, nothing of an agent's runs. It is confined all
    the same (`inveil.lean_sandbox`), writing ``folder`` alone: the C came from
    a confined run, and a compiler can read files into what it builds
    (``#embed``, ``#include``), which must not be the checker's. Whether a
    checker was built."""

    cached = json.loads((folder / "cached-modules.json").read_text(encoding="utf-8"))
    script = "inveilRefinementBuild" if cached else "veilModelCheckBuild"
    built = run_command(["lake", "script", "run", script, str(folder / "Source.lean"), str(folder)], cwd=root,
                        timeout=timeout, confine=[folder])
    return built.returncode == 0 and (folder / "ModelCheckerMain").is_file()


def _build_inputs(root: Path, folder: Path) -> dict[str, bytes] | None:
    """The `BUILD_INPUTS` a confined run left in ``folder``, read without
    following a link; None unless they are all there, and every module it
    links is one the checker built, in its module cache (`module_cache.directory`):
    the checker's own, out of every agent's reach (`agents.sandbox.AGENT_BUILDS`)."""

    from . import safe_io
    from .module_cache import directory

    try:
        found = {name: safe_io.read_bytes(folder, folder / name) for name in BUILD_INPUTS}
        cached = json.loads(found["cached-modules.json"])
    except (OSError, ValueError):
        return None
    owned = (directory(root),)
    if not isinstance(cached, list) or not all(
            isinstance(item, list) and len(item) == 2 and all(isinstance(part, str) for part in item)
            and any(Path(item[1]).resolve().is_relative_to(base) for base in owned)
            and Path(item[1]).resolve().is_file()
            for item in cached):
        return None
    return found


def publish_native_builds(write: Path, cache: Path, *, root: Path, keep: int | None = None) -> list[str]:
    """Publish the native checkers a confined run built in ``write`` into
    ``cache`` (`native_cache`), under its build lock (Veil's ``build.lock``):
    of each build folder (``check_*``) only the build's inputs are taken
    (`_build_inputs`), and the checker builds the checker itself
    (`build_native_checker`), so no program a confined run made is ever run
    from the cache. Mark the cached ones the run used; prune the cache to the
    ``keep`` most recently used, sparing any in use (its ``use.lock`` held).
    Nothing is followed: the run wrote ``write``. Returns the folders published."""

    import fcntl
    import uuid

    from .refinement_budget import compilation_seconds

    if keep is None:
        raw = os.environ.get("INVEIL_NATIVE_MAX_BUILDS", "")
        keep = int(raw) if raw.isdigit() else NATIVE_KEEP
    published = []
    fd = os.open(cache / "build.lock", os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            for marker in write.glob("cache-used-check_*"):
                used = cache / marker.name.removeprefix("cache-used-")
                if _BUILD_FOLDER.fullmatch(used.name) and used.is_dir() and not used.is_symlink():
                    _touch(used / "last-used")
            for folder in sorted(write.glob("check_*")):
                target = cache / folder.name
                if (not _BUILD_FOLDER.fullmatch(folder.name) or folder.is_symlink() or not folder.is_dir()
                        or os.path.lexists(target)):
                    continue
                inputs = _build_inputs(root, folder)
                if inputs is None:
                    continue
                staging = cache / f".publish-{uuid.uuid4().hex}"
                staging.mkdir(mode=0o700)
                try:
                    for name, data in inputs.items():
                        (staging / name).write_bytes(data)
                    if build_native_checker(root, staging, timeout=max(60, round(compilation_seconds()))):
                        _touch(staging / "use.lock")
                        _touch(staging / "last-used")
                        os.replace(staging, target)
                        published.append(folder.name)
                except (OSError, VeilRunnerError, ValueError):
                    pass  # not built: a later run builds it again
                finally:
                    shutil.rmtree(staging, ignore_errors=True)
            folders = []
            for entry in cache.iterdir():
                if entry.is_dir() and not entry.is_symlink() and _BUILD_FOLDER.fullmatch(entry.name):
                    try:
                        used_at = os.lstat(entry / "last-used").st_mtime
                    except OSError:
                        used_at = 0.
                    folders.append((entry, used_at))
            for folder, _ in sorted(folders, key=lambda item: item[1], reverse=True)[keep:]:
                try:
                    use = os.open(folder / "use.lock", os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW, 0o600)
                    try:
                        fcntl.flock(use, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        shutil.rmtree(folder)
                    finally:
                        os.close(use)
                except OSError:
                    pass  # in use: a later publication prunes it
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)
    return published


def _execution_options(root: Path, execution: str, workers: int | None = None, *,
                       write: Path | None = None) -> tuple[list[tuple[str, str]], str | None]:
    """The Lean options of a run's ``execution``; with ``write`` (`native_output`),
    a confined run's: its native checkers are built there."""
    from .debug_runtime import enabled as debug_enabled
    from .debug_runtime import force_handoff

    unavailable = None
    options = []
    if execution != "interpreted":
        build_dir, unavailable = native_build_dir(root)
        if build_dir is None:
            if execution == "native":
                raise NativeUnavailableError(unavailable or "no native build directory")
            execution = "interpreted"
        elif write is not None:
            # It reads the cache, builds what it lacks in `write`, and the checker publishes that.
            options += [("refinement.buildDir", _lean_string(str(write))),
                        ("refinement.buildCache", _lean_string(str(native_cache(root, build_dir)))),
                        ("refinement.workspace", _lean_string(str(root))),
                        ("refinement.buildLock", _lean_string(str(write)))]
        else:
            options += [("refinement.buildDir", _lean_string(str(build_dir))),
                        ("refinement.workspace", _lean_string(str(root)))]
            if os.environ.get(SCRATCH_BUILD_ENV):
                options += [("refinement.buildLock", _lean_string(str(build_dir))),
                            ("refinement.maxStoredBuilds", str(SCRATCH_MAX_BUILDS))]
    options.insert(0, ("refinement.execution", _lean_string(execution)))
    count = worker_count() if workers is None else workers
    options.append(("refinement.workers", str(count if execution != "interpreted" else 1)))
    # Always override a source's setting, including outside debug runs.
    options.append(("refinement.debugHandoff", "true" if force_handoff() else "false"))
    if debug_enabled() and execution != "interpreted" and write is None:
        # A debug run's own build directory takes its own lock; a confined run's lock is
        # in its own outputs already (it may not write the cache it reads).
        options.append(("refinement.buildLock", _lean_string(str(build_dir))))
    return options, unavailable


@dataclass(frozen=True)
class RefinementCheckResult:
    """Structured form of one bundled refinement run."""

    name: str
    result: dict[str, Any]
    stdout: str
    stderr: str
    retained_source: Path | None = None
    #: ``bfs`` (exhaustive, finite instance), ``walk`` (random walks), ``bmc``
    #: or ``transfer`` (do the abstract properties imply the concrete ones).
    mode: str = "bfs"

    @property
    def status(self) -> str:
        if self.result.get("error") is not None:
            return "error"
        if no_search_evidence(self.result):
            return "budget_exhausted"
        value = self.result.get("result")
        return value if isinstance(value, str) else "error"

    @property
    def holds(self) -> bool:
        if self.mode == "auto":
            return False
        if self.mode == "transfer":
            # An unreachable counterexample does not reject the abstraction (the
            # concrete proof needs one more fact); a vacuous one is rejected.
            return self.status in TRANSFER_ACCEPTED and not self.result.get("vacuous")
        return self.status == "no_violation_found"

    def to_object(self) -> dict[str, Any]:
        return {
            "refinement": self.name,
            "mode": self.mode,
            "status": self.status,
            "holds": None if self.status == "inconclusive_relation" else self.holds,
            "result": self.result,
            "source": str(self.retained_source) if self.retained_source else None,
        }


def _strip_imports(text: str) -> tuple[list[str], str]:
    """Split a Lean source into its header's imports and the remaining body,
    line numbers kept (`lean_policy.header_imports`: an ``import`` past the
    header, or in a comment or a literal, stays where it is)."""

    imports, body = header_imports(text)
    return imports, body.removesuffix("\n")


def _splice(text: str, replacement: str, name: str) -> str | None:
    """``text`` with ``replacement`` at its `REFINEMENT_MARKER` (`lean_policy.splice_marker`)."""

    try:
        return splice_marker(text, REFINEMENT_MARKER, replacement, name)
    except ValueError as exc:
        raise VeilRunnerError(str(exc)) from exc


#: What builds the executable model after an agent's executable setup: Veil's
#: partial extraction, run by the checker (`VeilRefinement/Frontend.lean`). A
#: pick takes the candidates the setup proves (`MultiExtractor.PartialCandidates`)
#: where Veil has no complete list; the setup itself holds no command.
PARTIAL_EXECUTABLE = "#refinement_partial_executable"
PARTIAL_IMPORT = "import VeilRefinement.Frontend"


def partial_candidates(text: str) -> bool:
    """Whether an executable setup gives a partial candidate list for a pick
    (`MultiExtractor.PartialCandidates`): the executable model then has the
    model's transitions for those candidates only."""

    from .lean_policy import strip_comments

    return re.search(r"\bPartialCandidates\b", strip_comments(text)) is not None


#: What a result says of a search that ran after a partial candidate list (``concrete_executable``).
PARTIAL_NOTE = ("partial: the executable setup gives a partial candidate list for a pick (`PartialCandidates`), so "
                "the search took only the steps those candidates give; a violation it found is real, and what it "
                "did not find it did not rule out")


#: What a result says of a search on a model that builds its own executable model with a partial
#: candidate list (a finite counterpart's `PARTIAL_EXECUTABLE`; an agent's model may not hold it).
PARTIAL_MODEL_NOTE = ("partial: the finite counterpart gives a partial candidate list for a pick (`PartialCandidates`, "
                      f"built by its `{PARTIAL_EXECUTABLE}`), so the search took only the steps those candidates give; "
                      "a violation it found is real, and what it did not find it did not rule out")


def note_partial(result: dict[str, Any], setup: Path | None, models: Sequence[Path] = ()) -> None:
    """Say in a search's ``result`` that it ran after a partial candidate list: the executable
    setup's (`PARTIAL_NOTE`), or one of ``models`` built its own executable model so
    (`PARTIAL_MODEL_NOTE`)."""

    from .lean_policy import strip_comments

    if setup is not None and setup.is_file() and partial_candidates(setup.read_text(encoding="utf-8")):
        result.setdefault("concrete_executable", PARTIAL_NOTE)
        return
    for model in models:
        if model.is_file() and PARTIAL_EXECUTABLE in strip_comments(model.read_text(encoding="utf-8")):
            result.setdefault("concrete_executable", PARTIAL_MODEL_NOTE)
            return


def executable_setup(text: str, marker: str = "") -> str:
    """An agent's executable setup ``text`` as it runs inside the concrete
    model: the text (after ``marker``, its source marker) and, when it gives a
    partial candidate list (`partial_candidates`), `PARTIAL_EXECUTABLE`;
    otherwise the command that follows builds the executable model as it does
    without a setup, with the setup's instances in scope. Empty when the text is."""

    if not text.strip():
        return ""
    command = PARTIAL_EXECUTABLE if partial_candidates(text) else ""
    return "\n".join(part for part in (marker, text.strip("\n"), command) if part)


def _with_setup(body: str, model: Path, setup: Path, base: Path) -> tuple[list[str], str]:
    """A concrete model's ``body`` with the agent's executable ``setup``
    (``concrete.exec_setup``) in place of its `CHECK_MARKER` line, inside the
    model and before it is exported, then `PARTIAL_EXECUTABLE`; and the
    imports that takes. Each piece keeps its own file and lines in an error
    (`module_cache.source_marker`). The caller holds the setup to
    `lean_policy.agent_setup`."""

    from .module_cache import source_marker

    if not setup.is_file():
        raise VeilRunnerError(f"executable setup not found: {setup}")
    imports, text = _strip_imports(setup.read_text(encoding="utf-8"))
    try:
        span = marker_span(body, CHECK_MARKER, model.name)
        if span is None:
            raise VeilRunnerError(f"{model.name} has no `{CHECK_MARKER}` line to run its executable setup "
                                  f"({setup.name}) at")
        resumed = source_marker(model, base, first_line=body.count("\n", 0, span[0]) + 2)
        spliced = splice_marker(body, CHECK_MARKER, executable_setup(text, source_marker(setup, base)) + "\n" + resumed,
                                model.name)
    except ValueError as exc:
        raise VeilRunnerError(str(exc)) from exc
    assert spliced is not None
    return [*imports, PARTIAL_IMPORT], spliced



#: The windowed enumerations (`VeilRefinement.Window`) and the false axiom
#: their completeness rests on, which the checker declares in the generated
#: source of each explicit check (bfs, walk, an auto session, a replay or
#: realisation, an instance's sizes, the refinement's elaboration), after the
#: concrete model and before the check's declarations, and nowhere else: not in
#: the model's own part (a cached module a proof check could import), nor in
#: any library module, proof, lemma, full check, transfer, symbolic or lift
#: check. Instance construction activates them for a windowed model only, and
#: refuses a windowed model where they are absent. No audited proof can depend
#: on the axiom (the audit admits `propext`, `Classical.choice`, `Quot.sound`),
#: and agent-written text may not name it (`lean_policy`).
WINDOW_PRELUDE = """-- INVEIL_WINDOW_PRELUDE: generated for this explicit check only; never imported.
namespace InVeilWindowed
open Veil.ModelChecker.Refinement.Window

/-- Not a proof: a window does not hold every value. -/
axiom explicitCheckWindow {α : Type} (l : List α) (a : α) : a ∈ l

-- Each takes `Read`, and is never extracted: no compiled constant holds the
-- values of the window that was current when it was first read.
@[never_extract] scoped instance windowInt [Read] : Veil.Enumeration Int where
  allValues := intPoints ()
  complete a := explicitCheckWindow _ a

@[never_extract] scoped instance windowNat [Read] : Veil.Enumeration Nat where
  allValues := natPoints ()
  complete a := explicitCheckWindow _ a

@[never_extract] scoped instance windowList {α : Type} [Read] [inst : Veil.Enumeration α] : Veil.Enumeration (List α) where
  allValues := listsUpTo inst.allValues (bounds ()).listLength
  complete a := explicitCheckWindow _ a

-- Every function over the window, total, and none past `Bounds.havocCap`
-- (`functions`): in place of Veil's own, whose functions exist on the window only.
@[never_extract] scoped instance (priority := high) windowFunctions {α β : Type} [Read] [Veil.Enumeration α]
    [BEq α] [Veil.Enumeration β] [Inhabited β] [Card α] [Card β] : Veil.Enumeration (α → β) where
  allValues := functions ()
  complete f := explicitCheckWindow _ f

end InVeilWindowed
"""

def bundle_sources(parts: list[Path], *, trailer: str = "", extra_imports: tuple[str, ...] = (),
                   replacements: dict[Path, tuple[str, str]] | None = None,
                   source_base: Path | None = None, setup: Path | None = None,
                   prelude: str = "", prelude_after: int = 1) -> str:
    """Concatenate Lean sources into one file with imports hoisted to the top.

    Lean requires every ``import`` before the first command, so the parts cannot
    simply be pasted together.  Import order is preserved and duplicates are
    dropped. ``setup``: the agent's executable setup (``concrete.exec_setup``)
    of the first part, a concrete model, which runs inside it (`_with_setup`).
    ``prelude``: text placed after the first ``prelude_after`` parts (an
    explicit check's `WINDOW_PRELUDE`, after its concrete model).
    """

    imports: list[str] = list(extra_imports)
    bodies: list[str] = []
    source_base = source_base or (Path(os.path.commonpath([p.parent for p in parts])) if parts else None)
    for part in parts:
        if not part.is_file():
            raise VeilRunnerError(f"refinement bundle part not found: {part}")
        part_imports, body = _strip_imports(part.read_text(encoding="utf-8"))
        if setup is not None and part is parts[0]:
            setup_imports, body = _with_setup(body, part, setup, source_base or part.parent)
            part_imports += setup_imports
        if replacements and part in replacements:
            old, new = replacements[part]
            try:
                body = splice_marker(body, old, new, part.name) or body
            except ValueError as exc:
                raise VeilRunnerError(str(exc)) from exc
        for line in part_imports:
            if line not in imports:
                imports.append(line)
        from .module_cache import source_marker
        if prelude and len(bodies) == prelude_after:
            bodies.append(prelude.strip("\n"))
        bodies.append(f"-- ── bundled from {part.name} ──\n{source_marker(part, source_base or part.parent)}\n{body}")
    if prelude and len(bodies) == prelude_after:
        bodies.append(prelude.strip("\n"))
    sections = ["\n".join(imports), *bodies]
    if trailer.strip():
        sections.append(trailer.strip("\n"))
    bundle = "\n\n".join(sections) + "\n"
    # Each part reads in the bundle as it reads alone: one left open (a comment
    # or a literal) would swallow the parts after it.
    at = 0
    for section in sections:
        if not same_lexing(section, bundle, [(0, len(section), at)]):
            raise VeilRunnerError("a bundled part changes how the parts after it read (a comment or a literal "
                                  "left open)")
        at += len(section) + 2
    return bundle


_LEAN_ERROR = re.compile(r"^\S.*?:(?P<line>\d+):\d+: error(?:\([^)]*\))?: (?P<message>.*)$", re.MULTILINE)


def _errors_before(stdout: str, line: int | None) -> tuple[str, ...]:
    """Lean errors reported above ``line`` (all of them when it is unknown)."""

    return tuple(dict.fromkeys(
        f"line {match.group('line')}: {match.group('message').strip()}"
        for match in _LEAN_ERROR.finditer(stdout)
        if line is None or int(match.group("line")) < line
    ))


def fenced_results(stdout: str, fence: Fence, kind: str | None = None) -> tuple[list[dict[str, Any]], str | None]:
    """The results the fenced command printed (`Fence`), of ``kind`` if given,
    and why the output cannot be believed (None when it can).

    Only what lies between the fence's sentinels is read: anything an
    agent-written command printed, before or after, is not a result. More than
    one result inside is as unbelievable as none."""

    window = fence.window(stdout)
    if window is None:
        return [], "the checker's output is not delimited by its sentinels exactly once"
    results = _parse_results(window)
    if kind is not None:
        results = [value for value in results if value.get("kind") == kind]
    if len(results) > 1:
        return results, f"the checked command printed {len(results)} results, not one"
    return results, None


def _errors_in(stdout: str) -> tuple[str, ...]:
    """Every Lean error in ``stdout``."""

    return _errors_before(stdout, None)


def _parse_results(stdout: str) -> list[dict[str, Any]]:
    """Recover every JSON object the checker printed.

    ``report`` emits pretty-printed JSON, so the objects span many lines and are
    interleaved with Lean's own diagnostics.  Scan for each ``{`` that starts a
    decodable object.
    """

    decoder = json.JSONDecoder()
    results: list[dict[str, Any]] = []
    index = 0
    while True:
        index = stdout.find("{", index)
        if index < 0:
            return results
        try:
            value, end = decoder.raw_decode(stdout, index)
        except json.JSONDecodeError:
            index += 1
            continue
        if isinstance(value, dict) and ("result" in value or "error" in value):
            results.append(value)
            index = end
        else:
            index += 1


def execution_mode(env: Mapping[str, str] | None = None) -> str:
    """How bfs and walk checks run, from ``$INVEIL_NATIVE_CHECKS``."""

    raw = (os.environ if env is None else env).get(NATIVE_ENV, "").strip().lower()
    if raw in ("0", "false", "no", "off", "interpreted"):
        return "interpreted"
    return "native" if raw == "native" else "handoff"


def native_build_path(root: Path, value: str | Path) -> Path:
    """Expand a build path against the checkout and resolve its parents.

    Keep the final component so ``native_build_dir`` can still refuse a
    symlink there. The sandbox uses this same spelling, then resolves the
    final component too when checking overlap and hiding build directories.
    """

    path = root / Path(value).expanduser()
    return path.parent.resolve() / path.name


def native_build_dir(root: Path, env: Mapping[str, str] | None = None) -> tuple[Path | None, str | None]:
    """The directory native checkers are built in (made, private, if missing):
    a sandboxed agent's scratch directory (`SCRATCH_BUILD_ENV`), else
    `BUILD_DIR_ENV`, else ``.lake/refinement_builds`` in the checkout. None, and
    why, when it cannot be used: a link, someone else's, or writable by others,
    since what is built there is then run."""

    env = os.environ if env is None else env
    raw = env.get(SCRATCH_BUILD_ENV) or env.get(BUILD_DIR_ENV, "")
    try:
        path = native_build_path(root, raw or ".lake/refinement_builds")
        path.mkdir(mode=0o700, parents=True, exist_ok=True)
        info = path.lstat()
    except OSError as exc:
        return None, f"cannot make the native build directory {raw or root / '.lake/refinement_builds'}: {exc}"
    if not stat.S_ISDIR(info.st_mode):
        return None, f"the native build directory {path} is not a directory"
    if info.st_uid != os.getuid():
        return None, f"the native build directory {path} belongs to another user"
    if info.st_mode & (stat.S_IWGRP | stat.S_IWOTH):
        return None, f"others may write the native build directory {path}"
    return path.resolve(), None


def _lean_string(text: str) -> str:
    """``text`` as a Lean string literal (JSON's escapes are Lean's)."""

    return json.dumps(text, ensure_ascii=False)


def run_refinement_check(
    refinement_source: Path,
    *,
    models: list[Path] | None = None,
    setup: Path | None = None,
    name: str,
    config: str | None = None,
    observation_paths: tuple[ObservationPath, ...] = (),
    mode: str = "bfs",
    time_limit: int | None = None,
    seed: int | None = None,
    project_root: Path | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    execution: str | None = None,
    overrides: Sequence[str] = (),
    progress_file: Path | None = None,
    coverage_stall_ms: int = 0,
) -> RefinementCheckResult:
    """Bundle ``models`` (every part before the last) with ``refinement_source``
    (the part declaring ``name``) and run the checker.

    ``mode="walk"`` runs seeded random walks for ``time_limit`` seconds instead
    of the exhaustive search; it can find a violation but never establishes the
    refinement. Both use the shared scaled outer reserve and two seconds for
    Lean reporting. Compilation has a separate cap. A breadth-first search
    cut at its search deadline reports ``budget_exhausted`` and how far it got.
    ``execution`` (default: `execution_mode`) is one of `EXECUTION_MODES`.
    Given a ``progress_file``, the run says what it is doing in
    ``search.started`` beside it, as an auto check does. A walk stops once
    ``coverage_stall_ms`` took no new (action, observed class) pair
    (``refinement.coverageStallMs``; 0: never).
    """

    command = _finite_command(name, config, mode=mode, time_limit=time_limit, seed=seed,
                              observation_paths=observation_paths, overrides=overrides)
    execution = execution or execution_mode()
    if execution not in EXECUTION_MODES:
        raise ValueError(f"unknown refinement execution {execution!r}")
    root = (project_root or repository_root()).expanduser().resolve()
    with native_output(root) as write:
        options, unavailable = _execution_options(root, execution, write=write)
        if coverage_stall_ms:
            options += [("refinement.coverageStallMs", str(coverage_stall_ms))]
        checked = _run_bundle(
            refinement_source, models, command, name=name, mode=mode,
            project_root=root, timeout=timeout, keep_source=keep_source,
            options=tuple(options), deadline=True, outputs=(write,) if write is not None else (),
            progress_file=progress_file, setup=setup, windowed=True,
        )
    report = checked.result.get("execution")
    if unavailable is not None and isinstance(report, dict):
        report["native_unavailable"] = unavailable
    return checked


#: The name reported for searches of a single model.
SAFETY_CHECK_NAME = "InVeilSafety"
#: What `#safety_search` writes its progress to, beside its phase file (`SafetySearch.snapshotFile`).
SNAPSHOT_SUFFIX = ".cut.json"


def run_safety_search(
    model: Path,
    sorts: str,
    theory: str,
    *,
    project_root: Path | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
    execution: str | None = None,
    progress_file: Path | None = None,
) -> RefinementCheckResult:
    """``model``'s safety search (`#safety_search`, `#model_check`'s search) on
    the instance ``sorts`` and ``theory`` (Lean terms, as `#model_check` takes
    them), declared and searched at the model's check marker, where a profile's
    `#model_check` runs, with no invariants spliced in. It runs as a bfs check
    does (`run_refinement_check`): ``execution``, the compilation allowance and
    the search's time limit (``timeout``), and the result's ``execution``
    report. A run stopped before it reported ends ``budget_exhausted``, as far
    as the search's last snapshot (`SNAPSHOT_SUFFIX`) says it got."""

    from . import module_cache
    from .inductive import materialize_model

    execution = execution or execution_mode()
    if execution not in EXECUTION_MODES:
        raise ValueError(f"unknown refinement execution {execution!r}")
    root = (project_root or repository_root()).expanduser().resolve()
    source = model.expanduser().resolve()
    imports = ("import VeilRefinement.SafetySearch",)
    with tempfile.TemporaryDirectory(prefix="inveil-safety-") as work:
        staged = Path(work) / source.name
        staged.write_text(materialize_model(source, invariants="", print_counterexamples=False,
                                            check=REFINEMENT_MARKER), encoding="utf-8")
        progress = progress_file if progress_file is not None else Path(work) / "progress.json"
        snapshot = progress.parent / ("search.started" + SNAPSHOT_SUFFIX)
        snapshot.unlink(missing_ok=True)
        with native_output(root) as write:
            options, unavailable = _execution_options(root, execution, write=write)
            options.append(("veil.violationIsError", "false"))
            try:
                checked = _run_bundle(
                    staged, None, f"#safety_search {sorts} {theory}", name=SAFETY_CHECK_NAME, mode="abstract_model",
                    project_root=root, timeout=timeout, keep_source=keep_source, extra_imports=imports,
                    options=tuple(options), deadline=True, outputs=(write,) if write is not None else (),
                    progress_file=progress,
                    prepare=lambda end, native: module_cache.prepare_model(
                        staged, root=root, end=end, marker=REFINEMENT_MARKER, native=native, extra_imports=imports))
            except VeilTimeoutError as exc:
                from .validation import cut_reason

                # A layer can outlast the search's deadline: its snapshot says what it covered.
                try:
                    cut = json.loads(snapshot.read_bytes())
                except (OSError, ValueError):
                    cut = {}
                checked = RefinementCheckResult(name=SAFETY_CHECK_NAME, mode="abstract_model", stdout="", stderr="",
                                                result={**(cut if isinstance(cut, dict) else {}),
                                                        "result": "budget_exhausted",
                                                        "termination_reason": cut_reason(exc),
                                                        "execution": dict(exc.details)})
    report = checked.result.get("execution")
    if unavailable is not None and isinstance(report, dict):
        report["native_unavailable"] = unavailable
    return checked


def run_guided_walk(
    model: Path,
    sorts: str,
    theory: str,
    pattern: Mapping[str, Any],
    *,
    seconds: float,
    seed: int,
    steps: int,
    setup: Path | None = None,
    project_root: Path | None = None,
    invariants: str = "",
) -> dict[str, Any]:
    """Run a checker-owned pattern file and a bounded walk on the chosen instance."""
    from . import module_cache
    from .inductive import materialize_model
    from .validation import agent_setup, with_setup

    root = (project_root or repository_root()).expanduser().resolve()
    imports = ("import VeilRefinement.GuidedWalk",)
    with tempfile.TemporaryDirectory(prefix="inveil-guided-walk-") as work:
        staged = Path(work) / model.name
        pattern_file = Path(work) / "pattern.json"
        pattern_file.write_text(json.dumps(pattern, ensure_ascii=False), encoding="utf-8")
        staged.write_text(materialize_model(model, invariants=invariants, print_counterexamples=False,
                                            check=with_setup(agent_setup(setup), REFINEMENT_MARKER)), encoding="utf-8")
        # The prelude supplies enumerations only to windowed executable checks.
        staged.write_text(bundle_sources([staged], extra_imports=imports, prelude=WINDOW_PRELUDE, prelude_after=0),
                          encoding="utf-8")
        command = (f"#guided_walk {sorts} {theory} {_lean_string(str(pattern_file))} "
                   f"(seed := {seed}) (maxSteps := {steps}) (timeLimit := 0)")
        with native_output(root) as write:
            options, unavailable = _execution_options(root, execution_mode(), write=write)
            options.append(("veil.violationIsError", "false"))
            checked = _run_bundle(
                staged, None, command, name=SAFETY_CHECK_NAME, mode="guided", project_root=root,
                timeout=max(1, math.ceil(seconds)), search_seconds=seconds, keep_source=None,
                extra_imports=imports, options=tuple(options), deadline=True,
                outputs=(write,) if write is not None else (),
                prepare=lambda end, native: module_cache.prepare_model(
                    staged, root=root, end=end, marker=REFINEMENT_MARKER, native=native, extra_imports=imports))
    report = checked.result.get("execution")
    if unavailable is not None and isinstance(report, dict):
        report["native_unavailable"] = unavailable
    return checked.result


#: The longest JSON input a replay reads.
MAX_REPLAY_BYTES = 64 * 1024 * 1024


def run_refinement_replay(
    refinement_source: Path,
    *,
    models: list[Path] | None = None,
    setup: Path | None = None,
    name: str,
    config: str | None = None,
    trace: Any = None,
    realise: Any = None,
    search_seconds: float = 0,
    project_root: Path | None = None,
    timeout: int = LEAN_RUN_SECONDS,
) -> RefinementCheckResult:
    """Replay ``trace`` (a recorded counterexample's trace JSON) on refinement
    ``name``'s concrete instance and read the refinement obligation along it
    (`Replay.refinement`); or, given ``realise``, an abstract counterexample's
    trace, realise it in the concrete instance for ``search_seconds``
    (`Replay.realise`). Interpreted, once: no search. Each input is untrusted;
    Lean validates it step by step (`Replay.replay`)."""

    if (trace is None) == (realise is None):
        raise ValueError("give one of a trace to replay or an abstract trace to realise")
    refused = _command_problems(name, config)
    if refused:
        raise VeilRunnerError("refused to replay: " + "; ".join(refused))
    text = json.dumps(trace if trace is not None else realise)
    if len(text) > MAX_REPLAY_BYTES:
        raise VeilRunnerError(f"replay input exceeds {MAX_REPLAY_BYTES} bytes")
    command, kind = (("#replay_refinement", "refinement_replay") if trace is not None
                     else ("#realise_abstract_trace", "realisation"))
    with tempfile.TemporaryDirectory(prefix="inveil-replay-") as work:
        source = Path(work) / "input.json"
        source.write_text(text, encoding="utf-8")
        line = f"{command} {name}" + (f" {config}" if config else "") + f" {_lean_string(str(source))}"
        if realise is not None:
            line += f" {max(1, round(search_seconds * 1000))}"
        return _run_bundle(refinement_source, models, line, name=name, mode="replay",
                           project_root=(project_root or repository_root()).expanduser().resolve(),
                           timeout=timeout, keep_source=None, kind=kind, setup=setup, windowed=True)


#: The InVeil modules a check of a model may import besides `VeilRefinement`: a native checker links
#: their object files, which a confined check cannot build, so `warm_native` builds them first.
NATIVE_LINKED = ("VeilHarness", "VeilRefinement.TLA", "VeilRefinement.TLA.FinSet", "VeilRefinement.TLA.FinSetOfTSet",
                 "VeilRefinement.TLA.FinSetMembers", "VeilRefinement.TLA.FinMap")

#: A purpose-built switch array with an ignored annotation bit. This warms
#: native imports and exercises a mapped step and a stutter without a target model.
NATIVE_PROBE = "import VeilRefinement\n" + "".join(f"import {m}\n" for m in NATIVE_LINKED) + """

open Veil.ModelChecker.Refinement

veil module ProbeAbstract
type entry
relation active : entry → Bool
#gen_state
after_init { active E := false }
action Flip (e : entry) { active e := ¬ active e }
#gen_spec
#register_module
end ProbeAbstract

veil module ProbeConcrete
type entry
relation marked : entry → Bool
relation annotated : entry → Bool
#gen_state
after_init {
  marked E := false
  annotated E := false
}
action Toggle (e : entry) { marked e := ¬ marked e }
action Annotate (e : entry) { annotated e := ¬ annotated e }
#gen_spec
#register_module
end ProbeConcrete

refinement ProbeRefinement : ProbeConcrete.Two { entry := Fin 2 } {} => ProbeAbstract.Two { entry := Fin 2 } {} {
  state_map c => { active := c.marked }
}

def probeConfig : Config := { actionMap := [(`Toggle, .action `Flip), (`Annotate, .stutter)] }
"""


def prepare_native(*, project_root: Path | None = None, timeout: int = LEAN_RUN_SECONDS) -> RefinementCheckResult:
    """Check `NATIVE_PROBE` natively. The first native check builds the object
    files of the modules every checker links (a minute or so); this does it
    ahead of the checks (at setup, say), and its result's ``execution`` says
    whether native checks work here (``mode``) and if not, why."""

    from .lean_sandbox import unconfined

    with tempfile.TemporaryDirectory(prefix="inveil-native-") as work, unconfined():
        source = Path(work) / "NativeProbe.lean"
        source.write_text(NATIVE_PROBE, encoding="utf-8")
        return run_refinement_check(source, name="ProbeRefinement", config="probeConfig",
                                    project_root=project_root, timeout=timeout, execution="native")


#: Object files and hashes recorded after a successful native probe for this toolchain.
NATIVE_PREPARED = "prepared.json"


def _native_objects(root: Path) -> list[list[Any]]:
    """The object files of the checkout's and its packages' modules, which every
    native checker links, by path, modification time and size; and each
    module's C hash (``.c.hash``), which an ordinary build rewrites when the
    module changes but its object file is not rebuilt with it, so a stale
    object no longer matches."""

    found = []
    for ir in (root / ".lake/build/ir", *(root / ".lake/packages").glob("*/.lake/build/ir")):
        for path in ir.rglob("*"):
            if path.name.endswith((".o", ".o.export", ".o.noexport")):
                info = path.stat()
                found.append([str(path.relative_to(root)), info.st_mtime_ns, info.st_size])
            elif path.name.endswith(".c.hash"):
                found.append([str(path.relative_to(root)), path.read_text(encoding="utf-8").strip()])
    return sorted(found)


def record_native_setup(root: Path, marker: Path | None = None) -> None:
    """Let subsequent checker sessions reuse a successful native probe."""
    with suppress(OSError):
        if marker is None:
            cache, _ = native_build_dir(root)
            if cache is None:
                return
            marker = native_cache(root, cache) / NATIVE_PREPARED
        marker.write_text(json.dumps(_native_objects(root)), encoding="utf-8")


def warm_native(root: Path | None = None, *, timeout: int = LEAN_RUN_SECONDS) -> str | None:
    """Build what every native checker links (`prepare_native`), unconfined,
    unless it was built for this checkout's toolchain (`native_cache`) and its
    object files are as they were then: a confined or sandboxed check cannot
    build it, and the first check that finds it missing would build it in its
    own compile time. None when native checks run here, or are turned off;
    otherwise why not (checks then run interpreted)."""

    root = repository_root() if root is None else root
    if execution_mode() == "interpreted":
        return None
    cache, why = native_build_dir(root)
    if cache is None:
        return why
    try:
        marker = native_cache(root, cache) / NATIVE_PREPARED
        with suppress(OSError, ValueError):
            if json.loads(marker.read_text(encoding="utf-8")) == _native_objects(root):
                return None
        result = prepare_native(project_root=root, timeout=timeout)
    except NativeUnavailableError as exc:
        return exc.reason
    except (VeilRunnerError, OSError) as exc:
        return str(exc)
    execution = result.result.get("execution")
    execution = execution if isinstance(execution, dict) else {}
    if not (result.holds and execution.get("mode") == "native"):
        return str(execution.get("build_error") or execution.get("native_error") or result.result.get("reason")
                   or f"the native probe ended {result.status}")
    record_native_setup(root, marker)
    return None


def run_bmc_check(
    refinement_source: Path,
    *,
    models: list[Path] | None = None,
    setup: Path | None = None,
    name: str,
    depth: int,
    query_timeout: int | None = None,
    project_root: Path | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
) -> RefinementCheckResult:
    """Symbolic bounded check of the ``symbolic_refinement`` called ``name``.

    It covers every size of the models' sorts, along concrete executions of up
    to ``depth`` steps, checking depths ``0..depth`` in order; ``unknown`` (a
    solver timeout) is never a pass.
    """

    if depth < 0:
        raise ValueError("BMC depth must be non-negative")
    refused = _command_problems(name, None)
    if refused:
        raise VeilRunnerError("refused to run the refinement check: " + "; ".join(refused))
    command = f"#check_refinement_bmc {name} (depth := {depth})"
    if query_timeout is not None:
        command += f" (timeout := {query_timeout})"
    return _run_bundle(
        refinement_source, models, command, name=name, mode="bmc",
        project_root=project_root, timeout=timeout, keep_source=keep_source,
        extra_imports=("import VeilRefinement.Symbolic",),
        kind="refinement_bmc", deadline=True, setup=setup,
    )


def run_transfer_check(
    refinement_source: Path,
    *,
    models: list[Path] | None = None,
    setup: Path | None = None,
    name: str,
    classify_depth: int = 4,
    query_timeout: int | None = None,
    project_root: Path | None = None,
    timeout: int = LEAN_RUN_SECONDS,
    keep_source: Path | None = None,
) -> RefinementCheckResult:
    """Check that the abstract safety clauses, read through the projection, imply
    the concrete ones: one query per state, for every size of the sorts.

    A failing clause is classified by bounded reachability in the concrete
    model, up to ``classify_depth`` steps: reachable means the concrete model
    violates it; otherwise the concrete proof needs one more representation fact.
    """

    if classify_depth < 0:
        raise ValueError("classify depth must be non-negative")
    refused = _command_problems(name, None)
    if refused:
        raise VeilRunnerError("refused to run the refinement check: " + "; ".join(refused))
    command = f"#check_refinement_transfer {name} (classify_depth := {classify_depth})"
    if query_timeout is not None:
        command += f" (timeout := {query_timeout})"
    return _run_bundle(
        refinement_source, models, command, name=name, mode="transfer",
        project_root=project_root, timeout=timeout, keep_source=keep_source,
        extra_imports=("import VeilRefinement.Symbolic",),
        kind="refinement_transfer", deadline=True, setup=setup,
    )


def run_auto_check(common: list[Path], checks: list[CheckSpec], *,
                   observation_paths: tuple[ObservationPath, ...] = (), verdict: str | None = None,
                   timeout: int = LEAN_RUN_SECONDS, project_root: Path | None = None,
                   keep_source: Path | None = None, progress_file: Path | None = None,
                   concurrent: bool = False,
                   overrides: Mapping[str, Sequence[str]] | None = None,
                   minimums: Mapping[str, int] | None = None, coverage_stall_ms: int = 0,
                   walk_ceiling_ms: int = 0, setup: Path | None = None) -> RefinementCheckResult:
    """Import checked declarations once, using ephemeral modules when caching is off.

    The ``observation_paths`` index the enumeration of one instance, the
    ``verdict`` check's: only that check replays them. With ``concurrent``,
    bmc runs beside the walk workers after the bfs steps when it can
    (`_sequential_reason`), ending where the sequential schedule would
    (`refinement_budget.BMC_UNTIL`).
    A step may set ``overrides`` over its Config, and a walk gets at least its ``minimums``
    (milliseconds) of the session when they fit (``walkShare``), and at most
    ``walk_ceiling_ms`` (``refinement.walkCeilingMs``; 0: no ceiling). A walk
    stops once ``coverage_stall_ms`` took no new (action, observed class) pair
    (``refinement.coverageStallMs``; 0: never). A ``verdict`` step that gives
    no verdict ends the session (``incomplete``)."""
    from . import module_cache

    root = (project_root or repository_root()).resolve()
    with tempfile.TemporaryDirectory(prefix="inveil-auto-state-") as work, native_output(root) as write:
        checked = _run_auto_check(common, checks, observation_paths=observation_paths, verdict=verdict,
            timeout=timeout,
            project_root=project_root, keep_source=keep_source,
            progress_file=progress_file or Path(work) / "progress.json", concurrent=concurrent,
            overrides=overrides or {}, minimums=minimums or {},
            coverage_stall_ms=coverage_stall_ms, walk_ceiling_ms=walk_ceiling_ms,
            declaration_cache=None if module_cache.enabled() else Path(work) / "declarations", write=write,
            setup=setup)
        note_partial(checked.result, setup, common)
        return checked


def _run_auto_check(common: list[Path], checks: list[CheckSpec], *,
                   observation_paths: tuple[ObservationPath, ...] = (), verdict: str | None = None,
                   timeout: int = LEAN_RUN_SECONDS, project_root: Path | None = None,
                   keep_source: Path | None = None, progress_file: Path | None = None,
                   concurrent: bool = False,
                   overrides: Mapping[str, Sequence[str]] | None = None, minimums: Mapping[str, int] | None = None,
                   coverage_stall_ms: int = 0, walk_ceiling_ms: int = 0,
                   declaration_cache: Path | None = None, write: Path | None = None,
                   setup: Path | None = None) -> RefinementCheckResult:
    from . import module_cache
    from .refinement_budget import (
        DEFAULT_BMC_DEPTH,
        LEAN_REPORT_SECONDS,
        compilation_end,
        compilation_seconds,
        compile_deadline_ms,
        lean_seconds,
        search_deadline_ms,
    )

    assert progress_file is not None
    started = time.monotonic()
    work_seconds = lean_seconds(timeout)
    compile_cap = compilation_seconds()
    compile_end = compilation_end(started, compile_cap)
    search_started = progress_file.parent / "search.started"
    search_started.unlink(missing_ok=True)
    root = (project_root or repository_root()).resolve()
    resolve_veil_root()
    options, unavailable = _execution_options(root, execution_mode(), write=write)
    workers = int(dict(options).get("refinement.workers", "1"))
    sequential_reason = _sequential_reason(concurrent, dict(options).get("refinement.execution"), workers, checks)
    concurrent = sequential_reason is None
    options += [("refinement.deadline", str(search_deadline_ms())),
                ("refinement.searchStartedFile", _lean_string(str(search_started))),
                ("refinement.compileDeadline", str(compile_deadline_ms(compile_end)))]
    if coverage_stall_ms:
        options += [("refinement.coverageStallMs", str(coverage_stall_ms))]
    if walk_ceiling_ms:
        options += [("refinement.walkCeilingMs", str(walk_ceiling_ms))]
    if progress_file is not None:
        progress_file.write_text(json.dumps({"phase": "elaborating declarations", "steps": []}), encoding="utf-8")
        options += [("refinement.progressFile", _lean_string(str(progress_file)))]
    try:
        prepared, contexts = module_cache.prepare_auto(common, [(check.name, check.source) for check in checks],
            root=root, end=compile_end, marker=REFINEMENT_MARKER,
            native=dict(options).get("refinement.execution") != '"interpreted"', cache=declaration_cache,
            setup=setup, prelude=WINDOW_PRELUDE)
    except module_cache.DeclarationError as exc:
        return RefinementCheckResult(name="auto", mode="auto", result=exc.result(), stdout=str(exc), stderr="")
    lines = [prepared.text, *(f"set_option {key} {value}" for key, value in options),
             f"#refinement_session_begin {round((work_seconds - LEAN_REPORT_SECONDS) * 1000)} {len(checks)}"]
    if verdict is not None and any(check.name == verdict for check in checks):
        # A verdict step that gives no verdict ends the session (`incomplete`).
        lines.append(f"#refinement_session_verdict {_lean_string(verdict)}")
    if not any(check.mode == "bmc" for check in checks):
        lines.append("#refinement_session_no_bmc")
    if concurrent:
        lines.append("#refinement_parallel_begin")
    fence = Fence.new()
    release_file = progress_file.parent / f"bmc-finished-{fence.nonce}"
    reused = json.loads(os.environ.get("INVEIL_BMC_REUSE", "{}"))
    for index, check in enumerate(checks):
        later = checks[index + 1:]
        if check.mode == "bmc" and check.name in reused:
            previous = reused[check.name]
            reused_result = {**previous['result'], 'reused_from': previous['run_id']}
            reused_result['execution'] = {'mode': 'reused_unknown', 'search_ms': 0}
            lines.append(f'#refinement_session_reuse {_lean_string(check.name)} '
                         f'{_lean_string(json.dumps(reused_result))}')
            continue
        if check.mode == "bmc":
            refused = _command_problems(check.declaration or "", None)
            if refused:
                raise VeilRunnerError("refused auto check: " + "; ".join(refused))
            depth = check.depth if check.depth is not None else DEFAULT_BMC_DEPTH
            command = f"#check_refinement_bmc {check.declaration} (depth := {depth})"
        else:
            command = _finite_command(check.declaration or "", check.config, mode=check.mode,
                                      time_limit=timeout,
                                      observation_paths=observation_paths if check.name == verdict else (),
                                      overrides=(overrides or {}).get(check.name, ()))
        context = f'#with_refinement_context {_lean_string(contexts[check.name])} in '
        contextual = context + command
        if check.mode == "walk":
            # A walk that checks nothing an earlier bfs step does not is not run
            # once that bfs explored every reachable state (`Session.exhaustiveCover`):
            # Lean decides whether the two define the same check.
            walk_config = _config_term(check.config, mode="walk", time_limit=timeout,
                                       overrides=(overrides or {}).get(check.name, ())) or "({})"
            for earlier in checks[:index]:
                if _walk_may_be_covered_by(check, earlier):
                    bfs_config = _config_term(earlier.config, observation_paths=observation_paths
                                              if earlier.name == verdict else (),
                                              overrides=(overrides or {}).get(earlier.name, ())) or "({})"
                    lines.append(context + f'#refinement_session_covered_by {_lean_string(check.name)} '
                                 f'{_lean_string(earlier.name)} {check.declaration} {earlier.declaration} '
                                 f'{walk_config} {bfs_config}')
        if concurrent and check.mode == "bmc":
            lines.append(f'#refinement_parallel_bmc {_lean_string(check.name)} '
                         f'{_lean_string(str(release_file))} 1 in {contextual}')
        elif concurrent and check.mode == "walk":
            lines.append(f'#refinement_parallel_walk {_lean_string(check.name)} {workers} '
                         f'{1 + sum(c.mode == "walk" for c in later)} {_minimums(check, later, minimums)} '
                         f'in {contextual}')
        else:
            lines.append(f'#refinement_session_step {_lean_string(check.name)} {_lean_string(check.mode)} '
                         f'{len(later)} {sum(c.mode == "walk" for c in later)} '
                         f'{_minimums(check, later, minimums)} in {contextual}')
    with tempfile.TemporaryDirectory(prefix="inveil-auto-") as work:
        output = Path(work) / "result.txt"
        lines.append(f'#refinement_parallel_result {_lean_string(fence.begin)} {_lean_string(fence.end)} '
                     f'{_lean_string(str(output))}' if concurrent else fence.wrap("#refinement_session_result"))
        text = "\n".join(lines) + "\n"
        source = Path(work) / "Auto.lean"
        source.write_text(text, encoding="utf-8")
        if keep_source is not None:
            keep_source.parent.mkdir(parents=True, exist_ok=True)
            keep_source.write_text(text, encoding="utf-8")
        launch = time.monotonic()
        # Preparing Lean's setup is compilation: it comes out of the compilation allowance.
        argv, environment = lean_command(source, root=root, env=prepared.env,
                                         timeout=max(1, math.ceil(compile_end - launch)))
        compile_left = max(0., compile_end - time.monotonic())
        completed = run_command(argv, cwd=root,
                                timeout=max(1, math.ceil(compile_left + work_seconds)),
                                compile_timeout=compile_left, search_started=search_started,
                                env=environment, confine=[Path(work), progress_file.parent,
                                                          *((write,) if write is not None else ())],
                                memory_limit=memory_guard.budget())
        # Lean captures command stdout until asynchronous elaboration finishes.
        # A concurrent session may exit early to interrupt CVC5; its final
        # report lives in this per-call private directory, with the same nonce.
        reported = output.read_text(encoding="utf-8") if concurrent and output.is_file() else completed.stdout
        results, unbelievable = fenced_results(reported, fence, "refinement_auto")
        first_search_line = text[:text.index("#refinement_session_begin")].count("\n") + 1
        broken = _errors_before(completed.stdout, first_search_line)
        if broken or unbelievable or not results:
            result: dict = {"error": "auto check did not produce a trusted session result",
                            "lean_errors": list(broken), "detail": unbelievable or completed.stdout[-4000:]}
        else:
            result = results[0]
        session_ms = int(result.get("elapsed_ms", 0))
        session_compile = int(result.get("compile_ms", 0))
        import_ms = max(0, round((time.monotonic() - launch) * 1000) - session_ms - session_compile)
        metadata = prepared.metadata()
        execution: dict[str, Any] = {"elaboration_ms": metadata["elaboration_ms"] + import_ms,
                     "native_build_ms": metadata["native_build_ms"] + session_compile, "cache": metadata,
                     "search_ms": session_ms,
                     "compile_limit_seconds": compile_cap, "search_budget_seconds": work_seconds - LEAN_REPORT_SECONDS,
                     "wall_ms": round((time.monotonic() - started) * 1000)}
        if unavailable:
            execution["native_unavailable"] = unavailable
        result["execution"] = execution
        result["scheduling"] = "concurrent" if concurrent else "sequential"
        if sequential_reason is not None:
            result["sequential_reason"] = sequential_reason
        for index, step in enumerate(result.get("steps", [])):
            inner = step.get("result")
            if not isinstance(inner, dict):
                continue  # still running when the session ended: no result to annotate
            if no_search_evidence(inner):
                inner.update(result="budget_exhausted", coverage=0)
            run_execution = inner.get("execution")
            if not isinstance(run_execution, dict):
                run_execution = {}
                inner["execution"] = run_execution
            # Bmc and the walks run beside each other in a concurrent session;
            # `concurrent_with` names the steps a run actually overlapped.
            run_execution["concurrent"] = concurrent and step.get("mode") in ("bmc", "walk")
            run_execution.setdefault("workers", inner.get("workers", 1))
            run_execution.update(elaboration_ms=execution["elaboration_ms"] if index == 0 else 0,
                                 shared_elaboration_ms=execution["elaboration_ms"],
                                 search_ms=0 if step.get("reused") else
                                     inner.get("elapsed_ms", inner.get("time_ms", step.get("search_ms"))),
                                 native_build_ms=run_execution.get("build_ms", 0)
                                     + (metadata["native_build_ms"] if index == 0 else 0))
        steps = result.get("steps", [])
        if result.get("result") == "no_violation_found" and steps and all(map(_step_without_evidence, steps)):
            result.update(result="budget_exhausted", coverage=0)
        return RefinementCheckResult(name="auto", mode="auto", result=result,
                                      stdout=completed.stdout, stderr=completed.stderr, retained_source=keep_source)


def _walk_may_be_covered_by(walk: CheckSpec, bfs: CheckSpec) -> bool:
    """Whether ``bfs`` may cover ``walk``: a bfs step before it, from the same
    source. Lean decides whether they define the same check
    (`#refinement_session_covered_by`): refinement declarations equal but for
    their names, the same action map, no action limit and the walk's
    observation paths among the bfs's. Only then, once the bfs explored every
    reachable state, can the walk reach no state and take no step the bfs did
    not check.

    Only an identical instance covers a walk. A smaller one is not covered by
    a larger one, nor a larger by a smaller: a smaller instance's executions
    need not be executions of a larger one (a guard over all nodes, a quorum
    computed from a size, a theory table indexed by size), so a walk there can
    still find what the bfs cannot."""

    return bfs.mode == "bfs" and walk.mode == "walk" and bfs.source.resolve() == walk.source.resolve()


def _sequential_reason(requested: bool, execution: str | None, workers: int,
                       checks: Sequence[CheckSpec]) -> str | None:
    """Why an auto check runs its steps one after another, or None when bmc runs
    beside the walk workers: that needs native execution, more than one worker
    (bmc takes one) and a walk to run beside."""

    if not requested:
        return "not_requested"
    if execution == '"interpreted"':
        return "interpreted"
    if workers <= 1:
        return "single_worker"
    if not any(check.mode == "walk" for check in checks):
        return "no_walk_declared"
    return None


def _minimums(check: CheckSpec, later: Sequence[CheckSpec], minimums: Mapping[str, int] | None) -> str:
    """A walk step's minimum share and the later walks' together, in
    milliseconds: what ``walkShare`` splits the session with (0 0: an even split)."""

    if check.mode != "walk" or not minimums:
        return "0 0"
    return f"{minimums.get(check.name, 0)} {sum(minimums.get(c.name, 0) for c in later if c.mode == 'walk')}"


def _step_without_evidence(step: Mapping[str, Any]) -> bool:
    """Whether one step of an auto session searched nothing: skipped for want
    of budget, ended with no result, or stopped (by its budget, or cancelled)
    before it explored anything (`no_search_evidence`). A walk skipped because
    an exhaustive search covered its instance (``covered_by``) is covered."""

    if step.get("state") == "skipped":
        return not step.get("covered_by")
    inner = step.get("result") or {}
    if inner.get("result") is None:
        return inner.get("error") is None  # no result (still running when the session ended)
    if inner.get("result") == "cancelled":
        return no_search_evidence({**inner, "result": "budget_exhausted"})
    return no_search_evidence(inner)


def _command_problems(name: str, config: str | None) -> list[str]:
    """Why the declaration name or Config term (from ``inference.json``,
    which the agent writes) cannot go into the fenced check command: inside
    the fence, a second command would print where only the check's report
    is read."""

    problems = [] if _DECLARATION.fullmatch(name) else [f"`{name[:48]}` is not a declaration name"]
    if config is not None:
        if "\n" in config or "\r" in config:
            problems.append("the refinement Config term must be on one line")
        problems += forbidden(config, "the refinement Config term")
    return problems


def run_refinement_sizes(refinement_source: Path, *, models: list[Path] | None, name: str, concrete: str,
                         abstract: str, timeout: int = LEAN_RUN_SECONDS,
                         setup: Path | None = None) -> dict[str, Any]:
    """The sizes of the instances ``#refinement_criterion name : concrete =>
    abstract`` declares in ``refinement_source`` (`#refinement_sizes`): each
    sort's cardinality and each state field's domain and codomain
    cardinalities, on both sides. Nothing is searched."""

    for module in (name, concrete, abstract):
        if not _DECLARATION.fullmatch(module):
            raise VeilRunnerError(f"`{module[:48]}` is not a declaration name")
    return _run_bundle(refinement_source, models, f"#refinement_sizes {name} : {concrete} => {abstract}",
                       name=name, mode="sizes", project_root=None, timeout=timeout, keep_source=None,
                       kind="refinement_sizes", setup=setup, windowed=True).result


def _run_bundle(
    refinement_source: Path,
    models: list[Path] | None,
    command: str,
    *,
    name: str,
    mode: str,
    project_root: Path | None,
    timeout: int,
    keep_source: Path | None,
    extra_imports: tuple[str, ...] = (),
    kind: str | None = None,
    options: tuple[tuple[str, str], ...] = (),
    deadline: bool = False,
    outputs: tuple[Path, ...] = (),
    progress_file: Path | None = None,
    prepare: Callable[[float, bool], PreparedSources | None] | None = None,
    setup: Path | None = None,
    windowed: bool = False,
    search_seconds: float | None = None,
) -> RefinementCheckResult:
    """``windowed``: an explicit check, whose source declares the windowed
    enumerations (`WINDOW_PRELUDE`) after its concrete model."""
    with tempfile.TemporaryDirectory(prefix="inveil-search-clock-") as work:
        search_started = Path(work) / "started"
        if progress_file is not None:
            search_started = progress_file.parent / "search.started"
            search_started.unlink(missing_ok=True)
        checked = _run_bundle_inner(refinement_source, models, command, name=name, mode=mode,
            project_root=project_root, timeout=timeout, keep_source=keep_source, extra_imports=extra_imports,
            kind=kind, options=options, deadline=deadline, search_started=search_started,
            outputs=(search_started.parent, *outputs), prepare=prepare, setup=setup, windowed=windowed,
            search_seconds=search_seconds)
        note_partial(checked.result, setup, models or ())
        return checked


def _run_bundle_inner(
    refinement_source: Path,
    models: list[Path] | None,
    command: str,
    *,
    name: str,
    mode: str,
    project_root: Path | None,
    timeout: int,
    keep_source: Path | None,
    extra_imports: tuple[str, ...] = (),
    kind: str | None = None,
    options: tuple[tuple[str, str], ...] = (),
    deadline: bool = False,
    search_started: Path,
    outputs: tuple[Path, ...] = (),
    prepare: Callable[[float, bool], PreparedSources | None] | None = None,
    setup: Path | None = None,
    windowed: bool = False,
    search_seconds: float | None = None,
) -> RefinementCheckResult:
    """Run ``command`` after the bundled sources, under the Lean ``options``
    (name, value). With ``deadline``, start a relative search allocation after
    preparation, under the shared compilation and reporting bounds. A finite
    search (bfs, walk) that runs past its own deadline is stopped once its
    reporting margin is spent too (its time limit, from its start); a
    symbolic one keeps the unused compilation allowance, since its encoding
    between solver calls does not look at the deadline. ``search_seconds``
    gives the search allocation directly, before reporting reserves.
    A `VeilTimeoutError`
    says how long preparation took (`run_command` says the rest).

    Without ``models``, ``prepare`` (given the end of the compilation
    allowance, and whether the run is native) caches what precedes the
    command instead, when the module cache is on; None: it cannot."""

    from . import module_cache
    from .refinement_budget import (
        LEAN_REPORT_SECONDS,
        compilation_end,
        compilation_seconds,
        compile_deadline_ms,
        lean_seconds,
        report_margin,
        search_deadline_ms,
    )

    started = time.monotonic()
    compile_cap = compilation_seconds()
    compile_end = compilation_end(started, compile_cap)
    work_seconds = (lean_seconds(timeout) if search_seconds is None
                    else max(0.001, search_seconds) + LEAN_REPORT_SECONDS)
    source = refinement_source.expanduser().resolve()
    if not source.is_file():
        raise VeilRunnerError(f"refinement source not found: {source}")
    root = (project_root or repository_root()).expanduser().resolve()
    resolve_veil_root()  # fail early with a clear message

    text = source.read_text(encoding="utf-8")
    try:
        # A line comment at code level, at most one (`lean_policy.marker_span`).
        marked = marker_span(text, REFINEMENT_MARKER, source.name) is not None
    except ValueError as exc:
        raise VeilRunnerError(str(exc)) from exc
    if deadline:
        options = (*options, ("refinement.deadline", str(search_deadline_ms())),
                   ("refinement.timeLimitMs", str(round((work_seconds - LEAN_REPORT_SECONDS) * 1000))),
                   ("refinement.compileDeadline", str(compile_deadline_ms(compile_end))),
                   ("refinement.searchStartedFile", _lean_string(str(search_started))))
        if mode in ("bmc", "transfer"):
            command = f"#with_refinement_search in {command}"
    # One line, so that an error at the command is on the line after the opening sentinel.
    command = "".join(f"set_option {option} {value} in " for option, value in options) + command
    # Only what the command prints between these sentinels is its result; the
    # agent's sources, staged before the nonce exists, cannot print them.
    fence = Fence.new()
    fenced = fence.wrap(command)
    prepared: module_cache.PreparedSources | None = None
    native = dict(options).get("refinement.execution", '"interpreted"') != '"interpreted"'
    if module_cache.enabled():
        try:
            if models:
                prepared = module_cache.prepare_sources([*models, source], root=root, end=compile_end,
                                                        marker=REFINEMENT_MARKER, native=native,
                                                        extra_imports=extra_imports, setup=setup,
                                                        prelude=WINDOW_PRELUDE if windowed else "")
            elif prepare is not None:
                prepared = prepare(compile_end, native)
        except module_cache.DeclarationError as exc:
            return RefinementCheckResult(name=name, mode=mode, result=exc.result(), stdout=str(exc), stderr="")
    if prepared is not None:
        contextual = f'#with_refinement_context "{prepared.context}" in {command}'
        if prepared.remaining_source:
            contextual = (_splice(prepared.remaining_source, fence.wrap(command), source.name)
                          or prepared.remaining_source + "\n" + fence.wrap(command))
            # The prefix restores the opens/options used by the following source.
            # A prefix-only fallback leaves the check source's own scopes intact.
            remaining_imports, contextual = _strip_imports(contextual)
            prepared = dataclasses.replace(prepared, text=prepared.text + "\n" + "\n".join(remaining_imports))
            contextual = f'#restore_refinement_context "{prepared.context}"\n' + contextual
            fenced = contextual
        else:
            fenced = fence.wrap(contextual)
    spliced = _splice(text, fenced, source.name) if marked else None
    if spliced is not None:
        source_text = spliced
        trailer = ""
    else:
        source_text = text
        trailer = fenced
    staged_parts = list(models or [])

    stage_dir = Path(tempfile.mkdtemp(prefix="inveil-refinement-"))
    retained: Path | None = None
    try:
        # The refinement declaration is bundled from its edited text, so write it
        # out first and bundle the copy.
        edited = stage_dir / source.name
        edited.write_text(source_text, encoding="utf-8")
        bundled = (prepared.text + "\n" + fenced if prepared is not None else
                   bundle_sources([*staged_parts, edited], trailer=trailer, extra_imports=extra_imports,
                                  setup=setup if staged_parts else None,
                                  prelude=WINDOW_PRELUDE if windowed and staged_parts else ""))
        staged = stage_dir / f"{source.stem}Bundle.lean"
        staged.write_text(bundled, encoding="utf-8")
        if keep_source is not None:
            keep_source.parent.mkdir(parents=True, exist_ok=True)
            keep_source.write_text(bundled, encoding="utf-8")
            retained = keep_source
        # As `lake lean`, not `lake env lean`: only its setup loads the SMT backend's native library.
        launched = time.monotonic()
        # Preparing Lean's setup is compilation: it comes out of the compilation allowance.
        argv, environment = lean_command(staged, root=root, env=prepared.env if prepared is not None else None,
                                         timeout=max(1, math.ceil(compile_end - launched)))
        compile_left = max(0., compile_end - time.monotonic())
        run_timeout = max(1, math.ceil(compile_left + work_seconds))
        try:
            completed = run_command(argv, cwd=root, timeout=run_timeout,
                                    compile_timeout=compile_left, search_started=search_started,
                                    # From its start, a search gets the check's whole time
                                    # limit: Lean's deadline, then its reporting margin.
                                    search_timeout=work_seconds + report_margin(timeout)
                                    if deadline and mode in ("bfs", "walk", "guided", "abstract_model") else None,
                                    env=environment, confine=[stage_dir, *outputs],
                                    memory_limit=memory_guard.budget())
        except VeilTimeoutError as exc:
            cached = prepared.metadata() if prepared is not None else {}
            # Lean's time before its search started: elaboration, and a native build before a native search.
            before_search = exc.details.get("search_started_ms", exc.details["run_ms"])
            exc.details.update(preparation_ms=round((launched - started) * 1000),
                               elaboration_ms=cached.get("elaboration_ms", 0) + before_search,
                               native_build_ms=cached.get("native_build_ms", 0),
                               compile_limit_seconds=compile_cap,
                               search_budget_seconds=work_seconds - LEAN_REPORT_SECONDS)
            raise
        # Other checks in the same bundle print their own kinds of result.
        results, unbelievable = fenced_results(completed.stdout, fence, kind)
        # An error above the check command means the models or declarations did
        # not elaborate: Lean skips the broken declaration (a safety clause, say)
        # and the check would otherwise report on a model that is not the one
        # written. Errors at the command itself are how it reports a violation.
        command_line = bundled[: bundled.index(fence.opening)].count("\n") + 2
        broken = _errors_before(completed.stdout, command_line)
        result: dict[str, Any]
        if broken:
            result = {
                "error": f"the bundled sources for {name} do not elaborate",
                "lean_errors": list(broken),
            }
        elif mode == "guided" and (errors := _errors_in(fence.window(completed.stdout) or "")):
            result = {"error": "the guided walk could not run", "lean_errors": list(errors)}
        elif mode == "abstract_model" and (errors := _errors_in(fence.window(completed.stdout) or "")):
            result = {"error": f"the safety search of {name} could not run", "lean_errors": list(errors)}
        elif unbelievable is not None:
            result = {
                "error": f"refinement checker result for {name} cannot be trusted: {unbelievable}",
                "detail": (completed.stdout + "\n" + completed.stderr).strip()[:4000],
            }
        elif not results:
            detail = (completed.stdout + "\n" + completed.stderr).strip()
            result = {
                "error": f"refinement checker produced no result for {name}",
                "detail": detail[:4000],
            }
        else:
            result = results[0]
        # A safety search's result is the model checker's own, with its own time cut.
        if mode != "abstract_model" and no_search_evidence(result):
            result.update(result="budget_exhausted", coverage=0)
        execution = result.setdefault("execution", {})
        if isinstance(execution, dict):
            execution.update(compile_limit_seconds=compile_cap,
                             search_budget_seconds=work_seconds - LEAN_REPORT_SECONDS)
            cached = prepared.metadata() if prepared is not None else {}
            if cached:
                execution["cache"] = cached
            search_ms = result.get("elapsed_ms", result.get("time_ms", 0))
            runtime_ms = round((time.monotonic() - launched) * 1000)
            execution["elaboration_ms"] = cached.get("elaboration_ms", 0) + max(
                0, runtime_ms - execution.get("wall_ms", search_ms))
            execution["native_build_ms"] = cached.get("native_build_ms", 0) + execution.get("build_ms", 0)
            execution["search_ms"] = search_ms
            execution["run_ms"] = runtime_ms
        checked = RefinementCheckResult(
            name=name,
            result=result,
            stdout=completed.stdout,
            stderr=completed.stderr,
            retained_source=retained,
            mode=mode,
        )
        # A command that passes reports no error. One that did report an error
        # and still shows a passing result printed it from something else: an
        # error message quoting an agent-chosen name, say.
        window_errors = _errors_in(fence.window(completed.stdout) or "")
        if checked.holds and window_errors:
            checked = RefinementCheckResult(
                name=name,
                result={"error": f"the check of {name} reported a pass alongside errors",
                        "lean_errors": list(window_errors)},
                stdout=completed.stdout,
                stderr=completed.stderr,
                retained_source=retained,
                mode=mode,
            )
        return checked
    finally:
        shutil.rmtree(stage_dir, ignore_errors=True)


def render_result(result: RefinementCheckResult) -> str:
    return json.dumps(result.to_object(), indent=2, sort_keys=True) + "\n"
