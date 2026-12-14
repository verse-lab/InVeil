"""Evidence that a benchmark protocol's safety property actually holds.

A protocol is only a usable inference benchmark if its safety property is true.
``#check_invariants`` cannot tell you that: it reports ``not_inductive`` both for
a correct protocol whose invariant needs strengthening — the interesting case —
and for a protocol that is simply broken. Both pipelines would then spend their
whole budget chasing something unprovable, and the run would be recorded as
"neither arm converged" rather than "the benchmark was wrong".

So every benchmark protocol carries a *validation profile*: a finite
``#model_check`` over the concrete model with **no candidate invariants
spliced in**, which enumerates reachable states and reports an actual safety
violation if one exists. It runs in ``interpreted`` mode (no background
compilation), and ``#harness_model_check_result`` from ``VeilHarness`` prints the
checker's result with its per-action statistics, which the infoview summary
omits.

This is evidence, not proof. An exhaustive search at a finite instantiation says
the property holds at that size; it says nothing about larger ones. That is
still the right bar for accepting a benchmark, because the failure it rules out
— a protocol nobody can prove because it is false — shows up at small sizes
almost every time.
"""

from __future__ import annotations

import itertools
import json
import math
import re
import shutil
import subprocess
import tempfile
import time
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import memory_guard
from .inductive import execution_source, materialize_model
from .lake_setup import lean_command
from .lean import (
    Fence,
    VeilRunnerError,
    VeilTimeoutError,
    build_harness,
    repository_root,
    resolve_veil_root,
    run_command,
)
from .lean_policy import header_imports
from .refinement_budget import compilation_end, search_deadline_ms

#: The line ``#harness_model_check_result`` prints before the result JSON.
RESULT_PREFIX = "Model check result: "

#: A ``#model_check`` that names no mode; headless runs pin it to ``interpreted``.
_MODEL_CHECK = re.compile(r"#model_check(?![_\w])(?!\s+(?:interpreted|compiled)\b)")
_ANY_MODEL_CHECK = re.compile(r"#model_check(?![_\w])")


def headless_profile(profile_text: str, fence: Fence | None = None, *, omit_empty_theory: bool = False) -> str:
    """The profile as run headlessly: interpreted, each search refused before it starts on a model
    whose states it cannot tell apart (``#harness_finite_fields in``, `VeilRefinement.FiniteFields`),
    followed by the result printer (between ``fence``'s sentinels, when given).

    The default mode also compiles a native checker in the background, which a
    one-shot validation would only wait for.

    When a generated profile uses an empty theory to separate its sorts from
    model-check options, ``omit_empty_theory`` removes it after parsing so Veil
    can diagnose omitted immutable fields.
    """

    if "#model_check_quick" in profile_text:
        raise VeilRunnerError("#model_check_quick is no longer supported; write #model_check")
    if not re.search(r"#model_check(?![_\w])", profile_text):
        raise VeilRunnerError("validation profile must contain #model_check")
    printer = "#harness_model_check_result"
    pinned = _MODEL_CHECK.sub("#model_check interpreted", profile_text)
    guard = "#harness_finite_fields omit_empty_theory in" if omit_empty_theory else "#harness_finite_fields in"
    return _ANY_MODEL_CHECK.sub(f"{guard}\n#model_check", pinned) + "\n\n" + (
        fence.wrap(printer) if fence is not None else printer)


def read_setup(setup: Path | None) -> str:
    """The problem's executable setup (``concrete.setup``; the operator's), or the empty
    string when it declares none."""

    if setup is None:
        return ""
    path = setup.expanduser().resolve()
    if not path.is_file():
        raise VeilRunnerError(f"executable setup not found: {path}")
    return path.read_text(encoding="utf-8").strip()


class NotExecutable(VeilRunnerError):
    """The concrete model cannot be executed on an instance as it stands, so
    nothing was replayed or searched: ``kind`` is ``undecidable`` (an
    assumption or a clause has no `Decidable` instance there) or
    ``no_candidates`` (a pick has no candidate list)."""

    def __init__(self, kind: str, detail: str) -> None:
        super().__init__(detail)
        self.kind = kind


#: What Lean says when the executable model cannot be built, by `NotExecutable.kind`.
_NOT_EXECUTABLE = (
    ("no_candidates", re.compile(r"could not extract executable choices")),
    # `Decidable` on the message's first line or on one of its indented lines after it.
    ("undecidable", re.compile(r"failed to synthesize(?:[^\n]*\n[ \t])*?[^\n]*\bDecidable\b")),
)


def not_executable(text: str) -> str | None:
    """Why Lean's output ``text`` says the executable model cannot be built (`NotExecutable.kind`), if it does."""
    return next((kind for kind, pattern in _NOT_EXECUTABLE if pattern.search(text)), None)


def agent_setup(setup: Path | None, choices: str | None = None) -> str:
    """The agent's executable setup (``concrete.exec_setup``) as it runs
    before a search or a replay on the concrete model
    (`simulation.executable_setup`): the file's text, then ``choices`` (more
    of the same: candidate instances for a trace's own picks), each held to
    `lean_policy.agent_setup`. Empty with neither. Never the problem's setup
    (``concrete.setup``), which only an operator's validation reads (`read_setup`)."""

    from .lean_policy import agent_source
    from .simulation import executable_setup

    texts = []
    if setup is not None:
        path = setup.expanduser().resolve()
        if not path.is_file():
            raise VeilRunnerError(f"executable setup not found: {path}")
        texts.append((path.read_text(encoding="utf-8"), path.name))
    if choices is not None and choices.strip():
        texts.append((choices, "choices"))
    problems = [problem for text, name in texts for problem in agent_source(text, name, "setup")]
    if problems:
        raise VeilRunnerError(f"refused to compile (lean_policy, {len(problems)} problem(s)): " + "; ".join(problems))
    return executable_setup("\n\n".join(text.strip("\n") for text, _ in texts))


def with_setup(setup_text: str, command: str) -> str:
    """A search command as it runs on the concrete model: an executable setup
    first (the problem's in an operator's validation, `read_setup`; the agent's in every
    other run, `agent_setup`). A profile with the problem's setup runs as the
    single profile the two were split from did."""

    return f"{setup_text.strip()}\n\n{command}" if setup_text.strip() else command


def _parse_result(stdout: str) -> dict[str, Any] | None:
    """The one result payload ``#harness_model_check_result`` printed in
    ``stdout``; None when there is none, or more than one line carries one."""

    lines = [line for line in stdout.splitlines() if line.startswith(RESULT_PREFIX)]
    if len(lines) != 1:
        return None
    try:
        value = json.JSONDecoder().raw_decode(lines[0][len(RESULT_PREFIX):])[0]
    except json.JSONDecodeError:
        return None
    return value if isinstance(value, dict) else None


#: Lean prefixes diagnostics with ``file:line:col: severity:``.
_LEAN_ERROR = re.compile(r"^\S.*?:\d+:\d+: error(?:\([^)]*\))?: (?P<message>.*)$", re.MULTILINE)


def _lean_errors(stdout: str) -> tuple[str, ...]:
    return tuple(dict.fromkeys(match.group("message").strip() for match in _LEAN_ERROR.finditer(stdout)))


#: Where a message before it ends: any diagnostic's first line, a fence line (`lean.Fence`) or the result line.
_LEAN_DIAGNOSTIC = re.compile(r"^(?:\S.*?:\d+:\d+: (?:error|warning|info)(?:\([^)]*\))?: |INVEIL-[A-Z]+-|"
                              + re.escape(RESULT_PREFIX) + ")", re.MULTILINE)


def _whole_lean_errors(stdout: str) -> tuple[str, ...]:
    """Lean's errors with every line of each: a message's lines after its first (such as the fields an
    instance is missing, or the instance a class failed to find) run to the next diagnostic or printed line."""
    starts = [match.start() for match in _LEAN_DIAGNOSTIC.finditer(stdout)] + [len(stdout)]
    errors = []
    for start, end in itertools.pairwise(starts):
        match = _LEAN_ERROR.match(stdout, start)
        if match is not None:
            errors.append(stdout[match.start("message"):end].strip())
    return tuple(dict.fromkeys(errors))


#: What `#harness_model_check_result` says when the `#model_check` before it never ran (`VeilHarness`):
#: a consequence of that check's own error, not a second problem.
_NO_SEARCH = "#harness_model_check_result: no #model_check has run"


#: The finite checker's verdict on a validation run that found no violation.
HOLDS = "no_violation_found"

#: A `#model_check` that runs Veil's sequential search; it runs the parallel one otherwise.
_SEQUENTIAL = re.compile(r"\bsequential\s*:=\s*true\b")


def sequential_search(profile_text: str) -> bool:
    """Whether ``profile_text``'s search is Veil's sequential one (`bfs_levels`)."""

    return _SEQUENTIAL.search(profile_text) is not None


#: A profile's ``#model_check`` and its mode, if it names one; the instance follows.
_MODEL_CHECK_HEAD = re.compile(r"#model_check(?![_\w])(?:\s+(?:interpreted|compiled)\b)?\s*")


def search_scope(profile_text: str) -> dict[str, Any]:
    """The instance, theory and depth bound of ``profile_text``'s search, as
    written (each term on one line, ``{ }`` for an omitted theory); empty
    unless it has one ``#model_check`` with an instance. Veil's result reports
    none of them."""

    from .lean_policy import COMMENT, _group_end, lex

    lexed = lex(profile_text)
    heads = list(_MODEL_CHECK_HEAD.finditer(lexed.code))
    if len(heads) != 1 or not lexed.code.startswith("{", heads[0].end()):
        return {}

    def term(start: int, end: int) -> str:
        text = "".join(c for c, kind in zip(profile_text[start:end], lexed.classes[start:end], strict=True)
                       if kind != COMMENT)
        return " ".join(text.split())

    start = heads[0].end()
    end = _group_end(lexed.code, start)
    if end < 0:
        return {}
    instance, theory = term(start, end), "{ }"
    following = len(lexed.code) - len(lexed.code[end:].lstrip())
    if lexed.code.startswith("{", following) and (close := _group_end(lexed.code, following)) > 0:
        theory, end = term(following, close), close
    depth = re.search(r"\bmaxDepth\s*:=\s*(\d+)", lexed.code[end:])
    return {"finiteInstantiation": instance, "theory": theory,
            "depthLimits": [int(depth.group(1))] if depth else []}


def bfs_levels(result: dict[str, Any], *, sequential: bool) -> tuple[int, ...] | None:
    """The number of distinct states at each BFS level the search completed,
    level 0 being the initial states; None when the result does not say.

    Veil records its progress (``progress_history``) each time the BFS frontier
    moves one level deeper, unthrottled. The first record at depth ``k`` counts
    the levels before ``k`` as ``distinctStates - queue``: the states found less
    those not yet explored. The parallel search records after it has expanded
    the whole of level ``k - 1``, so the queue is level ``k``. The sequential one
    records after it has expanded the first state of level ``k``, so that state
    is in neither the queue nor the levels before ``k``. A search that closed
    also counts its last level, from its total. A depth bound ``d`` stops the
    search once it has expanded level ``d``, so at least levels ``0..d`` are
    counted.
    """

    history = result.get("progress_history")
    if not isinstance(history, list):
        return None
    before: dict[int, int] = {}
    for point in history:
        values = [point.get(key) if isinstance(point, dict) else None
                  for key in ("diameter", "distinctStates", "queue")]
        depth, distinct, queue = (value if isinstance(value, int) else -1 for value in values)
        if min(depth, distinct, queue) < 0:
            return None
        if depth >= 1:
            before.setdefault(depth, distinct - queue - (1 if sequential else 0))
    if sorted(before) != list(range(1, len(before) + 1)):
        return None
    cumulative = [before[depth] for depth in sorted(before)]
    reason = result.get("termination_reason")
    total = result.get("explored_states")
    if isinstance(reason, dict) and reason.get("kind") == "explored_all_reachable_states" and isinstance(total, int):
        if not cumulative or total > cumulative[-1]:
            cumulative.append(total)
    levels = tuple(b - a for a, b in zip([0, *cumulative], cumulative, strict=False))
    return levels if levels and all(count > 0 for count in levels) else None


def _statistics_action(row: dict[str, Any]) -> str:
    """The action of one of Veil's ``action_statistics`` rows.

    Its ``label`` is the transition label as Veil displays it, a constructor
    (``{"$veil": "ctor", "type": "Label", "name": "Write", "args": [...]}``).
    Records made with an older Veil carry ``name``, the label's ``Repr``
    (``Module.Label.Write 0 0``) instead.
    """

    label = row.get("label")
    if isinstance(label, dict) and label.get("$veil") == "ctor":
        name = label.get("name")
        if isinstance(name, str) and name:
            return name
    legacy = row.get("name")
    if label is None and isinstance(legacy, str) and legacy.strip():
        return legacy.split()[0].rsplit(".", 1)[-1]
    raise ValueError(f"an action_statistics row whose label names no action: {row!r}")


@dataclass(frozen=True)
class ValidationResult:
    """One finite safety check of a protocol's declared properties."""

    model: Path
    result: dict[str, Any]
    stdout: str
    #: Lean diagnostics emitted while elaborating the model.
    errors: tuple[str, ...] = ()
    #: Whether the search was Veil's sequential one (`bfs_levels`).
    sequential: bool = False
    #: The instance and depth bound the search ran (`search_scope`).
    scope: dict[str, Any] = field(default_factory=dict)

    @property
    def status(self) -> str:
        if self.errors:
            return "error"
        value = self.result.get("result")
        return value if isinstance(value, str) else "error"

    @property
    def holds(self) -> bool:
        """A model that did not elaborate cleanly has not been validated.

        This is not pedantry: Lean drops an action whose signature fails to
        parse, leaving a strictly smaller model that can satisfy every other
        check vacuously — no violation, full coverage of the actions that *did*
        survive, and no sign that anything is missing.
        """

        return not self.errors and self.status == HOLDS

    @property
    def exhaustive(self) -> bool:
        """Whether the search closed rather than hitting a bound.

        A truncated search that found no violation is much weaker evidence, so
        callers that gate on this should say which they got.
        """

        reason = self.result.get("termination_reason")
        kind = reason.get("kind") if isinstance(reason, dict) else None
        return kind == "explored_all_reachable_states"

    @property
    def levels(self) -> tuple[int, ...] | None:
        """Distinct states per BFS level (`bfs_levels`)."""

        return bfs_levels(self.result, sequential=self.sequential)

    @property
    def action_coverage(self) -> dict[str, int]:
        """States generated per action, summed over its parameter instances.

        Veil reports one row per instantiated label, the label shown as a
        constructor (``{"$veil": "ctor", "name": "Write", "args": [...]}``), so
        the rows are folded back onto the action they came from. A row whose
        label names no action is an error, not a row to skip: skipping every row
        of an unexpected shape would leave no coverage at all, and so no dead
        action, and a scope in which actions never fire would pass.
        """

        totals: dict[str, int] = {}
        rows = self.result.get("action_statistics")
        if not isinstance(rows, list):
            return totals
        for row in rows:
            if not isinstance(row, dict):
                continue
            action = _statistics_action(row)
            totals[action] = totals.get(action, 0) + int(row.get("statesGenerated") or 0)
        return totals

    @property
    def dead_actions(self) -> tuple[str, ...]:
        """Actions that never fired anywhere in the search.

        A validation in which the interesting actions are all disabled passes
        vacuously and is worth nothing: it would equally "validate" a protocol
        whose guards are unsatisfiable. Callers gating on this should refuse a
        scope that leaves a protocol action dead.
        """

        return tuple(sorted(name for name, count in self.action_coverage.items() if count == 0))

    def to_object(self) -> dict[str, Any]:
        return {
            "model": str(self.model),
            "status": self.status,
            "holds": self.holds,
            "exhaustive": self.exhaustive,
            "errors": list(self.errors),
            "explored_states": self.result.get("explored_states"),
            "levels": list(self.levels) if self.levels is not None else None,
            "action_coverage": self.action_coverage,
            "dead_actions": list(self.dead_actions),
            "scope": self.scope,
            "result": self.result,
        }


def _preparation_left(deadline: float) -> float:
    left = deadline - time.monotonic()
    if left <= 0:
        raise VeilTimeoutError("model preparation exceeded its time budget", {"limit": "compilation"})
    return left


def _run_bounded_search(source: Path, root: Path, prepare_end: float, search_started: Path,
                        *, end: float, search_timeout: float, env: Mapping[str, str] | None = None
                        ) -> subprocess.CompletedProcess[str]:
    """Use the runner's phase file to time preparation and search separately."""
    argv, environment = lean_command(source, root=root, env=env, timeout=math.ceil(_preparation_left(prepare_end)))
    return run_command(argv, cwd=root, env=environment, confine=[source.parent], memory_limit=memory_guard.budget(),
                       timeout=max(1, math.ceil(end - time.monotonic())),
                       compile_timeout=_preparation_left(prepare_end),
                       search_started=search_started, search_timeout=search_timeout)


def run_protocol_validation(
    model: Path,
    profile: Path,
    *,
    setup: Path | None = None,
    exec_setup: Path | None = None,
    project_root: Path | None = None,
    timeout: int = 3600,
    keep_source: Path | None = None,
    search_seconds: float | None = None,
    compile_timeout: float | None = None,
    invariants: str = "",
    omit_empty_theory: bool = False,
) -> ValidationResult:
    """Finite-check a concrete model's safety properties, with no invariants.
    An executable setup runs before the profile: ``setup``, the problem's
    (an operator's validation of the problem), or ``exec_setup``, the agent's
    (`agent_setup`: a search a tool runs).

    ``timeout`` bounds the whole run. With ``search_seconds``, the search
    gets that long. With ``compile_timeout``, preparation has its own deadline
    and the search clock starts when the progress monitor sees a search
    instance. ``execution.run_ms`` measures the Lean run after cached compilation.

    Splicing nothing at the invariant marker is the point: a candidate clause
    can silently prune the very states that would expose a bug, so validation
    has to run against the bare model. ``invariants``: a sketch's clauses,
    which a search of the sketch checks as it checks its `safety` clauses
    (a sketch has no bug to expose: its search asks which clauses hold).
    """

    source = model.expanduser().resolve()
    profile_path = profile.expanduser().resolve()
    if not profile_path.is_file():
        raise VeilRunnerError(f"validation profile not found: {profile_path}")
    if setup is not None and exec_setup is not None:
        raise ValueError("a search runs after the problem's executable setup or the agent's, not both")
    setup_text = agent_setup(exec_setup) if exec_setup is not None else read_setup(setup)
    setup_imports, setup_body = header_imports(setup_text)
    imports = "".join(f"{line}\n" for line in setup_imports)
    profile_text = with_setup(setup_body, profile_path.read_text(encoding="utf-8").strip())
    # Only the printer's own line, between these sentinels, is the result: the
    # profile and the model are agent-written and can print that prefix too.
    fence = Fence.new()
    try:
        check = headless_profile(profile_text, fence, omit_empty_theory=omit_empty_theory)
    except VeilRunnerError as exc:
        raise VeilRunnerError(f"{exc}: {profile_path}") from exc
    text = "import VeilHarness\n" + imports + materialize_model(
        source,
        invariants=invariants,
        check=check,
        print_counterexamples=False,
    )
    # As `lake lean` from this repository, not from the Veil checkout: benchmark
    # models import `VeilRefinement`, which only resolves here, and only Lake's
    # module setup loads the precompiled SMT backend's dynamic libraries.
    root = (project_root or repository_root()).expanduser().resolve()
    started = time.monotonic()
    prepare_end = compilation_end(started, timeout if compile_timeout is None else compile_timeout)
    resolve_veil_root()  # fail early with a clear message
    build_harness(root, timeout=timeout if compile_timeout is None else math.ceil(_preparation_left(prepare_end)))

    from . import module_cache
    from .lean import CHECK_MARKER
    from .lean_policy import _lex, marker_span

    environment = {}
    cache_metadata = None
    model_text = source.read_text(encoding="utf-8")
    try:
        # What follows the check marker, as the splice reads it (`inductive.marker_lines`).
        span = marker_span(model_text, CHECK_MARKER, source.name)
    except ValueError:
        span = None  # `materialize_model` refuses it, below
    trailing, _ = _lex(model_text[span[1]:] if span is not None else "")
    if span is not None and module_cache.enabled() and re.fullmatch(r"(?:\s|\bend\b(?:[ \t]+[\w.']+)?)*", trailing):
        declarations = ("import VeilHarness\nimport VeilRefinement.Cache\n"
                        + module_cache.source_marker(source, source.parent) + "\n") + materialize_model(
            source, invariants=invariants, check='#save_refinement_context "validation"',
            print_counterexamples=False)
        try:
            cached = module_cache.compile_cached(module_cache.export_models(declarations), root=root,
                cache=module_cache.directory(root), end=prepare_end, native=False)
        except module_cache.DeclarationError as exc:
            return ValidationResult(model=source, result=exc.result(), stdout=str(exc), errors=exc.lean_errors)
        environment = module_cache.environment((cached,))
        cache_metadata = {"modules": [cached.name], "reused": cached.reused,
                          "elaboration_ms": cached.elaboration_ms, "native_build_ms": 0}
        text = (f'import VeilHarness\nimport VeilRefinement.Cache\nimport {cached.name}\n{imports}'
                '#restore_refinement_context "validation"\n' + check + '\n')

    stage_dir = Path(tempfile.mkdtemp(prefix="inveil-validate-"))
    try:
        progress_path = stage_dir / "progress.json"
        left = timeout - (time.monotonic() - started)
        search_room = left - min(20, timeout / 5)
        duration = ""
        if search_seconds is not None:
            if compile_timeout is None:
                search_room = min(search_room, search_seconds)
            else:
                duration = f" {max(1, round(search_seconds * 1000))}"
        cut = int((time.time() + max(0, search_room)) * 1000)
        # Before a hard wall's search end too, so that the report is not killed with the run.
        cut = min(cut, search_deadline_ms() or cut)
        budget = f'#harness_validation_budget {cut} {json.dumps(str(progress_path))}{duration}\n'
        # Insert immediately before the profile, after restoring its lexical context.
        text = text.replace(check, budget + check, 1)
        staged = stage_dir / source.name
        staged.write_text(text, encoding="utf-8")
        if keep_source is not None:
            keep_source.parent.mkdir(parents=True, exist_ok=True)
            keep_source.write_text(text, encoding="utf-8")
        run_started = time.monotonic()
        try:
            if compile_timeout is None:
                limit = max(1, int(timeout - (time.monotonic() - started)))
                argv, direct_env = lean_command(staged, root=root, timeout=limit, env=environment)
                completed = run_command(argv, cwd=root, timeout=max(1, int(timeout - (time.monotonic() - started))),
                                        env=direct_env, confine=[stage_dir], memory_limit=memory_guard.budget())
            else:
                completed = _run_bounded_search(staged, root, prepare_end, progress_path, end=started + timeout,
                                                search_timeout=timeout - compile_timeout, env=environment)
        except VeilTimeoutError as stopped:
            if compile_timeout is not None and not progress_path.exists():
                raise
            # A large parallel layer can delay Veil's cancellation poll. Its
            # trusted monitor saved the last completed frontier independently.
            cut_result = {**_time_cut(progress_path, stopped),
                          "execution": {"run_ms": round((time.monotonic() - run_started) * 1000)}}
            return ValidationResult(model=source, result=cut_result, stdout="")
        errors = _whole_lean_errors(completed.stdout)
        window = fence.window(completed.stdout)
        payload = _parse_result(window) if window is not None else None
        if payload is None:
            # The search never started: Lean's own errors say why, whole.
            causes = [error for error in _whole_lean_errors(completed.stdout) if not error.startswith(_NO_SEARCH)]
            if causes:
                raise VeilRunnerError("\n".join(causes))
            detail = (completed.stdout + "\n" + completed.stderr).strip()
            raise VeilRunnerError(
                f"validation produced no result, or no single fenced one, for {source}\n{detail[:4000]}"
            )
        if payload.get("result") == "cancelled":
            # Only the budget cancels a headless search (no Stop, no native
            # handoff), and Veil then publishes its placeholder, which can land
            # before or over the monitor's own report: the monitor's snapshot
            # at the cut says what the search explored.
            payload = {**payload, **_time_cut(progress_path)}
        if cache_metadata is not None:
            payload["execution"] = {"cache": cache_metadata, "elaboration_ms": cache_metadata["elaboration_ms"],
                                    "native_build_ms": 0}
        payload.setdefault("execution", {})["run_ms"] = round((time.monotonic() - run_started) * 1000)
        return ValidationResult(
            model=source, result=payload, stdout=completed.stdout, errors=errors,
            sequential=sequential_search(profile_text), scope=search_scope(profile_text),
        )
    finally:
        shutil.rmtree(stage_dir, ignore_errors=True)


#: A profile `run_model_safety` runs natively, as the criterion generates one
#: (`abstraction_criterion.abstract_profile`): `#model_check { sorts } { theory }`,
#: the theory optional, after an optional `set_option veil.violationIsError false in`.
_GENERATED_HEAD = re.compile(r"\s*(?:set_option\s+veil\.violationIsError\s+false\s+in\s+)?#model_check\s+")


def generated_profile(text: str) -> tuple[str, str] | None:
    """The sorts and theory of a profile of the shape the criterion generates
    (`_GENERATED_HEAD`), as written; None for any other profile: one with a
    mode, a configuration, `assumptions_hold_by`, another command or an option."""

    from .lean_policy import _group_end, lex

    lexed = lex(text)
    code = lexed.code
    head = _GENERATED_HEAD.match(code)
    if head is None or lexed.problems:
        return None
    terms: list[str] = []
    k = head.end()
    while len(terms) < 2 and code.startswith("{", k):
        end = _group_end(code, k)
        if end < 0:
            return None
        terms.append(text[k:end])
        k = end
        while k < len(code) and code[k].isspace():
            k += 1
    if not terms or code[k:].strip():
        return None
    return terms[0], terms[1] if len(terms) > 1 else "{ }"


def run_model_safety(
    model: Path,
    profile: Path,
    *,
    project_root: Path | None = None,
    timeout: int = 3600,
    keep_source: Path | None = None,
    progress_file: Path | None = None,
) -> ValidationResult:
    """Finite-check a model's safety properties under ``profile``, with no
    invariants, as `run_protocol_validation` does: natively, as a bfs check
    runs (`simulation.run_safety_search`, with its time limit ``timeout`` and
    its compilation allowance), when the profile is of the shape the criterion
    generates (`generated_profile`); otherwise as `run_protocol_validation`
    runs it, within ``timeout``, its ``execution`` saying why
    (``native_unavailable``). The result is the same `ValidationResult` either way."""

    from .simulation import run_safety_search

    profile_path = profile.expanduser().resolve()
    if not profile_path.is_file():
        raise VeilRunnerError(f"validation profile not found: {profile_path}")
    terms = generated_profile(profile_path.read_text(encoding="utf-8"))
    if terms is None:
        found = run_protocol_validation(model, profile_path, project_root=project_root, timeout=timeout,
                                        keep_source=keep_source)
        found.result.setdefault("execution", {}).update(
            mode="interpreted", native_unavailable="the profile is not a single `#model_check { sorts } { theory }` "
                                                   "(a mode, a configuration or another command): Veil's search, "
                                                   "interpreted")
        return found
    checked = run_safety_search(model, *terms, project_root=project_root, timeout=timeout, keep_source=keep_source,
                                progress_file=progress_file)
    payload = checked.result
    if "lean_errors" in payload:
        return ValidationResult(model=model.expanduser().resolve(), result=payload, stdout=checked.stdout,
                                errors=tuple(str(error) for error in payload["lean_errors"]))
    if "error" in payload and "detail" in payload:
        raise VeilRunnerError(f"{payload['error']}\n{str(payload['detail'])[:4000]}")
    return ValidationResult(model=model.expanduser().resolve(), result=payload, stdout=checked.stdout)


def _time_cut(progress_path: Path, stopped: VeilTimeoutError | None = None) -> dict[str, Any]:
    """A search cut by its budget, as its monitor (`#harness_validation_budget`)
    last saw it: the states explored and the depth completed, when it saw any.
    ``stopped``: the limit that stopped it, when it was its memory (`cut_reason`)."""

    try:
        snapshot = json.loads(progress_path.read_bytes())
    except (OSError, ValueError):
        snapshot = {}
    return {**(snapshot if isinstance(snapshot, dict) else {}), "result": "budget_exhausted",
            "termination_reason": cut_reason(stopped)}


def cut_reason(stopped: VeilTimeoutError | None) -> dict[str, Any]:
    """Why a search was cut: its time limit, or its memory budget (`memory_guard`) with what it used."""
    if stopped is not None and stopped.details.get("limit") == "memory":
        return {"kind": "memory_limit", **{key: stopped.details[key] for key in (
            "resident_bytes", "memory_limit_bytes", "containment", "killed_by") if stopped.details.get(key) is not None}}
    return {"kind": "time_limit"}


def run_model_replay(
    model: Path,
    profile: Path,
    trace: Any,
    *,
    setup: Path | None = None,
    project_root: Path | None = None,
    timeout: int = 600,
) -> dict[str, Any]:
    """Replay ``trace`` (a recorded counterexample's trace JSON) on ``model``
    instantiated as ``profile``'s `#model_check` instantiates it, and read the
    model's invariant clauses at each state (`Replay.clauses`). The trace is
    untrusted input; Lean validates it step by step (`Replay.replay`)."""

    from .lean_policy import model_check_terms

    profile_path = profile.expanduser().resolve()
    if not profile_path.is_file():
        raise VeilRunnerError(f"validation profile not found: {profile_path}")
    terms = model_check_terms(profile_path.read_text(encoding="utf-8"))
    if terms is None:
        raise VeilRunnerError(f"{profile_path.name} has no `#model_check {{ sorts }} {{ theory }}`")
    return replay_on_instance(model, terms[0], terms[1], trace, setup=setup, project_root=project_root,
                              timeout=timeout)


def replay_on_instance(model: Path, sorts: str, theory: str, trace: Any, *, setup: Path | None = None,
                       choices: str | None = None, project_root: Path | None = None, timeout: float = 600,
                       view: bool = False, goal: str | None = None, invariants: str = "",
                       temporal_goal: str | None = None) -> dict[str, Any]:
    """`run_model_replay` on the instance ``sorts`` and ``theory`` (Lean terms,
    as `#model_check` takes them). With ``view``, the trace's states are in the
    view encoding, as `safety_bmc` records them (`#replay_model … view`).
    ``setup`` and ``choices``: the agent's executable setup and candidate
    instances for the trace's own picks (`agent_setup`). Each is a proof Lean
    checks, so a step that replays is a step of the model whoever wrote them.
    With ``goal``, report that safety clause's violation at the last state.
    Splice supplemental ``invariants`` into the model before replay."""

    from .simulation import MAX_REPLAY_BYTES

    text = json.dumps(trace)
    if len(text) > MAX_REPLAY_BYTES:
        raise VeilRunnerError(f"replay input exceeds {MAX_REPLAY_BYTES} bytes")
    with tempfile.TemporaryDirectory(prefix="inveil-replay-") as work:
        recorded = Path(work) / "trace.json"
        recorded.write_text(text, encoding="utf-8")
        if temporal_goal is not None:
            if not re.fullmatch(r"[A-Za-z_][\w']*", temporal_goal) or type(trace["lasso"]["loop_start"]) is not int:
                raise ValueError("invalid temporal replay goal or loop index")
            command = (f"#replay_lasso {temporal_goal} {sorts} {theory} {json.dumps(str(recorded))} "
                       f"{trace['lasso']['loop_start']}")
            return _on_instance(model, command, "temporal_replay", setup=setup, choices=choices,
                                project_root=project_root, timeout=timeout)
        command = f"#replay_model {sorts} {theory} {json.dumps(str(recorded))}" + (" view" if view else "")
        if goal is not None:
            command += f" goal {json.dumps(goal, ensure_ascii=False)}"
        return _on_instance(model, command, "model_replay", setup=setup, choices=choices,
                            project_root=project_root, timeout=timeout, invariants=invariants)


def safety_walk(model: Path, sorts: str, theory: str, *, seed: int, seconds: float, compile_seconds: float,
                traces: int = 0, steps: int = 100, setup: Path | None = None,
                project_root: Path | None = None, invariants: str | None = None,
                limit_preparation: bool = False) -> dict[str, Any]:
    """Seeded random walks on ``model`` instantiated with ``sorts`` and
    ``theory``, until a state violates one of its `safety` clauses
    (`Replay.walkSafety`), for about ``seconds`` (and at most ``traces`` walks of
    ``steps`` steps); ``search_ms`` says how long they took. Elaborating the
    model and the instance before them has ``compile_seconds`` more. Under a
    hard wall's search end (`refinement_budget.search_end`), the walks end
    there too: their time is taken when the elaboration is over. With
    ``invariants`` (a sketch's clauses), spliced into the model, they are
    checked at each state too."""

    milliseconds = max(1, round(seconds * 1000))
    every = "" if invariants is None else " (clauses := all)"
    command = (f"#safety_walk {sorts} {theory} (seed := {seed}) (numTraces := {traces}) "
               f"(maxSteps := {steps}) (timeLimitMs := {milliseconds}){every}")
    stop = search_deadline_ms()
    if stop:
        command = f"set_option refinement.deadline {stop} in\n{command}"
    return _on_instance(model, command, "safety_walk", setup=setup, project_root=project_root,
                        timeout=seconds + compile_seconds + WALK_REPORT_SECONDS, invariants=invariants or "",
                        compile_timeout=compile_seconds if limit_preparation else None)


def safety_bmc(model: Path, *, seconds: float, compile_seconds: float, depth: int, setup: Path | None = None,
               project_root: Path | None = None, invariants: str | None = None,
               limit_preparation: bool = False) -> dict[str, Any]:
    """Bounded model checking of ``model``'s `safety` clauses, for every size of
    its sorts (`#safety_bmc`): one query per depth up to ``depth``, for about
    ``seconds`` from the end of the model's elaboration (``time_ms`` says how
    long the queries took), which has ``compile_seconds`` more, and at most
    until a hard wall's search end (`refinement_budget.search_end`). With
    ``invariants`` (a sketch's clauses), spliced into the model, it checks
    them too."""

    milliseconds = max(1, round(seconds * 1000))
    every = "" if invariants is None else " (clauses := all)"
    command = (f"set_option refinement.deadline {search_deadline_ms()} in "
               f"set_option refinement.timeLimitMs {milliseconds} in #with_refinement_search in "
               f"#safety_bmc (depth := {depth}){every}")
    # Its result says what each query could not take; what it finds is certified by a strict replay.
    return _on_instance(model, command, "safety_bmc", setup=setup, project_root=project_root,
                        timeout=seconds + compile_seconds + WALK_REPORT_SECONDS, strict=False,
                        invariants=invariants or "", compile_timeout=compile_seconds if limit_preparation else None)


def cti_reach(model: Path, cti: Any, *, seconds: float, compile_seconds: float, setup: Path | None = None,
              project_root: Path | None = None) -> dict[str, Any]:
    """Whether the counterexample to induction ``cti`` (Veil's structured CTI,
    untrusted) is reachable on the instance it gives (`#cti_reach`), for about
    ``seconds``: ``reached`` with the trace and the instance as Lean terms,
    ``not_found``, ``budget_exhausted`` or ``not_applicable``."""

    from .simulation import MAX_REPLAY_BYTES

    text = json.dumps(cti)
    if len(text) > MAX_REPLAY_BYTES:
        raise VeilRunnerError(f"CTI exceeds {MAX_REPLAY_BYTES} bytes")
    with tempfile.TemporaryDirectory(prefix="inveil-cti-") as work:
        recorded = Path(work) / "cti.json"
        recorded.write_text(text, encoding="utf-8")
        command = f"#cti_reach {json.dumps(str(recorded))} {max(1, round(seconds * 1000))}"
        return _on_instance(model, command, "cti_reach", setup=setup, project_root=project_root,
                            timeout=seconds + compile_seconds + WALK_REPORT_SECONDS)


#: What a walk's run has beyond its search and its elaboration: starting Lean, and reporting.
WALK_REPORT_SECONDS = 30.0


def _on_instance(model: Path, command: str, kind: str, *,
                 setup: Path | None, project_root: Path | None, timeout: float,
                 strict: bool = True, choices: str | None = None, invariants: str = "",
                 compile_timeout: float | None = None) -> dict[str, Any]:
    """Run ``command`` (fenced, it prints one JSON line of ``kind``) inside
    ``model``, after the agent's executable ``setup`` and ``choices``
    (`agent_setup`) and any ``invariants`` spliced at the model's marker (a
    sketch's clauses). Commands that execute a model take its sorts and theory
    directly. An instance
    that does not elaborate prints nothing fenced: a `VeilRunnerError` with
    Lean's output, a `NotExecutable` when the executable model could not be
    built. ``strict``: so is any Lean error, or a nonzero exit (a model
    that elaborates only in part); a command whose own result reports what its
    queries could not take turns it off."""

    from .simulation import fenced_results

    source = model.expanduser().resolve()
    root = (project_root or repository_root()).expanduser().resolve()
    started = time.monotonic()
    resolve_veil_root()
    fence = Fence.new()
    with tempfile.TemporaryDirectory(prefix="inveil-instance-") as work:
        stage_dir = Path(work)
        phase = stage_dir / "search.started"
        if compile_timeout is not None:
            command = f"set_option refinement.searchStartedFile {json.dumps(str(phase))} in\n{command}"
        check = with_setup(agent_setup(setup, choices), fence.wrap(command))
        staged = stage_dir / source.name
        staged.write_text("import VeilRefinement\n" + materialize_model(
            source, invariants=invariants, check=check, print_counterexamples=False,
            text=execution_source(source.read_text(encoding="utf-8"))), encoding="utf-8")
        if compile_timeout is None:
            seconds = max(1, round(timeout))
            argv, environment = lean_command(staged, root=root, timeout=seconds)
            # Agent-derived (the model, and the instance a report gave): confined, writing only its stage.
            completed = run_command(argv, cwd=root, timeout=seconds, env=environment, confine=[stage_dir],
                                    memory_limit=memory_guard.budget())
        else:
            completed = _run_bounded_search(staged, root, compilation_end(started, compile_timeout), phase,
                                            end=started + timeout, search_timeout=timeout - compile_timeout)
    # A model that does not elaborate, in part, runs only what of it did.
    errors = _lean_errors(completed.stdout)
    if strict and (errors or completed.returncode != 0):
        detail = f"the model does not elaborate for {kind}: " + "; ".join(errors[:4] or (
            f"Lean exited with {completed.returncode}",))[:4000]
        if (cause := not_executable(completed.stdout)) is not None:
            raise NotExecutable(cause, detail)
        raise VeilRunnerError(detail)
    results, unbelievable = fenced_results(completed.stdout, fence, kind)
    if unbelievable is not None or len(results) != 1:
        detail = (completed.stdout + "\n" + completed.stderr).strip()
        raise VeilRunnerError(f"no single fenced {kind} result: {unbelievable or ''}\n{detail[-4000:]}")
    return results[0]


def render_result(result: ValidationResult) -> str:
    return json.dumps(result.to_object(), indent=2, sort_keys=True) + "\n"
