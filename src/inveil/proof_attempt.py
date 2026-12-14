"""Hand-proof attempts against a built model (`try_proof`).

Trying a proof of an exported goal (`export_goal`) used to cost a whole Lean
run of the model and every clause: with some 150 clauses, five sixths of it
went to elaborating them. Here the model with its clauses is compiled once into
a cached module (`module_cache.compile_cached`, keyed by its text, so by the
model and the clauses, not by the attached proofs), and each attempt is a
small file that imports it and states the goal's theorem.

The module ends with ``#harness_persist_module``, which keeps Veil's module
state (for `unveil_named`), the scope (namespace, ``open``s, options) and what
the model changed locally (the local and erased entries of its simp sets and
instances, the namespaces whose ``scoped`` entries are active) for the file
that imports it, where ``#harness_try_scope`` restores them: the goal is
elaborated as in the model's own file, where the full check elaborates it.
What it does not carry, the result names (``not_carried``). Both
commands are in `COMMANDS`, a cached module of their own that the model's
imports: no Lake library holds them, so they are no input of any check. The
theorem is stated without ``@[veil]``: the import carries no VC manager to
register it with. The checker attaches a closed, audited submission and the
driver's full invariant check validates it in the original model.

The model is built in two cached modules when it can be (`split_texts`):
``M0``, the model up to its clause marker, which no clause edit changes, and
``M1``, which imports it and holds the clauses and the rest of the model
(``#harness_try_scope_continue`` reopens ``M0``'s scope first). So a clause
edit rebuilds ``M1`` alone. A prefix with pending derivations or file-local declarations is built with
its clauses in one module so generation sees the original command scope. On these the layer's
lemma library (`inveil.lemma_library`) is built, a module per `add_lemma`
call: model lemmas on ``M0``, clause lemmas on ``M1``; an attempt imports
``M1`` and every lemma module that builds (`build`).
"""

from __future__ import annotations

import json
import math
import re
import secrets
import tempfile
import time
from collections.abc import Collection, Sequence
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

from . import goal_text, module_cache
from .inductive import PROOFS_BEGIN, PROOFS_END, materialize_model
from .lean import VeilRunnerError, VeilTimeoutError, build_harness, module_path_env
from .lean_policy import CODE, attached_proofs, attribute_entries, attribute_lists, header_imports, lex
from .lemma_library import CLAUSE, EMPTY, HELPER_NAMESPACE, MODEL, LemmaModule, Library, problems, reserved_name
from .proof_beam import BeamAttempts, BeamError, executable, run_check
from .refinement_budget import LEAN_RUN_SECONDS

#: Parallel attempts of one checker service; `PARALLEL_ENV` overrides.
DEFAULT_PARALLEL = 4
PARALLEL_ENV = "INVEIL_TRY_PROOF_PARALLEL"
#: An attempt's wall-clock limit, by default and at most: its Lean run is killed then.
DEFAULT_SECONDS = 300
MAX_SECONDS = 900
#: Upper bound for build previews in checker tools.
MESSAGE_CHARS = goal_text.MESSAGE_CHARS
#: The Lean source of ``#harness_persist_module`` and ``#harness_try_scope``.
COMMANDS = Path(__file__).with_name("lean") / "TryProof.lean"
PERSIST = "#harness_persist_module"
AUDIT_END = "#harness_audit_new"
#: The axioms the audit names (`#harness_audit_new`).
_UNSUPPORTED = re.compile(r"unsupported axioms: \[([^\]]*)\]")
#: How ``#harness_try_scope`` starts a warning that the attempt's environment
#: differs from the model's (`notCarried` in `COMMANDS`).
NOT_CARRIED = "not carried into this attempt:"
#: How the clause layer (`M1`) resumes the model (`split_texts`).
CONTINUE = "#harness_try_scope_continue"
#: Prefix state that importing the model layer cannot reliably restore.
_UNSPLIT = re.compile(r"(?<![\w.'!?])(?:veil\.deferVCGeneration|(?:local|scoped)(?!\s+instance\b)|derive|variables?|"
                      r"include|omit|universes?|section)(?![\w.'!?])")
#: The temporal lemma commands, and `veil_temporal_def`: each prepares the model's proof side if it is not yet
#: prepared.
_TEMPORAL_LEMMA = re.compile(r"(?<![\w.'!?])(?:veil_temporal_lemma|veil_temporal_def|prove_veil_temporal_lemma)"
                             r"(?![\w'!?])")
#: Why `build` leaves out a temporal lemma module when its cached model is still deferred.
DEFERRED_TEMPORAL_LEMMA = ("not built: the cached model still defers verification, so it takes no temporal lemma "
                           "modules. Each would prepare the model's proof side again, and modules imported "
                           "together would declare the same definitions. Prove the stage in the goal's body "
                           "instead.")
#: Parallel builds of lemma modules (`build`).
LEMMA_BUILDS = 4
_LOCAL = re.compile(r"(?<![\w.'!?])local\s+([^\s\[\](),]+)")
_SCOPED_ATTR = re.compile(r"(?:local\s+|scoped\s+|-\s*)([^\s,()\[\]]+)")
_PREFIX_READY = "inveil: prefix attributes can be restored"
_VERIFICATION_DEFERRED = "inveil: cached model has deferred verification"


def environment_text(model: Path, invariants: str, commands: str, *, check: str = PERSIST,
                     text: str | None = None) -> str:
    """The cached module of ``model`` with its clauses: the model as a check
    splices it (`materialize_model`, the harness's limits before ``#gen_spec``),
    with ``check`` in the check marker (normally ``#harness_persist_module``
    from the cached module ``commands``). ``text`` supplies a captured model
    snapshot instead of rereading ``model``."""

    return (f"import VeilHarness\nimport {commands}\n"
            + materialize_model(model, invariants=invariants, check=check, guard=True, mathlib=True, text=text))


def _scope_command(command: str, attributes: list[str]) -> str:
    return " ".join([command, *(json.dumps(name) for name in attributes)])


@dataclass(frozen=True)
class Split:
    """The model with its clauses in two modules: ``m0``, the text of the model layer, and the
    clause layer's text after its imports (`m1` puts them before it)."""

    m0: str
    body: str
    commands: str
    #: What the model's text adds locally or erases (`local_attributes`), all of it.
    attributes: list[str] = field(default_factory=list)

    #: Only entries in effect at the cut. Lean checks these against its registered simp sets in M0.
    prefix_attributes: list[str] = field(default_factory=list)

    def compile_prefix(self, commands: module_cache.CachedModule, *, cache: Path, root: Path,
                       end: float, external: tuple[Path, ...]) -> module_cache.CachedModule | None:
        """Return the cached M0 if its build confirmed it can restore the prefix attributes."""
        prefix = module_cache.compile_cached(self.m0, root=root, cache=cache, end=end, native=False,
                                             imports=(commands,), external_modules=external)
        if self.prefix_attributes and _PREFIX_READY not in prefix.output:
            return None
        return prefix

    def m1(self, m0: str, *, options: str = "") -> str:
        """The clause layer's text, importing the model layer's module ``m0``."""

        scope = _scope_command(CONTINUE, self.prefix_attributes)
        return f"import VeilHarness\nimport {self.commands}\nimport {m0}\n\n{scope}\n{options}{self.body}"


def _active_prefix(code: str) -> str:
    """Discard helper scopes closed before the first Veil module. Declarations in them
    have already elaborated, and their section variables and local syntax expired."""
    scopes: list[tuple[str, int]] = []
    kept = []
    start = 0
    for match in re.finditer(r"^[ \t]*(?:(?:noncomputable|public|private|meta)[ \t]+)*"
                             r"(veil[ \t]+module|namespace|section|mutual|end)\b"
                             r"(?:[ \t]+([\w.']+))?", code, re.MULTILINE):
        command, name = match.groups(default="")
        if command.startswith("veil"):
            break
        if command != "end":
            scopes.append((name, match.start()))
        elif scopes:
            expected, begin = scopes.pop()
            if name and name != expected:
                return code  # An unfamiliar scope shape: keep the conservative check.
            if not scopes:
                kept.append(code[start:begin])
                start = match.end()
    return "\n".join([*kept, code[start:]])


def split_texts(model: Path, invariants: str, commands: str, *, check: str = PERSIST,
                text: str | None = None) -> Split | None:
    """`environment_text`'s module in two (see the module docstring): ``M0``, the model before its
    clause marker with ``#harness_persist_module``; and ``M1``: ``#harness_try_scope_continue`` (on a
    line of its own), the clauses, and the rest of the model as `environment_text` has it. None for a
    model whose prefix uses file-local syntax, section binders or pending derivations. Attribute
    support depends on the actual Lean environment and is checked by `Split.compile_prefix`."""

    full = environment_text(model, invariants, commands, check=check, text=text)
    # A marker that no clause text holds: `materialize_model` puts the clauses in its place.
    sentinel = "-- INVEIL_SPLIT_" + "x" * 8
    while sentinel in full:
        sentinel += "x"
    spliced = environment_text(model, sentinel, commands, check=check, text=text)
    if spliced.count(sentinel + "\n") != 1:
        return None
    head, tail = spliced.split(sentinel + "\n", 1)
    declarations, attrs = _scope_parts(_active_prefix(lex(head).code))
    if _UNSPLIT.search(re.sub(r"\bopen\s+scoped\b", " ", declarations)):
        return None
    clauses = invariants.strip("\n")
    body = (clauses + "\n" if clauses else "") + tail
    return Split(head + _scope_command(PERSIST, attrs) + "\n", body, commands, local_attributes(full), attrs)


def goal_statements(model: Path, invariants: str, goals: Sequence[tuple[str, str]], *,
                    root: Path, timeout: int = LEAN_RUN_SECONDS,
                    external: tuple[Path, ...] = ()) -> tuple[dict[tuple[str, str], str], bool]:
    """Build the requested statements and report whether the model prefix was cached. ``external``:
    the builds of modules the model imports from outside the project (`ModelLayer.external_modules`)."""
    end = time.monotonic() + timeout
    build_harness(root, timeout=timeout)
    with tempfile.TemporaryDirectory(prefix="inveil-goal-statements-") as directory:
        work = Path(directory).resolve()
        output = work / "goals.json"
        selection = json.dumps(goals, ensure_ascii=False)
        check = f"#harness_goal_statements {json.dumps(str(output), ensure_ascii=False)} " \
                f"{json.dumps(selection, ensure_ascii=False)}"
        def run(text: str, cached: tuple[module_cache.CachedModule, ...] = ()) -> bool:
            output.unlink(missing_ok=True)
            try:
                folders = [*(m.folder for m in cached), *(p.parent for p in external)]
                ran = run_check(executable(), text, root=root.resolve(), end=end, outputs=(work,),
                                name=model.name, env=module_path_env(*dict.fromkeys(folders)) if folders else None)
            except TimeoutError as exc:
                raise VeilTimeoutError("Beam timed out exporting goal statements") from exc
            except BeamError as exc:
                raise VeilRunnerError(str(exc)) from exc
            messages = (ran.stdout + ran.stderr).strip()
            if ran.returncode:
                raise VeilRunnerError(messages[-4000:])
            return NOT_CARRIED not in messages

        reused = False
        prefix = None
        try:
            cache = module_cache.directory(root)
            commands = module_cache.compile_cached(COMMANDS.read_text(encoding="utf-8"), root=root, cache=cache,
                                                   end=end, native=False)
            split = split_texts(model, invariants, commands.name, check=check)
            if split is not None:
                prefix = split.compile_prefix(commands, root=root, cache=cache, end=end, external=external)
        except VeilTimeoutError:
            raise
        except VeilRunnerError:
            pass  # A failure to cache the prefix does not prevent a standalone export.
        exported = False
        if prefix is not None:
            assert split is not None
            # Restoring the prefix's options also restores its original export-mode setting.
            text = split.m1(prefix.name, options="set_option harness.goalStatementsOnly true\n")
            exported = run(text, (commands, prefix))
            reused = exported and prefix.reused
        if not exported:
            run("import VeilHarness\n" + materialize_model(
                model, invariants=invariants, check=check, guard=True, mathlib=True,
                options=("set_option harness.goalStatementsOnly true",)))
        try:
            statements = {(action, clause): text for action, clause, text in json.loads(output.read_text())}
        except (OSError, ValueError, TypeError) as exc:
            raise VeilRunnerError("Lean did not return readable goal statements") from exc
        if set(statements) != set(goals):
            raise VeilRunnerError("Lean did not return every requested goal statement")
        return statements, reused


def _scope_parts(code: str) -> tuple[str, list[str]]:
    """Separate declarations from local, scoped and erased entries in attribute lists."""
    declarations, attrs = [], set()
    start = 0
    for begin, end, body in attribute_lists(code):
        if begin < start:
            continue
        declarations.append(code[start:begin])
        for entry in attribute_entries(body):
            if match := _SCOPED_ATTR.match(entry):
                attrs.add(match[1])
        start = end
    declarations.append(code[start:])
    return " ".join(declarations), sorted(attrs)


def local_attributes(text: str) -> list[str]:
    """What the Lean source ``text`` adds locally or erases, by name: the word
    after each ``local`` (``attribute [local nextSimp] f``, ``local instance``,
    ``local notation``) and each erased attribute (``attribute [-simp] f``).
    ``#harness_try_scope`` carries the changes to the simp sets and the
    instances, read from the model's state, and warns of every other name
    here, as Lean keeps no record of a local entry that could be carried."""

    declarations, attrs = _scope_parts(lex(text).code)
    return sorted(set(attrs).union(_LOCAL.findall(declarations)))


#: The module, and its scope, that an attempt opens so that `grind`'s errors are plain text
#: (`VeilHarness/PlainGrind.lean`). Not imported by `VeilHarness` itself: the full check is elaborated as before.
PLAIN_GRIND, PLAIN_GRIND_SCOPE = "VeilHarness.PlainGrind", "InVeil.PlainGrind"


def attempt_text(environment: str, module: str | list[str], goal: str,
                 attributes: list[str] | None = None, *, audit_end: str = AUDIT_END) -> tuple[str, int]:
    """The attempt file for ``goal`` (the exported theorem with its proof),
    importing the cached ``module`` of ``environment`` (or several: the
    model's and its lemma modules'), and how many lines
    stand before the goal's first line. ``@[veil]`` is blanked, keeping every
    line and column of the goal where it is. ``#harness_try_scope`` gets the
    model's `local_attributes` (``attributes``, when ``environment`` is not
    all of the model's text)."""

    imports, _ = header_imports(environment)
    modules = [module] if isinstance(module, str) else module
    scope = _scope_command("#harness_try_scope", local_attributes(environment) if attributes is None else attributes)
    # The linters the full check turns off around the proofs, off here too (`inductive.QUIET_LINTERS`): after
    # `#harness_try_scope`, which restores the model's options.
    # `grind`'s failure report as plain text (`PLAIN_GRIND`): an attempt's diagnostics come through the language
    # server, which leaves only `(trace)` of it.
    lines = [*dict.fromkeys(imports), *(f"import {name}" for name in modules), f"import {PLAIN_GRIND}", "", scope,
             f"open scoped {PLAIN_GRIND_SCOPE}", "#harness_audit_begin", *PROOFS_BEGIN.split("\n")]
    stated = re.sub(r"\A@\[veil\]", " " * len("@[veil]"), goal)
    return "\n".join(lines) + "\n" + stated.rstrip("\n") + f"\n{PROOFS_END}\n{audit_end}\n", len(lines)


def lemma_text(module: LemmaModule, base: str, deps: list[str], commands: str,
               attributes: list[str]) -> tuple[str, list[tuple[str, int] | None]]:
    """The cached module of the lemma ``module``: the model's layer ``base`` and the cached
    modules ``deps`` of the lemmas it uses imported, the model's scope restored
    (``#harness_try_scope``), its declarations audited (``#harness_audit_new``); and where
    each of its lines comes from (`module_cache.compile_cached`'s ``origins``)."""

    header = ["import VeilHarness", f"import {commands}", f"import {base}", *(f"import {d}" for d in deps), "",
              _scope_command("#harness_try_scope", attributes), "#harness_audit_begin", "section"]
    body = module.text.rstrip("\n").split("\n")
    origins: list[tuple[str, int] | None] = [None] * len(header)
    origins += [(module.file, line) for line in range(1, len(body) + 1)]
    return "\n".join([*header, *body, "end", AUDIT_END]) + "\n", [*origins, None, None]


@dataclass
class Built:
    """The model with its clauses and the lemma library, built (`build`)."""

    commands: module_cache.CachedModule
    #: The text an attempt takes its imports from: the clause layer's (or the one module's).
    environment: str
    #: The model layer (`M0`), and the clause layer (`M1`): the same module when the model is not split; no
    #: clause layer when only model lemmas were to be built (`build`'s ``only``).
    model: module_cache.CachedModule
    clauses: module_cache.CachedModule | None
    attributes: list[str]
    split: bool
    #: The lemma modules that built, in library order, and why each other did not.
    lemmas: dict[str, module_cache.CachedModule] = field(default_factory=dict)
    lemma_errors: dict[str, list[str]] = field(default_factory=dict)
    #: The builds of modules the model imports from outside the project (`build`'s ``external``).
    external: tuple[Path, ...] = ()

    @property
    def reused(self) -> bool:
        return self.model.reused and (self.clauses is None or self.clauses.reused)

    def modules(self) -> list[module_cache.CachedModule]:
        """What an attempt imports: the clause layer and every lemma module that built."""

        return [self.clauses or self.model, *self.lemmas.values()]

    def folders(self) -> list[Path]:
        found = [m.folder for m in (*self.modules(), self.model, self.commands)] + [p.parent for p in self.external]
        return list(dict.fromkeys(found))


class _NotBuilt(Exception):
    """A lemma module not built because one it uses did not build."""


def build(model: Path, invariants: str, *, root: Path, end: float, library: Library = EMPTY,
          only: set[str] | None = None, text: str | None = None, external: tuple[Path, ...] = ()) -> Built:
    """Build ``model`` with ``invariants`` (split when it can be, `split_texts`) and the lemma
    modules of ``library`` (those named in ``only`` and what they use, when given), or reuse what
    is cached. With ``only`` naming model lemmas alone (and what they use), the clause layer is not
    built: a clause file that does not compile does not stop them. A lemma module that does not build
    is left out with its errors, and so is every module that uses it. Raises `VeilRunnerError` when
    the model, or the clauses that are built, do not build. ``text`` supplies
    a captured model snapshot instead of rereading ``model``. ``external``: the builds of modules the
    model imports from outside the project (`ModelLayer.external_modules`), which every module built
    on the model links."""

    build_harness(root, timeout=max(1, math.ceil(end - time.monotonic())))
    cache = module_cache.directory(root)
    commands = module_cache.compile_cached(COMMANDS.read_text(encoding="utf-8"), root=root, cache=cache, end=end,
                                           native=False)
    split = split_texts(model, invariants, commands.name, text=text)
    wanted = library.modules if only is None else library.closure(m for m in library.modules if m.name in only)
    if any(reserved_name(module.text) for module in wanted) and (
            reserved_name(model.read_text(encoding="utf-8") if text is None else text) or reserved_name(invariants)):
        raise VeilRunnerError(f"`{HELPER_NAMESPACE}` is reserved for lemma helpers")
    clauses_needed = only is None or any(m.kind == CLAUSE for m in wanted)
    m0 = split.compile_prefix(commands, root=root, cache=cache, end=end, external=external) if split else None
    if m0 is None:
        environment = environment_text(model, invariants if clauses_needed else "", commands.name, text=text)
        single = module_cache.compile_cached(environment, root=root, cache=cache, end=end, native=False,
                                             imports=(commands,), external_modules=external)
        built = Built(commands, environment, single, single, local_attributes(environment), False)
    else:
        assert split is not None
        environment = split.m1(m0.name)
        m1 = (module_cache.compile_cached(environment, root=root, cache=cache, end=end, native=False,
                                          imports=(commands, m0), external_modules=external)
              if clauses_needed else None)
        built = Built(commands, environment, m0, m1, split.attributes, True)
    built.external = external
    if not wanted:
        return built
    futures: dict[str, Future] = {}

    def compile_one(module: LemmaModule) -> module_cache.CachedModule:
        if found := problems(module.text, module.file, module.kind, module_name=module.name, replay=True):
            raise _NotBuilt("; ".join(found))
        if (_TEMPORAL_LEMMA.search(lex(module.text).code) and built.clauses is not None
                and _VERIFICATION_DEFERRED in built.clauses.output):
            raise _NotBuilt(DEFERRED_TEMPORAL_LEMMA)
        direct = library.deps(module)
        # Lean loads the modules a dependency imports too: each must be on the search path, not only the
        # ones this module names.
        compiled: dict[str, module_cache.CachedModule] = {}
        for dep in library.closure(direct):
            try:
                compiled[dep.name] = futures[dep.name].result()
            except Exception:
                raise _NotBuilt(f"it uses `{dep.name}`, which did not build") from None
        base = built.model if module.kind == MODEL else built.clauses
        assert base is not None, "a clause lemma is built on the clause layer"
        text, origins = lemma_text(module, base.name, [compiled[d.name].name for d in direct], commands.name,
                                   built.attributes)
        return module_cache.compile_cached(text, root=root, cache=cache, end=end, native=False,
                                           imports=(commands, built.model,
                                                    *([built.clauses] if built.clauses is not None else []),
                                                    *compiled.values()),
                                           origins=origins, external_modules=external)

    # A module waits only for modules before it, which started before it: no worker waits on a queued one.
    with ThreadPoolExecutor(max_workers=LEMMA_BUILDS) as pool:
        for module in wanted:
            futures[module.name] = pool.submit(compile_one, module)
        for module in wanted:
            try:
                built.lemmas[module.name] = futures[module.name].result()
            except module_cache.DeclarationError as exc:
                built.lemma_errors[module.name] = list(exc.lean_errors) or [str(exc)]
            except (VeilRunnerError, _NotBuilt) as exc:
                built.lemma_errors[module.name] = [str(exc)[-MESSAGE_CHARS:]]
    return built


def refused(goal: str) -> list[str]:
    """Why ``goal`` may not be tried: what an attached proof may not hold
    (`lean_policy.attached_proofs`), or text that leaves a comment or a literal
    open, so that the audit after it would not run."""

    found = attached_proofs(goal, "the proof", debug_commands=True)
    text, _ = attempt_text("", "M", goal)
    at = text.rindex(AUDIT_END)
    if any(kind != CODE for kind in lex(text).classes[at:at + len(AUDIT_END)]):
        found.append("the proof leaves a comment or a literal open")
    return found


def _sorry_audit(message: dict) -> bool:
    """Whether ``message`` is the audit refusing ``sorryAx`` alone."""

    named = _UNSUPPORTED.findall(message["text"])
    return message["line"] is None and bool(named) and all(axioms.strip() == "sorryAx" for axioms in named)


def try_proof(model: Path, invariants: str, goal: str, *, root: Path, beam: BeamAttempts, timeout: int = DEFAULT_SECONDS,
              build_timeout: int = LEAN_RUN_SECONDS, deadline: float | None = None,
              library: Library = EMPTY, external: tuple[Path, ...] = ()) -> dict:
    """Try ``goal``, an exported theorem with its proof, against ``model``
    with ``invariants``: built into a cached module first unless it is
    (within ``build_timeout``), then the attempt within ``timeout``. A batch's
    monotonic ``deadline`` bounds both, including the build and cache waits.

    ``closed``: Lean reported no error, no ``sorry``, and the audit of the
    axioms passed. ``errors``, ``goal_states`` (``trace_state``, at the line
    in the goal) and ``warnings`` are Lean's messages. ``not_carried``, if
    any: what the model changed locally that the attempt lacks, so that the
    full check may decide otherwise (``#harness_try_scope``). ``lemmas``,
    with a ``library``: the lemma modules the attempt imported, and those that
    did not build (``not_built``), with their errors.

    The checker formats these diagnostics for the reply and its details artifact."""

    problems = refused(goal)
    if problems:
        raise ValueError("refused: " + "; ".join(problems))
    start = time.monotonic()
    end = min(start + build_timeout, deadline) if deadline is not None else start + build_timeout
    try:
        built_modules = build(model, invariants, root=root, end=end, library=library, external=external)
    except VeilRunnerError as exc:
        what = "did not build in time" if isinstance(exc, VeilTimeoutError) else "did not build"
        return {"closed": False, "build": f"the model with its clauses {what}",
                "errors": [{"severity": "error", "line": None, "column": None, "text": str(exc)}],
                "seconds": round(time.monotonic() - start, 1)}
    built = "cached" if built_modules.reused else f"built in {round(time.monotonic() - start)} s"
    modules = built_modules.modules()
    confirmation = secrets.token_hex(24)
    text, offset = attempt_text(built_modules.environment, [m.name for m in modules], goal,
                                attributes=built_modules.attributes,
                                audit_end=f'#harness_audit_new_confirmed "{confirmation}"')
    mark = time.monotonic()
    result: dict = {"environment": built}
    if library:
        result["lemmas"] = {"imported": list(built_modules.lemmas)}
        if built_modules.lemma_errors:
            result["lemmas"]["not_built"] = built_modules.lemma_errors
    if deadline is not None:
        if mark >= deadline:
            return {**result, "closed": False, "timed_out": True, "errors": [], "seconds": 0}
        timeout = min(timeout, max(1, math.ceil(deadline - mark)))
    goal_lines = len(goal.rstrip("\n").split("\n"))
    environment = module_path_env(*built_modules.folders())
    try:
        timing: dict[str, int] = {}
        result["timing"] = timing
        messages = beam.messages(text, root=root.resolve(), env=environment,
                                 end=min(deadline, mark + timeout) if deadline is not None else mark + timeout,
                                 offset=offset, goal_lines=goal_lines, timing=timing)
        confirmed = [m for m in messages if m["severity"] == "info"
                     and m["line"] is None and m["text"].strip() == confirmation]
        messages = [m for m in messages if m not in confirmed]
        if not confirmed and not any(m["severity"] == "error" or m["kind"] == "hasSorry" for m in messages):
            messages.append({"severity": "error", "line": None, "column": None, "kind": "",
                             "text": "Beam returned no confirmation from the proof audit."})
    except (TimeoutError, VeilTimeoutError):
        return {**result, "closed": False, "timed_out": True, "errors": [],
                "seconds": round(time.monotonic() - mark, 1),
                "next": f"The attempt was stopped at {timeout} s. Split the proof, or try a part with `sorry` "
                        "for the rest."}
    except BeamError as exc:
        return {**result, "closed": False, "seconds": round(time.monotonic() - mark, 1),
                "errors": [{"severity": "error", "line": None, "column": None, "text": str(exc)}]}
    if cut := [m for m in messages if m["kind"] == "outputLimit"]:
        # Too large for Beam: the messages came from batch Lean (`proof_beam.batch_messages`), which says so.
        messages = [m for m in messages if m not in cut]
        result["output_limit"] = cut[0]["text"]
    sorry = any(m["kind"] == "hasSorry" for m in messages)
    errors = [m for m in messages if m["severity"] == "error"]
    if sorry or any(not _sorry_audit(m) for m in errors):
        # The gap is reported already: by its warning, or by the error Lean filled with `sorry`.
        errors = [m for m in errors if not _sorry_audit(m)]
    states = [m for m in messages if m["severity"] == "info" and m["line"] is not None]
    differs = [m for m in messages if m["severity"] == "warning" and m["line"] is None
               and m["text"].startswith(NOT_CARRIED)]
    warnings = [m for m in messages if m["severity"] == "warning" and m not in differs]
    result.update(closed=not errors and not sorry, sorry=sorry, errors=errors, goal_states=states,
                  warnings=warnings, seconds=round(time.monotonic() - mark, 1), raw_messages=messages)
    if differs:
        result["not_carried"] = [m["text"][len(NOT_CARRIED):].strip() for m in differs]
        result["note"] = ("The model changes locally what this attempt does not have (`not_carried`): the full "
                          "check revalidates the proof in the model's own file.")
    return result


#: The most messages a failed attempt summarises in one line each, beyond those it shows (`display`).
OTHER_LINES = 8


def display(result: dict, source: str, body_at: int, show: Collection[str] | str, *,
            clauses: Collection[str] = ()) -> dict:
    """Present an attempt using Lean's positions in the exported file and in the proof body."""
    shown = {key: result[key] for key in ("closed", "seconds", "attached", "attach", "attach_waits_for", "attach_note",
                                          "not_attached", "job_id", "replaced_proofs", "timed_out", "not_carried",
                                          "note", "output_limit", "build", "error", "timing")
             if key in result}
    if result.get("sorry"):
        shown["sorry"] = True
    if failed_lemmas := (result.get("lemmas") or {}).get("not_built"):
        shown["lemmas_not_built"] = list(failed_lemmas)
    if result.get("timed_out") and "next" in result:
        shown["timeout_reason"] = result["next"]

    proof = source[body_at:]
    first_line = source.count("\n", 0, body_at) + 1
    proof_lines = proof.split("\n")
    references = lex(proof).code
    # Shared by every message shown, so a later goal folds what it shares with the one before it.
    last: dict = {}
    texts: list[dict] = []

    def body_line(message: dict) -> int | None:
        line = message.get("line")
        return line - first_line + 1 if isinstance(line, int) and 0 <= line - first_line < len(proof_lines) else None

    for key, limit in (("errors", 2), ("goal_states", 1), ("warnings", 1)):
        if result["closed"] and not show:
            break
        messages, _ = goal_text.collapse(result.get(key, []))
        texts_of = [m["text"] for m in messages]
        if show == "all":
            indices = list(range(len(messages)))
        elif key == "goal_states":
            indices = sorted(range(len(texts_of)), key=lambda i: not goal_text.has_target(texts_of[i]))[:limit]
        else:
            indices = goal_text.priority(texts_of, limit)
        if rest := [i for i in range(len(messages)) if i not in indices]:
            # One line for each message left out, where it is and what it says (all of it is in `details`).
            lines = [(f"body line {at}: " if (at := body_line(messages[i])) is not None else "")
                     + goal_text.preview(next((row for row in texts_of[i].splitlines() if row.strip()), ""), chars=160)
                     for i in rest]
            shown[f"other_{key}"] = lines[:OTHER_LINES] + (
                [f"… {len(lines) - OTHER_LINES} more"] if len(lines) > OTHER_LINES else [])
        if indices:
            shown[key] = []
        for i in indices:
            msg = messages[i]
            brief = {k: msg[k] for k in ("line", "column", "count", "lines") if k in msg}
            if (at := body_line(msg)) is not None:
                brief["body_line"] = at
                if snippet := proof_lines[at - 1].strip():
                    brief["source"] = goal_text.preview(snippet, chars=160)
            scope = "\n".join(references.split("\n")[:at]) if at is not None else references
            brief["text"] = goal_text.compact(msg["text"], proof=scope, clauses=clauses, show=show, last=last)
            texts.append(brief)
            shown[key].append(brief)
    if show != "all":
        abbreviated, legend = goal_text.abbreviate([brief["text"] for brief in texts])
        for brief, text in zip(texts, abbreviated, strict=True):
            brief["text"] = text
        if legend:
            shown["abbreviations"] = legend
    return shown


def details(result: dict, source: str) -> str:
    """Keep full diagnostic text on separate physical lines for artifact readers."""
    sections = ["# Proof attempt"]
    groups = ("errors", "goal_states", "warnings")
    messages = result.get("raw_messages")
    if messages is None:
        messages = [{**m, "severity": m.get("severity", group)} for group in groups for m in result.get(group, [])]
    for message in messages:
        where = f" (line {message['line']})" if message.get("line") is not None else ""
        title = message["severity"].title().replace("_", " ")
        sections.extend((f"## {title}{where}", "    " + message["text"].replace("\n", "\n    ")))
    metadata = {k: v for k, v in result.items() if k not in (*groups, "raw_messages")}
    sections.extend(("## Result", "    " + json.dumps(metadata, ensure_ascii=False, indent=2).replace("\n", "\n    "),
                     "## Source", "    " + source.rstrip().replace("\n", "\n    ")))
    return "\n\n".join(sections) + "\n"
