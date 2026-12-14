"""Confirming a Veil invariant with TLAPS, against the TLA+ it was translated from.

A TLAPS-Bench package is a hand translation of a TLA+ specification, so an
inductive invariant for the Veil model proves the TLA+ theorem only if the
translation is right — and nothing machine-checks that it is. This module
closes the gap from the other side. The invariant the pipeline found is
translated back into TLA+, written into the upstream module task, and graded by
the upstream benchmark's own checker (``tlaps-bench check``), which locks the
theorem statements, rejects omitted or cheating proofs, and runs ``tlapm``.

A pass is a TLAPS proof of the original theorem, whatever the faults of the
forward translation. Whether that proof is *our* invariant is a separate,
structural question (`translation_issues`): the back-translation may only map
the Veil clauses one to one and add the type facts Veil's sorts gave for free.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .lean import VeilRunnerError, VeilTimeoutError
from .manifest import ManifestError, mapping

#: Overrides where the upstream checkout lives.
ROOT_ENV = "TLAPS_BENCH_ROOT"
DEFAULT_ROOT = Path.home() / "github" / "tlaps-bench"
MODULE_TREE = Path("benchmark") / "proof-from-scratch-module"

#: The package-relative directory holding the flattened module task.
WORKSPACE = "tlaps"
TRANSLATION_FILE = "translation.json"
RESULT_FILE = "tlaps-result.json"
INVARIANT_NAME = "IndInv"

#: Runs upstream's checker unchanged except for CPU pinning. Upstream pins a
#: proof-from-scratch check to fixed CPUs (`os.sched_setaffinity`) so grading
#: budgets are comparable across machines; macOS has no affinity API, and the
#: pinning has no bearing on whether a proof is accepted, so it is a no-op here.
_CHECK_SHIM = """
import contextlib, os, sys
import common.check_proof as check_proof
if not hasattr(os, "sched_setaffinity"):
    check_proof.cpu_limit = lambda cpus, key: contextlib.nullcontext()
from tlaps_bench.cli import main
sys.exit(main(sys.argv[1:]))
"""

_HELPERS = re.compile(r"\\\* BEGIN AGENT HELPERS\n(?P<body>.*?)\\\* END AGENT HELPERS", re.S)
_PROOF = re.compile(r"\\\* BEGIN AGENT PROOF (?P<unit>\S+)\n(?P<body>.*?)\\\* END AGENT PROOF", re.S)
_DEFINITION = re.compile(r"^(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?:\([^)]*\))?\s*==", re.M)
_CONJUNCTION = re.compile(r"\s*(?:/\\\s*)?[A-Za-z_]\w*(?:\s*/\\\s*[A-Za-z_]\w*)*\s*")
_VEIL_CLAUSE = re.compile(r"^\s*(?:invariant|safety)\s*\[(?P<name>[A-Za-z_][\w']*)\]", re.M)


@dataclass(frozen=True)
class UpstreamSpec:
    """Where a package's model came from in TLAPS-Bench."""

    commit: str
    #: The module task, relative to ``benchmark/proof-from-scratch-module``.
    module: str
    #: Each safety clause of the model and the upstream proof units it states
    #: (two upstream theorems can state the same formula).
    units: dict[str, tuple[str, ...]]
    #: The translation's notes (state and action mapping), relative to this
    #: repository's root: the back-translation needs them, but they are not a
    #: package input, so neither inference arm is handed them.
    notes: str | None = None

    def unit_ids(self) -> list[str]:
        return list(dict.fromkeys(u for units in self.units.values() for u in units))


def parse_upstream(value: object) -> UpstreamSpec:
    """Accept a module task ID or an explicit path within the upstream repo."""
    data = mapping(value, "upstream")
    if data.get("benchmark") != "tlaps-bench":
        raise ManifestError("upstream.benchmark must be 'tlaps-bench'")
    fields: dict[str, str] = {}
    for key in ("commit", "module"):
        item = data.get(key)
        if not isinstance(item, str) or not item.strip():
            raise ManifestError(f"upstream.{key} must be a non-empty string")
        fields[key] = item.strip()
    if not re.fullmatch(r"[0-9a-f]{7,40}", fields["commit"]):
        raise ManifestError("upstream.commit must be a git commit hash")
    module = Path(fields["module"])
    if module.is_absolute() or ".." in module.parts or module.suffix != ".tla":
        raise ManifestError("upstream.module must be a relative path to a .tla module task")
    # Manifests may name the full source path to distinguish the upstream's
    # several benchmark trees. Internally the grader uses a module-task ID.
    if module.is_relative_to(MODULE_TREE):
        fields["module"] = module.relative_to(MODULE_TREE).as_posix()
    raw_units = mapping(data.get("units"), "upstream.units")
    units: dict[str, tuple[str, ...]] = {}
    for clause, value in raw_units.items():
        ids = [value] if isinstance(value, str) else value
        if not isinstance(ids, list) or not ids or not all(isinstance(v, str) and v.strip() for v in ids):
            raise ManifestError("upstream.units must map each safety clause to a proof unit id or a list of them")
        units[str(clause)] = tuple(v.strip() for v in ids)
    if not units:
        raise ManifestError("upstream.units must map each safety clause to a proof unit id")
    notes = data.get("notes")
    if notes is not None and (not isinstance(notes, str) or not notes.strip()):
        raise ManifestError("upstream.notes must be a non-empty string when present")
    return UpstreamSpec(
        commit=fields["commit"],
        module=fields["module"],
        units=units,
        notes=notes.strip() if isinstance(notes, str) else None,
    )


# --- the upstream checkout ---------------------------------------------------
#
# The grader's code comes from the installed checkout; the task text it grades
# against is read from git at the package's own commit. Packages translated
# from different upstream commits can then be checked without switching the
# checkout, and the statement lock compares against exactly the text the model
# was translated from.


def tlaps_bench_root() -> Path:
    raw = os.environ.get(ROOT_ENV)
    root = Path(raw).expanduser().resolve() if raw else DEFAULT_ROOT
    if not (root / "src" / "tlaps_bench").is_dir() or not (root / ".git").exists():
        raise VeilRunnerError(
            f"cannot locate a TLAPS-Bench checkout at {root}; clone "
            "https://github.com/specular-org/TLAPS-Bench, run make setup, "
            f"and set {ROOT_ENV} if it lives elsewhere"
        )
    return root


def _git(root: Path, *args: str) -> bytes:
    completed = subprocess.run(["git", "-C", str(root), *args], capture_output=True, check=False)
    if completed.returncode:
        detail = completed.stderr.decode(errors="replace").strip()
        raise VeilRunnerError(f"git {' '.join(args)} failed in {root}: {detail}")
    return completed.stdout


def checkout_commit(root: Path) -> str:
    """The commit of the checker code that grades."""

    return _git(root, "rev-parse", "HEAD").decode().strip()


def module_sources(root: Path, spec: UpstreamSpec) -> dict[str, bytes]:
    """The module task and everything it reads, at the package's commit: flat.

    Upstream's checker stages ``--benchmark-dir/*.tla`` only, so the module's
    declared context and the modules in its ``<Module>/`` subdirectory are
    laid side by side, as the upstream runner does for an agent.
    """

    tree = MODULE_TREE.as_posix()
    try:
        manifest = json.loads(_git(root, "show", f"{spec.commit}:{tree}/manifest.json"))
    except json.JSONDecodeError as exc:
        raise VeilRunnerError(f"unreadable module manifest at {spec.commit[:12]}: {exc}") from exc
    entry = next(
        (t for t in manifest.get("module_tasks", []) if t.get("spec", {}).get("task_id") == spec.module),
        None,
    )
    if entry is None:
        raise VeilRunnerError(f"{spec.module} is not a module task at TLAPS-Bench {spec.commit[:12]}")
    declared = {u["task_id"] for u in entry["spec"].get("proof_units", [])}
    missing = sorted(set(spec.unit_ids()) - declared)
    if missing:
        raise VeilRunnerError(f"{spec.module} has no proof unit {', '.join(missing)}")
    paths = [spec.module, *entry.get("context", [])]
    subdir = Path(spec.module).with_suffix("").as_posix()
    try:
        listing = _git(root, "ls-tree", "--name-only", f"{spec.commit}:{tree}/{subdir}")
    except VeilRunnerError:
        listing = b""  # the module has no subdirectory
    paths.extend(f"{subdir}/{name}" for name in listing.decode().split() if name.endswith(".tla"))
    sources: dict[str, bytes] = {}
    for rel in dict.fromkeys(paths):
        name = Path(rel).name
        content = _git(root, "show", f"{spec.commit}:{tree}/{rel}")
        if name in sources and sources[name] != content:
            raise VeilRunnerError(f"{spec.module}: two context modules are both named {name}")
        sources[name] = content
    return sources


def prepare_workspace(package: Path, spec: UpstreamSpec, root: Path | None = None) -> Path:
    """Lay the module task out under ``<package>/tlaps``; keep any edits already there."""

    root = root or tlaps_bench_root()
    workspace = package / WORKSPACE
    workspace.mkdir(parents=True, exist_ok=True)
    for name, content in module_sources(root, spec).items():
        target = workspace / name
        if not target.exists():
            target.write_bytes(content)
    return workspace / Path(spec.module).name


# --- the structural gate ---------------------------------------------------


def veil_clauses(*texts: str) -> list[str]:
    """Names of the ``safety`` and ``invariant`` clauses in Veil sources."""

    names: list[str] = []
    for text in texts:
        names.extend(m.group("name") for m in _VEIL_CLAUSE.finditer(text))
    return list(dict.fromkeys(names))


def _strip_comments(text: str) -> str:
    text = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    return re.sub(r"\\\*[^\n]*", " ", text)


def _definition_body(helpers: str, name: str) -> str | None:
    """The text of ``name == ...`` up to the next column-zero definition."""

    starts = list(_DEFINITION.finditer(helpers))
    for index, match in enumerate(starts):
        if match.group("name") == name:
            end = starts[index + 1].start() if index + 1 < len(starts) else len(helpers)
            return helpers[match.end():end]
    return None


def translation_issues(module_text: str, translation: object, clauses: list[str], units: list[str]) -> list[str]:
    """Why this back-translation is not demonstrably the Veil invariant.

    The gate is structural, because semantic equivalence of a TLA+ formula
    and a Lean one is not something a checker can decide: ``IndInv`` must be
    a bare conjunction of named definitions; each Veil clause maps to exactly
    one of them; every other conjunct is declared as a type fact, with the
    reason Veil's sorts made it free; and each target proof mentions
    ``IndInv``. A reviewer reads the mapping; this makes sure there is one.
    """

    issues: list[str] = []
    try:
        data = mapping(translation, "translation")
        mapped = mapping(data.get("clauses"), "translation.clauses")
        types = mapping(data.get("types", {}), "translation.types")
    except ManifestError as exc:
        return [str(exc)]
    if data.get("invariant", INVARIANT_NAME) != INVARIANT_NAME:
        issues.append(f"translation.invariant must be {INVARIANT_NAME!r}")
    helpers_match = _HELPERS.search(module_text)
    if helpers_match is None:
        return issues + ["the module has no AGENT HELPERS region"]
    helpers = _strip_comments(helpers_match.group("body"))
    defined = {m.group("name") for m in _DEFINITION.finditer(helpers)}

    unmapped = [c for c in clauses if c not in mapped]
    if unmapped:
        issues.append("Veil clauses with no TLA+ counterpart: " + ", ".join(unmapped))
    unknown = [c for c in mapped if c not in clauses]
    if unknown:
        issues.append("translation.clauses names clauses the Veil invariant does not have: " + ", ".join(unknown))
    targets = [str(v) for v in mapped.values()]
    if len(set(targets)) != len(targets):
        issues.append("two Veil clauses map to the same TLA+ definition")
    for name, reason in types.items():
        if not isinstance(reason, str) or not reason.strip():
            issues.append(f"type conjunct {name} needs a reason")
    overlap = set(targets) & set(types)
    if overlap:
        issues.append("listed both as a translated clause and as a type fact: " + ", ".join(sorted(overlap)))
    for name in [*targets, *types]:
        if name not in defined:
            issues.append(f"{name} is not defined in AGENT HELPERS")

    body = _definition_body(helpers, INVARIANT_NAME)
    if body is None:
        issues.append(f"AGENT HELPERS does not define {INVARIANT_NAME}")
    elif not _CONJUNCTION.fullmatch(body):
        issues.append(f"{INVARIANT_NAME} must be a conjunction of named definitions and nothing else")
    else:
        conjuncts = re.findall(r"[A-Za-z_]\w*", body)
        expected = set(targets) | set(types)
        if set(conjuncts) != expected:
            extra = sorted(set(conjuncts) - expected)
            absent = sorted(expected - set(conjuncts))
            if extra:
                issues.append(f"{INVARIANT_NAME} has undeclared conjuncts: " + ", ".join(extra))
            if absent:
                issues.append(f"{INVARIANT_NAME} omits declared conjuncts: " + ", ".join(absent))

    proofs = {m.group("unit"): m.group("body") for m in _PROOF.finditer(module_text)}
    for unit in units:
        if unit not in proofs:
            issues.append(f"no AGENT PROOF region for {unit}")
        elif INVARIANT_NAME not in proofs[unit]:
            issues.append(f"the proof of {unit} does not use {INVARIANT_NAME}")
    return issues


# --- running and reading the upstream checker ------------------------------


@dataclass(frozen=True)
class TlapsResult:
    #: ``confirmed``: every target unit is proved and the proof is the Veil
    #: invariant; ``proved_unconfirmed``: proved, but the gate failed;
    #: ``not_proved``; ``error``: the checker did not reach a verdict.
    status: str
    units: dict[str, bool] = field(default_factory=dict)
    cheats: tuple[str, ...] = ()
    translation_issues: tuple[str, ...] = ()
    verdict_line: str = ""
    errors: tuple[str, ...] = ()
    commit: str = ""
    #: The checker code that graded (the checkout's commit).
    checker_commit: str = ""
    seconds: float = 0.0
    #: Upstream's own report, for debugging a proof; not recorded.
    output: str = ""

    def to_object(self) -> dict[str, Any]:
        return {
            "result": self.status,
            "units": dict(self.units),
            "cheats": list(self.cheats),
            "translation_issues": list(self.translation_issues),
            "verdict": self.verdict_line,
            "errors": list(self.errors),
            "upstream_commit": self.commit,
            "checker_commit": self.checker_commit,
            "seconds": round(self.seconds, 1),
        }


MODULE_RESULT = "MODULE-RESULT: "


def parse_check_output(output: str, units: list[str]) -> tuple[dict[str, bool], list[str], str, list[str]]:
    """Per-unit verdicts, cheat codes, the verdict line and errors, from the
    checker's stdout (only: its stderr carries tlapm's and SANY's diagnostics,
    which quote the agent's module).

    Upstream emits exactly one ``MODULE-RESULT`` line. A second one, wherever
    it came from (an echo of the module, say), makes the output ambiguous, and
    an ambiguous output proves nothing: no verdicts at all."""

    found: list[str] = []
    cheats: list[str] = []
    verdict = ""
    errors: list[str] = []
    for line in output.splitlines():
        if line.startswith(MODULE_RESULT):
            found.append(line[len(MODULE_RESULT):])
        elif line.startswith("CHEAT-DETECTED: "):
            cheats.append(line[len("CHEAT-DETECTED: "):].strip())
        elif line.startswith(("PASS", "FAIL")):
            verdict = line.strip()
        elif line.startswith("ERROR"):
            errors.append(line.strip())
    if not found:
        return {}, cheats, verdict, errors or ["the checker reported no MODULE-RESULT"]
    if len(found) > 1:
        return {}, cheats, verdict, [*errors, f"the checker's output holds {len(found)} MODULE-RESULT lines, not one"]
    try:
        report = json.loads(found[0])
    except json.JSONDecodeError:
        return {}, cheats, verdict, [*errors, "unreadable MODULE-RESULT line"]
    trusted = report.get("trusted_proof_unit_ids") if isinstance(report, dict) else None
    if not isinstance(trusted, list) or not all(isinstance(unit, str) for unit in trusted):
        return {}, cheats, verdict, [*errors, "MODULE-RESULT has no list of trusted proof units"]
    return {unit: unit in trusted for unit in units}, cheats, verdict, errors


def _java_env() -> dict[str, str]:
    """The environment for upstream's checker, with a JDK on PATH.

    macOS's ``/usr/bin/java`` is a stub without a JDK, and Homebrew's openjdk
    is keg-only; SANY needs a real one.
    """

    env = dict(os.environ)
    candidates = [env.get("JAVA_HOME")]
    brew = shutil.which("brew")
    if brew:
        prefix = subprocess.run([brew, "--prefix", "openjdk"], text=True, capture_output=True, check=False)
        if prefix.returncode == 0:
            candidates.append(str(Path(prefix.stdout.strip()) / "libexec/openjdk.jdk/Contents/Home"))
    for home in candidates:
        if home and (Path(home) / "bin" / "java").is_file():
            env["JAVA_HOME"] = home
            env["PATH"] = f"{Path(home) / 'bin'}{os.pathsep}{env.get('PATH', '')}"
            break
    return env


def check(package: Path, spec: UpstreamSpec, *, clauses: list[str], timeout: int = 1800) -> TlapsResult:
    """Grade ``<package>/tlaps/<Module>.tla`` with upstream's checker.

    The canonical context is staged afresh from git at the package's commit,
    never from the package, so an edited Defs file in the workspace cannot
    change what is graded.
    """

    import time

    root = tlaps_bench_root()
    module = package / WORKSPACE / Path(spec.module).name
    if not module.is_file():
        raise VeilRunnerError(f"no back-translated module at {module}")
    units = spec.unit_ids()
    try:
        translation: object = json.loads((package / WORKSPACE / TRANSLATION_FILE).read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        translation = None
        gate = [f"cannot read {WORKSPACE}/{TRANSLATION_FILE}: {exc}"]
    else:
        gate = translation_issues(module.read_text(encoding="utf-8"), translation, clauses, units)

    canonical = Path(tempfile.mkdtemp(prefix="inveil-tlaps-"))
    started = time.monotonic()
    try:
        for name, content in module_sources(root, spec).items():
            (canonical / name).write_bytes(content)
        command = [
            "uv", "run", "--project", str(root), "python", "-c", _CHECK_SHIM,
            "check", str(module), "--mode", "proof-from-scratch",
            "--benchmark-dir", str(canonical), "--timeout", str(timeout), "--no-git-track",
        ]
        try:
            completed = subprocess.run(
                command, cwd=root, env=_java_env(), text=True, capture_output=True,
                timeout=timeout + 300, check=False,
            )
        except subprocess.TimeoutExpired as exc:
            raise VeilTimeoutError(f"tlaps-bench check timed out after {timeout + 300}s") from exc
        except FileNotFoundError as exc:
            raise VeilRunnerError("uv is required to run the TLAPS-Bench checker") from exc
    finally:
        shutil.rmtree(canonical, ignore_errors=True)
    seconds = time.monotonic() - started

    verdicts, cheats, verdict, errors = parse_check_output(completed.stdout, units)
    if not verdicts:
        status = "error"
    elif all(verdicts.values()) and not cheats:
        status = "confirmed" if not gate else "proved_unconfirmed"
    else:
        status = "not_proved"
    return TlapsResult(
        status=status,
        units=verdicts,
        cheats=tuple(cheats),
        translation_issues=tuple(gate),
        verdict_line=verdict,
        errors=tuple(errors),
        commit=spec.commit,
        checker_commit=checkout_commit(root),
        seconds=seconds,
        output=completed.stdout + completed.stderr,
    )
