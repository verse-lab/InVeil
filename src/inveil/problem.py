"""The problem every conclusion of the pipeline is about: the concrete model,
its executable setup, its validation profile, its finite counterpart and
profile, and the manifest sections that name them (`PROTECTED_SECTIONS`, less
the `AGENT_KEYS` the agents write).

The checker's copy is the problem. At stage start the driver records the
package's problem (`record`) in ``<state>/problem/<key>/``, which no agent
turn can read or write (`inveil.state`), and every read of the checker and the
driver goes to that copy:

- `inference.load_inference_manifest` takes the protected sections from it
  (`overlay`);
- the checker's captured inputs, from which every job's snapshot and every
  record's hashes are made, take the files' bytes from it
  (`checker_server.inputs`), and so does currency (`ledger.check_inputs`);
- a run of Lean on a problem file by path is handed the copy's path
  (`resolve`).

The package keeps a copy for agents to read, which the sandbox keeps them from
writing (`driver._guard`). A turn after which it differs from the record fails,
and the package's copy is put back (`diverged`, `restore`): a content check
that tells the agent its view diverged, not a protection, since nothing that
decides reads the package's copy.

A package with no record (a scratch check, the command line) is read as it
stands.
"""

from __future__ import annotations

import json
import os
import secrets
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import safe_io

#: The file of the record naming its sections and files.
PROBLEM_JSON = "problem.json"
#: Files protected whether or not the manifest names them. The concrete model
#: is not one: it is protected under the name the manifest gives it (`model_name`).
PROTECTED_FILES = ("Validate.check.lean",)
#: Default filename when the manifest omits the concrete model name.
LEGACY_MODEL = "Concrete.lean"
PROTECTED_SECTIONS = ("concrete", "validation")
#: Keys of a protected section that are not the problem: the clause file the
#: agents write, the proofs the checker service attaches to it
#: (``check_proof``), the lemma library the checker service compiles for them
#: (``lemmas``, `inveil.lemma_library`), and the agent's own executable setup
#: (``exec_setup``, `lean_policy.agent_setup`). None changes what is to be proved.
AGENT_KEYS = {"concrete": ("invariants", "proofs", "lemmas", "exec_setup")}
#: Where in a manifest the problem's files are named.
NAMED_FILES = (("concrete", "model"), ("concrete", "setup"), ("validation", "profile"),
               ("validation", "theorem_goal_setup"), ("validation", "temporal_profile"), ("validation", "temporal_model"),
               ("concrete", "finite", "model"), ("concrete", "finite", "profile"),
               ("concrete", "finite", "port_map"), ("concrete", "refinement_goal", "abstract_model"),
               ("concrete", "refinement_goal", "map"))


def directory(package: Path) -> Path:
    """Where ``package``'s problem is recorded; not created."""

    from .state import package_key, state_dir

    return state_dir() / "problem" / package_key(package)


def sections(data: dict[str, Any]) -> dict[str, Any]:
    """The protected sections of a manifest, less their `AGENT_KEYS` (None: absent)."""

    found: dict[str, Any] = {}
    for key in PROTECTED_SECTIONS:
        value = data.get(key)
        if isinstance(value, dict) and key in AGENT_KEYS:
            value = {k: v for k, v in value.items() if k not in AGENT_KEYS[key]}
        found[key] = value
    return found


def model_name(data: dict[str, Any]) -> str:
    """The concrete model's package-relative name: the file the manifest
    names (``concrete.model``), or `LEGACY_MODEL` when it names none inside
    the package."""

    entry = data.get("concrete")
    value = entry.get("model") if isinstance(entry, dict) else None
    if isinstance(value, str) and value.strip():
        path = os.path.normpath(value)
        if not os.path.isabs(path) and path.split(os.sep)[0] != "..":
            return path
    return LEGACY_MODEL


def package_model(root: Path, package: Path) -> str | None:
    """The concrete model's name (`model_name`) of the package at ``package``
    below ``root``: from its manifest, read without following a link, with
    the recorded problem's sections when there is a record (`overlay`); None
    when it has no readable manifest."""

    try:
        data = json.loads(safe_io.read_text(root, package / "inference.json"))
    except (OSError, ValueError):
        return None
    if not isinstance(data, dict):
        return None
    try:
        recorded = load(package)
    except OSError:
        recorded = None
    return model_name(overlay(data, recorded) if recorded is not None else data)


def child_model(parent: str, existing: dict[str, Any] | None = None) -> str:
    """The model file of a child package the driver creates from a model of
    its parent (a lift's nested target, an abstraction's child target). The
    rule: the name the child's manifest already gives it, so a child made
    before (under `LEGACY_MODEL`, say) keeps its files and records on a
    re-run or a resumed run; otherwise the file name of ``parent``, the
    parent's own concrete model (``models/Foo_revised.lean`` gives
    ``Foo_revised.lean``). A name that is one of the stages' own files
    (`stages.registry.RESERVED_NAMES`) is refused: ValueError naming the clash."""

    from .stages.registry import model_name_problem

    entry = (existing or {}).get("concrete")
    if isinstance(entry, dict) and isinstance(entry.get("model"), str) and entry["model"].strip():
        name = model_name(existing or {})
    else:
        name = Path(parent).name
    problem = model_name_problem(name)
    if problem is not None:
        raise ValueError(f"cannot create the child package: {problem}")
    return name


def file_names(data: dict[str, Any]) -> list[str]:
    """The problem's files: the concrete model the manifest names
    (`model_name`), `PROTECTED_FILES`, and the other files the manifest
    names when they are files of the package, by package-relative name."""

    names = [model_name(data), *(name for name in PROTECTED_FILES if name != model_name(data))]
    for keys in NAMED_FILES:
        value: object = data
        for key in keys:
            value = value.get(key) if isinstance(value, dict) else None
        if isinstance(value, str) and value.strip():
            path = os.path.normpath(value)
            if not os.path.isabs(path) and path.split(os.sep)[0] != ".." and path not in names:
                names.append(path)
    return names


def overlay(data: dict[str, Any], problem: Problem) -> dict[str, Any]:
    """``data`` with the recorded protected sections, and its own `AGENT_KEYS`."""

    merged = dict(data)
    for key, value in problem.sections.items():
        if value is None:
            merged.pop(key, None)
            continue
        if isinstance(value, dict) and key in AGENT_KEYS:
            current = data.get(key)
            own = current if isinstance(current, dict) else {}
            value = {**value, **{k: v for k, v in own.items() if k in AGENT_KEYS[key]}}
        merged[key] = value
    return merged


@dataclass(frozen=True)
class Problem:
    """A recorded problem: its protected sections, and its files, kept by
    package-relative name below ``root``."""

    root: Path
    sections: dict[str, Any]
    names: tuple[str, ...]

    def path(self, name: str) -> Path:
        return self.root / "files" / name

    def read(self, name: str) -> bytes:
        return safe_io.read_bytes(self.root, self.path(name))


def _read_manifest(package: Path) -> dict[str, Any] | None:
    try:
        data = json.loads(safe_io.read_text(package, package / "inference.json"))
    except (OSError, ValueError):
        return None
    return data if isinstance(data, dict) else None


#: In a record's directory while an agent turn on its package runs (`begin_turn`):
#: one left behind is a turn that did not end (a driver killed mid-turn), or one
#: another driver is running.
TURN = "turn"


#: The mark of each turn this process began (`begin_turn`), by record: what `end_turn` may remove.
_marks: dict[Path, str] = {}


def _mark(recorded: Problem) -> object:
    try:
        return json.loads(safe_io.read_text(recorded.root, recorded.root / TURN))
    except (OSError, ValueError):
        return None


def begin_turn(package: Path) -> None:
    """Mark a turn on ``package`` as running (the driver, before it starts),
    with a mark only this turn's `end_turn` removes. Created only where none
    is: one whose driver runs (another driver's, or another turn of this one
    on the same package) is `TurnRunning`; one whose driver is gone is a turn
    that did not end, put back first (`reconcile`)."""

    recorded = load(package)
    if recorded is None:
        return
    nonce = secrets.token_hex(16)
    body = json.dumps({"pid": os.getpid(), "turn": nonce}).encode()
    for _ in range(2):
        try:
            safe_io.create_bytes(recorded.root, recorded.root / TURN, body)
        except FileExistsError:
            mark = _mark(recorded)
            if isinstance(mark, dict) and mark.get("pid") == os.getpid():
                raise TurnRunning(f"another turn of this driver is running on {package}") from None
            reconcile(package)  # TurnRunning while that driver runs
            continue
        _marks[recorded.root] = nonce
        return
    raise TurnRunning(f"another driver marked a turn on {package} first")


def end_turn(package: Path) -> None:
    """The turn on ``package`` ended, and its copy was checked (`diverged`):
    its own mark removed, never another's."""

    recorded = load(package)
    if recorded is None:
        return
    nonce = _marks.pop(recorded.root, None)
    mark = _mark(recorded)
    if nonce is not None and isinstance(mark, dict) and mark.get("turn") == nonce and mark.get("pid") == os.getpid():
        safe_io.unlink(recorded.root, recorded.root / TURN)


class NoManifest(RuntimeError):
    """The package has no manifest to record: a target starts with its
    concrete model and its manifest, which no stage writes."""


class TurnRunning(RuntimeError):
    """Another driver is running a turn on the package: its problem may not be read now."""


def _alive(pid: object) -> bool:
    """Whether ``pid`` is another running process of this host."""

    if type(pid) is not int or pid <= 0 or pid == os.getpid():
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def reconcile(package: Path) -> list[str]:
    """Before ``package`` is recorded again (stage start): what of its copy
    a turn may have changed since the record, put back. A turn still marked
    (`TURN`) whose driver runs is in flight: `TurnRunning`, nothing is read.
    One whose driver is gone did not end: a copy that differs from the record
    is restored, as after a turn (`diverged`), and the record stands. Without a
    mark, no turn ran since, and a difference is the operator's edit, which the
    record takes. Returns what was restored."""

    recorded = load(package)
    if recorded is None or not os.path.lexists(recorded.root / TURN):
        return []
    try:
        mark = json.loads(safe_io.read_text(recorded.root, recorded.root / TURN))
    except (OSError, ValueError):
        mark = None
    if isinstance(mark, dict) and _alive(mark.get("pid")):
        raise TurnRunning(f"another driver (pid {mark['pid']}) is running a turn on {package}")
    changed = diverged(package, recorded)
    if changed:
        restore(package, recorded)
    safe_io.unlink(recorded.root, recorded.root / TURN)
    return changed


def record(package: Path) -> Problem | None:
    """Record ``package``'s problem as it stands (the driver, at stage start,
    outside any agent turn); None when it has no manifest. A file is read
    without following a link (`safe_io`): one that is a link is not recorded,
    and the stage refuses to start on it (`stages.Stage.input_problem`)."""

    from .state import private_directory

    package = Path(package).resolve()
    data = _read_manifest(package)
    if data is None:
        return None
    root = private_directory(directory(package))
    names = []
    for name in file_names(data):
        try:
            content = safe_io.read_bytes(package, package / name)
        except OSError:
            continue
        target = root / "files" / name
        try:
            if safe_io.read_bytes(root, target) == content:
                names.append(name)
                continue
        except OSError:
            pass
        safe_io.write_bytes(root, target, content)
        names.append(name)
    # Last, and whole: a reader sees the files the record names.
    safe_io.write_json(root, root / PROBLEM_JSON, {"package": str(package), "sections": sections(data),
                                                  "files": names})
    return Problem(root, sections(data), tuple(names))


def load(package: Path) -> Problem | None:
    """``package``'s recorded problem, or None when there is none, or none
    this process may read (an agent's own checks, in the sandbox that denies
    the state directory, read the package as it stands)."""

    from .state import state_dir

    root = directory(Path(package).resolve())
    if not root.is_relative_to(state_dir()):
        return None
    try:
        data = json.loads(safe_io.read_text(root, root / PROBLEM_JSON))
    except FileNotFoundError:
        return None
    except PermissionError:
        from .simulation import SCRATCH_BUILD_ENV

        if not os.environ.get(SCRATCH_BUILD_ENV):
            # Not an agent's own check in its sandbox: the checker or the driver, which must
            # read the record. Reading the package's copy instead is a misconfiguration.
            print(f"inveil: warning: the recorded problem {root} is not readable here; reading the package "
                  f"{package} as it stands", file=sys.stderr, flush=True)
        return None
    except (OSError, ValueError) as exc:
        raise OSError(f"the recorded problem {root} does not read: {exc}") from exc
    if not (isinstance(data, dict) and isinstance(data.get("sections"), dict)
            and isinstance(data.get("files"), list) and all(isinstance(n, str) for n in data["files"])):
        raise OSError(f"the recorded problem {root} is malformed")
    return Problem(root, data["sections"], tuple(data["files"]))


def _recorded(root: Path, path: Path) -> tuple[Problem, str] | None:
    """The record ``path`` (a file of the package at ``root``) is read from,
    and its name there; None when it is not one of a recorded problem's files."""

    problem = load(root)
    if problem is None:
        return None
    # Its directory resolved (/tmp and /var are aliases on macOS), never the file itself.
    path = Path(path).absolute()
    name = os.path.normpath(os.path.relpath(path.parent.resolve() / path.name, Path(root).resolve()))
    return (problem, name) if name in problem.names else None


def resolve(root: Path, path: Path) -> Path:
    """Where a run of Lean on ``path``, a file of the package at ``root``,
    reads it: the recorded copy when it is one of the problem's files."""

    found = _recorded(root, path)
    return found[0].path(found[1]) if found is not None else path


def read_bytes(root: Path, path: Path) -> bytes:
    """``path``'s bytes as the checker reads them: the recorded copy's when
    it is one of the problem's files; no link followed."""

    found = _recorded(root, path)
    return found[0].read(found[1]) if found is not None else safe_io.read_bytes(root, path)


def diverged(package: Path, problem: Problem) -> list[str]:
    """What of the package's copy differs from the record: files changed,
    gone or made links, and the manifest's protected sections."""

    package = Path(package).resolve()
    changed = []
    for name in problem.names:
        try:
            current: bytes | None = safe_io.read_bytes(package, package / name)
        except OSError:
            current = None
        if current != problem.read(name):
            changed.append(name)
    data = _read_manifest(package)
    if data is None or sections(data) != problem.sections:
        changed.append("inference.json (" + ", ".join(PROTECTED_SECTIONS) + ")")
    return changed


def restore(package: Path, problem: Problem) -> None:
    """Put the record back in the package's copy: its files (a link in a
    file's place is replaced, never followed) and the manifest's protected
    sections, keeping the rest of the manifest as the agent left it."""

    package = Path(package).resolve()
    for name in problem.names:
        content = problem.read(name)
        try:
            if safe_io.read_bytes(package, package / name) == content:
                continue
        except OSError:
            pass
        safe_io.write_bytes(package, package / name, content)
    data = _read_manifest(package)
    if data is None or sections(data) != problem.sections:
        safe_io.write_text(package, package / "inference.json",
                           json.dumps(overlay(data or {}, problem), indent=2) + "\n")
