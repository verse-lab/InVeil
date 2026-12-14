"""Running ``lean`` as Lake would, without starting Lake for every run.

``lake lean F`` builds F's imports, then runs the toolchain's ``lean F --setup
S`` under ``lake env``'s environment, where S is what ``lake setup-file F``
prints: the import artifacts, plugins and dynlibs for F's imports. Each start
of Lake costs one to two seconds, which every check, cached module and
diagnostic paid. This module computes what Lake provides once and reuses it:

- the environment (`environment`): what ``lake env`` sets, kept as a template
  whose search paths (``LEAN_PATH``, ``PATH``, ...) are prefixed to the
  caller's own, as Lake prefixes them;
- the module setup (`module_setup`): what ``lake setup-file`` prints for one
  import set. Lean itself reads the import set from the file's header
  (``lean --deps-json``); a cache miss runs ``lake setup-file`` on the file,
  which also builds its imports, as ``lake lean`` would.

Both are keyed on everything they depend on: the toolchain and the Lake
workspace (`module_cache.toolchain_key`, the lakefile), the variables Lake
reads, and for a setup the project's Lean sources (a changed source is rebuilt
by the next miss, as by ``lake lean``) and the import set. A cached setup whose
import artifacts no longer all exist is computed again.

They live in the module cache's directory (`module_cache.directory`): private,
outside every agent's reach for the checker service, and in the agent's own
scratch directory for its scratch checks. Each entry names its key, so an
entry under another name is never used.

The setup is passed as Lake passes it, whole: its ``plugins`` and ``dynlibs``
lists reach Lean unchanged.

``$INVEIL_DIRECT_LEAN=0`` runs every command through Lake as before.
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
import time
from collections.abc import Iterator, Mapping, Sequence
from pathlib import Path
from typing import Any

from . import safe_io
from .lean import VeilRunnerError, VeilTimeoutError, ensure_private_dir, run_command

DIRECT_ENV = "INVEIL_DIRECT_LEAN"
#: The search paths Lake prefixes to the caller's; a sentinel stands for the
#: caller's value when the template is taken.
PATH_VARIABLES = ("LEAN_PATH", "LEAN_SRC_PATH", "PATH", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH")
_SENTINEL = "/@inveil-inherited@"
#: Set by the shell that ran the dump, not by Lake.
_LAKE_ONLY = ("_",)
#: The project's own Lean sources (its ``lean_lib``\\ s): a setup is computed
#: again when one changes, so that the miss rebuilds it.
PROJECT_SOURCES = ("VeilRefinement", "VeilRefinement.lean", "VeilHarness", "VeilHarness.lean")
_SETUP_TIMEOUT = 600


def enabled(env: Mapping[str, str] | None = None) -> bool:
    return (os.environ if env is None else env).get(DIRECT_ENV, "1").strip().lower() not in (
        "0", "false", "no", "off")


def _directory(root: Path) -> Path:
    from .module_cache import directory

    path = directory(root) / "lake-setup"
    if not ensure_private_dir(path):
        raise VeilRunnerError(f"refusing the Lake setup cache {path}: it must be a private directory")
    return path


def _load(folder: Path, kind: str, key: str) -> Any | None:
    """The value stored under ``key``, or None when there is none."""

    try:
        stored = json.loads(safe_io.read_text(folder, folder / f"{kind}-{key}.json"))
        if stored.get("key") == key:
            return stored["value"]
    except (OSError, UnicodeError, ValueError, KeyError, TypeError):
        pass
    return None


#: Entries of each kind kept: a new one evicts the oldest beyond this.
KEEP = 64


def _store(folder: Path, kind: str, key: str, value: Any) -> Path:
    path = folder / f"{kind}-{key}.json"
    safe_io.write_text(folder, path, json.dumps({"key": key, "value": value}))
    _evict(folder, f"{kind}-")
    return path


def _evict(folder: Path, prefix: str) -> None:
    """Keep the `KEEP` newest files whose names start with ``prefix``."""

    try:
        entries = sorted((entry.lstat().st_mtime_ns, entry) for entry in folder.iterdir()
                         if entry.name.startswith(prefix))
        for _, entry in entries[:-KEEP]:
            safe_io.unlink(folder, entry)
    except OSError:
        pass


def _lake_inputs(root: Path) -> hashlib._Hash:
    """The toolchain, the workspace and the variables Lake reads."""

    from .module_cache import toolchain_key

    # v2: `toolchain_key` hashes every project olean, submodules included.
    digest = hashlib.sha256(b"inveil-lake-setup-v2\0" + toolchain_key(root).encode() + b"\0")
    digest.update(str(root.resolve()).encode() + b"\0")
    read = {name: value for name, value in os.environ.items()
            if name in ("HOME", "ELAN_HOME", "ELAN_TOOLCHAIN") or (
                name.startswith(("LAKE", "LEAN", "ELAN")) and name not in PATH_VARIABLES)}
    digest.update(json.dumps(read, sort_keys=True).encode())
    return digest


def environment(root: Path, *, timeout: int) -> dict[str, Any]:
    """What ``lake env`` sets in ``root``: ``fixed`` variables and ``prefixed``
    search paths (`PATH_VARIABLES`), as a template (`apply`)."""

    key = _lake_inputs(root).hexdigest()
    folder = _directory(root)
    cached = _load(folder, "env", key)
    if isinstance(cached, dict):
        return cached
    # Each search path starts with a sentinel standing for the caller's value
    # (still followed by this process's, which Lake itself may need).
    base = {**os.environ, **{name: os.pathsep.join([_SENTINEL + name, *filter(None, [os.environ.get(name)])])
                             for name in PATH_VARIABLES}}
    # Not `env` or `printenv`: macOS drops DYLD_* when it starts a system binary.
    dump = "import json, os; print(json.dumps(dict(os.environ)))"
    ran = run_command(["lake", "env", sys.executable, "-I", "-c", dump], cwd=root, timeout=timeout, env=base)
    if ran.returncode:
        raise VeilRunnerError(f"lake env failed in {root}:\n{ran.stdout}{ran.stderr}")
    try:
        seen = json.loads(ran.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError) as exc:
        raise VeilRunnerError(f"could not read lake env's environment: {exc}") from exc
    fixed: dict[str, str] = {}
    prefixed: dict[str, str] = {}
    for name, value in seen.items():
        if name in _LAKE_ONLY:
            continue
        if name in PATH_VARIABLES and value.endswith(base[name]):
            # Lake prefixed its own entries to what it was given.
            prefix = value[:-len(base[name])]
            if prefix:
                prefixed[name] = prefix.rstrip(os.pathsep)
        elif _SENTINEL in value:
            raise VeilRunnerError(f"lake env rewrites {name} in a way this cannot reproduce: {value[:200]}")
        elif base.get(name) != value:
            fixed[name] = value
    if "LEAN" not in fixed:
        raise VeilRunnerError("lake env names no Lean binary (LEAN)")
    value = {"fixed": fixed, "prefixed": prefixed}
    _store(folder, "env", key, value)
    return value


def apply(template: Mapping[str, Any], env: Mapping[str, str] | None = None) -> dict[str, str]:
    """The variables a command run under ``lake env`` gets, over the inherited
    environment and ``env`` (the caller's additions), for `run_command`."""

    inherited = {**os.environ, **(env or {})}
    result = {**(env or {}), **template["fixed"]}
    for name, prefix in template["prefixed"].items():
        rest = inherited.get(name)
        result[name] = prefix + os.pathsep + rest if rest else prefix
    return result


def _sources_key(root: Path) -> str:
    digest = hashlib.sha256()
    for name in PROJECT_SOURCES:
        path = root / name
        files = sorted(path.rglob("*.lean")) if path.is_dir() else [path] if path.is_file() else []
        for file in files:
            info = file.stat()
            digest.update(f"{file.relative_to(root)}:{info.st_size}:{info.st_mtime_ns}\0".encode())
    return digest.hexdigest()


def _header(lean: str, source: Path, *, root: Path, timeout: int) -> dict[str, Any] | None:
    """The file's imports as Lean reads its header (``lean --deps-json``), or
    None when Lean reports a problem with it (Lake then reports it as before)."""

    # It reads only the header, but of an agent-derived file: confined, with nothing to write.
    with tempfile.TemporaryDirectory(prefix="inveil-header-") as nothing:
        ran = run_command([lean, "--deps-json", str(source)], cwd=root, timeout=timeout, confine=[Path(nothing)])
    try:
        (entry,) = json.loads(ran.stdout)["imports"]
    except (ValueError, KeyError, TypeError):
        return None
    if ran.returncode or entry.get("errors") or not isinstance(entry.get("result"), dict):
        return None
    return dict(entry["result"])


def _artifacts(value: object) -> Iterator[str]:
    """The paths in a setup's `importArts`: per module a list of paths (Lake before
    v4.35) or of lists of them, one per kind of artifact (v4.35)."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for item in value.values():
            yield from _artifacts(item)
    elif isinstance(value, list):
        for item in value:
            yield from _artifacts(item)


def module_setup(source: Path, *, root: Path, lean: str, env: Mapping[str, str] | None,
                 timeout: int) -> dict[str, Any] | None:
    """What ``lake setup-file`` prints for ``source``'s import set (under the
    caller's ``env``), from the cache or by running it; None when ``source``'s
    header is not one to cache (Lake then runs as before)."""

    header = _header(lean, source, root=root, timeout=timeout)
    if header is None:
        return None
    # Lake lists the artifacts of the workspace's modules only; one the caller's
    # own search path holds (a cached module, named by its content) Lean finds
    # there. So the setup is shared by every file importing the same workspace
    # modules, whichever cached modules it imports besides.
    private = _private_imports(header, env)
    shared = {**header, "imports": [item for item in header.get("imports", []) if item.get("module") not in private]}
    digest = _lake_inputs(root)
    digest.update(_sources_key(root).encode() + b"\0" + json.dumps(shared, sort_keys=True).encode())
    key = digest.hexdigest()
    folder = _directory(root)
    cached = _load(folder, "setup", key)
    if isinstance(cached, dict) and all(Path(path).is_file() for path in _artifacts(cached.get("importArts", {}))):
        return cached
    # Unconfined (`inveil.lean_sandbox`): Lake reads only the file's import header,
    # which lean_policy limits to the project's modules, and builds those, never agent code;
    # it must write the checkout's build.
    ran = run_command(["lake", "setup-file", str(source)], cwd=root, timeout=timeout, env=env)
    if ran.returncode:
        raise VeilRunnerError(f"could not prepare {source.name}:\n{ran.stdout}{ran.stderr}")
    try:
        setup = json.loads(ran.stdout)
    except ValueError as exc:
        raise VeilRunnerError(f"invalid Lake module setup for {source.name}: {exc}") from exc
    if not isinstance(setup, dict):
        raise VeilRunnerError(f"invalid Lake module setup for {source.name}")
    if not private & set(setup.get("importArts") or {}):
        # Kept only when Lake did leave the caller's modules out, as the key assumes.
        _store(folder, "setup", key, setup)
    return setup


def _private_imports(header: Mapping[str, Any], env: Mapping[str, str] | None) -> set[str]:
    """The imports found in a directory of the caller's own ``LEAN_PATH``."""

    folders = [Path(entry) for entry in (env or {}).get("LEAN_PATH", "").split(os.pathsep) if entry]
    found = set()
    for item in header.get("imports", []):
        module = item.get("module")
        if isinstance(module, str) and any((folder / (module.replace(".", "/") + ".olean")).is_file()
                                           for folder in folders):
            found.add(module)
    return found


def direct(source: Path, *, root: Path, env: Mapping[str, str] | None,
           timeout: int) -> tuple[str, dict[str, Any], dict[str, str]] | None:
    """The Lean binary, the module setup and the environment additions that
    run ``source`` as Lake would; None when `DIRECT_ENV` is off or ``source``'s
    header is not one to cache (the caller then runs Lake as before)."""

    if not enabled():
        return None
    end = time.monotonic() + timeout

    def left() -> int:
        remaining = end - time.monotonic()
        if remaining <= 0:
            raise VeilTimeoutError(f"no time left to prepare {source.name}")
        return max(1, int(remaining))

    template = environment(root, timeout=left())
    lean = template["fixed"]["LEAN"]
    setup = module_setup(source, root=root, lean=lean, env=env, timeout=left())
    return None if setup is None else (lean, setup, apply(template, env))


def lean_command(source: Path, args: Sequence[str] = (), *, root: Path, env: Mapping[str, str] | None = None,
                 timeout: int) -> tuple[list[str], dict[str, str] | None]:
    """The command and environment additions that run ``lake lean source --
    args`` (`run_command`'s ``argv`` and ``env``): ``lean`` itself with Lake's
    environment and setup (`direct`), or Lake when that is not to be had."""

    found = direct(source, root=root, env=env, timeout=timeout)
    if found is None:
        return ["lake", "lean", str(source), *(["--", *args] if args else [])], dict(env) if env else None
    lean, setup, environment_ = found
    folder = _directory(root)
    body = json.dumps(setup, sort_keys=True)
    # One file per setup, written whole (`safe_io.write_bytes` replaces atomically).
    path = folder / f"run-{hashlib.sha256(body.encode()).hexdigest()}.setup.json"
    try:
        current = safe_io.read_text(folder, path) == body
    except (OSError, UnicodeError):
        current = False
    if not current:
        safe_io.write_text(folder, path, body)
        _evict(folder, "run-")
    else:
        # In use again: eviction keeps the newest by mtime, so it must not look old.
        try:
            os.utime(path, follow_symlinks=False)
        except OSError:
            pass
    # The source last, where Lake's own command has it.
    return [lean, "--setup", str(path), *args, str(source)], environment_


def leanc_command(args: Sequence[str], *, root: Path, timeout: int) -> tuple[list[str], dict[str, str] | None]:
    """``lake env leanc args``, run directly."""

    if not enabled():
        return ["lake", "env", "leanc", *args], None
    template = environment(root, timeout=timeout)
    return [str(Path(template["fixed"]["LEAN"]).with_name("leanc")), *args], apply(template)
