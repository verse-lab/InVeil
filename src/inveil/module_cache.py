"""Content-addressed Lean modules used by refinement checks.

The service cache lives outside every agent's reach: no agent turn can read
or write it (`inveil.agents.sandbox.AGENT_BUILDS`), so what it holds is what
the checker built. Scratch checks use a separate cache inside their sandbox
home. Every artifact imported or linked is checked against a stamp of its
hashes, so a build cut short is never reused.
"""

from __future__ import annotations

import fcntl
import hashlib
import json
import os
import re
import shutil
import stat
import tempfile
import time
import weakref
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path

from . import safe_io
from .lean import (
    VeilRunnerError,
    VeilTimeoutError,
    _build_key,
    _reuse,
    check_cancelled,
    compile_module,
    ensure_private_dir,
    module_path_env,
    project_lean_inputs,
    run_command,
)
from .lean_policy import _lex, marker_span, splice_marker

ENABLED_ENV = "INVEIL_REFINEMENT_CACHE"
DIRECTORY_ENV = "INVEIL_MODULE_CACHE_DIR"
NATIVE_MODULES_ENV = "INVEIL_NATIVE_MODULES"
SCRATCH_CACHE = "module-cache"
MAX_BYTES_ENV = "INVEIL_MODULE_CACHE_MAX_BYTES"
DEFAULT_MAX_BYTES = 2 * 1024**3


def source_marker(source: Path, base: Path, *, first_line: int = 1) -> str:
    name = os.path.relpath(source, base)
    return "-- INVEIL_SOURCE " + json.dumps(name if first_line == 1 else {"path": name, "line": first_line})


class DeclarationError(VeilRunnerError):
    """An elaboration failure, with diagnostics in the package's own files."""

    def __init__(self, detail: str, lean_errors: tuple[str, ...]) -> None:
        super().__init__(detail)
        self.lean_errors = lean_errors

    def result(self) -> dict:
        return {"error": "refinement declarations did not compile", "lean_errors": list(self.lean_errors),
                "detail": str(self)}


def declaration_error(text: str, module: str, detail: str,
                      lines: Sequence[tuple[str, int] | None] | None = None) -> DeclarationError | None:
    """``detail``'s errors at the source lines ``text`` came from: by its
    `source_marker` lines, or by ``lines`` (the origin of each line of
    ``text``, None for a generated one), which keep positions out of the text."""

    origins: dict[int, tuple[str, int]] = {}
    origin = None
    line = 0
    if lines is not None:
        origins = {generated: where for generated, where in enumerate(lines, 1) if where is not None}
    for generated, content in enumerate(text.splitlines() if lines is None else (), 1):
        if content.startswith("-- INVEIL_SOURCE "):
            try:
                marker = json.loads(content.removeprefix("-- INVEIL_SOURCE "))
                origin = marker["path"] if isinstance(marker, dict) else marker
                line = marker.get("line", 1) - 1 if isinstance(marker, dict) else 0
            except (ValueError, TypeError, KeyError):
                origin = None
                line = 0
        elif not content.startswith("#register_module -- INVEIL_GENERATED_EXPORT"):
            line += 1
            if origin is not None:
                origins[generated] = (origin, line)
    location = re.compile(r"(?m)^(?:[^\n]*[/\\])?" + re.escape(module) + r"\.lean:(\d+):(\d+):")

    def replace(match: re.Match[str]) -> str:
        source, original = origins.get(int(match[1]), ("refinement declarations", int(match[1])))
        return f"{source}:{original}:{match[2]}:"

    mapped = location.sub(replace, detail)
    # Keep continuation lines: Lean often puts the actual type mismatch there.
    errors = tuple(block.strip() for block in re.split(r"(?m)(?=^\S[^\n]*:\d+:\d+: error)", mapped)[1:])
    return DeclarationError(mapped.replace(module + ".lean", "refinement declarations"), errors) if errors else None


def _prune(cache: Path, max_bytes: int) -> None:
    entries = []
    for folder in cache.iterdir():
        if not re.fullmatch(r"[0-9a-f]{64}", folder.name) or not stat.S_ISDIR(folder.lstat().st_mode):
            continue
        # Cache modules contain flat artifacts. Never traverse a planted link.
        size = sum(item.lstat().st_size for item in folder.iterdir())
        entries.append((folder.stat().st_mtime_ns, size, folder))
    total = sum(size for _, size, _ in entries)
    for _, size, folder in sorted(entries):
        if total <= max_bytes:
            break
        shutil.rmtree(folder)
        total -= size


def prune(cache: Path, *, max_bytes: int | None = None) -> bool:
    """Evict oldest modules only while no process holds an imported module.

    The size bound is soft during a check: its declarations and dependencies
    stay pinned until the returned CachedModule objects are released.
    """
    if max_bytes is None:
        try:
            max_bytes = max(0, int(os.environ.get(MAX_BYTES_ENV, str(DEFAULT_MAX_BYTES))))
        except ValueError:
            max_bytes = DEFAULT_MAX_BYTES
    fd = os.open(cache / "cache.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return False
        _prune(cache, max_bytes)
        return True
    finally:
        os.close(fd)


def _release_lease(fd: int, cache: Path) -> None:
    os.close(fd)
    try:
        prune(cache)
    except OSError:
        pass  # Temporary caches can already have been removed by their owner.


class _CacheLease:
    def __init__(self, cache: Path) -> None:
        self.fd = os.open(cache / "cache.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        try:
            fcntl.flock(self.fd, fcntl.LOCK_SH)
        except BaseException:
            os.close(self.fd)
            raise
        weakref.finalize(self, _release_lease, self.fd, cache)


def enabled(env: Mapping[str, str] | None = None) -> bool:
    return (os.environ if env is None else env).get(ENABLED_ENV, "1").strip().lower() not in (
        "0", "false", "no", "off")


def directory(root: Path, env: Mapping[str, str] | None = None) -> Path:
    from .simulation import SCRATCH_BUILD_ENV, native_build_path

    env = os.environ if env is None else env
    scratch = env.get(SCRATCH_BUILD_ENV)
    raw = (Path(scratch).parent / SCRATCH_CACHE if scratch else
           env.get(DIRECTORY_ENV) or ".lake/refinement_cache")
    path = native_build_path(root, raw)
    if not ensure_private_dir(path):
        raise VeilRunnerError(f"refusing module cache {path}: it must be a private directory, not a symlink")
    return path.resolve()


def export_models(text: str) -> str:
    """Persist each finalized model's metadata before it leaves this module."""
    code, _ = _lex(text)
    for match in reversed(list(re.finditer(r"(?<![\w])#gen_spec\b", code))):
        text = text[:match.end()] + "\n#register_module -- INVEIL_GENERATED_EXPORT" + text[match.end():]
    return text


def toolchain_key(root: Path) -> str:
    """Lean and Veil (the toolchain and the manifest's pinned revisions) and
    the project configuration and built modules (`lean.project_lean_inputs`)."""

    digest = hashlib.sha256(b"inveil-module-cache-v3\0")
    for name in ("lean-toolchain", "lake-manifest.json"):
        digest.update((root / name).read_bytes())
    for name, content_hash in project_lean_inputs(root):
        digest.update(f"{name}:{content_hash}\0".encode())
    return digest.hexdigest()


def _remaining(end: float) -> int:
    remaining = end - time.monotonic()
    if remaining <= 0:
        raise VeilTimeoutError("refinement deadline expired while preparing compiled modules")
    return max(1, int(remaining))


@contextmanager
def build_lock(root: Path, end: float, *, operation: str = "refinement") -> Iterator[None]:
    """Serialize builds into one directory across checker processes."""
    lock = root / "build.lock"
    try:
        fd = os.open(lock, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    except PermissionError:
        # Scratch checks can read the shared harness but cannot write in its build directory.
        fd = os.open(lock, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                check_cancelled()
                if time.monotonic() >= end:
                    raise VeilTimeoutError(f"{operation} deadline expired while preparing compiled modules") from None
                time.sleep(0.05)
        yield
    finally:
        os.close(fd)


def _object_stamp(folder: Path, module: str) -> str:
    hashes = {suffix: hashlib.sha256(safe_io.read_bytes(folder, folder / f"{module}.{suffix}")).hexdigest()
              for suffix in ("olean", "c", "o")}
    return json.dumps({"module": module, "hashes": hashes}, sort_keys=True)


@dataclass(frozen=True)
class CachedModule:
    name: str
    folder: Path
    reused: bool
    elaboration_ms: int
    native_build_ms: int
    output: str
    _lease: _CacheLease = field(repr=False, compare=False)

    @property
    def object(self) -> Path:
        return self.folder / f"{self.name}.o"


def native_object_current(folder: Path, module: str) -> bool:
    """Whether ``folder`` holds a native object of ``module`` its stamp vouches for (`compile_native_object`)."""

    try:
        return safe_io.read_text(folder, folder / "native.stamp") == _object_stamp(folder, module)
    except (OSError, UnicodeError):
        return False


def compile_native_object(folder: Path, module: str, *, root: Path, end: float) -> int:
    """Build an object for a daemon-owned C module, or reuse the one its stamp vouches for.

    Call with the module's cache lock held, after compile_module(native=True).
    """
    stamp = folder / "native.stamp"
    if native_object_current(folder, module):
        return 0
    start = time.monotonic()
    safe_io.unlink(folder, stamp)
    obj = folder / f"{module}.o"
    safe_io.unlink(folder, obj)
    from .lake_setup import leanc_command

    # leanc writes, confined, to a directory of its own; the object is published once built.
    out = Path(tempfile.mkdtemp(prefix=".leanc-", dir=folder))
    try:
        argv, environment = leanc_command(["-O3", "-DNDEBUG", "-fPIC", "-c", str(folder / f"{module}.c"),
                                           "-o", str(out / obj.name)], root=root, timeout=_remaining(end))
        built = run_command(argv, cwd=root, timeout=_remaining(end), env=environment, confine=[out])
        if not built.returncode and safe_io.is_regular_file(out, out / obj.name):
            os.replace(out / obj.name, obj)
    finally:
        shutil.rmtree(out, ignore_errors=True)
    if built.returncode:
        raise VeilRunnerError(f"could not compile native cached module {module}:\n"
                              + (built.stdout + built.stderr)[-4000:])
    safe_io.write_text(folder, stamp, _object_stamp(folder, module))
    return round((time.monotonic() - start) * 1000)


def compile_cached(text: str, *, root: Path, cache: Path, end: float,
                   imports: tuple[CachedModule, ...] = (), native: bool = True,
                   external_modules: tuple[Path, ...] = (),
                   origins: Sequence[tuple[str, int] | None] | None = None) -> CachedModule:
    """Compile precisely these declarations and dependencies, or reuse a hit.

    ``origins`` (the source line of each line of ``text``) locate its errors
    without putting positions into ``text``, so that a moved declaration is
    still a hit."""
    lease = _CacheLease(cache)
    artifact_mode = "native" if native else "interpreted"
    external = "".join(p.name + ":" + hashlib.sha256(p.read_bytes()).hexdigest() for p in external_modules)
    identity = hashlib.sha256((toolchain_key(root) + "\0" + artifact_mode + "\0" + external + "\0" + text).encode()).hexdigest()
    module = "InVeilCached_" + identity
    folder = cache / identity
    if not ensure_private_dir(folder):
        raise VeilRunnerError(f"refusing unsafe cached module directory {folder}")
    source = folder / f"{module}.lean"
    environment = module_path_env(*(item.folder for item in imports), *(p.parent for p in external_modules))
    with build_lock(folder, end):
        safe_io.write_text(folder, source, text)
        reused = _reuse(folder, folder / f"{module}.olean", folder / f"{module}.out",
                        folder / f"{module}.stamp", _build_key(source, root),
                        folder / f"{module}.c" if native else None) is not None
        start = time.monotonic()
        try:
            _, output = compile_module(source, folder, root=root, timeout=_remaining(end), native=native,
                                        env=environment)
        except VeilRunnerError as exc:
            try:
                detail = safe_io.read_text(folder, folder / f"{module}.out")
            except OSError:
                detail = str(exc)
            mapped = declaration_error(text, module, detail, origins)
            if mapped is not None:
                raise mapped from exc
            raise
        elaboration = round((time.monotonic() - start) * 1000)
        build_ms = 0
        if native:
            build_ms = compile_native_object(folder, module, root=root, end=end)
        os.utime(folder, follow_symlinks=False)
        from .debug_runtime import event as debug_event

        debug_event("module_cache", identity=identity, reused=reused, native=native,
                    elaboration_ms=elaboration, build_ms=build_ms)
        return CachedModule(module, folder, reused, elaboration, build_ms, output, lease)


def environment(modules: tuple[CachedModule, ...]) -> dict[str, str]:
    return {**module_path_env(*(item.folder for item in modules)),
            NATIVE_MODULES_ENV: json.dumps([[item.name, str(item.object)] for item in modules])}


@dataclass(frozen=True)
class PreparedSources:
    text: str
    env: dict[str, str]
    modules: tuple[CachedModule, ...]
    context: str
    remaining_source: str = ""

    def metadata(self) -> dict:
        return {"modules": [item.name for item in self.modules],
                "reused": all(item.reused for item in self.modules),
                "elaboration_ms": sum(item.elaboration_ms for item in self.modules),
                "native_build_ms": sum(item.native_build_ms for item in self.modules)}


def prepare_sources(parts: list[Path], *, root: Path, end: float, marker: str,
                    native: bool = True, extra_imports: tuple[str, ...] = (),
                    setup: Path | None = None, prelude: str = "") -> PreparedSources:
    """Cache the concrete model independently (with its executable ``setup``,
    `simulation.bundle_sources`), then the shared/check declarations.

    ``prelude`` (an explicit check's `simulation.WINDOW_PRELUDE`) opens the
    declarations module, never the concrete model's, which a proof check's
    own text could share.

    A marker followed by declarations keeps that last source in the runtime
    file, preserving its command's position relative to those declarations.
    A marker followed only by closing scopes can be cached in full: its lexical
    and Veil module contexts are restored by the thin execution command.
    """
    from .simulation import bundle_sources

    cache = directory(root)
    base = Path(os.path.commonpath([p.parent for p in parts]))
    concrete_text = export_models(bundle_sources([parts[0]], extra_imports=("import VeilRefinement.Cache",),
                                                 source_base=base, setup=setup))
    concrete = compile_cached(concrete_text, root=root, cache=cache, end=end, native=native)
    last = parts[-1].read_text(encoding="utf-8")
    try:
        span = marker_span(last, marker, parts[-1].name)
    except ValueError as exc:
        raise VeilRunnerError(str(exc)) from exc
    trailing = last[span[1]:] if span is not None else ""
    code, _ = _lex(trailing)
    closing_scopes = re.fullmatch(r"(?:\s|\bend\b(?:[ \t]+[\w.']+)?)*", code) is not None
    full = span is None or closing_scopes
    context = "check" if full else "prefix"
    capture = f'#save_refinement_context "{context}"'
    declarations = bundle_sources(parts[1:] if full else parts[1:-1], extra_imports=(
        "import VeilRefinement.Cache", f"import {concrete.name}", *extra_imports),
        replacements={parts[-1]: (marker, capture)} if full else None, source_base=base,
        prelude=prelude, prelude_after=0)
    if not full or span is None:
        declarations += capture + "\n"
    compiled = compile_cached(export_models(declarations), root=root, cache=cache, end=end,
                              imports=(concrete,), native=native)
    modules = (concrete, compiled)
    return PreparedSources(f"import VeilRefinement.Cache\nimport {compiled.name}\n", environment(modules),
                           modules, context, "" if full else last)


def prepare_model(source: Path, *, root: Path, end: float, marker: str, native: bool = True,
                  extra_imports: tuple[str, ...] = ()) -> PreparedSources | None:
    """Cache a model whose command runs at ``marker`` inside it (a safety
    search, `simulation.run_safety_search`): the whole model, its context
    saved at the marker for the command to restore. None when anything but
    closing scopes and `#register_module` follows the marker: moved
    into the cached module, it would run before the command."""
    from .simulation import bundle_sources

    text = source.read_text(encoding="utf-8")
    try:
        span = marker_span(text, marker, source.name)
    except ValueError as exc:
        raise VeilRunnerError(str(exc)) from exc
    code, _ = _lex(text[span[1]:] if span is not None else "")
    if span is None or re.fullmatch(r"(?:\s|\bend\b(?:[ \t]+[\w.']+)?|#register_module\b)*", code) is None:
        return None
    declarations = bundle_sources([source], extra_imports=("import VeilRefinement.Cache", *extra_imports),
                                  replacements={source: (marker, '#save_refinement_context "check"')})
    compiled = compile_cached(export_models(declarations), root=root, cache=directory(root), end=end, native=native)
    return PreparedSources(f"import VeilRefinement.Cache\nimport {compiled.name}\n", environment((compiled,)),
                           (compiled,), "check")


def prepare_auto(common: list[Path], checks: list[tuple[str, Path]], *, root: Path, end: float,
                 marker: str, native: bool = True, cache: Path | None = None,
                 setup: Path | None = None, prelude: str = "") -> tuple[PreparedSources, dict[str, str]]:
    from .simulation import _strip_imports, bundle_sources

    contexts: dict[str, str] = {}
    imports = ["import VeilRefinement.ParallelSession"]
    bodies = []
    seen: dict[Path, str] = {}
    shared = {source.resolve() for source in common[1:]}
    shared_contexts = {}
    base = Path(os.path.commonpath([p.parent for p in [*common, *(source for _, source in checks)]]))
    for name, source in checks:
        source = source.resolve()
        if source in seen:
            contexts[name] = seen[source]
            continue
        context = "auto_" + name
        seen[source] = context
        contexts[name] = context
        extra, body = _strip_imports(source.read_text(encoding="utf-8"))
        imports.extend(extra)
        capture = f'#save_refinement_context "{context}"'
        try:
            body = splice_marker(body, marker, capture, source.name) or body + "\n" + capture
        except ValueError as exc:
            raise VeilRunnerError(str(exc)) from exc
        body = source_marker(source, base) + "\n" + body
        if source in shared:
            shared_contexts[source] = body
            continue
        namespace = f"InVeilAuto.«{context}»"
        bodies.append(f"namespace {namespace}\n" + body + f"\nend {namespace}\n"
                      + '#restore_refinement_instances "_inveil_auto_shared"\n')
    # The windowed enumerations open the declarations, after the concrete model's module.
    shared_bodies = [prelude.strip("\n")] if prelude else []
    for source in common[1:]:
        extra, body = _strip_imports(source.read_text(encoding="utf-8"))
        imports.extend(extra)
        shared_bodies.append(shared_contexts.get(source.resolve(), source_marker(source, base) + "\n" + body))
    shared_bodies.append('#save_refinement_context "_inveil_auto_shared"\n')
    if cache is not None or enabled():
        cache = cache if cache is not None else directory(root)
        if not ensure_private_dir(cache):
            raise VeilRunnerError(f"refusing unsafe declaration directory {cache}")
        concrete = compile_cached(export_models(bundle_sources([common[0]], extra_imports=(
            "import VeilRefinement.Cache",), source_base=base, setup=setup)), root=root, cache=cache, end=end,
            native=native)
        imports.append(f"import {concrete.name}")
        declarations = "\n".join(dict.fromkeys(imports)) + "\n\n" + "\n".join(shared_bodies + bodies)
        compiled = compile_cached(export_models(declarations), root=root, cache=cache, end=end,
                                  imports=(concrete,), native=native)
        modules = (concrete, compiled)
        return PreparedSources(f"import VeilRefinement.ParallelSession\nimport {compiled.name}\n", environment(modules),
                               modules, ""), contexts
    declarations = bundle_sources([common[0]], extra_imports=tuple(dict.fromkeys(imports)), setup=setup)
    return PreparedSources(declarations + "\n" + "\n".join(shared_bodies + bodies), {}, (), ""), contexts
