"""File I/O inside directories an untrusted agent can write.

The driver, checker daemon and stages run outside the agent sandbox but read
and write files inside the agent's workspace.  A plain ``open`` there follows
symlinks the agent planted (``x.log -> ~/.zshrc``, ``home/codex -> ~/.codex``)
and carries the write out of the sandbox.  Every function here takes a trusted
``root`` and a path under it, walks each component with ``O_NOFOLLOW`` relative
to the previous directory's descriptor, and refuses any symlink on the way.
"""
from __future__ import annotations

import json
import os
import secrets
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Any

_DIR = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)


class UnsafePath(OSError):
    """A path under an agent-writable root left it or passed through a symlink."""


class Withheld(UnsafePath):
    """A file the caller is not to read (`read_bytes`'s ``refuse``)."""


def _parts(root: Path, path: Path) -> list[str]:
    root = Path(os.path.abspath(root))
    path = Path(os.path.abspath(path if Path(path).is_absolute() else root / path))
    try:
        relative = path.relative_to(root)
    except ValueError:
        raise UnsafePath(f"{path} is not under {root}") from None
    parts = list(relative.parts)
    if not parts or any(p in ("", ".", "..") for p in parts):
        raise UnsafePath(f"{path} does not name a file under {root}")
    return parts


@contextmanager
def _parent(root: Path, path: Path, create: bool) -> Iterator[tuple[int, str]]:
    """Yield (descriptor of the file's directory, file name)."""
    parts = _parts(root, path)
    fd = os.open(os.path.abspath(root), _DIR)
    try:
        for name in parts[:-1]:
            try:
                child = os.open(name, _DIR, dir_fd=fd)
            except FileNotFoundError:
                if not create:
                    raise
                try:
                    os.mkdir(name, 0o755, dir_fd=fd)
                except FileExistsError:
                    pass
                child = _open_dir(fd, name, path)
            except OSError as error:
                raise _refusal(error, path) from error
            os.close(fd)
            fd = child
        yield fd, parts[-1]
    finally:
        os.close(fd)


def _open_dir(fd: int, name: str, path: Path) -> int:
    try:
        return os.open(name, _DIR, dir_fd=fd)
    except OSError as error:
        raise _refusal(error, path) from error


def _refusal(error: OSError, path: Path) -> OSError:
    # ELOOP: final component is a symlink; ENOTDIR: an intermediate one is.
    import errno
    if error.errno in (errno.ELOOP, errno.ENOTDIR, errno.EMLINK):
        return UnsafePath(f"refusing symlink or non-directory on the way to {path}")
    return error


def _open(root: Path, path: Path, flags: int, mode: int = 0o644, create_dirs: bool = False) -> int:
    with _parent(root, path, create_dirs) as (fd, name):
        try:
            return os.open(name, flags | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0), mode, dir_fd=fd)
        except OSError as error:
            raise _refusal(error, path) from error


def read_bytes(root: Path, path: Path, *, refuse: frozenset[tuple[int, int]] = frozenset()) -> bytes:
    """``path``'s bytes; ``refuse``: the files, as ``(device, inode)``, not to
    read by whatever name (another case, a hard link) reaches them."""
    fd = _open(root, path, os.O_RDONLY | getattr(os, "O_NONBLOCK", 0))
    with os.fdopen(fd, "rb") as handle:
        import stat
        info = os.fstat(handle.fileno())
        if not stat.S_ISREG(info.st_mode):
            raise UnsafePath(f"{path} is not a regular file")
        if (info.st_dev, info.st_ino) in refuse:
            raise Withheld(f"{path} is not to be read")
        return handle.read()


def read_text(root: Path, path: Path) -> str:
    return read_bytes(root, path).decode("utf-8")


def is_regular_file(root: Path, path: Path) -> bool:
    """True when ``path`` is a regular file reachable without symlinks."""
    try:
        read_fd = _open(root, path, os.O_RDONLY | getattr(os, "O_NONBLOCK", 0))
    except OSError:
        return False
    try:
        import stat
        return stat.S_ISREG(os.fstat(read_fd).st_mode)
    finally:
        os.close(read_fd)


def write_bytes(root: Path, path: Path, data: bytes, mode: int = 0o644) -> None:
    """Atomically replace ``path``; a symlink at ``path`` is replaced, never followed."""
    with _parent(root, path, True) as (fd, name):
        temporary = f".{name}.{secrets.token_hex(8)}.tmp"
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
        out = os.open(temporary, flags, mode, dir_fd=fd)
        try:
            with os.fdopen(out, "wb") as handle:
                handle.write(data)
            os.replace(temporary, name, src_dir_fd=fd, dst_dir_fd=fd)
        except BaseException:
            try:
                os.unlink(temporary, dir_fd=fd)
            except OSError:
                pass
            raise


def create_bytes(root: Path, path: Path, data: bytes, mode: int = 0o644) -> None:
    """Write ``path`` whole, only where nothing is (`FileExistsError`
    otherwise, a symlink included): an exclusive create, as ``O_EXCL``, that no
    reader sees half written."""
    with _parent(root, path, True) as (fd, name):
        temporary = f".{name}.{secrets.token_hex(8)}.tmp"
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
        out = os.open(temporary, flags, mode, dir_fd=fd)
        try:
            with os.fdopen(out, "wb") as handle:
                handle.write(data)
            os.link(temporary, name, src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False)
        finally:
            try:
                os.unlink(temporary, dir_fd=fd)
            except OSError:
                pass


def write_text(root: Path, path: Path, text: str, mode: int = 0o644) -> None:
    write_bytes(root, path, text.encode("utf-8"), mode)


def write_json(root: Path, path: Path, value: Any) -> None:
    write_text(root, path, json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def append_text(root: Path, path: Path, text: str, mode: int = 0o644) -> None:
    flags = os.O_WRONLY | os.O_APPEND | os.O_CREAT
    fd = _open(root, path, flags, mode, create_dirs=True)
    with os.fdopen(fd, "a", encoding="utf-8") as handle:
        import stat
        if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
            raise UnsafePath(f"{path} is not a regular file")
        handle.write(text)


def open_append(root: Path, path: Path, mode: int = 0o644):
    """Text handle opened for append without following symlinks (caller closes)."""
    fd = _open(root, path, os.O_WRONLY | os.O_APPEND | os.O_CREAT, mode, create_dirs=True)
    import stat
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        os.close(fd)
        raise UnsafePath(f"{path} is not a regular file")
    return os.fdopen(fd, "a", encoding="utf-8")


def unlink(root: Path, path: Path) -> None:
    """Remove ``path`` (a symlink there is removed itself); missing is fine."""
    try:
        with _parent(root, path, False) as (fd, name):
            os.unlink(name, dir_fd=fd)
    except FileNotFoundError:
        pass


def make_dir(root: Path, path: Path, mode: int = 0o755) -> tuple[int, int]:
    """Make the directory ``path`` and those on the way, none through a symlink;
    return its identity (device, inode). An existing directory is kept; a
    symlink or other file at ``path`` is refused."""
    with _parent(root, path, True) as (fd, name):
        try:
            os.mkdir(name, mode, dir_fd=fd)
        except FileExistsError:
            pass
        child = _open_dir(fd, name, path)
        try:
            info = os.fstat(child)
        finally:
            os.close(child)
    return info.st_dev, info.st_ino


def dir_identity(root: Path, path: Path) -> tuple[int, int] | None:
    """The identity (device, inode) of the directory ``path``, reached without
    symlinks; None when it is not there. A symlink on the way is refused."""
    try:
        with _parent(root, path, False) as (fd, name):
            child = _open_dir(fd, name, path)
            try:
                info = os.fstat(child)
            finally:
                os.close(child)
    except FileNotFoundError:
        return None
    return info.st_dev, info.st_ino


def rename_aside(root: Path, path: Path, new_name: str) -> None:
    """Rename ``path`` (a symlink there is renamed itself) to ``new_name`` in
    the same directory."""
    if "/" in new_name or new_name in ("", ".", ".."):
        raise UnsafePath(f"{new_name!r} is not a name in {path.parent}")
    with _parent(root, path, False) as (fd, name):
        os.rename(name, new_name, src_dir_fd=fd, dst_dir_fd=fd)
