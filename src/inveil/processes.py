"""The process table, read in this process rather than by spawning `ps`.

On macOS `ps` is setuid root: while it runs, it is a process of this tree
whose memory and CPU time this user cannot read, and the debug supervisor
must stop on such a process. macOS: ``sysctl kern.proc.all`` (what `ps`
lists from; it needs no privilege), libproc for usage, and
``KERN_PROCARGS2`` for the environment of this user's processes. Linux:
``/proc``. A process that exits mid-read is skipped, or raises
`ProcessLookupError` when it was asked for by pid.
"""

from __future__ import annotations

import ctypes
import os
import struct
import sys
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any

# Linux /proc, a seam so tests can supply recorded files.
_PROC = Path("/proc")


@dataclass(frozen=True)
class Process:
    pid: int
    ppid: int
    #: When it started, as text: with ``pid``, the process's identity (pids are reused).
    start: str
    zombie: bool
    #: Its short command name (`ps -o comm`, before the full path `command` gives).
    name: str
    #: Its effective user id.
    uid: int
    #: Its process group.
    pgid: int


def table() -> dict[int, Process]:
    """Every process the system lists, zombies included, by pid."""
    if sys.platform == "darwin":
        return _darwin_table()
    if sys.platform.startswith("linux"):
        return _linux_table()
    raise OSError(f"process listing is unsupported on {sys.platform}")


def children(processes: dict[int, Process]) -> dict[int, list[int]]:
    found: dict[int, list[int]] = {}
    for process in processes.values():
        found.setdefault(process.ppid, []).append(process.pid)
    return found


def command(process: Process) -> str:
    """The executable's path where this user may read it (as `ps -o comm`
    shows it on macOS), else the short name."""
    if sys.platform == "darwin":
        buffer = ctypes.create_string_buffer(4 * 1024)  # PROC_PIDPATHINFO_MAXSIZE
        if _libproc().proc_pidpath(process.pid, buffer, len(buffer)) > 0:
            return buffer.value.decode(errors="replace")
    return process.name


def usage(pid: int) -> tuple[float, int]:
    """CPU seconds (user and system) and resident bytes of ``pid``."""
    if sys.platform == "darwin":
        info = rusage(pid)
        return (info.ri_user_time + info.ri_system_time) * _nanoseconds_per_tick() / 1e9, int(info.ri_resident_size)
    fields = _linux_stat(pid)
    return (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK"), int(fields[21]) * os.sysconf("SC_PAGE_SIZE")


def marked(mark: str) -> list[int]:
    """The processes of this user whose environment holds ``mark`` (NAME=VALUE),
    where the system shows it (macOS hides a platform binary's, as from `ps -E`)."""
    wanted = mark.encode()
    if sys.platform.startswith("linux"):
        found = []
        for entry in os.listdir(_PROC):
            if not entry.isdigit():
                continue
            try:
                with open(os.path.join(_PROC, entry, "environ"), "rb") as stream:
                    variables = stream.read().split(b"\0")
            except OSError:
                continue
            if wanted in variables:
                found.append(int(entry))
        return found
    uid = os.geteuid()
    return [p.pid for p in table().values() if p.uid == uid and not p.zombie and wanted in _darwin_environment(p.pid)]


class RusageInfoV0(ctypes.Structure):
    # macOS sys/resource.h, RUSAGE_INFO_V0. proc_pid_rusage writes this buffer
    # directly (despite libproc.h spelling its last argument rusage_info_t *).
    _fields_ = [("ri_uuid", ctypes.c_uint8 * 16), *[
        (name, ctypes.c_uint64) for name in (
            "ri_user_time", "ri_system_time", "ri_pkg_idle_wkups", "ri_interrupt_wkups",
            "ri_pageins", "ri_wired_size", "ri_resident_size", "ri_phys_footprint",
            "ri_proc_start_abstime", "ri_proc_exit_abstime")]]


def rusage(pid: int) -> RusageInfoV0:
    """macOS: libproc's usage of ``pid``. Another user's process (a setuid
    one included) raises PermissionError; an exited one ProcessLookupError."""
    info = RusageInfoV0()
    if _libproc().proc_pid_rusage(pid, 0, ctypes.byref(info)) != 0:
        error = ctypes.get_errno()
        raise OSError(error, f"cannot read memory of process {pid}: {os.strerror(error)}")
    return info


@cache
def _libproc() -> Any:
    library = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
    library.proc_pid_rusage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]
    library.proc_pid_rusage.restype = ctypes.c_int
    library.proc_pidpath.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_uint32]
    library.proc_pidpath.restype = ctypes.c_int
    return library


@cache
def _libc() -> Any:
    library = ctypes.CDLL(None, use_errno=True)
    library.sysctl.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_uint, ctypes.c_void_p,
                               ctypes.POINTER(ctypes.c_size_t), ctypes.c_void_p, ctypes.c_size_t]
    library.sysctl.restype = ctypes.c_int
    return library


@cache
def _nanoseconds_per_tick() -> float:
    # rusage times are in Mach absolute time units (not nanoseconds on Apple silicon).
    class Timebase(ctypes.Structure):
        _fields_ = [("numer", ctypes.c_uint32), ("denom", ctypes.c_uint32)]

    timebase = Timebase()
    if ctypes.CDLL(None).mach_timebase_info(ctypes.byref(timebase)) != 0 or not timebase.denom:
        raise OSError("mach_timebase_info failed")
    return timebase.numer / timebase.denom


def _sysctl(mib: tuple[int, ...], size: int | None = None) -> bytes:
    """The value of ``mib``; ``size`` bounds it, else it is sized first (with
    room for a table that grows between the two calls)."""
    name = (ctypes.c_int * len(mib))(*mib)
    for _ in range(5):
        length = ctypes.c_size_t(0)
        if size is None and _libc().sysctl(name, len(mib), None, ctypes.byref(length), None, 0) != 0:
            error = ctypes.get_errno()
            raise OSError(error, f"sysctl {mib}: {os.strerror(error)}")
        length.value = size if size is not None else length.value + length.value // 8 + 4096
        buffer = ctypes.create_string_buffer(length.value)
        if _libc().sysctl(name, len(mib), buffer, ctypes.byref(length), None, 0) == 0:
            return buffer.raw[:length.value]
        error = ctypes.get_errno()
        if error != 12 or size is not None:  # ENOMEM: the table grew past the room left
            raise OSError(error, f"sysctl {mib}: {os.strerror(error)}")
    raise OSError(f"sysctl {mib}: the value kept growing")


# macOS sys/sysctl.h: CTL_KERN, KERN_PROC, KERN_PROC_ALL, KERN_PROCARGS2, KERN_ARGMAX.
_KERN, _KERN_PROC, _KERN_PROC_ALL, _KERN_PROCARGS2, _KERN_ARGMAX = 1, 14, 0, 49, 8
# struct kinfo_proc (64-bit) and the offsets of the fields read from it:
# kp_proc.p_starttime, .p_stat, .p_pid, .p_comm; kp_eproc.e_ucred.cr_uid, .e_ppid, .e_pgid.
_KINFO_SIZE = 648
_START, _STAT, _PID, _COMM, _UID, _PPID, _PGID = 0, 36, 40, 243, 420, 560, 564
_SZOMB = 5


def _darwin_table() -> dict[int, Process]:
    raw = _sysctl((_KERN, _KERN_PROC, _KERN_PROC_ALL))
    if len(raw) % _KINFO_SIZE:
        raise OSError(f"kern.proc.all returned {len(raw)} bytes, not whole {_KINFO_SIZE}-byte records")
    found = {}
    for offset in range(0, len(raw), _KINFO_SIZE):
        record = raw[offset:offset + _KINFO_SIZE]
        seconds, microseconds = struct.unpack_from("qi", record, _START)
        (pid,), (ppid,), (uid,), (pgid,) = (struct.unpack_from("i", record, _PID),
                                            struct.unpack_from("i", record, _PPID),
                                            struct.unpack_from("I", record, _UID),
                                            struct.unpack_from("i", record, _PGID))
        found[pid] = Process(pid, ppid, f"{seconds}.{microseconds:06d}", record[_STAT] == _SZOMB,
                             record[_COMM:_COMM + 17].split(b"\0")[0].decode(errors="replace"), uid, pgid)
    return found


@cache
def _argmax() -> int:
    return int.from_bytes(_sysctl((_KERN, _KERN_ARGMAX), ctypes.sizeof(ctypes.c_int)), sys.byteorder)


def _darwin_environment(pid: int) -> list[bytes]:
    """The NAME=VALUE entries of ``pid``'s environment; none where it is not shown."""
    try:
        raw = _sysctl((_KERN, _KERN_PROCARGS2, pid), _argmax())
    except OSError:
        return []
    # argc, the executable's path, NUL padding, argc arguments, then the environment.
    (argc,) = struct.unpack_from("i", raw, 0)
    entries = raw[4:].split(b"\0")
    rest = iter(entries[1:])
    skipped = 0
    for entry in rest:
        if entry:
            skipped += 1
            if skipped == argc:
                break
    environment = []
    for entry in rest:
        if not entry:
            break
        environment.append(entry)
    return environment


def _linux_stat(pid: int) -> list[str]:
    """The fields of /proc/<pid>/stat after the command name (state first)."""
    try:
        text = (_PROC / str(pid) / "stat").read_text()
    except FileNotFoundError as exc:
        raise ProcessLookupError(f"process {pid} exited") from exc
    return text.rsplit(")", 1)[-1].split()


def _linux_table() -> dict[int, Process]:
    found = {}
    for entry in os.listdir(_PROC):
        if not entry.isdigit():
            continue
        try:
            text = (_PROC / entry / "stat").read_text()
            uid = os.stat(_PROC / entry).st_uid
        except (FileNotFoundError, ProcessLookupError):
            continue  # exited since the directory was listed
        name = text[text.index("(") + 1:text.rindex(")")]
        fields = text.rsplit(")", 1)[-1].split()
        found[int(entry)] = Process(int(entry), int(fields[1]), fields[19], fields[0] == "Z", name, uid,
                                    int(fields[2]))
    return found
