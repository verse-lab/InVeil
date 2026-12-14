"""A memory budget for the model executions a check or a tool runs.

An explicit-state search on an instance that is too large grows until the
kernel kills something. On a shared Linux user session that was the whole
session: the run queue, the checker daemon and the agent with it. So a search
(`lean.run_command` with ``memory_limit``) is watched: when the resident memory
of it and its descendants passes `budget`, it is killed and ends as a budget
exhausted, as a timeout does (`lean.VeilMemoryError`).

Where a user systemd manager runs, the search also runs in a scope of its own
(`systemd-run --user --scope`) whose ``MemoryMax`` is a little above the
budget: if the watchdog misses a fast spike, the kernel or systemd-oomd kills
only that scope. Elsewhere (macOS, no user systemd) it runs as it did; the
result says which (`containment`).

``INVEIL_SEARCH_MEMORY_GIB`` sets the budget (default: half the physical
memory); ``off`` or ``0`` turns the watch off. No address-space limit
(RLIMIT_AS): Lean's runtime reserves large virtual ranges it never touches.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from collections.abc import Mapping, Sequence
from functools import cache

ENV = "INVEIL_SEARCH_MEMORY_GIB"
#: The scope's hard limit, above the watchdog's budget: the watchdog acts first and reports.
SCOPE_HEADROOM = 1.15
#: Seconds between two reads of the process tree's memory.
POLL_SECONDS = 0.5
GIB = 1 << 30


def physical_memory() -> int | None:
    """The machine's physical memory in bytes, or None when it cannot be read."""
    try:
        pages, size = os.sysconf("SC_PHYS_PAGES"), os.sysconf("SC_PAGE_SIZE")
        if pages > 0 and size > 0:
            return int(pages) * int(size)
    except (ValueError, OSError, AttributeError):
        pass
    if sys.platform == "darwin":
        try:
            found = subprocess.run(["sysctl", "-n", "hw.memsize"], capture_output=True, text=True, timeout=5)
            return int(found.stdout.strip())
        except (OSError, ValueError, subprocess.SubprocessError):
            return None
    return None


def budget(environ: os._Environ[str] | dict[str, str] | None = None) -> int | None:
    """The resident bytes a search may use: ``INVEIL_SEARCH_MEMORY_GIB`` if set, else half the physical
    memory. None: no watch (turned off, or the memory cannot be read)."""
    value = (environ if environ is not None else os.environ).get(ENV, "").strip()
    if value:
        if value.lower() in ("off", "0", "none"):
            return None
        try:
            gib = float(value)
        except ValueError:
            raise ValueError(f"{ENV} must be a number of GiB or off, got {value!r}") from None
        if not gib > 0:
            raise ValueError(f"{ENV} must be positive, got {value!r}")
        return int(gib * GIB)
    total = physical_memory()
    return total // 2 if total else None


def tree_rss(pid: int) -> int:
    """The resident bytes of ``pid`` and its live descendants (0 for one that is gone)."""
    from . import processes

    try:
        children = processes.children(processes.table())
    except OSError:
        children = {}
    total, stack, seen = 0, [pid], set()
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        try:
            total += processes.usage(current)[1]
        except (OSError, ProcessLookupError, IndexError, ValueError):
            pass
        stack.extend(children.get(current, ()))
    return total


@cache
def scopes_available() -> bool:
    """Whether ``systemd-run --user --scope`` works here: Linux, with a user systemd manager."""
    if not sys.platform.startswith("linux") or shutil.which("systemd-run") is None:
        return False
    try:
        probe = subprocess.run(["systemd-run", "--user", "--scope", "--quiet", "--collect", "true"],
                               capture_output=True, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return False
    return probe.returncode == 0


#: What `systemd-run --user` needs of the environment to reach the user's manager.
MANAGER_ENV = ("XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS")


def contained(argv: Sequence[str], limit: int, env: Mapping[str, str] | None = None
              ) -> tuple[list[str], str, dict[str, str] | None]:
    """``argv`` in a systemd scope of its own whose memory is capped a little above ``limit``, where
    scopes are available; else ``argv`` as it is. With how it runs (``systemd-scope`` or ``watchdog``) and
    the environment to launch it with: ``env`` (None: this process's), plus what `systemd-run` needs to
    reach the manager, which the command itself does not get when ``env`` did not give it."""
    if not scopes_available():
        return list(argv), "watchdog", None if env is None else dict(env)
    cap = int(limit * SCOPE_HEADROOM)
    if env is None:
        launch, dropped = None, []
    else:
        added = {name: os.environ[name] for name in MANAGER_ENV if name in os.environ and name not in env}
        launch, dropped = {**env, **added}, sorted(added)
    unset = ["env", *(option for name in dropped for option in ("-u", name)), "--"] if dropped else []
    # `--scope` runs the command in the foreground, as this process's child: its output and exit status
    # come back as they would without it. No swap: a search that pages is as stuck as one that is killed.
    return (["systemd-run", "--user", "--scope", "--quiet", "--collect", "-p", f"MemoryMax={cap}",
             "-p", "MemorySwapMax=0", "--", *unset, *argv], "systemd-scope", launch)


def describe(limit: int) -> str:
    return f"{limit / GIB:.1f} GiB"
