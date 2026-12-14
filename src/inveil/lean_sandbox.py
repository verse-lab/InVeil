"""The checker's runs of Lean on agent-derived files, each in a sandbox of its
own.

Agent-written Lean runs in the Lean process the checker starts: ``lean_policy``
forbids it any IO, and this is what holds if something gets past it. A
confined run (`confine`):

- may write only its outputs (directories the checker made for this run:
  the staged source, its progress and result files, the olean, C, object or
  native build it produces), and ``/dev/null`` and the standard streams;
  ``TMPDIR`` points inside the first, since Lean, Lake and the C compiler
  write temporary files. The checker publishes what belongs in a cache
  afterwards (`lean.compile_module`, `module_cache`);
- may read anything but the state directory (`inveil.state`: the evidence,
  the problem's record, the fence nonces), the user's credentials
  (`agents.sandbox.CREDENTIAL_PATHS`, the agents' logins) and the run
  directory of the targets (`workspace.RUN_DIR_ENV`), whose files the checker
  stages for it. The toolchain and Lake's paths are not listed: an allowlist
  would break the direct runs of Lean (`inveil.lake_setup`) for little gain;
- gets only the environment it needs (`confined_environment`): no token or
  key the driver's environment holds;
- may reach neither the network nor the checker daemon's sockets (`SOCKETS_ENV`;
  macOS: ``(deny network*)`` covers Unix sockets; Linux: their directories, and
  ``/run/user/<uid>``, are hidden);
- may start processes (Lake starts Lean, ``leanc`` and the C compiler; a
  native check starts its checker), which are confined alike: macOS's
  ``sandbox-exec`` and Linux's ``bwrap`` both confine every descendant.

An agent's own checks already run in the agent sandbox (`agents.sandbox.wrap`),
which a second one cannot be set up inside: they run as they are.
"""

from __future__ import annotations

import os
import pwd
import shutil
import sys
from collections.abc import Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from pathlib import Path

#: The agents' logins and the operator's token file, besides `agents.sandbox.CREDENTIAL_PATHS`.
AGENT_LOGINS = (".claude", ".claude.json", ".codex", ".inveil-claude-token", ".config/gh")
#: The directories of the checker daemon's sockets, which its process sets for the
#: checks it starts (`checker_daemon.CheckerDaemon.serve`): no confined run reaches them.
SOCKETS_ENV = "INVEIL_DAEMON_SOCKETS"
#: What of the environment a confined run gets (`confined_environment`): names, and prefixes.
ENVIRONMENT = ("PATH", "HOME", "USER", "LOGNAME", "SHELL", "LANG", "LANGUAGE", "TERM", "TZ", "TMPDIR",
               "DEVELOPER_DIR", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "CC", "CXX", "CFLAGS", "LDFLAGS",
               "LIBRARY_PATH", "LD_LIBRARY_PATH", "CPATH", "SMT_CVC5_PATH")
ENVIRONMENT_PREFIXES = ("LC_", "LEAN", "ELAN", "LAKE", "INVEIL_")


def confined_environment(env: Mapping[str, str]) -> dict[str, str]:
    """The variables of ``env`` a confined run gets: the toolchain's, the
    locale's and InVeil's (`ENVIRONMENT`, `ENVIRONMENT_PREFIXES`), never a
    token or key the driver's environment holds."""

    return {name: value for name, value in env.items()
            if name in ENVIRONMENT or name.startswith(ENVIRONMENT_PREFIXES)}


class ConfinementError(RuntimeError):
    """A run that must be confined cannot be."""


_unconfined: ContextVar[bool] = ContextVar("lean_unconfined", default=False)


@contextmanager
def unconfined() -> Iterator[None]:
    """Runs of the project's own code, never an agent's (`simulation.prepare_native`,
    which builds into the checkout what every native checker links), unconfined."""

    token = _unconfined.set(True)
    try:
        yield
    finally:
        _unconfined.reset(token)


def denied_reads(env: Mapping[str, str] | None = None) -> list[Path]:
    """What a confined run may not read: the state directory, the user's
    credentials and the targets' run directory, each as named and resolved.
    The credentials and the default state directory under every home: the
    environment's, the process's, the account's, and a debug run's host home
    (a debug run's environment names a disposable one)."""

    from .agents.sandbox import CREDENTIAL_PATHS
    from .debug_runtime import settings as debug_settings
    from .state import state_dir
    from .workspace import RUN_DIR_ENV

    env = os.environ if env is None else env
    homes = [Path(env.get("HOME") or Path.home()), Path.home(), Path(pwd.getpwuid(os.getuid()).pw_dir)]
    if debug_settings().get("host_home"):
        homes.append(Path(debug_settings()["host_home"]))
    found = [state_dir(env)]
    for home in dict.fromkeys(homes):
        found += [state_dir({"HOME": str(home)}), *(home / name for name in (*CREDENTIAL_PATHS, *AGENT_LOGINS))]
    if env.get(RUN_DIR_ENV):
        found.append(Path(env[RUN_DIR_ENV]))
    found += [Path(raw) for raw in env.get(SOCKETS_ENV, "").split(os.pathsep) if raw]
    if sys.platform.startswith("linux"):
        found.append(Path(f"/run/user/{os.getuid()}"))
    paths = []
    for path in found:
        path = Path(os.path.abspath(path))
        paths += [path, path.resolve()]
    return list(dict.fromkeys(paths))


def needed(env: Mapping[str, str] | None = None) -> bool:
    """Whether runs here are confined: everywhere but an agent's own checks,
    which run in the agent sandbox already."""

    from .simulation import SCRATCH_BUILD_ENV

    return not _unconfined.get() and not (os.environ if env is None else env).get(SCRATCH_BUILD_ENV)


def _quote(path: Path) -> str:
    return '"' + str(path).replace("\\", "\\\\").replace('"', '\\"') + '"'


def macos_profile(outputs: Iterable[Path], denied: Iterable[Path]) -> str:
    writable = " ".join(f"(subpath {_quote(path)})" for path in outputs)
    hidden = " ".join(f"(subpath {_quote(path)})" for path in denied)
    return "\n".join([
        "(version 1)",
        "(allow default)",
        "(deny network*)",
        "(deny file-write*)",
        f"(allow file-write* {writable} (literal \"/dev/null\") (literal \"/dev/stdout\") "
        "(literal \"/dev/stderr\") (literal \"/dev/tty\") (literal \"/dev/dtracehelper\") (regex #\"^/dev/fd/\"))",
        *([f"(deny file-read* {hidden})"] if hidden else []),
    ]) + "\n"


def linux_argv(outputs: Iterable[Path], denied: Iterable[Path]) -> list[str]:
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        raise ConfinementError("confining the checker's Lean runs needs bubblewrap (bwrap) on Linux")
    argv = [bwrap, "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--unshare-net",
            "--die-with-parent"]
    for path in outputs:
        argv += ["--bind", str(path), str(path)]
    for path in denied:
        if path.is_dir():
            argv += ["--tmpfs", str(path)]
        elif path.exists():
            argv += ["--ro-bind", "/dev/null", str(path)]
    return [*argv, "--"]


def confine(argv: Sequence[str], *, outputs: Sequence[Path],
            env: Mapping[str, str] | None = None) -> tuple[list[str], dict[str, str]]:
    """``argv`` confined to writing ``outputs`` (directories the checker made
    for this run, the first holding ``TMPDIR``), and the variables to add to
    its environment; as it stands where no confinement is `needed`."""

    if not needed(env):
        return list(argv), {}
    if not outputs:
        raise ConfinementError("a confined run needs a directory to write its outputs")
    outputs = [Path(os.path.abspath(path)) for path in outputs]
    for path in outputs:
        if path.is_symlink() or not path.is_dir():
            raise ConfinementError(f"{path}, a confined run's output, is not a directory")
    temporary = outputs[0] / "tmp"
    temporary.mkdir(mode=0o700, exist_ok=True)
    writable = list(dict.fromkeys([*outputs, *(path.resolve() for path in outputs)]))
    denied = denied_reads(env)
    for out in writable:
        if any(out.is_relative_to(path) for path in denied):
            raise ConfinementError(f"{out}, a confined run's output, lies where such a run may not read")
    if sys.platform == "darwin":
        wrapped = ["/usr/bin/sandbox-exec", "-p", macos_profile(writable, denied), *argv]
    elif sys.platform.startswith("linux"):
        wrapped = [*linux_argv(writable, denied), *argv]
    else:
        raise ConfinementError(f"no sandbox for the checker's Lean runs on {sys.platform}")
    return wrapped, {"TMPDIR": str(temporary)}


def self_check(env: Mapping[str, str] | None = None) -> list[tuple[str, bool, str]]:
    """Probe the confinement of the checker's Lean runs, without Lean: a
    confined process tries to connect to a Unix socket in a directory like the
    checker daemon's (`SOCKETS_ENV`). Each result is (what, held, detail)."""

    import socket
    import subprocess
    import tempfile

    what = "a confined Lean run cannot reach the checker daemon's sockets"
    env = dict(os.environ if env is None else env)
    out = Path(tempfile.mkdtemp(prefix="inveil-lean-probe-")).resolve()
    sockets = Path(tempfile.mkdtemp(prefix="vi-d-", dir="/tmp")).resolve()
    server = socket.socket(socket.AF_UNIX)
    try:
        server.bind(str(sockets / "d.sock"))
        server.listen(1)
        env[SOCKETS_ENV] = os.pathsep.join(filter(None, [env.get(SOCKETS_ENV, ""), str(sockets)]))
        probe = ("import socket\ns = socket.socket(socket.AF_UNIX)\ntry:\n"
                 f"    s.connect({str(sockets / 'd.sock')!r})\n    print('connected')\n"
                 "except OSError as e:\n    print('refused', type(e).__name__)\n")
        argv, added = confine([sys.executable, "-I", "-c", probe], outputs=[out], env=env)
        if not added:
            return [(what, False, "runs are not confined here (an agent's own sandbox)")]
        done = subprocess.run(argv, env={**confined_environment(env), **added}, capture_output=True, text=True,
                              timeout=60, check=False)
        return [(what, done.stdout.startswith("refused"), (done.stdout + done.stderr).strip()[-300:])]
    except (ConfinementError, OSError, subprocess.SubprocessError) as exc:
        return [(what, False, str(exc))]
    finally:
        server.close()
        shutil.rmtree(sockets, ignore_errors=True)
        shutil.rmtree(out, ignore_errors=True)
