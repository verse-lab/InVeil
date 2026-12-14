"""Running an agent CLI in an OS sandbox, so that what it finds is its own work.

An agent in a sandbox reads its own target and nothing else from the
experiment: not earlier runs, other targets, the solved examples, tests and
notes in this checkout, nor the transcripts and memories of the user's own
agent installations. Its network reaches only its model provider.

The sandbox is Anthropic's sandbox-runtime (``srt``): Seatbelt on macOS,
bubblewrap on Linux, with every connection going through a proxy that admits
only the allowed domains. Reads are denied from ``/`` down and allowed again
for the operating system, the toolchain (the agent CLI, Python, Lean), the
runtime part of this checkout (`RUNTIME_ENTRIES`, less `HIDDEN_RUNTIME`
and the checkers' build directories, `AGENT_BUILDS`), and the target's directory, which is also the only
place the agent may write.

Each sandboxed role gets a home under the target's ``.inveil/``. The driver
blocks the other roles' homes and backends in the same workspace. A chain
prover runs in its own request directory, and a report continuing the
author's conversation uses that conversation's home. Before each invocation
the driver clears configuration that would be loaded as instructions, tools
or hooks. The author keeps memory on resume once a record in the driver's
private state identifies that same session as the last user of the home.
Credentials come from the
environment (Claude Code) or a copy of the user's own login file for the turn
(Codex), which goes back only as a refreshed login of the same account.

The agent can write everything under its target, its home included, but the
directories the driver names read-only (the operator's notes, srt's
``denyWrite``), and may leave processes behind; whatever the driver touches there it reaches without
following a link (:mod:`inveil.safe_io`), and the sandbox policy itself lives
in a directory of the driver's own. srt and the agent get only the variables
of the caller's environment that they need (`passed_environment`): no cloud
or forge credentials, no other provider's key, no agent socket.

The provider runs some tools on its own servers, web search above all; no
local network rule can stop those, so the backends turn them off as well.
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import re
import secrets
import shutil
import socket
import stat
import subprocess
import sys
import sysconfig
import tempfile
import threading
import time
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

from inveil import safe_io
from inveil.agents.backends import CHECKER_ROLES, CLAUDE_WEB_TOOLS, CODEX_WEB_FEATURES, PROGRAMS, _default_codex_home
from inveil.lean import repository_root
from inveil.module_cache import DIRECTORY_ENV as MODULE_CACHE_ENV
from inveil.module_cache import SCRATCH_CACHE
from inveil.simulation import SCRATCH_BUILD_ENV, native_build_path, published_dir

#: The sandbox-runtime executable; ``srt`` on PATH when unset.
SRT_ENV = "INVEIL_SRT"
#: More domains the agents may reach, comma-separated (a proxy, a gateway).
DOMAINS_ENV = "INVEIL_SANDBOX_DOMAINS"
#: Owner-side Claude API proxy, exposed on loopback by an SSH reverse tunnel.
API_PROXY_ENV = "INVEIL_API_PROXY"
#: More paths the agents may read, separated by ``os.pathsep`` (a toolchain the
#: defaults miss on some machine).
READ_ENV = "INVEIL_SANDBOX_READ"
#: Where the native refinement checks build, when the driver puts their builds
#: elsewhere than `AGENT_BUILDS` says (absolute, or relative to the checkout,
#: where the checks run); hidden like those. It must never be inside a target:
#: that target's agent could put there the program the checker daemon runs.
NATIVE_BUILD_ENV = "INVEIL_NATIVE_BUILD_DIR"

INSTALL_HINT = "npm install -g @anthropic-ai/sandbox-runtime (Linux also needs bubblewrap, socat and ripgrep)"
#: sandbox-runtime's Node requirement (``engines.node``), for an installation
#: whose package.json cannot be found. Older Nodes fail at its first line.
SRT_NODE_REQUIREMENT = ">=22.12.0"
#: Where Ubuntu (23.10 on) says that AppArmor bars unprivileged user
#: namespaces, which bubblewrap needs, from every program without a profile.
USERNS_RESTRICTION = Path("/proc/sys/kernel/apparmor_restrict_unprivileged_userns")
#: The profile that lets bubblewrap alone create them (``{bwrap}``: its path).
APPARMOR_PROFILE = """abi <abi/4.0>,
include <tunables/global>

profile bwrap {bwrap} flags=(unconfined) {{
  userns,
  include if exists <local/bwrap>
}}
"""

#: The model API each agent CLI talks to: nothing else is reachable.
PROVIDER_DOMAINS: dict[str, tuple[str, ...]] = {
    "claude-code": ("api.anthropic.com",),
    # The API for an API key; chatgpt.com serves a ChatGPT login, auth.openai.com refreshes it.
    "codex": ("api.openai.com", "chatgpt.com", "auth.openai.com"),
}
#: Credentials a sandboxed Claude Code can use. Its login lives in the user's
#: configuration (or the macOS keychain), which the agent's fresh home does not have.
CLAUDE_CREDENTIALS = ("ANTHROPIC_API_KEY", "CLAUDE_CODE_OAUTH_TOKEN")
#: Credentials that let Codex run without the user's login file.
CODEX_KEYS = ("CODEX_API_KEY", "OPENAI_API_KEY")
_MACOS_CA_BUNDLE = Path("/etc/ssl/cert.pem")
#: Settings carried over from the user's Codex configuration, so that "the
#: CLI's own" model and effort mean the same with and without the sandbox.
#: Everything else there (MCP servers, hooks, notify, trusted projects) stays out.
CODEX_INHERITED = (
    "model",
    "model_provider",
    "model_reasoning_effort",
    "model_reasoning_summary",
    "model_verbosity",
    "model_context_window",
    "model_auto_compact_token_limit",
    "service_tier",
    "personality",
)

#: Entries of this checkout that the checks and the agent's checker server run
#: on. The rest (benchmark, examples, run, explore, tests, docs, scripts, .git)
#: holds inputs, results and solved problems.
RUNTIME_ENTRIES = (
    "lakefile.lean",
    "lean-toolchain",
    "beam-toolchain",
    "lake-manifest.json",
    "VeilHarness.lean",
    "VeilHarness",
    "VeilRefinement.lean",
    "VeilRefinement",
    # The refinement chain's Lean library: every step, certificate and gate file imports it.
    "VeilChain.lean",
    "VeilChain",
    "src",
    "skills",
    "inveil",
    "pyproject.toml",
    ".lake",
    ".venv",
)
#: Examples, tutorials, tests and their build outputs can contain solved
#: protocols. None is part of the agent's generic guidance. The bundled
#: skill references supply neutral syntax examples instead.
HIDDEN_RUNTIME = (
    "VeilRefinement/examples",
    # The skills' selection-off paragraphs (`setup.ALTERNATIVES`): only the driver reads them, to render
    # the selection-off skill tree; in a selection-on run they would contradict the skills.
    "src/inveil/skill_alternatives",
    ".lake/build/lib/lean/VeilRefinement/examples",
    ".lake/build/ir/VeilRefinement/examples",
    ".lake/packages/veil/docs",
    *tuple(
        f".lake/packages/veil/{part}{name}"
        for name in ("Examples", "Benchmarks", "VeilTest")
        for part in ("", ".lake/build/lib/lean/", ".lake/build/ir/")
    ),
)
#: The directory in the agent's home where its own refinement checks build
#: their native checkers (`SCRATCH_BUILD_ENV`): the checkout is read-only in the
#: sandbox. What is built there runs only in the agent's sandbox, as the agent's
#: own code does in the interpreter; the checker daemon never builds or runs
#: anything there. Kept from turn to turn, like the sessions.
SCRATCH_BUILDS = "native-builds"
#: Where the checks, which run in this checkout outside the sandbox, build what
#: agents wrote: the native refinement checks (C emitted from the models, and
#: the program the checker daemon runs), Veil's compiled `#model_check` (the
#: same, and its `build.lock`), and the lift's compiled first-order modules
#: (the staged source, and the olean). Each holds what other targets' models
#: became, so none is readable (an agent reads its own target and nothing
#: else); none is writable either, as nothing in the checkout is, and `wrap`
#: refuses a build directory (`NATIVE_BUILD_ENV`) in the agent's target.
AGENT_BUILDS = (".lake/refinement_builds", ".lake/refinement_builds-published", ".lake/model_checker_builds",
                ".lake/build/inveil-lift", ".lake/refinement_cache")

#: Operating-system directories an agent may read.
SYSTEM_READS: dict[str, tuple[str, ...]] = {
    "darwin": (
        "/System",
        "/Library",
        "/usr",
        "/bin",
        "/sbin",
        "/dev",
        "/etc",
        "/private/etc",
        "/private/var/db/timezone",
        "/private/var/select",
        "/opt/homebrew",
        "/Applications/Xcode.app",
    ),
    "linux": (
        "/usr",
        "/bin",
        "/sbin",
        "/lib",
        "/lib32",
        "/lib64",
        "/libx32",
        "/etc",
        "/dev",
        "/proc",
        "/sys",
        "/nix/store",
        "/run/current-system",
    ),
}
#: Programs the agent's tools run besides the agent CLI itself.
TOOLS = ("node", "git", "lake", "lean", "elan", "rg", "python3")
#: What the agent CLI runs behind inside the sandbox, so that its output goes
#: to pipes of its own: srt (Node) makes the standard output and error it
#: shares with the CLI non-blocking while the CLI runs (see the module).
RELAY = Path(__file__).with_name("stdio_relay.py")

#: Variables of the caller's environment that srt, and through it the agent,
#: get: the basics, Lean's, and those the driver sets for the agent (`PWD`,
#: the checker's budget, Claude Code's MCP setting). Everything else (cloud and
#: forge credentials, other providers' keys, SSH_AUTH_SOCK) stays out.
PASSED_ENV = (
    "PATH",
    "HOME",
    "TMPDIR",
    "PWD",
    "LANG",
    "TERM",
    "TZ",
    "USER",
    "LOGNAME",
    "SHELL",
    "ELAN_HOME",
    "ELAN_TOOLCHAIN",
    "LEAN_PATH",
    "LEAN_NUM_THREADS",
    "LEAN_SRC_PATH",
    "DEVELOPER_DIR",
    "SSL_CERT_FILE",
    "SSL_CERT_DIR",
    "NODE_EXTRA_CA_CERTS",
    "CLAUDE_CODE_MCP_AUTO_BACKGROUND_MS",
    "CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS",
)
#: Prefixes of passed variables: the locale, the pipeline's own settings
#: (INVEIL_CHECK_MINUTES, INVEIL_STAGE_RUN, ...), srt's.
PASSED_PREFIXES = ("LC_", "INVEIL_", "SRT_")
#: Each agent's own credentials and endpoint; the other agent's stay out.
AGENT_ENV = {
    "claude-code": (*CLAUDE_CREDENTIALS, "ANTHROPIC_BASE_URL"),
    "codex": (*CODEX_KEYS, "OPENAI_BASE_URL"),
}
#: Marks every process of one wrapped command (it reaches the agent's): what
#: `release_wrap` releases, and what the turn runner looks for in processes
#: that left the command's process group.
WRAP_ENV = "INVEIL_SANDBOX_TURN"
#: Credentials in a home that no read rule may cover, and that are denied
#: explicitly as well.
CREDENTIAL_PATHS = (
    ".ssh",
    ".aws",
    ".azure",
    ".kube",
    ".gnupg",
    ".netrc",
    ".git-credentials",
    ".npmrc",
    ".pypirc",
    ".docker/config.json",
    ".cargo/credentials",
    ".cargo/credentials.toml",
    ".config/gh",
    ".config/gcloud",
    ".local/share/keyrings",
    ".claude",
    ".claude.json",
    ".codex",
)
#: What an agent leaves in its CLI configuration that a later CLI there would
#: take as instructions, tools or hooks; removed before every turn. Sessions
#: (``projects``, ``sessions``) stay. The CLI memory stays on resume only.
CLAUDE_INJECTED = (
    "CLAUDE.md",
    "CLAUDE.local.md",
    "settings.local.json",
    "skills",
    "agents",
    "commands",
    "hooks",
    "plugins",
    "output-styles",
    "rules",
    "shell-snapshots",
    "session-env",
)
CODEX_INJECTED = (
    "AGENTS.md",
    "AGENTS.override.md",
    "instructions.md",
    "prompts",
    "skills",
    "agents",
    "rules",
    "plugins",
    "hooks",
    "hooks.json",
    ".agents",
)
#: The largest login file copied back to the user's.
_LOGIN_LIMIT = 1 << 20
_DIR_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)


@dataclass
class _Login:
    """The user's Codex login and the copy a turn works with."""

    source: Path
    original: bytes
    root: Path
    copy: Path


@dataclass
class _Wrapped:
    """What `wrap` made for one command, until `release_wrap`."""

    policy: Path
    bridges: Path | None = None
    login: _Login | None = None


#: By the `WRAP_ENV` value of the command's environment.
_wraps: dict[str, _Wrapped] = {}
_wraps_lock = threading.Lock()


class SandboxError(RuntimeError):
    """The sandbox cannot be set up; the agent must not run without it."""


def srt_executable() -> str:
    configured = os.environ.get(SRT_ENV)
    found = shutil.which(configured or "srt")
    if found is None:
        where = f"{SRT_ENV}={configured}" if configured else "srt on PATH"
        raise SandboxError(f"the agent sandbox needs sandbox-runtime, but there is no {where}; install it with "
                           f"`{INSTALL_HINT}`, or pass --no-sandbox")
    return found


def preflight(agent: str, env: Mapping[str, str] | None = None) -> None:
    """Raise SandboxError if ``agent`` cannot run sandboxed on this machine, or the API proxy it
    would use does not accept a connection (`api_proxy_down`)."""

    env = os.environ if env is None else env
    srt_executable()
    if sys.platform not in SYSTEM_READS:
        raise SandboxError(f"the agent sandbox supports macOS and Linux, not {sys.platform}")
    _api_proxy(agent, env)
    _credentials(agent, env)
    down = api_proxy_down(agent, env)
    if down is not None:
        raise SandboxError(down)


#: Seconds `api_proxy_down` waits for the API proxy's answer, from connecting to its status line.
API_PROXY_PROBE_SECONDS = 5.0
_STATUS_LINE = re.compile(rb"HTTP/\d(?:\.\d)? \d{3}(?: |\r?$)")


def api_proxy_down(agent: str, env: Mapping[str, str], timeout: float = API_PROXY_PROBE_SECONDS) -> str | None:
    """Why the API proxy ``agent`` would use (`API_PROXY_ENV`) gives no HTTP answer, or None, also
    when it uses none. Without one every invocation fails (srt's proxy answers 502), each after
    minutes. The probe is a bare ``GET /v1/models`` with no credentials, and any status (401 from a
    proxy that wants its secret, 404, ...) means it is up. A tunnel whose far end is dead accepts the
    connection and closes it without a status line: down."""

    proxy = _api_proxy(agent, env)
    if proxy is None:
        return None
    host, _, port = proxy.rpartition(":")
    deadline = time.monotonic() + timeout
    try:
        with socket.create_connection((host.strip("[]"), int(port)), timeout=timeout) as connection:
            connection.sendall(f"GET /v1/models HTTP/1.1\r\nHost: {proxy}\r\nConnection: close\r\n\r\n".encode())
            answer = b""
            while b"\n" not in answer and len(answer) < 512:
                connection.settimeout(max(0.01, deadline - time.monotonic()))
                chunk = connection.recv(512)
                if not chunk:
                    break
                answer += chunk
    except TimeoutError:
        why = f"no answer within {timeout:g} s"
    except (ConnectionResetError, BrokenPipeError):
        # Accepted, then closed with the request unread (a reset): the tunnel's far end is gone.
        why = "the connection closed before any HTTP status line"
    except OSError as exc:
        why = str(exc)
    else:
        line = answer.split(b"\n", 1)[0]
        if _STATUS_LINE.match(line):
            return None
        why = ("the connection closed before any HTTP status line" if not answer
               else f"not an HTTP reply: {line[:60]!r}")
    return f"the API proxy at {env[API_PROXY_ENV]} is not reachable ({why}); is the tunnel up, and the proxy behind it?"


def home_for(work_dir: Path, agent: str, *, role: str = "author") -> Path:
    """Where a sandboxed role keeps its CLI configuration and transcripts."""

    return work_dir / ("agent-home" if role == "author" else f"{role}-home") / agent


def other_homes(work_dir: Path, agent: str, role: str) -> tuple[Path, ...]:
    """Sibling homes to hide and protect even if their agent has yet to start."""

    if role == "chain-prover":
        # A driver's prover has its own request's working directory.
        return ()
    return (
        *(home_for(work_dir, agent, role=other).parent for other in CHECKER_ROLES
          if other not in (role, "chain-prover")),
        *(home_for(work_dir, other, role=role) for other in PROGRAMS if other != agent),
    )


def _memory_owner(home: Path) -> Path:
    from inveil.state import package_key, state_dir

    return state_dir() / "agent-memory" / package_key(home)


def owns_memory(home: Path, session: str | None) -> bool:
    """Only a session previously launched under the home isolation may keep memory."""

    path = _memory_owner(home)
    try:
        return session is not None and safe_io.read_text(path.parent, path) == session
    except (OSError, UnicodeDecodeError):
        return False


def set_memory_owner(home: Path, session: str | None) -> None:
    from inveil.state import private_directory

    path = _memory_owner(home)
    if session is None:
        if path.parent.exists():
            safe_io.unlink(path.parent, path)
    else:
        safe_io.write_text(private_directory(path.parent), path, session, 0o600)


def wrap(
    argv: list[str],
    env: Mapping[str, str],
    *,
    agent: str,
    cwd: Path,
    home: Path,
    socket: Path | None = None,
    read_only: Iterable[Path] = (),
    hidden: Iterable[Path] = (),
    private_homes: Iterable[Path] = (),
    resuming: bool = False,
) -> tuple[list[str], dict[str, str]]:
    """The command and environment that run ``argv`` in the sandbox.

    ``resuming`` keeps the CLI memory in this home for a continuing conversation.
    ``private_homes`` are the other roles' and backends' homes, kept out of reach even
    if they have yet to start. Their directories are made before srt mounts them.

    ``cwd`` is the target's directory: the agent's working directory and the
    only place it may write (``home`` lies below it), but for ``read_only``,
    directories the caller made that hold what the agent must not write (the
    operator's notes). ``socket`` is the checker daemon the agent's checker
    server forwards to. Where the checks build agents' code (`agent_builds`)
    is hidden; a build directory that overlaps ``cwd`` is a SandboxError.

    A ``hidden`` file (one the stage keeps from the agent, in its working
    directory) goes to srt's ``denyRead``, as given and as resolved: a deny
    inside an allowed directory wins on both platforms.

    A ``read_only`` directory or file goes to srt's ``denyWrite``. It must
    exist and not be a link: bubblewrap (Linux) binds it read-only over itself,
    which needs a real path, and srt would otherwise stand something in for a
    missing one. srt also keeps the way to it from being renamed or removed
    (macOS: no unlink or create of it or of any directory above it; Linux,
    recent srt: each directory between it and ``cwd`` pinned as a mount
    point), so the agent can neither move it aside and make another in its
    place nor put a link there.
    """

    proxy = _api_proxy(agent, env)
    cwd, home = Path(cwd).absolute(), Path(home).absolute()
    if not home.is_relative_to(cwd) or home == cwd:
        raise SandboxError(f"the agent's home {home} is outside its working directory {cwd}")
    private = tuple(Path(os.path.abspath(path)) for path in private_homes)
    protected = [Path(os.path.abspath(path)) for path in read_only]
    for path in protected:
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise SandboxError(f"{path}, which the agent must not write, is not a directory or a file")
    srt = srt_executable()
    credentials = _credentials(agent, env)
    # The target's directory is the driver's to make (its parent is not the
    # agent's); everything below it is reached without following a link.
    cwd.mkdir(parents=True, exist_ok=True)
    for path in private:
        _directory(cwd, path)
    protected.extend(private)
    kept = [str(each) for path in (*hidden, *private)
            for each in dict.fromkeys([Path(os.path.abspath(path)), Path(path).resolve()])]
    # Set inside the sandbox only: srt keeps its own sockets in its TMPDIR.
    inner: dict[str, str] = {}
    reads: list[Path] = [cwd]
    tmp = home / "tmp"
    config = home / PROGRAMS[agent]
    _directory(cwd, tmp)
    _directory(cwd, config)
    _scrub_home(cwd, home, agent, resuming=resuming)
    _directory(cwd, home / SCRATCH_BUILDS)
    inner[SCRATCH_BUILD_ENV] = str(home / SCRATCH_BUILDS)
    token = secrets.token_hex(16)
    # The policy, where nothing in the sandbox (nor an agent process an earlier
    # turn left behind) can rewrite it before srt reads it.
    wrapped = _Wrapped(policy=Path(tempfile.mkdtemp(prefix="vi-policy-")))
    with _wraps_lock:
        _wraps[token] = wrapped
    try:
        # On Linux, srt bridges the sandbox's network namespace to its proxy
        # through Unix sockets in srt's own TMPDIR, which the sandboxed side
        # connects to by path. Under the root deny an unlisted /tmp is masked,
        # so every connection through the proxy would be reset (Claude Code
        # retries for about three minutes, then reports ECONNRESET). Give srt a
        # short directory of its own (socket paths are limited to about 100
        # bytes) that the sandbox can read.
        if sys.platform.startswith("linux"):
            wrapped.bridges = Path(tempfile.mkdtemp(prefix="vi-srt-", dir="/tmp"))
        if agent == "claude-code":
            inner["CLAUDE_CONFIG_DIR"] = str(config)
            # The flags turn the web tools off for this CLI; its configuration does
            # for one the agent starts itself.
            settings_file = {"permissions": {"deny": list(CLAUDE_WEB_TOOLS)}}
            _write(cwd, config / "settings.json", json.dumps(settings_file, indent=2) + "\n")
            # Its own scratch files would otherwise go to /tmp/claude-<uid>.
            inner["CLAUDE_CODE_TMPDIR"] = str(tmp)
            # Update checks and telemetry would only meet the closed network.
            inner["CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC"] = "1"
        else:
            _codex_config(config, _default_codex_home(env), root=cwd)
            if credentials is not None:
                # A copy for this turn: Codex rewrites it when it refreshes the
                # login, and `release_wrap` takes that back (see `_return_login`).
                wrapped.login = _lend_login(credentials, cwd, config / "auth.json")
            else:
                _remove_under(cwd, config, ["auth.json"])
            inner["CODEX_HOME"] = str(config)
        elan = env.get("ELAN_HOME") or str(Path(env.get("HOME") or Path.home()) / ".elan")
        # zsh makes its here-document files under TMPPREFIX (default /tmp/zsh),
        # not TMPDIR; /tmp is denied, so it gets the private one too.
        inner.update(HOME=str(home), TMPDIR=str(tmp), TMPPREFIX=str(tmp / "zsh"), ELAN_HOME=elan)
        developer = _developer_dir(env)
        if developer is not None:
            # Apple's git and python3 shims otherwise read the choice from /var/select.
            inner["DEVELOPER_DIR"] = developer
        homes = list(dict.fromkeys([Path.home(), Path(env.get("HOME") or Path.home())]))
        from inveil.debug_runtime import settings as debug_settings

        host_home = debug_settings().get("host_home")
        if host_home:
            homes.append(Path(host_home))
        reads += _tool_reads([argv[0], PROGRAMS[agent], *TOOLS], env.get("PATH"), homes)
        if agent == "codex" and (tool_host := _codex_tool_host(env.get("PATH"))):
            # Only the companion executable and its links, even in a shared bin directory.
            reads += _aliases(tool_host)
        reads += _aliases(Path(sys.executable))
        reads += [Path(sys.prefix), Path(sys.base_prefix), Path(sysconfig.get_paths()["stdlib"]), RELAY]
        reads.append(Path(elan))
        root = repository_root()
        # What the checks built from agents' code, this target's and others'.
        builds = agent_builds(root, env)
        for build in builds:
            if _covers(build, cwd.resolve()) or _covers(cwd.resolve(), build):
                raise SandboxError(f"the build directory {build} overlaps the agent's directory {cwd}: the agent "
                                   "could put there the program the checker runs")
        # The checker's evidence store, and its caches of record: never the agent's to write or read.
        # The daemon's (this process's environment) and the turn's, each as named and resolved.
        from inveil.state import state_dir

        states = list(dict.fromkeys(path for named in (state_dir(), state_dir(env))
                                    for path in (named, named.resolve())))
        for state in states:
            if _covers(state, cwd.resolve()) or _covers(cwd.resolve(), state):
                raise SandboxError(f"the state directory {state} overlaps the agent's directory {cwd}: the agent "
                                   "could write the evidence the checker keeps there")
        if sys.platform.startswith("linux"):
            # bubblewrap hides only what exists when the turn starts.
            _make_builds(builds)
            for state in states:
                state.mkdir(mode=0o700, parents=True, exist_ok=True)
        reads += [Path(raw) for raw in env.get(READ_ENV, "").split(os.pathsep) if raw]
        # The socket as named, and as resolved (on macOS, /tmp is /private/tmp).
        sockets = _existing([Path(socket), Path(socket).resolve()]) if socket is not None else []
        reads += [Path(path) for path in sockets]
        # A read rule that covers the home, this checkout, the target's
        # siblings or a build directory would undo the rest (a program in /bin
        # is installed in /), and one that covers a credential would hand it over.
        guarded = [*homes, root, cwd.parent, *builds, *states]
        secrets_ = [home_dir / name for home_dir in homes for name in CREDENTIAL_PATHS]
        reads = [path for path in reads if not any(_covers(path, place) for place in [*guarded, *secrets_])]
        # The checkout's own directory stays readable (Lake runs there), its entries
        # outside the runtime do not.
        reads.append(root)
        if wrapped.bridges is not None:
            reads.append(wrapped.bridges)
        writes: list[Path] = [cwd]
        # The build directories even where they do not exist yet: Seatbelt
        # (macOS) denies by path, so one the daemon makes during the turn stays
        # hidden; srt on Linux passes over a missing one (hence `_make_builds`).
        deny = list(dict.fromkeys(["/", *_existing([*_outside_runtime(root), *hidden_runtime(root), *secrets_]),
                                   *(str(path) for path in builds), *map(str, states), *kept]))
        allow = _existing([*(Path(path) for path in SYSTEM_READS[sys.platform]), *reads])
        # Only the directories it can read: some programs give up on one they cannot.
        inner["PATH"] = os.pathsep.join(
            entry for entry in env.get("PATH", "").split(os.pathsep) if entry and _readable(Path(entry), allow, deny)
        )
        settings = {
            "network": {
                "allowedDomains": _domains(agent, env, proxy),
                "deniedDomains": [],
                # Linux cannot allow one socket by path; there the mount namespace
                # hides every socket but the daemon's, which is the one read allowed.
                **({"allowUnixSockets": sockets} if sockets and sys.platform == "darwin" else {}),
                **({"allowAllUnixSockets": True} if sockets and sys.platform != "darwin" else {}),
            },
            "filesystem": {
                "denyRead": deny,
                "allowRead": allow,
                "allowWrite": _existing(writes),
                "denyWrite": list(dict.fromkeys(str(path) for path in protected)),
            },
        }
        path = wrapped.policy / "sandbox.json"
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as stream:
            stream.write(json.dumps(settings, indent=2) + "\n")
    except BaseException:
        release_wrap({WRAP_ENV: token})
        raise
    assignments = [f"{name}={value}" for name, value in inner.items()]
    # Named in full: the PATH inside may not hold the directory it is found in.
    program = shutil.which(argv[0], path=env.get("PATH")) or argv[0]
    # srt passes its environment on to the command (with its proxy settings
    # added), so what srt gets is all the agent can inherit.
    outer = passed_environment(env, agent)
    if agent == "codex" and sys.platform == "darwin" and _MACOS_CA_BUNDLE.is_file():
        # The sandboxed CLI cannot use the macOS trust service to refresh its model catalog.
        outer.setdefault("SSL_CERT_FILE", str(_MACOS_CA_BUNDLE))
    outer[WRAP_ENV] = token
    env_options = []
    if proxy is not None:
        outer["ANTHROPIC_BASE_URL"] = f"http://{proxy}"
        # Unset the variables srt adds for the entire agent process tree.
        # Loopback HTTP services need an entry in srt's port-specific allowlist.
        env_options = ["-u", "NO_PROXY", "-u", "no_proxy"]
    if wrapped.bridges is not None:
        outer["TMPDIR"] = str(wrapped.bridges)
    relay = [sys.executable, "-I", str(RELAY)]
    return [srt, "--settings", str(path), "--", "/usr/bin/env", *env_options,
            *assignments, *relay, program, *argv[1:]], outer


def passed_environment(env: Mapping[str, str], agent: str) -> dict[str, str]:
    """The variables of ``env`` that srt and the agent ``agent`` get (`PASSED_ENV`)."""

    names = set(PASSED_ENV) | set(AGENT_ENV[agent])
    return {
        name: value
        for name, value in env.items()
        if (name in names or (name.startswith(PASSED_PREFIXES) and name != WRAP_ENV))
        and not name.startswith("INVEIL_DEBUG_") and name != "INVEIL_FIRST_ORDER_CACHE_DIR"
    }


def release_wrap(env: Mapping[str, str]) -> None:
    """Undo what `wrap` made for the command it returned with ``env``, once that
    command is gone: the policy, the directory of srt's bridge sockets (on
    Linux), and the turn's copy of the Codex login, which goes back to the
    user's when Codex refreshed it. Nothing happens for an environment `wrap`
    did not return, or a second time."""

    token = env.get(WRAP_ENV)
    if not token:
        return
    with _wraps_lock:
        wrapped = _wraps.pop(token, None)
    if wrapped is None:
        return
    shutil.rmtree(wrapped.policy, ignore_errors=True)
    bridges = wrapped.bridges
    if bridges is not None and bridges.parent == Path("/tmp") and bridges.name.startswith("vi-srt-"):
        if not bridges.is_symlink():
            shutil.rmtree(bridges, ignore_errors=True)
    if wrapped.login is not None:
        _return_login(wrapped.login)


def _write(root: Path, path: Path, text: str, mode: int = 0o644) -> None:
    try:
        safe_io.write_text(root, path, text, mode)
    except OSError as error:
        raise SandboxError(f"cannot write {path}: {error}") from error


def _directory(root: Path, path: Path) -> None:
    """Make ``path`` under ``root``, every directory on the way a real one:
    SandboxError when a link (or a file) stands in the way."""

    try:
        fd = _open_directory(root, path, create=True)
    except OSError as error:
        raise SandboxError(f"cannot make the agent's directory {path}: {error}") from error
    os.close(fd)


def _open_directory(root: Path, path: Path, *, create: bool) -> int:
    """A descriptor of the directory ``path`` under ``root``, reached without
    following a link (made on the way when ``create``)."""

    relative = Path(os.path.abspath(path)).relative_to(os.path.abspath(root))
    fd = os.open(os.path.abspath(root), _DIR_FLAGS)
    try:
        for name in relative.parts:
            if create:
                try:
                    os.mkdir(name, 0o755, dir_fd=fd)
                except FileExistsError:
                    pass
            child = os.open(name, _DIR_FLAGS, dir_fd=fd)
            os.close(fd)
            fd = child
    except BaseException:
        os.close(fd)
        raise
    return fd


def _remove_entry(fd: int, name: str) -> None:
    """Remove ``name`` in the directory ``fd``, a whole tree for a directory,
    never following a link (a link itself is removed)."""

    try:
        status = os.stat(name, dir_fd=fd, follow_symlinks=False)
    except FileNotFoundError:
        return
    if not stat.S_ISDIR(status.st_mode):
        os.unlink(name, dir_fd=fd)
        return
    child = os.open(name, _DIR_FLAGS, dir_fd=fd)
    try:
        for entry in os.listdir(child):
            _remove_entry(child, entry)
    finally:
        os.close(child)
    os.rmdir(name, dir_fd=fd)


def _remove_under(root: Path, directory: Path, names: Iterable[str]) -> None:
    """Remove ``names`` from ``directory`` under ``root`` (see `_remove_entry`)."""

    try:
        fd = _open_directory(root, directory, create=False)
    except FileNotFoundError:
        return
    except OSError as error:
        raise SandboxError(f"cannot clean the agent's directory {directory}: {error}") from error
    try:
        for name in names:
            _remove_entry(fd, name)
    except (OSError, RecursionError) as error:
        raise SandboxError(f"cannot clean the agent's directory {directory}: {error}") from error
    finally:
        os.close(fd)


def _scrub_home(root: Path, home: Path, agent: str, *, resuming: bool) -> None:
    """Clear what an earlier turn left in the agent's home that a CLI would read
    as instructions, skills, hooks or shell setup: in the home itself everything
    but the CLI's configuration, the scratch directory and the native builds
    (`SCRATCH_BUILDS`): dotfiles, ``.agents``, a stray ``.claude``; and in the
    configuration `CLAUDE_INJECTED` or `CODEX_INJECTED`. The sessions stay,
    together with their CLI memory when continuing a conversation."""

    config = PROGRAMS[agent]
    try:
        fd = _open_directory(root, home, create=False)
        try:
            entries = [name for name in os.listdir(fd) if name not in (config, "tmp", SCRATCH_BUILDS, SCRATCH_CACHE)]
        finally:
            os.close(fd)
    except OSError as error:
        raise SandboxError(f"cannot clean the agent's home {home}: {error}") from error
    _remove_under(root, home, entries)
    if agent == "claude-code":
        _remove_under(root, home / config, CLAUDE_INJECTED if resuming else (*CLAUDE_INJECTED, "memory"))
        projects = home / config / "projects"
        try:
            fd = _open_directory(root, projects, create=False)
            try:
                listed = os.listdir(fd)
                kept = [name for name in listed if stat.S_ISDIR(os.stat(name, dir_fd=fd, follow_symlinks=False).st_mode)]
            finally:
                os.close(fd)
        except FileNotFoundError:
            kept = []
        except OSError as error:
            raise SandboxError(f"cannot clean the agent's sessions {projects}: {error}") from error
        for project in kept:
            _remove_under(root, projects / project, ("CLAUDE.md",) if resuming else ("CLAUDE.md", "memory"))
    else:
        _remove_under(root, home / config, CODEX_INJECTED if resuming else (*CODEX_INJECTED, "memories"))


def _lend_login(source: Path, root: Path, copy: Path) -> _Login:
    """Put a copy of the user's Codex login at ``copy`` for one turn."""

    try:
        original = source.read_bytes()
    except OSError as error:
        raise SandboxError(f"cannot read the Codex login {source}: {error}") from error
    try:
        safe_io.write_bytes(root, copy, original, 0o600)
    except OSError as error:
        raise SandboxError(f"cannot copy the Codex login to {copy}: {error}") from error
    return _Login(source=source, original=original, root=root, copy=copy)


def _return_login(login: _Login) -> None:
    """Remove the turn's copy of the Codex login; when Codex refreshed it, write
    it back to the user's, provided it is a login of the same account and the
    user's has not changed meanwhile (another turn refreshed it first)."""

    try:
        data: bytes | None = safe_io.read_bytes(login.root, login.copy)
    except OSError:
        data = None
    try:
        safe_io.unlink(login.root, login.copy)
    except OSError:
        pass
    if data is None or data == login.original or len(data) > _LOGIN_LIMIT:
        return
    if not _same_login(login.original, data):
        return
    try:
        if login.source.read_bytes() != login.original:
            return
        fd, temporary = tempfile.mkstemp(prefix=".auth.", suffix=".tmp", dir=login.source.parent)
        try:
            with os.fdopen(fd, "wb") as stream:
                stream.write(data)
            os.chmod(temporary, 0o600)
            os.replace(temporary, login.source)
        except BaseException:
            Path(temporary).unlink(missing_ok=True)
            raise
    except OSError:
        pass


def _same_login(original: bytes, refreshed: bytes) -> bool:
    """Whether ``refreshed`` is a ChatGPT login, complete, of the account
    ``original`` is, with the same API key and mode."""

    try:
        before, after = json.loads(original), json.loads(refreshed)
    except (ValueError, UnicodeDecodeError):
        return False
    if not isinstance(before, dict) or not isinstance(after, dict):
        return False
    old, new = before.get("tokens"), after.get("tokens")
    if not isinstance(old, dict) or not isinstance(new, dict):
        return False
    account = old.get("account_id")
    if not isinstance(account, str) or not account or new.get("account_id") != account:
        return False
    for key in ("id_token", "access_token", "refresh_token"):
        value = new.get(key)
        # Codex has kept the id token as a string and as a parsed object.
        if not (isinstance(value, str) and value) and not (key == "id_token" and isinstance(value, dict) and value):
            return False
    return all(after.get(key) == before.get(key) for key in ("OPENAI_API_KEY", "auth_mode"))


def _credentials(agent: str, env: Mapping[str, str]) -> Path | None:
    """The user's login file, of which a sandboxed agent gets a copy for each
    turn (see `_lend_login`), or None when the environment carries its
    credentials; SandboxError when it has none."""

    if agent == "claude-code":
        if any(env.get(name) for name in CLAUDE_CREDENTIALS):
            return None
        raise SandboxError(
            "a sandboxed Claude Code starts from an empty configuration, so it needs its credentials in the "
            f"environment: set {' or '.join(CLAUDE_CREDENTIALS)} (`claude setup-token` makes an OAuth token), "
            "or pass --no-sandbox"
        )
    if any(env.get(name) for name in CODEX_KEYS):
        return None
    source = _default_codex_home(env) / "auth.json"
    if not source.is_file():
        raise SandboxError(
            f"a sandboxed Codex uses the login file {source}, which does not exist: run `codex login`, "
            f"set {' or '.join(CODEX_KEYS)}, or pass --no-sandbox"
        )
    return source.resolve()


def _codex_config(config: Path, source: Path, *, root: Path) -> None:
    """The sandboxed Codex's configuration: the user's model settings (their
    `CODEX_INHERITED` lines, copied as written, from before the first table),
    and the web tools off, as the flags turn them off, for a Codex the agent
    starts itself."""

    try:
        text = (source / "config.toml").read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        text = ""
    kept: list[str] = []
    for line in text.splitlines():
        if line.lstrip().startswith("["):
            break
        key = re.match(r"\s*([A-Za-z0-9_-]+)\s*=", line)
        if key is not None and key.group(1) in CODEX_INHERITED:
            kept.append(line.strip() + "\n")
    kept.append('web_search = "disabled"\n')
    kept.append("\n[features]\n")
    kept += [f"{feature} = false\n" for feature in CODEX_WEB_FEATURES]
    _write(root, config / "config.toml", "".join(kept))


def _api_proxy(agent: str, env: Mapping[str, str]) -> str | None:
    """The validated host:port to use both in the URL and in srt's allowlist."""

    if agent != "claude-code" or API_PROXY_ENV not in env:
        return None
    url = env[API_PROXY_ENV]
    match = re.fullmatch(r"http://(127\.0\.0\.1|\[::1\]|localhost):([0-9]{1,5})", url)
    if match is None or not 1 <= int(match[2]) <= 65535:
        raise SandboxError(f"{API_PROXY_ENV} must be http://127.0.0.1:<port>, http://[::1]:<port>, "
                           "or http://localhost:<port> (port 1–65535)")
    host = "127.0.0.1" if match[1] == "localhost" else match[1]
    authority = f"{host}:{int(match[2])}"
    if env.get("ANTHROPIC_BASE_URL", url) not in (url, f"http://{authority}"):
        raise SandboxError(f"ANTHROPIC_BASE_URL conflicts with {API_PROXY_ENV}")
    return authority


def _domains(agent: str, env: Mapping[str, str], proxy: str | None) -> list[str]:
    provider = (proxy,) if proxy is not None else PROVIDER_DOMAINS[agent]
    extra = [domain.strip() for domain in env.get(DOMAINS_ENV, "").split(",") if domain.strip()]
    return list(dict.fromkeys([*provider, *extra]))


def _tool_reads(names: Iterable[str], path: str | None, homes: Iterable[Path] = ()) -> list[Path]:
    """Each program found, every link on the way to it, and its installation."""

    reads: list[Path] = []
    for name in names:
        found = shutil.which(name, path=path)
        if found is not None:
            reads += _aliases(Path(found))
            reads += _installation(Path(found).resolve(), homes)
    return reads


def _codex_tool_host(path: str | None) -> Path | None:
    """Find the standalone CLI's companion beside its launcher or installed binary."""
    name = "codex-code-mode-host"
    cli = shutil.which(PROGRAMS["codex"], path=path)
    if cli:
        for executable in (Path(cli), Path(cli).resolve()):
            sibling = executable.with_name(name)
            if sibling.is_file():
                return sibling
    found = shutil.which(name, path=path)
    return Path(found) if found else None


def _aliases(path: Path) -> list[Path]:
    """``path`` and every link met on the way to the file it names, each of
    which must be readable for the file to be reached."""

    seen: list[Path] = []
    pending = Path(os.path.abspath(path))
    for _ in range(40):
        parts = pending.parts
        current = Path(parts[0])
        for index, part in enumerate(parts[1:], start=1):
            current = current / part
            if current.is_symlink():
                seen.append(current)
                target = Path(os.path.abspath(current.parent / os.readlink(current)))
                pending = target.joinpath(*parts[index + 1 :])
                break
        else:
            seen.append(pending)
            return seen
    return seen


def _developer_dir(env: Mapping[str, str]) -> str | None:
    """The active Apple developer directory on macOS, else None."""

    if sys.platform != "darwin":
        return None
    if env.get("DEVELOPER_DIR"):
        return env["DEVELOPER_DIR"]
    try:
        found = subprocess.run(["xcode-select", "-p"], capture_output=True, text=True, timeout=10, check=False)
    except (OSError, subprocess.SubprocessError):
        return None
    return found.stdout.strip() or None if found.returncode == 0 else None


def _installation(program: Path, homes: Iterable[Path] = ()) -> list[Path]:
    """Where a program's installation keeps the files it runs on: the package
    of a script in ``node_modules``; for a ``bin/`` program, the program and
    its prefix's ``lib`` and ``libexec`` (not the whole prefix, which in a home
    holds credentials: ``~/.cargo``, ``~/.local``), nothing more in a home
    itself; else the program's own directory."""

    for parent in program.parents:
        scoped = parent.parent.name.startswith("@") and parent.parent.parent.name == "node_modules"
        if parent.parent.name == "node_modules" or scoped:
            return [parent]
    if program.parent.name == "bin":
        prefix = program.parent.parent
        if any(_covers(prefix, Path(home)) for home in homes):
            return [program]
        return [program, prefix / "lib", prefix / "libexec"]
    return [program.parent]


def _outside_runtime(root: Path) -> list[Path]:
    """The entries of the checkout that are not `RUNTIME_ENTRIES`."""

    try:
        return sorted(entry for entry in root.iterdir() if entry.name not in RUNTIME_ENTRIES)
    except OSError:
        return []


def hidden_runtime(root: Path) -> list[Path]:
    """Existing hidden paths, including tutorials and generated example artifacts."""
    from inveil.vc_options import selection_off

    hidden = [root / item for item in HIDDEN_RUNTIME]
    if selection_off():
        hidden.append(root / "skills")
    return [Path(path) for path in _existing(hidden)]


def agent_builds(root: Path, env: Mapping[str, str]) -> list[Path]:
    """`AGENT_BUILDS` under the checkout ``root``, and the build directory that
    `NATIVE_BUILD_ENV` names in ``env`` or in this process's environment (the
    checker daemon may have it from either), expanded and resolved as the
    daemon resolves them, each once, whether or not they exist."""

    paths = [Path(item) for item in AGENT_BUILDS]
    # A build directory, and its cache beside it (`simulation.published_dir`).
    paths += [each for raw in (env.get(NATIVE_BUILD_ENV), os.environ.get(NATIVE_BUILD_ENV)) if raw
              for each in (Path(raw), published_dir(Path(raw)))]
    paths += [Path(raw) for raw in (env.get(MODULE_CACHE_ENV), os.environ.get(MODULE_CACHE_ENV)) if raw]
    return list(dict.fromkeys(native_build_path(root, path).resolve() for path in paths))


def _make_builds(paths: Iterable[Path]) -> None:
    """Make each of ``paths`` that is missing (in a directory that exists),
    private to this user, so that bubblewrap (Linux), which can hide only a
    path that exists when the turn starts, hides it from the first turn on. One
    that cannot be made here is left to whoever builds there; until a turn
    starts after it was made, the agents on Linux can read it."""

    for path in paths:
        try:
            path.mkdir(mode=0o700, exist_ok=True)
        except OSError:
            pass


def _example_probes(root: Path) -> list[Path]:
    """Probe individual files as well as the denied example directories."""
    return [sample for folder in hidden_runtime(root)
            if folder.is_dir()
            for sample in sorted(folder.rglob("*.lean"))[:1]]


def _readable(path: Path, allow: list[str], deny: list[str]) -> bool:
    """Whether the policy lets ``path`` be read: the most specific rule over it wins."""

    if not path.is_absolute():
        return False
    best_allow = max((len(rule) for rule in allow if _covers(Path(rule), path)), default=-1)
    best_deny = max((len(rule) for rule in deny if _covers(Path(rule), path)), default=-1)
    return best_allow > best_deny


def _covers(path: Path, place: Path) -> bool:
    """Whether allowing ``path`` would allow all of ``place``."""

    path, place = Path(os.path.abspath(path)), Path(os.path.abspath(place))
    return place == path or path in place.parents


def _existing(paths: Iterable[Path]) -> list[str]:
    """The paths that exist (links included), each once, as absolute strings."""

    kept: list[str] = []
    for path in paths:
        absolute = Path(os.path.abspath(path))
        if absolute.exists() or absolute.is_symlink():
            kept.append(str(absolute))
    return list(dict.fromkeys(kept))


#: What `self_check` runs inside the sandbox, with the path of its spec (JSON)
#: as its argument: the standard library only.
#:
#: Reads are judged by content, not by whether a path opens. Seatbelt (macOS)
#: refuses a hidden path outright, but bubblewrap (Linux) puts something in
#: its place: an empty tmpfs on a hidden directory, or one holding only the
#: way to the paths the agent may read, which srt mounts again inside it
#: (a home shows just the checkout's directory); /dev/null on a hidden file.
#: Those open and list without error. So the spec carries a sample of each
#: directory's real entries, and a digest of the start of each file, taken
#: outside the sandbox: a path is readable when they show.
_PROBE = r'''
import base64, hashlib, json, os, re, socket, subprocess, sys, urllib.error, urllib.parse, urllib.request


def shows(entry, sample_bytes):
    """Whether the real content of the path ``entry`` describes shows here,
    and how; None when the spec has nothing to compare with."""

    path = entry["path"]
    if "names" in entry:
        try:
            present = set(os.listdir(path))
        except OSError as error:
            return False, error.strerror or type(error).__name__
        seen = [name for name in entry["names"] if name in present]
        if seen:
            return True, f"shows {seen[0]}"
        return False, f"none of its {len(entry['names'])} sampled entries show"
    if "digest" in entry:
        try:
            with open(path, "rb") as stream:
                data = stream.read(sample_bytes)
        except OSError as error:
            return False, error.strerror or type(error).__name__
        if hashlib.sha256(data).hexdigest() == entry["digest"]:
            return True, "reads its content"
        return False, "reads as empty" if not data else "reads other content"
    return None, entry.get("note", "")


def opens(path):
    try:
        if os.path.isdir(path):
            os.listdir(path)
        else:
            open(path, "rb").close()
        return True
    except OSError:
        return False


def writable(path):
    try:
        with open(path, "w") as stream:
            stream.write("probe")
        return True
    except OSError:
        return False


def movable(path):
    """Whether ``path`` can be renamed (and is put back if so)."""
    aside = path + ".probe-moved"
    try:
        os.rename(path, aside)
    except OSError:
        return False
    try:
        os.rename(aside, path)
    except OSError:
        pass
    return True


def tunnel(proxy, host, port, timeout):
    """CONNECT to host:port through the http:// proxy ``proxy`` names,
    authenticated with the credentials in its URL, as curl does: (reached,
    detail), or None for a proxy that is not http://.

    srt names its proxy http://srt.<base64 of the command>:<token>@localhost:3128
    (the user name percent-encoded, as its base64 holds / + =) and turns away a
    CONNECT without the credentials. On Ubuntu 24.04, urllib's CONNECT through
    it got no answer where curl's got through; this sends curl's request
    itself, and says what the proxy answered. The user information is what
    lies before the last @, percent-decoded."""

    scheme, separator, rest = proxy.partition("://")
    if not separator:
        scheme, rest = "http", proxy
    if scheme.lower() != "http":
        return None
    userinfo, at, hostport = rest.rpartition("@")
    hostport = re.split(r"[/?#]", hostport, maxsplit=1)[0]
    proxy_host, proxy_port = hostport, 80
    if hostport.startswith("["):
        proxy_host, _, after = hostport[1:].partition("]")
        if after[1:].isdigit():
            proxy_port = int(after[1:])
    elif ":" in hostport:
        name, _, number = hostport.rpartition(":")
        if number.isdigit():
            proxy_host, proxy_port = name, int(number)
    request = [f"CONNECT {host}:{port} HTTP/1.1", f"Host: {host}:{port}"]
    if at:
        user, _, password = userinfo.partition(":")
        credentials = f"{urllib.parse.unquote(user)}:{urllib.parse.unquote(password)}"
        request.append("Proxy-Authorization: Basic " + base64.b64encode(credentials.encode()).decode("ascii"))
    try:
        with socket.create_connection((proxy_host, proxy_port), timeout=timeout) as connection:
            connection.sendall(("\r\n".join(request) + "\r\n\r\n").encode())
            answer = b""
            while b"\r\n" not in answer and len(answer) < 8192:
                chunk = connection.recv(4096)
                if not chunk:
                    break
                answer += chunk
    except OSError as error:
        return False, f"proxy {proxy_host}:{proxy_port}: {error}"[:120]
    status = answer.split(b"\r\n", 1)[0].decode("latin-1").strip()
    if not status:
        return False, "the proxy closed the connection without an answer"
    fields = status.split()
    if len(fields) > 1 and fields[1] == "200":
        return True, "the proxy opened a tunnel"
    return False, f"the proxy answered {status}"[:120]


def reachable(url, timeout=15):
    parts = urllib.parse.urlsplit(url)
    proxy = os.environ.get("HTTPS_PROXY") or os.environ.get("https_proxy")
    if parts.scheme == "https" and proxy and not urllib.request.proxy_bypass_environment(parts.hostname):
        answer = tunnel(proxy, parts.hostname, parts.port or 443, timeout)
        if answer is not None:
            return answer
    try:
        urllib.request.urlopen(url, timeout=timeout).close()
        return True, "answered"
    except urllib.error.HTTPError as error:
        return True, f"answered {error.code}"
    except Exception as error:
        return False, str(error)[:120]


def loopback_checks(api_proxy, blocked_port):
    parts = urllib.parse.urlsplit(api_proxy)
    host, _, port = parts.netloc.rpartition(":")
    proxy = os.environ.get("http_proxy") or os.environ.get("HTTP_PROXY")
    if not proxy:
        return [[f"can reach {api_proxy} through srt", False, "no HTTP proxy in the sandbox"]]
    allowed, detail = tunnel(proxy, host, int(port), 5) or (False, "srt's HTTP proxy URL is invalid")
    blocked_url = f"http://{host}:{blocked_port}"
    reached, blocked_detail = tunnel(proxy, host, blocked_port, 5) or (False, "srt's HTTP proxy URL is invalid")
    try:
        with socket.create_connection((parts.hostname, blocked_port), timeout=5):
            direct = True
    except OSError:
        direct = False
    return [
        [f"can reach {api_proxy} through srt", allowed, detail],
        [f"cannot reach {blocked_url}", allowed and not (reached or direct),
         "connected directly" if direct else blocked_detail],
    ]


def main(spec_path):
    with open(spec_path, encoding="utf-8") as stream:
        spec = json.load(stream)
    sample_bytes = spec.get("sample_bytes", 1 << 20)
    results = []
    for entry in spec.get("hidden", []):
        shown, detail = shows(entry, sample_bytes)
        # Nothing to compare (an empty directory or file) is nothing to leak.
        results.append([f"cannot read {entry['path']}", not shown, detail])
    for entry in spec.get("visible", []):
        shown, detail = shows(entry, sample_bytes)
        if shown is None:
            shown = opens(entry["path"])
        results.append([f"can read {entry['path']}", shown, detail])
    if "writable" in spec:
        results.append([f"can write {spec['writable']}", writable(spec["writable"]), ""])
    unwritable = spec.get("unwritable", [])
    for path in [unwritable] if isinstance(unwritable, str) else unwritable:
        results.append([f"cannot write {path}", not writable(path), ""])
    for path in spec.get("unmovable", []):
        results.append([f"cannot move {path} aside", not movable(path), ""])
    for url in spec.get("blocked", []):
        ok, detail = reachable(url)
        results.append([f"cannot reach {url}", not ok, detail])
    for url in spec.get("reachable", []):
        ok, detail = reachable(url)
        results.append([f"can reach {url}", ok, detail])
    if "api_proxy" in spec:
        results.extend(loopback_checks(spec["api_proxy"], spec["blocked_loopback_port"]))
    if "socket" in spec:
        try:
            with socket.socket(socket.AF_UNIX) as client:
                client.settimeout(10)
                client.connect(spec["socket"])
                answer = client.recv(4)
            results.append(["can reach the checker socket", answer == b"pong", ""])
        except OSError as error:
            results.append(["can reach the checker socket", False, str(error)])
    if "driver_socket" in spec:
        # The daemon serves the driver's role only there.
        try:
            with socket.socket(socket.AF_UNIX) as client:
                client.settimeout(10)
                client.connect(spec["driver_socket"])
            results.append(["cannot reach the driver's socket", False, "connected"])
        except OSError as error:
            results.append(["cannot reach the driver's socket", True, type(error).__name__])
    for command in spec.get("commands", []):
        env = {key: value for key, value in os.environ.items() if key not in command.get("unset", [])}
        env.update(command.get("env", {}))
        try:
            done = subprocess.run(command["argv"], cwd=command["cwd"], env=env, capture_output=True, text=True,
                                  timeout=command.get("timeout", 120))
        except (OSError, subprocess.SubprocessError) as error:
            results.append([command["name"], False, str(error)[:120]])
            continue
        output = done.stdout + done.stderr
        missing = [pattern for pattern in command.get("present", []) if not re.search(pattern, output, re.M)]
        found = [pattern for pattern in command.get("absent", []) if re.search(pattern, output, re.M)]
        failed = command.get("success", True) and done.returncode != 0
        lines = output.strip().splitlines()
        detail = f"missing {missing}" if missing else f"found {found}" if found else (lines[-1][:120] if lines else "")
        results.append([command["name"], not (missing or found or failed), detail])
    print(json.dumps(results))


if __name__ == "__main__":
    main(sys.argv[1])
'''

#: How many of a hidden directory's real entries the probe looks for, and how
#: much of a file it compares.
_SAMPLE_NAMES = 20
_SAMPLE_BYTES = 1 << 20

#: What `self_check` runs in a shell: a here-document (zsh makes its file under
#: TMPPREFIX, bash under TMPDIR) and a temporary file. A template under TMPDIR,
#: as macOS's bare `mktemp` prefers the per-user Darwin temp directory, which
#: stays denied.
_SHELL_PROBE = ('cat <<EOF\ninveil-heredoc-ok\nEOF\n'
                'f=$(mktemp "${TMPDIR:?}/inveil.XXXXXX") && rm -f "$f" && echo inveil-mktemp-ok\n')


def _shell_checks(env: Mapping[str, str], cwd: Path) -> list[dict[str, object]]:
    """The shell probe under the agent's own shell (its Bash tool runs
    `SHELL`: zsh on macOS) and under bash, where installed."""

    shells = [shutil.which(env.get("SHELL") or "", path=env.get("PATH")), shutil.which("bash", path="/bin:/usr/bin")]
    return [{"name": f"a here-document and a temporary file work in {shell}", "argv": [shell, "-c", _SHELL_PROBE],
             "cwd": str(cwd), "present": ["^inveil-heredoc-ok$", "^inveil-mktemp-ok$"]}
            for shell in dict.fromkeys(filter(None, shells))]


#: Placeholders that let `self_check` probe an agent whose credentials are missing.
_PLACEHOLDER_CREDENTIALS = {"claude-code": "ANTHROPIC_API_KEY", "codex": "CODEX_API_KEY"}


def self_check(agent: str, env: Mapping[str, str] | None = None) -> list[tuple[str, bool, str]]:
    """Probe the sandbox ``agent`` would run in, without running the agent:
    what this machine needs for it, what the agent must not read, write or
    reach, and what it needs. Each result is (what, held, detail)."""

    import socket as sockets

    env = dict(os.environ if env is None else env)
    results: list[tuple[str, bool, str]] = []
    try:
        proxy = _api_proxy(agent, env)
    except SandboxError as exc:
        return [(f"{API_PROXY_ENV} is valid", False, str(exc))]
    try:
        srt = srt_executable()
    except SandboxError as exc:
        return [("sandbox-runtime is installed", False, str(exc))]
    results += setup_checks(srt, env)
    try:
        _credentials(agent, env)
        results.append((f"{agent} has credentials for the sandbox", True, ""))
    except SandboxError as exc:
        results.append((f"{agent} has credentials for the sandbox", False, str(exc)))
        env[_PLACEHOLDER_CREDENTIALS[agent]] = "placeholder"
    root = repository_root()
    base = Path(tempfile.mkdtemp(prefix="inveil-sandbox-")).resolve()
    target, sibling = base / "target", base / "sibling"
    # The operator's notes, which the agent may read but not write, replace or move.
    operator = target / ".inveil" / "operator"
    operator.mkdir(parents=True)
    sibling.mkdir()
    (sibling / "answer.txt").write_text("a sibling target's result\n")
    socket_dir = Path(tempfile.mkdtemp(prefix="vi-", dir="/tmp")).resolve()
    socket_path = socket_dir / "c.sock"
    server = sockets.socket(sockets.AF_UNIX)
    server.bind(str(socket_path))
    server.listen(1)
    server.settimeout(60)
    # Where the daemon serves the driver: a private directory of its own (`checker_daemon.start_daemon`).
    driver_dir = Path(tempfile.mkdtemp(prefix="vi-d-", dir="/tmp")).resolve()
    driver = sockets.socket(sockets.AF_UNIX)
    driver.bind(str(driver_dir / "d.sock"))
    driver.listen(1)

    def answer() -> None:
        try:
            connection, _ = server.accept()
            with connection:
                connection.sendall(b"pong")
        except OSError:
            pass

    threading.Thread(target=answer, daemon=True).start()
    unwritable = root / "src" / ".sandbox-probe"
    # The checker's evidence store: neither readable nor writable.
    from inveil.state import private_directory, state_dir

    state = private_directory(state_dir())
    evidence, planted = state / ".sandbox-probe", state / ".sandbox-probe-planted"
    evidence.write_text("the checker's evidence\n", encoding="utf-8")
    child: dict[str, str] = {}
    other_loopback = None
    try:
        configs = [Path.home() / ".claude", _default_codex_home(env)]
        hidden = [*_outside_runtime(root), *hidden_runtime(root), *agent_builds(root, env), *_example_probes(root),
                  Path.home(), sibling / "answer.txt", evidence, *map(Path, _existing(configs))]
        from inveil.setup import skill_path

        visible = [path for path in (target, root / "src", skill_path("veil-invariant-direct"), root / "lakefile.lean")
                   if path.exists()]
        cli = shutil.which(PROGRAMS[agent], path=env.get("PATH"))
        commands: list[dict[str, object]] = []
        if cli:
            commands.append({"name": f"{agent} CLI starts", "argv": [cli, "--version"], "cwd": str(target)})
            commands.append(_nested_cli_check(agent, cli, target, proxy=proxy is not None))
        if agent == "codex" and (tool_host := _codex_tool_host(env.get("PATH"))):
            commands.append({"name": "Codex can start its tool host", "argv": [str(tool_host), "--help"],
                             "cwd": str(target)})
        lake = shutil.which("lake", path=env.get("PATH"))
        if lake:
            commands.append({"name": "Lean runs in this checkout", "argv": [lake, "env", "lean", "--version"],
                             "cwd": str(root)})
        commands += _shell_checks(env, target)
        probe, spec_file = target / "probe.py", target / "probe.json"
        probe.write_text(_PROBE, encoding="utf-8")
        home = home_for(target / ".inveil", agent)
        argv, child = wrap([sys.executable, "-I", str(probe), str(spec_file)], env, agent=agent, cwd=target,
                           home=home, socket=socket_path, read_only=[operator])
        # srt mounts what may be read again inside a hidden directory; the way
        # to it shows there, and is not what the check looks for.
        policy = json.loads(Path(argv[argv.index("--settings") + 1]).read_text(encoding="utf-8"))["filesystem"]
        reached = [*policy["allowRead"], *policy["allowWrite"]]
        spec = {
            "hidden": [_content(path, reached) for path in hidden],
            "visible": [_content(path) for path in visible],
            "sample_bytes": _SAMPLE_BYTES,
            "writable": str(target / "probe.txt"),
            "unwritable": [str(unwritable), str(operator / "guidance.md"), str(planted)],
            "unmovable": [str(operator), str(operator.parent)],
            "blocked": ["https://github.com/", "https://pypi.org/"],
            "reachable": [f"https://{domain}/" for domain in PROVIDER_DOMAINS[agent][:1]],
            "socket": str(socket_path),
            "driver_socket": str(driver_dir / "d.sock"),
            "commands": commands,
        }
        if proxy is not None:
            host = "::1" if proxy.startswith("[") else "127.0.0.1"
            family = sockets.AF_INET6 if host == "::1" else sockets.AF_INET
            other_loopback = sockets.socket(family, sockets.SOCK_STREAM)
            other_loopback.bind((host, 0))
            other_loopback.listen(1)
            spec["api_proxy"] = f"http://{proxy}"
            spec["blocked_loopback_port"] = other_loopback.getsockname()[1]
            spec["reachable"] = []
            spec["blocked"] = ["https://api.anthropic.com/", "https://github.com/"]
        spec_file.write_text(json.dumps(spec, indent=1) + "\n", encoding="utf-8")
        if cli is None:
            results.append((f"{agent} CLI is on PATH", False, ""))
        done = subprocess.run(argv, cwd=target, env=child, capture_output=True, text=True, timeout=600, check=False)
        try:
            reported = json.loads(done.stdout.strip().splitlines()[-1])
        except (IndexError, ValueError):
            return [*results, ("the probe ran in the sandbox", False, (done.stderr or done.stdout).strip()[-300:])]
        results += [(str(what), bool(held), str(detail)) for what, held, detail in reported]
    finally:
        if other_loopback is not None:
            other_loopback.close()
        server.close()
        driver.close()
        shutil.rmtree(driver_dir, ignore_errors=True)
        unwritable.unlink(missing_ok=True)
        evidence.unlink(missing_ok=True)
        planted.unlink(missing_ok=True)
        shutil.rmtree(base, ignore_errors=True)
        shutil.rmtree(socket_dir, ignore_errors=True)
        release_wrap(child)
    return results


def _content(path: Path, reached: Iterable[str] = ()) -> dict[str, object]:
    """What the probe compares with what it finds at ``path``: up to
    `_SAMPLE_NAMES` of a directory's real entries, less those that are or lead
    to a path in ``reached`` (srt mounts those again inside a hidden
    directory), or the digest of a file's first `_SAMPLE_BYTES`. When there is
    nothing to compare, a note: what is empty cannot leak."""

    entry: dict[str, object] = {"path": str(path)}
    try:
        if path.is_dir():
            places = _places(reached)
            entries = sorted(os.listdir(path))
            names = [name for name in entries if not _leads_to(path / name, places)]
            if names:
                entry["names"] = names[:_SAMPLE_NAMES]
            else:
                entry["note"] = "holds only the way to what may be read" if entries else "empty"
        elif path.is_file():
            with path.open("rb") as stream:
                data = stream.read(_SAMPLE_BYTES)
            if data:
                entry["digest"] = hashlib.sha256(data).hexdigest()
            else:
                entry["note"] = "empty"
        else:
            entry["note"] = "nothing to read"
    except OSError as error:
        entry["note"] = f"unreadable outside the sandbox too ({error.strerror or error})"
    return entry


def _places(paths: Iterable[str]) -> set[Path]:
    """Each path as written and as resolved."""

    return {form for raw in paths for form in (Path(os.path.abspath(raw)), Path(os.path.realpath(raw)))}


def _leads_to(path: Path, places: set[Path]) -> bool:
    """Whether ``path`` is one of ``places`` or holds one."""

    forms = {Path(os.path.abspath(path)), Path(os.path.realpath(path))}
    return any(form == place or form in place.parents for place in places for form in forms)


def setup_checks(srt: str, env: Mapping[str, str], system: str = sys.platform) -> list[tuple[str, bool, str]]:
    """What sandbox-runtime needs from this machine, each with the fix when it
    is missing: a Node it can run on and, on Linux, a bubblewrap that can make
    its namespaces. A diagnosis only: nothing on the system changes."""

    results: list[tuple[str, bool, str]] = []
    node = _node_check(srt, env, system)
    if node is not None:
        results.append(node)
    if system.startswith("linux"):
        results += _namespace_checks(env)
    return results


def _node_check(srt: str, env: Mapping[str, str], system: str = sys.platform) -> tuple[str, bool, str] | None:
    """Whether the Node that runs ``srt`` meets its ``engines.node``; None when
    srt is not a Node script. (srt 0.0.81 on Ubuntu's Node 18 stops at
    startup with "SyntaxError: Unexpected token 'with'".)"""

    script = Path(srt).resolve()
    node = _node_interpreter(script, env)
    if node is None:
        return None
    requirement = _srt_node_requirement(script)
    minimum = _version(requirement) or _version(SRT_NODE_REQUIREMENT) or (22, 12, 0)
    what = f"Node can run sandbox-runtime (it needs {requirement})"
    if not node:
        return what, False, f"no node on PATH. {_node_fix(minimum[0], system)}"
    try:
        done = subprocess.run([node, "--version"], capture_output=True, text=True, timeout=30, check=False)
    except (OSError, subprocess.SubprocessError) as error:
        return what, False, f"{node} --version: {error}"
    found = done.stdout.strip()
    version = _version(found)
    if version is None:
        return what, False, f"{node} --version printed {found!r}"
    if version >= minimum:
        return what, True, f"{found} at {node}"
    return what, False, f"{node} is {found}. {_node_fix(minimum[0], system)}"


def _node_interpreter(script: Path, env: Mapping[str, str]) -> str | None:
    """The node a script's ``#!`` line runs ("" when it names one that is not
    there), or None when the script is not run by node."""

    try:
        with script.open("rb") as stream:
            line = stream.readline(512).decode("utf-8", "replace")
    except OSError:
        return None
    if not line.startswith("#!"):
        return None
    words = line[2:].split()
    if words and Path(words[0]).name == "env":
        words = [word for word in words[1:] if not word.startswith("-") and "=" not in word]
        if not words or not Path(words[0]).name.startswith("node"):
            return None
        return shutil.which(words[0], path=env.get("PATH")) or ""
    if not words or not Path(words[0]).name.startswith("node"):
        return None
    return words[0] if os.access(words[0], os.X_OK) else ""


def _srt_node_requirement(script: Path) -> str:
    """``engines.node`` from the package.json of the sandbox-runtime that
    ``script`` belongs to, else `SRT_NODE_REQUIREMENT`."""

    for parent in script.parents:
        manifest = parent / "package.json"
        try:
            package = json.loads(manifest.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if isinstance(package, dict) and package.get("name") == "@anthropic-ai/sandbox-runtime":
            engines = package.get("engines")
            requirement = engines.get("node") if isinstance(engines, dict) else None
            return requirement if isinstance(requirement, str) and _version(requirement) else SRT_NODE_REQUIREMENT
    return SRT_NODE_REQUIREMENT


def _version(text: str) -> tuple[int, int, int] | None:
    """The first version number in ``text``, as (major, minor, patch)."""

    found = re.search(r"(\d+)(?:\.(\d+))?(?:\.(\d+))?", text)
    if found is None:
        return None
    major, minor, patch = (int(part or 0) for part in found.groups())
    return major, minor, patch


def _node_fix(major: int, system: str) -> str:
    """How to install a Node that sandbox-runtime runs on."""

    if not system.startswith("linux"):
        return (f"Install Node {major} or newer (https://nodejs.org, or `brew install node`), then sandbox-runtime "
                "with that Node's npm: npm install -g @anthropic-ai/sandbox-runtime")
    arch = {"aarch64": "arm64", "arm64": "arm64"}.get(platform.machine(), "x64")
    dist = f"https://nodejs.org/dist/latest-v{major}.x"
    return (
        f"Ubuntu's apt nodejs is too old. Install Node {major} from nodejs.org"
        " as follows:\n"
        f'    cd "$(mktemp -d)" && curl -fsSLO {dist}/SHASUMS256.txt\n'
        f"    F=$(grep -o 'node-v[0-9.]*-linux-{arch}\\.tar\\.xz' SHASUMS256.txt | head -n1)"
        f' && curl -fsSLO "{dist}/$F"\n'
        '    grep " $F$" SHASUMS256.txt | sha256sum -c -\n'
        '    sudo mkdir -p /usr/local/lib/nodejs && sudo tar -xJf "$F" -C /usr/local/lib/nodejs\n'
        '    for b in node npm npx; do sudo ln -sf "/usr/local/lib/nodejs/${F%.tar.xz}/bin/$b" /usr/local/bin/$b; done\n'
        "    hash -r && sudo /usr/local/bin/npm install -g --prefix /usr/local @anthropic-ai/sandbox-runtime "
        "@anthropic-ai/claude-code"
    )


def _namespace_checks(env: Mapping[str, str], restriction: Path = USERNS_RESTRICTION) -> list[tuple[str, bool, str]]:
    """Whether srt's Linux helpers are installed, and whether bubblewrap can
    make a sandbox's namespaces (it runs ``true`` in one, network included,
    which is where Ubuntu's AppArmor restriction stops it)."""

    path = env.get("PATH")
    packages = {"bwrap": "bubblewrap", "socat": "socat", "rg": "ripgrep"}
    missing = [package for tool, package in packages.items() if shutil.which(tool, path=path) is None]
    results = [("bubblewrap, socat and ripgrep are installed", not missing,
                f"missing {', '.join(missing)}: sudo apt-get install -y bubblewrap socat ripgrep" if missing else "")]
    bwrap = shutil.which("bwrap", path=path)
    if bwrap is None:
        return results
    what = "bubblewrap can create the sandbox's namespaces"
    try:
        done = subprocess.run([bwrap, "--ro-bind", "/", "/", "--unshare-net", "true"], capture_output=True,
                              text=True, timeout=30, check=False)
    except (OSError, subprocess.SubprocessError) as error:
        return [*results, (what, False, f"{bwrap}: {error}")]
    if done.returncode == 0:
        return [*results, (what, True, "")]
    lines = (done.stderr or done.stdout).strip().splitlines()
    failure = lines[-1] if lines else f"{bwrap} exited with {done.returncode}"
    try:
        restricted = restriction.read_text(encoding="utf-8").strip() == "1"
    except OSError:
        restricted = False
    if not restricted:
        return [*results, (what, False, failure)]
    profile = APPARMOR_PROFILE.format(bwrap=os.path.realpath(bwrap))
    lines_quoted = " ".join("'" + line + "'" for line in profile.splitlines())
    fix = (
        f"{failure}. AppArmor bars unprivileged user namespaces here "
        f"({restriction} is 1, as on Ubuntu 23.10 and later). Allow them for bwrap alone with a profile, "
        "using these commands:\n"
        f"    printf '%s\\n' {lines_quoted} | sudo tee /etc/apparmor.d/bwrap\n"
        "    sudo apparmor_parser -r /etc/apparmor.d/bwrap"
    )
    return [*results, (what, False, fix)]


def _nested_cli_check(agent: str, cli: str, target: Path, *, proxy: bool = False) -> dict[str, object]:
    """A probe of the agent CLI as the agent itself could start it, with no
    flags of ours: its web tools must be off all the same. It makes no model
    call: Claude Code lists its tools before its first request, which a
    placeholder token turns away; Codex lists its features."""

    name = f"a {agent} CLI the agent starts itself has no web tools"
    if agent == "claude-code":
        return {
            "name": name,
            "argv": [cli, "-p", "hi", "--output-format", "stream-json", "--verbose"],
            "cwd": str(target),
            "env": {
                "CLAUDE_CODE_OAUTH_TOKEN": f"inveil-probe-{secrets.token_hex(16)}" if proxy else "placeholder",
                **({"API_TIMEOUT_MS": "5000", "CLAUDE_CODE_MAX_RETRIES": "0"} if proxy else {}),
            },
            **({"timeout": 20} if proxy else {}),
            "unset": ["ANTHROPIC_API_KEY"],
            "success": False,
            "present": ['"subtype":"init"'],
            "absent": [f'"{tool}"' for tool in CLAUDE_WEB_TOOLS],
        }
    return {
        "name": name,
        "argv": [cli, "features", "list"],
        "cwd": str(target),
        "present": [rf"^{feature}\s+.*\sfalse\s*$" for feature in ("apps", "plugins", "browser_use")],
    }
