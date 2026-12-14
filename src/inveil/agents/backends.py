"""Per-CLI knowledge: how to launch each agent and how to read what it prints.

Everything that differs between Claude Code and Codex lives here.  The turn
runner in :mod:`inveil.agents.turn` only sees the :class:`Backend`
interface: a command line, a child environment, an event reader that turns one
JSON event into log lines plus facts about the invocation, a meter that reads
what the CLI records about its sessions on disk, and a rule for folding an
invocation's accounting into the turn's running totals.

Accounting covers every invocation, also one that failed, hit a usage limit or
was killed: Claude Code streams each model message's usage, which stands in
when no final result arrives; Codex prints usage only when a turn completes,
so its own session log (``rollout-*.jsonl``), which records every model call,
is read instead.
"""

from __future__ import annotations

import json
import math
import os
import re
import subprocess
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, TypeGuard

from inveil import safe_io
from inveil.agents import prover, sketcher
from inveil.agents.ceiling import UsageCeiling
from inveil.agents.pricing import message_cost

AGENTS: tuple[str, ...] = ("claude-code", "codex")
#: Each agent's CLI; a sandboxed agent's configuration directory in its home
#: is named after it too.
PROGRAMS: dict[str, str] = {"claude-code": "claude", "codex": "codex"}
CLAUDE_SUBAGENT_MIN_VERSION = (2, 1, 284)
#: Which checker tools an agent gets: the author's, or the judge's (records only).
CHECKER_ROLES: tuple[str, ...] = ("author", "judge", "reporter", "chain-prover")

# Longest tool-call summary written to the readable log.
SUMMARY_LIMIT = 160
# How many recent non-JSON output lines are kept as error evidence.
DIAGNOSTIC_LINES = 20

# Variables Claude Code sets for its own child processes.  If an outer Claude
# Code session launches the pipeline, they would make the agent we spawn think
# it is running nested inside that session.
_CLAUDE_NESTING_VARIABLES = ("CLAUDECODE", "CLAUDE_CODE_ENTRYPOINT", "CLAUDE_CODE_SSE_PORT")
# Claude Code settings that would change how the checker server runs: this one
# starts MCP servers without the agent's environment (PATH, the budget variables).
_CLAUDE_MCP_VARIABLES = ("CLAUDE_CODE_MCP_ALLOWLIST_ENV",)
# The server's MCP connection status when it is usable.
_CLAUDE_MCP_CONNECTED = "connected"

# Input fields that best describe a tool call, most informative first.
_SUMMARY_KEYS = ("command", "file_path", "notebook_path", "pattern", "path", "url", "query", "description", "prompt")

# Claude Code reports API errors as assistant messages from this pseudo-model;
# they are not the model's work.
_CLAUDE_SYNTHETIC_MODEL = "<synthetic>"
# Tools that reach the web without the local network: the provider runs them.
CLAUDE_WEB_TOOLS = ("WebSearch", "WebFetch")
# The tools that start a subagent (`Task` is the older CLIs' name for `Agent`).
CLAUDE_SUBAGENT_TOOLS = ("Agent", "Task")
# Codex features that reach the web or outside services by way of the provider
# (connectors, plugins) or a browser of their own.
CODEX_WEB_FEATURES = (
    "apps",
    "plugins",
    "remote_plugin",
    "browser_use",
    "browser_use_external",
    "in_app_browser",
    "computer_use",
    "memories",
)
# Codex items that show the agent working: a reply or a tool call.
_CODEX_PROGRESS_ITEMS = frozenset({"agent_message", "command_execution", "mcp_tool_call", "file_change", "web_search"})
# Codex's quota windows within one ``rate_limits`` report.
_CODEX_WINDOWS = ("primary", "secondary")
# A session id we accept from the CLI's output or the agent-writable session
# file. It goes on the CLI's command line (where a leading "-" would be an
# option, e.g. ``-cweb_search="live"``) and into a file name (where anything
# else could be a glob pattern or a path).
_SESSION_ID = re.compile(r"[0-9A-Za-z][0-9A-Za-z_-]{0,127}")
# The name Codex gives a session's log: rollout-<local start time>-<session id>.jsonl,
# in sessions/<year>/<month>/<day>/.
_ROLLOUT_NAME = re.compile(r"rollout-\d{4}-\d{2}-\d{2}T\d{2}-\d{2}-\d{2}-(?P<session>.+)\.jsonl")
_ROLLOUT_DIRS = (re.compile(r"\d{4}"), re.compile(r"\d{2}"), re.compile(r"\d{2}"))


def valid_session_id(value: object) -> TypeGuard[str]:
    """Whether ``value`` may be used as a session id (see `_SESSION_ID`)."""

    return isinstance(value, str) and _SESSION_ID.fullmatch(value) is not None


@dataclass(frozen=True)
class AgentSettings:
    """Which agent CLI to drive and how.

    ``retries`` bounds the automatic continuations in a row after invocations
    that made no progress (transient errors, refusals, unexplained deaths); an
    invocation that made progress restarts the count.  ``max_wait`` is how many
    seconds one turn may spend in total waiting for usage limits to reset; 0
    gives up at the first limit.  With a ``checker_socket``, the agent's
    checker MCP server forwards its calls to the driver's checker daemon there,
    with ``checker_role``'s tools; without one, it runs a checker of its own.
    With ``sandbox``, the agent runs in the OS sandbox of
    :mod:`inveil.agents.sandbox`, without the tools its provider runs on
    the open web, and may not write ``read_only``: existing directories,
    in its working directory or not, that hold the operator's notes; nor
    read ``hidden``: files of its target the stage keeps from it.
    ``on_background`` is called with the checker tool and arguments that
    tell the checker of the agent's background tasks (`Invocation.checker_calls`).
    With a ``usage_ceiling``, the turn pauses when the provider reports the
    five-hour window at or above it (`inveil.agents.ceiling`).
    """

    agent: str = "claude-code"
    model: str | None = None
    effort: str | None = None
    retries: int = 20
    max_wait: float = 12 * 3600
    checker_socket: Path | None = None
    checker_role: str = "author"
    checker_stage: str | None = None
    #: Give the author a Sketcher when running the sketch workflow.
    sketch: bool = False
    #: Offer the direct stage's ghost delivery (`submit_ghost_protocol`; `--enable-with-ghost`).
    with_ghost: bool = False
    sandbox: bool = False
    #: Whether the agent may start subagents. Off for a given-invariant run: the
    #: comparison with the other prover measures one agent's work, without helpers.
    subagents: bool = True
    read_only: tuple[Path, ...] = ()
    hidden: tuple[Path, ...] = ()
    on_background: Callable[[str, dict[str, Any]], None] | None = field(default=None, compare=False, repr=False)
    on_event: Callable[[dict[str, Any]], None] | None = field(default=None, compare=False, repr=False)
    cancelled: Callable[[], bool] | None = field(default=None, compare=False, repr=False)
    usage_ceiling: UsageCeiling | None = None

    def __post_init__(self) -> None:
        if self.agent not in AGENTS:
            raise ValueError(f"unknown agent {self.agent!r}; expected one of {', '.join(AGENTS)}")
        if self.checker_role not in CHECKER_ROLES:
            raise ValueError(f"unknown checker role {self.checker_role!r}; expected one of {', '.join(CHECKER_ROLES)}")
        if self.retries < 0:
            raise ValueError(f"retries must be non-negative, got {self.retries}")
        if not self.max_wait >= 0:  # also rejects NaN
            raise ValueError(f"max_wait must be non-negative, got {self.max_wait}")


def subagent_version_problem(settings: AgentSettings) -> str | None:
    """Check the CLI before a stage that relies on Claude's subagent model selection."""
    if settings.agent != "claude-code" or not (
        (prover.enabled() and prover.offered(settings.checker_stage, settings.checker_role))
        or (settings.sketch and sketcher.offered(settings.checker_stage, settings.checker_role))
    ):
        return None
    minimum = ".".join(map(str, CLAUDE_SUBAGENT_MIN_VERSION))
    requirement = f"Claude Code {minimum} or newer is required for InVeil subagents"
    try:
        result = subprocess.run([PROGRAMS["claude-code"], "--version"], capture_output=True,
                                text=True, check=True, timeout=5)
    except (OSError, subprocess.SubprocessError):
        return f"{requirement}. Could not run claude --version."
    match = re.match(r"\s*(\d+)\.(\d+)\.(\d+)\b", result.stdout)
    if match is None:
        return f"{requirement}. Could not identify the installed version."
    if tuple(map(int, match.groups())) < CLAUDE_SUBAGENT_MIN_VERSION:
        return f"{requirement}. Found {match[0].strip()}. Run claude update."
    return None


@dataclass
class Totals:
    """Accounting accumulated over the invocations of one run of a turn.

    :mod:`inveil.agents.usage` turns it into that run's record in the usage
    file; a resumed run starts from the figures it continues, so its record can
    hold only what it added.
    """

    agent: str
    session_id: str | None = None
    invocations: int = 0
    total_cost_usd: float | None = None
    num_turns: int = 0
    duration_ms: int = 0
    usage: dict[str, int | float] = field(default_factory=dict)
    #: Codex: what each session consumed in all, by session id (a figure that
    #: only grows, so a resumed session's new figure replaces its old one).
    sessions: dict[str, dict[str, int | float]] = field(default_factory=dict)
    #: Claude Code reports the running cost of the conversation it continues;
    #: this is its latest figure, already counted in ``total_cost_usd``.
    conversation_cost_usd: float = 0.0
    #: Spend recovered from invocations with no final result. CLI 2.1.281
    #: persists completed result totals, but omits a SIGKILLed invocation on
    #: resume. Keep this outside its reported running-total baseline.
    estimated_cost_usd: float = 0.0
    #: Estimates not yet followed by a CLI report. Historical estimates remain
    #: in the total, but must not flag every later, ordinary resumed turn.
    pending_estimated_cost_usd: float = 0.0
    cost_estimated: bool = False
    cost_ambiguous: bool = False
    unpriced: bool = False
    #: The model the CLI said it ran, when the settings named none.
    model: str | None = None
    #: How many invocations took their token figures from each source, kept in a
    #: usage record's ``usage_sources``: the CLI's final report (``result`` from
    #: Claude Code, ``turn.completed`` from Codex), the per-message usage Claude
    #: Code streams (``messages``: exact input and cache figures, but each
    #: message's output count as of its start, so a lower bound), Codex's
    #: session log (``rollout``), or nowhere (``none``: it reported nothing).
    sources: dict[str, int] = field(default_factory=dict)
    #: The provider's quota windows: per window, the first and the last report seen.
    rate_limits: dict[str, dict[str, Any]] = field(default_factory=dict)

    @classmethod
    def empty(cls, agent: str) -> Totals:
        return cls(agent=agent, total_cost_usd=_backend(agent).initial_cost)


@dataclass
class Invocation:
    """What a single run of the agent CLI reported, filled in while streaming."""

    #: The session this run continued, if any (None: a fresh conversation).
    resumed_session: str | None = None
    session_id: str | None = None
    ignored_sessions: list[str] = field(default_factory=list)
    succeeded: bool = False
    # The model produced at least one reply or tool call (not merely an error).
    progressed: bool = False
    # Error evidence: structured error texts, HTTP-like statuses, raw diagnostics.
    errors: list[str] = field(default_factory=list)
    statuses: list[int] = field(default_factory=list)
    diagnostics: deque[str] = field(default_factory=lambda: deque(maxlen=DIAGNOSTIC_LINES))
    exit_code: int | None = None
    #: Set when the turn stopped the CLI for the usage ceiling (`inveil.agents.ceiling`).
    ceiling_hit: bool = False
    wall_ms: int = 0
    # Accounting as reported by the CLI itself.
    reported: bool = False
    cost_usd: float | None = None
    num_turns: int = 0
    duration_ms: int | None = None
    usage: dict[str, int | float] = field(default_factory=dict)
    #: Claude Code: each model message's usage as streamed, by message id; it
    #: counts only for an invocation that ends without a result.
    messages: dict[str, dict[str, int | float]] = field(default_factory=dict)
    message_costs: dict[str, float | None] = field(default_factory=dict)
    transcript_usage: bool = False
    #: Codex: what the session has consumed in all, read from its session log
    #: after the invocation (None: no log was found), and before it.
    session_usage: dict[str, int | float] | None = None
    session_usage_before: dict[str, int | float] | None = None
    #: The provider's quota windows reported during the invocation: per window,
    #: the first and the last report.
    rate_limits: dict[str, dict[str, Any]] = field(default_factory=dict)
    #: The model the CLI said it ran.
    model: str | None = None
    # Codex item ids already written to the log.
    logged_items: set[str] = field(default_factory=set)
    #: Claude Code: the checker calls (tool, arguments) about its background tasks (subagents,
    #: background commands) not yet made (`_Turn._take` makes them): `background_done` for one seen to
    #: finish, `background_delivered` once the CLI has given those to the agent.
    checker_calls: list[tuple[str, dict[str, Any]]] = field(default_factory=list)
    #: Claude Code: the finished tasks the CLI has not yet given the agent.
    undelivered_tasks: list[dict[str, str]] = field(default_factory=list)
    sketch_task_ids: set[str] = field(default_factory=set)

    def see_session(self, value: object) -> list[str]:
        """Record a session id; the first one of the invocation wins.

        An id that is not plain letters, digits, ``_`` and ``-`` (at most 128,
        not starting with ``-``) is ignored: it would go on the CLI's command line.
        """

        if not isinstance(value, str) or not value:
            return []
        if not valid_session_id(value):
            return [f"! ignoring a malformed session id {value[:80]!r}"]
        if self.session_id is None:
            self.session_id = value
            return []
        if value != self.session_id and value not in self.ignored_sessions:
            self.ignored_sessions.append(value)
            return [f"! a second session id {value} appeared; staying with {self.session_id}"]
        return []

    def evidence(self) -> list[str]:
        return [*self.errors, *self.diagnostics]


class Backend:
    """Interface implemented once per agent CLI."""

    name = ""
    # Starting value of ``total_cost_usd``; ``None`` when the CLI reports no price.
    initial_cost: float | None = 0.0

    def command(self, settings: AgentSettings, session_id: str | None, package: Path | None) -> list[str]:
        raise NotImplementedError

    def environment(self, base: Mapping[str, str], cwd: Path) -> dict[str, str]:
        child = dict(base)
        child["PWD"] = str(cwd)
        return child

    def read(self, event: dict[str, Any], invocation: Invocation) -> list[str]:
        """Digest one JSON event; return the lines it contributes to the readable log."""

        raise NotImplementedError

    def meter(self) -> SessionMeter:
        """A fresh reader of what the CLI records about its sessions, for one run of a turn."""

        return SessionMeter()

    def account(self, invocation: Invocation, totals: Totals) -> None:
        raise NotImplementedError


class SessionMeter:
    """Reads what an agent CLI writes about its own sessions on disk, around each invocation.

    :meth:`before` runs just before the CLI starts, with its final command line
    and environment; :meth:`after` once it has exited, however that happened.
    Both fill in the invocation and return lines for the readable log.  This
    base reads nothing: the CLI's output is all there is.
    """

    def before(self, invocation: Invocation, argv: Sequence[str], env: Mapping[str, str]) -> list[str]:
        return []

    def after(self, invocation: Invocation) -> list[str]:
        return []


class ClaudeCode(Backend):
    name = "claude-code"
    initial_cost = 0.0

    def meter(self) -> SessionMeter:
        return ClaudeSessions()

    def command(self, settings: AgentSettings, session_id: str | None, package: Path | None) -> list[str]:
        program = PROGRAMS[self.name]
        argv = [program, "-p", "--output-format", "stream-json", "--verbose", "--dangerously-skip-permissions"]
        if package is not None:
            # Imported here: the checker server module pulls in the inference stack.
            from inveil.checker_server import attempt_slots, claude_mcp_config

            sketches = settings.subagents and settings.sketch and sketcher.offered(settings.checker_stage,
                                                                                    settings.checker_role)
            config = claude_mcp_config(package, socket=settings.checker_socket, role=settings.checker_role,
                                       sketch_wait=sketches, with_ghost=settings.with_ghost,
                                       **({'stage': settings.checker_stage} if settings.checker_stage else {}))
            argv += ["--mcp-config", config]
            agents = prover.subagents(
                settings.checker_stage, settings.checker_role,
                model=prover.model_for("basic"), escalation_model=prover.model_for("advanced"),
            ) if settings.subagents else {}
            if agents:
                argv += ["--append-system-prompt", prover.NOTE.format(slots=attempt_slots(),
                                                                     minutes=prover.REPORT_MINUTES)]
            if sketches:
                agents[sketcher.NAME] = sketcher.definition(os.environ.get("INVEIL_SKETCHER_MODEL") or "claude-opus-5-5")
            if agents:
                definitions = {}
                for name, agent in agents.items():
                    tools = list(agent.file_tools)
                    tools += [f"mcp__veil_checker__{tool}" for tool in agent.checker_tools]
                    definition = {"description": agent.description, "prompt": agent.prompt,
                                  "model": agent.model, "tools": tools}
                    if agent.effort is not None:
                        definition["effort"] = agent.effort
                    definitions[name] = definition
                argv += ["--agents", json.dumps(definitions)]
        # No MCP servers from the user's own configuration (claude.ai connectors and the
        # like): a stage needs none of them, and an experiment must not depend on them.
        argv.append("--strict-mcp-config")
        # Web search runs on the provider's side, out of the sandbox's reach.
        disallowed = [*(CLAUDE_WEB_TOOLS if settings.sandbox else ()),
                      *(() if settings.subagents else CLAUDE_SUBAGENT_TOOLS)]
        if disallowed:
            argv += ["--disallowedTools", *disallowed]
        if settings.model:
            argv += ["--model", settings.model]
        if settings.effort:
            argv += ["--effort", settings.effort]
        if session_id:
            argv += ["--resume", _checked_session(session_id)]
        return argv

    def environment(self, base: Mapping[str, str], cwd: Path) -> dict[str, str]:
        child = super().environment(base, cwd)
        for name in (*_CLAUDE_NESTING_VARIABLES, *_CLAUDE_MCP_VARIABLES):
            child.pop(name, None)
        # A checker call blocks until its job finishes or reaches its review time,
        # as with Codex; Claude Code would otherwise move a long call to the background.
        child["CLAUDE_CODE_MCP_AUTO_BACKGROUND_MS"] = "0"
        # After a turn ends, `claude -p` waits for background tasks (subagents,
        # background shell commands) for only 10 minutes by default and then
        # stops them. The author ends its turn to wait for its provers, so wait
        # until they finish; the run deadline still bounds the turn.
        child["CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS"] = "0"
        return child

    def read(self, event: dict[str, Any], invocation: Invocation) -> list[str]:
        lines = invocation.see_session(event.get("session_id"))
        kind = event.get("type")
        if kind == "assistant":
            assistant = self._assistant(event)
            if not self._synthetic(event):
                if assistant:
                    invocation.progressed = True
                self._message_usage(event, invocation)
            if event.get("parent_tool_use_id"):
                # A subagent's message: marked, so the author's own lines stay apart.
                assistant = [f"[subagent] {line}" for line in assistant]
            lines += assistant
        elif kind == "result":
            lines += self._result(event, invocation)
        elif kind == "rate_limit_event":
            self._rate_limits(event, invocation)
        elif kind == "system" and event.get("subtype") == "init":
            lines += self._init(event, invocation)
        elif kind == "system" and event.get("subtype") == "task_started":
            task = self._task_identity(event)
            if task and event.get("is_backgrounded") is True and (
                    event.get("subagent_type") == sketcher.NAME or task["task_id"] in invocation.sketch_task_ids):
                invocation.sketch_task_ids.add(task["task_id"])
                invocation.checker_calls.append(("sketch_started", task))
        elif kind == "system" and event.get("subtype") == "task_notification":
            lines += self._task_notification(event, invocation)
        if invocation.undelivered_tasks and (kind == "result" or (kind == "user" and not event.get("parent_tool_use_id"))):
            # The CLI gives a finished task to the agent with its next message (a tool result): a later
            # review wait must not return with it again. The end of the run ends what was not given.
            invocation.checker_calls.append(("background_delivered", {"tasks": invocation.undelivered_tasks}))
            invocation.undelivered_tasks = []
        return lines

    @staticmethod
    def _task_identity(event: dict[str, Any]) -> dict[str, str]:
        task_id = event.get("task_id")
        if not isinstance(task_id, str) or not task_id:
            return {}
        task = {"task_id": task_id}
        execution_id = event.get("run_id") or event.get("tool_use_id")
        if isinstance(execution_id, str) and execution_id:
            task["execution_id"] = execution_id
        return task

    @classmethod
    def _task_notification(cls, event: dict[str, Any], invocation: Invocation) -> list[str]:
        """Forward an execution's terminal event without folding later runs of its task together."""
        identity, status = cls._task_identity(event), event.get("status")
        if not identity or status not in ("completed", "failed", "stopped"):
            return []
        notification_id = event.get("uuid")
        if isinstance(notification_id, str) and notification_id:
            identity["notification_id"] = notification_id
        task = {**identity, "status": status}
        for key in ("tool_use_id", "summary", "output_file"):
            if isinstance(event.get(key), str):
                task[key] = event[key]
        invocation.checker_calls.append(("background_done", task))
        invocation.undelivered_tasks.append(identity)
        return [f"[background] task {identity['task_id']} {status}"]

    @staticmethod
    def _message_usage(event: dict[str, Any], invocation: Invocation) -> None:
        """Remember a model message's usage; every content block of it repeats the same figures."""

        message = event.get("message")
        if not isinstance(message, dict):
            return
        identifier, usage = message.get("id"), message.get("usage")
        # Without an id the blocks of one message could not be told apart.
        if isinstance(identifier, str) and identifier and isinstance(usage, dict):
            figures: dict[str, int | float] = {}
            add_numbers(figures, usage)
            previous = invocation.messages.setdefault(identifier, {})
            for key, value in figures.items():
                previous[key] = max(previous.get(key, 0), value)
            model = message.get('model') or invocation.model or ''
            cost = message_cost(str(model), usage)
            old = invocation.message_costs.get(identifier)
            invocation.message_costs[identifier] = max(old or 0., cost) if cost is not None else None

    @staticmethod
    def _rate_limits(event: dict[str, Any], invocation: Invocation) -> None:
        """Note the subscription's quota windows (``utilization`` is a fraction of each window)."""

        info = event.get("rate_limit_info")
        if not isinstance(info, dict):
            return
        seen = _utc_now()
        kind, status = info.get("rateLimitType"), info.get("status")
        windows = info.get("unifiedWindows")
        if isinstance(windows, dict) and windows:
            for name, report in windows.items():
                if isinstance(name, str) and isinstance(report, dict):
                    # The status describes the window the event is about.
                    extra = {"status": status} if name == kind and isinstance(status, str) else {}
                    see_window(invocation.rate_limits, name, {**report, **extra}, seen)
        elif isinstance(kind, str) and kind:
            report = {key: info[key] for key in ("status", "utilization", "resetsAt") if key in info}
            see_window(invocation.rate_limits, kind, report, seen)

    @staticmethod
    def _init(event: dict[str, Any], invocation: Invocation) -> list[str]:
        """Note the model; warn about MCP servers that did not connect (the session goes on without them)."""

        model = event.get("model")
        if isinstance(model, str) and model and invocation.model is None:
            invocation.model = model
        lines: list[str] = []
        servers = event.get("mcp_servers")
        for server in servers if isinstance(servers, list) else []:
            if isinstance(server, dict) and server.get("status") != _CLAUDE_MCP_CONNECTED:
                lines.append(f"! MCP server {server.get('name') or '?'} is {server.get('status') or 'not connected'}")
        errors = event.get("mcp_server_errors")
        for error in errors if isinstance(errors, list) else []:
            if isinstance(error, dict):
                lines.append(f"! MCP server {error.get('name') or '?'}: {error.get('message') or 'configuration error'}")
        return lines

    @staticmethod
    def _synthetic(event: dict[str, Any]) -> bool:
        """Whether an assistant event is the CLI's own error report rather than the model's output."""

        message = event.get("message")
        model = message.get("model") if isinstance(message, dict) else None
        return model == _CLAUDE_SYNTHETIC_MODEL or bool(event.get("isApiErrorMessage") or event.get("error"))

    @staticmethod
    def _assistant(event: dict[str, Any]) -> list[str]:
        message = event.get("message")
        content = message.get("content") if isinstance(message, dict) else None
        if isinstance(content, str):
            return [content] if content.strip() else []
        if not isinstance(content, list):
            return []
        lines: list[str] = []
        for block in content:
            if not isinstance(block, dict):
                continue
            if block.get("type") == "text":
                text = block.get("text")
                if isinstance(text, str) and text.strip():
                    lines.append(text.rstrip())
            elif block.get("type") == "tool_use":
                lines.append(tool_line(str(block.get("name") or "tool"), block.get("input")))
        return lines

    @staticmethod
    def _result(event: dict[str, Any], invocation: Invocation) -> list[str]:
        subtype = event.get("subtype")
        is_error = bool(event.get("is_error"))
        if subtype == "success" and not is_error:
            invocation.succeeded = True
        invocation.reported = True
        cost = event.get("total_cost_usd")
        if _is_count(cost):
            # The conversation's running cost: a later result in the same run
            # (one per background-task notification) restates it, not adds to it.
            invocation.cost_usd = float(cost)
        invocation.num_turns += _as_int(event.get("num_turns"))
        if _is_count(event.get("duration_ms")):
            invocation.duration_ms = (invocation.duration_ms or 0) + _as_int(event.get("duration_ms"))
        usage = event.get("usage")
        if isinstance(usage, dict):
            add_numbers(invocation.usage, usage)
        status = event.get("api_error_status")
        if isinstance(status, int) and not isinstance(status, bool):
            invocation.statuses.append(status)
        lines: list[str] = []
        if is_error or subtype != "success":
            text = event.get("result")
            detail = text.strip() if isinstance(text, str) and text.strip() else str(subtype or "error")
            invocation.errors.append(detail)
            if isinstance(status, int) and not isinstance(status, bool):
                detail = f"{detail} (status {status})"
            lines.append(f"! {detail}")
        stats = [f"{_as_int(event.get('num_turns'))} turns"]
        if _is_number(cost):
            stats.append(f"${float(cost):.4f}")
        if _is_number(event.get("duration_ms")):
            stats.append(f"{_as_int(event.get('duration_ms')) / 1000:.1f}s")
        label = "error" if is_error else (subtype or "?")
        lines.append(f"[result {label}: {', '.join(stats)}]")
        return lines

    def account(self, invocation: Invocation, totals: Totals) -> None:
        if invocation.resumed_session is None:
            totals.conversation_cost_usd = 0.
            totals.estimated_cost_usd = 0.
            totals.pending_estimated_cost_usd = 0.
        if invocation.cost_usd is not None:
            # A resumed run restores the last completed result's running cost
            # (its token usage is the run's own). Estimates for invocations
            # without a final result stay separate from this baseline.
            before = totals.conversation_cost_usd
            # TERM can persist the CLI total before its result reaches us, then
            # be escalated to KILL. No amount-based heuristic distinguishes
            # that overlap from genuinely new spend of the same size.
            if totals.pending_estimated_cost_usd > 0:
                totals.cost_ambiguous = True
            totals.pending_estimated_cost_usd = 0.
            # A smaller report can also mean the CLI reset its running total.
            # Preserve everything already accounted; never emit a negative turn.
            added = invocation.cost_usd - before if invocation.cost_usd >= before else invocation.cost_usd
            totals.conversation_cost_usd = invocation.cost_usd
            totals.total_cost_usd = (totals.total_cost_usd or 0.) + added
        elif invocation.messages:
            costs = [invocation.message_costs.get(key) for key in invocation.messages]
            if all(cost is not None for cost in costs):
                estimate = sum(cost for cost in costs if cost is not None)
                totals.total_cost_usd = (totals.total_cost_usd or 0.) + estimate
                totals.estimated_cost_usd += estimate
                totals.pending_estimated_cost_usd += estimate
                totals.cost_estimated = True
            else:
                totals.unpriced = True
        totals.num_turns += invocation.num_turns if invocation.reported or invocation.num_turns else len(invocation.messages)
        if invocation.reported and invocation.duration_ms is not None:
            totals.duration_ms += invocation.duration_ms
        else:
            totals.duration_ms += invocation.wall_ms
        if invocation.reported or invocation.usage:
            add_numbers(totals.usage, invocation.usage)
            source = "result"
        elif invocation.messages:
            # No result (the CLI died or was killed): the streamed messages still
            # show what the run consumed, their output counts as a lower bound.
            for figures in invocation.messages.values():
                add_numbers(totals.usage, figures)
            source = 'transcript_messages' if invocation.transcript_usage else 'messages'
        else:
            source = "none"
        _note(invocation, totals, source)


def claude_project(cwd: str) -> str:
    return re.sub(r'[^A-Za-z0-9]', '-', cwd)


class ClaudeSessions(SessionMeter):
    """Recover completed message usage from the current CLI's transcript only.

    Read under the config root without following links. Message ids seen
    before resuming are excluded, including replayed/compacted old messages.
    Stream and transcript entries for the same id are merged, never added.
    """

    def __init__(self) -> None:
        self.homes: tuple[Path, ...] = ()
        self.project = ''
        self.before_ids: set[str] = set()

    def before(self, invocation: Invocation, argv: Sequence[str], env: Mapping[str, str]) -> list[str]:
        homes = [Path(item.split('=', 1)[1]) for item in argv if item.startswith('CLAUDE_CONFIG_DIR=')]
        homes.append(Path(env.get('CLAUDE_CONFIG_DIR') or str(Path(env.get('HOME') or str(Path.home())) / '.claude')))
        self.homes = tuple(dict.fromkeys(homes))
        self.project = claude_project(env.get('PWD', ''))
        if invocation.resumed_session:
            self.before_ids = {str(row['message']['id']) for row in self._read(invocation.resumed_session)
                               if isinstance(row.get('message'), dict) and row['message'].get('id')}
        return []

    def after(self, invocation: Invocation) -> list[str]:
        session = invocation.session_id or invocation.resumed_session
        if not session or invocation.reported:
            return []
        for row in self._read(session):
            message = row.get('message')
            if (row.get('type') == 'assistant' and isinstance(message, dict)
                    and isinstance(message.get('id'), str)
                    and message.get('id') not in self.before_ids and not ClaudeCode._synthetic(row)):
                ClaudeCode._message_usage(row, invocation)
                invocation.transcript_usage = True
        # Replayed streamed messages from the earlier invocation do not count.
        for identifier in self.before_ids:
            invocation.messages.pop(identifier, None)
            invocation.message_costs.pop(identifier, None)
        return []

    def _read(self, session: str) -> list[dict]:
        if not valid_session_id(session):
            return []
        for home in self.homes:
            try:
                text = safe_io.read_text(home, home / 'projects' / self.project / (session + '.jsonl'))
            except (OSError, UnicodeError):
                continue
            rows = []
            for raw in text.splitlines():
                try:
                    row = json.loads(raw)
                except ValueError:
                    continue
                if isinstance(row, dict):
                    rows.append(row)
            return rows
        return []


class Codex(Backend):
    name = "codex"
    initial_cost = None

    def command(self, settings: AgentSettings, session_id: str | None, package: Path | None) -> list[str]:
        program = PROGRAMS[self.name]
        if session_id:
            argv = [program, "exec", "resume", "--json", "--dangerously-bypass-approvals-and-sandbox"]
        else:
            argv = [program, "exec", "--json", "--dangerously-bypass-approvals-and-sandbox"]
        if settings.model:
            argv += ["-m", settings.model]
        if settings.effort:
            argv += ["-c", f"model_reasoning_effort={settings.effort}"]
        if settings.sandbox:
            # Web search and connectors run on the provider's side, out of the sandbox's reach.
            argv += ["-c", 'web_search="disabled"']
            for feature in CODEX_WEB_FEATURES:
                argv += ["-c", f"features.{feature}=false"]
        if package is not None:
            # Imported here: the checker server module pulls in the inference stack.
            from inveil.checker_server import codex_settings

            for setting in codex_settings(package, socket=settings.checker_socket, role=settings.checker_role,
                                           with_ghost=settings.with_ghost,
                                           **({'stage': settings.checker_stage} if settings.checker_stage else {})):
                argv += ["-c", setting]
        if session_id:
            argv.append(_checked_session(session_id))
        argv.append("-")
        return argv

    def read(self, event: dict[str, Any], invocation: Invocation) -> list[str]:
        kind = event.get("type")
        if kind == "thread.started":
            return invocation.see_session(event.get("thread_id"))
        if kind in ("item.started", "item.completed"):
            return self._item(event.get("item"), kind == "item.completed", invocation)
        if kind == "turn.completed":
            invocation.succeeded = True
            invocation.reported = True
            invocation.num_turns += 1
            usage = event.get("usage")
            if not isinstance(usage, dict):
                return ["[turn completed]"]
            # A running total for the session: the latest report supersedes earlier ones.
            invocation.usage = {}
            add_numbers(invocation.usage, {k: v for k, v in usage.items() if k != "total_tokens"})
            tokens = f"{_as_int(usage.get('input_tokens'))} in, {_as_int(usage.get('output_tokens'))} out"
            return [f"[turn completed: {tokens} tokens]"]
        if kind == "turn.failed":
            error = event.get("error")
            message = error.get("message") if isinstance(error, dict) else error
            text = str(message).strip() if message else "turn failed"
            invocation.errors.append(text)
            return [f"! turn failed: {text}"]
        if kind == "error":
            text = str(event.get("message") or "error").strip()
            invocation.errors.append(text)
            return [f"! {text}"]
        return []

    @staticmethod
    def _item(item: object, completed: bool, invocation: Invocation) -> list[str]:
        if not isinstance(item, dict):
            return []
        kind = item.get("type")
        if kind in _CODEX_PROGRESS_ITEMS:
            invocation.progressed = True
        if kind == "reasoning":
            return []
        if kind in ("agent_message", "error"):
            # The text is only final once the item completes.
            text = item.get("text") if kind == "agent_message" else item.get("message")
            if not completed or not isinstance(text, str) or not text.strip():
                return []
            return [text.rstrip()] if kind == "agent_message" else [f"! {text.strip()}"]
        # Tool-like items: log once, as early as possible.
        item_id = item.get("id")
        if isinstance(item_id, str) and item_id:
            if item_id in invocation.logged_items:
                return []
            invocation.logged_items.add(item_id)
        elif not completed:
            return []
        if kind == "command_execution":
            return [tool_line("shell", item.get("command"))]
        if kind == "mcp_tool_call":
            name = f"{item.get('server') or '?'}.{item.get('tool') or '?'}"
            return [tool_line(name, item.get("arguments"))]
        if kind == "file_change":
            changes = item.get("changes")
            entries = changes if isinstance(changes, list) else []
            paths = [str(change.get("path")) for change in entries if isinstance(change, dict)]
            return [tool_line("edit", ", ".join(paths) or None)]
        if kind == "web_search":
            return [tool_line("web_search", item.get("query"))]
        return []

    def meter(self) -> SessionMeter:
        return CodexSessions()

    def account(self, invocation: Invocation, totals: Totals) -> None:
        totals.total_cost_usd = None
        totals.num_turns += invocation.num_turns
        totals.duration_ms += invocation.wall_ms
        # The session log gives what the session consumed in all, every model
        # call, also those of a run that failed or was killed.  turn.completed
        # comes only at the end of a turn that succeeded, with the running total
        # of the process: the session's in older CLIs, which carry it over on
        # resume, but this process's alone in newer ones.
        if invocation.session_usage is not None:
            figure, source = invocation.session_usage, "rollout"
        elif invocation.usage:
            figure, source = invocation.usage, "turn.completed"
        else:
            figure, source = {}, "none"
        if figure:
            key = invocation.session_id or totals.session_id or ""
            if key:
                # A figure filed before the session id was known belongs to this
                # session too, and the session's total now includes it.
                totals.sessions.pop("", None)
            # A resumed session reports its total again: the new figure replaces
            # the old one rather than adding to it.  Consumption only grows, so
            # a smaller figure is an incomplete one and does not replace a larger.
            earlier = totals.sessions.get(key)
            if earlier is None or token_total(figure) >= token_total(earlier):
                totals.sessions[key] = dict(figure)
        totals.usage = codex_usage(totals.sessions)
        _note(invocation, totals, source)


def codex_usage(sessions: Mapping[str, Mapping[str, int | float]]) -> dict[str, int | float]:
    """The usage-file figures for Codex sessions: their sum, and input plus output as ``total_tokens``."""

    summed: dict[str, int | float] = {}
    for reported in sessions.values():
        add_numbers(summed, reported)
    summed["total_tokens"] = token_total(summed)
    return summed


def token_total(figures: Mapping[str, object]) -> int | float:
    """Input plus output tokens (Codex counts cached input within the input)."""

    total: int | float = 0
    for key in ("input_tokens", "output_tokens"):
        value = figures.get(key)
        if _is_number(value):
            total += value
    return total


class CodexSessions(SessionMeter):
    """Reads Codex's session logs, ``$CODEX_HOME/sessions/**/rollout-*-<session id>.jsonl``.

    Codex appends a ``token_count`` event to the log after every model call,
    with the call's own usage and the provider's quota windows; ``codex exec
    --json`` prints usage only when a turn completes.  Before each invocation
    the logs of the session it continues are read to their end, so that what
    the invocation adds, and the quota it sees, can be told apart.
    """

    def __init__(self) -> None:
        self.homes: tuple[Path, ...] = ()
        self.rollouts: dict[Path, Rollout] = {}
        self.missing: set[str] = set()

    def before(self, invocation: Invocation, argv: Sequence[str], env: Mapping[str, str]) -> list[str]:
        self.homes = codex_homes(argv, env)
        if invocation.resumed_session is not None:
            found = self._read(invocation.resumed_session)
            if found is not None:
                invocation.session_usage_before = found[0]
        return []

    def after(self, invocation: Invocation) -> list[str]:
        session = invocation.session_id or invocation.resumed_session
        if session is None:
            return []
        found = self._read(session)
        if found is None:
            if session in self.missing:
                return []
            self.missing.add(session)
            places = ", ".join(str(home / "sessions") for home in self.homes) or "no Codex home"
            return [f"[usage] no Codex session log for {session} in {places}; counting what the CLI printed"]
        invocation.session_usage, windows, model = found
        merge_windows(invocation.rate_limits, windows)
        if invocation.model is None:
            invocation.model = model
        return []

    def _read(self, session: str) -> tuple[dict[str, int | float], dict[str, dict[str, Any]], str | None] | None:
        """The session's consumption in all, the quota windows logged since the last read, and its model."""

        found = _rollout(self.homes, session)
        if found is None:
            return None
        home, path = found
        rollout = self.rollouts.setdefault(path, Rollout(path, root=home))
        windows = rollout.read()
        return dict(rollout.consumed), windows, rollout.model


class Rollout:
    """One Codex session log, read incrementally.

    Each ``token_count`` event carries ``total_token_usage``, the running total
    of the process that wrote it, and ``last_token_usage``, the model call that
    moved it.  Codex repeats an event unchanged (to report quota alone, or when
    a resumed process restores the total), and newer CLIs restart the running
    total in each process.  So what the session consumed is the sum of
    ``last_token_usage`` over the events whose running total changed.
    """

    def __init__(self, path: Path, root: Path | None = None) -> None:
        self.path = path
        #: The directory the log is read under without following a link
        #: (the agent can write a sandboxed Codex's home).
        self.root = root if root is not None else path.parent
        self.offset = 0
        self.consumed: dict[str, int | float] = {}
        self.model: str | None = None
        self._previous: dict[str, Any] | None = None

    def read(self) -> dict[str, dict[str, Any]]:
        """Take in the complete lines added since the last read; return the quota windows they report."""

        windows: dict[str, dict[str, Any]] = {}
        try:
            data = safe_io.read_bytes(self.root, self.path)[self.offset :]
        except OSError:
            return windows
        end = data.rfind(b"\n")
        if end < 0:
            return windows  # nothing, or a line still being written
        self.offset += end + 1
        for raw in data[:end].split(b"\n"):
            try:
                record = json.loads(raw)
            except ValueError:  # also a line cut short when Codex was killed
                continue
            if isinstance(record, dict):
                self._take(record, windows)
        return windows

    def _take(self, record: dict[str, Any], windows: dict[str, dict[str, Any]]) -> None:
        payload = record.get("payload")
        if not isinstance(payload, dict):
            return
        if record.get("type") == "turn_context":
            model = payload.get("model")
            if isinstance(model, str) and model:
                self.model = model
            return
        if record.get("type") != "event_msg" or payload.get("type") != "token_count":
            return
        info = payload.get("info")
        total = info.get("total_token_usage") if isinstance(info, dict) else None
        if isinstance(info, dict) and isinstance(total, dict) and total != self._previous:
            last = info.get("last_token_usage")
            if isinstance(last, dict):
                call = {key: value for key, value in last.items() if key != "total_tokens"}
            else:
                call = _growth(total, self._previous or {})
            add_numbers(self.consumed, call)
            self._previous = total
        limits = payload.get("rate_limits")
        if isinstance(limits, dict):
            seen = record.get("timestamp")
            limit = limits.get("limit_id")
            prefix = limit if isinstance(limit, str) and limit else "codex"
            for name in _CODEX_WINDOWS:
                window = limits.get(name)
                if isinstance(window, dict):
                    see_window(windows, f"{prefix}.{name}", window, seen if isinstance(seen, str) else "")


def _growth(total: Mapping[str, object], previous: Mapping[str, object]) -> dict[str, int | float]:
    """What a running total added since the previous one, when the event does not say."""

    restarted = token_total(total) < token_total(previous)
    growth: dict[str, int | float] = {}
    for key, value in total.items():
        if key != "total_tokens" and _is_number(value):
            before = previous.get(key)
            growth[key] = value - (before if _is_number(before) and not restarted else 0)
    return growth


def codex_homes(argv: Sequence[str], env: Mapping[str, str]) -> tuple[Path, ...]:
    """Where Codex keeps its sessions when started with ``argv`` and ``env``.

    A ``CODEX_HOME=...`` assignment on the command line itself (the agent
    sandbox starts the CLI through ``env`` with its own home) comes first, then
    the environment's ``CODEX_HOME``, else ``~/.codex``.
    """

    homes = [Path(item.split("=", 1)[1]) for item in argv if item.startswith("CODEX_HOME=")]
    homes.append(_default_codex_home(env))
    return tuple(dict.fromkeys(homes))


def _default_codex_home(env: Mapping[str, str]) -> Path:
    """The user's own Codex home: ``CODEX_HOME``, else ``~/.codex``."""

    return Path(env.get("CODEX_HOME") or Path(env.get("HOME") or Path.home()) / ".codex")


def _rollout(homes: Sequence[Path], session: str) -> tuple[Path, Path] | None:
    """The home and the session log of ``session``, from the first of ``homes`` that has one.

    Only a log by Codex's own name and place counts,
    ``sessions/YYYY/MM/DD/rollout-YYYY-MM-DDThh-mm-ss-<session>.jsonl``, reached
    without a link; Codex appends every process of a session to the log it
    started with, so when several qualify (one planted, say) the oldest is it.
    """

    if not valid_session_id(session):
        return None
    for home in homes:
        found = sorted(_rollouts(home / "sessions", session))
        if found:
            return home, found[0]
    return None


def _rollouts(sessions: Path, session: str) -> list[Path]:
    found: list[Path] = []

    def walk(directory: Path, depth: int) -> None:
        try:
            entries = list(os.scandir(directory))
        except OSError:
            return
        for entry in entries:
            if entry.is_symlink():
                continue
            if depth < len(_ROLLOUT_DIRS):
                if _ROLLOUT_DIRS[depth].fullmatch(entry.name) and entry.is_dir(follow_symlinks=False):
                    walk(Path(entry.path), depth + 1)
                continue
            name = _ROLLOUT_NAME.fullmatch(entry.name)
            if name is not None and name.group("session") == session and entry.is_file(follow_symlinks=False):
                found.append(Path(entry.path))

    if sessions.is_dir() and not sessions.is_symlink():
        walk(sessions, 0)
    return found


def see_window(windows: dict[str, dict[str, Any]], key: str, report: Mapping[str, object], seen_at: str) -> None:
    """Record a quota window's report (its numbers and words, as the CLI gives them) as the latest seen."""

    snapshot: dict[str, Any] = {
        name: value
        for name, value in report.items()
        if isinstance(name, str) and (_is_number(value) or isinstance(value, str))
    }
    if not snapshot:
        return
    snapshot["seen_at"] = seen_at
    entry = windows.get(key)
    if entry is None:
        windows[key] = {"first": snapshot, "last": snapshot}
    else:
        entry["last"] = snapshot


def merge_windows(target: dict[str, dict[str, Any]], later: Mapping[str, Mapping[str, Any]]) -> None:
    """Fold quota windows seen later into ``target``: its first reports stay, the later last ones win."""

    for key, entry in later.items():
        if key in target:
            target[key] = {"first": target[key].get("first"), "last": entry.get("last")}
        else:
            target[key] = {"first": entry.get("first"), "last": entry.get("last")}


def _note(invocation: Invocation, totals: Totals, source: str) -> None:
    """What every backend records about an invocation besides its figures."""

    totals.sources[source] = totals.sources.get(source, 0) + 1
    merge_windows(totals.rate_limits, invocation.rate_limits)
    if totals.model is None and invocation.model is not None:
        totals.model = invocation.model


def _utc_now() -> str:
    """Now, in the form Codex stamps its session logs with."""

    return datetime.now(timezone.utc).isoformat(timespec="milliseconds").replace("+00:00", "Z")


_BACKENDS: dict[str, Backend] = {backend.name: backend for backend in (ClaudeCode(), Codex())}


def _backend(agent: str) -> Backend:
    try:
        return _BACKENDS[agent]
    except KeyError:
        raise ValueError(f"unknown agent {agent!r}") from None


def backend_for(settings: AgentSettings) -> Backend:
    return _backend(settings.agent)


def command_line(settings: AgentSettings, *, session_id: str | None = None, package: Path | None = None) -> list[str]:
    """The argv that starts ``settings.agent``; the prompt itself always goes to stdin."""

    return backend_for(settings).command(settings, session_id, package)


def tool_line(name: str, details: object) -> str:
    """One log line for a tool call: its name and a short description of the input."""

    summary = summarize(details)
    return f">> {name}: {summary}" if summary else f">> {name}"


def summarize(value: object) -> str:
    if value is None:
        return ""
    if isinstance(value, dict):
        for key in _SUMMARY_KEYS:
            candidate = value.get(key)
            if isinstance(candidate, str) and candidate.strip():
                text = candidate
                break
        else:
            text = json.dumps(value, ensure_ascii=False, sort_keys=True, default=str) if value else ""
    elif isinstance(value, str):
        text = value
    elif isinstance(value, list) and all(isinstance(part, str) for part in value):
        text = " ".join(value)
    else:
        text = json.dumps(value, ensure_ascii=False, default=str)
    text = " ".join(text.split())
    if len(text) > SUMMARY_LIMIT:
        text = text[: SUMMARY_LIMIT - 3] + "..."
    return text


def add_numbers(target: dict[str, int | float], source: Mapping[str, object]) -> None:
    """Add every count (finite, not negative) at the top level of ``source`` into ``target``.

    A negative figure is no consumption: one in a file the agent can write
    would only take from what was counted.
    """

    for key, value in source.items():
        if _is_count(value):
            target[key] = target.get(key, 0) + value


def _is_number(value: object) -> TypeGuard[int | float]:
    # json accepts NaN and Infinity; neither is a usable count or price.
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def _is_count(value: object) -> TypeGuard[int | float]:
    """A number that can count tokens, time or money: finite and not negative."""

    return _is_number(value) and value >= 0


def _as_int(value: object) -> int:
    return int(value) if _is_count(value) else 0


def _checked_session(session_id: str) -> str:
    """``session_id`` for a command line; ValueError for one that could be read as an option."""

    if not valid_session_id(session_id):
        raise ValueError(f"refusing a malformed session id {session_id[:80]!r}")
    return session_id
