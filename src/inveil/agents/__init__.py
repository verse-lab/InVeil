"""Driving coding-agent CLIs (Claude Code, Codex) through one stage turn at a time.

:func:`run_turn` launches the agent on a prompt, streams its JSONL output into
a readable log, keeps the native session id so the conversation can be
continued, accumulates token and cost accounting, and continues the
conversation by itself after transient provider or network errors,
content-filter blocks, CLI deaths after progress, and usage limits (once they
have reset).  :func:`stoppable` and :func:`stop_all` make sure no agent process
outlives the run that started it.
"""

from inveil.agents.backends import AGENTS, AgentSettings, command_line
from inveil.agents.turn import (
    FAILED,
    INTERRUPTED,
    OUT_OF_TIME,
    RATE_LIMITED,
    TurnFiles,
    end_turns,
    resume_turns,
    run_turn,
    stop_all,
    stop_requested,
    stoppable,
)

__all__ = [
    "AGENTS",
    "FAILED",
    "INTERRUPTED",
    "OUT_OF_TIME",
    "RATE_LIMITED",
    "AgentSettings",
    "TurnFiles",
    "command_line",
    "end_turns",
    "resume_turns",
    "run_turn",
    "stop_all",
    "stop_requested",
    "stoppable",
]
