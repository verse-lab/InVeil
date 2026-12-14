"""Inference subagent instructions and the access they need."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Subagent:
    description: str
    prompt: str
    checker_tools: tuple[str, ...]
    model: str
    file_tools: tuple[str, ...] = ("Read", "Grep", "Glob")
    effort: str | None = None
