"""The usage file, ``<stage>.usage.json``: what the agent turns of one stage consumed.

Every run of the turn runner on a stage's files adds one record to ``turns``:
a fresh turn, or a resume or follow-up that continues an earlier conversation
(``how``).  A record holds only that run's own share: its invocations, time and
tokens, its cost when the CLI prices it, where the token figures came from, and
the provider's quota windows as first and last seen during the run.  A later
fresh turn adds a record and never erases an earlier one.

The top level sums every record, so readers that only want totals need not
look further; ``agent`` and ``session_id`` there are the latest record's, and
``total_cost_usd`` is null as soon as one record has no price (Codex reports
none).
"""

from __future__ import annotations

import json
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from inveil import safe_io
from inveil.agents.backends import (
    Totals,
    _is_count,
    _is_number,
    add_numbers,
    codex_usage,
    valid_session_id,
)

Record = dict[str, Any]


def load(path: Path, root: Path | None = None) -> list[Record]:
    """The records of an existing usage file, oldest first; none if it is missing or unreadable.

    A file without a ``turns`` list (an error stub, say) holds none.  The file
    lies where the agent can write: it is read under ``root`` (by default its
    own directory) without following a link, and a figure in it that is
    negative or not finite counts for nothing.
    """

    try:
        value = json.loads(safe_io.read_text(root if root is not None else path.parent, path))
    except (OSError, UnicodeDecodeError, ValueError):
        return []
    if not isinstance(value, dict):
        return []
    turns = value.get("turns")
    if not isinstance(turns, list):
        return []
    return [_checked(turn) for turn in turns if isinstance(turn, dict)]


def _checked(record: Mapping[str, Any]) -> Record:
    """A record as read, less session ids that are not plain (see `valid_session_id`)."""

    checked = dict(record)
    if checked.get("session_id") is not None and not valid_session_id(checked["session_id"]):
        checked["session_id"] = None
    sessions = checked.get("sessions")
    if isinstance(sessions, dict):
        checked["sessions"] = {key: figure for key, figure in sessions.items() if valid_session_id(key)}
    return checked


def carried(records: Sequence[Record], agent: str, session_id: str) -> Totals:
    """The totals a run that continues ``session_id`` starts from.

    Some figures a CLI restates for the whole conversation: Codex's consumption
    of the session, Claude Code's running cost.  The totals hold what earlier
    records already counted of them, so that the restated figure replaces that
    instead of being counted twice, and the run's record keeps only the rest.
    """

    totals = Totals.empty(agent)
    totals.session_id = session_id
    mine = [record for record in records if record.get("agent") == agent]
    if agent == "codex":
        counted: dict[str, int | float] = {}
        for record in mine:
            sessions = record.get("sessions")
            figure = sessions.get(session_id) if isinstance(sessions, dict) else None
            if isinstance(figure, dict):
                add_numbers(counted, figure)
        if counted:
            totals.sessions[session_id] = counted
        totals.usage = codex_usage(totals.sessions)
        return totals
    pending_estimates = 0.
    for record in reversed(mine):
        if record.get("session_id") != session_id:
            continue
        cost = record.get('conversation_cost_usd')
        if record.get('cost_accounting_version') == 2:
            estimate = record.get('estimated_cost_usd')
            totals.conversation_cost_usd = float(cost) if _is_count(cost) else 0.
            totals.estimated_cost_usd = (float(estimate) if _is_count(estimate) else 0.) + pending_estimates
            pending = record.get('pending_estimated_cost_usd')
            # Earlier version-2 records did not distinguish historical from
            # pending estimates; an ambiguity flag means a report followed them.
            totals.pending_estimated_cost_usd = (
                float(pending) if _is_count(pending) else
                (0. if record.get('cost_ambiguous') else totals.estimated_cost_usd - pending_estimates)
            ) + pending_estimates
        elif record.get('cost_estimated'):
            # Old records mixed estimates into conversation_cost_usd. Find the
            # last actual CLI report rather than trusting that combined figure.
            estimate = record.get('total_cost_usd')
            pending_estimates += float(estimate) if _is_count(estimate) else 0.
            continue
        else:
            totals.conversation_cost_usd = float(cost) if _is_count(cost) else 0.
            totals.estimated_cost_usd = pending_estimates
            totals.pending_estimated_cost_usd = pending_estimates
        break
    else:
        totals.estimated_cost_usd = pending_estimates
        totals.pending_estimated_cost_usd = pending_estimates
    if totals.total_cost_usd is not None:
        totals.total_cost_usd = totals.conversation_cost_usd + totals.estimated_cost_usd
    return totals


def share(totals: Totals, baseline: Totals) -> Record:
    """The figures of a record: what ``totals`` added to the ``baseline`` the run started from."""

    record: Record = {
        "invocations": totals.invocations - baseline.invocations,
        "total_cost_usd": (
            None if totals.total_cost_usd is None else totals.total_cost_usd - (baseline.total_cost_usd or 0.0)
        ),
    }
    if totals.unpriced:
        record['total_cost_usd'] = None
    if totals.cost_estimated:
        record['cost_estimated'] = True
        record['cost_basis'] = 'standard API message tokens; pricing snapshot 2026-10-26'
    if totals.cost_ambiguous:
        record['cost_ambiguous'] = True
        record['cost_ambiguity'] = 'CLI running total may already include interrupted estimates; overlap is unknown'
    if totals.total_cost_usd is not None:
        record["conversation_cost_usd"] = totals.conversation_cost_usd
        record['estimated_cost_usd'] = totals.estimated_cost_usd
        record['pending_estimated_cost_usd'] = totals.pending_estimated_cost_usd
        record['cost_accounting_version'] = 2
    record["num_turns"] = totals.num_turns - baseline.num_turns
    record["duration_ms"] = totals.duration_ms - baseline.duration_ms
    record["usage"] = minus(totals.usage, baseline.usage)
    sessions = {}
    for key, figure in totals.sessions.items():
        added = minus(figure, baseline.sessions.get(key, {}))
        if any(added.values()):
            sessions[key] = added
    if sessions:
        record["sessions"] = sessions
    if totals.sources:
        record["usage_sources"] = dict(totals.sources)
    if totals.rate_limits:
        record["rate_limits"] = {key: dict(value) for key, value in totals.rate_limits.items()}
    return record


def compose(records: Sequence[Record]) -> Record:
    """The usage file: totals over ``records`` at the top level, and the records themselves."""

    latest = records[-1] if records else {}
    costs = [record.get("total_cost_usd") for record in records]
    usage: dict[str, int | float] = {}
    sessions: dict[str, dict[str, int | float]] = {}
    for record in records:
        if isinstance(record.get("usage"), dict):
            add_numbers(usage, record["usage"])
        if isinstance(record.get("sessions"), dict):
            for key, figure in record["sessions"].items():
                if isinstance(figure, dict):
                    add_numbers(sessions.setdefault(key, {}), figure)
    value: Record = {
        "agent": latest.get("agent"),
        "session_id": latest.get("session_id"),
        "invocations": _sum(records, "invocations"),
        "total_cost_usd": sum(costs) if all(_is_count(cost) for cost in costs) else None,
        "num_turns": _sum(records, "num_turns"),
        "duration_ms": _sum(records, "duration_ms"),
        "usage": usage,
    }
    if any(record.get('cost_estimated') for record in records):
        value['cost_estimated'] = True
    if any(record.get('cost_ambiguous') for record in records):
        value['cost_ambiguous'] = True
        value['cost_ambiguity'] = 'CLI running total may already include interrupted estimates; overlap is unknown'
    if sessions:
        value["sessions"] = sessions
    value["turns"] = list(records)
    return value


def continued_invocations(records: Sequence[Record]) -> int:
    """How many invocations the conversation of the latest records has had: those since the last fresh turn."""

    start = 0
    for index, record in enumerate(records):
        if record.get("how") == "fresh":
            start = index
    return _sum(records[start:], "invocations")


def _sum(records: Sequence[Record], key: str) -> int:
    total = 0
    for record in records:
        value = record.get(key)
        if _is_count(value):
            total += int(value)
    return total


def minus(figures: Mapping[str, int | float], earlier: Mapping[str, int | float]) -> dict[str, int | float]:
    """``figures`` less ``earlier``, number by number."""

    result: dict[str, int | float] = {}
    for key, value in figures.items():
        if _is_number(value):
            before = earlier.get(key)
            result[key] = value - before if _is_number(before) else value
    return result
