"""Deciding how one agent invocation ended, and when a usage limit lifts.

The decision only looks at error channels (structured error events, the CLI's
own non-JSON diagnostics, HTTP-like statuses and the exit code), never at what
the model wrote, so an agent that merely discusses "rate limits" in its answer
is not misread.  The same holds for :func:`reset_delay`, which reads the reset
time out of a rate-limit message.  The patterns are module-level so they are
easy to adjust.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Iterator
from datetime import date, datetime, timedelta, timezone, tzinfo
from enum import Enum
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError


class Outcome(Enum):
    SUCCESS = "success"
    RATE_LIMITED = "rate_limited"
    REFUSED = "refused"
    TRANSIENT = "transient"
    FAILED = "failed"


# Quota exhausted or throttled: waiting a few seconds will not help, so never retried.
RATE_LIMIT_TEXT = re.compile(
    r"rate[ _-]?limit|usage[ _-]?limit|(?:session|weekly|daily|hourly|\d+[ -]hour) limit|too many requests"
    r"|insufficient[ _-]quota|exceeded your (?:current )?quota|quota (?:exceeded|exhausted)|out of credits"
    r"|credit balance is too low|\b(?:status|api error)\W{0,3}429\b",
    re.IGNORECASE,
)

# The provider's safety layer blocked a request or a reply.  "refusal" is matched
# as a whole word so that "connection refused" stays a transport problem.
REFUSAL_TEXT = re.compile(
    r"content[ _-]?(?:policy|filter|management)|usage[ _-]?polic(?:y|ies)|safety[ _-]?system|\bflagged\b"
    r"|\brefusal\b|unable to respond to this request|potentially violating",
    re.IGNORECASE,
)

# Infrastructure hiccups that usually go away on their own.
TRANSIENT_TEXT = re.compile(
    r"overloaded|time[ _-]?out|timed out|temporarily unavailable|service unavailable|internal server error"
    r"|bad gateway|connect(?:ion)? (?:reset|refused|closed|error)|stream (?:disconnected|error)|network error"
    r"|socket hang up|econnreset|econnrefused|etimedout|epipe|\b(?:status|api error)\W{0,3}5\d\d\b",
    re.IGNORECASE,
)

RATE_LIMIT_STATUSES = frozenset({429})


def is_transient_status(status: int) -> bool:
    # 529 is Anthropic's "overloaded"; it falls inside the 5xx range anyway.
    return 500 <= status <= 599


def classify(*, succeeded: bool, statuses: Iterable[int], texts: Iterable[str]) -> Outcome:
    """Map the evidence of one invocation to an :class:`Outcome`.

    A success terminal event wins regardless of the exit code; otherwise the
    first matching category in the order rate limit, refusal, transient applies,
    and anything unexplained (including a clean exit that never reported a
    result, or a non-zero exit with no recognisable message) is a plain failure.
    """

    if succeeded:
        return Outcome.SUCCESS
    codes = list(statuses)
    text = "\n".join(texts)
    if any(code in RATE_LIMIT_STATUSES for code in codes) or RATE_LIMIT_TEXT.search(text):
        return Outcome.RATE_LIMITED
    if REFUSAL_TEXT.search(text):
        return Outcome.REFUSED
    if any(is_transient_status(code) for code in codes) or TRANSIENT_TEXT.search(text):
        return Outcome.TRANSIENT
    return Outcome.FAILED


# --------------------------------------------------------------------------
# When a usage limit lifts
# --------------------------------------------------------------------------

_UNIT = r"(?:days?|d|hours?|hrs?|h|milliseconds?|ms|minutes?|mins?|m|seconds?|secs?|s)(?![a-z])"
_AMOUNT = rf"\d+(?:\.\d+)?\s*{_UNIT}"

#: One "<number><unit>" part of a duration such as "3 days 2 hours", "2h 14m" or "6m0s".
DURATION_PART = re.compile(rf"(?P<amount>\d+(?:\.\d+)?)\s*(?P<unit>{_UNIT})", re.IGNORECASE)

#: A relative wait: "try again in 3 days 2 hours 5 minutes", "try again in 2h 14m", "try again in 30s",
#: "retry after 120 seconds", "resets in 4 hours".
RETRY_IN_TEXT = re.compile(
    rf"\b(?:try again|retry|resets?)\s+(?:in|after)\s+(?P<duration>{_AMOUNT}(?:\s*(?:,|and)?\s*{_AMOUNT})*)",
    re.IGNORECASE,
)

#: A bare number of seconds: "Retry-After: 30", "retry_after": 30, Codex's "resets_in_seconds": 3600.
RETRY_AFTER_SECONDS = re.compile(
    r"\b(?:retry[-_ ]after|resets?_in_seconds)\b[\"']?\s*[:=]?\s*[\"']?(?P<seconds>\d+(?:\.\d+)?)(?!\.?\d|\s*[a-z])",
    re.IGNORECASE,
)

#: A Unix timestamp: Claude Code's older "Claude AI usage limit reached|1760000000", or "resets_at": 1760000000.
RESET_EPOCH = re.compile(
    r"(?:limit reached\s*\||\bresets?_at\b[\"']?\s*[:=]\s*[\"']?)(?P<epoch>\d{10}(?:\d{3})?)\b", re.IGNORECASE
)

#: A wall-clock moment, optionally dated and zoned: Claude Code's "resets 1am (Asia/Singapore)", "resets 3:30pm",
#: "resets Oct 21, 9am (Asia/Singapore)", "resets Oct 21 at 9am"; Codex's "try again at 8:32 PM" (also with a
#: date such as "Oct 21st, 2026 8:32 PM").  An hour without minutes or am/pm is ignored as ambiguous.
RESET_AT_TEXT = re.compile(
    r"\b(?:resets?|try again at|retry at)\s+(?:at\s+|on\s+)?"
    r"(?:(?P<month>jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s+(?P<day>\d{1,2})(?:st|nd|rd|th)?"
    r"(?:,?\s+(?P<year>\d{4}))?\s*,?\s*(?:at\s+)?)?"
    r"(?P<hour>\d{1,2})(?::(?P<minute>\d{2}))?\s*(?P<meridiem>[ap]\.?\s?m\b\.?)?"
    r"(?:\s*\((?P<zone>[^()]+)\))?",
    re.IGNORECASE,
)

_MONTHS = ("jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec")

#: An undated reset time that passed less than this long ago is taken to be due now (a late reset, clock skew
#: or a stale message) rather than the same time tomorrow.
RESET_GRACE = timedelta(hours=1)


def reset_delay(texts: Iterable[str], now: datetime) -> float | None:
    """Seconds from ``now`` until the usage limit described in ``texts`` lifts; None if they give no hint.

    ``texts`` is the error evidence of a rate-limited invocation.  Relative waits
    ("try again in 2h 14m", "Retry-After: 30") count from ``now``.  A wall-clock
    time ("resets 1am (Asia/Singapore)", "try again at 8:32 PM") is read in the
    named zone, or in ``now``'s zone when none or an unknown one is given; without
    a date it is the next occurrence of that time, except that one passed within
    :data:`RESET_GRACE` counts as due now; with a date but no year it is this
    year's, or next year's once more than a day past.  A moment already past
    gives 0.  When several hints appear the longest wait wins, since every limit
    named must have lifted before the agent can go on.
    """

    if now.tzinfo is None:
        now = now.astimezone()
    delays = [delay for text in texts for delay in _hinted_delays(text, now)]
    return max(delays) if delays else None


def _hinted_delays(text: str, now: datetime) -> Iterator[float]:
    for match in RETRY_IN_TEXT.finditer(text):
        parts = DURATION_PART.finditer(match["duration"])
        yield sum(float(part["amount"]) * _unit_seconds(part["unit"]) for part in parts)
    for match in RETRY_AFTER_SECONDS.finditer(text):
        yield float(match["seconds"])
    for match in RESET_EPOCH.finditer(text):
        digits = match["epoch"]
        epoch = int(digits) / (1000 if len(digits) > 10 else 1)
        yield max(0.0, epoch - now.timestamp())
    for match in RESET_AT_TEXT.finditer(text):
        delay = _moment_delay(match, now)
        if delay is not None:
            yield delay


def _unit_seconds(unit: str) -> float:
    unit = unit.lower()
    if unit == "ms" or unit.startswith("milli"):
        return 0.001
    return {"d": 86400.0, "h": 3600.0, "m": 60.0, "s": 1.0}[unit[0]]


def _zone(name: str | None, now: datetime) -> tzinfo:
    fallback = now.tzinfo or timezone.utc
    if not name or not name.strip():
        return fallback
    try:
        return ZoneInfo(name.strip())
    except (ZoneInfoNotFoundError, ValueError, OSError):
        return fallback


def _moment_delay(match: re.Match[str], now: datetime) -> float | None:
    hour, minute, meridiem = int(match["hour"]), int(match["minute"] or 0), match["meridiem"]
    if meridiem is None and match["minute"] is None:
        return None
    if meridiem is not None:
        if not 1 <= hour <= 12:
            return None
        hour = hour % 12 + (12 if meridiem.lower().startswith("p") else 0)
    if hour > 23 or minute > 59:
        return None
    zone = _zone(match["zone"], now)
    local_now = now.astimezone(zone)
    try:
        if match["month"] is None:
            moment = _at(local_now.date(), hour, minute, zone)
            if moment < local_now - RESET_GRACE:
                moment = _at(local_now.date() + timedelta(days=1), hour, minute, zone)
        else:
            month = _MONTHS.index(match["month"][:3].lower()) + 1
            year = int(match["year"]) if match["year"] else local_now.year
            moment = _at(date(year, month, int(match["day"])), hour, minute, zone)
            if match["year"] is None and moment < local_now - timedelta(days=1):
                moment = _at(date(year + 1, month, int(match["day"])), hour, minute, zone)
    except ValueError:  # no such date, e.g. "Feb 30"
        return None
    # Subtract in UTC: aware datetimes sharing a tzinfo would otherwise ignore DST changes.
    return max(0.0, (moment.astimezone(timezone.utc) - now.astimezone(timezone.utc)).total_seconds())


def _at(day: date, hour: int, minute: int, zone: tzinfo) -> datetime:
    return datetime(day.year, day.month, day.day, hour, minute, tzinfo=zone)
