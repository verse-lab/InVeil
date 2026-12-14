"""A soft ceiling on the subscription's five-hour usage window.

A run may be told not to push the provider's five-hour window beyond a share
(``--usage-ceiling``), optionally only between certain hours of the day in a
given time zone (``--usage-ceiling-hours``, ``--usage-ceiling-tz``), so that
an account shared with people keeps room for them during their working day.
When the CLI reports a utilization at or above the ceiling inside those hours,
the turn stops its CLI and waits as it does for a real usage limit
(`inveil.agents.turn`): with the run's clock paused, until the window resets
or the hours end, whichever comes first; then the session continues.
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone, tzinfo
from typing import Any
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

#: The quota window the ceiling applies to, as Claude Code's rate-limit events name it.
WINDOW = "five_hour"

_HOURS = re.compile(r"(\d{1,2})-(\d{1,2})")


@dataclass(frozen=True)
class UsageCeiling:
    """Stop at ``percent`` of the five-hour window; only from hour ``start`` to hour ``end`` (local to
    ``zone``) when both are given, the window wrapping past midnight when ``start > end``."""

    percent: float
    start: int | None = None
    end: int | None = None
    zone: str = "UTC"

    def __post_init__(self) -> None:
        if not 0 < self.percent <= 100:
            raise ValueError(f"usage ceiling must be in (0, 100], got {self.percent:g}")
        if (self.start is None) != (self.end is None):
            raise ValueError("usage ceiling hours need both a start and an end")
        if self.start is not None and self.end is not None:
            if not (0 <= self.start <= 23 and 0 <= self.end <= 24) or self.start == self.end:
                raise ValueError(f"usage ceiling hours {self.start}-{self.end}: want H-H with 0 <= H <= 24, H != H")
        self.tz()  # an unknown zone fails here, when the options are read

    def tz(self) -> tzinfo:
        if self.zone.upper() == "UTC":
            return timezone.utc
        try:
            return ZoneInfo(self.zone)
        except (ZoneInfoNotFoundError, ValueError) as error:
            raise ValueError(f"unknown time zone {self.zone!r}") from error

    def describe(self) -> str:
        hours = "" if self.start is None else f" from {self.start:02d}:00 to {self.end:02d}:00 {self.zone}"
        return f"{self.percent:g}% of the {WINDOW} window{hours}"

    def active(self, now: datetime) -> bool:
        """Whether the ceiling applies at ``now`` (an aware datetime)."""

        if self.start is None or self.end is None:
            return True
        local = now.astimezone(self.tz())
        hour = local.hour + local.minute / 60 + local.second / 3600
        if self.start < self.end:
            return self.start <= hour < self.end
        return hour >= self.start or hour < self.end

    def until_inactive(self, now: datetime) -> float | None:
        """Seconds from ``now`` until the hours end (None: the ceiling always applies)."""

        if self.start is None or self.end is None:
            return None
        local = now.astimezone(self.tz())
        end = local.replace(hour=0, minute=0, second=0, microsecond=0) + timedelta(hours=self.end)
        while end <= local:
            end += timedelta(days=1)
        # Through UTC, so a daylight-saving change on the way is counted right.
        return (end.astimezone(timezone.utc) - now.astimezone(timezone.utc)).total_seconds()


def parse_hours(text: str) -> tuple[int, int]:
    """``"8-22"`` -> (8, 22)."""

    match = _HOURS.fullmatch(text.strip())
    if match is None:
        raise ValueError(f"usage ceiling hours {text!r}: want START-END in whole hours, e.g. 8-22")
    return int(match.group(1)), int(match.group(2))


def latest_report(windows: Mapping[str, Mapping[str, Any]]) -> Mapping[str, Any] | None:
    """The last report of the five-hour window among quota windows kept as `backends.see_window` keeps them."""

    entry = windows.get(WINDOW)
    last = entry.get("last") if isinstance(entry, Mapping) else None
    return last if isinstance(last, Mapping) else None


def over(ceiling: UsageCeiling, report: Mapping[str, Any] | None, now: datetime) -> bool:
    """Whether ``report`` (a five-hour window report) is at or above the ceiling while it applies, and its
    window has not reset since (a report whose ``resetsAt`` has passed says nothing about now)."""

    if report is None or not ceiling.active(now):
        return False
    utilization = report.get("utilization")
    if not isinstance(utilization, (int, float)) or isinstance(utilization, bool):
        return False
    reset = report.get("resetsAt")
    if isinstance(reset, (int, float)) and not isinstance(reset, bool) and reset <= now.timestamp():
        return False
    return utilization * 100 >= ceiling.percent


def wait_seconds(ceiling: UsageCeiling, report: Mapping[str, Any] | None, now: datetime,
                 poll: float) -> tuple[float, str]:
    """How long to wait once over the ceiling, and why: until the window resets or the hours end,
    whichever comes first; ``poll`` when the report names no reset time and the hours do not end."""

    reset = report.get("resetsAt") if report is not None else None
    choices: list[tuple[float, str]] = []
    if isinstance(reset, (int, float)) and not isinstance(reset, bool) and reset > now.timestamp():
        choices.append((reset - now.timestamp(), "the five-hour window resets"))
    end = ceiling.until_inactive(now)
    if end is not None:
        choices.append((end, "the ceiling's hours end"))
    if not choices:
        return poll, "no reset time stated, will check again"
    return min(choices)
