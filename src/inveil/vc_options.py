"""Run-scoped options for invariant verification conditions and their checker subprocesses."""

from __future__ import annotations

import os
from collections.abc import Iterator
from contextlib import contextmanager

SELECTION_OFF_ENV = "INVEIL_SMT_PREMISE_SELECTION_OFF"
FRAMING_OFF_ENV = "INVEIL_GOAL_FRAMING_OFF"


def selection_off() -> bool:
    return os.environ.get(SELECTION_OFF_ENV) == "1"


def framing_off() -> bool:
    return os.environ.get(FRAMING_OFF_ENV) == "1"


@contextmanager
def vc_mode(*, selection_off: bool = False, framing_off: bool = False) -> Iterator[None]:
    settings = {SELECTION_OFF_ENV: selection_off, FRAMING_OFF_ENV: framing_off}
    previous = {key: os.environ.get(key) for key in settings}
    try:
        for key, off in settings.items():
            os.environ[key] = "1" if off else "0"
        yield
    finally:
        for key, value in previous.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value
