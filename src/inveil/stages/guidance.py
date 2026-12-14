"""The operator's notes for a target: guidance.md and guidance.<stage>.md."""

from __future__ import annotations

import os
import re
import threading
from pathlib import Path

from .. import safe_io
from ..workspace import OPERATOR_DIR, Workspace

#: Optional per-target notes appended to every stage prompt, read from the
#: target's operator directory (`Workspace.operator_dir`) only.
GUIDANCE_FILE = "guidance.md"


#: The names guidance had, and has, in any stage: `GUIDANCE_FILE` and
#: `stage_guidance_file`'s.
_GUIDANCE_NAME = re.compile(r"guidance(\.[A-Za-z0-9_-]+)?\.md")


#: Legacy guidance files already warned about in this process.
_warned_legacy: set[Path] = set()


_warned_lock = threading.Lock()


def stage_guidance_file(command: str) -> str:
    """The notes appended to one stage's prompt only: ``guidance.<command>.md``,
    named by the stage command (``guidance.abstract.md`` also covers ``revise``)."""

    return f"guidance.{command}.md"


def _warn_once(path: Path, message: str) -> None:
    with _warned_lock:
        if path in _warned_legacy:
            return
        _warned_legacy.add(path)
    print(f"WARNING: {message}", flush=True)


def _warn_legacy_guidance(ws: Workspace, name: str) -> None:
    """Warn, once per file and process, about guidance where it used to be read
    from: the target's directory and its ``.inveil/``, which the agent can
    write. Such a file is ignored, not moved."""

    operator = ws.operator_dir(name)
    # A child target's own operator directory is not read either: the outer
    # target's agents can write there (`Workspace.operator_dir`).
    nested = (ws.work_dir(name) / OPERATOR_DIR,) if ws.level else ()
    for directory in dict.fromkeys((ws.target_root(name), ws.work_dir(name), *nested)):
        try:
            entries = sorted(os.listdir(directory))
        except OSError:
            continue
        for entry in entries:
            if _GUIDANCE_NAME.fullmatch(entry):
                _warn_once(directory / entry,
                           f"ignoring {directory / entry}: operator guidance is read only from {operator / entry} "
                           "now, since the agent can write where this file is. If you wrote it, move it there.")


def read_guidance(ws: Workspace, name: str, file: str) -> str | None:
    """The operator's note ``file`` for ``name`` (`Workspace.operator_dir`), or
    None. It is reached from the target's own root without following a
    symlink: a linked operator directory or note is refused with a warning."""

    path = ws.operator_dir(name) / file
    try:
        return safe_io.read_bytes(ws.base_root(name), path).decode("utf-8", errors="replace")
    except FileNotFoundError:
        return None
    except OSError as error:  # a symlink on the way (UnsafePath), a directory, ...
        _warn_once(path, f"ignoring guidance {path}: {error}")
        return None
