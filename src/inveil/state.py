"""Where the checker service keeps what the pipeline trusts: outside every
agent's target directory, in a state directory no agent turn can write or
read (the sandbox's ``allowWrite`` is the turn's target alone, and its
``denyRead`` holds this directory, `inveil.agents.sandbox.wrap`).

Provenance comes from that location, not from cryptography: a record in a
package's evidence store was written by a checker service, outside every
sandbox. ``$INVEIL_STATE_DIR``, else ``$XDG_STATE_HOME/inveil``, else
``~/.local/state/inveil``.
"""

from __future__ import annotations

import hashlib
import os
from collections.abc import Mapping
from pathlib import Path

from .lean import ensure_private_dir

STATE_ENV = "INVEIL_STATE_DIR"
#: The file in an evidence store naming the package it belongs to.
PACKAGE_FILE = "package"


def state_dir(env: Mapping[str, str] | None = None) -> Path:
    """The state directory, absolute; not created."""

    env = os.environ if env is None else env
    given = env.get(STATE_ENV)
    if given:
        return Path(given).expanduser().absolute()
    xdg = env.get("XDG_STATE_HOME")
    home = Path(env["HOME"]) if env.get("HOME") else Path.home()
    return (Path(xdg).expanduser() if xdg else home / ".local" / "state").absolute() / "inveil"


def package_key(package: Path) -> str:
    """A package's name in the state directory: its resolved path, hashed."""

    return hashlib.sha256(str(Path(package).resolve()).encode()).hexdigest()[:32]


def private_directory(path: Path) -> Path:
    """``path`` and its parents below the state directory, created mode 0700;
    refused when one of them is a symlink or another user's."""

    root = state_dir()
    for directory in (root, *reversed([p for p in path.parents if p.is_relative_to(root) and p != root]), path):
        if not ensure_private_dir(directory, strict=True):
            raise OSError(f"refusing state directory {directory}: it must be a private directory, not a symlink")
    return path


def evidence_path(package: Path, *, protected: bool = True) -> Path:
    """Where a package's evidence store is (not created): the protected one,
    or the one runs without the sandbox write (``protected=False``), apart."""

    return state_dir() / ("evidence" if protected else "evidence-unprotected") / package_key(package)


def evidence_dir(package: Path, *, protected: bool = True) -> Path:
    """A package's evidence store (`inveil.ledger`): its ledger and the
    results of its recorded runs, created on first use."""

    directory = private_directory(evidence_path(package, protected=protected))
    named = directory / PACKAGE_FILE
    if not named.exists():
        named.write_text(str(Path(package).resolve()) + "\n", encoding="utf-8")
    return directory


def outcome_path(package: Path) -> Path:
    """Where a target's finished run states its outcome (`RUN_OUTCOME`, from
    `cli._write_outcome`): in the state directory, by the target's package, out
    of every agent's reach; not created."""

    from .workspace import RUN_OUTCOME

    return state_dir() / "outcomes" / package_key(package) / RUN_OUTCOME
