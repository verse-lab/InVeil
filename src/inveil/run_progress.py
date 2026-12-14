"""Small, atomic driver checkpoints; native agent sessions remain on disk.

The checkpoint that counts is the driver's own, in the state directory no
agent turn can write (`inveil.state`); the copy beside the target is for
people to read, and nothing is loaded from it."""
from __future__ import annotations

import hashlib
import json
import shlex
import sys
import time
from pathlib import Path
from typing import Any

from . import safe_io
from .agents.backends import valid_session_id
from .state import private_directory, state_dir


def checkpoint_directory() -> Path:
    """Driver-owned checkpoints, out of every agent's reach."""
    return private_directory(state_dir() / 'run-progress')


class RunProgress:
    def __init__(self, root: Path, path: Path, *, stage: str, target: str, resume: str) -> None:
        self.root, self.path = root, path
        self.value: dict[str, Any] = {'schema': 2, 'stage': stage, 'target': target, 'resume_command': resume}
        self.session: Path | None = None
        # Resolve the trusted root's /tmp or /var aliases, without resolving
        # anything inside the agent-writable tree (safe_io rejects its links).
        self.location = str(root.resolve() / path.absolute().relative_to(root.absolute()))
        self._warned = False

    def _ignored(self, reason: str) -> dict:
        if not self._warned:
            print(f'inveil: ignored checkpoint {self.path}: {reason}; using the ordinary handoff path',
                  file=sys.stderr, flush=True)
            self._warned = True
        return {}

    def _anchor(self) -> tuple[Path, Path]:
        directory = checkpoint_directory()
        return directory, directory / (hashlib.sha256(self.location.encode()).hexdigest() + '.json')

    def load(self) -> dict:
        """The driver's own checkpoint of this stage and target, unless it completed."""
        try:
            directory, path = self._anchor()
            value = json.loads(safe_io.read_text(directory, path))
        except FileNotFoundError:
            try:
                shown = json.loads(safe_io.read_text(self.root, self.path))
            except (OSError, ValueError):
                return {}
            # A position the copy shows that the driver does not keep: ended, or never saved by it.
            if isinstance(shown, dict) and shown.get('state') not in (None, 'completed'):
                return self._ignored('driver-owned checkpoint anchor unavailable')
            return {}
        except (OSError, ValueError):
            return self._ignored('driver-owned checkpoint anchor unavailable')
        if (not isinstance(value, dict) or value.get('schema') != 2
                or value.get('stage') != self.value['stage'] or value.get('target') != self.value['target']):
            return self._ignored('checkpoint metadata does not match this stage or target')
        if value.get('state') == 'completed':
            return {}
        # Commands are presentation, never instructions loaded from disk.
        # Older checkpoints recorded VC flags only in the driver's generated command.
        if 'goal_framing_off' not in value or 'smt_premise_selection_off' not in value:
            flags = shlex.split(value.get('resume_command', ''))
            for field in ('goal_framing_off', 'smt_premise_selection_off'):
                value.setdefault(field, '--' + field.replace('_', '-') in flags)
        value['resume_command'] = self.value['resume_command']
        return value

    def save(self, **fields: Any) -> None:
        self.value.update(fields, updated_at=time.time())
        if self.session is not None:
            try:
                session = json.loads(safe_io.read_text(self.root, self.session))
            except (OSError, ValueError):
                session = {}
            if not isinstance(session, dict):
                session = {}
            self.value['session_id'] = session.get('session_id') if valid_session_id(session.get('session_id')) else None
        # The driver's own copy first, before publishing this position or
        # starting the next agent: a failed write must not leave an old one
        # in force while new work proceeds.
        directory, path = self._anchor()
        if self.value.get('state') == 'completed':
            # A completed stage leaves no position to resume.
            safe_io.unlink(directory, path)
        else:
            safe_io.write_text(directory, path, json.dumps(self.value) + '\n', mode=0o600)
        safe_io.write_json(self.root, self.path, self.value)

    def review(self, state: dict) -> None:
        self.save(phase='review', review=state, review_round=state['round'], role=state['phase'], state='running')

    def interrupt(self, error: BaseException | None = None) -> None:
        try:
            self.save(state='interrupted', status=130, interruption=str(error) if error is not None else 'stop requested')
        except OSError as failure:
            # Preserve the original stop and let the caller print its resume
            # command even if storage becomes unavailable during cleanup.
            print(f'inveil: could not save interrupted checkpoint {self.path}: {failure}',
                  file=sys.stderr, flush=True)

    def fail(self, error: BaseException) -> None:
        try:
            self.save(state='failed', error=str(error))
        except OSError as failure:
            # The stage's own error is what the caller must see, not this one.
            print(f'inveil: could not save failed checkpoint {self.path}: {failure}',
                  file=sys.stderr, flush=True)
