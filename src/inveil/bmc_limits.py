"""Solver limits retained across runs, in the checker's module cache, which no agent turn can write."""
from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path

from . import module_cache, safe_io
from .lean import ensure_private_dir


def _folder(root: Path, package: Path, inputs: str) -> Path:
    key = hashlib.sha256(json.dumps([str(package.resolve()), inputs]).encode()).hexdigest()
    path = module_cache.directory(root) / 'bmc-limits' / key
    for directory in (path.parent, path):
        if not ensure_private_dir(directory):
            raise ValueError(f'unsafe BMC limit cache directory {directory}')
    return path


def load(root: Path, package: Path, inputs: str) -> dict | None:
    folder = _folder(root, package, inputs)
    try:
        value = json.loads(safe_io.read_text(folder, folder / 'unknown.json'))
        if (value['inputs'] != inputs or value['package'] != str(package.resolve()) or type(value['depth']) is not int
                or value['result'].get('result') != 'unknown'):
            return None
        return value
    except (OSError, ValueError, KeyError, TypeError):
        return None


def remember(root: Path, package: Path, inputs: str, depth: int,
             result: dict, run_id: str) -> None:
    folder = _folder(root, package, inputs)
    with module_cache.build_lock(folder, time.monotonic() + 10):
        previous = load(root, package, inputs)
        if previous is not None and previous['depth'] <= depth:
            return
        value = {'inputs': inputs, 'package': str(package.resolve()),
                 'depth': depth, 'result': result, 'run_id': run_id}
        safe_io.write_text(folder, folder / 'unknown.json', json.dumps(value, sort_keys=True))
