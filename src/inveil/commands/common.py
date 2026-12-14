"""What the command handlers share: writing a result, the shell-duplicate warning, a validation's exit code."""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Callable
from pathlib import Path

from ..inference import (
    InferenceManifest,
)
from ..proof_workspace import WORKSPACE_DIR
from ..validation import ValidationResult


def _emit(rendered: str, output: Path | None) -> None:
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(rendered, encoding="utf-8")
    sys.stdout.write(rendered)


def _warn_shell_duplicate(manifest: InferenceManifest, what: str, recorded: Callable[[dict], bool]) -> None:
    """In an agent's shell, warn on stderr that this run duplicates ``what``, a
    check the package declares: it leaves no record and cannot satisfy a gate.
    An agent's shell is told by its scratch build directory (`SCRATCH_BUILD_ENV`),
    which the checker service never passes to the runs it records. A recorded
    run of it now running (``recorded`` picks it from the jobs) is named. It
    never refuses: from a shell is how a check runs when the service is down."""

    from ..simulation import SCRATCH_BUILD_ENV

    if not os.environ.get(SCRATCH_BUILD_ENV):
        return
    message = (f"warning: {what} is declared in inference.json; this shell run leaves no record and cannot "
               "satisfy a gate. Run it through the veil_checker `check` tool unless the checker is unavailable.")
    for path in sorted((manifest.root / WORKSPACE_DIR / "jobs").glob("*/job.json")):
        try:
            state = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if isinstance(state, dict) and state.get("state") == "running" and recorded(state):
            message += f" A recorded run of it is running now (job {state.get('job_id')}): wait on it instead."
            break
    print(message, file=sys.stderr)


def _validation_exit(result: ValidationResult, *, violated: str, partial: str | None) -> int:
    """Exit code of a validation: 0 only for a clean, live and (unless
    ``partial`` is None) exhaustive search; otherwise say why on stderr."""

    if result.errors:
        print("inveil: the model did not elaborate: " + "; ".join(result.errors), file=sys.stderr)
        return 1
    if result.status == "found_violation":
        print(f"inveil: {violated}", file=sys.stderr)
        return 1
    if not result.holds:
        # A search stopped by its budget is no verdict, not a violation.
        print(f"inveil: no verdict: the search ended with status `{result.status}`", file=sys.stderr)
        return 1
    if result.dead_actions:
        print(
            "inveil: actions never fired at this scope: "
            + ", ".join(result.dead_actions)
            + " — widen the profile, or remove the unreachable action",
            file=sys.stderr,
        )
        return 1
    if not result.exhaustive and partial is not None:
        print(f"inveil: {partial}", file=sys.stderr)
        return 1
    return 0
