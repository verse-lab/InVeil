"""What a ledger record may be, and which roles may see it.

A record is a check's run, or a note the driver records without running a
checker (a criterion, an effective depth; `CheckerService.record_note`). A
note binds the concrete model (an effective depth, the agent's executable setup too: `checker_server.criterion_inputs`),
a run the inputs its check read. ``visible_to`` names the roles whose tools
(``runs``, ``inspect_run``, ``evidence_summary``, ``workspace``) show the
record: a note that may carry the benchmark's scope is the driver's alone.
"""

from __future__ import annotations

from dataclasses import dataclass

ROLES = ('author', 'judge', 'reporter', 'driver')
EVERY_ROLE = frozenset(ROLES)


@dataclass(frozen=True)
class RecordKind:
    name: str
    #: Recorded by the driver, with no checker run.
    note: bool
    visible_to: frozenset[str] = EVERY_ROLE


KINDS_TABLE = (
    RecordKind('invariants', note=False),
    RecordKind('refinement', note=False),
    # The aggregate status check is gone (the concrete layer's full check is the abstraction
    # route's verdict); an earlier run's ledger may still hold such records.
    RecordKind('status', note=False),
    # The lift stages are gone; an earlier run's ledger may still hold their records.
    RecordKind('lift', note=False),
    RecordKind('lift_criterion', note=True),
    RecordKind('lift_effective_depth', note=True),
    RecordKind('abstraction_criterion', note=True),
    RecordKind('abstraction_basic_check', note=True),
    RecordKind('ghost_review', note=True),
    # A model concern's certified disproof and every certification attempt.
    RecordKind('counterexample', note=True, visible_to=frozenset({'driver'})),
    RecordKind('falsification-scope', note=True, visible_to=frozenset({'driver'})),
    RecordKind('certification-attempt', note=True, visible_to=frozenset({'driver'})),
    # An author's report that a defect in a tool blocks its stage (`inveil.tool_problem`).
    RecordKind('tool_problem', note=True),
)
BY_NAME = {kind.name: kind for kind in KINDS_TABLE}
#: The kinds of check `check` runs.
CHECK_KINDS = tuple(kind.name for kind in KINDS_TABLE if not kind.note and kind.name not in ('status', 'lift'))
#: The kinds of note `record_note` records.
NOTE_KINDS = tuple(kind.name for kind in KINDS_TABLE if kind.note)
RECORD_KINDS = tuple(BY_NAME)


def visible(kind: object, role: str) -> bool:
    """Whether ``role``'s tools show a record of ``kind`` (an unknown kind:
    the driver's only)."""

    found = BY_NAME.get(kind) if isinstance(kind, str) else None
    return role in (found.visible_to if found is not None else frozenset({'driver'}))
