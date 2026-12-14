"""An independent reviewer in dialogue with the agent whose output it reviews.

After a stage's agent has finished and its output passes the next stage's
prerequisite check, a second agent (the *judge*) reviews that output against
the stage's criteria and writes a review file: ``accept``, or ``revise`` with
findings and experiments. The judge reads its evidence from the checker
service's ledger and never runs a check itself; where the evidence is missing
or too weak, it asks for an *experiment*. On ``revise`` the driver first runs
the experiments that need no model change (within time limits); the author's
own session is then continued with the review, so it can change its output or
argue back in a response file, unless nothing is left for the author to do.
The judge's session is then continued to re-review. The exchange ends when the
judge accepts or the rounds run out. Every round is appended to a log.

The abstraction stage's judge works this way. The first-order lift's is
review-only (`Reviewed.takes_experiments`): it reads the package and the
draft check's record, and asks for no experiments.

The judge never edits the reviewed artifacts: the author owns them, and a
judge that fixed things itself would leave no one to check its fixes.
"""

from __future__ import annotations

import json
import math
import time
import uuid
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .agents import INTERRUPTED, AgentSettings, TurnFiles, run_turn, stop_requested
from .inference import CHECK_MODES, CHECK_PARAMETERS, CheckSpec, load_inference_manifest
from .manifest import ManifestError
from .refinement_budget import CHECK_MINUTES_ENV, LEAN_RUN_SECONDS, STAGE_RUN_ENV

REVIEW_SCHEMA = 1
VERDICTS = ("accept", "revise")
SEVERITIES = ("blocking", "advisory")
#: Default limits on the experiments the driver runs for the judge, in minutes:
#: per experiment, and for all of one round's experiments together.
EXPERIMENT_MINUTES = 10.0
EXPERIMENT_BUDGET = 30.0
#: Records the driver reads from the ledger per request.
RECORDS_PAGE = 50


@dataclass(frozen=True)
class Finding:
    id: str
    severity: str
    criterion: str
    evidence: str
    request: str
    #: The judge found an earlier round's finding resolved and kept it on the record: it blocks nothing.
    resolved: bool = False

    def to_object(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "severity": self.severity,
            "criterion": self.criterion,
            "evidence": self.evidence,
            "request": self.request,
            **({"resolved": True} if self.resolved else {}),
        }


@dataclass(frozen=True)
class Experiment:
    """A check the judge wants run before it decides.

    ``check`` names a check declared in ``inference.json``; when
    ``needs_model_change`` is set, it names the check the author must declare
    (a larger instance, say) and the author runs it.
    """

    id: str
    check: str
    mode: str
    needs_model_change: bool
    blocking: bool
    request: str
    why: str
    minutes: float | None = None
    depth: int | None = None
    seed: int | None = None
    classify_depth: int | None = None

    @property
    def parameters(self) -> dict[str, float | int]:
        return {key: getattr(self, key) for key in CHECK_PARAMETERS.get(self.mode, ()) if getattr(self, key) is not None}

    def to_object(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "check": self.check,
            "mode": self.mode,
            **self.parameters,
            "needs_model_change": self.needs_model_change,
            "blocking": self.blocking,
            "request": self.request,
            "why": self.why,
        }

    def describe(self) -> str:
        """``E1 (walk check `walk`, minutes 10, seed 7)``."""

        settings = "".join(f", {key} {value:g}" for key, value in self.parameters.items())
        return f"{self.id} ({self.mode} check `{self.check}`{settings})"


@dataclass(frozen=True)
class Review:
    round: int
    verdict: str
    summary: str
    findings: tuple[Finding, ...]
    raw: Mapping[str, Any]
    experiments: tuple[Experiment, ...] = ()

    @property
    def blocking(self) -> tuple[Finding, ...]:
        return tuple(f for f in self.findings if f.severity == "blocking" and not f.resolved)


def _text(value: object, where: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{where} must be a non-empty string")
    return value.strip()


def _flag(value: object, where: str) -> bool:
    if not isinstance(value, bool):
        raise ValueError(f"{where} must be true or false")
    return value


def _experiment(item: object, where: str, checks: Mapping[str, str]) -> Experiment:
    if not isinstance(item, dict):
        raise ValueError(f"{where} must be an object")
    mode = item.get("mode")
    if mode not in CHECK_MODES:
        raise ValueError(f"{where}.mode must be one of {', '.join(CHECK_MODES)}")
    check = _text(item.get("check"), f"{where}.check")
    needs_model_change = _flag(item.get("needs_model_change"), f"{where}.needs_model_change")
    if not needs_model_change:
        if check not in checks:
            known = ", ".join(sorted(checks)) or "none"
            raise ValueError(f"{where}.check {check!r} is not declared in inference.json (declared: {known}); "
                             "an experiment on an undeclared check needs a model change")
        if checks[check] != mode:
            raise ValueError(f"{where}: check {check!r} is a {checks[check]} check, not {mode}")
    parameters: dict[str, Any] = {}
    for key in ("minutes", "depth", "seed", "classify_depth"):
        value = item.get(key)
        if value is None:
            continue
        if key not in CHECK_PARAMETERS.get(mode, ()):
            raise ValueError(f"{where}.{key} does not apply to a {mode} check")
        if key == "minutes":
            if isinstance(value, bool) or not isinstance(value, (int, float)) or not (math.isfinite(value) and value > 0):
                raise ValueError(f"{where}.minutes must be a positive number")
            value = float(value)
        elif isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise ValueError(f"{where}.{key} must be a non-negative integer")
        parameters[key] = value
    return Experiment(
        id=_text(item.get("id"), f"{where}.id"),
        check=check,
        mode=mode,
        needs_model_change=needs_model_change,
        blocking=_flag(item.get("blocking"), f"{where}.blocking"),
        request=_text(item.get("request"), f"{where}.request"),
        why=_text(item.get("why"), f"{where}.why"),
        **parameters,
    )


def load_review(path: Path, expected_round: int, checks: Mapping[str, str] | None = None, *,
                experiments: bool = True, data: object = None) -> Review:
    """Read and validate a review file; raise ValueError on anything malformed.

    ``checks`` maps the package's declared check names to their modes: an
    experiment the driver is to run must name one of them. Without
    ``experiments`` (a review-only stage) the review may ask for none. A
    ``revise`` verdict must carry at least one blocking finding or blocking
    experiment, and an ``accept`` neither (a finding marked ``resolved`` blocks
    nothing, whatever its severity): otherwise the verdict and its
    reasons disagree, and the author would be asked to fix nothing, or the
    judge would wave through something it called blocking.
    """

    if data is None:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except FileNotFoundError:
            raise ValueError(f"the judge wrote no review at {path}") from None
        except (json.JSONDecodeError, UnicodeError) as exc:
            raise ValueError(f"{path.name} is not valid JSON: {exc}") from None
    if not isinstance(data, dict):
        raise ValueError(f"{path.name} must hold a JSON object")
    if data.get("schema") != REVIEW_SCHEMA:
        raise ValueError(f"{path.name}: schema must be {REVIEW_SCHEMA}")
    if data.get("round") != expected_round:
        raise ValueError(f"{path.name}: round must be {expected_round}, got {data.get('round')!r}")
    verdict = data.get("verdict")
    if verdict not in VERDICTS:
        raise ValueError(f"{path.name}: verdict must be one of {', '.join(VERDICTS)}")
    raw_findings = data.get("findings", [])
    if not isinstance(raw_findings, list):
        raise ValueError(f"{path.name}: findings must be a list")
    findings: list[Finding] = []
    seen: set[str] = set()
    for index, item in enumerate(raw_findings):
        where = f"{path.name}: findings[{index}]"
        if not isinstance(item, dict):
            raise ValueError(f"{where} must be an object")
        finding = Finding(
            id=_text(item.get("id"), f"{where}.id"),
            severity=_text(item.get("severity"), f"{where}.severity"),
            criterion=_text(item.get("criterion"), f"{where}.criterion"),
            evidence=_text(item.get("evidence"), f"{where}.evidence"),
            request=_text(item.get("request"), f"{where}.request"),
            resolved=_flag(item.get("resolved", False), f"{where}.resolved"),
        )
        if finding.severity not in SEVERITIES:
            raise ValueError(f"{where}.severity must be one of {', '.join(SEVERITIES)}")
        if finding.id in seen:
            raise ValueError(f"{where}.id {finding.id!r} is repeated")
        seen.add(finding.id)
        findings.append(finding)
    raw_experiments = data.get("experiments", [])
    if not isinstance(raw_experiments, list):
        raise ValueError(f"{path.name}: experiments must be a list")
    if raw_experiments and not experiments:
        raise ValueError(f"{path.name}: this review takes no experiments; state what you need as a finding")
    asked: list[Experiment] = []
    for index, item in enumerate(raw_experiments):
        where = f"{path.name}: experiments[{index}]"
        experiment = _experiment(item, where, checks or {})
        if experiment.id in seen:
            raise ValueError(f"{where}.id {experiment.id!r} is repeated")
        seen.add(experiment.id)
        asked.append(experiment)
    review = Review(
        round=expected_round,
        verdict=verdict,
        summary=_text(data.get("summary"), f"{path.name}: summary"),
        findings=tuple(findings),
        raw=data,
        experiments=tuple(asked),
    )
    waiting = any(e.blocking for e in review.experiments)
    if review.verdict == "revise" and not review.blocking and not waiting:
        raise ValueError(f"{path.name}: a revise verdict needs at least one blocking finding or blocking experiment")
    if review.verdict == "accept" and (review.blocking or waiting):
        raise ValueError(f"{path.name}: an accept verdict cannot carry unresolved blocking findings or blocking "
                         "experiments; keep a finding an earlier round raised and the revision resolved with "
                         "\"resolved\": true")
    return review


def declared_checks(package: Path) -> dict[str, CheckSpec]:
    """The package's declared refinement checks by name; none when its manifest does not load."""

    try:
        refinement = load_inference_manifest(package / "inference.json", require_files=False).refinement
    except ManifestError:
        return {}
    return {check.name: check for check in refinement.checks} if refinement is not None else {}


# ── the checker ledger ──────────────────────────────────────────────────────


class RecordClient:
    """The driver's access to the checker daemon and its ledger of check
    records (`inveil.ledger.Ledger`, which the daemon alone writes).

    ``socket`` is what the agents' checker MCP servers forward to; ``client``
    (a `inveil.checker_daemon.CheckerClient`) serves the driver's own
    queries and runs, with the driver's role. Only a record the daemon reports
    as current and as evidence counts (protected, or unprotected and written
    by this daemon, `inveil.ledger.evidence`): one whose inputs have changed
    since (``stale``), one an earlier run without the sandbox wrote, or one
    from a package's ledger of before the evidence store (``legacy``) does not.
    """

    def __init__(self, socket: Path, client: Any) -> None:
        self.socket = socket
        self.client = client

    def records(self, package: Path, **match: str) -> list[dict[str, Any]]:
        """The current records that count as evidence and match ``match`` (the `runs`
        tool's filters: check, mode, kind, state), newest first."""

        found: list[dict[str, Any]] = []
        offset: int | None = 0
        while offset is not None:
            reply = self.client.call(package, "driver", "runs", {
                **match, "currency": "current", "evidence": True, "offset": offset, "limit": RECORDS_PAGE,
            })
            found += [record for record in reply.get("runs") or [] if isinstance(record, dict)]
            offset = reply.get("next_offset")
        return found

    def run(self, package: Path, check: str, *, timeout_seconds: float,
            **parameters: float | int | None) -> dict[str, Any]:
        """Run a declared check to completion as the driver; return its record summary."""

        seconds = max(1, math.ceil(timeout_seconds))
        return self.client.run(package, check, role="driver", timeout_seconds=seconds, env=_driver_env(seconds),
                               **parameters)

    def run_tool(self, package: Path, arguments: Mapping[str, Any], *, timeout_seconds: float,
                 gate: bool = False) -> dict[str, Any]:
        """Run an unnamed check (invariants, status) to completion as the driver."""

        from .checker_daemon import job_wait_seconds

        seconds = max(1, math.ceil(timeout_seconds))
        env = _driver_env(seconds)
        # The daemon stops the job at max_seconds of search (plus its compile
        # allowance, for a check that compiles); wait for that and the reply.
        kind = arguments.get("kind") or ("refinement" if arguments.get("check") is not None else "invariants")
        return self.client.call(package, "driver", "check",
                                {"timeout": min(seconds, LEAN_RUN_SECONDS), **arguments, "max_seconds": seconds,
                                 **({"gate": True} if gate else {})},
                                timeout=job_wait_seconds(self.socket, seconds, kind=kind, env=env), env=env)

    def certification_status(self, package: Path) -> dict[str, Any]:
        """A disproof of ``package`` from an agent's model concern, if any
        (`CheckerService.certification_status`)."""

        return self.client.call(package, "driver", "certification_status", {})

    def decide_model_concern(self, package: Path, concern_id: str, *, plausible: bool, reasons: str,
                             counted: bool = True, trace: dict[str, Any] | None = None, sorts: str | None = None,
                             theory: str | None = None, encoding: str = "concrete",
                             replay_blocker: str | None = None) -> dict[str, Any]:
        """The judge's verdict on the model concern under review, which its
        agent's call returns; with a ``trace`` the judge found, which the
        service certifies first (a certification, and for a nested target a
        realisation, may take minutes)."""

        from .checker_daemon import job_wait_seconds
        from .falsification import CERTIFY_MINUTES, MARGIN_SECONDS

        found = ({"trace": trace, "encoding": encoding,
                  **({"sorts": sorts} if sorts is not None else {}), **({"theory": theory} if theory is not None else {})}
                 if trace is not None else {})
        if replay_blocker is not None:
            found["replay_blocker"] = replay_blocker
        wait = 2 * job_wait_seconds(self.socket, CERTIFY_MINUTES * 60 + MARGIN_SECONDS, kind="certify")
        return self.client.call(package, "driver", "decide_model_concern", {
            "concern_id": concern_id, "plausible": plausible, "reasons": reasons, "counted": counted, **found},
            timeout=wait if trace is not None else None)

    def revision_review(self, package: Path, *, stage: str, judge: bool, ghost: bool = False) -> dict[str, Any]:
        """Say that the driver running ``stage`` watches ``package`` for an
        abstraction revision request to have judged; the one filed since, if
        any, with its evidence (`CheckerService.revision_review`)."""

        return self.client.call(package, "driver", "revision_review", {
            "stage": stage, "judge": judge, **({"ghost": True} if ghost else {}),
        })

    def decide_revision_request(self, package: Path, request_id: str, *, accept: bool, reasons: str,
                                counted: bool = True) -> dict[str, Any]:
        """The verdict on the request under review, which its agent's call returns."""

        return self.client.call(package, "driver", "decide_revision_request", {
            "request_id": request_id, "accept": accept, "reasons": reasons, "counted": counted})

def _driver_env(seconds: int) -> dict[str, str]:
    """The budget variables of one driver run: its own check limit, its time
    limit, so that the stage's limit cannot cut it short."""

    return {STAGE_RUN_ENV: f"driver-{uuid.uuid4().hex[:12]}", CHECK_MINUTES_ENV: f"{seconds / 60:g}"}


def _part(record: Mapping[str, Any], key: str) -> dict[str, Any]:
    """One of a record's objects (``check``, ``outcome``); empty when it has none."""

    value = record.get(key)
    return value if isinstance(value, dict) else {}


def completed(record: Mapping[str, Any]) -> bool:
    """Whether a record's run finished with a result (not a timeout, error or cancellation)."""

    # A BMC run its budget cut off, or a bfs run its time limit stopped, reports `budget_exhausted`: no verdict.
    return record.get("state") == "completed" and _part(record, "outcome").get("status") not in ("budget_exhausted", "inconclusive_relation")


def holds(record: Mapping[str, Any]) -> bool:
    return completed(record) and _part(record, "outcome").get("holds") is True


def _run_id(record: Mapping[str, Any]) -> str:
    return str(record.get("run_id") or "?")


def _outcome(record: Mapping[str, Any]) -> str:
    """A record's result in a few words: its state and, when completed, whether the check held."""

    outcome = _part(record, "outcome")
    words = [str(record.get("state") or "unknown")]
    if completed(record) and outcome.get("holds") is not None:
        words.append("holds" if outcome.get("holds") is True else "does not hold")
    if outcome.get("status") == "inconclusive_relation":
        words.append("inconclusive relation")
    if outcome.get("error"):
        words.append(f"error: {str(outcome['error'])[:200]}")
    return ", ".join(words)


def _timestamp(value: object) -> float | None:
    """A record's time, in epoch seconds as the checker service writes it; None when it has none."""

    return float(value) if isinstance(value, (int, float)) and not isinstance(value, bool) else None


def _as_strong(record: Mapping[str, Any], experiment: Experiment, cap_minutes: float | None = None) -> bool:
    """Whether a record ran with parameters at least as strong as the experiment
    asks. A walk longer than ``cap_minutes``, the most the driver may give one
    experiment, is asked for at the cap: no run could do more."""

    ran = _part(record, "check")
    for key in ("minutes", "depth", "classify_depth"):
        wanted = experiment.parameters.get(key)
        if key == "minutes" and wanted is not None and cap_minutes is not None:
            wanted = min(wanted, cap_minutes)
        value = ran.get(key)
        if wanted is not None and (isinstance(value, bool) or not isinstance(value, (int, float)) or value < wanted):
            return False
    return experiment.seed is None or ran.get("seed") == experiment.seed


@dataclass(frozen=True)
class ExperimentStatus:
    """Where one experiment stands: run by the driver, or looked up in the ledger."""

    experiment: Experiment
    #: For a driver run, ``ran``, ``not run`` or ``error``; for a ledger
    #: lookup, ``fulfilled``, ``attempted`` or ``open``.
    status: str
    runs: tuple[str, ...] = ()
    detail: str = ""

    def to_object(self) -> dict[str, Any]:
        return {"id": self.experiment.id, "status": self.status, "runs": list(self.runs), "detail": self.detail}

    def line(self) -> str:
        runs = f" (run{'s' if len(self.runs) > 1 else ''} {', '.join(self.runs)})" if self.runs else ""
        detail = f": {self.detail}" if self.detail else ""
        return f"- {self.experiment.describe()}: {self.status}{runs}{detail}"


def fulfilment(ledger: RecordClient | None, package: Path, experiment: Experiment, since: float,
               cap_minutes: float | None = None) -> ExperimentStatus:
    """Whether a current, protected record of the experiment's check finished
    after ``since`` (when the review asking for it was written) with parameters
    at least as strong as asked: ``fulfilled``. ``attempted`` when records
    since then exist but none qualifies; ``open`` when there are none."""

    if ledger is None:
        return ExperimentStatus(experiment, "open", detail="no checker service in this run")
    try:
        records = ledger.records(package, check=experiment.check)
    except Exception as exc:  # the judge hears of it; the dialogue goes on
        return ExperimentStatus(experiment, "open", detail=f"the ledger could not be read: {exc}")
    after = [
        record for record in records
        if _part(record, "check").get("name") == experiment.check
        and (_timestamp(record.get("finished_at")) or 0.0) > since
    ]
    good = [record for record in after if completed(record) and _as_strong(record, experiment, cap_minutes)]
    if good:
        detail = _outcome(good[0])
        asked = experiment.parameters.get("minutes")
        if asked is not None and cap_minutes is not None and asked > cap_minutes:
            detail += f"; capped at {cap_minutes:g} min, the most one experiment may run (asked {asked:g})"
        return ExperimentStatus(experiment, "fulfilled", tuple(_run_id(r) for r in good), detail)
    if after:
        return ExperimentStatus(experiment, "attempted", tuple(_run_id(r) for r in after),
                                "no record since your review completed with the parameters asked for")
    return ExperimentStatus(experiment, "open", detail="no current, protected record since your review")


def _monotonic() -> float:
    """The clock the experiment budget is measured on; tests replace it."""

    return time.monotonic()


def run_experiments(
    ledger: RecordClient,
    package: Path,
    experiments: tuple[Experiment, ...],
    *,
    minutes: float,
    budget: float,
    say: Callable[[str], None] = print,
    include_model_change: bool = False,
    wall_cap: bool = False,
) -> list[ExperimentStatus]:
    """Run, as the driver, every experiment that needs no model change (with
    ``include_model_change``, every experiment whose check is now declared).

    Each gets at most ``minutes`` of search, with compilation allowed separately.
    The round's ``budget`` pays for elapsed wall time. For abstraction experiments
    ``wall_cap`` additionally bounds compilation and search together by ten
    minutes, the configured limit and the total run's remaining time.
    """

    declared = declared_checks(package)
    from . import run_budget

    statuses: list[ExperimentStatus] = []
    spent = 0.0
    for experiment in experiments:
        if stop_requested():
            break
        if experiment.needs_model_change and not (include_model_change and experiment.check in declared):
            continue
        left = budget * 60 - spent
        remaining = run_budget.left() if wall_cap else None
        if remaining is not None:
            left = min(left, remaining)
        if left <= 0:
            detail = ("the total run's time is used up" if remaining is not None and remaining <= 0
                      else "this round's experiment budget is used up")
            statuses.append(ExperimentStatus(experiment, "not run", detail=detail))
            continue
        limit = min(minutes * 60, left)
        if wall_cap:
            limit = min(limit, EXPERIMENT_MINUTES * 60)
        parameters: dict[str, float | int | None] = {
            "depth": experiment.depth, "seed": experiment.seed, "classify_depth": experiment.classify_depth,
        }
        timeout = limit
        if experiment.mode == "walk":
            spec = declared.get(experiment.check)
            requested = experiment.minutes or (spec.minutes if spec is not None else None) or minutes
            parameters["minutes"] = min(requested, limit / 60)
            timeout = limit if wall_cap else left
        say(f"experiment {experiment.describe()}: running (at most {limit / 60:g} min)")
        started = _monotonic()
        try:
            record = ledger.run(package, experiment.check, timeout_seconds=timeout,
                                **({"wall_seconds": limit} if wall_cap else {}), **parameters)
            if not isinstance(record, dict):
                raise ValueError("the checker service returned no record")
        except Exception as exc:  # reported to the judge, never fatal to the dialogue
            statuses.append(ExperimentStatus(experiment, "error", detail=str(exc)[:500]))
        else:
            statuses.append(ExperimentStatus(experiment, "ran", (_run_id(record),), _outcome(record)))
        spent += _monotonic() - started
    return statuses


# ── the dialogue ────────────────────────────────────────────────────────────


class Reviewed:
    """What a stage provides to be reviewed; see `AbstractionStage` and
    `FirstOrderLiftStage`."""

    #: Default number of review rounds; 0 turns the review off.
    review_rounds = 0
    #: Whether the judge may ask for experiments; without them the review is
    #: review-only, and a review that asks for one is invalid.
    takes_experiments = True
    #: What a revision must still pass before the judge sees it, as reported
    #: when it does not.
    handoff_check = "the next stage's prerequisites"

    def review_path(self, package: Path) -> Path:
        raise NotImplementedError

    def review_log_path(self, package: Path) -> Path:
        raise NotImplementedError

    def judge_files(self, work_dir: Path) -> TurnFiles:
        raise NotImplementedError

    def judge_prompt(self, package: Path, name: str) -> str:
        raise NotImplementedError

    def review_evidence(self, ledger: RecordClient, package: Path) -> str:
        """What the driver puts in front of the judge with each review, beside
        what it reads with its tools (nothing, by default)."""

        return ""

    def judge_follow_up(
        self, package: Path, round_: int, *, revised: bool, experiments: list[ExperimentStatus]
    ) -> str:
        """The re-review request: whether the author revised, and where every
        experiment of the previous review stands in the ledger."""

        raise NotImplementedError

    def author_follow_up(self, package: Path, review: Review, ran: list[ExperimentStatus]) -> str:
        """The revision request: the review, and the experiments the driver ran for it."""

        raise NotImplementedError

    def check_review(self, package: Path, review: Review) -> None:
        """Raise ValueError when the review asks for more than the schema: a
        stage that lets its judge change something besides findings says what."""

        if "criterion" in review.raw:
            raise ValueError("this review takes no criterion")

    def apply_review(self, ledger: RecordClient, package: Path, review: Review) -> None:
        """What the driver does for a ``revise`` review before the author's
        revision, besides its experiments (nothing, by default)."""


@dataclass
class DialogueOutcome:
    #: The author's last exit status: nonzero ends the stage for this target.
    author_status: int = 0
    rounds: int = 0
    accepted: bool = False
    #: Why the dialogue ended without a verdict, if it did.
    problem: str | None = None
    reviews: list[Review] = field(default_factory=list)

    @property
    def unresolved(self) -> tuple[Finding, ...]:
        return self.reviews[-1].blocking if self.reviews and not self.accepted else ()

    @property
    def pending(self) -> tuple[Experiment, ...]:
        """The blocking experiments the last review was still waiting for."""

        if not self.reviews or self.accepted:
            return ()
        return tuple(e for e in self.reviews[-1].experiments if e.blocking)


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S")


def _append_log(path: Path, entry: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as handle:
        handle.write(json.dumps(entry, sort_keys=True) + "\n")


def _experiment_limits(minutes: float, budget: float, *, wall_cap: bool = False) -> str:
    """What the judge must know before it asks for an experiment."""

    limits = (f"\n\n## Limits on experiments\n\nThe driver gives each experiment it runs at most {minutes:g} min, "
            f"and all of one round's experiments together at most {budget:g} min. Ask for a walk of at most "
            f"{minutes:g} min; a longer request runs at that cap, and the cap is what counts as fulfilling it.\n")
    if wall_cap:
        limits += ("The per-experiment limit includes compilation and search. "
                   "The total run's remaining time may shorten it further.\n")
    return limits


def run_dialogue(
    stage: Reviewed,
    *,
    name: str,
    package: Path,
    work_dir: Path,
    author_files: TurnFiles,
    author_prompt: str,
    author_settings: AgentSettings,
    judge_settings: AgentSettings,
    cwd: Path,
    rounds: int,
    env: Callable[[], Mapping[str, str]],
    say: Callable[[str], None] = print,
    handoff_ok: Callable[[], bool] = lambda: True,
    ledger: RecordClient | None = None,
    dialogue: str | None = None,
    experiment_minutes: float = EXPERIMENT_MINUTES,
    experiment_budget: float = EXPERIMENT_BUDGET,
    guard: Callable[..., int] = lambda _, turn, *args, **kwargs: turn(*args, **kwargs),
    resume: dict | None = None,
    save_state: Callable[[dict], None] = lambda _: None,
) -> DialogueOutcome:
    """Alternate judge reviews and author revisions for at most ``rounds`` reviews.

    Every agent turn runs as ``guard(role, run_turn, *args, **kwargs)``,
    which returns the turn's status: the driver's keeps the problem read-only
    (`driver._guard`).

    ``env`` is called once per agent turn, so each turn can get its own
    budgets. ``handoff_ok`` re-checks the author's output after each revision
    (`Reviewed.handoff_check`): a revision that breaks the package ends the
    dialogue, since there is nothing sound left to review.

    After a ``revise``, the driver runs the experiments that need no model
    change through ``ledger`` (``experiment_minutes`` each, at most
    ``experiment_budget`` minutes in the round). The author is continued only
    when blocking findings or experiments that need a model change remain;
    otherwise the judge re-reviews the new evidence at once. Without a ledger
    nothing can be run or tracked, so every experiment goes to the author.
    A stage that takes no experiments (`Reviewed.takes_experiments`) is
    review-only: the judge is told no limits, and a review asking for an
    experiment is invalid.
    """

    outcome = DialogueOutcome()
    review_path = stage.review_path(package)
    log_path = stage.review_log_path(package)
    judge_files = stage.judge_files(work_dir)
    wall_cap = getattr(stage, "command", None) == "abstract"
    if wall_cap:
        experiment_minutes = min(experiment_minutes, EXPERIMENT_MINUTES)
    limits = (_experiment_limits(experiment_minutes, experiment_budget, wall_cap=wall_cap)
              if stage.takes_experiments else "")
    previous: Review | None = None
    review: Review | None = None
    follow_up: str | None = None
    reviewed_at = 0.0
    revised = True
    dialogue = dialogue or uuid.uuid4().hex

    def checkpoint(phase: str, round_: int, **extra: Any) -> None:
        save_state({'phase': phase, 'round': round_, 'dialogue': dialogue,
                    'reviews': [r.raw for r in outcome.reviews],
                    'declared_checks': {n: c.mode for n, c in declared_checks(package).items()},
                    'previous': previous.raw if previous else None,
                    'reviewed_at': reviewed_at, 'revised': revised, **extra})

    def restore(raw: dict) -> Review:
        return load_review(review_path, raw['round'],
            resume.get('declared_checks', {n: c.mode for n, c in declared_checks(package).items()}) if resume else {},
            experiments=stage.takes_experiments, data=raw)

    def after_revision(review: Review, round_: int, spent: float) -> None:
        checkpoint('after_revision', round_, experiment_seconds=spent)
        left = experiment_budget - spent / 60
        if ledger is not None and left > 0:
            unmet = tuple(e for e in review.experiments
                if fulfilment(ledger, package, e, reviewed_at, experiment_minutes).status != 'fulfilled')
            if unmet:
                caught_up = run_experiments(ledger, package, unmet, minutes=experiment_minutes, budget=left,
                    say=lambda line: say(f'{name}: {line}'), include_model_change=True, wall_cap=wall_cap)
                if caught_up:
                    _append_log(log_path, {'round': round_, 'at': _now(), 'event': 'experiments_after_revision',
                                          'runs': [s.to_object() for s in caught_up]})

    first_round = 1
    resume_judge = False
    if resume:
        first_round = resume['round']
        if type(first_round) is not int or not 1 <= first_round <= rounds:
            raise ValueError('interrupted review round is outside --judge-rounds')
        outcome.reviews = [restore(raw) for raw in resume.get('reviews', [])]
        outcome.rounds = max((r.round for r in outcome.reviews), default=0)
        previous = restore(resume['previous']) if resume.get('previous') else None
        reviewed_at = resume.get('reviewed_at', 0.)
        revised = resume.get('revised', True)
        dialogue = resume.get('dialogue') or dialogue
        phase = resume['phase']
        if phase in ('author', 'after_author', 'after_revision'):
            if phase == 'author':
                if not author_files.session.is_file():
                    raise ValueError('cannot resume review author: native session file is missing')
                checkpoint('author', first_round, author_kind=resume.get('author_kind', 'revision'),
                           experiment_seconds=resume.get('experiment_seconds', 0.), follow_up=resume.get('follow_up'))
                status = guard('author', run_turn, author_settings, author_prompt, author_files,
                    cwd=cwd, package=package, resume=True,
                    follow_up=(f"Continue the interrupted revision for review round {first_round}. "
                               "Keep completed work and finish the remaining requests.\n\n"
                               + (resume.get('follow_up') or 'Read the review and response files for the pending requests.')),
                    label=name, env=env())
                outcome.author_status = status
                if status != 0:
                    return outcome
                checkpoint('after_author', first_round, author_kind=resume.get('author_kind', 'revision'),
                           experiment_seconds=resume.get('experiment_seconds', 0.))
            if not handoff_ok():
                outcome.problem = 'resumed revision failed its handoff check'
                return outcome
            revised = True
            if previous is None and outcome.reviews:
                previous = outcome.reviews[-1]
            if outcome.reviews:
                after_revision(outcome.reviews[-1], first_round, resume.get('experiment_seconds', 0.))
            first_round += 1
        elif phase == 'judge':
            if not judge_files.session.is_file():
                raise ValueError('cannot resume judge: native session file is missing')
            resume_judge = True
        elif phase == 'experiments':
            # The old daemon and its live experiments have ended. Re-review
            # this round on fresh authenticated evidence in the same session.
            outcome.reviews = [r for r in outcome.reviews if r.round < first_round]
            previous = outcome.reviews[-1] if outcome.reviews else None
            if not judge_files.session.is_file():
                raise ValueError('cannot resume judge: native session file is missing')
            resume_judge = True
        elif phase == 'thorough':
            # Saved by an earlier version while the driver checked the package
            # before the judge, which it no longer does: the round's judge starts afresh.
            pass
        else:
            raise ValueError(f'unknown interrupted review phase: {phase}')

    for round_ in range(first_round, rounds + 1):
        if stop_requested():
            outcome.author_status = INTERRUPTED
            return outcome
        if not resume_judge:
            review_path.unlink(missing_ok=True)
        follow_up = None
        if previous is not None:
            statuses = [fulfilment(ledger, package, e, reviewed_at, experiment_minutes)
                        for e in previous.experiments]
            if statuses:
                _append_log(log_path, {"round": round_, "at": _now(), "event": "fulfilment",
                                       "experiments": [s.to_object() for s in statuses]})
            follow_up = stage.judge_follow_up(package, round_, revised=revised, experiments=statuses)
        say(f"{name}: review round {round_}: judge ({judge_settings.agent}) reviewing")
        if resume_judge:
            follow_up = (f"Continue the interrupted review for round {round_}. Keep completed work, "
                         "read the current checker ledger, and write this round's review.\n\n"
                         + ((resume or {}).get('follow_up') or ''))
        evidence = stage.review_evidence(ledger, package) if ledger is not None else ""
        if evidence and (resume_judge or round_ > 1):
            # A resumed session reads the follow-up, not the prompt.
            follow_up = (follow_up or "") + evidence
        checkpoint('judge', round_, follow_up=follow_up)
        status = guard(
            "judge",
            run_turn,
            judge_settings,
            stage.judge_prompt(package, name) + evidence + limits,
            judge_files,
            cwd=cwd,
            package=package,
            resume=resume_judge or round_ > 1,
            follow_up=follow_up,
            label=f"{name}/judge",
            env=env(),
        )
        # Experiments are measured from here: the judge has written its review.
        reviewed_at = time.time()
        resume_judge = False
        outcome.rounds = round_
        if status != 0:
            if status == INTERRUPTED:
                outcome.author_status = INTERRUPTED
            outcome.problem = f"the judge ended with status {status} in round {round_}"
            _append_log(log_path, {"round": round_, "at": _now(), "event": "judge_failed", "status": status})
            return outcome
        review = None
        for attempt in (1, 2):
            try:
                checks = {n: c.mode for n, c in declared_checks(package).items()} if stage.takes_experiments else {}
                review = load_review(review_path, round_, checks, experiments=stage.takes_experiments)
                stage.check_review(package, review)
                break
            except ValueError as exc:
                _append_log(log_path, {"round": round_, "at": _now(), "event": "invalid_review", "error": str(exc)})
                # A review that exists but breaks the schema (a parameter on the
                # wrong mode, a check not declared) gets one chance to be fixed;
                # a judge that wrote nothing does not.
                if attempt == 2 or not review_path.is_file():
                    outcome.problem = f"round {round_}: {exc}"
                    return outcome
                say(f"{name}: review round {round_}: the review is invalid ({exc}); asking the judge to fix it")
                status = guard(
                    "judge",
                    run_turn,
                    judge_settings,
                    stage.judge_prompt(package, name),
                    judge_files,
                    cwd=cwd,
                    package=package,
                    resume=True,
                    follow_up=(f"Your review {review_path} is invalid: {exc}\n\nRewrite it so that it follows "
                               "the schema in your instructions. Change nothing else."),
                    label=f"{name}/judge",
                    env=env(),
                )
                reviewed_at = time.time()
                if status != 0:
                    outcome.problem = f"the judge ended with status {status} in round {round_}"
                    _append_log(log_path, {"round": round_, "at": _now(), "event": "judge_failed", "status": status})
                    return outcome
        assert review is not None
        from .debug_runtime import force_review

        original_review = review
        review = force_review(package, review, experiments=stage.takes_experiments)
        if review is not original_review:
            review_path.write_text(json.dumps(review.raw, indent=2) + "\n")
        from .debug_runtime import event as debug_event

        debug_event("judge_review", package=package, stage=getattr(stage, "command", ""), verdict=review.verdict)
        outcome.reviews.append(review)
        previous = review
        _append_log(
            log_path,
            {
                "round": round_,
                "at": _now(),
                "event": "review",
                "verdict": review.verdict,
                "summary": review.summary,
                "findings": [f.to_object() for f in review.findings],
                "experiments": [e.to_object() for e in review.experiments],
            },
        )
        blocking = len(review.blocking)
        say(f"{name}: review round {round_}: {review.verdict} ({blocking} blocking, "
            f"{len(review.findings) - blocking} advisory, {len(review.experiments)} experiment(s))")
        if review.verdict == "accept":
            outcome.accepted = True
            return outcome
        if round_ == rounds:
            return outcome
        if ledger is not None:
            try:
                stage.apply_review(ledger, package, review)
            except Exception as exc:  # the daemon's or its client's error: the revision cannot start
                outcome.problem = f"round {round_}: {exc}"
                _append_log(log_path, {"round": round_, "at": _now(), "event": "review_not_applied",
                                       "error": str(exc)})
                return outcome
        ran: list[ExperimentStatus] = []
        # The round's experiment budget pays for experiments only, never for the author's turn.
        experiment_seconds = 0.0
        if ledger is not None and any(not e.needs_model_change for e in review.experiments):
            checkpoint('experiments', round_)
            started = _monotonic()
            ran = run_experiments(ledger, package, review.experiments, minutes=experiment_minutes,
                                  budget=experiment_budget, wall_cap=wall_cap,
                                  say=lambda line: say(f"{name}: {line}"))
            from .debug_runtime import event as debug_event

            debug_event("experiment_end", package=package, runs=[s.to_object() for s in ran])
            experiment_seconds = _monotonic() - started
            _append_log(log_path, {"round": round_, "at": _now(), "event": "experiments",
                                   "runs": [s.to_object() for s in ran]})
        for_author = [e for e in review.experiments if e.needs_model_change or ledger is None]
        if not review.blocking and not for_author:
            say(f"{name}: review round {round_}: nothing for the author to change; the judge re-reviews")
            _append_log(log_path, {"round": round_, "at": _now(), "event": "author_skipped"})
            revised = False
            continue
        say(f"{name}: review round {round_}: author ({author_settings.agent}) revising")
        follow_up = stage.author_follow_up(package, review, ran)
        # Reviewing an abstraction nobody wrote here (--review-only) leaves no
        # author session to continue: the first revision starts one, with the
        # stage's task and the review together.
        continuing = author_files.session.is_file()
        checkpoint('author', round_, author_kind='revision', experiment_seconds=experiment_seconds,
                   follow_up=follow_up)
        status = guard(
            "author",
            run_turn,
            author_settings,
            author_prompt if continuing else f"{author_prompt}\n\n## Review to address\n\n{follow_up}",
            author_files,
            cwd=cwd,
            package=package,
            resume=continuing,
            follow_up=follow_up if continuing else None,
            label=name,
            env=env(),
        )
        outcome.author_status = status
        if status == 0:
            checkpoint('after_author', round_, author_kind='revision', experiment_seconds=experiment_seconds)
        revised = True
        from .debug_runtime import event as debug_event

        debug_event("author_revision_end", package=package, code=status)
        _append_log(log_path, {"round": round_, "at": _now(), "event": "revision", "status": status})
        if status != 0:
            return outcome
        if not handoff_ok():
            outcome.problem = f"the revision after round {round_} no longer passes {stage.handoff_check}"
            return outcome
        # The revision may have staled the driver's runs, or declared a check an
        # experiment needed without running it. Whatever is still unmet and now
        # declared is run here, in what is left of the round's budget, so the
        # judge does not spend a round asking again.
        after_revision(review, round_, experiment_seconds)
    return outcome
