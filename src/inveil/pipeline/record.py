"""A run's record: what it launched, where it is, and what it cost.

The driver writes ``run.json`` after every stage: the path, each launch with
its level, its part of its reduction (forward, inner, backward) and its exit
code, the revisions taken up, and, once the run ends, its outcome. The copy
the driver reads back (``--resume`` without ``--from``) is in the state
directory, by the target's package, where no agent writes; a readable copy is
in the target's output directory.

`report` adds what the agents cost: per level and part, the wall time from the
first agent turn to the last and the sum of ``total_cost_usd``, both from the
``*.usage.json`` files of that part's stages, and the driver's own wall time, gates included.

The report session after the run (`inveil.report_session`) is recorded apart,
as ``report_session`` (its seconds and cost, per target and summed), and a
``--feedback`` session as ``feedback_session``: their usage files are none of
a stage's, so neither the parts nor the total include them.
"""

from __future__ import annotations

import json
import re
import time
from datetime import datetime
from pathlib import Path
from typing import Any

from ..historical_inference import stems
from ..layers import result_file
from ..state import package_key, private_directory, state_dir
from ..workspace import OUTPUT_DIR, PACKAGE_DIR, child_root

SCHEMA = 1
FILE = "run.json"
#: The parts of a reduction, and the leaf's.
FORWARD, INNER, BACKWARD = "forward", "inner", "backward"


def trusted_path(package: Path) -> Path:
    """Where the driver keeps, and reads back, the record of the run on ``package``."""

    return state_dir() / "runs" / package_key(package) / FILE


class RunRecord:
    """The record of one run, written for each of its targets."""

    def __init__(self, pipeline: str, program: str, roots: dict[str, Path], *, sketch: bool = False) -> None:
        self.roots = dict(roots)
        #: The layer whose result each target's run delivered: ``ghost`` or ``baseline``.
        self.result_layers: dict[str, str] = {}
        self.data: dict[str, Any] = {
            "schema": SCHEMA, "pipeline": pipeline, "program": program, "sketch": sketch,
            "route": ["direct"], "started_at": time.time(), "stages": [], "position": None, "outcome": None}

    def began(self, names: list[str], *, command: str = "direct", element: str | None = None,
              mode: str = "simplify") -> None:
        """A stage launched on ``names``. The ghost pipeline launches its stages once per level and attempt:
        ``element`` names the level (a row of its own in `report`), ``mode`` the attempt's turn files."""

        self.data["stages"].append({"step": "direct", "command": command, "level": "",
                                    "element": element or self.data["pipeline"], "part": INNER, "mode": mode,
                                    "targets": list(names), "started_at": time.time(), "ended_at": None,
                                    "exit": None})
        self.data["position"] = {"step": "direct", "state": "running"}
        self.write()

    def ended(self, code: int) -> None:
        stage = self.data["stages"][-1]
        stage.update(ended_at=time.time(), exit=code)
        self.data["position"] = {"step": stage["step"], "state": "ended", "exit": code}
        self.write()

    def finish(self, outcomes: dict[str, str], *, result_layers: dict[str, str] | None = None) -> None:
        self.data["outcome"] = dict(outcomes)
        self.result_layers = dict(result_layers or {})
        self.write()

    def post_run_session(self, kind: str, found: dict[str, Any]) -> None:
        """The report or feedback session after the run (`inveil.report_session`), as
        ``<kind>_session``: apart from the run's stages, times and cost."""

        self.data[f"{kind}_session"] = dict(found)
        self.write()

    def write(self) -> None:
        self.data["updated_at"] = time.time()
        for name, root in self.roots.items():
            data = self.data
            if name in self.result_layers:
                data = {**data, "result_layer": self.result_layers[name]}
            text = json.dumps(data, indent=2) + "\n"
            trusted = trusted_path(root / OUTPUT_DIR / PACKAGE_DIR)
            private_directory(trusted.parent)
            trusted.write_text(text, encoding="utf-8")
            try:
                (root / OUTPUT_DIR).mkdir(parents=True, exist_ok=True)
                (root / OUTPUT_DIR / FILE).write_text(text, encoding="utf-8")
            except OSError:
                pass  # The readable copy is a convenience; the trusted one is the record.


def load(package: Path) -> dict[str, Any] | None:
    """The driver's record of the last run on ``package``; None when there is none it can read."""

    try:
        data = json.loads(trusted_path(package).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    return data if isinstance(data, dict) and data.get("schema") == SCHEMA else None


def archived_chain(package: Path) -> dict[str, Any] | None:
    """A copied archive can locate a conversation; its display record supplies no proof evidence."""
    from .. import safe_io

    if not safe_io.is_regular_file(package.parent.parent, package.parent / "chain.session.json"):
        return None
    try:
        data = json.loads(safe_io.read_text(package.parent.parent, package.parent / FILE))
    except (OSError, ValueError):
        return None
    if (isinstance(data, dict) and data.get("schema") == SCHEMA and data.get("pipeline") == "chain"
            and data.get("route") == ["direct"] and isinstance(data.get("stages"), list)
            and any(isinstance(s, dict) and s.get("command") == "chain" for s in data["stages"])):
        return data
    return None


def resume_step(data: dict[str, Any]) -> str | None:
    """Where a run with record ``data`` goes on: the stage that was running or did not end with
    0, else the one after it; None when the run was at its end."""

    if data.get("pipeline") == "chain" and isinstance(data.get("outcome"), dict):
        outcomes = data["outcome"].values()
        if outcomes and all(o in ("proved", "disproved") for o in outcomes):
            return None
        if any(o in ("tool_problem", "out_of_time", "not_converged") for o in outcomes):
            return "direct"
    position = data.get("position")
    route = data.get("route") or []
    if not isinstance(position, dict) or position.get("step") not in route:
        return route[0] if route else None
    if position.get("state") == "running" or position.get("exit") != 0:
        return str(position["step"])
    after = route.index(position["step"]) + 1
    return route[after] if after < len(route) else None


# ── the report ──────────────────────────────────────────────────────────────

#: The result file a run's last element leaves in its target's package, by element.
GATE_FILES = {"lift": "lower-result.json", "abstract": "concrete-invariant-result.json",
              "decompose": "concrete-invariant-result.json", "direct": "baseline-result.json",
              "refinement": "baseline-result.json", "temporal": "baseline-result.json", "theorem_goal": "baseline-result.json", "sketch": "baseline-result.json", "ghost": "baseline-result.json",
              "direct-fallback": "baseline-result.json"}


def _seconds(stamp: object) -> float | None:
    try:
        return datetime.fromisoformat(str(stamp)).timestamp()
    except ValueError:
        return None


def _usage(work_dir: Path, command: str, mode: str) -> tuple[float | None, float | None, float | None, bool]:
    """Of the turn files of ``command``'s agents in ``work_dir``: the first turn's start, the last
    turn's end, the cost, and whether every turn was priced."""

    first: float | None = None
    last: float | None = None
    cost, priced = 0.0, True
    files = [work_dir / f"{stem}.usage.json" for stem in stems(command, mode)]
    if files and command == "chain":
        files.extend(sorted(work_dir.glob("chain-provers/*/prover.usage.json")))
    for path in files:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        for turn in data.get("turns") or []:
            began, ended = _seconds(turn.get("started_at")), _seconds(turn.get("ended_at"))
            if began is not None:
                first = began if first is None else min(first, began)
            if ended is not None:
                last = ended if last is None else max(last, ended)
            if isinstance(turn.get("total_cost_usd"), (int, float)):
                cost += float(turn["total_cost_usd"])
            else:
                priced = False
    return first, last, cost, priced


def _level_result(package: Path, element: str) -> str | None:
    """The result file of a level of the ghost refinement pipeline (element ``level<k>``): its own layer's,
    by the kind its mapping gives; None for another element, or a level whose kind cannot be read."""

    from .. import ghost_refinement as ghost

    found = re.fullmatch(r"level(\d+)", element)
    if found is None:
        return None
    try:
        kind = json.loads((package / ghost.level_dir(int(found.group(1))) / ghost.MAPPING).read_text(
            encoding="utf-8")).get("kind")
    except (OSError, ValueError, AttributeError):
        return None
    layer = {ghost.ABSTRACT: ghost.layer(int(found.group(1))), ghost.GHOST: "ghost",
             ghost.ORIGINAL: "baseline"}.get(kind)
    return None if layer is None else result_file(layer)


def _gate(package: Path, element: str, *, result_layer: str | None = None) -> dict[str, Any] | None:
    """What the result file of ``element`` in ``package`` says: read from the file, which an agent
    could have written; the run's exit code and outcome are the driver's verdict."""

    name = _level_result(package, element)
    if name is None:
        name = result_file("ghost") if result_layer == "ghost" else GATE_FILES.get(element)
    if name is None:
        return None
    try:
        data = json.loads((package / name).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"file": name, "holds": None}
    holds = data.get("holds") is True or data.get("established") is True or data.get("result") == "inductive"
    found: dict[str, Any] = {"file": name, "holds": holds}
    obligations = data.get("obligations")
    if not isinstance(obligations, list) and isinstance(data.get("concrete"), dict):
        obligations = data["concrete"].get("obligations")
    if isinstance(obligations, list) and obligations:
        found["goals"] = len(obligations)
        found["proved"] = sum(1 for item in obligations if isinstance(item, dict) and item.get("status") == "proven")
    return found


def report(root: Path, data: dict[str, Any]) -> dict[str, Any]:
    """The record ``data`` of the run on the target at ``root``, with each level's parts summed:
    agent time and cost from the usage files, the driver's wall time from the record."""

    rows: dict[tuple[str, str, str], dict[str, Any]] = {}
    spans: dict[tuple[str, str, str], list[tuple[float | None, float | None]]] = {}
    seen: set[tuple[str, str, str]] = set()
    for stage in data.get("stages") or []:
        key = (stage["level"], stage["element"], stage["part"])
        row = rows.setdefault(key, {"level": stage["level"], "element": stage["element"], "part": stage["part"],
                                    "stages": [], "wall_minutes": 0.0, "cost_usd": 0.0, "priced": True})
        label = stage["element"] if stage["element"] in ("temporal", "refinement", "theorem_goal") else stage["command"]
        if label not in row["stages"]:
            row["stages"].append(label)
        if stage.get("ended_at") is not None:
            row["wall_minutes"] += (stage["ended_at"] - stage["started_at"]) / 60
        command = "abstract" if stage["command"] == "revise" else stage["command"]
        if (stage["level"], command, str(stage.get("mode"))) in seen:
            continue  # One usage file per stage, level and mode: counted once, however often it ran.
        seen.add((stage["level"], command, str(stage.get("mode"))))
        work = root
        for child_dir in [part for part in stage["level"].split("/") if part]:
            work = child_root(work, child_dir)
        first, last, cost, priced = _usage(work / OUTPUT_DIR, command, str(stage.get("mode") or "simplify"))
        row["cost_usd"] += cost
        row["priced"] = row["priced"] and priced
        spans.setdefault(key, []).append((first, last))
    every: list[tuple[float | None, float | None]] = []
    for key, row in rows.items():
        row["agent_minutes"] = _span_minutes(spans.get(key, []))
        every += spans.get(key, [])
        row["wall_minutes"] = round(row["wall_minutes"], 1)
        row["cost_usd"] = round(row["cost_usd"], 2)
    levels: dict[str, dict[str, Any]] = {}
    for row in rows.values():
        level = levels.setdefault(row["level"], {"level": row["level"], "parts": [], "gates": {}})
        level["parts"].append(row)
        package = root
        for child_dir in [part for part in row["level"].split("/") if part]:
            package = child_root(package, child_dir)
        result_layer = data.get("result_layer") if not row["level"] else None
        gate = _gate(package / OUTPUT_DIR / PACKAGE_DIR, row["element"], result_layer=result_layer)
        if gate is not None:
            level["gates"][row["element"]] = gate
    total = {"agent_minutes": _span_minutes(every),
             "wall_minutes": round(sum(row["wall_minutes"] for row in rows.values()), 1),
             "cost_usd": round(sum(row["cost_usd"] for row in rows.values()), 2),
             "priced": all(row["priced"] for row in rows.values())}
    return {"pipeline": data.get("pipeline"),
            "sketch": data.get("sketch", "sketch" in (data.get("pipeline") or "").split(",")),
            "proof_goal_counts": data.get("proof_goal_counts", {}),
            "debug": data.get("debug", []), "outcome": data.get("outcome"), "revisions": data.get("revisions"),
            "levels": list(levels.values()), "total": total, "report_session": data.get("report_session"),
            "feedback_session": data.get("feedback_session"),
            **({"tool_problems": data["tool_problems"]} if data.get("tool_problems") else {})}


def _span_minutes(spans: list[tuple[float | None, float | None]]) -> float | None:
    starts = [first for first, _ in spans if first is not None]
    ends = [last for _, last in spans if last is not None]
    return round((max(ends) - min(starts)) / 60, 1) if starts and ends else None


def render_report(found: dict[str, Any]) -> str:
    """`report` as a table, one row per level and part, then the total."""

    def minutes(value: object) -> str:
        return "–" if value is None else f"{value:g} min"

    def cost(row: dict[str, Any]) -> str:
        return f"${row['cost_usd']:.2f}" + ("" if row.get("priced", True) else " (some turns unpriced)")

    lines = [f"pipeline: {found.get('pipeline')}", f"outcome:  {json.dumps(found.get('outcome'))}", "",
             "| level | element | part | stages | agent time | driver wall | cost | result file |",
             "|---|---|---|---|---|---|---|---|"]
    if found.get("sketch"):
        lines.insert(2, "sketches offered")
    if found.get("debug"):
        lines.insert(2, "debug (overrides agent judgement): " + ", ".join(found["debug"]))
    for level in found["levels"]:
        for row in level["parts"]:
            gate = level["gates"].get(row["element"]) if row["part"] != FORWARD else None
            said = "" if gate is None else (
                f"{gate['file']}: " + ("no file" if gate["holds"] is None else "holds" if gate["holds"] else "does not hold")
                + (f" ({gate['proved']}/{gate['goals']})" if "goals" in gate else ""))
            lines.append(f"| {row['level'] or '(target)'} | {row['element']} | {row['part']} | "
                         f"{', '.join(row['stages'])} | {minutes(row['agent_minutes'])} | "
                         f"{minutes(row['wall_minutes'])} | {cost(row)} | {said} |")
    total = found["total"]
    lines.append(f"| **total** | | | | {minutes(total['agent_minutes'])} | {minutes(total['wall_minutes'])} | "
                 f"{cost(total)} | |")
    for target, groups in found.get("proof_goal_counts", {}).items():
        for kind, (proved, declared) in groups.items():
            lines.append(f"{target} {kind}: {proved}/{declared} proved")
    if problems := found.get("tool_problems"):
        lines += ["", "Tool problems recorded during the run", ""]
        lines += [f"- {p['stage']}, {p['goal']} ({p['reason']}). {p['detail']}. Evidence in `{p['evidence']}`."
                  for p in problems]
    for kind in ("report", "feedback"):
        session = found.get(f"{kind}_session")
        if not isinstance(session, dict):
            continue
        spent = session.get("cost_usd")
        lines += ["", f"{kind.capitalize()} session after the run ({session.get('stage')}"
                  + (f" on {session['level']}" if session.get("level") else "")
                  + f", limit {session.get('limit_minutes'):g} min): {(session.get('seconds') or 0) / 60:.1f} min, "
                  + ("cost unknown (some turns unpriced)" if spent is None else f"${spent:.2f}")
                  + "; not in the times or costs above."]
    lines += ["", "Agent time is from the first agent turn to the last; cost is the sum of total_cost_usd, over the "
              "usage files of each part's stages.", "A result file is read as the package holds it; the outcome "
              "above is the driver's verdict."]
    return "\n".join(lines) + "\n"

