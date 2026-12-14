"""Execute one Veil source with its separately supplied executable support and instance."""

from __future__ import annotations

import hashlib
import json
import math
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from .falsification import SEARCH_MINUTES, SEARCH_MODES, execute_search, instance_problem, search_pattern_problem
from .inductive import execution_source
from .instance_cfg import SHAPES, instance_terms, qualified
from .lean import VeilRunnerError, VeilTimeoutError
from .lean_policy import agent_source, header_imports
from .refinement_budget import compilation_seconds
from .validation import replay_on_instance

MODEL_SEARCH_MODES = ("bfs", "walk", "bmc")
MODEL_SEARCH_MAX_MINUTES = 45
MODEL_SEARCH_COMPILE_SECONDS = 10 * 60


def model_run_options(mode: object, cfg: object, minutes: object, seed: object, pattern: Any,
                      max_depth: object, trace: Any, encoding: object) -> tuple[str, str]:
    if not isinstance(mode, str) or mode not in (*SEARCH_MODES, "replay"):
        raise ValueError("mode is bfs, walk, guided, bmc or replay")
    maximum = MODEL_SEARCH_MAX_MINUTES if mode in MODEL_SEARCH_MODES else SEARCH_MINUTES[0]
    if (isinstance(minutes, bool) or not isinstance(minutes, (int, float)) or not math.isfinite(minutes)
            or not 0 < minutes <= maximum):
        raise ValueError(f"minutes must be in (0, {maximum:g}]")
    if type(seed) is not int:
        raise ValueError("seed must be an integer")
    if max_depth is not None and mode not in ("bfs", "bmc"):
        raise ValueError(f"max_depth is for bfs and bmc only, not {mode}")
    if max_depth is not None and (type(max_depth) is not int or max_depth < 1):
        raise ValueError("max_depth is a positive integer")
    if problem := search_pattern_problem(mode, pattern, seed):
        raise ValueError(problem)
    if (trace is not None or encoding != "concrete") and mode != "replay":
        raise ValueError("trace and encoding are for replay")
    if mode == "replay" and (not isinstance(trace, dict) or encoding not in ("concrete", "view")):
        raise ValueError("replay needs a JSON trace and encoding concrete or view")
    if mode == "bmc":
        if cfg is not None:
            raise ValueError("BMC chooses its own instance")
        return "{ }", "{ }"
    sorts, theory = instance_terms({} if cfg is None else cfg)
    if problem := instance_problem(sorts, theory, require_fin=False):
        raise ValueError(problem)
    return sorts, theory


def run_model(model: Path, *, support: Path | None = None, invariants: Path | None = None,
              mode: str = "bfs", cfg: object = None, minutes: float = 5, seed: int = 1,
              pattern: Any = None, max_depth: int | None = None,
              trace: Any = None, encoding: str = "concrete", project_root: Path | None = None) -> dict[str, Any]:
    """Run a file on the requested instance and return evidence about those inputs."""
    source = model.read_bytes()
    setup = support.read_bytes() if support is not None else None
    if setup is not None:
        module = re.search(r"(?<![\w.'])veil\s+module\s+([^\s]+)", source.decode("utf-8"))
        cfg = qualified(cfg, setup.decode("utf-8"), module.group(1) if module else None)
    sorts, theory = model_run_options(mode, cfg, minutes, seed, pattern, max_depth, trace, encoding)
    model_text = execution_source(source.decode("utf-8"))
    clause_source = invariants.read_bytes() if invariants is not None else None
    clauses = ""
    if clause_source is not None and invariants is not None:
        clauses = clause_source.decode("utf-8")
        if problems := agent_source(clauses, invariants.name, "invariants"):
            raise ValueError("\n".join(problems))
        # Clause files can carry the same derivation declarations as an invariant check.
        model_text = "import VeilHarness.Derive\n" + model_text
    body = ""
    if setup is not None and support is not None:
        text = setup.decode("utf-8")
        if problems := agent_source(text, support.name, "setup"):
            raise ValueError("\n".join(problems))
        imports, body = header_imports(text)
        if imports:
            model_text = "\n".join(imports) + "\n" + model_text
    with TemporaryDirectory(prefix="inveil-run-model-") as tmp:
        root = Path(tmp)
        staged = root / model.name
        staged.write_text(model_text, encoding="utf-8")
        setup_file = None
        if setup is not None and support is not None:
            setup_file = root / "support" / support.name
            setup_file.parent.mkdir()
            setup_file.write_text(body, encoding="utf-8")
        if mode == "replay":
            try:
                found = replay_on_instance(staged, sorts, theory, trace, setup=setup_file,
                                           timeout=round(minutes * 60), view=encoding == "view",
                                           project_root=project_root, invariants=clauses)
            except VeilTimeoutError:
                found = {"result": "budget_exhausted", "reason": "replay exceeded its budget"}
            except VeilRunnerError as exc:
                found = {"result": "error", "reason": str(exc)}
        else:
            compile_timeout = (min(compilation_seconds(), MODEL_SEARCH_COMPILE_SECONDS)
                               if mode in MODEL_SEARCH_MODES else None)
            found = execute_search(staged, str(model), sorts, theory, mode, minutes=minutes, seed=seed,
                                   pattern=pattern, setup=setup_file, project_root=project_root, clauses=clauses,
                                   max_depth=max_depth, compile_timeout=compile_timeout)
    found.update(mode=mode, model=str(model), model_sha=hashlib.sha256(source).hexdigest())
    if isinstance(found.get("reason"), str) and "Unknown identifier `_root_." in found["reason"]:
        # A cfg reference to a declaration neither the model nor the support file has.
        found["reason"] += (" (a cfg reference names a declaration of the model or of the support file: define it "
                            f"in the support file and pass `support`. {SHAPES})")
    if setup is not None and support is not None:
        found.update(support=str(support), support_sha=hashlib.sha256(setup).hexdigest())
    if clause_source is not None and invariants is not None:
        found.update(invariants=str(invariants), invariants_sha=hashlib.sha256(clause_source).hexdigest())
    if mode == "replay":
        found.setdefault("encoding", encoding)
    if mode != "bmc":
        found.setdefault("instance", {"sorts": sorts, "theory": theory})
    return found


#: The most characters a run_model reply carries; a larger one keeps its whole answer in a file (`bounded`).
REPLY_CHARS = 30_000
#: The most characters one field value takes in a trace summary.
VALUE_CHARS = 200


def _compact(value: Any) -> Any:
    text = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return value if len(text) <= VALUE_CHARS else text[:VALUE_CHARS] + " …"


def _fields(state: Any) -> dict[str, Any]:
    record = state.get("fields") if isinstance(state, dict) else None
    fields = record.get("fields") if isinstance(record, dict) else None
    return ({field["name"]: field.get("value") for field in fields if isinstance(field, dict) and "name" in field}
            if isinstance(fields, list) else {})


def _action(transition: Any) -> Any:
    if isinstance(transition, dict) and "name" in transition:
        args = [f"{arg['name']}={json.dumps(arg.get('value'), ensure_ascii=False)}"
                if isinstance(arg, dict) and "name" in arg else json.dumps(arg, ensure_ascii=False)
                for arg in transition.get("args") or []]
        return " ".join([str(transition["name"]), *args])
    return transition


def trace_summary(trace: dict[str, Any], limit: int) -> dict[str, Any]:
    """``trace`` (a run's ``states``) as its steps: each state's action and the fields it changed (the first
    state's every field), values cut to `VALUE_CHARS`, steps until about ``limit`` characters."""
    states = [state for state in trace.get("states", []) if isinstance(state, dict)]
    steps: list[dict[str, Any]] = []
    previous: dict[str, Any] | None = None
    used = 0
    for state in states:
        fields = _fields(state)
        changed = {name: _compact(value) for name, value in fields.items()
                   if previous is None or previous.get(name) != value}
        step = {"index": state.get("index"), "action": _action(state.get("transition")),
                ("fields" if previous is None else "changed"): changed}
        used += len(json.dumps(step, ensure_ascii=False))
        if steps and used > limit:
            break
        steps.append(step)
        previous = fields
    summary: dict[str, Any] = {"length": len(states), "steps": steps}
    if len(steps) < len(states):
        summary["more_steps"] = len(states) - len(steps)
    return summary


def bounded(answer: dict[str, Any], limit: int = REPLY_CHARS) -> tuple[dict[str, Any], bool]:
    """``answer`` as a reply of at most about ``limit`` characters, and whether it was cut: a witness's copy of
    the trace is dropped, and when the reply is still too large each trace (a value with ``states``) is given as
    its `trace_summary`. The caller keeps the whole answer where the reply says."""
    reply = dict(answer)
    witness = reply.get("witness")
    if isinstance(witness, dict) and witness.get("trace") is not None and witness.get("trace") == reply.get("trace"):
        reply["witness"] = {**witness, "trace": "the same as this reply's trace"}
    if len(json.dumps(reply, ensure_ascii=False)) <= limit:
        return reply, False
    traces = [key for key, value in reply.items() if isinstance(value, dict) and isinstance(value.get("states"), list)]
    witness = reply.get("witness")
    if isinstance(witness, dict) and isinstance((inner := witness.get("trace")), dict) and "states" in inner:
        reply["witness"] = {**witness, "trace": trace_summary(inner, limit // 4)}
    for key in traces:
        reply[key] = {**{k: v for k, v in reply[key].items() if k != "states"},
                      "summary": trace_summary(reply[key], limit // max(2, 2 * len(traces)))}
    return reply, True
