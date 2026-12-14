"""The trace commands: search, replay, path choices, certification."""

from __future__ import annotations

import argparse
import json

from ..inference import (
    load_inference_manifest,
)
from .common import _emit


def _certify_candidate(args: argparse.Namespace) -> int:
    """`certify-candidate`: `falsification.certify_candidate`, which the
    checker service runs for its trace tools and model concerns."""

    from ..falsification import certify_candidate

    if not args.minutes > 0:
        raise ValueError("--minutes must be positive")
    candidate = json.loads(args.input.read_text(encoding="utf-8"))
    payload = certify_candidate(load_inference_manifest(args.manifest), candidate, minutes=args.minutes)
    _emit(json.dumps(payload, indent=2) + "\n", args.output)
    return 0


def _run_model(args: argparse.Namespace) -> int:
    from ..instance_cfg import read_cfg
    from ..model_run import run_model

    options = json.loads(args.input.read_text(encoding="utf-8")) if args.input else {}
    allowed = {"cfg", "mode", "seed", "pattern", "max_depth", "trace", "encoding"}
    if not isinstance(options, dict) or options.keys() - allowed:
        raise ValueError("--input must hold run options (cfg, mode, seed, pattern, max_depth, trace, encoding)")
    for key, cli_value in (("cfg", read_cfg(args.cfg) if args.cfg else None),
                           ("mode", args.mode), ("max_depth", args.max_depth)):
        if cli_value is not None:
            if key in options:
                raise ValueError(f"give {key} in --input or as a CLI option")
            options[key] = cli_value
    payload = run_model(args.model, support=args.support, invariants=args.invariants, minutes=args.minutes, **options)
    _emit(json.dumps(payload, indent=2) + "\n", args.output)
    return 1 if payload.get("result") == "error" else 0


def _replay_trace(args: argparse.Namespace) -> int:
    from ..inference import recorded_trace, replay_trace

    manifest = load_inference_manifest(args.manifest)
    trace = recorded_trace(json.loads(args.trace.read_text(encoding="utf-8")))
    if trace is None:
        raise ValueError(f"{args.trace} holds no trace")
    payload = replay_trace(manifest, args.check, trace, timeout=args.timeout)
    _emit(json.dumps(payload, indent=2) + "\n", args.output)
    return 0 if payload.get("result") == "replayed" else 1
