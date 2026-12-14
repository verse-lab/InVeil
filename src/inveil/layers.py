"""Invariant layer names, result files and validation, shared by every entry point."""

from __future__ import annotations

import re
from typing import Any

from .manifest import ManifestError, mapping

# Only these layers may establish a protocol or feed a pipeline gate.
LAYER_RESULTS = {"concrete": "concrete-invariant-result.json",
                 "abstract": "abstract-invariant-result.json", "baseline": "baseline-result.json",
                 "ghost": "with-ghost-result.json"}
LAYERS = tuple(LAYER_RESULTS)
RESULT_LAYERS = {result: layer for layer, result in LAYER_RESULTS.items()}


SKETCH_NAME = r"[a-z][a-z0-9_-]{0,31}"
LAYER_PATTERN = rf"^(?:{'|'.join(LAYERS)}|sketch:{SKETCH_NAME})$"


def is_sketch(layer: str) -> bool:
    return layer.startswith("sketch:")


def agent_model(layer: str) -> bool:
    return layer in ("abstract", "ghost") or is_sketch(layer)


def validate_layer(layer: str, *, sketches: bool = True) -> str:
    if layer not in LAYERS and not (sketches and re.fullmatch(rf"sketch:{SKETCH_NAME}", layer)):
        suffix = f" or sketch:<name> (name matches {SKETCH_NAME})" if sketches else ""
        raise ManifestError(f"unknown layer {layer!r}; expected one of {', '.join(LAYERS)}{suffix}")
    return layer


def sketch_sections(data: dict[str, Any]) -> dict[str, Any]:
    # Old packages may still register a retired scratch layer whose files are now absent.
    return {name: section for name, section in mapping(data.get("sketches", {}), "sketches").items()
            if name != "chain-compare"}


def layer_section(data: dict[str, Any], layer: str) -> dict[str, Any]:
    """Resolve a manifest section, refusing malformed and unregistered sketch names."""
    validate_layer(layer)
    section = sketch_sections(data).get(layer[7:]) if is_sketch(layer) else data.get(layer)
    if not isinstance(section, dict):
        raise ManifestError(f"inference.json declares no {layer} layer")
    return section


def layer_sections(data: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {**{name: data[name] for name in LAYERS if isinstance(data.get(name), dict)},
            **{f"sketch:{name}": section for name, section in sketch_sections(data).items()}}


def result_file(layer: str) -> str:
    validate_layer(layer)
    return f"sketch-{layer[7:]}-invariant-result.json" if is_sketch(layer) else LAYER_RESULTS[layer]


def layer_schema(*, default: str | None = None, sketches: bool = True) -> dict[str, Any]:
    schema: dict[str, Any] = {"type": "string", "pattern": LAYER_PATTERN,
                              "description": "concrete, abstract, baseline, ghost, or sketch:<registered name>"}
    if not sketches:
        schema = {"type": "string", "enum": list(LAYERS)}
    if default is not None:
        schema["default"] = default
    return schema
