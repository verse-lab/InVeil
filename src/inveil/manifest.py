"""Validation helpers shared by the package manifests (`inference.json`)."""

from __future__ import annotations

from pathlib import Path
from typing import Any, Literal, overload


class ManifestError(ValueError):
    """Raised when a manifest is malformed or names a path outside its package."""


def mapping(value: object, label: str) -> dict[str, Any]:
    if not isinstance(value, dict) or not all(isinstance(key, str) for key in value):
        raise ManifestError(f"{label} must be an object")
    return value


@overload
def relative_file(root: Path, value: object, label: str, *, required: Literal[True] = True) -> Path: ...


@overload
def relative_file(root: Path, value: object, label: str, *, required: Literal[False]) -> Path | None: ...


@overload
def relative_file(root: Path, value: object, label: str, *, required: bool) -> Path | None: ...


def relative_file(root: Path, value: object, label: str, *, required: bool = True) -> Path | None:
    """Resolve a package-relative path, refusing anything that escapes ``root``."""

    if value is None and not required:
        return None
    if not isinstance(value, str) or not value.strip():
        raise ManifestError(f"{label} must be a non-empty relative path")
    candidate = Path(value)
    if candidate.is_absolute() or ".." in candidate.parts:
        raise ManifestError(f"{label} must stay below the package directory")
    resolved = (root / candidate).resolve()
    try:
        resolved.relative_to(root)
    except ValueError as exc:
        raise ManifestError(f"{label} escapes the package directory") from exc
    return resolved
