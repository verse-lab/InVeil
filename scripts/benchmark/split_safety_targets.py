#!/usr/bin/env python3
"""Split a multi-property Veil model into one input package per safety target.

A TLAPS-Bench group carries every theorem of its upstream group as a separate
`safety` clause of one model. That is the right shape for recording a
translation, and the wrong shape for admission: `validate-protocol` checks all
declared clauses together, so one false property would sink the whole group,
and a `not_inductive` verdict on the group says nothing about which clause is
the hard one.

So each target gets its own package: the same module, the same actions, the
same assumptions, and exactly one `safety` declaration. Nothing else is
rewritten — the whole point is that the admission verdict is about the original
model, not about a model this script simplified.

    python3 scripts/benchmark/split_safety_targets.py benchmark/TLAPS-Bench/<group>

writes `benchmark/TLAPS-Bench/<group>/targets/<Target>/` for each clause.
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import sys
from pathlib import Path

#: A safety clause opens at column zero; its body is everything indented under
#: it, up to the next column-zero declaration.
_SAFETY = re.compile(r"^safety\s*\[(?P<name>[A-Za-z_][A-Za-z0-9_']*)\]")

INVARIANT_MARKER = "-- INVEIL_INVARIANTS"


class SplitError(RuntimeError):
    pass


def _blocks(lines: list[str]) -> list[tuple[str, int, int]]:
    """Locate each safety clause as ``(name, start, end)`` over ``lines``.

    ``start`` includes the contiguous comment lines directly above the clause,
    which document it and must leave with it. ``end`` is exclusive and swallows
    the blank line that follows, so removing a block leaves no double gap.
    """

    marker = next((i for i, line in enumerate(lines) if line.startswith(INVARIANT_MARKER)), None)
    if marker is None:
        raise SplitError(f"no {INVARIANT_MARKER!r} marker")

    heads = [i for i, line in enumerate(lines) if _SAFETY.match(line)]
    if not heads:
        raise SplitError("model declares no safety clause")
    if any(i > marker for i in heads):
        raise SplitError("a safety clause appears after the invariant splice marker")

    found: list[tuple[str, int, int]] = []
    for position, head in enumerate(heads):
        name = _SAFETY.match(lines[head]).group("name")
        start = head
        while start > 0 and lines[start - 1].startswith("--"):
            start -= 1
        limit = heads[position + 1] if position + 1 < len(heads) else marker
        end = limit
        # Give back the blank lines and the next clause's own comment header.
        while end > head + 1 and (lines[end - 1].strip() == "" or lines[end - 1].startswith("--")):
            end -= 1
        while end < limit and lines[end].strip() == "":
            end += 1
        found.append((name, start, end))
    return found


def _keep_one(lines: list[str], blocks: list[tuple[str, int, int]], target: str) -> str:
    drop: set[int] = set()
    for name, start, end in blocks:
        if name != target:
            drop.update(range(start, end))
    return "".join(line for i, line in enumerate(lines) if i not in drop)


def _manifest(source: dict, *, validation: str | None, target: str) -> dict:
    manifest = {
        "schema": 1,
        "backend": "veil",
        "kind": "inference",
        "concrete": dict(source["concrete"]),
    }
    manifest["concrete"]["model"] = "Concrete.lean"
    if manifest["concrete"].get("setup"):
        manifest["concrete"]["setup"] = "Setup.lean"
    manifest["concrete"]["invariants"] = "concrete-invariants.lean"
    manifest["baseline"] = {"invariants": "baseline-invariants.lean"}
    if validation is not None:
        manifest["validation"] = {"profile": validation}
    upstream = source.get("upstream")
    if isinstance(upstream, dict) and target in upstream.get("units", {}):
        # The package states one clause, so it answers for one proof unit.
        manifest["upstream"] = {**upstream, "units": {target: upstream["units"][target]}}
    return manifest


def _own_validation(package: Path) -> str | None:
    """The profile a previously written target declares itself, if it still
    has it; None for a new target."""

    try:
        existing = json.loads((package / "inference.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    own = (existing.get("validation") or {}).get("profile") if isinstance(existing, dict) else None
    return own if isinstance(own, str) and (package / own).is_file() else None


def split(group: Path, *, out: Path | None = None, only: list[str] | None = None) -> list[Path]:
    group = group.expanduser().resolve()
    manifest_path = group / "inference.json"
    if not manifest_path.is_file():
        raise SplitError(f"no inference.json in {group}")
    source = json.loads(manifest_path.read_text(encoding="utf-8"))
    # The group's model is named after its upstream module; the packages this
    # writes name theirs `Concrete.lean` (any name the manifest gives would do).
    model = group / source["concrete"]["model"]
    if not model.is_file():
        raise SplitError(f"no {model.name} in {group}")

    lines = model.read_text(encoding="utf-8").splitlines(keepends=True)
    blocks = _blocks(lines)
    names = [name for name, _, _ in blocks]
    if len(set(names)) != len(names):
        raise SplitError(f"duplicate safety clause names in {model}")
    wanted = names if not only else only
    unknown = sorted(set(wanted) - set(names))
    if unknown:
        raise SplitError(f"{group.name} has no safety clause named {', '.join(unknown)}")

    destination = out or group / "targets"
    # Admission is recorded in the manifest, not by the presence of a profile
    # file: a group that declares a profile hands it to every target; one that
    # declares none leaves each target's own entry (and profile) as it is.
    declared = (source.get("validation") or {}).get("profile")
    profile = group / declared if declared else None
    if profile is not None and not profile.is_file():
        raise SplitError(f"{manifest_path} declares the profile {declared}, which does not exist")
    # Every target runs the group's executable setup, if it has one.
    setup = group / source["concrete"]["setup"] if source["concrete"].get("setup") else None
    if setup is not None and not setup.is_file():
        raise SplitError(f"{manifest_path} declares the setup {setup.name}, which does not exist")
    written: list[Path] = []
    for target in wanted:
        package = destination / target
        package.mkdir(parents=True, exist_ok=True)
        (package / "Concrete.lean").write_text(_keep_one(lines, blocks, target), encoding="utf-8")
        if setup is not None:
            shutil.copy2(setup, package / "Setup.lean")
        # A target with its own TLC instance (`tlc.cfg`) keeps the profile that checks it.
        if profile is not None and not (package / "tlc.cfg").is_file():
            shutil.copy2(profile, package / "Validate.check.lean")
            validation: str | None = "Validate.check.lean"
        else:
            validation = _own_validation(package)
        (package / "inference.json").write_text(
            json.dumps(_manifest(source, validation=validation, target=target), indent=2)
            + "\n",
            encoding="utf-8",
        )
        written.append(package)
    return written


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", type=Path, nargs="+", help="a TLAPS-Bench group directory")
    parser.add_argument("--out", type=Path, default=None, help="destination (default: <group>/targets)")
    parser.add_argument("--target", action="append", default=None, help="split only this clause")
    args = parser.parse_args(argv)
    if args.target and len(args.group) > 1:
        parser.error("--target applies to a single group")
    for group in args.group:
        try:
            for package in split(group, out=args.out, only=args.target):
                print(package)
        except SplitError as exc:
            print(f"{group}: {exc}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
