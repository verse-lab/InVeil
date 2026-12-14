"""Non-destructive installation of the bundled inference skills."""

from __future__ import annotations

import errno
import hashlib
import re
import tempfile
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from .lean import repository_root
from .vc_options import selection_off

SKILLS = (
    "veil-invariant-direct",
    "veil-temporal",
    "veil-theorem-goal",
    # For its agent, when told it may sketch (`--sketch`): small models to try clauses on.
    "veil-sketch",
    # Optional: confirm a verified invariant against the original TLA+ with TLAPS.
    "veil-tlaps-backport",
    "veil-tla-invariant-import",
    # The ghost refinement pipeline (`--pipeline ghost`): level models and their migrations.
    "veil-ghost-refinement",
    "veil-ghost-migration",
    # The refinement chain pipeline (`--pipeline chain`): the chain's steps, then the head's proof.
    "veil-refinement-chain",
)


#: Per skill, the paragraphs that replace its premise-selection blocks when selection is off
#: (``<skill>.md``, one ``<!-- name -->`` section per block). Kept outside ``skills/``, which agents
#: read directly when selection is on: there they would be contradicting instructions.
ALTERNATIVES = Path("src/inveil/skill_alternatives")

#: The rules appendix a skill may carry beside its ``SKILL.md``, generated from
#: the code that enforces the rules (``python -m inveil.lift_rules``).
RULES_FILE = "RULES.md"


class SkillInstallError(ValueError):
    """Raised when a skill destination is occupied by unrelated content."""


@dataclass(frozen=True)
class SkillInstallResult:
    target: Path
    installed: tuple[str, ...]
    existing: tuple[str, ...]

    def to_object(self) -> dict[str, object]:
        return {
            "target": str(self.target),
            "installed": list(self.installed),
            "existing": list(self.existing),
        }


def _render_full_context(content: bytes, sections: dict[str, str]) -> bytes:
    """Replace each premise-selection block with its named paragraph from its ``ALTERNATIVES`` file."""
    def substitute(match: re.Match[str]) -> str:
        return sections.pop(match[1]).rstrip("\n") + "\n"

    return re.sub(r"^<!-- premise-selection: ([\w-]+) -->\n.*?^<!-- /premise-selection -->\n",
                  substitute, content.decode(), flags=re.M | re.S).encode()


@cache
def _full_context_skills(root: Path) -> Path:
    """Publish a complete read-only-to-agents skill tree, with relative references intact.
    The digest gives resumed turns a stable path and concurrent drivers publish atomically."""
    files = {}
    for skill in SKILLS:
        folder = root / "skills" / skill
        alternatives = root / ALTERNATIVES / f"{skill}.md"
        sections = {}
        if alternatives.exists():
            parts = re.split(r"^<!-- ([\w-]+) -->\n", alternatives.read_text(), flags=re.M)
            sections = dict(zip(parts[1::2], parts[2::2], strict=True))
        for path in folder.rglob("*"):
            if not path.is_file():
                continue
            content = path.read_bytes()
            if path.suffix == ".md":
                content = _render_full_context(content, sections)
            files[path.relative_to(root / "skills")] = content
        if sections:
            raise ValueError(f"{alternatives}: unused sections {list(sections)}")
    digest = hashlib.sha256()
    for path, content in sorted(files.items()):
        digest.update(str(path).encode() + b"\0" + hashlib.sha256(content).digest())
    cache = root / ".lake" / "agent-skills"
    destination = cache / digest.hexdigest()
    if not destination.exists():
        cache.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            staged = Path(temporary) / "skills"
            for path, content in files.items():
                output = staged / path
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(content)
            try:
                staged.rename(destination)
            except OSError as exc:
                if exc.errno not in (errno.EEXIST, errno.ENOTEMPTY) or not destination.is_dir():
                    raise
    return destination


def skill_path(name: str) -> Path:
    """The bundled ``SKILL.md`` a stage prompt points its agent at."""

    root = repository_root()
    skills = _full_context_skills(root) if selection_off() else root / "skills"
    path = skills / name / "SKILL.md"
    if name not in SKILLS or not path.is_file():
        raise RuntimeError(f"bundled skill is missing: {path}")
    return path


def install_skills(
    target: Path,
    *,
    source_root: Path | None = None,
) -> SkillInstallResult:
    """Symlink the bundled skills into ``target``, preserving all existing content."""

    root = (source_root or repository_root()).resolve()
    destination_root = target.expanduser().resolve()
    destination_root.mkdir(parents=True, exist_ok=True)
    installed: list[str] = []
    existing: list[str] = []

    for name in SKILLS:
        source = (root / "skills" / name).resolve()
        if not (source / "SKILL.md").is_file():
            raise SkillInstallError(f"missing bundled skill: {source}")

        destination = destination_root / name
        if destination.is_symlink():
            if destination.resolve() == source:
                existing.append(name)
                continue
            raise SkillInstallError(
                f"refusing to replace unrelated skill symlink: {destination}"
            )
        if destination.exists():
            raise SkillInstallError(
                f"refusing to replace existing skill directory: {destination}"
            )

        destination.symlink_to(source, target_is_directory=True)
        installed.append(name)

    return SkillInstallResult(
        target=destination_root,
        installed=tuple(installed),
        existing=tuple(existing),
    )
