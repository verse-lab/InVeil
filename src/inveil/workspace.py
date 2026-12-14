"""Where each target's stage output lives."""

from __future__ import annotations

import os
from pathlib import Path

#: Directory, below a target's root, holding its stage logs and its package.
OUTPUT_DIR = ".inveil"
#: Optional root under which every target gets ``<name>/.inveil``.
RUN_DIR_ENV = "INVEIL_RUN_DIR"
#: Directory, below a target's ``OUTPUT_DIR``, holding the nested target that
#: the first-order lift creates.
LIFTED_DIR = "lifted"
#: Directory, below a target's ``OUTPUT_DIR``, holding the operator's notes
#: (``guidance.md``, ``guidance.<stage>.md``). Agents run with the target's
#: root as their working directory and may write everything under it but
#: this: the driver keeps it out of every sandboxed turn's writes.
OPERATOR_DIR = "operator"
#: File, in a target's ``OUTPUT_DIR``, where a finished run states its outcome:
#: proved, disproved (with the certificate), not_converged, out_of_time or
#: tool_problem.
RUN_OUTCOME = "run-outcome.json"


#: Directory, below a target's ``OUTPUT_DIR``, holding the child target the
#: abstraction creates: an ordinary target whose concrete model is the
#: abstract model.
ABSTRACTED_DIR = "abstracted"
#: The package of a target, below its ``OUTPUT_DIR``.
PACKAGE_DIR = "inference"
#: The child directory of each reduction that creates a child target,
#: below its parent's ``OUTPUT_DIR``.
CHILD_DIRS = {"lift": LIFTED_DIR, "abstract": ABSTRACTED_DIR}


def child_root(root: Path, child_dir: str) -> Path:
    """The child target ``child_dir`` of the target rooted at ``root``: an
    ordinary target, whose concrete model its reduction wrote."""

    return root / OUTPUT_DIR / child_dir


def lifted_root(root: Path) -> Path:
    """The nested target of the target rooted at ``root``: an ordinary target
    whose concrete model is the first-order model of the lift."""

    return child_root(root, LIFTED_DIR)


def package_of(root: Path) -> Path:
    """The package of the target rooted at ``root``."""

    return root / OUTPUT_DIR / PACKAGE_DIR


def child_package(package: Path, child_dir: str) -> Path:
    """The package of the child target ``child_dir`` of the target whose
    package is ``package``."""

    return package_of(child_root(package.parent.parent, child_dir))


def parent_package(package: Path) -> tuple[Path, str] | None:
    """For the package of a child target (``<root>/.inveil/<child dir>/.inveil/inference``),
    its parent's package and the child directory; None for any other path.
    By the path's shape alone: nothing is read."""

    if package.name != PACKAGE_DIR or package.parent.name != OUTPUT_DIR:
        return None
    root = package.parent.parent
    if root.name not in CHILD_DIRS.values() or root.parent.name != OUTPUT_DIR:
        return None
    return root.parent / PACKAGE_DIR, root.name


def level_of(package: Path) -> tuple[Path, tuple[str, ...]]:
    """The outermost package above ``package`` and the child directories from
    it down to ``package`` (none for a package that is no child target)."""

    level: tuple[str, ...] = ()
    while (found := parent_package(package)) is not None:
        package, level = found[0], (found[1], *level)
    return package, level


class Workspace:
    """Maps target names to output directories.

    A lone target is the current directory itself, which is how an arena arm
    is run. Several targets are subdirectories of the current directory, named
    after them. ``INVEIL_RUN_DIR`` (or ``run_dir``) overrides both with
    ``<run dir>/<name>``, so a subset of a batch keeps the batch's layout.
    With ``level``, each target's root is the child target that many child
    directories down instead (`child_root`), wherever the target itself is.
    """

    def __init__(
        self,
        targets: list[str],
        *,
        cwd: Path | None = None,
        opts: dict[str, str | bool] | None = None,
        run_dir: Path | None = None,
        level: tuple[str, ...] = (),
    ) -> None:
        self.targets = list(targets)
        self.cwd = Path(cwd) if cwd is not None else Path.cwd()
        #: Stage-specific settings, such as abstraction's ``revise``.
        self.opts = dict(opts or {})
        configured = run_dir if run_dir is not None else os.environ.get(RUN_DIR_ENV) or None
        self.run_dir = Path(os.path.abspath(self.cwd / configured)) if configured is not None else None
        #: The child directories from each target's own root down to the root this workspace gives.
        self.level = tuple(level)

    @property
    def single(self) -> bool:
        return len(self.targets) == 1

    def base_root(self, name: str) -> Path:
        """The target's own root, ignoring ``level``."""

        if self.run_dir is not None:
            return self.run_dir / name
        return self.cwd if self.single else self.cwd / name

    def target_root(self, name: str) -> Path:
        root = self.base_root(name)
        for child_dir in self.level:
            root = child_root(root, child_dir)
        return root

    def work_dir(self, name: str) -> Path:
        return self.target_root(name) / OUTPUT_DIR

    def operator_dir(self, name: str) -> Path:
        """Where the operator's notes for ``name`` live: ``<root>/.inveil/operator``
        of the target's own root, and below it the level's path (``abstracted/``
        for the abstraction's child target).

        Not the child target's own ``.inveil/``: the outer target's agents work
        in the directory holding it and could write notes there. The target's
        own operator directory is kept read-only in every turn on that target,
        and a turn on the child target cannot write outside the child target at all.
        """

        return self.operator_root(name).joinpath(*self.level)

    def operator_root(self, name: str) -> Path:
        """The operator directory of the target's own root, whatever ``level``
        says: what a sandboxed turn on the target may not write."""

        return self.base_root(name) / OUTPUT_DIR / OPERATOR_DIR
