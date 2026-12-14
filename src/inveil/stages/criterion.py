"""What a stage with a recorded criterion provides."""

from __future__ import annotations

from pathlib import Path

from ..agents import TurnFiles
from ..review import RecordClient


class CriterionStage:
    """A stage whose judge fixes its checks' criterion between the author's
    first two turns (`driver._criterion_step`): the author's first turn
    writes the models (`models_note`), which must elaborate
    (`models_problem`); the judge chooses the criterion (`criterion_prompt`,
    written to `criterion_path`), which the driver checks
    (`check_criterion`) and records in the checker's ledger
    (`record_criterion`, kind `criterion_kind`); the author's next turn gets
    it (`criterion_follow_up`). A ``revise`` review may set a new one."""

    #: The ledger record kind of the stage's criterion.
    criterion_kind: str
    #: The package file the judge writes it to.
    criterion_file: str
    log_stem: str

    def criterion_path(self, package: Path) -> Path:
        return package / self.criterion_file

    def criterion_files(self, work_dir: Path) -> TurnFiles:
        stem = f"{self.log_stem}-criterion"
        return TurnFiles(log=work_dir / f"{stem}.log", prompt=work_dir / f".{stem}-prompt.md")

    def active_criterion(self, ledger: RecordClient, package: Path) -> dict | None:
        """The current, protected criterion record, or None."""

        found = ledger.records(package, kind=self.criterion_kind)
        return found[0] if found else None

    def renews_criterion(self, revise: bool) -> bool:
        """Whether this run fixes the criterion again although one is recorded."""

        return False

    def criterion_retry(self, package: Path, problem: str) -> str:
        return (f"The criterion in {self.criterion_path(package)} cannot be recorded: {problem}\n\n"
                "Fix it and write the file again.")

    def models_note(self, package: Path) -> str:
        raise NotImplementedError

    def models_problem(self, ledger: RecordClient, package: Path, seconds: float) -> str | None:
        """None when the author's models elaborate; otherwise what is wrong."""
        raise NotImplementedError

    def models_follow_up(self, package: Path, problem: str) -> str:
        raise NotImplementedError

    def criterion_prompt(self, package: Path, name: str, *, minutes: dict[str, float]) -> str:
        raise NotImplementedError

    def check_criterion(self, ledger: RecordClient, package: Path, chosen: dict, seconds: float) -> None:
        """Raise ValueError, with what is wrong, when ``chosen`` cannot be recorded."""
        raise NotImplementedError

    def criterion_notes(self, ledger: RecordClient, package: Path, chosen: dict, seconds: float) -> list[str]:
        """What is wrong with ``chosen`` that does not stop it being recorded:
        the judge sees it once and may fix it or keep it, and it is recorded
        with the criterion (`record_criterion`). None by default."""

        return []

    def criterion_notes_follow_up(self, package: Path, notes: list[str]) -> str:
        listed = "\n".join(f"- {note}" for note in notes)
        return (f"The driver found this in the criterion in {self.criterion_path(package)}:\n\n{listed}\n\n"
                "Fix it in the file, or keep it and say why in its `reason`: it is recorded either way, with "
                "what is still wrong noted for you and the author to see.")

    def record_criterion(self, ledger: RecordClient, package: Path, chosen: dict,
                         notes: list[str] | None = None) -> dict:
        raise NotImplementedError

    def criterion_summary(self, chosen: dict) -> str:
        raise NotImplementedError

    def criterion_follow_up(self, package: Path, recorded: dict) -> str:
        raise NotImplementedError
