"""Command limits and Lake options for the replay script."""

import runpy
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[2]


class TestReplayTimeout(unittest.TestCase):
    def setUp(self):
        with patch.object(sys, "path", sys.path.copy()):
            self.replay = runpy.run_path(str(ROOT / "scripts/replay"))

    def test_command_limits(self):
        main = self.replay["main"]
        for suite, name, option, expected in [
            ("proofs", "lock-chain", [], 14400),
            ("proofs", "lock-chain", ["--timeout", "60"], 60),
            ("tlaps", "lock", [], 3600),
        ]:
            with self.subTest(suite=suite, option=option):
                check = "check_inveil" if suite == "proofs" else "check_tlaps"
                runner = Mock()
                with (
                    patch.object(sys, "argv", ["replay", suite, name, *option]),
                    patch.dict(main.__globals__, {check: runner}),
                ):
                    self.assertEqual(main(), 0)
                self.assertEqual(runner.call_args.args[-1], expected)

    def test_replay_config_tracks_the_project(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for contents in ["first", "second"]:
                (root / "lakefile.lean").write_text(contents)
                path = self.replay["replay_lakefile"](root)
                self.assertNotEqual(path.name, "lakefile.lean")
                self.assertEqual((root / path).read_text(), contents)

    def test_both_lean_commands_enable_replay(self):
        folder = ROOT / "results/TLAPS-Bench/proofs/ticket-lock"
        config = ".lake/InVeilReplay.lean"
        with (
            patch("subprocess.run", return_value=Mock(returncode=0)) as run,
            patch.dict(self.replay["check_inveil"].__globals__, {"replay_lakefile": lambda _: config}),
        ):
            self.replay["check_inveil"](
                "ticket-lock",
                str((folder / "Safety.lean").relative_to(ROOT)),
                [folder / "Liveness.lean"],
                60,
            )
        self.assertEqual(
            [c.args[0][:5] for c in run.call_args_list],
            [["lake", "-Kreplay=true", "-f", config, cmd] for cmd in ("build", "lean")],
        )
        self.assertEqual([c.kwargs["timeout"] for c in run.call_args_list], [60, 60])
