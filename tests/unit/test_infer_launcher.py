"""Exercise scripts/infer without starting an agent."""

import contextlib
import io
import os
import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
LOCK = ROOT / "benchmark/TLAPS-Bench/tlaplus_examples_locks_auxiliary_vars/Lock"


class TestInferLauncher(unittest.TestCase):
    def setUp(self):
        self.main = runpy.run_path(str(ROOT / "scripts/infer"))["main"]
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.output = Path(temp.name).resolve() / "run"
        self.args = [str(LOCK), "--output", str(self.output)]

    def test_forward_run_options(self):
        flags = ["--total-minutes", "8", "--retries", "0", "--effort=max", "--no-report"]
        with patch.dict(os.environ), patch("os.chdir") as chdir, patch("os.execv") as execute:
            self.main([str(LOCK), *flags, "--output", str(self.output)])
        chdir.assert_called_once_with(self.output)
        execute.assert_called_once_with(ROOT / "inveil", ["inveil", "run", *flags])

    def test_prepare_only(self):
        with patch("os.execv") as execute:
            self.main([*self.args, "--prepare-only"])
        execute.assert_not_called()
        self.assertTrue((self.output / ".inveil/inference/inference.json").is_file())

    def test_invalid_options_fail_before_preparation(self):
        for extra, message in [
            (["--", "--total-minutes", "8"], "standalone '--'"),
            (["--prepare-only", "--retries", "0"], "cannot be used with --prepare-only"),
            (["second.lean"], "unexpected argument"),
        ]:
            stderr = io.StringIO()
            with self.subTest(extra=extra), patch.dict(os.environ), patch("os.chdir"), patch("os.execv"):
                with contextlib.redirect_stderr(stderr), self.assertRaises(SystemExit) as error:
                    self.main([*self.args, *extra])
                self.assertEqual(error.exception.code, 2)
                self.assertIn(message, stderr.getvalue())
                self.assertFalse(self.output.exists())
