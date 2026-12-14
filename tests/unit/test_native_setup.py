"""The setup command and inference must agree on the native build cache."""

import io
import os
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from inveil import cli, simulation
from inveil.commands import admin


class TestNativeSetup(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.obj = self.root / ".lake/build/ir/VeilRefinement/Native.c.o.export"
        self.obj.parent.mkdir(parents=True)
        self.obj.write_bytes(b"original")
        stack.enter_context(patch.dict(os.environ, {
            simulation.BUILD_DIR_ENV: "", simulation.SCRATCH_BUILD_ENV: "", simulation.NATIVE_ENV: "native",
        }))
        stack.enter_context(patch.object(admin, "repository_root", return_value=self.root))
        self.probe = stack.enter_context(patch.object(simulation, "prepare_native"))

    def setup_command(self, mode, verdict="no_violation_found"):
        self.probe.return_value = simulation.RefinementCheckResult(
            "ProbeRefinement", {"result": verdict, "execution": {"mode": mode}}, "", ""
        )
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            return cli.main(["native-setup"])

    def test_setup_is_reused_until_objects_change(self):
        self.assertEqual(self.setup_command("native"), 0)
        self.assertIsNone(simulation.warm_native(self.root))
        self.assertEqual(self.probe.call_count, 1)
        self.obj.write_bytes(b"rebuilt")
        self.assertIsNone(simulation.warm_native(self.root))
        self.assertIsNone(simulation.warm_native(self.root))
        self.assertEqual(self.probe.call_count, 2)

    def test_interpreted_or_failed_probe_does_not_prime_cache(self):
        for mode, verdict in [("interpreted", "no_violation_found"), ("native", "error")]:
            with self.subTest(mode=mode):
                self.probe.reset_mock()
                self.assertEqual(self.setup_command(mode, verdict), 1)
                self.assertIsNotNone(simulation.warm_native(self.root))
                self.assertEqual(self.probe.call_count, 2)
