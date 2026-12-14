"""Unit tests for the post-run Safety export. No model or Lean process is needed."""

from __future__ import annotations

import contextlib
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

from inveil.checker_server import role_tools
from inveil.inductive import text_digest
from inveil.pipeline import run
from inveil.pipeline import safety_export as safety
from inveil.workspace import Workspace, package_of


class TestSafetyExport(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.package = package_of(self.root)
        self.package.mkdir(parents=True)
        self.model = self.package / "Model.lean"
        self.model.write_text(
            "veil module SampleConcrete\nsafety [safe] True\n#gen_spec\nend SampleConcrete\n"
        )
        (self.package / "inference.json").write_text(
            json.dumps(
                {
                    "schema": 1,
                    "backend": "veil",
                    "kind": "inference",
                    "concrete": {
                        "module": "SampleConcrete",
                        "model": "Model.lean",
                        "invariants": "concrete.lean",
                    },
                    "baseline": {"invariants": "baseline.lean"},
                }
            )
        )
        self.ledger = Mock()
        self.recipe = {"run": [], "rungs": {"Start\0safe": [{"tag": "ra"}]}}
        self.ledger.client.call.return_value = self.recipe
        self.output = self.root / "Proofs/Sample"

    def test_baseline_reads_driver_only_tool(self):
        self.assertNotIn("safety_premises", role_tools("author"))
        self.assertIn("safety_premises", role_tools("driver"))
        proof = safety.prepare(self.root, "baseline", self.ledger)
        self.assertEqual(proof.name, "Sample")
        self.assertEqual(proof.layer, "baseline")
        self.assertEqual(json.loads(proof.premises), self.recipe)
        self.ledger.client.call.assert_called_once_with(
            self.package, "driver", "safety_premises", {"layer": "baseline"}
        )

    def test_exact_chain_selection(self):
        saved = self.package / "chain/store/certificate/rungs.json"
        saved.parent.mkdir(parents=True)
        encoded = json.dumps(self.recipe, sort_keys=True)
        saved.write_text(encoded)
        (self.package / "with-chain-result.json").write_text(
            json.dumps(
                {
                    "accepted": True,
                    "certificate": {"rungs_sha": text_digest(encoded)},
                }
            )
        )
        proof = safety.prepare(self.root, "chain", self.ledger)
        self.assertEqual(proof.layer, "sketch:chain")
        self.assertEqual(proof.premises, encoded)
        saved.write_text("{}")
        with self.assertRaisesRegex(ValueError, "certificate"):
            safety.prepare(self.root, "chain", self.ledger)
        self.ledger.client.call.assert_not_called()

    def test_no_safety_or_other_layer(self):
        self.assertIsNone(safety.prepare(self.root, "unsupported", self.ledger))
        self.model.write_text(
            "veil module SampleConcrete\n/-\nsafety [removed] True\n-/\nend SampleConcrete\n"
        )
        self.assertIsNone(safety.prepare(self.root, "baseline", self.ledger))
        self.ledger.client.call.assert_not_called()

    def fake_command(self, argv, *, audit=None, **kwargs):
        directory = Path(argv[argv.index("--out") + 1])
        self.assertEqual(argv[argv.index("--layer") + 1], "baseline")
        self.assertEqual(
            json.loads(Path(argv[argv.index("--premises") + 1]).read_text()),
            self.recipe,
        )
        self.assertEqual(directory.name, "Sample")
        self.assertEqual(directory.parent.name, "Proofs")
        (directory / "Steps").mkdir(parents=True)
        for f in [
            "Original.lean",
            "Safety.lean",
            "Steps/Check.lean",
            "V2.lean",
            "Premises.json",
            "Safety.olean",
            "debug.log",
        ]:
            (directory / f).write_text("fresh")
        checked = {
            "kind": "chain_audit",
            "theorem": "SampleSafety",
            "accepted": True,
            "rejected": [],
        }
        checked.update(audit or {})
        summary = {"accepted": True, "theorem": "SampleSafety", "audit": checked}
        return subprocess.CompletedProcess(
            argv, 0, stdout=json.dumps(summary) + "\n", stderr=""
        )

    def test_only_publish_checked_sources(self):
        with patch.object(safety, "run_command", self.fake_command):
            proof = safety.prepare(self.root, "baseline", self.ledger)
            self.assertEqual(safety.export(proof), self.output / "Safety.lean")
        self.assertEqual(
            sorted(f.name for f in self.output.rglob("*") if f.is_file()),
            ["Check.lean", "Original.lean", "Premises.json", "Safety.lean", "V2.lean"],
        )

    def test_rejected_export_does_not_touch_previous_proof(self):
        self.output.mkdir(parents=True)
        final = self.output / "Safety.lean"
        final.write_text("previous")
        proof = safety.prepare(self.root, "baseline", self.ledger)
        for bad in [
            {"accepted": False},
            {"rejected": ["sorryAx"]},
            {"theorem": "Other"},
            {"unchecked": "bad"},
        ]:
            with (
                self.subTest(audit=bad),
                patch.object(
                    safety,
                    "run_command",
                    lambda *a, issue=bad, **kw: self.fake_command(
                        *a, audit=issue, **kw
                    ),
                ),
            ):
                with self.assertRaisesRegex(ValueError, "audit"):
                    safety.export(proof)
                self.assertEqual(final.read_text(), "previous")

    def test_proofs_symlink_refused(self):
        other = self.root / "other"
        other.mkdir()
        (self.root / "Proofs").symlink_to(other)
        with (
            patch.object(safety, "run_command", self.fake_command),
            self.assertRaises(OSError),
        ):
            safety.export(safety.prepare(self.root, "baseline", self.ledger))
        self.assertFalse(list(other.iterdir()))

    def test_original_verdict_is_preserved_on_export_failure(self):
        record = Mock()
        proof = safety.prepare(self.root, "baseline", self.ledger)

        def infer(argv, *, run):
            run.update(
                outer=Workspace(["sample"], cwd=self.root),
                targets=["sample"],
                record=record,
                safety_exports={"sample": proof},
            )
            return 0

        with (
            patch.object(run, "_infer_chain", infer),
            patch.object(run, "_write_outcome") as write,
            patch.object(safety, "export", side_effect=ValueError("failed audit")),
        ):
            self.assertEqual(run._infer_run([]), 1)
        record.finish.assert_called_once_with(
            {"sample": "proved"}, result_layers={"sample": "baseline"}
        )
        write.assert_called_once_with(self.root / ".inveil", "proved", {"exit_code": 0})

    def run_after_inference(self, code):
        with (
            patch.dict(os.environ, {"INVEIL_RUN_DIR": str(self.root.parent)}),
            patch.object(run, "_record_problems", return_value=True),
            patch.object(
                run, "_chain_session", return_value=contextlib.nullcontext(self.ledger)
            ),
            patch.object(
                run.run_budget, "scope", return_value=contextlib.nullcontext()
            ),
            patch.object(run, "outcome_path", return_value=self.root / "outcome"),
            patch.object(run, "_write_outcome"),
            patch.object(run, "RunRecord", return_value=Mock(data={})),
            patch.object(run.Chain, "run", return_value=code),
        ):
            return run._infer_run(
                ["--pipeline", "direct", "--no-report", self.root.name]
            )

    def test_successful_run_exports_without_another_agent(self):
        with patch.object(safety, "run_command", self.fake_command):
            self.assertEqual(self.run_after_inference(0), 0)
        self.assertTrue((self.output / "Safety.lean").is_file())

    def test_failing_run_does_not_publish(self):
        with patch.object(safety, "run_command") as command:
            self.assertEqual(self.run_after_inference(1), 1)
        command.assert_not_called()
        self.ledger.client.call.assert_not_called()
        self.assertFalse(self.output.exists())

    def test_ghost_stages_the_original_and_an_erasure_proof(self):
        from inveil.pipeline.ghost_export import stage_ghost

        manifest = self.package / "inference.json"
        data = json.loads(manifest.read_text())
        data["ghost"] = {
            "module": "SampleConcrete",
            "model": "Ghost.lean",
            "invariants": "added.lean",
        }
        manifest.write_text(json.dumps(data))
        (self.package / "Ghost.lean").write_text(
            self.model.read_text().replace(
                "safety [safe]", "individual traceCount : Int\nsafety [safe]"
            )
        )
        (self.package / "added.lean").write_text("invariant [recorded] traceCount ≥ 0")
        staging = self.root / "staging"
        staging.mkdir()
        proof = safety.prepare(self.root, "ghost", self.ledger)
        self.assertEqual(proof.layer, "ghost")
        self.ledger.client.call.assert_called_once_with(
            self.package, "driver", "safety_premises", {"layer": "ghost"}
        )
        stage_ghost(self.package, staging, proof.name)
        store = staging / "chain/store"
        self.assertNotIn("traceCount", (store / "v0/Sample_v0.lean").read_text())
        self.assertIn("traceCount", (store / "v1/Sample_v1.lean").read_text())
        step = (store / "steps/AddGhostState.lean").read_text()
        self.assertIn("#chain_ghost AddGhostState : Sample_v0 => Sample_v1", step)
        self.assertIn("preserve [safe] from [safe]", step)
        self.assertEqual(json.loads(manifest.read_text()), data)
