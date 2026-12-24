# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the explorer (PcmkVerif.Model.Explore) and of `pcmk-model explore`. The explorer is
Lean code: tests/lean/ExploreCheck.lean checks it on small systems with `#guard`, which this
runs through lake, and the command line runs as the built pcmk-model."""

from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


def model(*args: str, stdin: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(MODEL), *args], cwd=ROOT, input=stdin, capture_output=True, text=True,
                          check=False)


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class Explore(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "pcmk-model")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_guards(self) -> None:
        result = lake("env", "lean", "tests/lean/ExploreCheck.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")

    def test_usage_errors(self) -> None:
        for args, reason in [
            ([], "--model is required"),
            (["--model", "nope"], "--bounds is required"),
            (["--model", "nope", "--bounds", "{}"], "unknown model nope"),
            (["--model", "nope", "--bounds", "{}", "--max-states", "x"], "not a natural number"),
            (["--model", "nope", "--bounds", "{}", "--bogus"], "unexpected argument --bogus"),
            (["--bounds", "{}", "--model"], "--model needs a value"),
        ]:
            with self.subTest(args=args):
                result = model("explore", *args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(reason, result.stderr)
                self.assertIn("usage: pcmk-model explore", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_cib(self) -> None:
        """The CIB model: its bounds, defaults included, and its output."""
        result = model("explore", "--model", "cib", "--bounds",
                       '{"nodes": 2, "modifies": 1, "depth": 6, "faults": {"partition": 1}}')
        defaults = json.loads(result.stdout)["bounds"]
        self.assertEqual(defaults["config_keys"], 1)
        self.assertEqual(defaults["status_keys"], 1)
        self.assertEqual(defaults["pings"], 1)
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual(out["model"], "cib")
        self.assertEqual(out["properties"], ["agreement", "join-highest", "not-rolled-back",
                                             "converges"])
        self.assertEqual(out["bounds"], {
            "nodes": 2, "config_keys": 1, "status_keys": 1, "modifies": 1, "replaces": 0,
            "pings": 1, "depth": 6, "faults": {"delay": 1, "partition": 1}})
        self.assertTrue(out["complete"])
        # Every key echoed from its own value.
        given = {"nodes": 1, "config_keys": 2, "status_keys": 0, "modifies": 3, "replaces": 4,
                 "pings": 5, "depth": 1, "faults": {"delay": 1, "crash-reboot": 6,
                                                    "partition": 7}}
        result = model("explore", "--model", "cib", "--bounds", json.dumps(given))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["bounds"], given)
        result = model("explore", "--model", "cib", "--bounds",
                       '{"nodes": 2, "modifies": 1, "depth": 6, "faults": {"partition": 1}}')
        out = json.loads(result.stdout)
        self.assertEqual(out["violations"], 0)
        self.assertGreater(out["applicable"]["agreement"], 0)
        self.assertIn("join-highest", out["applicable"])
        # Join-highest judges copies by a node other than the DC: one restarted from its disk.
        result = model("explore", "--model", "cib", "--bounds", json.dumps(
            {"nodes": 2, "modifies": 1, "pings": 0, "depth": 9, "faults": {"crash-reboot": 1}}))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertGreater(json.loads(result.stdout)["applicable"]["join-highest"], 0)
        # One property alone; a budget of crashes adds states.
        counts = []
        for faults in ({}, {"crash-reboot": 1}):
            result = model("explore", "--model", "cib", "--properties", "join-highest",
                           "--bounds", json.dumps({"nodes": 2, "modifies": 0, "pings": 0,
                                                   "depth": 4, "faults": faults}))
            self.assertEqual(result.returncode, 0, result.stderr)
            out = json.loads(result.stdout)
            self.assertEqual(list(out["applicable"]), ["join-highest"])
            counts.append(out["states"])
        self.assertEqual(counts[0], 1)
        self.assertGreater(counts[1], counts[0])
        for bounds, reason in [
            ('{"bogus": 1}', "unknown key bogus"),
            ('{"faults": {"hang": 1}}', "unknown fault hang"),
            ('{"faults": {"delay": 2}}', "faults.delay may only be 1"),
            ('{"faults": 1}', "faults must be an object"),
            ('{"nodes": -1}', "nodes must be a natural number"),
        ]:
            with self.subTest(bounds=bounds):
                result = model("explore", "--model", "cib", "--bounds", bounds)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(reason, result.stderr)

    def test_other_commands(self) -> None:
        self.assertEqual(model("--bogus").returncode, 2)
        version = model("--version")
        self.assertEqual(version.returncode, 0)
        self.assertIn("Pacemaker-2.1.11", version.stdout)
        # The requests of the differential tests still work.
        answer = model(stdin='{"op": "add_scores", "input": {"a": 1, "b": 2}}\n')
        self.assertEqual([json.loads(line) for line in answer.stdout.splitlines()], [{"ok": 3}])
        unknown = model(stdin='{"op": "nope", "input": {}}\n')
        self.assertEqual(json.loads(unknown.stdout), {"unsupported": "unknown operation: nope"})
