# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of trace validation of the controllers (PcmkVerif.Model.Controld.Trace) and of `pcmk-model
validate --model controld`. tests/lean/ControldTraceCheck.lean checks the validator with `#guard` on
traces made from runs of the model and on altered copies, which this runs through lake; the command
line runs as the built pcmk-model."""

from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path
from typing import Any

from testbed import reduce_controld

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


# the kinds of observations that testbed/reduce_controld.py makes beside those of its table
OTHERS = ("start", "cpu", "version", "table", "downs", "fenced", "group", "sent", "got", "fsa-input",
          "timer-popped", "cpu-more", "cpu-less", "vote-done", "join-accepted", "join-finalized",
          "sync-failed", "confirm-taken")


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


def validate(trace: object) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(MODEL), "validate", "--model", "controld"], cwd=ROOT, input=json.dumps(trace),
                          capture_output=True, text=True, check=False)


def started(*more: dict[str, Any]) -> dict[str, Any]:
    """One node whose controller starts."""
    return {"nodes": 1, "sequences": [[{"t": 5, "kind": "start"}, *more],
                                      [{"t": 0, "span": 3, "kind": "boot", "args": [0]}]]}


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class ValidateControld(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "pcmk-model")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_guards(self) -> None:
        result = lake("env", "lean", "tests/lean/ControldTraceCheck.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")

    def test_accepted(self) -> None:
        done = validate(started({"t": 6, "kind": "group", "args": [[], [0]]}))
        self.assertEqual(done.returncode, 0, done.stderr)
        out = json.loads(done.stdout)
        self.assertEqual((out["result"], out["observations"], out["consumed"]), ("accepted", 3, 3))
        self.assertEqual({k: n for k, n in out["transitions"].items() if n},
                         {"boot": 1, "spawn": 1, "join": 1, "deliver": 1})
        # `settles` follows runs without a fault to their end, which a loose run need not have
        self.assertIn("graph-present", out["properties"])
        self.assertNotIn("settles", out["properties"])

    def test_rejected(self) -> None:
        """The answer says where the search stopped: the state and what could happen there."""
        done = validate(started({"t": 6, "kind": "dc-takeover"}))
        self.assertEqual(done.returncode, 0, done.stderr)
        out = json.loads(done.stdout)
        self.assertEqual((out["result"], out["positions"]), ("rejected", [1, 1]))
        self.assertIn({"event": "crash", "args": "0"}, out["enabled"])

    def test_every_kind_of_the_reducer_is_known(self) -> None:
        for kind in (*reduce_controld.LINES, *OTHERS):
            with self.subTest(kind=kind):
                done = validate(started({"t": 6, "kind": kind}))
                self.assertNotIn("unknown kind", done.stderr)

    def test_the_forms_are_those_of_the_reducer(self) -> None:
        values: dict[str, object] = {"n": 7, "i": 0, "w": "x", "s": "x", "o": 0}
        for kind, fields in reduce_controld.FIELDS.items():
            args = [values[how] for _, how in fields]
            with self.subTest(kind=kind):
                self.assertEqual(validate(started({"t": 6, "kind": kind, "args": args})).returncode, 0)
                more = validate(started({"t": 6, "kind": kind, "args": [*args, 0]}))
                self.assertEqual(more.returncode, 2)
                self.assertIn(f"{kind}: its arguments do not have the form", more.stderr)

    def test_errors(self) -> None:
        form = "its arguments do not have the form"
        cases: tuple[tuple[dict[str, Any], str], ...] = (
            ({"kind": "x"}, "unknown kind x"),
            ({"kind": "crash", "args": [0]}, "unknown kind crash on the sequence of a node"),
            ({"kind": "got", "args": [-1]}, "Natural number expected"),
            ({"kind": "got", "args": [1, "vote"]}, form),
            ({"kind": "got", "args": [0, "votes"]}, form),
            ({"kind": "sent", "args": ["some", "vote"]}, form),
            ({"kind": "table", "args": [[0, 0]]}, form),
            ({"kind": "version", "args": [1, 2]}, form),
            ({"kind": "cpu", "args": ["much"]}, form),
            ({"kind": "group", "args": [[], [1]]}, "node 1 is not one of"),
            ({"kind": "vote-won", "span": 2}, "only a fault has a span"))
        for more, message in cases:
            with self.subTest(more=more):
                done = validate(started({"t": 6, **more}))
                self.assertEqual(done.returncode, 2)
                self.assertIn(message, done.stderr)

    def test_errors_of_the_faults(self) -> None:
        for fault, message in (({"kind": "start"}, "unknown kind start on the sequence of the driver"),
                               ({"kind": "crash", "args": [1]}, "crash: its arguments"),
                               ({"kind": "partition", "args": [[0]]}, "partition: its arguments")):
            with self.subTest(fault=fault):
                trace = started()
                trace["sequences"][1].append({"t": 9, **fault})
                done = validate(trace)
                self.assertEqual(done.returncode, 2)
                self.assertIn(message, done.stderr)
