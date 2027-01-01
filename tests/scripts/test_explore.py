# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of explore/run.py, with a stand-in for pcmk-model that prints a fixed result, and
explorations by the built pcmk-model."""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import stat
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from explore import run

ROOT = Path(__file__).resolve().parents[2]

RESULT: dict[str, Any] = {
    "model": "toy",
    "bounds": {"depth": 3},
    "properties": ["p", "q"],
    "max_states": 100,
    "states": 5,
    "complete": True,
    "exhausted": True,
    "violations": 1,
    "counterexamples": [{"property": "q", "start": 0, "events": ["a", "b"], "last": 2}],
    "applicable": {"p": 5, "q": 3},
}


def violated(result: dict[str, Any]) -> dict[str, int]:
    """The properties with a counterexample, and its number of steps."""
    return {c["property"]: len(c["events"]) for c in result["counterexamples"]}


class Explore(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)

    def fake(self, result: dict[str, Any] | None, status: int = 0) -> Path:
        """A stand-in for pcmk-model that records its arguments and prints `result`."""
        exe = self.dir / "pcmk-model"
        out = json.dumps(result) if result is not None else ""
        exe.write_text(
            "#!/bin/sh\n"
            f'printf "%s\\n" "$@" > "{self.dir}/args"\n'
            f"cat <<'EOF'\n{out}\nEOF\n"
            f'echo "usage problem" >&2\nexit {status}\n',
            encoding="utf-8",
        )
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
        return exe

    def main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = run.main(list(argv))
        return rc, out.getvalue(), err.getvalue()

    def explored(self, model: str, bounds: dict[str, Any]) -> tuple[int, dict[str, Any]]:
        """An exploration by the built pcmk-model: the exit status and the result."""
        rc, _, err = self.main(model, "--bounds", json.dumps(bounds), "--out", str(self.dir / "o"))
        self.assertIn(rc, (0, 1), err)  # else there is no result, or that of the exploration before
        result: dict[str, Any] = json.loads((self.dir / "o" / "result.json").read_text())
        return rc, result

    def assertHolds(self, result: dict[str, Any], *names: str) -> None:
        """Each property holds, and applies to something."""
        for name in names:
            self.assertNotIn(name, violated(result))
            self.assertGreater(result["applicable"][name], 0, name)

    def test_summary_out_and_status(self) -> None:
        exe = self.fake(RESULT)
        rc, out, _ = self.main("toy", "--bounds", '{"depth": 3}', "--properties", "p,q",
                               "--max-states", "100", "--out", str(self.dir / "o"),
                               "--pcmk-model", str(exe))
        self.assertEqual(rc, 1)  # a violation
        self.assertIn("5 states, complete=True, exhausted=True, violations=1", out)
        self.assertIn("p: holds, applies to 5", out)
        self.assertIn("q: violated (2 steps), applies to 3", out)
        args = (self.dir / "args").read_text().split("\n")
        self.assertEqual(args[:9], ["explore", "--model", "toy", "--bounds", '{"depth": 3}',
                                    "--properties", "p,q", "--max-states", "100"])
        self.assertEqual(json.loads((self.dir / "o" / "result.json").read_text()), RESULT)
        self.assertEqual(json.loads((self.dir / "o" / "q.json").read_text()),
                         RESULT["counterexamples"][0])
        self.assertFalse((self.dir / "o" / "p.json").exists())

    def test_clean_and_incomplete(self) -> None:
        clean = {**RESULT, "violations": 0, "counterexamples": []}
        self.assertEqual(self.main("toy", "--bounds", "{}", "--pcmk-model", str(self.fake(clean)))[0], 0)
        incomplete = {**clean, "complete": False, "exhausted": False}
        self.assertEqual(
            self.main("toy", "--bounds", "{}", "--pcmk-model", str(self.fake(incomplete)))[0], 1)

    def test_errors(self) -> None:
        rc, _, err = self.main("toy", "--bounds", "{}", "--pcmk-model", str(self.fake(None, 2)))
        self.assertEqual(rc, 2)
        self.assertIn("usage problem", err)
        rc, _, err = self.main("toy", "--bounds", "{}", "--pcmk-model", str(self.dir / "none"))
        self.assertEqual(rc, 2)
        self.assertIn("not found", err)
        rc, _, err = self.main("toy", "--bounds", "{}", "--campaign", str(self.dir / "c.json"))
        self.assertEqual(rc, 2)
        self.assertIn("needs --area and at least one --target", err)

    def test_campaign(self) -> None:
        exe = self.fake(RESULT)
        path = self.dir / "c.json"
        with mock.patch.object(run, "campaign_commit", return_value="a" * 40):
            rc, _, _ = self.main("toy", "--bounds", '{"depth": 3}', "--campaign", str(path),
                                 "--area", "toys", "--target", "toys/q", "--target", "toys/p",
                                 "--image", "tag", "--pcmk-model", str(exe))
        self.assertEqual(rc, 1)
        record = json.loads(path.read_text())
        self.assertEqual(record["kind"], "explore")
        self.assertEqual(record["targets"], ["toys/p", "toys/q"])
        self.assertEqual(record["commit"], "a" * 40)
        self.assertEqual(record["image"], "tag")
        self.assertEqual(record["params"], {"model": "toy", "properties": ["p", "q"],
                                            "bounds": {"depth": 3}, "max_states": 100})
        self.assertEqual(record["result"], {"states": 5, "complete": True, "exhausted": True,
                                            "violations": 1, "applicable": {"p": 5, "q": 3}})
        with mock.patch.object(run, "campaign_commit", side_effect=ValueError("dirty")):
            rc, _, err = self.main("toy", "--bounds", "{}", "--campaign", str(path), "--area", "a",
                                   "--target", "a/t", "--pcmk-model", str(exe))
        self.assertEqual(rc, 2)
        self.assertIn("--campaign: dirty", err)

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_cib(self) -> None:
        """The built model of the CIB: a small exploration that is complete."""
        rc, result = self.explored("cib", {"nodes": 2, "modifies": 1, "depth": 6, "faults": {"partition": 1}})
        self.assertEqual((rc, result["complete"], result["violations"]), (0, True, 0))
        self.assertHolds(result, "agreement")
        # A node that restarts from an older disk is asked for its CIB (the type of faults-303).
        # The DC's best offer, kept from the join before, is older than the CIB the DC holds,
        # and a node that applied a change after restarting outbids it.
        rc, result = self.explored("cib", {"nodes": 2, "modifies": 2, "pings": 0, "depth": 12,
                                           "faults": {"crash-reboot": 1}})
        self.assertEqual(rc, 1)
        self.assertEqual(violated(result).get("join-highest"), 12)

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_attrd(self) -> None:
        """The built model: a small exploration that is complete and exhausted."""
        rc, result = self.explored("attrd", {"nodes": 2, "client_ops": 1, "depth": 8})
        self.assertEqual((rc, result["complete"], result["exhausted"], result["violations"]), (0, True, True, 0))
        self.assertHolds(result, "agreement")

        def states(**bounds: int) -> int:
            rc, result = self.explored("attrd", {"nodes": 1, **bounds})
            self.assertEqual(rc, 0)
            return int(result["states"])

        # `delay_ops` adds requests that change the write delay (and their delays).
        self.assertEqual(states(client_ops=0, delay_ops=0, depth=2), 1)
        self.assertGreater(states(client_ops=0, delay_ops=1, depth=2), 1)
        # `give_ups` adds waiting clients that close their connections.
        self.assertGreater(states(client_ops=1, give_ups=1, depth=3), states(client_ops=1, give_ups=0, depth=3))

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_controld(self) -> None:
        """The built model of the controllers: explorations that reach every state of two nodes."""
        # Without a fault, a cluster that has settled stays as it is: one state for each DC and each
        # order of the processor times.
        rc, result = self.explored("controld", {"nodes": 2, "depth": 5})
        self.assertEqual((rc, result["states"], result["complete"], result["exhausted"], result["violations"]),
                         (0, 6, True, True, 0))
        # A cold start, in which the controller that started later may have used more processor time.
        rc, result = self.explored("controld", {"nodes": 2, "depth": 600, "cold": 1, "joint_views": 1})
        self.assertEqual((rc, result["complete"], result["exhausted"]), (1, True, True))
        self.assertEqual(violated(result), {"longest-running": 36})
        self.assertHolds(result, "one-dc", "dc-recorded", "expect-one-dc", "all-counted", "settles",
                         "graph-present", "in-fuel")

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_controld_resource(self) -> None:
        """The built model with a resource, which a client has moved twice."""
        bounds = {"nodes": 2, "depth": 600, "joint_views": 1, "resource": 1, "transitions": 2, "moves": 2}
        rc, result = self.explored("controld", bounds)
        self.assertEqual((rc, result["exhausted"], result["violations"]), (0, True, 0))
        for name in ("expect-not-active-twice", "expect-orders-current", "expect-result-own",
                     "expect-record-current", "expect-transition-ends", "probed-first", "history-tells-last"):
            self.assertGreater(result["applicable"][name], 0, name)
        # If the time for an operation may be up at any moment, a start that waits for the metadata of the
        # agent begins after the stop that was ordered later.
        rc, result = self.explored("controld", {**bounds, "early_timers": 1})
        self.assertEqual((rc, result["exhausted"]), (1, True))
        self.assertEqual(violated(result), {"expect-not-active-twice": 10})
        self.assertGreater(result["applicable"]["silence-fails"], 0)
        # Without a resource, none of these properties applies.
        rc, result = self.explored("controld", {"nodes": 2, "depth": 5})
        self.assertEqual(result["applicable"]["expect-not-active-twice"], 0)

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_controld_fencing(self) -> None:
        """The built model where nodes are fenced, and what the bounds of that refuse."""
        bounds = {"nodes": 2, "depth": 600, "joint_views": 1, "resource": 1, "fencing": 1, "two_node": 1}
        # Nobody has a node fenced, until a client does.
        states = []
        for more in ({}, {"stays_off": 1, "fence_requests": 1},
                     {"stays_off": 1, "fence_requests": 1, "late_news": 1}):
            rc, result = self.explored("controld", {**bounds, **more})
            self.assertEqual((rc, result["exhausted"], result["violations"]), (0, True, 0), more)
            states.append(result["states"])
        self.assertEqual(states[0], 12)
        self.assertEqual(states, sorted(set(states)))
        # A failure is a budget of its own, and a node that was fenced may come back.
        for more in ({"fence_requests": 1, "fence_failures": 1, "stays_off": 1}, {"fence_requests": 1}):
            rc, result = self.explored("controld", {**bounds, "depth": 6, **more})
            self.assertEqual(rc, 0, more)
            self.assertGreater(result["states"], 12, more)
        for bad in ({"resource": 0}, {"fencing": 2}, {"two_node": 2}, {"stays_off": 2}, {"fence_attempts": 0},
                    {"nodes": 3}, {"fencing": 0, "fence_requests": 1}, {"fencing": 0, "fence_attempts": 1},
                    {"fencing": 0, "stays_off": 1}, {"fencing": 0, "late_news": 1}):
            rc, _, err = self.main("controld", "--bounds", json.dumps({**bounds, **bad}))
            self.assertEqual(rc, 2, bad)
            self.assertIn("bounds: ", err)

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_controld_bounds(self) -> None:
        """What the bounds of the controllers' model refuse, and that each budget adds states."""
        for bad in ('{"faults": {"hang": 1}}', '{"cold": 2}', '{"joint_views": 2}',
                    '{"client_ops": 1}', '{"faults": {"delay": 2}}', '{"faults": 1}', '[]'):
            rc, _, err = self.main("controld", "--bounds", bad)
            self.assertEqual(rc, 2, bad)
            self.assertIn("bounds: ", err)
        for budget in ({"transitions": 1}, {"cpu_ticks": 1}, {"changes": 1},
                       {"faults": {"partition": 1}}, {"faults": {"crash-reboot": 1}},
                       {"faults": {"daemon-crash": 1, "delay": 1}}):
            rc, result = self.explored("controld", {"nodes": 2, "depth": 1, **budget})
            self.assertEqual(rc, 0, budget)
            self.assertGreater(result["states"], 6, budget)
