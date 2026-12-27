# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of explore/run.py, with a stand-in for pcmk-model that prints a fixed result, and
one exploration by the built pcmk-model."""

from __future__ import annotations

import contextlib
import io
import json
import re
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
        rc, out, _ = self.main("cib", "--bounds", '{"nodes": 2, "modifies": 1, "depth": 6, '
                               '"faults": {"partition": 1}}')
        self.assertEqual(rc, 0, out)
        self.assertIn("complete=True", out)
        self.assertIn("violations=0", out)
        self.assertIn("agreement: holds", out)
        self.assertNotIn("agreement: holds, applies to 0", out)
        # A node that restarts from an older disk is asked for its CIB (the type of faults-303).
        # The DC's best offer, kept from the join before, is older than the CIB the DC holds,
        # and a node that applied a change after restarting outbids it.
        rc, out, _ = self.main("cib", "--bounds", '{"nodes": 2, "modifies": 2, "pings": 0, '
                               '"depth": 12, "faults": {"crash-reboot": 1}}')
        self.assertEqual(rc, 1, out)
        self.assertIn("join-highest: violated (12 steps)", out)

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_attrd(self) -> None:
        """The built model: a small exploration that is complete and exhausted."""
        rc, out, _ = self.main("attrd", "--bounds", '{"nodes": 2, "client_ops": 1, "depth": 8}')
        self.assertEqual(rc, 0, out)
        self.assertIn("complete=True, exhausted=True, violations=0", out)
        self.assertIn("agreement: holds", out)
        # `delay_ops` adds requests that change the write delay (and their delays).
        counts = []
        for ops in (0, 1):
            rc, out, _ = self.main("attrd", "--bounds", json.dumps(
                {"nodes": 1, "client_ops": 0, "delay_ops": ops, "depth": 2}))
            self.assertEqual(rc, 0, out)
            states = re.search(r"([\d,]+) states|states=([\d,]+)", out)
            assert states is not None, out
            counts.append(int((states[1] or states[2]).replace(",", "")))
        self.assertEqual(counts[0], 1)
        self.assertGreater(counts[1], 1)
        # `give_ups` adds waiting clients that close their connections.
        counts = []
        for n in (0, 1):
            rc, out, _ = self.main("attrd", "--bounds", json.dumps(
                {"nodes": 1, "client_ops": 1, "give_ups": n, "depth": 3}))
            self.assertEqual(rc, 0, out)
            states = re.search(r"([\d,]+) states|states=([\d,]+)", out)
            assert states is not None, out
            counts.append(int((states[1] or states[2]).replace(",", "")))
        self.assertGreater(counts[1], counts[0])

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_controld(self) -> None:
        """The built model of the controllers: explorations that reach every state of two nodes."""
        # Without a fault, a cluster that has settled stays as it is: one state for each DC and each
        # order of the processor times.
        rc, out, _ = self.main("controld", "--bounds", '{"nodes": 2, "depth": 5}')
        self.assertEqual(rc, 0, out)
        self.assertIn("6 states, complete=True, exhausted=True, violations=0", out)
        # A cold start, in which the controller that started later may have used more processor time.
        rc, out, _ = self.main("controld", "--bounds", '{"nodes": 2, "depth": 600, "start": "cold", '
                               '"joint_views": 1}')
        self.assertEqual(rc, 1, out)
        self.assertIn("complete=True, exhausted=True", out)
        self.assertIn("longest-running: violated (36 steps)", out)
        for name in ("one-dc", "dc-recorded", "expect-one-dc", "all-counted", "settles",
                     "graph-present", "in-fuel"):
            self.assertIn(f"{name}: holds", out)
            self.assertNotIn(f"{name}: holds, applies to 0", out)

    @unittest.skipUnless(run.MODEL.exists(), "pcmk-model is not built")
    def test_controld_bounds(self) -> None:
        """What the bounds of the controllers' model refuse, and that each budget adds states."""
        for bad in ('{"faults": {"hang": 1}}', '{"start": "warm"}', '{"joint_views": 2}',
                    '{"client_ops": 1}', '{"faults": {"delay": 2}}', '{"faults": 1}', '[]'):
            rc, _, err = self.main("controld", "--bounds", bad)
            self.assertEqual(rc, 2, bad)
            self.assertIn("bounds: ", err)
        for budget in ('"transitions": 1', '"cpu_ticks": 1', '"changes": 1',
                       '"faults": {"partition": 1}', '"faults": {"crash-reboot": 1}',
                       '"faults": {"daemon-crash": 1, "delay": 1}'):
            rc, out, _ = self.main("controld", "--bounds", f'{{"nodes": 2, "depth": 1, {budget}}}')
            self.assertEqual(rc, 0, out)
            self.assertNotIn(": 6 states", out)
