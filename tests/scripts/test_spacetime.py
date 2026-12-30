# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/spacetime.py: the figure it builds from a real run (the fixture of
tests/fixtures/trace/) and from small traces, and its command line."""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from scripts import spacetime
from testbed import reduce_controld, validate
from testbed.reduce_attrd import reduce
from testbed.trace import read_jsonl

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests" / "fixtures" / "trace" / "attrd-rejoin-restart-5"


def traces(fig: Any) -> dict[str, Any]:
    return {t.name: t for t in fig.data}


def small_trace() -> dict[str, Any]:
    """Two nodes: node1 sends a message node2 receives and one nobody receives; node2 hangs
    and resumes, then the nodes are partitioned and merge."""
    return {"node_names": ["node1", "node2"], "sequences": [
        [{"t": 1000, "kind": "sent", "to": None, "msg": "update"},
         {"t": 1000, "kind": "sent", "to": 1, "msg": "vote"},
         {"t": 1005, "kind": "set", "attr": 1, "host": 0, "old": None, "new": "v"}],
        [{"t": 1002, "kind": "delivered", "peer": 0, "msg": "update"}],
        [{"t": 1001, "kind": "hang", "node": 1, "span": 3},
         {"t": 1003, "kind": "resume", "node": 1},
         {"t": 1004, "kind": "partition", "groups": [[0], [1]]},
         {"t": 1006, "kind": "merge", "span": 1}]]}


class Figure(unittest.TestCase):
    def test_small(self) -> None:
        trace = small_trace()
        fig = spacetime.figure(trace, {(1, 0): (0, 0)})
        t = traces(fig)
        arrow = t["message update"]
        self.assertEqual(list(arrow.y), [0, 2, None])  # ms since the first observation
        self.assertEqual(list(arrow.x), [0, 1, None])
        self.assertEqual(list(arrow.marker.size), [0, 9, 0])
        # the second observation of node1 in the same ms moves right in its column
        self.assertEqual(list(t["sent"].x), [0, spacetime.SAME_MS_STEP])
        self.assertEqual(list(t["sent, not received in the trace"].y), [0])
        self.assertIn("sent [0:1] t=1000", t["sent, not received in the trace"].hovertext[0])
        self.assertEqual(t["hang"].marker.symbol, "diamond")
        self.assertEqual(list(t["hang"].x), [2])
        bands = [(s.x0, s.y0, s.y1, s.fillcolor) for s in fig.layout.shapes]
        self.assertEqual(bands, [
            (0.7, 1, 4, "orange"),  # the hang's span on node2
            (0.7, 1, 3, "grey"),  # node2 hung until its resume
            (-0.3, 4, 6, "grey"), (0.7, 4, 6, "grey"),  # the partition until the merge
            (-0.3, 6, 7, "orange"), (0.7, 6, 7, "orange"),  # the merge's span
        ])
        self.assertNotIn("next (validator)", t)
        self.assertEqual(fig.layout.annotations, ())

    def test_open_fault(self) -> None:
        """A hang without its resume, a partition without a merge: bands to the end."""
        trace = small_trace()
        trace["sequences"][2] = [{"t": 1001, "kind": "hang", "node": 1},
                                 {"t": 1002, "kind": "partition", "groups": [[0], [1]]}]
        fig = spacetime.figure(trace, {})
        self.assertEqual([(s.y0, s.y1) for s in fig.layout.shapes], [(1, 5), (2, 5), (2, 5)])
        self.assertEqual(traces(fig)["sent, not received in the trace"].y.__len__(), 2)

    def test_marks(self) -> None:
        trace = small_trace()
        out = {"result": "rejected", "positions": [1, 0, 4],
               "state": {"nodes": [{"status": "running", "writer": None, "inbox": [1, 2]}],
                         "parts": [[0, 1]]}}
        marks = spacetime.Marks(out)
        fig = spacetime.figure(trace, {(1, 0): (0, 0)}, marks, "careful")
        t = traces(fig)
        nxt = t["next (validator)"]
        self.assertEqual((list(nxt.x), list(nxt.y)), ([spacetime.SAME_MS_STEP, 1], [0, 2]))
        self.assertEqual(list(t["sent"].marker.opacity), [1.0, 0.3])
        self.assertEqual(list(t["delivered"].marker.opacity), [0.3])
        self.assertEqual(list(t["hang"].marker.opacity), [1.0])
        notes = [a.text for a in fig.layout.annotations]
        self.assertEqual(notes[0], "careful")
        self.assertIn("rejected: stopped at positions [1, 0, 4]", notes[1])
        self.assertIn('node 0: status="running", writer=null, inbox=2', notes[1])
        self.assertIn("parts=[[0, 1]]", notes[1])
        self.assertEqual(list(fig.layout.yaxis.range), [2 + spacetime.VIEW_MS // 4, -spacetime.VIEW_MS])

    def test_witness(self) -> None:
        """An accepted trace: the transitions without an observation, and the first violations."""
        trace = small_trace()
        clean = {"checked": 3, "violated": 0, "first": None}
        out = {"events": [
            {"event": "boot", "node": 1, "at": [0, 0, 0]}, {"event": "update", "node": 0, "at": [2, 0, 0]},
            {"event": "order", "node": 0, "at": [2, 0, 0]}, {"event": "deliver", "node": 1, "at": [2, 1, 1]},
            {"event": "drift", "at": [2, 1, 1]}, {"event": "reelect", "dc": 1, "at": [2, 1, 1]},
            {"event": "reoffer", "dc": 1, "node": 0, "at": [2, 1, 1]},
            {"event": "deliver", "node": 0, "at": [3, 1, 4]}],
            "properties": {"clean": clean, "seen": {**clean, "violated": 2, "first": {"move": 4, "at": [2, 1, 1]}},
                           "unseen": {**clean, "violated": 1, "first": {"move": 3, "at": [2, 0, 0]}},
                           "start": {**clean, "violated": 1, "first": {"move": 0, "at": [0, 0, 0]}}}}
        w = spacetime.Witness(out)
        self.assertEqual(w.silent(), {"boot": [1], "order": [3], "drift": [5], "reelect": [6], "reoffer": [7]})
        self.assertEqual(w.shown(4), [(1, 0), (2, 0)])
        fig = spacetime.figure(trace, {(1, 0): (0, 0)}, w)
        t = traces(fig)
        at = {name: (list(t[name].x), list(t[name].y)) for name in t}
        self.assertEqual(at["unobserved boot"], ([0.85], [0]))  # before any observation
        self.assertEqual(at["unobserved order"], ([-0.15], [0]))
        self.assertEqual(at["unobserved drift"], ([1.85], [2]))  # of no node: with the faults
        self.assertEqual(at["unobserved reelect"], ([0.85], [2]))  # the CIB's events name the DC
        # another step at the same place is drawn beside it: the DC's offer to node 0
        self.assertEqual(at["unobserved reoffer"], ([0.85 - spacetime.SILENT_STEP], [2]))
        self.assertEqual((t["unobserved order"].visible, t["unobserved boot"].visible), ("legendonly", True))
        self.assertIn("order (move 3 of the run found)<br>node=0", t["unobserved order"].hovertext[0])
        self.assertEqual(at["first violation of seen"], ([1, 2], [2, 1]))
        self.assertEqual(at["first violation of unseen"], ([-0.15], [0]))
        self.assertEqual(at["first violation of start"], ([1.85], [0]))
        self.assertNotIn("first violation of clean", t)
        self.assertEqual(list(t["sent"].marker.opacity), [1.0, 1.0])
        note = fig.layout.annotations[0].text
        self.assertIn("not the only one", note)
        self.assertIn("clean: applied 3 times, violated 0<br>seen: applied 3 times, violated 2, first at move 4", note)

    def test_requests_of_the_cib(self) -> None:
        trace = {"node_names": ["node1", "node2"], "sequences": [
            [{"t": 10, "kind": "forwarded", "request": 0}, {"t": 11, "kind": "forwarded", "request": 1},
             {"t": 12, "kind": "applied", "from": 0, "request": 0, "changes": ["x" * 1000]}],
            [{"t": 13, "kind": "failed", "from": 0, "request": 0},
             {"t": 14, "kind": "applied", "from": 0, "request": 7},  # sent before the trace
             {"t": 15, "kind": "replaced", "from": 0, "old": "0.1.0", "new": "0.1.1"}], []]}
        links = spacetime.request_links(trace)
        self.assertEqual(links, {(0, 2): (0, 0), (1, 0): (0, 0)})
        t = traces(spacetime.figure(trace, links))
        self.assertEqual(list(t["request applied"].y), [0, 2, None])
        self.assertEqual(list(t["request failed"].x), [0, 1, None])
        self.assertEqual(list(t["sent, not received in the trace"].y), [1])
        self.assertIn('from=0, old="0.1.0"', t["replaced"].hovertext[0])
        self.assertLess(len(t["applied"].hovertext[0]), spacetime.FIELD_CHARS + 100)

    def test_controllers(self) -> None:
        """Their observations have a list of arguments instead of named fields."""
        trace = {"node_names": ["node1", "node2"], "sequences": [
            [{"t": 10, "kind": "sent", "args": ["all", "vote"]}, {"t": 11, "kind": "sent", "args": [1, "noop"]}],
            [{"t": 12, "kind": "got", "args": [0, "vote"]}],
            [{"t": 10, "kind": "crash", "args": [1], "span": 2}, {"t": 13, "kind": "partition", "args": [[0], [1]]},
             {"t": 14, "kind": "reform", "args": [[0]], "span": 1}, {"t": 15, "kind": "merge", "args": [[0, 1]]}]]}
        w = spacetime.Witness({"events": [
            {"event": "Move.wake 0", "at": [2, 0, 0]}, {"event": "Move.timer 1 (Timer.dc) false", "at": [2, 0, 0]},
            {"event": "Move.change [0, 1]", "at": [2, 0, 0]}, {"event": "Move.deliver 1", "at": [2, 1, 4]}]})
        fig = spacetime.figure(trace, {(1, 0): (0, 0)}, w)
        t = traces(fig)
        self.assertEqual(list(t["message vote"].y), [0, 2, None])
        self.assertEqual(list(t["sent, not received in the trace"].y), [1])
        note = spacetime.Marks({"result": "rejected", "positions": [0, 0, 0], "state": {"nodes": [
            {"state": "idle", "dc": True, "queue": ["x"]}, {"controller": "gone"}]}}).note()
        self.assertIn('node 0: state="idle", dc=true, queue=1<br>node 1: controller="gone"', note)
        self.assertIn('args=[0, "vote"]', t["got"].hovertext[0])
        self.assertEqual([(s.x0, s.y0, s.y1, s.fillcolor) for s in fig.layout.shapes], [
            (0.7, 0, 2, "orange"), (-0.3, 3, 5, "grey"), (0.7, 3, 5, "grey"), (-0.3, 4, 5, "orange"),
            (0.7, 4, 5, "orange")])
        self.assertEqual(list(t["unobserved timer"].x), [0.85])
        self.assertIn('args="1 (Timer.dc) false"', t["unobserved timer"].hovertext[0])
        self.assertEqual(list(t["unobserved change"].x), [1.85])

    def test_fixture(self) -> None:
        links: dict[tuple[int, int], tuple[int, int]] = {}
        trace = reduce(read_jsonl(FIXTURE / "events.jsonl"), links)
        fig = spacetime.figure(trace, links)
        arrows = [t for t in fig.data if t.name.startswith("message ")]
        self.assertEqual(sum(len(t.x) // 3 for t in arrows), len(links))
        self.assertEqual(sum(len(t.x) // 3 for t in arrows),
                         sum(o["kind"] == "delivered" for s in trace["sequences"] for o in s))
        self.assertEqual(sum(len(t.x) for t in fig.data if not t.name.startswith(("message ", "sent,"))),
                         sum(len(s) for s in trace["sequences"]))
        self.assertEqual(list(fig.layout.xaxis.ticktext), ["node1", "node2", "node3", "faults"])


class Main(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        self.run_dir = self.dir / "run"
        self.run_dir.mkdir()
        shutil.copy(FIXTURE / "events.jsonl", self.run_dir)
        self.trace = reduce(read_jsonl(FIXTURE / "events.jsonl"))

    def main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = spacetime.main(list(argv))
        return rc, out.getvalue(), err.getvalue()

    def write(self, name: str, data: Any) -> None:
        (self.run_dir / name).write_text(json.dumps(data), encoding="utf-8")

    def test_writes_html(self) -> None:
        rc, out, err = self.main(str(self.run_dir))
        self.assertEqual((rc, err), (0, ""))
        html = self.run_dir / "spacetime.html"
        self.assertEqual(out.strip(), str(html))
        text = html.read_text(encoding="utf-8")
        self.assertIn("<html>", text)
        self.assertIn("plotly.js v", text)  # the JavaScript is in the file
        self.assertNotRegex(text, r'<script[^>]*\bsrc=')

    def marks_of(self, out: dict[str, Any]) -> tuple[spacetime.Marks | spacetime.Witness | None, str | None]:
        self.write("validate.out.json", out)
        return spacetime.load_marks(self.run_dir, self.trace)

    def test_marks(self) -> None:
        seqs = self.trace["sequences"]
        n = len(seqs)
        heads = [dict(s[1]) for s in seqs]
        heads[-1].pop("t")  # the validator's form may leave fields out (`span`)
        stopped = {"result": "inconclusive", "positions": [1] * n, "next": heads, "state": {}}
        self.assertEqual(spacetime.load_marks(self.run_dir, self.trace), (None, None))
        self.assertEqual(self.marks_of({"result": "replay-refused"}), (None, None))
        marks, warning = self.marks_of(stopped)
        self.assertIsNone(marks)
        self.assertIn("without the trace.json", warning or "")
        self.write("trace.json", self.trace)
        marks, warning = self.marks_of(stopped)
        self.assertIsNone(warning)
        assert isinstance(marks, spacetime.Marks)
        self.assertEqual(marks.positions, [1] * n)
        marks, warning = self.marks_of({**stopped, "positions": [1]})
        self.assertIsNone(marks)
        self.assertIn("other sequences", warning or "")
        # left from an earlier validation: its positions name other observations
        marks, warning = self.marks_of({**stopped, "positions": [2] * n})
        self.assertIsNone(marks)
        self.assertIn("another next observation of sequence 0", warning or "")
        marks, warning = self.marks_of({**stopped, "next": [None] * n})
        self.assertIsNone(marks)
        self.assertIn("another next observation", warning or "")
        end = [len(s) for s in seqs]
        marks, warning = self.marks_of({**stopped, "positions": end, "next": [None] * n})
        self.assertIsNone(warning)
        assert isinstance(marks, spacetime.Marks)
        self.assertEqual(marks.next(self.trace), [])
        done = {"result": "accepted", "events": [{"event": "deliver", "at": end}]}
        witness, warning = self.marks_of(done)
        self.assertIsNone(warning)
        assert isinstance(witness, spacetime.Witness)
        self.assertEqual(witness.shown(1), [(j, i) for j in range(n) for i in range(end[j])])
        for bad, why in (([{"event": "deliver"}], "does not say where its events come"),
                         ([{"event": "deliver", "at": [1] * n}], "does not end where the trace does")):
            witness, warning = self.marks_of({**done, "events": bad})
            self.assertIsNone(witness)
            self.assertIn(why, warning or "")
        edited = json.loads(json.dumps(self.trace))
        edited["sequences"][0].pop()
        self.write("trace.json", edited)
        rc, _, err = self.main(str(self.run_dir), "-o", str(self.dir / "x.html"))
        self.assertEqual(rc, 0)
        self.assertIn("trace.json differs from the trace reduced now", err)
        self.assertTrue((self.dir / "x.html").exists())

    def test_cib(self) -> None:
        """The model is named, and with it the reducer and the files."""
        trace = {"node_names": ["node1"], "sequences": [[{"t": 1, "kind": "forwarded", "request": 0}], []]}
        self.write("cib-trace.json", trace)
        self.write("cib-validate.out.json", {"result": "accepted", "events": [{"event": "daemon", "at": [2, 0]}]})
        with mock.patch.dict(validate.REDUCERS, {"cib": lambda _: trace}):
            rc, out, err = self.main(str(self.run_dir), "--model", "cib")
        self.assertEqual((rc, out.strip()), (0, str(self.run_dir / "cib-spacetime.html")))
        self.assertIn("the run in cib-validate.out.json does not end where the trace does", err)

    def test_controld(self) -> None:
        def reduce_run(_: Any, links: dict[tuple[int, int], tuple[int, int]]) -> dict[str, Any]:
            links[1, 0] = (0, 0)
            return {"node_names": ["node1", "node2"], "sequences": [
                [{"t": 1, "kind": "sent", "args": ["all", "vote"]}],
                [{"t": 2, "kind": "got", "args": [0, "vote"]}], []]}
        with mock.patch.object(reduce_controld, "reduce", reduce_run):
            rc, out, err = self.main(str(self.run_dir), "--model", "controld")
        self.assertEqual((rc, err), (0, ""))
        html = self.run_dir / "controld-spacetime.html"
        self.assertEqual(out.strip(), str(html))
        self.assertIn("message vote", html.read_text(encoding="utf-8"))

    def test_errors(self) -> None:
        rc, _, err = self.main(str(self.dir))
        self.assertEqual(rc, 2)
        self.assertIn("no events.jsonl", err)
        (self.dir / "events.jsonl").write_text("", encoding="utf-8")
        rc, _, err = self.main(str(self.dir))
        self.assertEqual(rc, 2)
        self.assertIn("unsupported: no nodes", err)


if __name__ == "__main__":
    unittest.main()
