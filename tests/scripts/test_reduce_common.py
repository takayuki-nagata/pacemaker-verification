# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/reduce_common.py, what the reducers of runs share."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import reduce_common
from testbed.reduce_common import UnsupportedError, activity_end, daemon_log, spanned


class Shared(unittest.TestCase):
    def test_spanned(self) -> None:
        for until, want in ((4, {}), (5, {}), (6, {"span": 1})):
            self.assertEqual(spanned(5, until, kind="crash"), {"t": 5, "kind": "crash", **want})

    def test_activity_end(self) -> None:
        def driver(*kinds: str) -> list[dict[str, Any]]:
            return [{"t": t} if kind == "" else {"t": t, "type": kind} for t, kind in enumerate(kinds)]
        for kinds, want in ((("power", ""), None), (("", "heal-all", "heal-all"), 1),
                            (("heal-all", "", "activity-end", "activity-end"), 2)):
            with self.subTest(kinds=kinds):
                self.assertEqual(activity_end(driver(*kinds)), want)

    def test_parsed(self) -> None:
        self.assertIsNone(reduce_common.parsed({"func": "f", "loc": "f.c:1", "msg": "x"}))
        with self.assertRaisesRegex(UnsupportedError, "does not fit"):
            reduce_common.parsed({"func": "forward_request", "loc": "based_callbacks.c:952", "msg": "Forwarding x"})


class DaemonLog(unittest.TestCase):
    def line(self, src: str, seq: int, **more: Any) -> dict[str, Any]:
        return {"type": "log", "src": src, "seq": seq, "func": "f", "loc": "f.c:1", "msg": "m", **more}

    def test_the_lines_of_the_daemons_in_order(self) -> None:
        a, b, c = self.line("node1/a", 3, t=1), self.line("node1/b", 1, t=2), self.line("node1/a", 2, t=3)
        others = [self.line("node2/a", 4), self.line("node1/c", 5), self.line("node1", 6),
                  {**self.line("node1/a", 7), "type": "unparsed"}, {"seq": 8}, {"type": "log", "seq": 9},
                  {k: v for k, v in self.line("node2/a", 0).items() if k != "loc"}]
        events = [a, *others, b, c]
        self.assertEqual(daemon_log(events, "node1", ("a", "b")), [b, c, a])
        self.assertEqual(daemon_log(events, "node1", ("a",)), [c, a])
        self.assertEqual(daemon_log(events, "node3", ("a",)), [])

    def test_a_line_that_names_no_call(self) -> None:
        """The first in the events, whose text is its message or else the line as it is."""
        def bad(src: str, **text: str) -> dict[str, Any]:
            return {"type": "log", "src": src, "seq": 1, **text}
        for first, want in ((bad("node1/b", msg="x" * 201, raw="r"), f"b on node1 names no call: {'x' * 200!r}"),
                            (bad("node1/a", raw="r"), "a on node1 names no call: 'r'"),
                            (bad("node1/a"), "a on node1 names no call: ''")):
            with self.subTest(want=want), self.assertRaises(UnsupportedError) as cm:
                daemon_log([self.line("node1/a", 9), first, bad("node1/a", msg="later")], "node1", ("a", "b"))
            self.assertEqual(str(cm.exception), f"a line of {want}")


class Main(unittest.TestCase):
    def test_main(self) -> None:
        def reduce(events: list[dict[str, Any]]) -> dict[str, Any]:
            if not events:
                raise UnsupportedError("no events")
            return {"events": events}

        def main(*argv: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = reduce_common.main("reduce_x", reduce, "What it\ndoes.\n\nMore.", list(argv))
            return rc, out.getvalue(), err.getvalue()

        with tempfile.TemporaryDirectory() as d:
            file = Path(d) / "events.jsonl"
            file.write_text('{"t": 1}\n')
            self.assertEqual(main(d), (0, json.dumps({"events": [{"t": 1}]}) + "\n", ""))
            file.write_text("")
            self.assertEqual(main(d), (2, "", "reduce_x: unsupported: no events\n"))
        out = io.StringIO()
        with contextlib.redirect_stdout(out), self.assertRaises(SystemExit) as cm:
            reduce_common.main("reduce_x", reduce, "What it\ndoes.\n\nMore.", ["--help"])
        self.assertEqual(cm.exception.code, 0)
        self.assertTrue(out.getvalue().startswith("usage: testbed/reduce_x.py"))
        self.assertIn("What it does.\n", out.getvalue())
        self.assertNotIn("More.", out.getvalue())


if __name__ == "__main__":
    unittest.main()
