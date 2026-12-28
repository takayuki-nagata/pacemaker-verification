# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/mutate.py: the errors it puts into the models (each must still fit the module it
changes), and what the tool builds, records and says of them with a stand-in for lake and
pcmk-model."""

from __future__ import annotations

import contextlib
import io
import json
import os
import signal
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from scripts.inventory.refs import Refs
from testbed import mutate, validate
from testbed.reduce_common import UnsupportedError

ROOT = Path(__file__).resolve().parents[2]
NODE = "PcmkVerif/Model/Attrd/Node.lean"
# builds a pcmk-model that knows the text of the module, and does not build one with "broken"
LAKE = f"""#!/bin/sh
echo "$PWD" >> "$LAKE_LOG"
if grep -q broken {NODE}; then echo "error: broken"; exit 1; fi
mkdir -p .lake/build/bin
{{ echo '#!/bin/sh'; echo "text='$(grep -v comment {NODE})'"; cat "$STAND_IN"; }} > .lake/build/bin/pcmk-model
chmod +x .lake/build/bin/pcmk-model
"""
STAND_IN = """trace=$(cat)
answer() {
  echo "{\\"result\\": \\"$1\\", \\"configs\\": $2, \\"consumed\\": 1, \\"observations\\": 2, \\"next\\": [3]}"
}
case "$text/$trace" in
  *unsure*|*intact-bad*|*partly*run-2*) answer inconclusive 9;;
  *wrong*run-2*) answer rejected 8;;
  *refused*) answer replay-refused 7; exit 1;;
  *other*) answer accepted 6;;
  *) answer accepted 5;;
esac
"""


def entry(new: str, **more: Any) -> dict[str, Any]:
    return {"id": new, "file": NODE, "old": "right", "new": new, "misreading": "m", "upstream": "none (test)", **more}


class Lists(unittest.TestCase):
    def test_every_error_fits_its_model(self) -> None:
        """`load` checks the form, and that the old text is in the module exactly once. When the model
        changed there, write the error anew for it, or drop it if it means nothing any more."""
        refs = Refs(ROOT)
        for model in mutate.MODULES:
            entries = mutate.load(model)
            self.assertGreaterEqual(len(entries), 10)
            for m in entries:
                with self.subTest(mutant=m["id"]):
                    self.assertTrue(m["misreading"])
                    if isinstance(m["upstream"], str):
                        self.assertRegex(m["upstream"], r"^none \(.+\)$")
                    else:
                        self.assertEqual(set(m["upstream"]), {"path", "function"})
                        self.assertIsNone(refs.upstream_ref_error(m["upstream"]))


class Mutate(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.root, self.work, self.out = self.dir / "root", self.dir / "work", self.dir / "out.jsonl"
        (self.root / NODE).parent.mkdir(parents=True)
        (self.root / NODE).write_text("right\n")
        (self.root / "lean-toolchain").write_text("x\n")
        (self.root / ".lake" / "build").mkdir(parents=True)
        (self.root / ".lake" / "build" / "old").touch()
        (self.root / "trace" / "mutants").mkdir(parents=True)
        self.entries(entry("other"), entry("unsure"), entry("wrong"))
        for name in ("run-1", "run-2"):
            (self.dir / name).mkdir()
            (self.dir / name / "events.jsonl").write_text(json.dumps({"name": name}) + "\n")
        (self.dir / "bin").mkdir()
        (self.dir / "bin" / "lake").write_text(LAKE)
        (self.dir / "bin" / "lake").chmod(0o755)
        (self.dir / "stand-in").write_text(STAND_IN)
        self.log = self.dir / "log"
        env = {"PATH": f"{self.dir / 'bin'}:{os.environ['PATH']}", "LAKE_LOG": str(self.log),
               "STAND_IN": str(self.dir / "stand-in")}
        self.enterContext(mock.patch.dict(os.environ, env))

    def entries(self, *entries: Any) -> None:
        (self.root / "trace" / "mutants" / "attrd.json").write_text(json.dumps(entries))

    def main(self, *argv: str, runs: tuple[str, ...] = ("run-1", "run-2")) -> tuple[int, str, str]:
        def reduce(events: list[dict[str, Any]]) -> dict[str, Any]:
            if "name" not in events[0]:
                raise UnsupportedError("no name")
            return events[0]
        out, err = io.StringIO(), io.StringIO()
        reducers = {**validate.REDUCERS, "attrd": reduce}
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err), \
                mock.patch.object(mutate, "REDUCERS", reducers):
            rc = mutate.main([*(str(self.dir / r) for r in runs), "--work", str(self.work), "--out", str(self.out),
                              *argv], self.root)
        return rc, out.getvalue(), err.getvalue()

    def records(self) -> list[dict[str, Any]]:
        return [json.loads(line) for line in self.out.read_text().splitlines()]

    def builds(self) -> int:
        """The builds since the last call, all of which were in the work directory."""
        dirs = self.log.read_text().splitlines()
        self.log.unlink()
        self.assertEqual(set(dirs), {str(self.work.resolve())})
        return len(dirs)

    def test_records(self) -> None:
        rc, out, err = self.main()
        self.assertEqual((rc, err), (0, ""))
        self.assertEqual({(r["run"], r["mutant"]): (r["result"], r["limit"]) for r in self.records()}, {
            ("run-1", None): ("accepted", 200_000), ("run-2", None): ("accepted", 200_000),
            ("run-1", "other"): ("accepted", 20_000), ("run-2", "other"): ("accepted", 20_000),
            ("run-1", "unsure"): ("inconclusive", 20_000), ("run-2", "unsure"): ("inconclusive", 20_000),
            ("run-1", "wrong"): ("accepted", 20_000), ("run-2", "wrong"): ("rejected", 20_000)})
        self.assertEqual({tuple(r["next"]) for r in self.records()}, {(3,)})
        self.assertRegex(out, r"other +accepted +accepted +accepted\n")
        self.assertRegex(out, r"unsure +no verdict +inconclusive +inconclusive\n")
        self.assertRegex(out, r"wrong +rejected +accepted = +rejected\n")
        self.assertTrue(out.endswith("1 rejected, 1 no verdict, 1 accepted\n"))
        self.assertEqual(self.builds(), 4)
        self.assertTrue((self.work / ".lake" / "build" / "old").exists())  # started from the build there was
        self.assertEqual((self.root / NODE).read_text(), "right\n")
        self.assertFalse((self.root / ".lake" / "build" / "bin").exists())

    def test_continued(self) -> None:
        self.main()
        lines = self.out.read_text().splitlines()
        self.builds()
        # a module that the library no longer has is no part of the next build
        (self.work / "PcmkVerif" / "Left.lean").touch()
        self.out.write_text("\n".join(lines[:5]) + '\n{"run": ')
        self.assertEqual(self.main()[0], 0)
        self.assertEqual(self.out.read_text().splitlines()[:5], lines[:5])
        self.assertEqual(len(self.records()), 8)
        self.assertEqual(self.builds(), 3)  # not that of the error all of whose validations are there
        self.assertFalse((self.work / "PcmkVerif" / "Left.lean").exists())
        # another form of an error is validated anew, and only the last one counts
        self.entries(entry("other"), entry("unsure"), {**entry("wrong"), "new": "other wrong"})
        self.main()
        self.assertEqual((self.builds(), len(self.records())), (2, 10))
        # a higher limit
        _, out, _ = self.main("--mutant", "unsure", "--max-configs", "400000", "--factor", "9000")
        self.assertEqual({r["limit"] for r in self.records()[10:]}, {45_000})
        self.assertNotIn("wrong", out)

    def test_not_mixed(self) -> None:
        self.main()
        before = self.out.read_text()
        (self.root / "lean-toolchain").write_text("y\n")
        rc, _, err = self.main()
        self.assertEqual((rc, self.out.read_text()), (2, before))
        self.assertIn("another library or trace", err)
        (self.root / "lean-toolchain").write_text("x\n")
        (self.dir / "run-1" / "events.jsonl").write_text('{"name": "run-3"}\n')
        self.assertIn("another library or trace", self.main()[2])

    def test_not_built(self) -> None:
        self.entries(entry("broken"), entry("right\ncomment"), entry("wrong"))
        rc, out, _ = self.main()
        self.assertEqual(rc, 2)
        self.assertIn("broken: not built: lake ended with 1: error: broken\n", out)
        self.assertIn("right\ncomment: not built: it builds to the same program\n", out)
        self.assertTrue(out.endswith("1 rejected, 0 no verdict, 0 accepted, 2 not built\n"))
        (self.root / NODE).write_text("right broken\n")
        self.out.unlink()
        self.assertIn("the model as it is does not build", self.main()[2])

    def test_runs_left_out(self) -> None:
        (self.dir / "run-1" / "events.jsonl").write_text('{"name": "intact-bad"}\n')
        rc, out, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertIn("run-1: inconclusive by the model as it is", out)
        self.assertIn("run 1: run-2\n", out)
        rc, out, _ = self.main(runs=("run-1",))
        self.assertEqual(rc, 1)
        self.assertTrue(out.endswith("the model as it is accepts no run: no error was tried\n"))
        (self.dir / "run-2" / "events.jsonl").write_text("{}\n")
        rc, out, _ = self.main(runs=("run-2",))
        self.assertEqual(rc, 2)
        self.assertIn("run-2: unsupported (no name)", out)

    def test_verdict_needs_every_run(self) -> None:
        self.entries(entry("partly"))
        self.assertRegex(self.main()[1], r"partly +no verdict +accepted = +inconclusive\n")

    def test_other_model_in_the_file(self) -> None:
        self.main()
        records = [{**r, "model": "cib", "source": "s", "result": "rejected"} for r in self.records()]
        self.out.write_text("".join(json.dumps(r) + "\n" for r in records))
        rc, out, _ = self.main()
        self.assertEqual((rc, len(self.records())), (0, 16))
        self.assertTrue(out.endswith("1 rejected, 1 no verdict, 1 accepted\n"))

    def test_failed_build(self) -> None:
        """What a build that failed or was stopped left is not built upon: the next one starts from the root's again."""
        self.main()
        left = self.work / ".lake" / "build" / "left"
        left.touch()
        self.main()
        self.assertTrue(left.exists())
        lake = self.dir / "bin" / "lake"
        lake.write_text("#!/bin/sh\nkill -9 $$\n")
        self.assertIn("does not build", self.main()[2])
        self.assertTrue(left.exists())
        lake.write_text(LAKE)
        self.assertEqual(self.main()[0], 0)
        self.assertFalse(left.exists())
        self.assertTrue((self.work / ".lake" / "build" / "old").exists())

    def test_one_trial_at_a_time(self) -> None:
        lock = mutate.prepare(self.work)
        rc, _, err = self.main()
        self.assertEqual((rc, "in use by another trial" in err), (2, True))
        # what lake started holds the lock as well, also when the trial is gone
        pid = self.dir / "pid"
        (self.dir / "bin" / "lake").write_text(f"#!/bin/sh\nsleep 600 > /dev/null 2>&1 &\necho $! > {pid}\n")
        self.assertIsNone(mutate.build(self.work, self.root, mutate.sources(self.root), lock))
        self.addCleanup(os.kill, int(pid.read_text()), signal.SIGKILL)
        lock.close()
        with self.assertRaisesRegex(ValueError, "in use"):
            mutate.prepare(self.work)

    def test_replay_refused(self) -> None:
        self.entries(entry("refused"))
        rc, out, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertRegex(out, r"refused +no verdict +replay-refused +replay-refused\n")

    def test_errors(self) -> None:
        self.assertIn("no such error: nope", self.main("--mutant", "nope")[2])
        self.work.mkdir()
        (self.work / "mine").touch()
        rc, _, err = self.main()
        self.assertEqual((rc, [p.name for p in self.work.iterdir()]), (2, ["mine"]))
        self.assertIn("is not empty", err)
        (self.dir / "x").mkdir()
        (self.dir / "x" / "run-1").mkdir()
        (self.dir / "x" / "run-1" / "events.jsonl").write_text('{"name": "z"}\n')
        self.assertIn("two runs run-1", self.main(runs=("run-1", "x/run-1"))[2])

    def test_malformed_lists(self) -> None:
        (self.root / NODE).write_text("right i\n")
        elsewhere = "PcmkVerif/Model/Attrd/Trace.lean"
        cases: list[tuple[list[Any], str]] = [(["x"], "has not the keys"), ([{"id": "x"}], "has not the keys"),
                                ([entry("a", more=1)], "has not the keys"),
                                ([entry("a"), entry("a")], "two entries a"),
                                ([entry("a", file=elsewhere)], "is not a module of the model"),
                                ([entry("a", file="PcmkVerif/Model/Cib/Node.lean")], "is not a module of the model"),
                                ([entry("a", old="i")], "2 times"),
                                ([entry("a", old="left")], "0 times"), ([entry("right")], "is the same")]
        for entries, needle in cases:
            with self.subTest(needle=needle, entries=entries):
                self.entries(*entries)
                rc, _, err = self.main()
                self.assertEqual(rc, 2)
                self.assertIn(needle, err)


if __name__ == "__main__":
    unittest.main()
