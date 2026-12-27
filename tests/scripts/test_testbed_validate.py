# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/validate.py: with a stand-in for pcmk-model that prints a fixed answer,
and on a real run (tests/fixtures/trace/) with the built pcmk-model."""

from __future__ import annotations

import contextlib
import datetime
import io
import json
import shutil
import stat
import tempfile
import unittest
from pathlib import Path
from typing import Any, ClassVar
from unittest import mock

from testbed import reduce_attrd, reduce_cib, validate
from testbed.trace import read_jsonl

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests" / "fixtures" / "trace" / "attrd-rejoin-restart-5"
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


class Validate(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)

    def run_dir(self, name: str = "run-0", seed: int = 0,
                scenario: str = "attrd-rejoin-restart") -> Path:
        d = self.dir / name
        shutil.copytree(FIXTURE, d)
        summary = json.loads((d / "summary.json").read_text())
        # the fixture's run was made on a tree that was not committed, so its summary names no
        # commit
        (d / "summary.json").write_text(json.dumps({**summary, "seed": seed, "scenario": scenario,
                                                    "commit": "c" * 40}))
        return d

    def fake(self, answer: dict[str, Any] | None, status: int = 0) -> Path:
        """A stand-in for pcmk-model that prints `answer`."""
        exe = self.dir / "pcmk-model"
        out = json.dumps(answer) if answer is not None else ""
        exe.write_text(f"#!/bin/sh\ncat > /dev/null\ncat <<'EOF'\n{out}\nEOF\n"
                       f'echo "a problem" >&2\nexit {status}\n', encoding="utf-8")
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
        return exe

    def main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = validate.main(list(argv))
        return rc, out.getvalue(), err.getvalue()

    HELD: ClassVar[dict[str, Any]] = {"checked": 4, "violated": 0, "first": None}

    def answer(self, result: str) -> dict[str, Any]:
        return {"result": result, "observations": 147, "consumed": 100, "configs": 7,
                **({"transitions": {"deliver": 3, "crash": 0}, "properties": {"agreement": self.HELD}}
                   if result == "accepted" else {})}

    def test_verdicts_and_status(self) -> None:
        for result, status in [("accepted", 0), ("rejected", 1), ("inconclusive", 2)]:
            with self.subTest(result=result):
                d = self.run_dir(result)
                rc, out, _ = self.main(str(d), "--pcmk-model", str(self.fake(self.answer(result))))
                self.assertEqual(rc, status)
                self.assertIn(f"{result}: {result} (100/147 observations, 7 configurations)", out)
                verdict = json.loads((d / "validation.json").read_text())
                self.assertEqual(verdict, {"model": "attrd", **self.answer(result)})
                self.assertEqual(json.loads((d / "trace.json").read_text())["nodes"], 3)
                self.assertEqual(json.loads((d / "validate.out.json").read_text())["result"], result)

    def test_unsupported(self) -> None:
        d = self.run_dir()
        (d / "events.jsonl").write_text("")
        rc, out, _ = self.main(str(d), "--pcmk-model", str(self.fake(self.answer("accepted"))))
        self.assertEqual(rc, 2)
        self.assertIn("unsupported (no nodes)", out)
        self.assertEqual(json.loads((d / "validation.json").read_text()),
                         {"model": "attrd", "result": "unsupported", "reason": "no nodes"})

    def test_unlisted_calls(self) -> None:
        d = self.run_dir()
        with (d / "events.jsonl").open("a") as f:
            for loc in ("new.c:7", "new.c:7", "attrd_cib.c:1"):
                f.write(json.dumps({"type": "log", "src": "node1/pacemaker-attrd", "loc": loc,
                                    "t": 9e9, "seq": 1, "func": "f", "msg": "m"}) + "\n")
        rc, out, _ = self.main(str(d), "--pcmk-model", str(self.fake(self.answer("accepted"))))
        self.assertEqual(rc, 0)
        self.assertIn("  log calls that testbed/unread.py does not account for: "
                      "attrd_cib.c:1 (1), new.c:7 (2)\n", out)
        self.assertEqual(json.loads((d / "validation.json").read_text()),
                         {"model": "attrd", **self.answer("accepted"),
                          "unlisted": {"attrd_cib.c:1": 1, "new.c:7": 2}})

    def test_errors(self) -> None:
        d = self.run_dir()
        rc, _, err = self.main(str(d), "--pcmk-model", str(self.fake(None, status=2)))
        self.assertEqual(rc, 2)
        self.assertIn("pcmk-model exited with 2: a problem", err)
        exe = self.fake(None, status=1)  # it ended without an answer
        rc, _, err = self.main(str(d), "--pcmk-model", str(exe))
        self.assertEqual(rc, 2)
        self.assertIn("pcmk-model exited with 1: a problem", err)
        self.assertFalse((d / "validate.out.json").exists() or (d / "validation.json").exists())
        # an answer that does not go with the exit status, or that is not known
        for result, status in [("replay-refused", 0), ("accepted", 1), ("other", 0)]:
            with self.subTest(result=result):
                rc, _, err = self.main(str(d), "--pcmk-model",
                                       str(self.fake(self.answer(result), status=status)))
                self.assertEqual(rc, 2)
                self.assertIn(f"unexpected result {result} with exit status {status}", err)
                self.assertFalse((d / "validation.json").exists())
        rc, _, err = self.main(str(self.dir), "--pcmk-model", str(self.fake(None)))
        self.assertEqual(rc, 2)
        self.assertIn("no summary.json", err)
        rc, _, err = self.main(str(d), "--pcmk-model", str(self.dir / "nope"))
        self.assertEqual(rc, 2)
        self.assertIn("not found", err)
        rc, _, err = self.main(str(d), "--campaign", str(self.dir / "c.json"))
        self.assertEqual(rc, 2)
        self.assertIn("--campaign needs --area", err)
        with mock.patch.object(validate, "campaign_commit", side_effect=ValueError("dirty")):
            rc, _, err = self.main(str(d), "--campaign", str(self.dir / "c.json"), "--area", "a",
                                   "--target", "a/t")
        self.assertEqual(rc, 2)
        self.assertIn("--campaign: dirty", err)

    def test_replay_refused(self) -> None:
        # The answer is kept, the runs after it are validated, and no campaign is recorded.
        runs = [self.run_dir("run-0", 0), self.run_dir("run-1", 1)]
        path = self.dir / "c.json"
        exe = self.fake(self.answer("replay-refused"), status=1)
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            rc, out, err = self.main(*map(str, runs), "--pcmk-model", str(exe), "--campaign",
                                     str(path), "--area", "attrd", "--target", "attrd/t")
        self.assertEqual(rc, 2)
        self.assertIn("no campaign", err)
        self.assertFalse(path.exists())
        for d in runs:
            self.assertIn(f"{d.name}: replay-refused (100/147", out)
            self.assertEqual(json.loads((d / "validate.out.json").read_text()),
                             self.answer("replay-refused"))
            self.assertEqual(json.loads((d / "validation.json").read_text())["result"],
                             "replay-refused")

    def test_campaign(self) -> None:
        runs = [self.run_dir("run-0", 0), self.run_dir("run-1", 1)]
        path = self.dir / "c.json"
        exe = self.fake(self.answer("accepted"))
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            rc, _, _ = self.main(*map(str, runs), "--pcmk-model", str(exe), "--campaign", str(path),
                                 "--area", "attrd", "--target", "attrd/t", "--image", "img",
                                 "--max-configs", "99")
        self.assertEqual(rc, 0)
        record = json.loads(path.read_text())
        self.assertEqual({k: record[k] for k in ("kind", "area", "targets", "commit", "image")},
                         {"kind": "trace", "area": "attrd", "targets": ["attrd/t"],
                          "commit": "a" * 40, "image": "img"})
        self.assertEqual(record["params"], {
            "model": "attrd", "scenario": "attrd-rejoin-restart", "faults": ["crash-reboot"],
            "workload": ["crm_attribute"], "runs": 2, "seeds": [0, 1],
            "testbed_commits": ["c" * 40], "max_configs": 99})
        self.assertEqual(record["result"], {"events": 2 * 9163, "observations": 294,
                                            "accepted": 2, "rejected": 0,
                                            "transitions": {"deliver": {"runs": 2, "steps": 6},
                                                            "crash": {"runs": 0, "steps": 0}},
                                            "properties": {"agreement": {"runs": 2, "checked": 8,
                                                                         "violated": []}}})

    def test_properties(self) -> None:
        bad = {"checked": 2, "violated": 1, "first": {"move": 9, "at": [1, 0]}}
        none = {"checked": 0, "violated": 0, "first": None}
        runs: list[tuple[dict[str, Any], dict[str, Any]]] = [
            ({"seed": 7}, {"properties": {"agreement": bad, "wait-local": none}}),
            ({"seed": 8}, {"result": "rejected"}),
            ({"seed": 9}, {"properties": {"agreement": self.HELD, "wait-local": none}})]
        self.assertEqual(validate.properties(runs), {
            "agreement": {"runs": 2, "checked": 6, "violated": [7]},
            "wait-local": {"runs": 0, "checked": 0, "violated": []}})
        self.assertEqual(validate.properties([({"seed": 8}, {"result": "rejected"})]), {})

    def test_digests_that_differ_without_a_reason_in_the_model(self) -> None:
        for n, shown in ((2, True), (0, False)):
            run = self.run_dir(f"r{n}")
            rc, out, _ = self.main(str(run), "--pcmk-model",
                                   str(self.fake({**self.answer("accepted"), "reordered": n})))
            self.assertEqual((rc, "another order of the elements: 2\n" in out), (0, shown))
            verdict = json.loads(next(run.glob("*validation.json")).read_text())
            self.assertEqual(verdict.get("reordered"), 2 if shown else None)

    def test_a_violated_property_is_a_candidate_only(self) -> None:
        answer = {**self.answer("accepted"), "properties": {
            "agreement": {"checked": 2, "violated": 1, "first": {"move": 9, "at": [1, 0]}},
            "wait-local": self.HELD}}
        exe = str(self.fake(answer))
        rc, out, _ = self.main(str(self.run_dir("a")), "--pcmk-model", exe)
        self.assertEqual(rc, 0)
        self.assertIn("  candidate: the run found violates agreement 1 times, first after 9 moves, at [1, 0]\n",
                      out)
        self.assertNotIn("wait-local", out)
        # the campaign names it by the run's seed, so no other run may have the same
        path = self.dir / "c.json"
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            for runs, status in ((["b"], 0), (["b", "c"], 2)):
                rc, _, err = self.main(*(str(self.run_dir(f"{r}{status}")) for r in runs), "--pcmk-model", exe,
                                       "--campaign", str(path), "--area", "attrd", "--target", "attrd/t")
                self.assertEqual(rc, status, err)
        self.assertIn("two runs have the same seed", err)

    def test_transitions(self) -> None:
        # only accepted runs have a witness
        verdicts: list[dict[str, Any]] = [
            {"transitions": {"deliver": 3, "crash": 1, "hang": 0}}, {"result": "rejected"},
            {"transitions": {"deliver": 2, "crash": 0, "hang": 0}}]
        self.assertEqual(validate.transitions(verdicts), {
            "deliver": {"runs": 2, "steps": 5}, "crash": {"runs": 1, "steps": 1},
            "hang": {"runs": 0, "steps": 0}})
        self.assertEqual(validate.transitions([{"result": "rejected"}]), {})

    def test_what_pcmk_model_is_given(self) -> None:
        # the trace the reducer made, and the limit
        d = self.run_dir()
        args, given = self.dir / "args", self.dir / "given"
        exe = self.fake(self.answer("accepted"))
        exe.write_text(exe.read_text().replace("cat > /dev/null", f'echo "$@" > {args}; cat > {given}'))
        for more, limit in (([], "2000000"), (["--max-configs", "99"], "99")):
            with self.subTest(limit=limit):
                self.assertEqual(self.main(str(d), "--pcmk-model", str(exe), *more)[0], 0)
                self.assertEqual(args.read_text().split(),
                                 ["validate", "--model", "attrd", "--max-configs", limit])
                trace = json.loads(given.read_text())
                self.assertEqual(trace, reduce_attrd.reduce(read_jsonl(d / "events.jsonl")))
                self.assertEqual(json.loads((d / "trace.json").read_text()), trace)

    def test_campaign_record(self) -> None:
        # of runs whose summaries lack what an older test bed did not write, all with a verdict
        # (so that a seed may repeat), none accepted
        summary = {"scenario": "attrd-rejoin-restart", "seed": 3}
        verdict = {"result": "rejected", "observations": 5, "consumed": 2, "configs": 7}
        today = datetime.date.today()
        record = validate.campaign([(summary, verdict)] * 2, "attrd", ["b", "a"], "c", None, 9)
        self.assertIn(record.pop("date"), {today.isoformat(), datetime.date.today().isoformat()})
        self.assertEqual(record, {
            "kind": "trace", "area": "attrd", "targets": ["a", "b"], "commit": "c", "pacemaker": "2.1.11",
            "params": {"model": "attrd", "scenario": "attrd-rejoin-restart", "faults": [],
                       "workload": ["crm_attribute"], "runs": 2, "seeds": [3, 3], "testbed_commits": [],
                       "max_configs": 9},
            "result": {"events": 0, "observations": 10, "accepted": 0, "rejected": 2}})

    def test_campaign_options(self) -> None:
        d, path, exe = self.run_dir(), self.dir / "c.json", self.fake(self.answer("accepted"))
        for options in (["--area", "a"], ["--target", "a/t"]):
            with self.subTest(options=options):
                rc, _, err = self.main(str(d), "--pcmk-model", str(exe), "--campaign", str(path), *options)
                self.assertEqual(rc, 2)
                self.assertIn("--campaign needs --area and at least one --target", err)
                self.assertFalse(path.exists())
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40) as commit:
            self.main(str(d), "--pcmk-model", str(exe), "--campaign", str(path), "--area", "a",
                      "--target", "a/t", "--commit", "b" * 40)
        commit.assert_called_once_with("b" * 40)
        with self.assertRaises(SystemExit) as e:
            self.main(str(d), "--model", "other", "--pcmk-model", str(exe))
        self.assertEqual(e.exception.code, 2)

    def test_model_cib(self) -> None:
        # The CIB managers' reducer and model: the run's trace is the CIB reducer's, written
        # beside the attribute manager's, and pcmk-model is asked for that model, which the
        # verdict and the campaign record.
        d = self.run_dir()
        (d / "trace.json").write_text("{}")
        args = self.dir / "args"
        exe = self.fake(self.answer("accepted"))
        exe.write_text(exe.read_text().replace("cat > /dev/null", f'echo "$@" > {args}; cat > /dev/null'))
        trace = {"nodes": 1, "pings": 0, "requests": [], "sequences": [[], []]}
        path = self.dir / "c.json"
        with mock.patch.dict(validate.REDUCERS, {"cib": (lambda _: trace, reduce_cib.UnsupportedError)}), \
                mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            rc, out, _ = self.main(str(d), "--model", "cib", "--pcmk-model", str(exe), "--campaign",
                                   str(path), "--area", "cluster", "--target", "cluster/t")
        self.assertEqual(rc, 0, out)
        self.assertEqual(args.read_text().split()[:3], ["validate", "--model", "cib"])
        self.assertEqual(json.loads((d / "cib-trace.json").read_text()), trace)
        self.assertEqual((d / "trace.json").read_text(), "{}")
        self.assertEqual(json.loads((d / "cib-validation.json").read_text())["model"], "cib")
        self.assertTrue((d / "cib-validate.out.json").exists())
        self.assertEqual(json.loads(path.read_text())["params"]["model"], "cib")
        # a run the reducer does not take: no trace or answer is left from before
        def refuse(_: object) -> dict[str, Any]:
            raise reduce_cib.UnsupportedError("a reason")
        with mock.patch.dict(validate.REDUCERS, {"cib": (refuse, reduce_cib.UnsupportedError)}):
            rc, out, _ = self.main(str(d), "--model", "cib", "--pcmk-model", str(exe))
        self.assertEqual(rc, 2)
        self.assertIn("unsupported (a reason)", out)
        self.assertFalse((d / "cib-trace.json").exists() or (d / "cib-validate.out.json").exists())
        self.assertEqual(json.loads((d / "cib-validation.json").read_text()),
                         {"model": "cib", "result": "unsupported", "reason": "a reason"})

    def test_campaign_with_runs_without_a_verdict(self) -> None:
        runs = [self.run_dir(f"run-{i}", i) for i in range(4)]
        (runs[2] / "events.jsonl").write_text("")
        verdicts = {"run-0": "accepted", "run-1": "inconclusive", "run-3": "rejected"}
        real = validate.validate_run

        def one(run_dir: Path, _exe: Path, *args: Any) -> dict[str, Any]:
            return real(run_dir, self.fake(self.answer(verdicts.get(run_dir.name, "none"))), *args)
        path = self.dir / "c.json"
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40), \
                mock.patch.object(validate, "validate_run", side_effect=one):
            rc, out, err = self.main(*map(str, runs), "--pcmk-model", str(self.fake(None)),
                                     "--campaign", str(path), "--area", "attrd", "--target", "attrd/t")
        self.assertEqual((rc, err), (2, ""), out)
        self.assertIn(f"campaign written to {path}: 1 accepted, 1 rejected, 2 without a verdict", out)
        record = json.loads(path.read_text())
        self.assertEqual((record["params"]["runs"], record["params"]["seeds"]), (4, [0, 1, 2, 3]))
        self.assertEqual(record["result"], {
            "events": 4 * 9163, "observations": 294, "accepted": 1, "rejected": 1, "no_verdict": [
                {"seed": 1, "result": "inconclusive",
                 "reason": "100/147 observations, 7 configurations"},
                {"seed": 2, "result": "unsupported", "reason": "no nodes"}],
            "transitions": {"deliver": {"runs": 1, "steps": 3}, "crash": {"runs": 0, "steps": 0}},
            "properties": {"agreement": {"runs": 1, "checked": 4, "violated": []}}})

    def test_no_campaign_with_a_seed_twice_and_no_verdict(self) -> None:
        runs = [self.run_dir("a", 1), self.run_dir("b", 1)]
        (runs[1] / "events.jsonl").write_text("")
        path = self.dir / "c.json"
        path.write_text("an earlier record")
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            rc, _, err = self.main(*map(str, runs), "--pcmk-model", str(self.fake(self.answer("accepted"))),
                                   "--campaign", str(path), "--area", "attrd", "--target", "attrd/t")
        self.assertEqual(rc, 2)
        self.assertIn("two runs have the same seed", err)
        self.assertFalse(path.exists())

    def test_no_campaign_without_verdicts(self) -> None:
        path = self.dir / "c.json"
        d = self.run_dir()
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            rc, _, err = self.main(str(d), "--pcmk-model", str(self.fake(self.answer("inconclusive"))),
                                   "--campaign", str(path), "--area", "attrd", "--target", "attrd/t")
        self.assertEqual(rc, 2)
        self.assertIn("--campaign: no run has a verdict", err)
        self.assertFalse(path.exists())
        runs = [self.run_dir("a", scenario="attrd-rejoin-restart"),
                self.run_dir("b", scenario="attrd-rejoin-fenced")]
        with mock.patch.object(validate, "campaign_commit", return_value="a" * 40):
            rc, _, err = self.main(*map(str, runs), "--pcmk-model", str(self.fake(self.answer("rejected"))),
                                   "--campaign", str(path), "--area", "attrd", "--target", "attrd/t")
        self.assertEqual(rc, 2)
        self.assertIn("several scenarios", err)

    @unittest.skipUnless(MODEL.exists(), "pcmk-model is not built")
    def test_real_run(self) -> None:
        d = self.run_dir()
        rc, out, _ = self.main(str(d))
        self.assertEqual(rc, 0, out)
        verdict = json.loads((d / "validation.json").read_text())
        self.assertEqual((verdict["result"], verdict["consumed"], verdict["observations"]),
                         ("accepted", 246, 246))
        taken = verdict["transitions"]
        self.assertEqual((len(taken), taken["crash"], taken["boot"], taken["hang"]), (19, 1, 4, 0))
        self.assertEqual({k: p["checked"] > 0 for k, p in verdict["properties"].items()},
                         {"agreement": True, "wait-local": False, "wait-cluster": False,
                          "wait-cluster-stable": False, "no-undefined-behaviour": True})


if __name__ == "__main__":
    unittest.main()
