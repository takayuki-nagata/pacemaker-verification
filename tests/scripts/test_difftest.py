# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the differential-test driver (difftest/), without the oracle.

Run with the other tests (see AGENTS.md, "Checks").
"""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from collections import Counter
from pathlib import Path
from typing import Any

from difftest import cib, driver, run, scores

ROOT = Path(__file__).resolve().parents[2]

PY = sys.executable


def echo_cmd(answers: list[str]) -> list[str]:
    """A program that reads its input and prints the given lines, one per input line."""
    script = (
        "import sys\n"
        f"answers = {answers!r}\n"
        "for i, _ in enumerate(sys.stdin):\n"
        "    print(answers[i % len(answers)])\n"
    )
    return [PY, "-I", "-c", script]


class CompareTest(unittest.TestCase):
    def test_classifies(self) -> None:
        reqs = [{"op": "x", "input": i} for i in range(5)]
        model = [{"ok": 1}, {"unsupported": "r"}, {"ok": 2}, {"error": "e"}, {"ok": 3}]
        oracle = [{"ok": 1}, {"ok": 9}, {"ok": 3}, {"error": "e"}, {"error": "h"}]
        s = driver.compare(reqs, model, oracle)
        self.assertEqual((s.agree, s.skipped, len(s.disagreements), s.compared), (1, 1, 3, 4))
        self.assertEqual(s.disagreements, [
            driver.Disagreement({"op": "x", "input": 2}, {"ok": 2}, {"ok": 3}),
            driver.Disagreement({"op": "x", "input": 3}, {"error": "e"}, {"error": "e"}),
            driver.Disagreement({"op": "x", "input": 4}, {"ok": 3}, {"error": "h"}),
        ])

    def test_tallies_by_operation(self) -> None:
        reqs = [{"op": "a", "input": 1}, {"op": "a", "input": 2}, {"op": "b", "input": 3}]
        s = driver.compare(reqs, [{"ok": 1}, {"unsupported": "r"}, {"ok": 1}],
                           [{"ok": 1}, {"ok": 1}, {"ok": 2}])
        s.add(driver.compare(reqs[:1], [{"ok": 1}], [{"ok": 1}]))
        self.assertEqual(s.by_op, {"a": {"agree": 2, "disagree": 0, "skipped": 1},
                                   "b": {"agree": 0, "disagree": 1, "skipped": 0}})

    def test_count_mismatch_is_an_error(self) -> None:
        message = "^answer counts differ: 1 requests, 0 from the model, 2 from the oracle$"
        with self.assertRaisesRegex(ValueError, message):
            driver.compare([{}], [], [{}, {}])

    def test_a_request_that_is_not_an_object_has_no_operation(self) -> None:
        s = driver.compare([1],  # type: ignore[list-item]  # what a corpus line may hold
                           [{"ok": 1}], [{"ok": 1}])
        self.assertEqual(s.by_op, {"None": {"agree": 1, "disagree": 0, "skipped": 0}})

    def test_run_batches(self) -> None:
        reqs = [{"op": "add_scores", "input": {"a": i, "b": 0}} for i in range(7)]
        s = driver.run(echo_cmd(['{"ok":1}']), echo_cmd(['{"ok":1}', '{"ok":2}']), reqs,
                       scores.to_oracle, batch=3)
        # batches of 3, 3 and 1: the oracle's answer alternates within each batch
        self.assertEqual((s.agree, len(s.disagreements)), (5, 2))

    def test_compare_wants_ok_alone_from_the_oracle(self) -> None:
        s = driver.compare([{"op": "x"}], [{"ok": 1}], [{"ok": 1, "more": 2}])
        self.assertEqual((s.agree, len(s.disagreements)), (0, 1))

    def test_normalize(self) -> None:
        reqs = [{"op": "x", "input": 0}, {"op": "y", "input": 1}]
        model: list[object] = [{"ok": [1, 2]}, {"ok": [1, 2]}]
        oracle: list[object] = [{"ok": [2, 1]}, {"ok": [2, 1]}]
        seen: list[tuple[str, object]] = []

        def sort_x(op: str, v: object) -> object:
            seen.append((op, v))
            return sorted(v) if op == "x" and isinstance(v, list) else v

        self.assertEqual(driver.compare(reqs, model, oracle).agree, 0)
        s = driver.compare(reqs, model, oracle, sort_x)
        self.assertEqual(s.agree, 1)
        self.assertEqual(s.disagreements, [driver.Disagreement(reqs[1], {"ok": [1, 2]}, {"ok": [2, 1]})])
        self.assertEqual(seen, [("x", [1, 2]), ("x", [2, 1]), ("y", [1, 2]), ("y", [2, 1])])

    def test_run_fails_on_exit_status(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "exited with 3: why$") as cm:
            driver.run_lines([PY, "-I", "-c", "import sys; print('why', file=sys.stderr); sys.exit(3)"], ["x"])
        self.assertTrue(str(cm.exception).startswith(f"{PY} exited"))

    def test_run_lines_feeds_one_line_each_and_keeps_what_is_not_json(self) -> None:
        echo = [PY, "-I", "-c", "import sys\nfor line in sys.stdin: print(line.strip())"]
        self.assertEqual(driver.run_lines(echo, ['{"ok": 1}', "oops", "[2]"]),
                         [{"ok": 1}, {"unparsable": "oops"}, [2]])

    def test_the_model_gets_the_request_as_compact_json(self) -> None:
        echo = [PY, "-I", "-c",
                "import json, sys\nfor line in sys.stdin: print(json.dumps({'ok': line.rstrip('\\n')}))"]
        reqs = [{"op": "x", "input": {"a": [1, 2]}}]
        s = driver.run(echo, echo, reqs, lambda _: '{"op":"x","input":{"a":[1,2]}}')
        self.assertEqual((s.agree, s.disagreements), (1, []))

    def test_run_passes_normalize_on(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["a"]), lambda _: "b",
                       normalize=lambda op, _: op)
        self.assertEqual((s.agree, s.disagreements), (1, []))

    def test_the_model_gets_the_request_as_json(self) -> None:
        wrap = [PY, "-I", "-c", "import json, sys\nfor line in sys.stdin: print(json.dumps({'ok': json.loads(line)}))"]
        reqs = [{"op": "add_scores", "input": {"a": i, "b": 0}} for i in range(3)]
        s = driver.run(wrap, wrap, reqs, json.dumps)
        self.assertEqual((s.agree, s.disagreements), (3, []))


# pcmk-model's stand-in: answers {"ok": input}, or unsupported for the input "skip".
MODEL = [PY, "-I", "-c", (
    "import json, sys\n"
    "for line in sys.stdin:\n"
    "    r = json.loads(line)\n"
    "    print(json.dumps({'unsupported': 'r'} if r['input'] == 'skip' else {'ok': r['input']}))\n"
)]

# The oracle's stand-in: answers {"ok": line}, but goes wrong on some lines.
ORACLE = [PY, "-I", "-c", (
    "import json, os, sys\n"
    "seen = set()\n"
    "for line in sys.stdin:\n"
    "    s = line.strip()\n"
    "    if s == 'skip': sys.exit(7)\n"
    "    if s == 'abort': sys.stdout.flush(); os.abort()\n"
    "    if s == 'exit': sys.exit(3)\n"
    "    if s == 'twice': print(json.dumps({'ok': s}))\n"
    "    if s == 'silent': continue\n"
    "    if s == 'garbage': print('garbage'); continue\n"
    "    if s == 'stderr': print('runtime error: ' + 'x' * 3000, file=sys.stderr)\n"
    "    if s == 'env': s = os.environ.get('HARNESS_TEST', '')\n"
    "    if s == 'needenv' and 'HARNESS_TEST' not in os.environ: sys.exit(9)\n"
    "    print(json.dumps({'ok': s}), flush=True)\n"
    "    if s == 'late': sys.exit(1)\n"
    "    seen.add(s)\n"
    "if {'pair1', 'pair2'} <= seen: sys.exit(5)\n"
)]


def requests_of(inputs: list[str]) -> list[dict[str, Any]]:
    return [{"op": "x", "input": i} for i in inputs]


def line_of(req: dict[str, Any]) -> str:
    return str(req["input"])


class OracleTest(unittest.TestCase):
    def test_unsupported_requests_never_reach_the_oracle(self) -> None:
        def to_oracle(req: dict[str, Any]) -> str:
            self.assertNotEqual(req["input"], "skip")
            return line_of(req)

        s = driver.run(MODEL, ORACLE, requests_of(["a", "skip", "b", "skip"]), to_oracle)
        self.assertEqual((s.agree, s.skipped, s.disagreements), (2, 2, []))
        self.assertEqual(s.by_op, {"x": {"agree": 2, "disagree": 0, "skipped": 2}})

    def test_a_batch_of_unsupported_requests_runs_no_oracle(self) -> None:
        s = driver.run(MODEL, ["/nonexistent/oracle"], requests_of(["skip", "skip"]), line_of)
        self.assertEqual((s.skipped, s.compared), (2, 0))

    def test_each_line_that_goes_wrong_alone_is_found(self) -> None:
        # "twice" and "silent" in one run would cancel out in the count (see the driver's
        # docstring): they stay in different runs at every batch size here.
        bad = ["abort", "twice", "exit", "garbage", "silent", "stderr", "late"]
        inputs = [f"ok{i}" for i in range(20)]
        for k, b in enumerate(bad):
            inputs.insert(3 * k + 1, b)
        for batch in (1, 7, 100):
            with self.subTest(batch=batch):
                s = driver.run(MODEL, ORACLE, requests_of(inputs), line_of, batch=batch)
                self.assertEqual(s.agree, 20)
                self.assertEqual([d.request["input"] for d in s.disagreements], bad)
                for d in s.disagreements:
                    self.assertEqual(d.model, {"ok": d.request["input"]})
                    self.assertIsInstance(d.oracle, dict)
                    assert isinstance(d.oracle, dict)
                    self.assertEqual(set(d.oracle), {"fault"})
                faults = {d.request["input"]: d.oracle["fault"] for d in s.disagreements
                          if isinstance(d.oracle, dict)}
                self.assertEqual(faults["exit"], {"returncode": 3, "stdout": "", "stderr": ""})
                self.assertEqual(faults["abort"]["returncode"], -6)
                self.assertEqual(faults["twice"]["stdout"], '{"ok": "twice"}\n' * 2)
                self.assertEqual(faults["silent"], {"returncode": 0, "stdout": "", "stderr": ""})
                self.assertEqual(faults["garbage"]["stdout"], "garbage\n")
                self.assertEqual(faults["late"], {"returncode": 1, "stdout": '{"ok": "late"}\n', "stderr": ""})
                self.assertEqual(s.unattributed, [])
                err = faults["stderr"]
                self.assertEqual((err["returncode"], err["stdout"]), (0, '{"ok": "stderr"}\n'))
                self.assertEqual(err["stderr"], ("x" * 3000 + "\n")[-driver.FAULT_TEXT:])

    def test_a_run_that_goes_wrong_with_no_line_to_blame_is_kept(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["a", "pair1", "b", "pair2", "c"]), line_of)
        self.assertEqual((s.agree, s.disagreements), (5, []))
        self.assertEqual(s.unattributed, [{"fault": {"returncode": 5, "stderr": "", "stdout": "".join(
            f'{{"ok": "{x}"}}\n' for x in ["a", "pair1", "b", "pair2", "c"])}}])
        total = driver.Summary()
        total.add(s)
        total.add(s)
        self.assertEqual(len(total.unattributed), 2)

    def test_a_line_to_blame_does_not_hide_another_failure(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["pair1", "exit", "pair2"]), line_of)
        self.assertEqual([d.request["input"] for d in s.disagreements], ["exit"])
        self.assertEqual(s.unattributed, [{"fault": {"returncode": 5, "stderr": "",
                                                     "stdout": '{"ok": "pair1"}\n{"ok": "pair2"}\n'}}])

    def test_a_failure_is_kept_once_per_batch(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["pair1", "pair2", "a", "b"]), line_of)
        self.assertEqual((s.agree, len(s.unattributed)), (4, 1))

    def test_a_run_that_does_not_end_in_time_faults(self) -> None:
        real = driver.execute

        def execute(cmd: list[str], lines: list[str], env: Any = None,
                    timeout: float | None = None) -> driver.Output:
            if cmd == ORACLE:
                self.assertEqual(timeout, 1.5)
            if "hang" in lines:
                return driver.Output(-9, "partial\n", "", timeout)
            return real(cmd, lines, env)

        with unittest.mock.patch.object(driver, "execute", side_effect=execute):
            s = driver.run(MODEL, ORACLE, requests_of(["a", "hang", "b"]), line_of,
                           oracle_timeout=1.5)
        self.assertEqual((s.agree, [d.request["input"] for d in s.disagreements], s.unattributed),
                         (2, ["hang"], []))
        self.assertEqual(s.disagreements[0].oracle, {"fault": {
            "returncode": -9, "timeout": 1.5, "stdout": "partial\n", "stderr": ""}})

    def test_execute_kills_a_run_that_does_not_end_in_time_with_what_it_started(self) -> None:
        # The child keeps the output pipe open: killing only the oracle would leave
        # communicate() waiting for it. The timeout only bounds how long the test takes.
        hang = [PY, "-I", "-c", (
            "import subprocess, sys, time\n"
            "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(3600)'])\n"
            "print('part\\r\\nial', flush=True)\n"
            "time.sleep(3600)\n")]
        out = driver.execute(hang, [], timeout=5.0)
        self.assertEqual((out.returncode, out.stdout, out.timeout), (-9, "part\nial\n", 5.0))
        self.assertIsNone(driver.execute(ORACLE, ["a"]).timeout)

    def test_execute_gives_up_on_the_output_of_a_process_that_left_the_session(self) -> None:
        hang = [PY, "-I", "-c", (
            "import subprocess, sys, time\n"
            "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(3600)'],\n"
            "                 start_new_session=True)\n"
            "time.sleep(3600)\n")]
        with unittest.mock.patch.object(driver, "KILL_GRACE", 0.5):
            out = driver.execute(hang, [], timeout=3.0)
        self.assertEqual((out.returncode, out.stdout, out.stderr, out.timeout), (-9, "", "", 3.0))

    def test_execute_kills_the_oracle_when_interrupted(self) -> None:
        with (unittest.mock.patch.object(subprocess.Popen, "communicate",
                                         side_effect=KeyboardInterrupt),
              unittest.mock.patch.object(os, "killpg") as killpg,
              self.assertRaises(KeyboardInterrupt)):
            driver.execute(ORACLE, ["a"])
        self.assertEqual(killpg.call_args.args[1], signal.SIGKILL)

    def test_an_oracle_that_goes_wrong_with_no_lines_stops_the_test(self) -> None:
        broken = [PY, "-I", "-c", "import sys; sys.stdin.read(); sys.exit('bad ASAN_OPTIONS')"]
        with self.assertRaises(driver.OracleBrokenError) as cm:
            driver.run(MODEL, broken, requests_of([f"x{i}" for i in range(10)]), line_of)
        self.assertEqual(cm.exception.first, {"fault": {
            "returncode": 1, "stdout": "", "stderr": "bad ASAN_OPTIONS\n"}})
        self.assertIn("no lines to answer", str(cm.exception))
        talks = [PY, "-I", "-c", "import sys; sys.stdin.read(); print('hello')"]
        with self.assertRaises(driver.OracleBrokenError):  # exit 0 is not enough
            driver.run(MODEL, talks, requests_of(["x"]), line_of)

    def test_an_oracle_that_goes_wrong_on_every_line_is_bisected(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["exit"] * 5), line_of)
        self.assertEqual((s.agree, len(s.disagreements), s.unattributed), (0, 5, []))

    def test_the_oracle_is_tried_with_no_lines_once(self) -> None:
        real = driver.execute
        calls: list[list[str]] = []

        def execute(cmd: list[str], lines: list[str], env: Any = None,
                    timeout: float | None = None) -> driver.Output:
            calls.append(list(lines))
            return real(cmd, lines, env, timeout)

        with unittest.mock.patch.object(driver, "execute", side_effect=execute):
            driver.run(MODEL, ORACLE, requests_of(["exit", "exit", "a", "exit"]), line_of, batch=1)
            self.assertEqual(calls.count([]), 1)  # the first run went wrong, none right yet
            calls.clear()
            driver.run(MODEL, ORACLE, requests_of(["a", "exit"]), line_of, batch=1)
            self.assertEqual(calls.count([]), 0)  # a run went right first

    def test_only_the_first_faults_keep_what_the_oracle_wrote(self) -> None:
        with unittest.mock.patch.object(driver, "FAULT_BODIES", 2):
            s = driver.run(MODEL, ORACLE, requests_of(["a", "exit", "exit", "exit", "b"]), line_of,
                           batch=1)
        self.assertEqual([d.oracle for d in s.disagreements], [
            {"fault": {"returncode": 3, "stdout": "", "stderr": ""}},
            {"fault": {"returncode": 3, "stdout": "", "stderr": ""}},
            {"fault": {"returncode": 3, "elided": True}}])

    def test_unattributed_faults_count_towards_the_bodies_kept(self) -> None:
        with unittest.mock.patch.object(driver, "FAULT_BODIES", 1):
            s = driver.run(MODEL, ORACLE, requests_of(["pair1", "pair2", "exit"]), line_of)
        self.assertEqual(s.disagreements[0].oracle, {"fault": {"returncode": 3, "stdout": "",
                                                               "stderr": ""}})
        self.assertEqual(s.unattributed, [{"fault": {"returncode": 5, "elided": True}}])

    def test_oracle_lines_of_nothing_runs_nothing(self) -> None:
        self.assertEqual(driver.oracle_lines(["/nonexistent/oracle"], []), [])

    def test_oracle_lines_answers_each_line(self) -> None:
        self.assertEqual(driver.oracle_lines(ORACLE, ["a", "exit", "b"])[::2], [{"ok": "a"}, {"ok": "b"}])

    def test_the_oracle_gets_the_environment_when_it_bisects(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["needenv", "exit", "env"]), line_of,
                       oracle_env={"HARNESS_TEST": "env"})
        self.assertEqual((s.agree, [d.request["input"] for d in s.disagreements], s.unattributed),
                         (2, ["exit"], []))

    def test_the_oracle_gets_the_environment(self) -> None:
        s = driver.run(MODEL, ORACLE, requests_of(["env"]), line_of,
                       oracle_env={"HARNESS_TEST": "env"})
        self.assertEqual(s.agree, 1)

    def test_a_model_answering_too_few_lines_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "2 requests, 1 from the model"):
            one_answer = [PY, "-I", "-c", "import sys; sys.stdin.read(); print('{}')"]
            driver.run(one_answer, ORACLE, requests_of(["a", "b"]), line_of)

    def test_output_that_is_not_utf8_is_kept(self) -> None:
        out = driver.execute([PY, "-I", "-c", "import sys; sys.stdout.buffer.write(b'\\xff\\xfe\\n')"], [])
        self.assertEqual(out.stdout, "\udcff\udcfe\n")

    def test_oracle_env_turns_leak_detection_off_unless_set(self) -> None:
        with unittest.mock.patch.dict("os.environ", {"KEEP": "1"}, clear=True):
            self.assertEqual(run.oracle_env(), {"KEEP": "1", "ASAN_OPTIONS": "detect_leaks=0"})
        with unittest.mock.patch.dict("os.environ", {"ASAN_OPTIONS": "x=1"}, clear=True):
            self.assertEqual(run.oracle_env(), {"ASAN_OPTIONS": "x=1"})


class MainTest(unittest.TestCase):
    """run.main with stand-ins for pcmk-model and the score harness."""

    def stand_in(self, d: Path, name: str, body: str) -> Path:
        path = d / name
        path.write_text(f"#!{PY} -I\nimport json, sys\n{body}", encoding="utf-8")
        path.chmod(0o755)
        return path

    def main(self, harness_body: str) -> tuple[int, Path]:
        d = Path(self.enterContext(tempfile.TemporaryDirectory()))
        model = self.stand_in(d, "model", "for line in sys.stdin: print(json.dumps({'ok': 0}))\n")
        self.stand_in(d, "scores", harness_body)
        record = d / "campaign.json"
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            rc = run.main(["scores", "--harness", str(d), "--model", str(model), "--count", "0",
                           "--campaign", str(record), "--commit", "f" * 40])
        return rc, record

    def test_a_clean_run(self) -> None:
        with unittest.mock.patch.object(run, "head_commit", side_effect=OSError):
            rc, record = self.main("for line in sys.stdin: print(json.dumps({'ok': 0}))\n")
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(record.read_text(encoding="utf-8"))["result"]["disagree"], 0)

    def test_a_run_with_no_request_to_blame_fails_without_a_campaign(self) -> None:
        body = ("seen = set()\n"
                "for line in sys.stdin:\n"
                "    seen.add(line.strip())\n"
                "    print(json.dumps({'ok': 0}))\n"
                "sys.exit(5 if {'readable 0', 'readable 1'} <= seen else 0)\n")
        with unittest.mock.patch.object(run, "head_commit", side_effect=OSError):
            rc, record = self.main(body)
        self.assertEqual(rc, 1)
        self.assertFalse(record.exists())


    def test_a_harness_that_never_goes_right_is_a_setup_error(self) -> None:
        with unittest.mock.patch.object(run, "head_commit", side_effect=OSError):
            rc, record = self.main("sys.stdin.read(); sys.exit(4)\n")
        self.assertEqual(rc, 2)
        self.assertFalse(record.exists())

    def test_the_harness_timeout_reaches_the_driver(self) -> None:
        d = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("model", "scores"):
            self.stand_in(d, name, "for line in sys.stdin: print(json.dumps({'ok': 0}))\n")
        with (unittest.mock.patch.object(driver, "run", wraps=driver.run) as spy,
              contextlib.redirect_stdout(io.StringIO())):
            rc = run.main(["scores", "--harness", str(d), "--model", str(d / "model"),
                           "--count", "0", "--oracle-timeout", "7.5"])
        self.assertEqual((rc, spy.call_args.kwargs["oracle_timeout"]), (0, 7.5))


class CampaignTest(unittest.TestCase):
    def test_record(self) -> None:
        reqs = [{"op": "add_scores", "input": 1}, {"op": "char2score", "input": 2},
                {"op": "char2score", "input": 3}]
        s = driver.compare(reqs, [{"ok": 1}, {"ok": 1}, {"unsupported": "r"}],
                           [{"ok": 1}, {"ok": 2}, {"ok": 1}])
        rec = run.campaign("scores", s, 3, 7, "f" * 40, "tag")
        self.assertEqual(rec["targets"], ["scores/add_scores", "scores/char2score"])
        self.assertEqual(rec["result"]["by_target"]["scores/char2score"],
                         {"compared": 1, "agree": 0, "disagree": 1, "skipped": 1})
        self.assertEqual((rec["result"]["compared"], rec["result"]["skipped"]), (2, 1))
        self.assertEqual((rec["params"], rec["image"], rec["kind"]), ({"seed": 3, "count": 7}, "tag", "difftest"))
        self.assertNotIn("id", rec)


class ScoresTest(unittest.TestCase):
    def test_encode_str(self) -> None:
        self.assertEqual(scores.encode_str(None), "null")
        self.assertEqual(scores.encode_str(""), "x")
        self.assertEqual(scores.encode_str(" -1"), "x202d31")

    def test_to_oracle(self) -> None:
        self.assertEqual(scores.to_oracle({"op": "add_scores", "input": {"a": 1, "b": -2}}), "add 1 -2")
        self.assertEqual(scores.to_oracle({"op": "readable_score", "input": {"score": 5}}), "readable 5")
        self.assertEqual(
            scores.to_oracle({"op": "char2score", "input": {"score": "red"}}), "char2score x726564 0 0 0"
        )
        self.assertEqual(
            scores.to_oracle({"op": "parse_score", "input": {
                "score": None, "default": 4, "health": {"red": 1, "yellow": 2, "green": 3}}}),
            "parse null 4 1 2 3",
        )

    def test_requests_are_deterministic_and_cover_every_operation(self) -> None:
        a = list(scores.requests(seed=7, count=50))
        b = list(scores.requests(seed=7, count=50))
        self.assertEqual(a, b)
        self.assertEqual({r["op"] for r in a},
                         {"add_scores", "readable_score", "char2score", "parse_score"})
        for r in a:
            scores.to_oracle(r)  # every request has an oracle line

    def test_hand_written_requests(self) -> None:
        """Every fixed string with the scores of the colours set and left out, and with
        defaults on both sides of the bounds."""
        reqs = list(scores.requests(seed=0, count=0))
        strings = [None, *scores.UPSTREAM_STRINGS, *scores.EDGE_STRINGS]
        colours = {"red": 10, "yellow": 20, "green": -30}
        self.assertEqual([r["input"] for r in reqs if r["op"] == "char2score"],
                         [i for s in strings for i in ({"score": s}, {"score": s, "health": colours})])
        self.assertEqual([r["input"] for r in reqs if r["op"] == "parse_score"],
                         [{"score": s, "default": d, "health": colours} for s in strings
                          for d in (0, 5, scores.INF + 1, -scores.INF - 1, scores.INT_MIN)])

    def test_random_requests_reach_the_kinds_of_input(self) -> None:
        """Together the assertions fail when a kind of input is lost: mutation testing leaves
        the generators out."""
        fixed = len(list(scores.requests(seed=0, count=0)))
        reqs = list(scores.requests(seed=0, count=2000))[fixed:]

        def values(op: str, key: str) -> list[Any]:
            return [r["input"][key] for r in reqs if r["op"] == op]

        def far(n: int) -> bool:
            return all(abs(n - b) > 3 for b in scores.BOUNDARY_INTS)

        for op, key in (("add_scores", "a"), ("add_scores", "b"), ("readable_score", "score"),
                        ("parse_score", "default")):
            with self.subTest(op=op, key=key):
                numbers = values(op, key)
                self.assertTrue(set(scores.BOUNDARY_INTS) <= set(numbers))
                self.assertTrue(any(n < scores.INT_MIN for n in numbers))
                self.assertTrue(any(n > scores.INT_MAX for n in numbers))
                self.assertGreater(sum(far(n) and abs(n) <= 2 * scores.INF for n in numbers), 100)
                self.assertGreater(sum(far(n) and abs(n) > 2 * scores.INF for n in numbers), 100)

        strings = values("parse_score", "score")
        self.assertIn("", strings)
        self.assertTrue(set(scores.WORDS) <= set(strings))
        for word in ("infinity", "red"):  # in mixed case
            self.assertTrue(any(s.lower() == word and s not in (word, word.upper()) for s in strings), word)
        patterns = [
            r"[ \t\n\v\f\r+\-0-9aI]*[-+][-+ ][ \t\n\v\f\r+\-0-9aI]*",  # strtoll's characters in any order
            r"[\x01-\x7f]*[\x01-\x08][\x01-\x7f]*",  # any ASCII, control characters included
            r"\d{20,}", r"-\d{20,}", r"\+\d{20,}", r"[ \t\n\v\f\r]{3}\d{9,}", r"-\d{4,7}",
            *(r"\d{9,}" + re.escape(suffix) for suffix in ("x", " ", ".5", "e3", "INFINITY"))]
        for pattern in patterns:
            with self.subTest(pattern=pattern):
                self.assertTrue(any(re.fullmatch(pattern, s) for s in strings))

        for op in ("char2score", "parse_score"):
            for colour in ("red", "yellow", "green"):
                with self.subTest(op=op, colour=colour):
                    health = [h[colour] for h in values(op, "health")]
                    self.assertIn(0, health)
                    self.assertTrue({scores.INT_MIN, scores.INT_MAX} <= set(health))
                    self.assertGreater(sum(map(far, health)), 100)


CONTENT_DIGESTS = {"cib_elements": "4ebd9335b2411e2b", "cib_attributes": "c30736169859709a"}


class CibTest(unittest.TestCase):
    def test_to_oracle(self) -> None:
        v = cib.version("1", None, "")
        self.assertEqual(
            cib.to_oracle({"op": "cib_replace", "input": {"existing": v, "replacement": cib.version("2", "x", "-1")}}),
            "replace x31 null x x32 x78 x2d31",
        )
        self.assertEqual(
            cib.to_oracle({"op": "cib_apply_patchset", "input": {
                "current": v, "format": "2", "removed": None, "added": v, "in_cib": True}}),
            "patch x31 null x x32 1 0 null null null 1 x31 null x",
        )
        # in_cib is false unless it is true, and a version that is not an object reads as absent
        self.assertEqual(
            cib.to_oracle({"op": "cib_apply_patchset", "input": {
                "current": 3, "format": None, "removed": v, "added": None, "in_cib": 1}}),
            "patch null null null null 0 1 x31 null x 0 null null null",
        )
        with self.assertRaisesRegex(ValueError, "not a CIB operation"):
            cib.to_oracle({"op": "add_scores", "input": {}})

    def test_requests_are_deterministic_and_cover_every_operation(self) -> None:
        a = list(cib.requests(seed=7, count=50))
        self.assertEqual(a, list(cib.requests(seed=7, count=50)))
        self.assertEqual({r["op"] for r in a}, {"cib_replace", "cib_apply_patchset", *cib.CONTENT_OPS})
        for r in a:
            cib.to_oracle(r)  # every request has an oracle line

    def test_hand_written_requests(self) -> None:
        """Every pair of versions with fields 0 to 2, every edge value in every field on both
        sides, and every format with every layout."""
        reqs = list(cib.requests(seed=0, count=0))
        replace = [r["input"] for r in reqs if r["op"] == "cib_replace"]
        self.assertEqual(len(replace), 27 * 27 + 2 * 3 * len(cib.EDGE_VALUES))
        self.assertIn({"existing": cib.version("0", "2", "1"), "replacement": cib.version("1", "0", "0")}, replace)
        base = {"admin_epoch": "1", "epoch": "1", "num_updates": "1"}
        # compared with ==: assertEqual's diff of long lists is too slow for mutation testing
        self.assertTrue(replace[27 * 27:] == [
            i for f in cib.FIELDS for s in cib.EDGE_VALUES
            for i in ({"existing": base, "replacement": {**base, f: s}},
                      {"existing": {**base, f: s}, "replacement": base})])
        self.assertEqual(cib.PATCH_CURRENT, [
            {"admin_epoch": "1", "epoch": "1", "num_updates": "1"},
            {"admin_epoch": None, "epoch": None, "num_updates": None},
            {"admin_epoch": "-5", "epoch": "x", "num_updates": "-1"},
            {"admin_epoch": "0", "epoch": "0", "num_updates": "2147483646"},
            {"admin_epoch": "0", "epoch": "0", "num_updates": "2147483647"}])
        self.assertEqual(cib.PATCH_REMOVED, [{"admin_epoch": "1", "epoch": "1", "num_updates": "0"},
                                             {"admin_epoch": "1", "epoch": "1", "num_updates": "2"},
                                             {"admin_epoch": "0", "epoch": "1", "num_updates": "1"},
                                             {"admin_epoch": "1", "epoch": "2", "num_updates": "1"},
                                             {"admin_epoch": "1", "epoch": None, "num_updates": "1"}])
        self.assertEqual(cib.PATCH_ADDED, [{"admin_epoch": "1", "epoch": "1", "num_updates": "2"},
                                           {"admin_epoch": "1", "epoch": "0", "num_updates": "9"}])
        patch = [r["input"] for r in reqs if r["op"] == "cib_apply_patchset"]
        self.assertTrue(patch == [
            {"current": c, "format": fmt, "removed": rm, "added": ad, "in_cib": in_cib}
            for c in cib.PATCH_CURRENT for fmt in cib.FORMATS
            for rm in (None, c, *cib.PATCH_REMOVED) for ad in (None, c, *cib.PATCH_ADDED)
            for in_cib in (False, True)])

    def test_the_xml_of_a_cib(self) -> None:
        """The same content in the two readings of it."""
        head = '<cib crm_feature_set="3.19.6" validate-with="none" admin_epoch="1" epoch="5" num_updates="3"'
        content: list[cib.Change] = [("configuration", 0, 1), ("configuration", 3, 1), ("status", 2, 1),
                                     ("cib", 0, 1), ("cib", 2, 7)]
        c = cib.whole("1.5.3", content)
        self.assertEqual(c["content"][1], {"key": {"section": "configuration", "id": 3}, "value": 1})
        cases = {
            "cib_elements": '<configuration><item id="c0" value="1"/><item id="c3" value="1"/></configuration>'
                            '<status><item id="s2" value="1"/></status>',
            "cib_attributes": '<configuration><item id="c0"/><item id="c1" value="1"/></configuration>'
                              '<status><item id="s1"/></status>'}
        for op, inside in cases.items():
            with self.subTest(op=op):
                text = f'{head} have-quorum="1" remote-tls-port="7">{inside}</cib>'
                self.assertEqual(cib.cib_xml(op, c), text)
        self.assertEqual(cib.content("cib_elements", cib.cib_xml("cib_elements", c)), ("1.5.3", c["content"]))
        # an element with an attribute has two keys, and the answer is sorted whatever the order
        text = (f'{head} no-quorum-panic="4"><configuration><item id="c1" value="2"/><item id="c0"/></configuration>'
                "<status/></cib>")
        self.assertEqual(cib.content("cib_attributes", text), ("1.5.3", cib.entries(
            [("configuration", 0, 1), ("configuration", 2, 1), ("configuration", 3, 2), ("cib", 1, 4)])))

    def test_content_refuses_what_the_requests_cannot_make(self) -> None:
        good = cib.cib_xml("cib_elements", cib.whole("1.5.3", []))
        self.assertEqual(cib.content("cib_elements", good), ("1.5.3", []))
        for bad in (good.replace("3.19.6", "3.19.7"), good.replace(' validate-with="none"', ""),
                    good.replace("<status></status>", ""), good.replace("status", "state"),
                    good.replace("<cib ", '<cib cib-last-written="x" '), good.replace("<status>", '<status a="1">'),
                    good.replace("<status>", "<status>x"), good.removesuffix(">"),
                    *(good.replace("<status>", f"<status>{e}") for e in (
                        "<other id='s0' value='1'/>", "<item value='1'/>", "<item id='s0'/>",
                        "<item id='c0' value='1'/>", "<item id='s0' value='x'/>",
                        "<item id='s0' value='1' x='1'/>",
                        "<item id='s0' value='1'><item id='s1' value='1'/></item>"))):
            with self.subTest(xml=bad), self.assertRaises(ValueError):
                cib.content("cib_elements", bad)
        with self.assertRaisesRegex(ValueError, "^not XML: <cib"):
            cib.content("cib_elements", "<cib")
        with self.assertRaisesRegex(ValueError, "^not a CIB of these requests: <cib/>$"):
            cib.content("cib_elements", "<cib/>")
        # a version attribute that is gone reads as an empty field, which no version of the model has
        self.assertEqual(cib.content("cib_elements", good.replace(' epoch="5"', ""))[0], "1..3")

    def test_normalize(self) -> None:
        c = cib.whole("1.5.3", [("status", 0, 2)])
        xml = cib.cib_xml("cib_elements", c)
        step = {"rc": "ok", "config": False, "xml": xml}
        model = {"rc": "ok", "config": False, "version": "1.5.3", "content": c["content"]}
        self.assertEqual(cib.normalize("cib_elements", [step, step]), [model, model])
        self.assertEqual(cib.normalize("cib_attributes", [step])[0]["content"],  # type: ignore[index]
                         cib.entries([("status", 0, 1), ("status", 1, 2)]))
        self.assertEqual(cib.normalize("cib_elements", [model, 3]), [model, 3])  # the model's stay
        self.assertEqual(cib.normalize("cib_elements", [{"xml": step["xml"]}]),
                         [{"rc": None, "config": None, "version": "1.5.3", "content": c["content"]}])
        bad = {**step, "xml": xml.replace("item", "other")}
        self.assertEqual(cib.normalize("cib_elements", [bad, step]), [bad, model])  # a disagreement
        self.assertEqual(cib.normalize("cib_elements", "ok"), "ok")
        self.assertEqual(cib.normalize("cib_replace", [step]), [step])

    def test_the_operation_of_each_request(self) -> None:
        def hexed(line: str) -> list[str]:
            """The words of an operation, its arguments decoded."""
            return [bytes.fromhex(w[1:]).decode() if w.startswith("x") and len(w) > 2 else w
                    for w in line.split(" ")]

        e, a = "cib_elements", "cib_attributes"
        s0: cib.Change = ("status", 0, 2)
        c: cib.Change = ("configuration", 1, 3)
        both: list[cib.Change] = [("configuration", 2, 1), ("configuration", 3, 3)]  # element 1 and its attribute
        gone: list[cib.Change] = [("status", 0, None), ("status", 1, None)]
        cases: list[tuple[str, dict[str, Any], list[str]]] = [
            (e, {"op": "modify", **cib.entries([c])[0]},
             ["modify", "c", "configuration", '<item id="c1" value="3"/>']),
            (e, cib.patch([s0], "item"), ["modify", "c", "status", '<item id="s0" value="2"/>']),
            (e, cib.patch([s0, ("status", 1, 1)], "section"),
             ["modify", "c", "status", '<status><item id="s0" value="2"/><item id="s1" value="1"/></status>']),
            (e, cib.patch([s0, c], "whole"),
             ["modify", "-", "null", '<cib><configuration><item id="c1" value="3"/></configuration>'
                                     '<status><item id="s0" value="2"/></status></cib>']),
            (e, cib.patch([("cib", 1, 4)], "whole"), ["modify", "-", "null", '<cib no-quorum-panic="4"></cib>']),
            (e, cib.patch([("status", 0, None)], "item"), ["delete", "-", "status", '<item id="s0"/>']),
            (e, cib.patch([("status", 0, None)], "section"),
             ["delete", "-", "status", '<status><item id="s0"/></status>']),
            (e, cib.patch([("status", 0, None), ("configuration", 1, None)], "xpath"),
             ["delete", "xm", "//item[@id='c1']|//item[@id='s0']", "null"]),
            (a, cib.patch(both, "item"), ["modify", "c", "configuration", '<item id="c1" value="3"/>']),
            (a, cib.patch(both[:1], "item"), ["modify", "c", "configuration", '<item id="c1"/>']),
            (a, cib.patch(gone, "item"), ["delete", "-", "status", '<item id="s0"/>']),
            (a, cib.updating("configuration", 1, 3),
             ["modify", "-", "configuration", '<item id="c1" value="3"/>']),
            (a, cib.removing_if("status", 0, 2), ["delete", "xm", "//item[@id='s0' and @value='2']", "null"]),
        ]
        for op, request, expected in cases:
            with self.subTest(op=op, request=request):
                self.assertEqual(hexed(cib.operation(op, request)), expected)
        self.assertEqual(cib.updating("configuration", 1, 3), {
            "op": "patch", "changes": cib.entries(both[1:]), "form": "item", "needs": cib.entries(both[:1]),
            "strict": True})
        self.assertEqual(cib.removing_if("status", 0, 2), {
            "op": "patch", "changes": cib.entries(gone), "form": "xpath", "needs": cib.entries([("status", 1, 2)])})

    def test_the_line_of_a_sequence(self) -> None:
        old = cib.whole("0.0.1", [])
        change: list[cib.Change] = [("status", 0, 2)]
        removal: list[cib.Change] = [("status", 0, None)]
        line = cib.to_oracle({"op": "cib_elements", "input": {"cib": old, "requests": [
            {"op": "replace", "cib": old}, cib.transaction([(change, "section"), (removal, "xpath")]),
            {"op": "transaction", "requests": [cib.entries(change)]}, cib.transaction([]),
            cib.patch(change, "item")]}})
        xml = scores.encode_str(cib.cib_xml("cib_elements", old))
        self.assertEqual(line, " ".join([
            "perform", xml, "5", "replace - null", xml,
            "commit 2", cib.operation("cib_elements", cib.patch(change, "section")),
            cib.operation("cib_elements", cib.patch(removal, "xpath")),
            "commit 1", cib.operation("cib_elements", cib.patch(change, "item")), "commit 0",
            cib.operation("cib_elements", cib.patch(change, "item"))]))

    def test_a_line_holds_the_cibs_in_the_reading_of_its_operation(self) -> None:
        c = cib.whole("1.5.3", [("status", 2, 1), ("status", 3, 4)])
        for op in cib.CONTENT_OPS:
            with self.subTest(op=op):
                xml = scores.encode_str(cib.cib_xml(op, c))
                self.assertEqual(cib.perform_line(op, {"cib": c, "requests": [{"op": "replace", "cib": c}]}),
                                 f"perform {xml} 1 replace - null {xml}")

    def test_malformed_requests_are_refused(self) -> None:
        with self.assertRaises(ValueError):
            cib.cib_xml("cib_elements", {"version": "1.5", "content": []})
        with self.assertRaises(ValueError):  # a form is missing
            cib.perform_line("cib_elements", {"cib": cib.whole("1.5.3", []), "requests": [
                {**cib.transaction([([("status", 0, 1)], "item")] * 2), "forms": ["item"]}]})

    def test_whole_sorts_as_the_model_does(self) -> None:
        mixed: list[cib.Change] = [("cib", 0, 1), ("status", 1, 1), ("status", 0, 1), ("configuration", 5, 1)]
        self.assertEqual(cib.whole("1.2.3", mixed), {"version": "1.2.3", "content": cib.entries(
            [("configuration", 5, 1), ("status", 0, 1), ("status", 1, 1), ("cib", 0, 1)])})

    def test_hand_written_requests_on_the_content(self) -> None:
        """What the hand-written sequences are, by their digest: a change of them has to be one that
        is meant. The assertions before it say what they have to contain."""
        reqs = [r for r in cib.requests(seed=0, count=0) if r["op"] in cib.CONTENT_OPS]
        for op, digest in CONTENT_DIGESTS.items():
            with self.subTest(op=op):
                mine = [r["input"] for r in reqs if r["op"] == op]
                base = mine[0]["cib"]
                self.assertEqual(base["version"], "1.5.3")
                firsts = [i["requests"] for i in mine if len(i["requests"]) == 1]
                replaced = {r["cib"]["version"] for [r] in firsts if r["op"] == "replace"}
                self.assertEqual(replaced, {"1.5.3", "1.5.2", "1.4.9", "0.9.9", "1.5.4", "1.6.0", "2.0.0"})
                self.assertIn([{"op": "replace", "cib": base}], firsts)
                self.assertIn([cib.transaction([])], firsts)
                self.assertEqual({r.get("form") for [r] in firsts if r["op"] == "patch"},
                                 {"item", "section", "whole", "xpath"})
                self.assertEqual([i["cib"]["version"] for i in mine[-12:]],
                                 [v for v in ("0.2147483646.0", "0.0.2147483646", "2147483647.0.0") for _ in range(4)])
                text = json.dumps(mine, sort_keys=True).encode()
                self.assertEqual(hashlib.sha256(text).hexdigest()[:16], digest)

    def test_random_requests_on_the_content_reach_the_kinds_of_input(self) -> None:
        fixed = len(list(cib.requests(seed=0, count=0)))
        reqs = list(cib.requests(seed=0, count=2000))[fixed:]
        for op in cib.CONTENT_OPS:
            with self.subTest(op=op):
                inputs = [r["input"] for r in reqs if r["op"] == op]
                self.assertEqual(len(inputs), 2000)
                self.assertEqual({len(i["requests"]) for i in inputs}, {1, 2, 3, 4})
                requests = [r for i in inputs for r in i["requests"]]
                kinds = Counter(r["op"] for r in requests)
                for kind in ("patch", "replace", "transaction", *(["modify"] if op == "cib_elements" else [])):
                    self.assertGreater(kinds[kind], 300)
                patches = [r for r in requests if r["op"] == "patch"]
                self.assertEqual({r["form"] for r in patches}, {"item", "section", "whole", "xpath"})
                if op == "cib_attributes":
                    lone = [i for i in inputs if any(
                        k["key"]["id"] % 2 == 0 and k["key"]["section"] != "cib"
                        and {**k["key"], "id": k["key"]["id"] + 1} not in [x["key"] for x in i["cib"]["content"]]
                        for k in i["cib"]["content"])]
                    self.assertGreater(len(lone), 300)  # an element without its attribute
                    self.assertGreater(sum("strict" in r for r in patches), 100)
                    self.assertGreater(sum("needs" in r and "strict" not in r for r in patches), 100)
                changes = [c for r in patches for c in cib.changes_of(r["changes"])]
                self.assertEqual({s for s, _, _ in changes}, {"configuration", "status", "cib"})
                self.assertGreater(sum(v is None for _, _, v in changes), 100)
                self.assertEqual({len(r["requests"]) for r in requests if r["op"] == "transaction"}, {1, 2, 3})
                same = sum(r["op"] == "replace" and r["cib"]["content"] == i["cib"]["content"]
                           for i in inputs for r in i["requests"])
                self.assertGreater(same, 50)

    def test_cib_random_requests_reach_the_kinds_of_input(self) -> None:
        """Together the assertions fail when a kind of input is lost: mutation testing leaves
        the generators out."""
        fixed = len(list(cib.requests(seed=0, count=0)))
        reqs = list(cib.requests(seed=0, count=3000))[fixed:]
        replace = [r["input"] for r in reqs if r["op"] == "cib_replace"]
        patch = [r["input"] for r in reqs if r["op"] == "cib_apply_patchset"]
        values = [v[f] for r in replace for v in r.values() for f in cib.FIELDS]
        self.assertTrue(set(cib.EDGE_VALUES) <= set(values))
        self.assertGreater(sum(v is not None and v.lstrip("-").isdigit() and int(v) > 10**6 for v in values), 100)
        self.assertGreater(sum(v is not None and v.startswith("-") and v.lstrip("-").isdigit()
                               and int(v) < -10**6 for v in values), 100)

        def differ(a: dict[str, Any], b: dict[str, Any]) -> list[str]:
            return [f for f in cib.FIELDS if a[f] != b[f]]

        pairs = [(r["existing"], r["replacement"]) for r in replace]
        self.assertGreater(sum(a == b for a, b in pairs), 100)
        for f in cib.FIELDS:
            with self.subTest(field=f):
                # a pair that differs by one in that field alone, either way
                by_one = [int(b[f]) - int(a[f]) for a, b in pairs if differ(a, b) == [f]
                          and a[f] is not None and b[f] is not None
                          and a[f].lstrip("-").isdigit() and b[f].lstrip("-").isdigit()]
                self.assertIn(1, by_one)
                self.assertIn(-1, by_one)
        self.assertTrue(set(cib.FORMATS) <= {p["format"] for p in patch})
        self.assertGreater(sum(p["removed"] is None for p in patch), 100)
        self.assertGreater(sum(p["added"] is None for p in patch), 100)
        self.assertGreater(sum(p["removed"] == p["current"] for p in patch), 100)
        self.assertGreater(sum(p["in_cib"] for p in patch), 100)
