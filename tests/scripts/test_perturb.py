# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/perturb.py: the changes it makes to a trace, what it records with a stand-in
for pcmk-model, and a few changes to a real run (tests/fixtures/trace/) with the built one."""

from __future__ import annotations

import contextlib
import copy
import io
import json
import re
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from testbed import perturb, reduce_controld, validate

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests" / "fixtures" / "trace" / "attrd-rejoin-restart-5"
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"

TRACE: dict[str, Any] = {"nodes": 2, "sequences": [
    [{"t": 1, "kind": "set", "attr": 1, "old": None, "new": "X"}, {"t": 2, "kind": "won"}, {"t": 3, "kind": "won"}],
    [{"t": 1, "kind": "delivered", "msg": "confirm", "peer": 1},
     {"t": 2, "kind": "client", "attr": 1, "value": "x", "delay": None},
     {"t": 3, "kind": "client", "attr": 1, "value": "y", "delay": 2},
     {"t": 4, "kind": "client", "attr": 1, "value": None, "delay": 5}],
    [{"t": 9, "kind": "crash", "node": 1}, {"t": 10, "kind": "merge"}]]}
# what the stand-in for pcmk-model does with a trace, by what the trace lacks
ANSWER = """\
import json, os, signal, sys
trace = json.load(sys.stdin)
seqs = trace["sequences"]
kinds = [o["kind"] for s in seqs for o in s]
limit = int(sys.argv[sys.argv.index("--max-configs") + 1])
result = "accepted" if "merge" not in kinds else "rejected"
if trace == json.loads(%r):
    result = %r
if "crash" not in kinds:
    result = "inconclusive"
if "set" not in kinds:
    os.kill(os.getpid(), signal.SIGKILL)
if "delivered" not in kinds:
    result = "replay-refused"
print(json.dumps({"result": result, "configs": min(limit, 6000), "consumed": 1, "observations": len(kinds)}))
sys.exit(1 if result == "replay-refused" else 0)
"""


class Changes(unittest.TestCase):
    def test_who_sent_it_and_in_what_state(self) -> None:
        sent = {"t": 0, "kind": "sent", "to": None, "msg": "update"}
        states = [None, "none", "lost", "won"]
        trace = {"nodes": 3, "sequences": [
            [{"t": 0, "kind": k, "attr": 1, "value": None, "new": None, "peer": 2}
             for k in ("set", "same", "kept")] + [{**sent, "election": e} for e in states], [], [], []]}
        made = [w for w, _ in perturb.trials(trace, "run", "attrd", 9) if w["op"] == "alter"]
        self.assertEqual(sorted((w["kind"], w["altered"]["peer"]) for w in made if w["field"] == "peer"),
                         [("kept", 0), ("same", 0), ("set", 0)])
        self.assertEqual(sorted((w["obs"]["election"], w["altered"]["election"]) for w in made
                                if w["field"] == "election"),
                         [("lost", "won"), ("none", "lost"), ("won", "lost")])

    def test_trials(self) -> None:
        before = copy.deepcopy(TRACE)
        made = list(perturb.trials(TRACE, "run", "attrd", 3))
        self.assertEqual(TRACE, before)
        # every observation is removed (no kind has more than three), as is every field altered
        drops = [(w, t) for w, t in made if w["op"] == "drop"]
        self.assertEqual(sorted((w["kind"], w["seq"], w["index"]) for w, _ in drops), [
            ("client", 1, 1), ("client", 1, 2), ("client", 1, 3),
            ("delivered", 1, 0), ("drv:crash", 2, 0), ("drv:merge", 2, 1), ("set", 0, 0),
            ("won", 0, 1), ("won", 0, 2)])
        for w, t in drops:
            seqs = copy.deepcopy(TRACE["sequences"])
            self.assertEqual(seqs[w["seq"]].pop(w["index"]), w["obs"])
            self.assertEqual(t, {"nodes": 2, "sequences": seqs})
        alters = [(w, t) for w, t in made if w["op"] == "alter"]
        self.assertEqual([(w["kind"], w["field"], w["altered"][w["field"]]) for w, _ in alters],
                         [("delivered", "msg", "update"), ("delivered", "peer", 0), ("drv:crash", "node", 0),
                          ("set", "new", "y")])
        for w, t in alters:
            seqs = copy.deepcopy(TRACE["sequences"])
            seqs[w["seq"]][w["index"]] = w["altered"]
            self.assertEqual({**w["altered"], w["field"]: 0}, {**w["obs"], w["field"]: 0})
            self.assertEqual(t, {"nodes": 2, "sequences": seqs})

    def test_places(self) -> None:
        many = {"nodes": 1, "sequences": [[{"t": t, "kind": "won"} for t in range(50)],
                                          [{"t": 1, "kind": "crash", "node": 0}]]}

        def places(name: str, n: int) -> list[int]:
            return [w["index"] for w, _ in perturb.trials(many, name, "attrd", n) if w["kind"] == "won"]
        self.assertEqual(len(set(places("a", 4))), 4)
        self.assertEqual(places("a", 4), places("a", 4))
        self.assertNotEqual(places("a", 4), places("b", 4))
        self.assertEqual(places("a", 9)[:4], places("a", 4))
        # the only node cannot be altered to another
        self.assertEqual([w["op"] for w, _ in perturb.trials(many, "a", "attrd", 1)], ["drop", "drop"])

    def test_alterations(self) -> None:
        trace = {"nodes": 3, "requests": [{"a": 1}, {"a": 1}, {"a": 2}], "sequences": TRACE["sequences"]}
        obs = {"attr": 1}
        self.assertEqual(perturb.next_node(2, trace, obs), 0)
        # requests with the same contents are the same to the model
        self.assertEqual([perturb.next_request(r, trace, obs) for r in (0, 1, 2)], [2, 2, 0])
        self.assertEqual(perturb.next_request(1, {"requests": [{}, {}]}, obs), 1)
        self.assertEqual(perturb.next_update("0.12.9", trace, obs), "0.12.10")
        self.assertEqual(perturb.next_epoch("0.12.0", trace, obs), "0.13.0")
        self.assertEqual(perturb.one_more(0, trace, obs), 1)
        digests: dict[str, Any] = {"sequences": [[{"digest": 0}, {"digest": 3}], [{"digest": 1}, {}]]}
        self.assertEqual([perturb.other_digest(d, digests, obs) for d in (0, 1, 3)], [1, 3, 0])
        self.assertEqual(perturb.other_digest(0, {"sequences": [[{"digest": 0}]]}, obs), 1)
        self.assertEqual([perturb.other_message(m, trace, obs) for m in ("vote", "confirm")],
                         ["confirm", "update"])
        # a value that clients set for the attribute, other than ignoring case
        self.assertEqual([perturb.other_value(v, trace, obs) for v in (None, "X", "x", "y", "z")],
                         ["x", "y", "y", "x", "x"])
        self.assertEqual(perturb.other_value("X", trace, {"attr": 1, "old": "Y"}), "X")  # y would be no change
        self.assertEqual(perturb.other_value("v", trace, {"attr": 0}), "v")
        self.assertEqual(perturb.other_reply([[0, "x"], [1, "x"]], trace, obs), [[0, "y"], [1, "x"]])
        self.assertEqual(perturb.other_reply([], trace, obs), [])
        self.assertEqual([perturb.other_delay(d, trace, obs) for d in (0, 2, 5)], [2, 5, 2])
        self.assertEqual(perturb.other_delay(3, trace, {"attr": 2}), 3)

    def test_other_changes(self) -> None:
        a, b, c = ({"section": "status", "id": i} for i in range(3))
        trace = {"requests": [{"op": "patch", "changes": [{"key": a, "value": 5}, {"key": b, "value": 9}]},
                              {"op": "transaction", "requests": [[{"key": a, "value": 7}, {"key": a, "value": None}]]}]}
        gone = {"key": c, "value": None}
        cases: list[tuple[list[dict[str, Any]], list[dict[str, Any]]]] = [
            ([], []), ([gone], [gone]),
            ([{"key": b, "value": 9}, {"key": a, "value": 5}, gone],
             [{"key": b, "value": 9}, {"key": a, "value": 7}, gone]),
            ([{"key": b, "value": 9}], [{"key": b, "value": 10}])]
        for changes, want in cases:
            with self.subTest(changes=changes):
                self.assertEqual(perturb.other_change(changes, trace, {}), want)
        # a copy whose changes the trace does not have is passed over
        seq = [{"kind": "replaced", "new": "0.1.0", "from": 0}]
        made = perturb.trials({"nodes": 2, "sequences": [seq, [], []], "requests": []}, "r", "cib", 1)
        self.assertEqual([w.get("field") for w, _ in made], [None, "new", "from"])

    def test_controllers(self) -> None:
        """Every argument of the forms that pcmk-model reads is altered, to another of its form."""
        cli = (ROOT / "PcmkVerif" / "Cli" / "ControldTrace.lean").read_text(encoding="utf-8")
        forms = dict(re.findall(r'\("([\w-]+)", "(\w*)"\)', cli))
        alter = perturb.ALTER["controld"]
        self.assertEqual({k for k in forms if forms[k]} - {k.removeprefix("drv:") for k in alter},
                         {"merge", "partition", "reform"})
        words = {"input": "electionDc", "state": "idle", "to": "all", "how": "first", "timer": "dc",
                 "change": "now", "quorum": "true", "in": "active", "verdict": "ack", "op": "vote"}
        particular = {("controller-node", "state"): "member", ("sync-failed", "how"): "old",
                      ("vote-done", "how"): "counted", ("fsa-transition", "from"): "halt",
                      ("fsa-transition", "to"): "idle"}
        # what the lines that logcat.py knows can say
        states = ["idle", "election", "halt"]
        words_of = {("controller-node", "state"): ["lost"], ("controller-peer", "change"): ["no longer"],
                    ("fsa-input", "input"): ["electionDc", "error"], ("fsa-input", "state"): states,
                    ("fsa-transition", "from"): states, ("fsa-transition", "to"): states,
                    ("join-accepted", "how"): ["better", "plain"], ("not-voting", "state"): states,
                    ("other-dc", "op"): ["no-vote"], ("quorum-written", "quorum"): ["false"],
                    ("sync-failed", "how"): ["failed"], ("sync-late", "state"): states,
                    ("te-cancels", "in"): ["inactive"], ("timer-popped", "timer"): ["integration", "finalization"],
                    ("verdict-sent", "verdict"): ["nack"], ("vote-done", "op"): ["no-vote"],
                    ("vote-done", "how"): ["outside"], ("vote-ignored", "op"): ["no-vote"],
                    ("vote-lost", "op"): ["no-vote"], ("vote-pass", "op"): ["no-vote"]}
        for kind, fields in alter.items():
            form = forms[kind.removeprefix("drv:")]
            args = [{"n": 5, "i": 2, "l": [0, 2]}[f] if f in "nil" else particular.get((kind, name), words.get(name))
                    for f, (name, _) in zip(form, fields, strict=True)]
            seqs: list[list[dict[str, Any]]] = [[], [], [], []]
            seqs[3 if kind.startswith("drv:") else 0] = [{"t": 1, "kind": kind.removeprefix("drv:"), "args": args}]
            made = [w for w, _ in perturb.trials({"nodes": 3, "sequences": seqs}, "r", "controld", 1) if "field" in w]
            with self.subTest(kind=kind):
                self.assertEqual([w["field"] for w in made], [name for name, _ in fields])
                for at, (f, w) in enumerate(zip(form, made, strict=True)):
                    new = w["altered"]["args"]
                    self.assertEqual([i for i in range(len(args)) if new[i] != args[i]], [at])
                    if f == "m":
                        self.assertIn(new[at], reduce_controld.MESSAGES)
                    elif f == "w":
                        self.assertIn(new[at], words_of.get((kind, fields[at][0]), []))
                    want = {"n": 6, "i": 0, "a": 0, "l": [2, 0] if kind == "table" else [0]}
                    self.assertEqual(new[at], want.get(f, new[at]))
        self.assertEqual(perturb.one_less([], {}, {}), [0])
        self.assertEqual(perturb.OPERATION.keys(), reduce_controld.MESSAGES)

    def test_what_is_given_is_counted_apart(self) -> None:
        records = [{"model": m, "op": "drop", "kind": k, "result": r} for m, k, r in (
            ("controld", "cpu", "accepted"), ("controld", "got", "rejected"), ("controld", "got", "rejected"))]
        out = perturb.table(records)
        self.assertRegex(out, r"all +2 +0 +0 +1 +0\n")
        self.assertRegex(out, r"all but what is given +2 +0 +0 +0 +0$")
        self.assertNotIn("given", perturb.table([{**r, "model": "cib"} for r in records]))

    def test_places_that_cannot_be_altered_are_passed_over(self) -> None:
        one = {"kind": "client", "attr": 1, "value": "x", "delay": None}
        seq = [{"kind": "same", "attr": a, "value": "5"} for a in [0] * 30 + [1]]
        made = [w for w, _ in perturb.trials({"nodes": 1, "sequences": [[*seq, one], []]}, "r", "attrd", 3)
                if w["op"] == "alter"]
        self.assertEqual([(w["index"], w["altered"]["value"]) for w in made], [(30, "x")])

    def test_limit(self) -> None:
        self.assertEqual([perturb.limit_of(n, 4, 200_000) for n in (100, 10_000, 60_000)],
                         [20_000, 40_000, 200_000])
        self.assertEqual(perturb.limit_of(100, 4, 500), 500)


class Main(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        self.out = self.dir / "out.jsonl"

    def fake(self, intact: str = "accepted") -> Path:
        exe = self.dir / "pcmk-model"
        exe.write_text("#!/usr/bin/env python3\n" + ANSWER % (json.dumps(TRACE), intact), encoding="utf-8")
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
        return exe

    def main(self, *argv: str, trace: dict[str, Any] | None = None, times: int = 1) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        reducers = {"attrd": lambda _: trace or TRACE,
                    "cib": validate.REDUCERS["cib"]}
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err), \
                mock.patch.object(perturb, "REDUCERS", reducers):
            rc = perturb.main([*[str(self.dir / "run-1")] * times, "--out", str(self.out), *argv])
        return rc, out.getvalue(), err.getvalue()

    def records(self) -> list[dict[str, Any]]:
        return [json.loads(line) for line in self.out.read_text().splitlines()]

    def test_records(self) -> None:
        argv = ["--pcmk-model", str(self.fake()), "--jobs", "4"]
        rc, out, err = self.main(*argv)
        self.assertEqual((rc, err), (1, ""))  # the replay refused a witness
        self.assertIn("run-1: accepted within 6000 configurations; 13 changes tried, with a limit of 24000\n", out)
        first, *rest = self.records()
        self.assertEqual((first["run"], first["model"], first["op"], first["result"], first["limit"]),
                         ("run-1", "attrd", "intact", "accepted", 200_000))
        self.assertEqual({r["limit"] for r in rest}, {24_000})
        results = {(r["op"], r["kind"], r.get("field"), r["index"]): r["result"] for r in rest}
        self.assertEqual({k: v for k, v in results.items() if v != "rejected"}, {
            ("drop", "set", None, 0): "no-answer", ("drop", "delivered", None, 0): "replay-refused",
            ("drop", "drv:crash", None, 0): "inconclusive", ("drop", "drv:merge", None, 1): "accepted"})
        self.assertEqual([r["reason"] for r in rest if "reason" in r], ["pcmk-model ended with -9: "])
        self.assertRegex(out, r"drop won +2 +0 +0 +0 +0\n")
        self.assertRegex(out, r"alter delivered\.msg +1 +0 +0 +0 +0\n")
        self.assertRegex(out, r"drop all +5 +1 +1 +1 +1\n")
        self.assertRegex(out, r"all +9 +1 +1 +1 +1\n$")

    def test_continued(self) -> None:
        argv = ["--pcmk-model", str(self.fake()), "--jobs", "4"]
        self.main(*argv)
        lines = self.out.read_text().splitlines()
        # what the file has is not repeated, but for a validation without an answer; a line cut
        # short is dropped, and what the file lacks is added
        kept = [line for line in lines[:6] if "no-answer" not in line]
        self.out.write_text("\n".join(kept) + '\n{"run": "run-1"')
        _, out, _ = self.main(*argv)
        self.assertIn(f"{14 - len(kept)} changes tried", out)
        self.assertEqual(self.out.read_text().splitlines()[:len(kept)], kept)
        self.assertEqual(len(self.records()), 14)
        _, out, _ = self.main(*argv, times=2)  # the same run twice
        self.assertEqual(out.count("1 changes tried"), 2)
        self.assertRegex(out, r"all +9 +1 +1 +1 +1\n$")  # each change counts once
        # what reached a lower limit is tried again, and the last record counts
        _, out, _ = self.main(*argv, "--factor", "5")
        self.assertIn("2 changes tried, with a limit of 30000", out)
        self.assertRegex(out, r"all +9 +1 +1 +1 +1\n$")
        _, out, _ = self.main(*argv, "--factor", "4")
        self.assertIn("1 changes tried", out)

    def test_other_validations_are_not_mixed(self) -> None:
        argv = ["--pcmk-model", str(self.fake())]
        self.main(*argv)
        before = self.out.read_text()
        for trace in ({**TRACE, "attrs": 1}, TRACE):
            if trace is TRACE:
                self.fake().write_text("#!/bin/sh\n")
            rc, _, err = self.main(*argv, trace=trace)
            self.assertEqual(rc, 2)
            self.assertIn("has validations of a run run-1 with another pcmk-model or trace", err)
        self.assertEqual(self.out.read_text(), before)

    def test_timeout(self) -> None:
        with mock.patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("pcmk-model", 7)):
            r = perturb.ask(TRACE, self.dir / "x", "attrd", 5, 7)
        self.assertEqual((r["result"], r["reason"], r["limit"]), ("no-answer", "no answer in 7 seconds", 5))

    def test_intact_not_accepted(self) -> None:
        for result in ("rejected", "replay-refused"):
            with self.subTest(result=result):
                self.out.unlink(missing_ok=True)
                rc, out, _ = self.main("--pcmk-model", str(self.fake(result)))
                self.assertEqual(rc, 1)
                self.assertIn(f"run-1: the intact trace is {result}; its changes are not tried", out)
                self.assertEqual([r["op"] for r in self.records()], ["intact"])

    def test_errors(self) -> None:
        exe = self.dir / "pcmk-model"
        for script, needle in [("exit 2", "pcmk-model exited with 2: bad trace"),
                               ("""echo '{"result": "accepted"}'; exit 1""", "unexpected result accepted")]:
            with self.subTest(needle=needle):
                exe.write_text(f"#!/bin/sh\ncat > /dev/null\necho 'bad trace' >&2\n{script}\n")
                exe.chmod(0o755)
                rc, _, err = self.main("--pcmk-model", str(exe))
                self.assertEqual(rc, 2)
                self.assertIn(needle, err)
        rc, _, err = self.main("--pcmk-model", str(self.dir / "nope"))
        self.assertEqual((rc, "not found" in err), (2, True))
        rc, out, _ = self.main("--pcmk-model", str(exe), "--model", "cib")  # no events
        self.assertEqual(rc, 2)
        self.assertIn("run-1: unsupported", out)
        # a file that is not a trial's is left alone
        for text in ('{"kind": "run-1"}\n', '{"scenario": "x", "seed": 5}', '[1]\n', 'x\n{"run": "r"',):
            with self.subTest(text=text):
                self.out.write_text(text)
                rc, _, err = self.main("--pcmk-model", str(exe))
                self.assertEqual((rc, self.out.read_text()), (2, text))
                self.assertIn("a line that is no record", err)

    @unittest.skipUnless(MODEL.exists(), "pcmk-model is not built")
    def test_real_run(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()):
            rc = perturb.main([str(FIXTURE), "--out", str(self.out), "--places", "1", "--jobs", "2"])
        self.assertEqual(rc, 0)
        changed = [r for r in self.records() if r["op"] != "intact"]
        self.assertGreater(len(changed), 25)
        # nothing else in the trace depends on a query, or on a merge of the managers in one part
        self.assertEqual({(r["op"], r["kind"]) for r in changed if r["result"] != "rejected"},
                         {("drop", "query"), ("drop", "drv:merge")})


if __name__ == "__main__":
    unittest.main()
