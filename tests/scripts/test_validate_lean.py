# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of trace validation (PcmkVerif.Model.Validate, PcmkVerif.Model.Attrd.Trace) and of
`pcmk-model validate`. tests/lean/TraceCheck.lean checks the validator with `#guard` on traces
made from runs of the model and on altered copies, which this runs through lake; the command
line runs as the built pcmk-model."""

from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


def validate(trace: object, *args: str) -> subprocess.CompletedProcess[str]:
    text = trace if isinstance(trace, str) else json.dumps(trace)
    return subprocess.run([str(MODEL), "validate", *args], cwd=ROOT, input=text,
                          capture_output=True, text=True, check=False)


def one_node(new: str = "5") -> dict[str, Any]:
    """One node starts: it connects, sending its protocol version to itself, broadcasts it, and
    processes both, starting an election."""
    return {"nodes": 1, "attrs": 1, "protocol": "5", "sequences": [[
        {"t": 0, "kind": "protocol-to", "peer": 0},
        {"t": 0, "kind": "sent", "to": 0, "msg": "update", "election": "none"},
        {"t": 1, "kind": "protocol-to", "peer": None},
        {"t": 1, "kind": "sent", "to": None, "msg": "update", "election": None},
        {"t": 2, "kind": "delivered", "peer": 0, "msg": "update"},
        {"t": 2, "kind": "processed", "task": "update", "peer": 0},
        {"t": 3, "kind": "delivered", "peer": 0, "msg": "update"},
        {"t": 3, "kind": "set", "attr": 0, "host": 0, "old": None, "new": new, "peer": 0},
        {"t": 3, "kind": "election-started"},
        {"t": 3, "kind": "sent", "to": None, "msg": "vote", "election": None},
        {"t": 3, "kind": "vote-started", "round": 1},
        {"t": 3, "kind": "processed", "task": "update", "peer": 0},
    ], []]}


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class Validate(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "pcmk-model")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_guards(self) -> None:
        result = lake("env", "lean", "tests/lean/TraceCheck.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")

    def test_accepted(self) -> None:
        result = validate(one_node(), "--model", "attrd")
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual(out["result"], "accepted")
        self.assertTrue(out["replayed"])
        self.assertEqual((out["observations"], out["consumed"]), (12, 12))
        self.assertEqual([e["event"] for e in out["events"]],
                         ["boot", "connect", "start", "order", "deliver", "order", "deliver"])
        self.assertEqual(len(out["witness"]), 7)
        # every kind of the model, with 0 for those the witness does not take
        self.assertEqual({k: n for k, n in out["transitions"].items() if n},
                         {"boot": 1, "connect": 1, "start": 1, "order": 2, "deliver": 2})
        self.assertEqual(len(out["transitions"]), 19)
        # how far each sequence is consumed after each event, and the properties on this run
        self.assertEqual([e["at"][0] for e in out["events"]][-1], 12)
        self.assertEqual(out["events"][0]["at"], [0, 0])
        held = {"violated": 0, "first": None}
        self.assertEqual(out["properties"]["no-undefined-behaviour"], {"checked": 8, **held})
        self.assertEqual(out["properties"]["wait-local"], {"checked": 0, **held})
        self.assertEqual(sorted(out["properties"]), ["agreement", "no-undefined-behaviour", "wait-cluster",
                                                     "wait-cluster-stable", "wait-local"])
        self.assertEqual(out["witness"][0], {"kind": {"event": "boot", "node": 0, "part": []},
                                             "index": 0})

    def test_rejected(self) -> None:
        result = validate(one_node(new="6"), "--model", "attrd")
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual(out["result"], "rejected")
        self.assertEqual((out["consumed"], out["positions"]), (6, [6, 0]))
        self.assertNotIn("transitions", out)
        self.assertNotIn("properties", out)
        self.assertEqual(out["next"][0]["kind"], "delivered")
        self.assertIsNone(out["next"][1])
        self.assertEqual([e["event"] for e in out["enabled"]], ["order"])
        self.assertEqual(out["state"]["nodes"][0]["status"], "running")

    def test_enabled_leaves_out_client_requests(self) -> None:
        trace = one_node()
        # The node has not won the election, so no request of a client shows this line; the
        # request it asks for is enabled, and no other.
        trace["sequences"][0].append(
            {"t": 4, "kind": "client", "request": 1, "attr": 1, "host": 0, "value": "x",
             "wait": "no", "task": "update", "delay": None, "writer": True})
        result = validate(trace, "--model", "attrd")
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual((out["result"], out["consumed"]), ("rejected", 12))
        self.assertEqual(out["next"][0]["kind"], "client")
        self.assertEqual([(e["event"], e.get("value"), e.get("wait")) for e in out["enabled"]],
                         [("order", None, None), ("update", 1, "no")])

    def test_check_guide(self) -> None:
        # That gaps are found is tested in tests/lean/TraceCheck.lean (alongGaps).
        for every in ("1", "3"):
            out = json.loads(validate(one_node(), "--model", "attrd", "--check-guide", every).stdout)
            self.assertEqual((out["result"], out["guide_gaps"]), ("accepted", []))
        # There is no witness to check, or no check was asked for.
        rejected = validate(one_node(new="6"), "--model", "attrd", "--check-guide", "1")
        for result in (rejected, validate(one_node(), "--model", "attrd")):
            self.assertNotIn("guide_gaps", json.loads(result.stdout))

    def test_inconclusive(self) -> None:
        result = validate(one_node(), "--model", "attrd", "--max-configs", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual((out["result"], out["max_configs"]), ("inconclusive", 2))

    def test_every_kind_is_read(self) -> None:
        kinds: list[dict[str, Any]] = [
            {"kind": "same", "attr": 1, "host": 0, "value": "x", "peer": 1},
            {"kind": "kept", "attr": 1, "host": 0, "mine": "x", "theirs": None, "peer": 1},
            {"kind": "set", "attr": 1, "host": 0, "old": None, "new": "x", "peer": 1},
            {"kind": "peer", "node": 1, "joined": True},
            {"kind": "client", "request": 1, "attr": 1, "host": 0, "value": None, "wait": "cluster",
             "task": "update-delay", "delay": 2, "writer": None},
            {"kind": "client", "request": 1, "attr": 1, "host": 0, "value": "x", "wait": "no",
             "task": "update-both", "delay": 0, "writer": True},
            {"kind": "client", "request": 1, "attr": 1, "host": 0, "value": "x", "wait": "local",
             "task": "update", "delay": None, "writer": False},
            {"kind": "processed", "task": "update-both", "peer": 1},
            {"kind": "processed", "task": "update-delay", "peer": 1},
            {"kind": "alert", "request": 1, "wait": "local"},
            {"kind": "timed-out", "request": 1},
            {"kind": "won"}, {"kind": "new-writer", "peer": 1}, {"kind": "other-writer", "peer": 1},
            {"kind": "lost-writer", "peer": 1}, {"kind": "lost-voter", "peer": 1},
            {"kind": "election-started"},
            {"kind": "sync-to", "peer": None}, {"kind": "delay", "attr": 1, "delay": 3},
            {"kind": "crash", "node": 1}, {"kind": "daemon-crash", "node": 1},
            {"kind": "hang", "node": 1}, {"kind": "resume", "node": 1},
            {"kind": "partition", "groups": [[0], [1]]}, {"kind": "merge"},
            {"kind": "query", "attr": 1, "host": None, "values": [[0, "x"], [1, None]]},
            {"kind": "processed", "task": "confirm", "peer": 1},
            {"kind": "vote-started", "round": 1}, {"kind": "election-timed-out"},
            {"kind": "waiting", "missing": 1, "members": 2}, {"kind": "presumed", "peer": 1},
            *({"kind": "sent", "to": to, "msg": m, "election": e} for to, m, e in
              [(None, "update", "none"), (1, "update-both", "in-progress"), (1, "update-delay", "lost"),
               (None, "sync-response", "won"), (1, "confirm", None), (None, "vote", None),
               (1, "no-vote", None)]),
            {"kind": "delivered", "peer": 1, "msg": "no-vote"},
            *({"kind": "counted", "peer": 1, "round": 1, "no_vote": nv, "result": r}
              for nv, r in [(True, "recorded"), (True, "foreign"), (False, "ignored"),
                            (False, "pass"), (False, "lost")]),
        ]
        for obs in kinds:
            with self.subTest(kind=obs["kind"]):
                trace = {"nodes": 2, "attrs": 1, "protocol": "5",
                         "sequences": [[{"t": 0, **obs}], [], []]}
                result = validate(trace, "--model", "attrd", "--max-configs", "100000")
                self.assertEqual(result.returncode, 0, result.stderr)
                out = json.loads(result.stdout)
                self.assertEqual(out["result"], "rejected")
                # what was read is printed back as it was
                self.assertEqual(out["next"][0], {"t": 0, **obs})

    def test_numbers_out_of_range(self) -> None:
        """A node or an attribute the trace does not have is a trace that cannot be read, in
        every place that names one; the last of each is read."""
        value = {"attr": 1, "host": 1, "value": "x"}
        client = {"kind": "client", "request": 1, **value, "wait": "no", "task": "update",
                  "delay": None, "writer": True}
        kinds: list[tuple[dict[str, Any], list[str]]] = [
            ({"kind": "set", "attr": 1, "host": 1, "old": None, "new": "x", "peer": 1},
             ["attr", "host", "peer"]),
            ({"kind": "same", **value, "peer": 1}, ["attr", "host", "peer"]),
            ({"kind": "kept", "attr": 1, "host": 1, "mine": "x", "theirs": "y", "peer": 1},
             ["attr", "host", "peer"]),
            (client, ["attr", "host"]),
            ({"kind": "delay", "attr": 1, "delay": 3}, ["attr"]),
            ({"kind": "query", "attr": 1, "host": 1, "values": []}, ["attr", "host"]),
            ({"kind": "processed", "task": "update", "peer": 1}, ["peer"]),
            ({"kind": "peer", "node": 1, "joined": True}, ["node"]),
            ({"kind": "counted", "peer": 1, "round": 1, "no_vote": True, "result": "recorded"},
             ["peer"]),
            ({"kind": "sent", "to": 1, "msg": "update", "election": None}, ["to"]),
            ({"kind": "delivered", "peer": 1, "msg": "update"}, ["peer"]),
            *(({"kind": k, "peer": 1}, ["peer"]) for k in
              ("new-writer", "other-writer", "lost-writer", "lost-voter", "presumed", "sync-to",
               "protocol-to")),
            *(({"kind": k, "node": 1}, ["node"]) for k in ("crash", "daemon-crash", "hang", "resume")),
        ]
        cases = [(good, {**good, k: 2}, "attribute 2" if k == "attr" else "node 2")
                 for good, keys in kinds for k in keys]
        query = {"kind": "query", "attr": 1, "host": None}
        cases += [({"kind": "partition", "groups": [[0], [1]]},
                   {"kind": "partition", "groups": [[0], [2]]}, "node 2"),
                  ({**query, "values": [[1, "x"]]}, {**query, "values": [[2, "x"]]}, "node 2")]
        for good, bad, reason in cases:
            with self.subTest(bad=bad):
                for obs, status in ((good, 0), (bad, 2)):
                    trace = {"nodes": 2, "attrs": 1, "protocol": "5",
                             "sequences": [[{"t": 0, **obs}], [], []]}
                    result = validate(trace, "--model", "attrd", "--max-configs", "10")
                    self.assertEqual(result.returncode, status, result.stderr)
                self.assertIn(f"{reason} is not one of the trace's", result.stderr)

    def test_usage_errors(self) -> None:
        good = one_node()
        bad_seqs = dict(good, sequences=[[]])
        decreasing = dict(good, sequences=[[{"t": 5, "kind": "won"}, {"t": 4, "kind": "won"}], []])
        for trace, args, reason in [
            (good, [], "--model is required"),
            (good, ["--model", "nope"], "unknown model nope"),
            (good, ["--model", "attrd", "--max-configs", "x"], "not a natural number"),
            (good, ["--model", "attrd", "--check-guide", "0"], "not a positive number"),
            (good, ["--model", "attrd", "--check-guide"], "--check-guide needs a value"),
            (good, ["--model", "attrd", "--bogus"], "unexpected argument --bogus"),
            (good, ["--model"], "--model needs a value"),
            ("[1]", ["--model", "attrd"], "must be a JSON object"),
            ("{", ["--model", "attrd"], "trace:"),
            ({"nodes": 1}, ["--model", "attrd"], "missing attrs"),
            (bad_seqs, ["--model", "attrd"], "one per node and the driver's"),
            (decreasing, ["--model", "attrd"], "must not decrease"),
            (dict(good, sequences=[[{"t": 0, "kind": "bogus"}], []]), ["--model", "attrd"],
             "unknown kind bogus"),
            (dict(good, sequences=[[{"t": 0, "kind": "processed", "task": "x", "peer": 0}], []]),
             ["--model", "attrd"], "unknown task x"),
            (dict(good, sequences=[[{"t": 0, "kind": "sent", "to": None, "msg": "x", "election": None}],
                                   []]),
             ["--model", "attrd"], "unknown kind of message x"),
            (dict(good, sequences=[[{"t": 0, "kind": "sent", "to": None, "msg": "update",
                                     "election": "x"}], []]),
             ["--model", "attrd"], "unknown state of an election x"),
            (dict(good, sequences=[[{"t": 0, "kind": "sent", "to": None, "msg": "vote",
                                     "election": "won"}], []]),
             ["--model", "attrd"], "a vote carries no state of the election"),
            (dict(good, sequences=[[{"t": 0, "kind": "client", "request": 1, "attr": 1, "host": 0,
                                     "value": "x", "wait": "no", "task": "update", "delay": 1,
                                     "writer": True}], []]),
             ["--model", "attrd"], "task update with this delay"),
            (dict(good, sequences=[[{"t": 0, "kind": "counted", "peer": 0, "round": 1,
                                     "no_vote": True, "result": "x"}], []]),
             ["--model", "attrd"], "unknown result x"),
            (dict(good, sequences=[[{"t": 0, "kind": "alert", "request": 1, "wait": "no"}], []]),
             ["--model", "attrd"], "wait must be local or cluster"),
            (dict(good, sequences=[[{"t": 0, "kind": "query", "attr": 0, "host": None,
                                     "values": [[0]]}], []]),
             ["--model", "attrd"], "a value is [host, value]"),
        ]:
            with self.subTest(reason=reason):
                result = validate(trace, *args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(reason, result.stderr)
                self.assertIn("usage: pcmk-model validate", result.stderr)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
