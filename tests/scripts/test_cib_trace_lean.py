# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of trace validation of the CIB managers (PcmkVerif.Model.Cib.Trace) and of
`pcmk-model validate --model cib`. tests/lean/CibTraceCheck.lean checks the validator with
`#guard` on a trace made from a run of the model and on altered copies, which this runs through
lake; the command line runs as the built pcmk-model."""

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
    return subprocess.run([str(MODEL), "validate", "--model", "cib", *args], cwd=ROOT, input=text,
                          capture_output=True, text=True, check=False)


def one_node(version: str = "0.0.1") -> dict[str, Any]:
    """One node starts with no CIB, takes over as DC, accepts its own offer, finalizes the join
    with its own CIB and takes that copy, and forwards and applies a daemon's request of the
    status section."""
    key = {"section": "status", "id": 0}
    return {"nodes": 1, "pings": 0,
            "requests": [{"op": "patch", "changes": [{"key": key, "value": 1}]}],
            "sequences": [[
                {"t": 1, "kind": "set-dc", "dc": 0},
                {"t": 1, "kind": "answered", "dc": 0},
                {"t": 2, "kind": "offered", "dc": 0, "member": 0},
                {"t": 3, "kind": "finalized", "dc": 0, "host": 0},
                {"t": 4, "kind": "replaced", "from": 0, "old": "0.0.0", "new": "0.0.0"},
                {"t": 5, "kind": "forwarded", "request": 0},
                {"t": 6, "kind": "applied", "from": 0, "request": 0, "version": version},
            ], [{"t": 0, "kind": "boot", "node": 0}]]}


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class ValidateCib(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "pcmk-model")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_attributes_of_the_cib_element_survive_a_start(self) -> None:
        """A node that wrote its CIB crashes and starts again: a request that needs an attribute of
        the element `cib` changes it, and one that needs an element of the status section does not."""
        def trace(section: str, version: str) -> dict[str, Any]:
            change = {"key": {"section": section, "id": 0}, "value": 1}
            return {"nodes": 1, "pings": 0, "requests": [
                {"op": "patch", "changes": [
                    change, {"key": {"section": "configuration", "id": 0}, "value": 1}]},
                {"op": "patch", "needs": [change],
                 "changes": [{"key": {"section": "status", "id": 9}, "value": 1}]},
            ], "sequences": [[
                {"t": 1, "kind": "forwarded", "request": 0},
                {"t": 2, "kind": "applied", "from": 0, "request": 0, "version": "0.1.0"},
                {"t": 2, "kind": "wrote", "version": "0.1.0"},
                {"t": 7, "kind": "forwarded", "request": 1},
                {"t": 8, "kind": "applied", "from": 0, "request": 1, "version": version},
            ], [{"t": 0, "kind": "boot", "node": 0}, {"t": 4, "kind": "crash", "node": 0},
                {"t": 6, "kind": "boot", "node": 0}]]}
        for section, after in (("cib", "0.1.1"), ("status", "0.1.0")):
            for version in ("0.1.1", "0.1.0"):
                with self.subTest(section=section, version=version):
                    out = json.loads(validate(trace(section, version)).stdout)
                    self.assertEqual(out["result"], "accepted" if version == after else "rejected")

    def test_guards(self) -> None:
        result = lake("env", "lean", "tests/lean/CibTraceCheck.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")

    def test_accepted(self) -> None:
        result = validate(one_node())
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual(out["result"], "accepted")
        self.assertTrue(out["replayed"])
        self.assertEqual((out["observations"], out["consumed"]), (8, 8))
        self.assertEqual([e["event"] for e in out["events"]],
                         ["boot", "elect", "answer", "offer", "finalize", "order", "deliver", "daemon",
                          "order", "deliver"])
        self.assertEqual(out["witness"][0], {"kind": {"event": "boot", "node": 0, "part": [],
                                                      "reoffer": True}, "index": 0})
        self.assertEqual({k: n for k, n in out["transitions"].items() if n},
                         {"boot": 1, "elect": 1, "answer": 1, "offer": 1, "finalize": 1, "order": 2,
                          "deliver": 2, "daemon": 1})
        self.assertEqual(len(out["transitions"]), 19)
        self.assertEqual(sum(out["events"][-1]["at"]), 8)
        self.assertEqual({k: (p["violated"], p["first"]) for k, p in out["properties"].items()},
                         dict.fromkeys(("agreement", "converges", "join-highest", "not-rolled-back"), (0, None)))
        self.assertGreater(out["properties"]["agreement"]["checked"], 0)

    def test_rejected(self) -> None:
        result = validate(one_node("0.1.0"))
        self.assertEqual(result.returncode, 0, result.stderr)
        out = json.loads(result.stdout)
        self.assertEqual(out["result"], "rejected")
        self.assertEqual(out["consumed"], 7)
        self.assertEqual(out["positions"], [6, 1])
        self.assertEqual(out["next"][0], {"kind": "applied", "from": 0, "request": 0,
                                          "version": "0.1.0", "t": 6})
        self.assertIsNone(out["next"][1])
        self.assertIn({"event": "order", "node": 0}, out["enabled"])

    def test_join_observations(self) -> None:
        # A finalization that syncs from another node, and an offer the trace does not log.
        trace = one_node()
        trace["sequences"][0][3]["host"] = 1
        trace["nodes"] = 2
        trace["sequences"].insert(1, [])
        out = json.loads(validate(trace).stdout)
        self.assertEqual((out["result"], out["consumed"]), ("rejected", 4))
        self.assertEqual(out["next"][0], {"kind": "finalized", "dc": 0, "host": 1, "t": 3})
        trace = one_node()
        del trace["sequences"][0][2]
        out = json.loads(validate(trace).stdout)
        self.assertEqual((out["result"], out["consumed"]), ("rejected", 3))
        # An offer whose answer the trace does not show.
        trace = one_node()
        del trace["sequences"][0][1]
        out = json.loads(validate(trace).stdout)
        self.assertEqual((out["result"], out["consumed"]), ("rejected", 2))
        self.assertEqual(out["next"][0], {"kind": "offered", "dc": 0, "member": 0, "t": 2})

    def test_check_guide(self) -> None:
        out = json.loads(validate(one_node(), "--check-guide", "1").stdout)
        self.assertEqual((out["result"], out["guide_gaps"]), ("accepted", []))

    def test_inconclusive(self) -> None:
        result = validate(one_node(), "--max-configs", "2")
        out = json.loads(result.stdout)
        self.assertEqual(out["result"], "inconclusive")
        self.assertEqual(out["configs"], 2)

    def test_transaction_and_removal(self) -> None:
        trace = one_node("0.0.2")
        key = {"section": "status", "id": 0}
        trace["requests"] = [{"op": "transaction", "requests": [
            [{"key": key, "value": 1}], [{"key": {"section": "configuration", "id": 0},
                                          "value": None}]]}]
        out = json.loads(validate(trace).stdout)
        self.assertEqual(out["result"], "accepted")

    def test_needs(self) -> None:
        key, other = ({"section": "status", "id": i} for i in (0, 1))
        for needs, strict, kind, version in (
                ([], False, "applied", "0.0.1"), ([other], False, "applied", "0.0.0"),
                ([other], True, "failed", "0.0.0")):
            trace = one_node(version)
            trace["requests"] = [{"op": "patch", "changes": [{"key": key, "value": 1}],
                                  "needs": [{"key": k, "value": 2} for k in needs],
                                  "strict": strict}]
            trace["sequences"][0][-1]["kind"] = kind
            with self.subTest(needs=needs, strict=strict):
                result = validate(trace)
                self.assertEqual(json.loads(result.stdout)["result"], "accepted", result.stderr)
            trace["sequences"][0][-1]["kind"] = "failed" if kind == "applied" else "applied"
            with self.subTest(needs=needs, strict=strict, altered=True):
                self.assertEqual(json.loads(validate(trace).stdout)["result"], "rejected")

    def test_needs_an_element_that_is_there(self) -> None:
        # A strict request whose needed element an earlier one created cannot have failed.
        key, other = ({"section": "status", "id": i} for i in (0, 1))
        for kind, version, verdict in (("applied", "0.0.2", "accepted"),
                                       ("failed", "0.0.1", "rejected")):
            trace = one_node()
            trace["requests"].append({"op": "patch", "changes": [{"key": other, "value": 2}],
                                      "needs": [{"key": key, "value": 1}], "strict": True})
            trace["sequences"][0] += [
                {"t": 7, "kind": "forwarded", "request": 1},
                {"t": 8, "kind": kind, "from": 0, "request": 1, "version": version}]
            with self.subTest(kind=kind):
                self.assertEqual(json.loads(validate(trace).stdout)["result"], verdict)

    def test_bad_traces(self) -> None:
        cases: list[tuple[object, str]] = [
            ("[]", "the trace must be a JSON object"),
            ({**one_node(), "sequences": [[]]}, "sequences: one per node and the driver's"),
            ({**one_node(), "requests": [{"op": "drop"}]}, "request: unknown op drop"),
            ({**one_node(), "requests": [{"op": "patch", "changes": [
                {"key": {"section": "nodes", "id": 0}, "value": 1}]}]},
             "key: unknown section nodes"),
            ({**one_node(), "requests": [{"op": "patch", "changes": [
                {"key": {"section": "status", "id": 0}}]}]}, "change: missing value"),
            ({**one_node(), "requests": [{"op": "patch", "changes": [], "needs": [
                {"key": {"section": "status", "id": 0}, "value": None}]}]},
             "needs: an element without a value"),
            ({**one_node(), "requests": []}, "request 0 is not in the trace's requests"),
        ]
        bad_version = one_node("1.2")
        cases.append((bad_version, "version: 1.2 is not admin_epoch.epoch.num_updates"))
        bad_kind = one_node()
        bad_kind["sequences"][0].append({"t": 9, "kind": "vote"})
        cases.append((bad_kind, "unknown kind vote"))
        backwards = one_node()
        backwards["sequences"][0][5]["t"] = 0
        cases.append((backwards, "sequences: times must not decrease within a sequence"))
        for trace, message in cases:
            with self.subTest(message=message):
                result = validate(trace)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(message, result.stderr)

    def test_nodes_out_of_range(self) -> None:
        """A node the trace does not have is a trace that cannot be read, in every place that
        names one; the last is read."""
        v = {"version": "0.0.1"}
        kinds: list[tuple[dict[str, Any], str]] = [
            ({"kind": "applied", "from": 1, "request": 0, **v}, "from"),
            ({"kind": "failed", "from": 1, "request": 0, **v}, "from"),
            ({"kind": "replaced", "from": 1, "old": "0.0.0", "new": "0.0.1"}, "from"),
            ({"kind": "not-applied", "from": 1, "new": "0.0.0", "old": "0.0.1"}, "from"),
            ({"kind": "set-dc", "dc": 1}, "dc"), ({"kind": "answered", "dc": 1}, "dc"),
            ({"kind": "sync-failed", "host": 1}, "host"),
            ({"kind": "offered", "dc": 1, "member": 0}, "dc"),
            ({"kind": "offered", "dc": 0, "member": 1}, "member"),
            ({"kind": "finalized", "dc": 1, "host": 0}, "dc"),
            ({"kind": "finalized", "dc": 0, "host": 1}, "host"),
            ({"kind": "crash", "node": 1}, "node"), ({"kind": "boot", "node": 1}, "node"),
            ({"kind": "partition", "groups": [[0], [1]]}, "groups"),
            ({"kind": "merge", "part": [0, 1]}, "part"),
        ]
        bad_values: dict[str, Any] = {"groups": [[0], [2]], "part": [0, 2]}
        for good, k in kinds:
            with self.subTest(kind=good["kind"], key=k):
                for obs, status in ((good, 0), ({**good, k: bad_values.get(k, 2)}, 2)):
                    trace = {**one_node(), "nodes": 2, "sequences": [[], [], [{"t": 0, **obs}]]}
                    result = validate(trace, "--max-configs", "10")
                    self.assertEqual(result.returncode, status, result.stderr)
                self.assertIn("node 2 is not one of the trace's 2 nodes", result.stderr)

    def test_every_kind_is_parsed(self) -> None:
        trace = one_node()
        trace["nodes"] = 2
        trace["sequences"] = [trace["sequences"][0], [], [
            {"t": 0, "kind": "boot", "node": 0},
            {"t": 5, "kind": "partition", "groups": [[0], [1]]},
            {"t": 6, "kind": "merge", "part": [0, 1]},
            {"t": 7, "kind": "crash", "node": 1}]]
        trace["sequences"][0].append({"t": 8, "kind": "not-applied", "from": 1, "new": "0.0.0",
                                      "old": "0.0.1"})
        result = validate(trace)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["result"], "rejected")
