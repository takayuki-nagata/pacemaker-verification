# SPDX-License-Identifier: GPL-2.0-or-later
"""The requests of placement (difftest/placement.py), the CIBs made of them, and what pcmk-model answers to some."""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import subprocess
import unittest
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
from typing import Any
from unittest.mock import patch

from difftest import placement as p
from difftest.dates import time
from difftest.rules import NOON, attribute_condition, block, expression, rule

ROOT = Path(__file__).resolve().parents[2]


def tree(req: dict[str, Any]) -> ET.Element:
    return ET.fromstring(p.cib(req))


def found(root: ET.Element, path: str) -> ET.Element:
    element = root.find(path)
    assert element is not None, path
    return element


def pairs(root: ET.Element, path: str) -> dict[str, str]:
    """The names and values of the nvpair elements under an element."""
    return {e.attrib["name"]: e.attrib["value"] for e in root.findall(f"{path}/nvpair")}


PLAIN = {"id": "db.1", "class": "ocf", "provider": "pacemaker", "type": "Dummy"}

# The fixed requests of each kind, by the digest of their JSON.
DIGESTS = {"location": "71ec5e1449fd2bb5", "default": "0067f3b666ce4e24",
           "health": "20c96a85720ce553", "state": "47527ce1107c690b",
           "failcount": "a49c0bfeed93bd2c", "meta": "ddcb919a9a56fdce"}


class Cib(unittest.TestCase):
    OPTIONS = {"have-watchdog": "false", "symmetric-cluster": "true", "stop-all-resources": "false",
               "maintenance-mode": "false", "stonith-enabled": "false"}

    def test_options(self) -> None:
        path = "configuration/crm_config/cluster_property_set"
        root = tree(p.assign([]))
        self.assertEqual(found(root, path).get("id"), "cib-bootstrap-options")
        self.assertEqual(pairs(root, path), self.OPTIONS)
        self.assertEqual(root.tag, "cib")
        self.assertEqual(root.attrib, {"crm_feature_set": "3.19.6", "validate-with": "pacemaker-3.10",
                                       "have-quorum": "1", "epoch": "1", "num_updates": "0", "admin_epoch": "0"})
        given = p.assign([], symmetric=False, stop_all=True, maintenance=True, fencing=True, strategy="custom",
                         base="1", red="2", yellow="3", green="4")
        self.assertEqual(pairs(tree(given), path), {
            "have-watchdog": "false", "symmetric-cluster": "false", "stop-all-resources": "true",
            "maintenance-mode": "true", "stonith-enabled": "true", "node-health-strategy": "custom",
            "node-health-base": "1", "node-health-red": "2", "node-health-yellow": "3", "node-health-green": "4"})

    def test_a_fence_device_is_a_resource_or_a_watchdog(self) -> None:
        for locations, device, watchdog in (([], True, "false"), ([p.location("n1", "1")], True, "false"),
                                            ([p.location("n1", "1", pattern=p.pattern("x"))], False, "true")):
            root = tree(p.assign([p.node("n1")], locations, device=True))
            self.assertEqual([e.attrib for e in root.findall("configuration/resources/primitive")[1:]],
                             [{"id": "fencing", "class": "stonith", "type": "fence_dummy"}] if device else [])
            self.assertEqual(pairs(root, "configuration/crm_config/cluster_property_set")["have-watchdog"], watchdog)
            if device:
                self.assertEqual(pairs(root, "configuration/resources/primitive[@id='fencing']/meta_attributes"),
                                 {"target-role": "Stopped"})
        root = tree(p.assign([p.node("n1")], [p.location("n1", "1", pattern=p.pattern("x"))]))
        self.assertEqual(len(root.findall("configuration/resources/primitive")), 1)
        self.assertEqual(pairs(root, "configuration/crm_config/cluster_property_set")["have-watchdog"], "false")

    def test_nodes(self) -> None:
        root = tree(p.assign([p.node("n1", score="5", standby=True, maintenance=True, attributes={"a": "b"}),
                              p.node("n2", online=False, shutdown=True)]))
        one, two = root.findall("configuration/nodes/node")
        self.assertEqual(one.attrib, {"id": "id-n1", "uname": "n1", "score": "5"})
        self.assertEqual(two.attrib, {"id": "id-n2", "uname": "n2"})
        self.assertEqual(pairs(one, "instance_attributes"), {"a": "b", "standby": "true", "maintenance": "true"})
        self.assertEqual(found(one, "instance_attributes").get("id"), "id-n1-attributes")
        self.assertEqual(len(two), 0)
        one, two = root.findall("status/node_state")
        self.assertEqual(one.attrib, {"id": "id-n1", "uname": "n1", "crmd": "1700000000", "in_ccm": "1700000000",
                                      "join": "member", "expected": "member"})
        self.assertEqual(two.attrib, {"id": "id-n2", "uname": "n2", "crmd": "0", "in_ccm": "0", "join": "down",
                                      "expected": "down"})
        self.assertEqual(found(one, "transient_attributes").attrib, {"id": "id-n1"})
        self.assertEqual(len(found(one, "transient_attributes")), 0)
        self.assertEqual(pairs(two, "transient_attributes/instance_attributes"), {"shutdown": "1"})
        self.assertEqual(found(two, "transient_attributes/instance_attributes").get("id"), "id-n2-transient")

    def test_the_resource(self) -> None:
        path = "configuration/resources/primitive"
        root = tree(p.assign([], meta={"m": "1"}, params={"v": "2"}))
        self.assertEqual(found(root, path).attrib, PLAIN)
        self.assertEqual(pairs(root, f"{path}/meta_attributes"), {"m": "1"})
        self.assertEqual(pairs(root, f"{path}/instance_attributes"), {"v": "2"})
        self.assertEqual([e.get("id") for e in found(root, path)], ["own", "params"])
        self.assertEqual(found(root, f"{path}/meta_attributes/nvpair").get("id"), "own-0")
        self.assertEqual(len(found(tree(p.assign([])), path)), 0)

    def test_a_range_of_dates(self) -> None:
        dates = {"operation": "in_range", "start": "2024-01-01", "end": "2024-02-01",
                 "duration": None, "date_spec": None}
        root = tree(p.assign([], [p.location(rules=[p.scored(rule("and", {"date_expression": dates}), "1")])]))
        expression = found(root, "configuration/constraints/rsc_location/rule/date_expression")
        self.assertEqual({k: v for k, v in expression.attrib.items() if k != "id"},
                         {"operation": "in_range", "start": "2024-01-01", "end": "2024-02-01"})

    def test_fail_counts_are_attributes_of_one_node(self) -> None:
        root = tree(p.failcount({"fail-count-a#m_0": "2"}, rsc="a"))
        self.assertEqual([n.get("uname") for n in root.findall("configuration/nodes/node")], ["n1"])
        self.assertEqual(pairs(root, "configuration/nodes/node/instance_attributes"), {"fail-count-a#m_0": "2"})
        self.assertEqual(found(root, "configuration/resources/primitive").get("id"), "a")
        self.assertEqual(len(found(root, "configuration/resources/primitive")), 0)
        root = tree(p.failcount({}, "60s"))
        self.assertEqual(pairs(root, "configuration/resources/primitive/meta_attributes"), {"failure-timeout": "60s"})

    def test_blocks(self) -> None:
        own = block("b", "5", [rule("and", attribute_condition("x", "defined"))], ("a", "1"), ("a", "2"),
                    element="meta_attributes")
        bare = block(None, None, [], element="meta_attributes")
        root = tree(p.meta_request([own], [bare], {"a": "x"}))
        resource = found(root, "configuration/resources/primitive")
        self.assertEqual(resource.attrib, {**PLAIN, "a": "x"})
        self.assertEqual(ET.tostring(resource[0], encoding="unicode"),
                         '<meta_attributes id="b" score="5"><rule id="rule-0" boolean-op="and">'
                         '<expression id="rule-0-0" attribute="x" operation="defined" /></rule>'
                         '<nvpair id="nvpair" name="a" value="1" />'
                         '<nvpair id="nvpair" name="a" value="2" /></meta_attributes>')
        self.assertEqual(ET.tostring(found(root, "configuration/rsc_defaults")[0], encoding="unicode"),
                         "<meta_attributes />")

    def test_locations(self) -> None:
        condition = rule("or", attribute_condition("a", "eq", "1", "number", "meta"), {"other": "odd"},
                         {"rsc_expression": {"class": "ocf", "provider": None, "type": None}},
                         {"date_expression": expression("in_range", "2024", None, {"years": "1"}, {"hours": "1-2"})})
        root = tree(p.assign([], [
            p.location("n1", "5", role="Started", discovery="never"),
            p.location(pattern=p.pattern("!x"), rules=[p.scored(condition, "7", "a", "Stopped"),
                                                       p.scored(rule(None))])]))
        one, two = root.findall("configuration/constraints/rsc_location")
        self.assertEqual(one.attrib, {"id": "location-0", "node": "n1", "score": "5", "role": "Started",
                                      "resource-discovery": "never", "rsc": "db.1"})
        self.assertEqual(
            ET.tostring(two, encoding="unicode"),
            '<rsc_location id="location-1" rsc-pattern="!x">'
            '<rule id="location-1-rule-0" boolean-op="or" score="7" score-attribute="a" role="Stopped">'
            '<expression id="location-1-rule-0-0" attribute="a" operation="eq" type="number" '
            'value-source="meta" value="1" />'
            '<odd id="location-1-rule-0-1" /><rsc_expression id="location-1-rule-0-2" class="ocf" />'
            '<date_expression id="location-1-rule-0-3" operation="in_range" start="2024">'
            '<duration id="location-1-rule-0-3-duration" years="1" />'
            '<date_spec id="location-1-rule-0-3-date_spec" hours="1-2" />'
            '</date_expression></rule><rule id="location-1-rule-1" /></rsc_location>')


class Lines(unittest.TestCase):
    def test_each_operation(self) -> None:
        def text(s: str) -> str:
            return "x" + s.encode().hex()

        now = "2024 61 43200 0"
        for request, line in (
            (p.assign([p.node("n1"), p.node("n2", unclean=True)], active="n1", clock=-5),
             "assign -5 {now} {cib} {rsc} {n1} 1 {n2}"),
            (p.assign([p.node("n1")]), "assign 0 {now} {cib} {rsc} null 0"),
            (p.failcount({"a": "1"}), "failcount {now} {cib} {rsc} {n1}"),
            (p.meta_request([], [], clock=7), "meta 7 {now} {cib} {rsc}"),
        ):
            with self.subTest(line):
                want = line.format(now=now, cib=text(p.cib(request)), rsc=text("db.1"), n1=text("n1"), n2=text("n2"))
                self.assertEqual(p.to_oracle(request), want)
        self.assertEqual(NOON, time(2024, 61, 43200, 0))

    def test_another_operation_is_an_error(self) -> None:
        with self.assertRaises(ValueError):
            p.to_oracle({**p.failcount({}), "op": "placement_other"})


class Requests(unittest.TestCase):
    fixed: list[dict[str, Any]]
    drawn: list[dict[str, Any]]

    @classmethod
    def setUpClass(cls) -> None:
        cls.fixed = list(p.requests(0, 0))
        cls.drawn = list(p.requests(0, 300))[len(cls.fixed):]

    def inputs(self, op: str) -> list[dict[str, Any]]:
        return [r["input"] for r in self.fixed if r["op"] == op]

    def test_builders(self) -> None:
        self.assertEqual(p.node("a", online=False), {
            "name": "a", "id": "id-a", "score": None, "online": False, "standby": False, "maintenance": False,
            "shutdown": False, "unclean": False, "attributes": {}})
        self.assertEqual(p.options(base="1"), {
            "symmetric": True, "stop_all": False, "maintenance": False, "fencing": False, "device": False,
            "strategy": None, "base": "1", "red": None, "yellow": None, "green": None})
        self.assertEqual(p.location(), {"pattern": None, "node": None, "score": None, "role": None,
                                        "discovery": None, "rules": []})
        self.assertEqual(p.pattern("(x)?b"), {"text": "(x)?b", "matched": True, "submatches": [[1, 2], [-1, -1]]})
        self.assertEqual(p.pattern("!^(d)"), {"text": "!^(d)", "matched": True, "submatches": [[0, 1], [0, 1]]})
        self.assertEqual(p.pattern("x"), {"text": "x", "matched": False, "submatches": []})

    def test_fixed_requests(self) -> None:
        self.assertEqual(Counter(r["op"] for r in self.fixed), Counter(
            {"placement_assign": 10283, "placement_failcount": 243, "placement_meta": 78}))

    def test_the_fixed_requests_are_these(self) -> None:
        """A change of them has to be one that was meant: the other tests see only some of what they try."""
        for kind, digest in DIGESTS.items():
            with self.subTest(kind):
                text = "\n".join(json.dumps(r, sort_keys=True) for r in getattr(p, f"{kind}_requests")())
                self.assertEqual(hashlib.sha256(text.encode()).hexdigest()[:16], digest)

    def test_scores_meet_in_both_orders(self) -> None:
        seen = {(i["options"]["symmetric"], *(w["score"] for w in i["locations"]))
                for i in self.inputs("placement_assign") if [w["node"] for w in i["locations"]] == ["n1", "n1"]}
        for case in itertools.product((True, False), p.SCORE_TEXTS, p.SCORE_TEXTS):
            self.assertIn(case, seen)

    def test_every_role_meets_every_discovery(self) -> None:
        for ruled in (True, False):
            seen = {(w["rules"][0]["role"] if ruled else w["role"], w["discovery"], i["meta"].get("target-role"))
                    for i in self.inputs("placement_assign") for w in i["locations"] if bool(w["rules"]) == ruled}
            self.assertLessEqual(set(itertools.product(p.ROLES, p.DISCOVERIES, (None, "Stopped"))), seen)

    def test_every_strategy_meets_every_colour(self) -> None:
        seen = {(i["options"]["strategy"], v, i["options"]["red"], i["meta"].get("allow-unhealthy-nodes"))
                for i in self.inputs("placement_assign") for n in i["nodes"] for v in n["attributes"].values()}
        cases = itertools.product(p.STRATEGIES, ("red", "yellow", "green", "10"), (None, "-20"), (None, "true"))
        self.assertLessEqual(set(cases), seen)

    def test_every_pair_of_states_is_tried_with_the_resource_everywhere(self) -> None:
        def state(n: dict[str, Any]) -> tuple[bool, ...]:
            return (n["online"], n["standby"], n["maintenance"], n["shutdown"], n["unclean"])

        seen = {(state(i["nodes"][0]), state(i["nodes"][1]), i["active"], i["meta"].get("is-managed"))
                for i in self.inputs("placement_assign") if len(i["nodes"]) == 2}
        states = [state(p.node("x", **s)) for s in p.STATES]
        self.assertEqual(len(set(states)), 6)
        self.assertLessEqual(set(itertools.product(states, states, (None, "n1", "n2"), (None, "false"))), seen)

    def test_failures_of_other_resources_and_times_around_the_timeout(self) -> None:
        names = {n for i in self.inputs("placement_failcount") for n in i["attributes"]}
        self.assertLessEqual({"fail-count-db-1#monitor_10000", "fail-count-db.1#monitor_10000"}, names)
        ids = {(i["id"], n) for i in self.inputs("placement_failcount") for n in i["attributes"]}
        self.assertIn(("a.b", "fail-count-a-b#monitor_10000"), ids)
        last = "last-failure-db.1#monitor_10000"
        self.assertLessEqual({str(p.T0 + d) for d in (-61, -60, -59)}, {
            i["attributes"][last] for i in self.inputs("placement_failcount")
            if i["timeout"] == "60s" and last in i["attributes"]})

    def test_the_seed_decides_the_random_requests(self) -> None:
        again = list(p.requests(0, 300))
        self.assertEqual(again, self.fixed + self.drawn)
        other = list(p.requests(1, 300))
        self.assertEqual(other[:len(self.fixed)], self.fixed)
        self.assertNotEqual(other[len(self.fixed):], self.drawn)

    def test_random_requests_can_be_written_as_xml(self) -> None:
        self.assertGreater(len(self.drawn), 800)
        self.assertEqual({r["op"] for r in self.drawn}, {"placement_assign", "placement_failcount", "placement_meta"})
        for r in self.drawn:
            ET.fromstring(p.cib(r))
        self.assertTrue(p.CONTROL.search("a\x0bb"))
        self.assertIsNone(p.CONTROL.search("a\t\n\rb"))
        with patch.object(p, "CONTROL", re.compile("")):  # the others are left out
            self.assertEqual(list(p.requests(0, 2)), self.fixed)


class ModelAnswers(unittest.TestCase):
    """What pcmk-model answers, where no oracle is at hand."""

    @classmethod
    def setUpClass(cls) -> None:
        subprocess.run(["lake", "build", "pcmk-model"], cwd=ROOT, check=True, capture_output=True)

    def ask(self, requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
        done = subprocess.run([str(ROOT / ".lake/build/bin/pcmk-model")], cwd=ROOT, check=True, capture_output=True,
                              text=True, input="".join(json.dumps(r) + "\n" for r in requests))
        return [json.loads(line) for line in done.stdout.splitlines()]

    def test_a_resource_is_placed_as_documented_or_as_the_code_does(self) -> None:
        two = [p.node("n1"), p.node("n2")]
        red = [p.node("n1", attributes={"#health-a": "red"}), p.node("n2")]
        failed = [p.node("n1", attributes={p.failure(rsc="db-1"): "3"}), p.node("n2")]
        cases: list[tuple[dict[str, Any], str | None]] = [
            (p.assign(two, [p.location("n2", "1")]), "n2"),
            (p.assign(two, [p.location("n1", "-1"), p.location("n2", "-INFINITY")]), None),
            (p.assign(two, symmetric=False), None),
            (p.assign(two, active="n2"), "n2"),  # of equal scores, where it is active, and else by name
            (p.assign(two[::-1]), "n1"),
            (p.assign(red, strategy="migrate-on-red"), "n2"),
            (p.assign(red, [p.location("n1", "5")], strategy="none"), "n1"),
            (p.assign(red, [p.location("n1", "5")], strategy="custom"), "n2"),  # though documented as not used
            (p.assign(two, symmetric=False, strategy="progressive", base="100"), "n1"),  # enabled by its health
            # banned by the failures of another resource
            (p.assign(failed, [p.location("n1", "5")], meta={"migration-threshold": "3"}), "n2"),
            # a value #default is as none, and a node without the attribute is banned
            (p.assign([p.node("n1", attributes={"a": "#Default"}), p.node("n2", attributes={"a": "-5"}), p.node("n3")],
                      [p.location(rules=[p.scored(p.everywhere(), None, "a")]), p.location("n3", "5")]), None),
            (p.assign(two, active="n1", meta={"is-managed": "false"}), "n1"),
            (p.assign(two, active="n1", meta={"target-role": "Stopped"}), None),
        ]
        for (request, want), answer in zip(cases, self.ask([r for r, _ in cases]), strict=True):
            with self.subTest(request):
                self.assertEqual(answer["ok"]["node"], want)
        answer, = self.ask([p.assign(two, [p.location("n1", "7", discovery="exclusive")])])
        scores = {"n1": [7, "exclusive"], "n2": [-1000000, "always"]}
        self.assertEqual(answer, {"ok": {"node": "n1", "scores": scores, "recheck": 0}})

    def test_failures_and_meta_attributes(self) -> None:
        own, other = (block("b", None, [], ("a", v), element="meta_attributes") for v in "12")
        answers = self.ask([p.failcount({p.failure(): "2", p.failure("start_0"): "3"}),
                            p.failcount({p.failure(rsc="dbx1"): "2"}), p.meta_request([own], [other]),
                            p.meta_request([], [other], {"a": "0"})])
        self.assertEqual([a["ok"] for a in answers[:2]], [5, 2])
        self.assertEqual([a["ok"]["table"]["a"] for a in answers[2:]], ["1", "0"])

    def test_what_is_outside_the_model(self) -> None:
        one = [p.node("n1")]
        failures = {p.failure(): "-INFINITY"}
        requests = [
            {"op": "placement_other", "input": {}}, p.assign([p.node("n1", attributes={"standby": "true"})]),
            p.assign([p.node("n1", attributes={"#kind": "#default"})]), p.assign([p.node("n1"), p.node("N1")]),
            p.assign([p.node("")]), p.assign(one, meta={"requires": "nothing"}),
            p.failcount({}, rsc="a b"), p.failcount({}, rsc=""),
            p.failcount({**failures, p.failure("start_0"): "INFINITY", p.failure("x_0"): "1", p.failure("y_0"): "-1"}),
            p.failcount({p.failure("a_0"): "600000", p.failure("b_0"): "600000", p.failure("c_0"): "-1"}),
            p.failcount({p.failure(kind="last-failure"): "253402300800"}),
            p.assign([p.node("n1", attributes={"#health-a": "600000", "#health-b": "600000", "#health-c": "-5"})],
                     strategy="progressive")]
        answers = self.ask(requests)
        self.assertEqual(["unsupported" in a for a in answers], [True] * 8 + [False] + [True] * 3, answers)

    def test_bad_requests_are_errors(self) -> None:
        good = p.assign([p.node("n1")])
        bad = [p.assign([p.node("n1")], active="n2"), {"op": "placement_assign", "input": {}},
               {**good, "input": {**good["input"], "options": p.options(symmetric="yes")}}]
        for answer in self.ask(bad):
            self.assertIn("error", answer)


if __name__ == "__main__":
    unittest.main()
