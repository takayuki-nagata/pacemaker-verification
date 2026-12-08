# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/inventory.py on small inventories built in a temporary directory.

Run with the other tests (see AGENTS.md, "Checks").
"""

from __future__ import annotations

import argparse
import copy
import json
import tempfile
import unittest
from collections.abc import Callable
from pathlib import Path
from typing import Any
from unittest import mock

from scripts import inventory

ROOT = Path(__file__).resolve().parents[2]

SHA = "0123456789abcdef0123456789abcdef01234567"

FINDING: dict[str, Any] = {
    "id": "F-0001", "title": "overflow", "status": "confirmed", "kind": "undefined-behaviour",
    "subsystem": "scores", "upstream": ["lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11"],
    "discovered": {"date": "2026-12-04", "how": "model-writing"},
    "evidence": [{"type": "lean", "name": "PcmkVerif.Proofs.add_comm"},
                 {"type": "campaign", "id": "C-0001"},
                 {"type": "corpus", "path": "difftest/corpus/scores/a.jsonl", "line": 1}],
    "upstream_main": {"checked": "2026-12-04", "commit": SHA, "result": "reproduces"},
    "report": None,
    "fork_issue": None,
}

SCORES: dict[str, Any] = {
    "area": "scores",
    "targets": [
        {"id": "scores/add", "kind": "difftest", "description": "addition",
         "upstream": ["lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11"],
         "goal": {"compared": 10}},
        {"id": "scores/proof", "kind": "proof", "description": "proofs", "upstream": [],
         "goal": {"theorems": ["PcmkVerif.Proofs.add_comm"]}},
    ],
    "out_of_scope": ["non-ASCII strings"],
}

ATTRD: dict[str, Any] = {
    "area": "attrd",
    "fault_model": ["partition", "hang"],
    "targets": [
        {"id": "attrd/explore", "kind": "explore", "description": "sync", "upstream": [],
         "goal": {"nodes": 3, "depth": 10, "faults": {"partition": 1}}},
        {"id": "attrd/trace", "kind": "trace", "description": "runs", "upstream": [],
         "goal": {"runs": 5}},
    ],
}

DIFFTEST: dict[str, Any] = {
    "id": "C-0001", "date": "2026-12-04", "kind": "difftest", "area": "scores",
    "targets": ["scores/add"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"seed": 0, "count": 5},
    "result": {"compared": 12, "agree": 11, "disagree": 1, "skipped": 0},
    "triage": [{"finding": "F-0001"}],
}

EXPLORE: dict[str, Any] = {
    "id": "C-0002", "date": "2026-12-04", "kind": "explore", "area": "attrd",
    "targets": ["attrd/explore"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"model": "Attrd", "properties": ["agree"],
               "bounds": {"nodes": 3, "depth": 12, "faults": {"partition": 1, "hang": 1}}},
    "result": {"states": 1000, "complete": True, "violations": 0},
}

TRACE: dict[str, Any] = {
    "id": "C-0003", "date": "2026-12-04", "kind": "trace", "area": "attrd",
    "targets": ["attrd/trace"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"scenario": "s", "faults": ["hang"], "workload": ["attrd_updater"], "runs": 2},
    "result": {"events": 50, "accepted": 2, "rejected": 0},
}

CLUSTER: dict[str, Any] = {
    "area": "cluster",
    "fault_model": ["partition", "hang", "fence-failure"],
    "targets": [
        {"id": "cluster/faults", "kind": "testbed", "description": "external checks", "upstream": [],
         "goal": {"runs": 3}},
    ],
}

# not in the fixture by default (the numbering tests expect three campaigns)
TESTBED: dict[str, Any] = {
    "id": "C-0004", "date": "2026-12-05", "kind": "testbed", "area": "cluster",
    "targets": ["cluster/faults"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"scenario": "s", "faults": ["partition"], "workload": ["attrd_updater"], "runs": 3},
    "result": {"events": 900, "passed": 3, "failed": 0},
}


def finding_text(meta: dict[str, Any], body: str = "## Summary\n\nText.\n") -> str:
    return "```json\n" + json.dumps(meta, indent=2) + "\n```\n\n" + body


class Fixture:
    """A small repository: upstream source, a Lean file, a corpus and an inventory."""

    def __init__(self, base: Path) -> None:
        self.root = base / "repo"
        self.private = base / "private"
        self.findings: dict[str, dict[str, Any]] = {"F-0001": copy.deepcopy(FINDING)}
        self.areas: dict[str, dict[str, Any]] = {"scores": copy.deepcopy(SCORES), "attrd": copy.deepcopy(ATTRD),
                      "cluster": copy.deepcopy(CLUSTER)}
        self.campaigns: dict[str, dict[str, Any]] = {c["id"]: copy.deepcopy(c) for c in (DIFFTEST, EXPLORE, TRACE)}
        self.corpus: list[dict[str, Any]] = [
            {"request": {"op": "x"}, "class": "implementation-bug", "finding": "F-0001"}
        ]
        self.faults: dict[str, Any] = json.loads((ROOT / "coverage" / "faults.json").read_text(encoding="utf-8"))

    def write(self) -> Path:
        r = self.root
        (r / "upstream/pacemaker/lib/common").mkdir(parents=True, exist_ok=True)
        (r / "upstream/pacemaker/lib/common/scores.c").write_text("int\npcmk__add_scores(int a, int b)\n")
        (r / "PcmkVerif/Proofs").mkdir(parents=True, exist_ok=True)
        (r / "PcmkVerif/Proofs/A.lean").write_text(
            "namespace PcmkVerif.Proofs\n\ntheorem add_comm : True := trivial\n\nend PcmkVerif.Proofs\n"
        )
        (r / "difftest/corpus/scores").mkdir(parents=True, exist_ok=True)
        (r / "difftest/corpus/scores/a.jsonl").write_text(
            "".join(json.dumps(e) + "\n" for e in self.corpus)
        )
        (r / "findings").mkdir(exist_ok=True)
        for fid, meta in self.findings.items():
            (r / "findings" / f"{fid}.md").write_text(finding_text(meta))
        (r / "coverage/campaigns").mkdir(parents=True, exist_ok=True)
        (r / "coverage/faults.json").write_text(json.dumps(self.faults))
        for name, data in self.areas.items():
            (r / "coverage" / f"{name}.json").write_text(json.dumps(data))
        for cid, data in self.campaigns.items():
            (r / "coverage/campaigns" / f"{cid}.json").write_text(json.dumps(data))
        return r

    def errors(self) -> list[str]:
        return inventory.check(self.write(), self.private).errors


class InventoryTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.fx = Fixture(Path(self.tmp.name))

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def assertProblem(self, needle: str) -> None:
        errors = self.fx.errors()
        self.assertTrue(any(needle in e for e in errors), f"{needle!r} not in {errors}")

    def test_valid(self) -> None:
        self.assertEqual(self.fx.errors(), [])

    def test_repository_inventory_is_valid(self) -> None:
        self.assertEqual(inventory.check(ROOT, None).errors, [])

    def test_report(self) -> None:
        inv = inventory.check(self.fx.write(), None)
        text = inventory.report(inv)
        self.assertIn("F-0001  confirmed", text)
        self.assertRegex(text, r"scores/add\s+difftest\s+failing\s+compared 12/10, disagree 1")
        self.assertRegex(text, r"attrd/explore\s+explore\s+reached")
        self.assertRegex(text, r"attrd/trace\s+trace\s+open\s+runs 2/5")
        self.assertRegex(text, r"partition\s+explored\n")
        self.assertRegex(text, r"hang\s+explored and traced")

    def test_explore_not_reached_when_incomplete(self) -> None:
        self.fx.campaigns["C-0002"]["result"]["complete"] = False
        text = inventory.report(inventory.check(self.fx.write(), None))
        self.assertRegex(text, r"attrd/explore\s+explore\s+open")

    # findings

    def test_finding_id_must_match_file(self) -> None:
        self.fx.findings["F-0001"]["id"] = "F-0002"
        self.assertProblem("'id' must be 'F-0001'")

    def test_duplicate_id_with_private_finding(self) -> None:
        self.fx.private.mkdir()
        (self.fx.private / "F-0001.md").write_text(finding_text(FINDING))
        self.assertProblem("duplicate finding id F-0001")

    def test_fork_issue_must_be_on_the_fork(self) -> None:
        self.fx.findings["F-0001"]["fork_issue"] = "https://github.com/takayuki-nagata/pacemaker/issues/3"
        self.assertEqual(self.fx.errors(), [])
        for bad in ("https://github.com/ClusterLabs/pacemaker/issues/3",
                    "https://github.com/takayuki-nagata/pacemaker/pull/3", 3):
            self.fx.findings["F-0001"]["fork_issue"] = bad
            self.assertProblem("'fork_issue' is null or")

    def test_unknown_upstream_function(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = ["lib/common/scores.c:no_such_fn @ Pacemaker-2.1.11"]
        self.assertProblem("no definition of no_such_fn")

    def test_unknown_upstream_file(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = ["lib/x.c:f @ Pacemaker-2.1.11"]
        self.assertProblem("upstream file lib/x.c not found")

    def test_upstream_reference_names_the_release(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = ["lib/common/scores.c:pcmk__add_scores"]
        self.assertProblem("must read")

    def test_unknown_lean_name(self) -> None:
        self.fx.findings["F-0001"]["evidence"][0]["name"] = "PcmkVerif.Proofs.nope"
        self.assertProblem("Lean declaration not found")

    def test_lean_name_needs_namespace(self) -> None:
        self.fx.findings["F-0001"]["evidence"][0]["name"] = "add_comm"
        self.assertProblem("Lean declaration not found")

    def test_unknown_corpus_line(self) -> None:
        self.fx.findings["F-0001"]["evidence"][2]["line"] = 2
        self.assertProblem("no such corpus line")

    def test_unknown_campaign_evidence(self) -> None:
        self.fx.findings["F-0001"]["evidence"][1]["id"] = "C-0009"
        self.assertProblem("no such campaign")

    def test_bad_status(self) -> None:
        self.fx.findings["F-0001"]["status"] = "maybe"
        self.assertProblem("'status' must be one of")

    def test_confirmed_needs_more_than_lean(self) -> None:
        self.fx.findings["F-0001"]["evidence"] = [{"type": "lean", "name": "PcmkVerif.Proofs.add_comm"}]
        self.assertProblem("status confirmed needs a reproduction")

    def test_confirmed_is_not_met_by_a_document(self) -> None:
        self.fx.findings["F-0001"]["evidence"] = [{"type": "doc", "path": "coverage/faults.json"}]
        self.assertProblem("status confirmed needs a reproduction")

    def test_confirmed_is_not_met_by_an_unrelated_campaign(self) -> None:
        self.fx.findings["F-0001"]["evidence"] = [{"type": "campaign", "id": "C-0002"}]
        self.assertProblem("status confirmed needs a reproduction")

    def test_confirmed_by_a_campaign_that_triaged_to_it(self) -> None:
        self.fx.findings["F-0001"]["evidence"] = [{"type": "campaign", "id": "C-0001"}]
        self.assertEqual(self.fx.errors(), [])

    def test_undefined_behaviour_confirmed_by_upstream_lines(self) -> None:
        self.fx.findings["F-0001"]["evidence"] = [
            {"type": "upstream", "ref": "lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11",
             "lines": [1, 2]}]
        self.assertEqual(self.fx.errors(), [])
        self.fx.findings["F-0001"]["kind"] = "safety"
        self.assertProblem("status confirmed needs a reproduction")

    def test_upstream_lines_must_include_the_definition(self) -> None:
        self.fx.findings["F-0001"]["evidence"].append(
            {"type": "upstream", "ref": "lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11",
             "lines": [1, 1]})
        self.assertProblem("must be in the file and include the definition")

    def test_upstream_reference_needs_a_definition(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = ["lib/common/scores.c:int @ Pacemaker-2.1.11"]
        self.assertProblem("no definition of int")

    def test_lean_names_in_comments_do_not_count(self) -> None:
        self.fx.write()
        (self.fx.root / "PcmkVerif/Proofs/B.lean").write_text(
            "namespace PcmkVerif.Proofs\n/-- theorem ghost : True -/\n-- theorem ghost2\nend PcmkVerif.Proofs\n")
        names = inventory.Refs(self.fx.root).lean_names()
        self.assertIn("PcmkVerif.Proofs.add_comm", names)
        self.assertNotIn("PcmkVerif.Proofs.ghost", names)
        self.assertNotIn("PcmkVerif.Proofs.ghost2", names)

    def test_fixed_upstream_needs_upstream_main(self) -> None:
        self.fx.findings["F-0001"]["status"] = "fixed-upstream"
        self.assertProblem("needs upstream_main.result 'fixed'")

    def test_duplicate_needs_target(self) -> None:
        self.fx.findings["F-0001"]["status"] = "duplicate"
        self.assertProblem("a duplicate needs 'duplicate_of'")

    def test_summary_required(self) -> None:
        self.fx.write()
        path = self.fx.root / "findings/F-0001.md"
        path.write_text(finding_text(FINDING, "## Evidence\n\nx\n"))
        errors = inventory.check(self.fx.root, None).errors
        self.assertTrue(any("'## Summary'" in e for e in errors), errors)

    def test_metadata_block_required(self) -> None:
        self.fx.write()
        (self.fx.root / "findings/F-0001.md").write_text("# F-0001\n")
        errors = inventory.check(self.fx.root, None).errors
        self.assertTrue(any("```json" in e for e in errors), errors)

    # malformed input is reported, never raised

    def test_unhashable_values_are_reported(self) -> None:
        cases: list[Callable[[Fixture], object]] = [
            lambda fx: fx.findings["F-0001"].update(status="duplicate", duplicate_of=[1]),
            lambda fx: fx.findings["F-0001"]["evidence"].append({"type": "lean", "name": [1]}),
            lambda fx: fx.findings["F-0001"]["evidence"].append({"type": "campaign", "id": {}}),
            lambda fx: fx.campaigns["C-0001"].update(area=[]),
            lambda fx: fx.campaigns["C-0001"].update(targets=[["x"]]),
            lambda fx: fx.campaigns["C-0003"]["params"].update(faults=[["hang"]]),
            lambda fx: fx.campaigns["C-0001"].update(triage=[{"finding": []}]),
            lambda fx: fx.corpus[0].update(finding=[]),
            lambda fx: fx.areas["scores"]["targets"][1]["goal"].update(theorems=[[1]]),
            lambda fx: fx.faults.update(out_of_scope=5),
            lambda fx: fx.campaigns["C-0003"]["params"].update(runs="2"),
        ]
        for i, change in enumerate(cases):
            with self.subTest(case=i), tempfile.TemporaryDirectory() as d:
                fx = Fixture(Path(d))
                change(fx)
                errors = fx.errors()
                self.assertTrue(errors)
                self.assertFalse(any("internal error" in e for e in errors), errors)

    def test_unreadable_files_are_reported(self) -> None:
        root = self.fx.write()
        (root / "findings/F-0002.md").write_bytes(b"\xff\xfe")
        (root / "coverage/campaigns/C-0009.json").mkdir()
        errors = inventory.check(root, None).errors
        self.assertTrue(any("F-0002.md: not valid UTF-8" in e for e in errors), errors)
        self.assertTrue(any("C-0009.json: a campaign file" in e for e in errors), errors)

    def test_unexpected_shapes_become_an_error(self) -> None:
        self.fx.areas["scores"]["targets"][0]["goal"] = {"compared": 10}
        self.fx.campaigns["C-0001"]["params"] = {"seed": 0, "count": 5}
        root = self.fx.write()
        with mock.patch.object(inventory, "check_faults", side_effect=ZeroDivisionError):
            errors = inventory.check(root, None).errors
        self.assertTrue(any("internal error" in e for e in errors), errors)

    # private findings

    def private_finding(self) -> None:
        self.fx.private.mkdir()
        meta = dict(FINDING, id="F-0002", status="suspected", evidence=[])
        (self.fx.private / "F-0002.md").write_text(finding_text(meta))

    def test_private_finding_has_no_fork_issue(self) -> None:
        self.fx.private.mkdir()
        meta = dict(FINDING, id="F-0002", status="suspected", evidence=[],
                    fork_issue="https://github.com/takayuki-nagata/pacemaker/issues/1")
        (self.fx.private / "F-0002.md").write_text(finding_text(meta))
        self.assertProblem("a private finding has no 'fork_issue'")

    def test_tree_corpus_may_not_name_a_private_finding(self) -> None:
        self.private_finding()
        self.fx.corpus[0]["finding"] = "F-0002"
        self.assertProblem("names F-0002, which is private")

    def test_tree_triage_may_not_name_a_private_finding(self) -> None:
        self.private_finding()
        self.fx.campaigns["C-0001"]["triage"] = [{"finding": "F-0002"}]
        self.assertProblem("triage names F-0002, which is private")

    def test_faults_file_needs_its_keys(self) -> None:
        self.fx.faults = {}
        self.assertProblem("'faults' must be a non-empty list")
        self.fx.faults = {"faults": [{"id": "hang", "description": "", "model": "", "inject": ""},
                                     {"id": "partition", "description": "", "model": "", "inject": ""}],
                          "out_of_scope": "abc"}
        self.assertProblem("'out_of_scope' must be a list of strings")

    # areas and faults

    def test_unknown_fault_in_fault_model(self) -> None:
        self.fx.areas["attrd"]["fault_model"].append("meteor")
        self.assertProblem("fault 'meteor' is not defined")

    def test_goal_fault_outside_fault_model(self) -> None:
        self.fx.areas["attrd"]["targets"][0]["goal"]["faults"]["crash-reboot"] = 1
        self.assertProblem("fault 'crash-reboot' is not in the area's fault_model")

    def test_target_id_prefix(self) -> None:
        self.fx.areas["scores"]["targets"][0]["id"] = "add"
        self.assertProblem("must start with 'scores/'")

    def test_proof_goal_names_theorems(self) -> None:
        self.fx.areas["scores"]["targets"][1]["goal"]["theorems"] = ["PcmkVerif.Proofs.missing"]
        self.assertProblem("Lean declaration 'PcmkVerif.Proofs.missing' not found")

    # campaigns

    def test_by_target_credits_each_target(self) -> None:
        self.fx.areas["scores"]["targets"].append(
            {"id": "scores/parse", "kind": "difftest", "description": "parse", "upstream": [],
             "goal": {"compared": 5}})
        c = self.fx.campaigns["C-0001"]
        c["targets"] = ["scores/add", "scores/parse"]
        c["result"]["by_target"] = {
            "scores/add": {"compared": 4, "agree": 3, "disagree": 1, "skipped": 0},
            "scores/parse": {"compared": 8, "agree": 8, "disagree": 0, "skipped": 0},
        }
        inv = inventory.check(self.fx.write(), None)
        self.assertEqual(inv.errors, [])
        text = inventory.report(inv)
        self.assertRegex(text, r"scores/add\s+difftest\s+failing\s+compared 4/10, disagree 1")
        self.assertRegex(text, r"scores/parse\s+difftest\s+reached\s+compared 8/5, disagree 0")

    def test_by_target_must_add_up(self) -> None:
        self.fx.campaigns["C-0001"]["result"]["by_target"] = {
            "scores/add": {"compared": 2, "agree": 1, "disagree": 1, "skipped": 0}}
        self.assertProblem("the compared counts do not add up")

    def test_failures_need_triage(self) -> None:
        del self.fx.campaigns["C-0001"]["triage"]
        self.assertProblem("result.disagree is 1: record the triage")

    def test_triage_must_exist(self) -> None:
        self.fx.campaigns["C-0001"]["triage"] = [{"finding": "F-0042"}]
        self.assertProblem("triage entry")

    def test_counts_must_add_up(self) -> None:
        self.fx.campaigns["C-0001"]["result"]["agree"] = 3
        self.assertProblem("compared must equal agree + disagree")

    def test_campaign_target_kind(self) -> None:
        self.fx.campaigns["C-0001"]["targets"] = ["scores/proof"]
        self.assertProblem("is a proof target, not difftest")

    def test_campaign_target_area(self) -> None:
        self.fx.campaigns["C-0001"]["targets"] = ["attrd/trace"]
        self.assertProblem("is not a target of area scores")

    def test_campaign_required_keys(self) -> None:
        del self.fx.campaigns["C-0002"]["result"]["states"]
        self.assertProblem("result.states is required")

    def test_trace_fault_outside_fault_model(self) -> None:
        self.fx.campaigns["C-0003"]["params"]["faults"] = ["delay"]
        self.assertProblem("fault 'delay' is not in the area's fault_model")

    def test_explore_fault_outside_fault_model(self) -> None:
        self.fx.campaigns["C-0002"]["params"]["bounds"]["faults"]["daemon-crash"] = 1
        self.assertProblem("fault 'daemon-crash' is not in the area's fault_model")

    def test_difftest_with_several_targets_needs_by_target(self) -> None:
        self.fx.areas["scores"]["targets"].append(
            {"id": "scores/parse", "kind": "difftest", "description": "parse", "upstream": [],
             "goal": {"compared": 5}})
        self.fx.campaigns["C-0001"]["targets"] = ["scores/add", "scores/parse"]
        self.assertProblem("result.by_target is required")

    def test_params_are_validated(self) -> None:
        self.fx.campaigns["C-0001"]["params"] = {"seed": "x", "count": -1}
        self.fx.campaigns["C-0002"]["params"]["properties"] = []
        self.fx.campaigns["C-0003"]["params"]["runs"] = 3
        errors = self.fx.errors()
        for needle in ("params.seed must be an integer", "params.count must be a positive count",
                       "params.properties must be", "accepted + result.rejected must equal params.runs"):
            self.assertTrue(any(needle in e for e in errors), (needle, errors))

    def test_report_counts_a_repeated_run_once(self) -> None:
        again = dict(copy.deepcopy(DIFFTEST), id="C-0004", triage=[{"finding": "F-0001"}])
        self.fx.campaigns["C-0004"] = again
        text = inventory.report(inventory.check(self.fx.write(), None))
        self.assertRegex(text, r"scores/add\s+difftest\s+failing\s+compared 12/10")

    def test_violations_do_not_count_as_explored(self) -> None:
        self.fx.campaigns["C-0002"]["result"]["violations"] = 3
        self.fx.campaigns["C-0002"]["triage"] = [{"finding": "F-0001"}]
        text = inventory.report(inventory.check(self.fx.write(), None))
        self.assertRegex(text, r"attrd/explore\s+explore\s+failing")
        self.assertRegex(text, r"partition\s+none")
        self.assertRegex(text, r"hang\s+traced")

    def test_testbed_campaign(self) -> None:
        self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(inventory.check(self.fx.write(), None))
        self.assertRegex(text, r"cluster/faults\s+testbed\s+reached\s+runs 3/3, failed 0")
        self.assertRegex(text, r"partition\s+checked\n")
        self.assertRegex(text, r"hang\s+none\n")

    def test_testbed_failures_are_not_tested(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "passed": 2, "failed": 1}
        c["triage"] = [{"finding": "F-0001"}]
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(inventory.check(self.fx.write(), None))
        self.assertRegex(text, r"cluster/faults\s+testbed\s+failing\s+runs 3/3, failed 1")
        self.assertRegex(text, r"partition\s+none\n")

    def test_testbed_counts_must_add_up(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"]["passed"] = 2
        self.assertProblem("result.passed + result.failed must equal params.runs")

    def test_testbed_result_keys(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "accepted": 3, "rejected": 0}
        self.assertProblem("result.passed is required for a testbed campaign")

    def test_testbed_fault_outside_fault_model(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["params"]["faults"] = ["delay"]
        self.assertProblem("params.faults: fault 'delay' is not in the area's fault_model")

    def test_testbed_goal(self) -> None:
        self.fx.areas["cluster"]["targets"][0]["goal"] = {"compared": 3}
        self.assertProblem("goal of a testbed target is")

    def test_testbed_triage_corpus_directory(self) -> None:
        root = self.fx.write()
        (root / "testbed/corpus").mkdir(parents=True)
        (root / "testbed/corpus/r1.json").write_text("{}\n")
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "passed": 2, "failed": 1}
        c["triage"] = [{"corpus": "testbed/corpus/r1.json"}]
        self.assertEqual(self.fx.errors(), [])
        c["triage"] = [{"corpus": "difftest/corpus/scores/a.jsonl"}]
        self.assertProblem("or {\"corpus\"} under testbed/corpus/")

    def test_commit_is_full(self) -> None:
        self.fx.campaigns["C-0001"]["commit"] = "abc123"
        self.assertProblem("'commit' must be a full commit id")

    # corpus

    def test_implementation_bug_needs_finding(self) -> None:
        del self.fx.corpus[0]["finding"]
        self.assertProblem("an implementation-bug needs 'finding'")

    def test_corpus_class(self) -> None:
        self.fx.corpus[0]["class"] = "bug"
        self.assertProblem("'class' must be one of")

    # writing

    def test_add_campaign_numbers_and_validates(self) -> None:
        root = self.fx.write()
        src = Path(self.tmp.name) / "new.json"
        rec = {k: v for k, v in DIFFTEST.items() if k not in ("id", "triage")}
        rec["result"] = {"compared": 3, "agree": 3, "disagree": 0, "skipped": 1}
        src.write_text(json.dumps(rec))
        path, errors = inventory.add_campaign(root, None, src)
        self.assertEqual(errors, [])
        assert path is not None
        self.assertEqual(path.name, "C-0004.json")
        self.assertEqual(json.loads(path.read_text())["id"], "C-0004")

    def test_add_campaign_leaves_nothing_when_the_check_fails(self) -> None:
        root = self.fx.write()
        src = Path(self.tmp.name) / "odd.json"
        rec = {k: v for k, v in DIFFTEST.items() if k != "id"}
        rec["area"] = []
        src.write_text(json.dumps(rec))
        path, errors = inventory.add_campaign(root, None, src)
        self.assertIsNone(path)
        self.assertTrue(errors)
        self.assertEqual(sorted(p.name for p in (root / "coverage/campaigns").iterdir()),
                         ["C-0001.json", "C-0002.json", "C-0003.json"])

    def test_add_campaign_rejects_invalid(self) -> None:
        root = self.fx.write()
        src = Path(self.tmp.name) / "bad.json"
        rec = {k: v for k, v in DIFFTEST.items() if k not in ("id", "triage")}
        src.write_text(json.dumps(rec))
        path, errors = inventory.add_campaign(root, None, src)
        self.assertIsNone(path)
        self.assertTrue(any("record the triage" in e for e in errors), errors)
        self.assertFalse((root / "coverage/campaigns/C-0004.json").exists())

    def test_new_finding_template_is_valid(self) -> None:
        root = self.fx.write()
        args = argparse.Namespace(title="t", kind="safety", subsystem="attrd", how="explore",
                                  private_finding=False)
        path = inventory.new_finding(root, None, args)
        self.assertEqual(path.name, "F-0002.md")
        self.assertEqual(inventory.check(root, None).errors, [])
