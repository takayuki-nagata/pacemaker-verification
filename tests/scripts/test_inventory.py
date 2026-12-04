# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/inventory.py on small inventories built in a temporary directory.

Run with `python3 -I -m unittest discover -s tests/scripts`.
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import inventory  # noqa: E402

SHA = "0123456789abcdef0123456789abcdef01234567"

FINDING = {
    "id": "F-0001", "title": "overflow", "status": "confirmed", "kind": "undefined-behaviour",
    "subsystem": "scores", "upstream": ["lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11"],
    "discovered": {"date": "2026-12-04", "how": "model-writing"},
    "evidence": [{"type": "lean", "name": "PcmkVerif.Proofs.add_comm"},
                 {"type": "campaign", "id": "C-0001"},
                 {"type": "corpus", "path": "difftest/corpus/scores/a.jsonl", "line": 1}],
    "upstream_main": {"checked": "2026-12-04", "commit": SHA, "result": "reproduces"},
    "report": None,
}

SCORES = {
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

ATTRD = {
    "area": "attrd",
    "fault_model": ["partition", "hang"],
    "targets": [
        {"id": "attrd/explore", "kind": "explore", "description": "sync", "upstream": [],
         "goal": {"nodes": 3, "depth": 10, "faults": {"partition": 1}}},
        {"id": "attrd/trace", "kind": "trace", "description": "runs", "upstream": [],
         "goal": {"runs": 5}},
    ],
}

DIFFTEST = {
    "id": "C-0001", "date": "2026-12-04", "kind": "difftest", "area": "scores",
    "targets": ["scores/add"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"seed": 0, "count": 5},
    "result": {"compared": 12, "agree": 11, "disagree": 1, "skipped": 0},
    "triage": [{"finding": "F-0001"}],
}

EXPLORE = {
    "id": "C-0002", "date": "2026-12-04", "kind": "explore", "area": "attrd",
    "targets": ["attrd/explore"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"model": "Attrd", "properties": ["agree"],
               "bounds": {"nodes": 3, "depth": 12, "faults": {"partition": 1, "hang": 1}}},
    "result": {"states": 1000, "complete": True, "violations": 0},
}

TRACE = {
    "id": "C-0003", "date": "2026-12-04", "kind": "trace", "area": "attrd",
    "targets": ["attrd/trace"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"scenario": "s", "faults": ["hang"], "workload": ["attrd_updater"], "runs": 2},
    "result": {"events": 50, "accepted": 2, "rejected": 0},
}


def finding_text(meta: dict, body: str = "## Summary\n\nText.\n") -> str:
    return "```json\n" + json.dumps(meta, indent=2) + "\n```\n\n" + body


class Fixture:
    """A small repository: upstream source, a Lean file, a corpus and an inventory."""

    def __init__(self, base: Path):
        self.root = base / "repo"
        self.private = base / "private"
        self.findings = {"F-0001": copy.deepcopy(FINDING)}
        self.areas = {"scores": copy.deepcopy(SCORES), "attrd": copy.deepcopy(ATTRD)}
        self.campaigns = {c["id"]: copy.deepcopy(c) for c in (DIFFTEST, EXPLORE, TRACE)}
        self.corpus = [{"request": {"op": "x"}, "class": "implementation-bug", "finding": "F-0001"}]
        self.faults = json.loads((ROOT / "coverage" / "faults.json").read_text(encoding="utf-8"))

    def write(self) -> Path:
        r = self.root
        (r / "upstream/pacemaker/lib/common").mkdir(parents=True)
        (r / "upstream/pacemaker/lib/common/scores.c").write_text("int\npcmk__add_scores(int a, int b)\n")
        (r / "PcmkVerif/Proofs").mkdir(parents=True)
        (r / "PcmkVerif/Proofs/A.lean").write_text(
            "namespace PcmkVerif.Proofs\n\ntheorem add_comm : True := trivial\n\nend PcmkVerif.Proofs\n"
        )
        (r / "difftest/corpus/scores").mkdir(parents=True)
        (r / "difftest/corpus/scores/a.jsonl").write_text(
            "".join(json.dumps(e) + "\n" for e in self.corpus)
        )
        (r / "findings").mkdir()
        for fid, meta in self.findings.items():
            (r / "findings" / f"{fid}.md").write_text(finding_text(meta))
        (r / "coverage/campaigns").mkdir(parents=True)
        (r / "coverage/faults.json").write_text(json.dumps(self.faults))
        for name, data in self.areas.items():
            (r / "coverage" / f"{name}.json").write_text(json.dumps(data))
        for cid, data in self.campaigns.items():
            (r / "coverage/campaigns" / f"{cid}.json").write_text(json.dumps(data))
        return r

    def errors(self) -> list[str]:
        return inventory.check(self.write(), self.private).errors


class InventoryTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.fx = Fixture(Path(self.tmp.name))

    def tearDown(self):
        self.tmp.cleanup()

    def assertProblem(self, needle: str):
        errors = self.fx.errors()
        self.assertTrue(any(needle in e for e in errors), f"{needle!r} not in {errors}")

    def test_valid(self):
        self.assertEqual(self.fx.errors(), [])

    def test_repository_inventory_is_valid(self):
        self.assertEqual(inventory.check(ROOT, None).errors, [])

    def test_report(self):
        inv = inventory.check(self.fx.write(), None)
        text = inventory.report(inv)
        self.assertIn("F-0001  confirmed", text)
        self.assertRegex(text, r"scores/add\s+difftest\s+reached\s+compared 12/10, disagree 1")
        self.assertRegex(text, r"attrd/explore\s+explore\s+reached")
        self.assertRegex(text, r"attrd/trace\s+trace\s+open\s+runs 2/5")
        self.assertRegex(text, r"partition\s+explored\n")
        self.assertRegex(text, r"hang\s+explored and traced")

    def test_explore_not_reached_when_incomplete(self):
        self.fx.campaigns["C-0002"]["result"]["complete"] = False
        text = inventory.report(inventory.check(self.fx.write(), None))
        self.assertRegex(text, r"attrd/explore\s+explore\s+open")

    # findings

    def test_finding_id_must_match_file(self):
        self.fx.findings["F-0001"]["id"] = "F-0002"
        self.assertProblem("'id' must be 'F-0001'")

    def test_duplicate_id_with_private_finding(self):
        self.fx.private.mkdir()
        (self.fx.private / "F-0001.md").write_text(finding_text(FINDING))
        self.assertProblem("duplicate finding id F-0001")

    def test_unknown_upstream_function(self):
        self.fx.findings["F-0001"]["upstream"] = ["lib/common/scores.c:no_such_fn @ Pacemaker-2.1.11"]
        self.assertProblem("no_such_fn does not appear")

    def test_unknown_upstream_file(self):
        self.fx.findings["F-0001"]["upstream"] = ["lib/x.c:f @ Pacemaker-2.1.11"]
        self.assertProblem("upstream file lib/x.c not found")

    def test_upstream_reference_names_the_release(self):
        self.fx.findings["F-0001"]["upstream"] = ["lib/common/scores.c:pcmk__add_scores"]
        self.assertProblem("must read")

    def test_unknown_lean_name(self):
        self.fx.findings["F-0001"]["evidence"][0]["name"] = "PcmkVerif.Proofs.nope"
        self.assertProblem("Lean declaration not found")

    def test_lean_name_needs_namespace(self):
        self.fx.findings["F-0001"]["evidence"][0]["name"] = "add_comm"
        self.assertProblem("Lean declaration not found")

    def test_unknown_corpus_line(self):
        self.fx.findings["F-0001"]["evidence"][2]["line"] = 2
        self.assertProblem("no such corpus line")

    def test_unknown_campaign_evidence(self):
        self.fx.findings["F-0001"]["evidence"][1]["id"] = "C-0009"
        self.assertProblem("no such campaign")

    def test_bad_status(self):
        self.fx.findings["F-0001"]["status"] = "maybe"
        self.assertProblem("'status' must be one of")

    def test_confirmed_needs_more_than_lean(self):
        self.fx.findings["F-0001"]["evidence"] = [{"type": "lean", "name": "PcmkVerif.Proofs.add_comm"}]
        self.assertProblem("needs evidence other than a Lean declaration")

    def test_fixed_upstream_needs_upstream_main(self):
        self.fx.findings["F-0001"]["status"] = "fixed-upstream"
        self.assertProblem("needs upstream_main.result 'fixed'")

    def test_duplicate_needs_target(self):
        self.fx.findings["F-0001"]["status"] = "duplicate"
        self.assertProblem("a duplicate needs 'duplicate_of'")

    def test_summary_required(self):
        self.fx.write()
        path = self.fx.root / "findings/F-0001.md"
        path.write_text(finding_text(FINDING, "## Evidence\n\nx\n"))
        errors = inventory.check(self.fx.root, None).errors
        self.assertTrue(any("'## Summary'" in e for e in errors), errors)

    def test_metadata_block_required(self):
        self.fx.write()
        (self.fx.root / "findings/F-0001.md").write_text("# F-0001\n")
        errors = inventory.check(self.fx.root, None).errors
        self.assertTrue(any("```json" in e for e in errors), errors)

    # areas and faults

    def test_unknown_fault_in_fault_model(self):
        self.fx.areas["attrd"]["fault_model"].append("meteor")
        self.assertProblem("fault 'meteor' is not defined")

    def test_goal_fault_outside_fault_model(self):
        self.fx.areas["attrd"]["targets"][0]["goal"]["faults"]["crash-reboot"] = 1
        self.assertProblem("fault 'crash-reboot' is not in the area's fault_model")

    def test_target_id_prefix(self):
        self.fx.areas["scores"]["targets"][0]["id"] = "add"
        self.assertProblem("must start with 'scores/'")

    def test_proof_goal_names_theorems(self):
        self.fx.areas["scores"]["targets"][1]["goal"]["theorems"] = ["PcmkVerif.Proofs.missing"]
        self.assertProblem("Lean declaration 'PcmkVerif.Proofs.missing' not found")

    # campaigns

    def test_by_target_credits_each_target(self):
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
        self.assertRegex(text, r"scores/add\s+difftest\s+open\s+compared 4/10, disagree 1")
        self.assertRegex(text, r"scores/parse\s+difftest\s+reached\s+compared 8/5, disagree 0")

    def test_by_target_must_add_up(self):
        self.fx.campaigns["C-0001"]["result"]["by_target"] = {
            "scores/add": {"compared": 2, "agree": 1, "disagree": 1, "skipped": 0}}
        self.assertProblem("the compared counts do not add up")

    def test_failures_need_triage(self):
        del self.fx.campaigns["C-0001"]["triage"]
        self.assertProblem("result.disagree is 1: record the triage")

    def test_triage_must_exist(self):
        self.fx.campaigns["C-0001"]["triage"] = [{"finding": "F-0042"}]
        self.assertProblem("triage entry")

    def test_counts_must_add_up(self):
        self.fx.campaigns["C-0001"]["result"]["agree"] = 3
        self.assertProblem("compared must equal agree + disagree")

    def test_campaign_target_kind(self):
        self.fx.campaigns["C-0001"]["targets"] = ["scores/proof"]
        self.assertProblem("is a proof target, not difftest")

    def test_campaign_target_area(self):
        self.fx.campaigns["C-0001"]["targets"] = ["attrd/trace"]
        self.assertProblem("is not a target of area scores")

    def test_campaign_required_keys(self):
        del self.fx.campaigns["C-0002"]["result"]["states"]
        self.assertProblem("result.states is required")

    def test_trace_fault_outside_fault_model(self):
        self.fx.campaigns["C-0003"]["params"]["faults"] = ["delay"]
        self.assertProblem("fault 'delay' is not in the area's fault_model")

    def test_explore_fault_outside_fault_model(self):
        self.fx.campaigns["C-0002"]["params"]["bounds"]["faults"]["daemon-crash"] = 1
        self.assertProblem("fault 'daemon-crash' is not in the area's fault_model")

    def test_commit_is_full(self):
        self.fx.campaigns["C-0001"]["commit"] = "abc123"
        self.assertProblem("'commit' must be a full commit id")

    # corpus

    def test_implementation_bug_needs_finding(self):
        del self.fx.corpus[0]["finding"]
        self.assertProblem("an implementation-bug needs 'finding'")

    def test_corpus_class(self):
        self.fx.corpus[0]["class"] = "bug"
        self.assertProblem("'class' must be one of")

    # writing

    def test_add_campaign_numbers_and_validates(self):
        root = self.fx.write()
        src = Path(self.tmp.name) / "new.json"
        rec = {k: v for k, v in DIFFTEST.items() if k not in ("id", "triage")}
        rec["result"] = {"compared": 3, "agree": 3, "disagree": 0, "skipped": 1}
        src.write_text(json.dumps(rec))
        path, errors = inventory.add_campaign(root, None, src)
        self.assertEqual(errors, [])
        self.assertEqual(path.name, "C-0004.json")
        self.assertEqual(json.loads(path.read_text())["id"], "C-0004")

    def test_add_campaign_rejects_invalid(self):
        root = self.fx.write()
        src = Path(self.tmp.name) / "bad.json"
        rec = {k: v for k, v in DIFFTEST.items() if k not in ("id", "triage")}
        src.write_text(json.dumps(rec))
        path, errors = inventory.add_campaign(root, None, src)
        self.assertIsNone(path)
        self.assertTrue(any("record the triage" in e for e in errors), errors)
        self.assertFalse((root / "coverage/campaigns/C-0004.json").exists())

    def test_new_finding_template_is_valid(self):
        root = self.fx.write()
        args = argparse.Namespace(title="t", kind="safety", subsystem="attrd", how="explore",
                                  private_finding=False)
        path = inventory.new_finding(root, None, args)
        self.assertEqual(path.name, "F-0002.md")
        self.assertEqual(inventory.check(root, None).errors, [])


if __name__ == "__main__":
    unittest.main()
