# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/inventory/ on small inventories built in a temporary directory.

Run with the other tests (see AGENTS.md, "Checks"). The Lean declarations are given to the
check (LEAN), except in the test of the repository's own inventory, which lists them with
CheckEnv.lean and so needs `lake build`.
"""

from __future__ import annotations

import argparse
import copy
import io
import json
import subprocess
import tempfile
import unittest
from collections.abc import Callable
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest import mock

from scripts import inventory
from scripts.inventory import checks, cli, markdown, refs
from scripts.inventory.checks import markdown_files
from scripts.inventory.report import bounds_reach
from scripts.inventory.schema import is_id

ROOT = Path(__file__).resolve().parents[2]

SHA = "0123456789abcdef0123456789abcdef01234567"
ADD = {"path": "lib/common/scores.c", "function": "pcmk__add_scores"}
LEAN_NAMES = {"PcmkVerif.Proofs.add_comm": "theorem", "PcmkVerif.Model.add": "def"}

# lines 1-6: the definition of pcmk__add_scores; 7: a declaration only; 8: a comment
SCORES_C = """int
pcmk__add_scores(int a, int b)
{
    int result = a + b;
    return result;
}
int declared_only(void);
/* end */
"""
UPSTREAM_LINES = {"type": "upstream", **ADD, "lines": [1, 6], "excerpt": "int result = a + b;"}

FINDING: dict[str, Any] = {
    "id": "F-0001", "title": "overflow", "status": "confirmed", "kind": "undefined-behaviour",
    "subsystem": "scores", "upstream": [ADD],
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
        {"id": "scores/add", "kind": "difftest", "description": "addition", "upstream": [ADD],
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

# a record of trace/corpus/ (of explore/corpus/ with an explore campaign)
MODEL_BUG: dict[str, Any] = {"class": "model-bug", "note": "the model missed a retransmission",
                             "campaign": "C-0003", "trace": "runs/seed-1.jsonl"}

# not in the fixture by default (the numbering tests expect three campaigns)
TESTBED: dict[str, Any] = {
    "id": "C-0004", "date": "2026-12-05", "kind": "testbed", "area": "cluster",
    "targets": ["cluster/faults"], "commit": SHA, "pacemaker": "2.1.11",
    "params": {"scenario": "s", "faults": ["partition"], "workload": ["attrd_updater"], "runs": 3},
    "result": {"events": 900, "passed": 3, "failed": 0},
}


# not in the fixture by default; the fixture's names of the logs' checks are those of area cib
DESIGN: dict[str, Any] = {
    "area": "cib", "module": "PcmkVerif.Model.Cib.Design",
    "properties": [
        {"id": "cib/kept", "lean": "PcmkVerif.Model.Cib.Design.designKept", "statement": "kept",
         "satisfied": {"theorems": ["PcmkVerif.Proofs.add_comm"]}, "happens": {"gap": "nothing to show"},
         "logs": {"checks": ["kept"]}, "limits": []},
        {"id": "cib/other", "lean": "PcmkVerif.Model.Cib.Design.designOther", "statement": "other",
         "satisfied": {"gap": "not shown"}, "happens": {"theorems": ["PcmkVerif.Proofs.add_comm"]},
         "logs": {"gap": "not logged"}, "limits": ["a limit"]},
    ],
}
DESIGN_NAMES = {"PcmkVerif.Model.Cib.Design.designKept": "def",
                "PcmkVerif.Model.Cib.Design.designOther": "def",
                "PcmkVerif.Model.Cib.Design.Helper": "inductive"}


def finding_text(meta: dict[str, Any], body: str = "## Summary\n\nText.\n") -> str:
    return "```json\n" + json.dumps(meta, indent=2) + "\n```\n\n" + body


class Fixture:
    """A small repository: upstream source, a corpus, documents and an inventory."""

    def __init__(self, base: Path) -> None:
        self.root = base / "repo"
        self.private = base / "private"
        self.findings: dict[str, dict[str, Any]] = {"F-0001": copy.deepcopy(FINDING)}
        self.areas: dict[str, dict[str, Any]] = {"scores": copy.deepcopy(SCORES), "attrd": copy.deepcopy(ATTRD),
                                                 "cluster": copy.deepcopy(CLUSTER)}
        self.campaigns: dict[str, dict[str, Any]] = {c["id"]: copy.deepcopy(c) for c in (DIFFTEST, EXPLORE, TRACE)}
        self.corpus: list[dict[str, Any]] = [
            {"request": {"op": "x"}, "class": "implementation-bug", "finding": "F-0001", "note": "differs"}
        ]
        # path -> record of explore/corpus/ or trace/corpus/
        self.model_corpus: dict[str, Any] = {}
        self.designs: dict[str, Any] = {}
        self.lean = dict(LEAN_NAMES)
        self.faults: dict[str, Any] = json.loads((ROOT / "coverage" / "faults.json").read_text(encoding="utf-8"))
        self.docs: dict[str, str] = {}

    def write(self) -> Path:
        r = self.root
        (r / "upstream/pacemaker/lib/common").mkdir(parents=True, exist_ok=True)
        (r / "upstream/pacemaker/lib/common/scores.c").write_text(SCORES_C)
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
        (r / "coverage/design").mkdir(exist_ok=True)
        for name, data in self.designs.items():
            (r / "coverage/design" / f"{name}.json").write_text(
                data if isinstance(data, str) else json.dumps(data))
        for cid, data in self.campaigns.items():
            (r / "coverage/campaigns" / f"{cid}.json").write_text(json.dumps(data))
        for rel, record in self.model_corpus.items():
            (r / rel).parent.mkdir(parents=True, exist_ok=True)
            (r / rel).write_text(record if isinstance(record, str) else json.dumps(record))
        for rel, text in self.docs.items():
            (r / rel).parent.mkdir(parents=True, exist_ok=True)
            (r / rel).write_text(text)
        return r

    def check(self) -> inventory.Inventory:
        return inventory.check(self.write(), self.private, lambda: self.lean)

    def errors(self) -> list[str]:
        return self.check().errors


# the report of test_the_whole_report, whole
REPORT = ROOT / "tests" / "fixtures" / "inventory" / "report.txt"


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
        text = inventory.report(self.fx.check())
        self.assertIn("F-0001  confirmed", text)
        self.assertRegex(text, r"scores/add\s+difftest\s+failing\s+compared 12/10, disagree 1")
        self.assertRegex(text, r"attrd/explore\s+explore\s+reached")
        self.assertRegex(text, r"attrd/trace\s+trace\s+open\s+runs 2/5")
        self.assertRegex(text, r"partition\s+explored\n")
        self.assertRegex(text, r"hang\s+explored and traced")

    def design(self) -> list[dict[str, Any]]:
        """Add the design record, whose area is one of the fixture, and return its properties."""
        self.fx.areas["cib"] = {"area": "cib", "targets": [
            {"id": "cib/proof", "kind": "proof", "description": "proofs", "upstream": [],
             "goal": {"theorems": ["PcmkVerif.Proofs.add_comm"]}}]}
        self.fx.designs["cib"] = copy.deepcopy(DESIGN)
        self.fx.lean.update(DESIGN_NAMES)
        patch = mock.patch.dict(checks.LOG_CHECKS, {"cib": ("kept",)})
        patch.start()
        self.addCleanup(patch.stop)
        properties: list[dict[str, Any]] = self.fx.designs["cib"]["properties"]
        return properties

    def test_design(self) -> None:
        self.design()
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cib/kept +satisfied 1 theorems +happens - +logs kept\n")
        self.assertRegex(text, r"cib/other +satisfied - +happens 1 theorems +logs -$")

    def test_design_names_what_exists(self) -> None:
        for key, value, needle in (
                ("lean", "PcmkVerif.Model.Cib.Design.designGone", "designGone is no design property"),
                ("satisfied", {"theorems": ["PcmkVerif.Proofs.gone"]}, "satisfied: Lean declaration"),
                ("happens", {"theorems": ["PcmkVerif.Model.add"]}, "is a def, not a theorem"),
                ("logs", {"checks": ["kept", "gone"]}, "no check 'gone' of the logs in area cib"),
                ("logs", {"gap": "forgotten"}, "no property names the check 'kept'"),
                ("id", "attrd/kept", "must start with 'cib/'"),
                ("id", "cib/other", "duplicate property id cib/other"),
                ("lean", "PcmkVerif.Model.Cib.Design.designOther", "duplicate property lean"),
                ("lean", "PcmkVerif.Model.Cib.Design.Helper", "Helper is no design property"),
                ("lean", "PcmkVerif.Proofs.add_comm", "add_comm is no design property")):
            with self.subTest(key=key, value=value):
                self.design()[0][key] = value
                self.assertProblem(needle)

    def test_design_lists_every_property(self) -> None:
        self.design()
        self.fx.lean["PcmkVerif.Model.Cib.Design.designNew"] = "def"
        self.assertEqual([e for e in self.fx.errors() if "designNew" in e],
                         ["coverage/design/cib.json: no record of the design property "
                          "PcmkVerif.Model.Cib.Design.designNew"])

    def test_design_of_a_wrong_module(self) -> None:
        self.design()
        self.fx.designs["cib"]["module"] = "PcmkVerif.Model.Cib.Desing"
        self.assertProblem("designKept is no design property of PcmkVerif.Model.Cib.Desing")

    def test_design_record_is_missing(self) -> None:
        self.design()
        del self.fx.designs["cib"]
        self.assertProblem("coverage/design/cib.json: missing")

    def test_design_without_lean_names(self) -> None:
        self.design()
        errors = inventory.check(self.fx.write(), None, mock.Mock(side_effect=LookupError("no lake"))).errors
        self.assertEqual(errors, ["cannot check the Lean declarations: no lake"])

    def test_design_needs_a_reason_for_what_is_not_shown(self) -> None:
        for way in ("satisfied", "happens", "logs"):
            for value in ({}, {"gap": ""}, {"gap": "x", "theorems": ["PcmkVerif.Proofs.add_comm"]}, None):
                with self.subTest(way=way, value=value):
                    self.design()[0][way] = value
                    self.assertProblem("coverage/design/cib.json: properties[0]" + f".{way}")

    def test_design_of_its_area(self) -> None:
        self.design()
        self.fx.designs["scores"] = self.fx.designs.pop("cib")
        self.assertProblem("'area' must be 'scores', the file name")
        self.fx.designs["gone"] = self.fx.designs.pop("scores")
        (self.fx.root / "coverage/design/scores.json").unlink()
        self.assertProblem("no coverage/gone.json for area 'gone'")
        self.fx.designs["gone"] = "{"
        self.assertProblem("coverage/design/gone.json: not valid JSON")

    def test_explore_not_reached_when_incomplete(self) -> None:
        self.fx.campaigns["C-0002"]["result"]["complete"] = False
        self.assertRegex(inventory.report(self.fx.check()), r"attrd/explore\s+explore\s+open")

    def test_bounds_reach(self) -> None:
        goal = {"nodes": 3, "depth": 10, "faults": {"partition": 1, "hang": 2}}
        self.assertTrue(bounds_reach(goal, goal))
        more = {"nodes": 4, "depth": 11, "faults": {"partition": 2, "hang": 2, "delay": 1}}
        self.assertTrue(bounds_reach(more, goal))
        for have in ({"nodes": 3, "depth": 10},
                     {"nodes": 3, "depth": 10, "faults": {"partition": 1}},
                     {"nodes": 3, "depth": 10, "faults": {"partition": 1, "hang": 1}},
                     {"nodes": 3, "depth": 9, "faults": {"partition": 1, "hang": 2}},
                     {"depth": 10, "faults": {"partition": 1, "hang": 2}}):
            with self.subTest(have=have):
                self.assertFalse(bounds_reach(have, goal))
        self.assertFalse(bounds_reach({"faults": {"hang": 1}}, {"faults": {"partition": 1}}))
        # bounds that are absent count as 0, whatever the order of the goal's keys
        self.assertFalse(bounds_reach({}, {"nodes": 1}))
        self.assertTrue(bounds_reach({}, {"give_ups": 0, "faults": {"hang": 0}}))
        self.assertFalse(bounds_reach({"faults": {"hang": 1}}, {"faults": {"hang": 1}, "nodes": 1}))

    # findings

    def test_finding_id_must_match_file(self) -> None:
        self.fx.findings["F-0001"]["id"] = "F-0002"
        self.assertProblem("'id' must be 'F-0001'")

    def test_finding_id_that_is_not_a_string(self) -> None:
        self.fx.findings["F-0001"]["id"] = ["F-0001"]
        self.assertProblem("id: ['F-0001'] is not of type 'string'")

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
            self.assertProblem("fork_issue: ")

    def test_unknown_upstream_function(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = [{"path": "lib/common/scores.c", "function": "no_such_fn"}]
        self.assertProblem("no definition of no_such_fn")

    def test_a_declaration_is_not_a_definition(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = [{"path": "lib/common/scores.c", "function": "declared_only"}]
        self.assertProblem("no definition of declared_only")

    def test_unknown_upstream_file(self) -> None:
        for path in ("lib/x.c", "../repo/upstream/pacemaker/lib/common/scores.c"):
            with self.subTest(path=path):
                self.fx.findings["F-0001"]["upstream"] = [{"path": path, "function": "f"}]
                self.assertProblem(f"upstream file {path} not found")

    def test_upstream_reference_is_an_object(self) -> None:
        self.fx.findings["F-0001"]["upstream"] = ["lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11"]
        self.assertProblem("upstream[0]: 'lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11' is not of type")

    def test_unknown_lean_name(self) -> None:
        for name in ("PcmkVerif.Proofs.nope", "add_comm"):
            with self.subTest(name=name):
                self.fx.findings["F-0001"]["evidence"][0]["name"] = name
                self.assertProblem(f"Lean declaration {name!r} not found")

    def test_lean_names_that_cannot_be_listed(self) -> None:
        def fail() -> dict[str, str]:
            raise LookupError("no lake")
        errors = inventory.check(self.fx.write(), None, fail).errors
        self.assertEqual(errors, ["cannot check the Lean declarations: no lake"])

    def test_lean_names_come_from_check_env(self) -> None:
        done = subprocess.CompletedProcess(refs.LEAN_NAMES, 0, "theorem A.b\ndef C\n", "")
        with mock.patch("subprocess.run", return_value=done) as run:
            self.assertEqual(refs.lean_names_of(ROOT), {"A.b": "theorem", "C": "def"})
        self.assertEqual(run.call_args.kwargs["cwd"], ROOT)
        bare = subprocess.CompletedProcess(refs.LEAN_NAMES, 0, "theorem A.b\nC\n", "")
        with mock.patch("subprocess.run", return_value=bare), \
                self.assertRaisesRegex(LookupError, "printed 'C', not `<kind> <name>`"):
            refs.lean_names_of(ROOT)
        failed = subprocess.CompletedProcess(refs.LEAN_NAMES, 1, "", "unknown module")
        with mock.patch("subprocess.run", return_value=failed), \
                self.assertRaisesRegex(LookupError, "unknown module"):
            refs.lean_names_of(ROOT)
        with mock.patch("subprocess.run", side_effect=FileNotFoundError("lake")), \
                self.assertRaisesRegex(LookupError, "cannot run lake"):
            refs.lean_names_of(ROOT)

    def test_unknown_corpus_line(self) -> None:
        self.fx.findings["F-0001"]["evidence"][2]["line"] = 2
        self.assertProblem("no such corpus line")

    def test_unknown_campaign_evidence(self) -> None:
        self.fx.findings["F-0001"]["evidence"][1]["id"] = "C-0009"
        self.assertProblem("no such campaign")

    def test_doc_evidence(self) -> None:
        self.fx.findings["F-0001"]["evidence"].append({"type": "doc", "path": "coverage/faults.json"})
        self.assertEqual(self.fx.errors(), [])
        self.fx.findings["F-0001"]["evidence"][-1]["path"] = "docs/none.md"
        self.assertProblem("no such file in the repository")

    def test_bad_status(self) -> None:
        self.fx.findings["F-0001"]["status"] = "maybe"
        self.assertProblem("status: 'maybe' is not one of")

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

    def test_reproduced_model_needs_the_model(self) -> None:
        self.fx.findings["F-0001"].update(status="reproduced-model", evidence=[])
        self.assertProblem("status reproduced-model needs")
        self.fx.findings["F-0001"]["evidence"] = [{"type": "lean", "name": "PcmkVerif.Proofs.add_comm"}]
        self.assertEqual(self.fx.errors(), [])

    def test_reproduced_impl_needs_pacemaker(self) -> None:
        self.fx.findings["F-0001"].update(status="reproduced-impl",
                                          evidence=[{"type": "lean", "name": "PcmkVerif.Proofs.add_comm"}])
        self.assertProblem("status reproduced-impl needs")

    def test_undefined_behaviour_confirmed_by_upstream_lines(self) -> None:
        self.fx.findings["F-0001"]["evidence"] = [copy.deepcopy(UPSTREAM_LINES)]
        self.assertEqual(self.fx.errors(), [])
        self.fx.findings["F-0001"]["kind"] = "safety"
        self.assertProblem("status confirmed needs a reproduction")

    def test_upstream_lines(self) -> None:
        cases: list[tuple[dict[str, Any], str | None]] = [
            ({"lines": [4, 4]}, None),
            ({"lines": [5, 8], "excerpt": "return result;"}, None),
            ({"lines": [7, 8], "excerpt": "/* end */"}, "are outside the definition of pcmk__add_scores"),
            ({"lines": [5, 6]}, "the excerpt is not in lines [5, 6]"),
            ({"lines": [5, 9]}, "are not lines of the file (it has 8)"),
            ({"lines": [6, 5]}, "are not lines of the file"),
            ({"excerpt": "int result\nreturn"}, "excerpt: 'int result\\nreturn' is not a 'one-line'"),
            ({"function": "declared_only"}, "no definition of declared_only"),
        ]
        for change, problem in cases:
            with self.subTest(change=change):
                self.fx.findings["F-0001"]["evidence"] = [{**UPSTREAM_LINES, **change}]
                if problem is None:
                    self.assertEqual(self.fx.errors(), [])
                else:
                    self.assertProblem(problem)

    def test_fixed_upstream_needs_upstream_main(self) -> None:
        self.fx.findings["F-0001"]["status"] = "fixed-upstream"
        self.assertProblem("needs upstream_main.result 'fixed'")
        self.fx.findings["F-0001"]["upstream_main"]["result"] = "fixed"
        self.assertEqual(self.fx.errors(), [])

    def test_duplicate_needs_target(self) -> None:
        self.fx.findings["F-0001"]["status"] = "duplicate"
        self.assertProblem("a duplicate needs 'duplicate_of'")
        self.fx.findings["F-0001"]["duplicate_of"] = "F-0001"
        self.assertProblem("a duplicate needs 'duplicate_of'")

    def test_duplicate_of_only_for_duplicates(self) -> None:
        self.fx.findings["F-0002"] = dict(copy.deepcopy(FINDING), id="F-0002", status="duplicate",
                                          duplicate_of="F-0001")
        self.assertEqual(self.fx.errors(), [])
        self.fx.findings["F-0001"]["duplicate_of"] = "F-0002"
        self.assertProblem("'duplicate_of' is only for status duplicate")

    def test_summary_required(self) -> None:
        for body in ("## Evidence\n\nx\n", "## Summary\n\n## Evidence\n\nx\n", "## Summary\n\n<!-- todo -->\n",
                     "## Summary\n\n<span></span>\n",
                     "```\n## Summary\n\nText.\n```\n", "# Summary\n\nText.\n"):
            with self.subTest(body=body):
                self.fx.write()
                (self.fx.root / "findings/F-0001.md").write_text(finding_text(FINDING, body))
                errors = inventory.check(self.fx.root, None, lambda: LEAN_NAMES).errors
                self.assertTrue(any("'## Summary'" in e for e in errors), errors)

    def test_metadata_block_required(self) -> None:
        for text, problem in (("# F-0001\n", "must start with a ```json"),
                              ("```json\n{}\n", "is not closed"),
                              ("```json\n{\n```\n", "metadata is not valid JSON"),
                              ("```json\n[]\n```\n", "metadata must be a JSON object")):
            with self.subTest(text=text):
                self.fx.write()
                (self.fx.root / "findings/F-0001.md").write_text(text)
                errors = inventory.check(self.fx.root, None, lambda: LEAN_NAMES).errors
                self.assertTrue(any(problem in e for e in errors), errors)

    # malformed input is reported, never raised

    def test_unhashable_values_are_reported(self) -> None:
        cases: list[Callable[[Fixture], object]] = [
            lambda fx: fx.findings["F-0001"].update(status="duplicate", duplicate_of=[1]),
            lambda fx: fx.findings["F-0001"]["evidence"].append({"type": "lean", "name": [1]}),
            lambda fx: fx.findings["F-0001"]["evidence"].append({"type": "campaign", "id": {}}),
            lambda fx: fx.findings["F-0001"]["evidence"].append({"type": ["lean"]}),
            lambda fx: fx.findings["F-0001"].update(id={}),
            lambda fx: fx.campaigns["C-0001"].update(area=[]),
            lambda fx: fx.campaigns["C-0001"].update(targets=[["x"]]),
            lambda fx: fx.campaigns["C-0001"].update(kind={}),
            lambda fx: fx.campaigns["C-0003"]["params"].update(faults=[["hang"]]),
            lambda fx: fx.campaigns["C-0001"].update(triage=[{"finding": []}]),
            lambda fx: fx.corpus[0].update(finding=[]),
            lambda fx: fx.corpus.append([]),  # type: ignore[arg-type]
            lambda fx: fx.corpus[0].update(request=[]),
            lambda fx: fx.model_corpus.update({"trace/corpus/a.json": []}),
            lambda fx: fx.model_corpus.update({"trace/corpus/a.json": {"class": "model-bug", "note": "n",
                                                                       "campaign": []}}),
            lambda fx: fx.areas["scores"]["targets"][1]["goal"].update(theorems=[[1]]),
            lambda fx: fx.areas["scores"]["targets"][0].update(kind=[]),
            lambda fx: fx.faults.update(out_of_scope=5),
            lambda fx: fx.faults.update(faults=[{"id": [], "description": "", "model": "", "inject": ""}]),
            lambda fx: fx.campaigns["C-0003"]["params"].update(runs="2"),
            lambda fx: fx.docs.update({"a.md": '<!-- inv {"C-0001": {"params": [1]}} -->\n'}),
        ]
        for i, change in enumerate(cases):
            with self.subTest(case=i), tempfile.TemporaryDirectory() as d:
                fx = Fixture(Path(d))
                change(fx)
                self.assertTrue(fx.errors())

    def test_unreadable_files_are_reported(self) -> None:
        root = self.fx.write()
        (root / "findings/F-0002.md").write_bytes(b"\xff\xfe")
        (root / "findings/notes.md").write_text("x")
        (root / "coverage/campaigns/C-0009.json").mkdir()
        (root / "coverage/campaigns/C-0010.json").write_text("{")
        errors = inventory.check(root, None, lambda: LEAN_NAMES).errors
        for needle in ("F-0002.md: not valid UTF-8", "notes.md: a file here must be named F-NNNN.md",
                       "C-0009.json: a file here must be named C-NNNN.json", "C-0010.json: not valid JSON"):
            self.assertTrue(any(needle in e for e in errors), (needle, errors))

    def test_floats_are_not_counts(self) -> None:
        self.fx.findings["F-0001"]["evidence"].append({**UPSTREAM_LINES, "lines": [1.0, 6.0]})
        self.fx.findings["F-0001"]["evidence"][2]["line"] = 1.0
        self.fx.campaigns["C-0001"]["params"]["count"] = 5.0
        errors = self.fx.errors()
        for needle in ("evidence[3].lines[0]: 1.0 is not of type 'integer'",
                       "evidence[2].line: 1.0 is not of type 'integer'",
                       "params.count: 5.0 is not of type 'integer'"):
            self.assertTrue(any(needle in e for e in errors), (needle, errors))

    def test_records_that_are_null(self) -> None:
        self.fx.faults = None  # type: ignore[assignment]
        self.fx.campaigns["C-0003"] = None  # type: ignore[assignment]
        errors = self.fx.errors()
        self.assertIn("coverage/faults.json: (record): None is not of type 'object'", errors)
        self.assertIn("coverage/campaigns/C-0003.json: (record): None is not of type 'object'", errors)

    def test_records_that_are_not_objects(self) -> None:
        self.fx.campaigns["C-0003"] = []  # type: ignore[assignment]
        self.fx.areas["attrd"] = "attrd"  # type: ignore[assignment]
        errors = self.fx.errors()
        self.assertIn("coverage/campaigns/C-0003.json: (record): [] is not of type 'object'", errors)
        self.assertIn("coverage/attrd.json: (record): 'attrd' is not of type 'object'", errors)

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

    def test_public_duplicate_of_a_private_finding(self) -> None:
        self.private_finding()
        self.fx.findings["F-0003"] = dict(copy.deepcopy(FINDING), id="F-0003", status="duplicate",
                                          duplicate_of="F-0002")
        self.assertProblem("'duplicate_of' names F-0002, which is private")

    # areas and faults

    def test_faults_file_needs_its_keys(self) -> None:
        self.fx.faults = {}
        self.assertProblem("'faults' is a required property")
        self.fx.faults = {"faults": [{"id": "hang", "description": "", "model": "", "inject": ""},
                                     {"id": "partition", "description": "", "model": "", "inject": ""}],
                          "out_of_scope": "abc"}
        self.assertProblem("out_of_scope: 'abc' is not of type 'array'")

    def test_faults_file_missing(self) -> None:
        root = self.fx.write()
        (root / "coverage/faults.json").unlink()
        errors = inventory.check(root, None, lambda: LEAN_NAMES).errors
        self.assertIn("coverage/faults.json: missing", errors)

    def test_duplicate_fault_id(self) -> None:
        self.fx.faults["faults"].append(dict(self.fx.faults["faults"][0]))
        self.assertProblem(f"duplicate fault id {self.fx.faults['faults'][0]['id']}")

    def test_unknown_fault_in_fault_model(self) -> None:
        self.fx.areas["attrd"]["fault_model"].append("meteor")
        self.assertProblem("fault 'meteor' is not defined")

    def test_goal_fault_outside_fault_model(self) -> None:
        self.fx.areas["attrd"]["targets"][0]["goal"]["faults"]["crash-reboot"] = 1
        self.assertProblem("fault 'crash-reboot' is not in the area's fault_model")

    def test_area_name(self) -> None:
        self.fx.areas["attrd"]["area"] = "other"
        self.assertProblem("'area' must be 'attrd', the file name")

    def test_target_id_prefix_and_uniqueness(self) -> None:
        self.fx.areas["scores"]["targets"][0]["id"] = "add"
        self.assertProblem("must start with 'scores/'")
        self.fx.areas["scores"]["targets"][0]["id"] = "scores/proof"
        self.assertProblem("duplicate target id scores/proof")

    def test_proof_goal_names_theorems(self) -> None:
        self.fx.areas["scores"]["targets"][1]["goal"]["theorems"] = ["PcmkVerif.Proofs.missing"]
        self.assertProblem("Lean declaration 'PcmkVerif.Proofs.missing' not found")
        self.fx.areas["scores"]["targets"][1]["goal"]["theorems"] = ["PcmkVerif.Model.add"]
        self.assertProblem("target scores/proof: Lean declaration 'PcmkVerif.Model.add' is a def, not a theorem")

    def test_evidence_may_name_any_declaration(self) -> None:
        self.fx.findings["F-0001"]["evidence"][0]["name"] = "PcmkVerif.Model.add"
        self.assertEqual(self.fx.errors(), [])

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
        inv = self.fx.check()
        self.assertEqual(inv.errors, [])
        text = inventory.report(inv)
        self.assertRegex(text, r"scores/add\s+difftest\s+failing\s+compared 4/10, disagree 1")
        self.assertRegex(text, r"scores/parse\s+difftest\s+reached\s+compared 8/5, disagree 0")

    def test_by_target_must_add_up(self) -> None:
        by_target = self.fx.campaigns["C-0001"]["result"]["by_target"] = {
            "scores/add": {"compared": 2, "agree": 1, "disagree": 1, "skipped": 0}}
        self.assertProblem("the compared counts do not add up")
        by_target["scores/add"]["agree"] = 0
        self.assertProblem("result.by_target.scores/add: compared must equal agree + disagree")
        self.fx.campaigns["C-0001"]["result"]["by_target"] = {"scores/other": by_target["scores/add"]}
        self.assertProblem("must have exactly the campaign's targets as keys")
        self.fx.campaigns["C-0001"]["result"]["by_target"] = {"scores/add": dict(by_target["scores/add"], x=1)}
        self.assertProblem("by_target.scores/add: Unevaluated properties are not allowed")

    def test_failures_need_triage(self) -> None:
        del self.fx.campaigns["C-0001"]["triage"]
        self.assertProblem("result.disagree is 1: record the triage")

    def test_triage_must_exist(self) -> None:
        self.fx.campaigns["C-0001"]["triage"] = [{"finding": "F-0042"}]
        self.assertProblem("triage names F-0042, which is not a finding")

    def test_counts_must_add_up(self) -> None:
        self.fx.campaigns["C-0001"]["result"]["agree"] = 3
        self.assertProblem("compared must equal agree + disagree")

    def test_campaign_id_must_match_file(self) -> None:
        self.fx.campaigns["C-0001"]["id"] = "C-0007"
        self.assertProblem("'id' must be 'C-0001', the file name")

    def test_campaign_area(self) -> None:
        self.fx.campaigns["C-0001"]["area"] = "nowhere"
        self.assertProblem("no coverage/nowhere.json for area 'nowhere'")

    def test_campaign_of_an_invalid_area_is_not_checked_further(self) -> None:
        self.fx.areas["scores"]["out_of_scope"] = 5
        errors = self.fx.errors()
        self.assertEqual(errors, ["coverage/scores.json: out_of_scope: 5 is not of type 'array'"])

    def test_campaign_target_kind(self) -> None:
        self.fx.campaigns["C-0001"]["targets"] = ["scores/proof"]
        self.assertProblem("is a proof target, not difftest")

    def test_campaign_target_area(self) -> None:
        self.fx.campaigns["C-0001"]["targets"] = ["attrd/trace"]
        self.assertProblem("is not a target of area scores")

    def test_campaign_required_keys(self) -> None:
        del self.fx.campaigns["C-0002"]["result"]["states"]
        self.assertProblem("result: 'states' is a required property")

    def test_trace_fault_outside_fault_model(self) -> None:
        self.fx.campaigns["C-0003"]["params"]["faults"] = ["delay"]
        self.assertProblem("fault 'delay' is not in the area's fault_model")

    def test_explore_fault_outside_fault_model(self) -> None:
        self.fx.campaigns["C-0002"]["params"]["bounds"]["faults"]["daemon-crash"] = 1
        self.assertProblem("params.bounds: fault 'daemon-crash' is not in the area's fault_model")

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
        for needle in ("params.seed: 'x' is not of type 'integer'", "params.count: -1 is less than the minimum of 1",
                       "params.properties: [] should be non-empty",
                       "accepted + result.rejected must equal params.runs"):
            self.assertTrue(any(needle in e for e in errors), (needle, errors))

    def test_report_counts_a_repeated_run_once(self) -> None:
        self.fx.campaigns["C-0004"] = dict(copy.deepcopy(DIFFTEST), id="C-0004")
        self.assertRegex(inventory.report(self.fx.check()), r"scores/add\s+difftest\s+failing\s+compared 12/10")

    def test_violations_do_not_count_as_explored(self) -> None:
        self.fx.campaigns["C-0002"]["result"]["violations"] = 3
        self.fx.campaigns["C-0002"]["triage"] = [{"finding": "F-0001"}]
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"attrd/explore\s+explore\s+failing")
        self.assertRegex(text, r"partition\s+none")
        self.assertRegex(text, r"hang\s+traced")

    def test_testbed_campaign(self) -> None:
        self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cluster/faults\s+testbed\s+reached\s+runs 3/3, failed 0")
        self.assertRegex(text, r"partition\s+checked\n")
        self.assertRegex(text, r"hang\s+none\n")

    def test_testbed_failures_are_not_tested(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "passed": 2, "failed": 1}
        c["triage"] = [{"finding": "F-0001"}]
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cluster/faults\s+testbed\s+failing\s+runs 3/3, failed 1")
        self.assertRegex(text, r"partition\s+none\n")

    def test_testbed_failures_triaged_to_the_corpus_only_do_not_fail_the_target(self) -> None:
        root = self.fx.write()
        (root / "testbed/corpus").mkdir(parents=True)
        (root / "testbed/corpus/r1.json").write_text("{}\n")
        old = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        old["result"] = {"events": 900, "passed": 1, "failed": 2}
        old["triage"] = [{"corpus": "testbed/corpus/r1.json"}]
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cluster/faults\s+testbed\s+reached\s+runs 3/3, failed 2 "
                               r"\(2 triaged to the corpus only\); campaigns: C-0004\n")
        self.assertRegex(text, r"partition\s+none\n")  # a fault still needs a failure-free campaign
        old["params"]["runs"], old["result"]["passed"] = 2, 0
        self.assertRegex(inventory.report(self.fx.check()), r"cluster/faults\s+testbed\s+open\s+runs 2/3")
        new = self.fx.campaigns["C-0005"] = dict(copy.deepcopy(TESTBED), id="C-0005")
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cluster/faults\s+testbed\s+reached\s+runs 5/3, failed 2 \(2 triaged")
        self.assertRegex(text, r"partition\s+checked\n")
        # a finding among the triage makes the whole campaign count
        old["triage"].append({"finding": "F-0001"})
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cluster/faults\s+testbed\s+failing\s+runs 5/3, failed 2; campaigns")
        # without failures, a corpus-only triage changes nothing: reached, and the fault checked
        new["triage"] = [{"corpus": "testbed/corpus/r1.json"}]
        old["triage"] = [{"corpus": "testbed/corpus/r1.json"}]
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"cluster/faults\s+testbed\s+reached\s+runs 5/3, failed 2 \(2 triaged")
        self.assertRegex(text, r"partition\s+checked\n")
        # beside a corpus-only campaign, the failures of one triaged to a finding still count
        self.fx.campaigns["C-0006"] = dict(copy.deepcopy(old), id="C-0006", triage=[{"finding": "F-0001"}])
        self.assertRegex(inventory.report(self.fx.check()),
                         r"cluster/faults\s+testbed\s+failing\s+runs 7/3, failed 4 \(2 triaged")

    def test_corpus_only_triage_does_not_count_for_a_difftest(self) -> None:
        self.fx.campaigns["C-0001"]["triage"] = [{"corpus": "difftest/corpus/scores/a.jsonl"}]
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"scores/add\s+difftest\s+failing")
        self.assertNotIn("corpus only", text)

    def test_trace_failures_triaged_to_the_corpus_only_do_not_fail_the_target(self) -> None:
        self.fx.model_corpus["trace/corpus/r1.json"] = MODEL_BUG
        c = self.fx.campaigns["C-0003"]
        c["params"]["runs"] = 5
        c["result"].update(accepted=4, rejected=1)
        c["triage"] = [{"corpus": "trace/corpus/r1.json"}]
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"attrd/trace\s+trace\s+reached\s+runs 5/5, rejected 1 \(1 triaged to the corpus only\)")
        self.assertRegex(text, r"hang\s+none\n")  # a fault still needs a failure-free campaign
        c["triage"].append({"finding": "F-0001"})
        self.assertRegex(inventory.report(self.fx.check()), r"attrd/trace\s+trace\s+failing\s+runs 5/5, rejected 1;")

    def test_transitions_of_accepted_runs(self) -> None:
        """The report sums them over the campaigns of a model that record them, and names the kinds
        that no run took."""
        self.assertNotIn("transitions of", inventory.report(self.fx.check()))
        c = self.fx.campaigns["C-0003"]
        c["params"]["model"] = "attrd"
        taken = {"deliver": {"runs": 2, "steps": 7}, "resume": {"runs": 0, "steps": 0},
                 "crash": {"runs": 0, "steps": 0}}
        c["result"]["transitions"] = taken
        self.assertEqual(self.fx.errors(), [])
        self.assertIn("  transitions of the model attrd taken by accepted runs: 1/3, never crash, resume; "
                      "campaigns: C-0003\n", inventory.report(self.fx.check()))
        other = copy.deepcopy(c)
        other["id"] = "C-0005"
        self.fx.campaigns["C-0005"] = other
        other["result"]["transitions"] = {**taken, "crash": {"runs": 1, "steps": 1},
                                          "resume": {"runs": 1, "steps": 2}}
        self.assertIn("accepted runs: 3/3, never none; campaigns: C-0003, C-0005\n",
                      inventory.report(self.fx.check()))
        # another model of the area has a line of its own, and another area's campaigns are its own
        self.fx.areas["fence"] = {"area": "fence", "fault_model": ["hang"], "targets": [
            {**ATTRD["targets"][1], "id": "fence/trace"}]}
        for cid, area, model in (("C-0006", "attrd", "other"), ("C-0007", "fence", "cib")):
            self.fx.campaigns[cid] = {**copy.deepcopy(c), "id": cid, "area": area, "targets": [f"{area}/trace"]}
            self.fx.campaigns[cid]["params"]["model"] = model
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertEqual(text.count("transitions of the model"), 3)
        areas = {part.split("\n")[0]: part for part in text.split("\nArea ")}
        self.assertIn("model attrd taken by accepted runs: 3/3, never none; campaigns: C-0003, C-0005\n"
                      "  transitions of the model other taken by accepted runs: 1/3, never crash, resume; "
                      "campaigns: C-0006\n", areas["attrd"])
        self.assertIn("model cib taken by accepted runs: 1/3, never crash, resume; campaigns: C-0007\n",
                      areas["fence"])
        for bad, needle in [
            ({"crash": {"runs": 3, "steps": 3}}, "result.transitions.crash: more runs than were accepted"),
            ({"crash": {"runs": 2, "steps": 1}}, "result.transitions.crash: 1 steps do not go with 2 runs"),
            ({"crash": {"runs": 0, "steps": 1}}, "result.transitions.crash: 1 steps do not go with 0 runs"),
            ({"crash": {"runs": 1}}, "'steps' is a required property"),
            ({}, "should be non-empty"),
        ]:
            with self.subTest(needle=needle):
                c["result"]["transitions"] = bad
                self.assertProblem(needle)
        c["result"]["transitions"] = taken
        del c["params"]["model"]
        self.assertProblem("params.model must name the model")

    def test_properties_of_accepted_runs(self) -> None:
        """The report says to how many runs each applied, and names the campaigns with a violation,
        which is no failure."""
        self.assertNotIn("property agreement", inventory.report(self.fx.check()))
        c = self.fx.campaigns["C-0003"]
        c["params"].update(model="attrd", seeds=[4, 5])
        held = {"agreement": {"runs": 2, "checked": 7, "violated": []}}
        c["result"]["properties"] = held
        self.assertEqual(self.fx.errors(), [])
        line = "  property agreement of the model attrd on the runs found for accepted traces: applied to "
        self.assertIn(f"{line}2 in 1 campaigns, candidates for a violation: none\n", inventory.report(self.fx.check()))
        other = copy.deepcopy(c)
        other["id"] = "C-0005"
        other["result"]["properties"]["agreement"]["violated"] = [5]
        self.fx.campaigns["C-0005"] = other
        self.assertEqual(self.fx.errors(), [])
        self.assertIn(f"{line}4 in 2 campaigns, candidates for a violation: C-0005 (1)\n",
                      inventory.report(self.fx.check()))
        for bad, needle in [
            ({"runs": 3, "checked": 3, "violated": []}, "result.properties.agreement: more runs than were accepted"),
            ({"runs": 2, "checked": 2, "violated": [4, 5, 6]}, "agreement: more runs than were accepted"),
            ({"runs": 2, "checked": 1, "violated": []}, "checked 1 times does not go with 2 runs"),
            ({"runs": 0, "checked": 1, "violated": []}, "checked 1 times does not go with 0 runs"),
            ({"runs": 2, "checked": 2, "violated": [6]}, "seeds [6] are not in params.seeds"),
            ({"runs": 2, "checked": 2}, "'violated' is a required property"),
        ]:
            with self.subTest(needle=needle):
                c["result"]["properties"] = {"agreement": bad}
                self.assertProblem(needle)
        c["result"]["properties"] = held
        del c["params"]["model"]
        self.assertProblem("params.model must name the model")

    def test_trace_runs_without_a_verdict(self) -> None:
        """They are recorded, but count neither for the goal nor as failures, and a fault is not
        traced through their campaign."""
        c = self.fx.campaigns["C-0003"]
        c["params"].update(runs=7, seeds=[1, 2, 3, 4, 5, 6, 7])
        c["result"].update(accepted=4, no_verdict=[
            {"seed": 3, "result": "inconclusive", "reason": "10/20 observations, 5 configurations"},
            {"seed": 5, "result": "unsupported", "reason": "no nodes"},
            {"seed": 6, "result": "unsupported", "reason": "no nodes"}])
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"attrd/trace\s+trace\s+open\s+runs 4/5, rejected 0, no verdict 3;")
        self.assertRegex(text, r"hang\s+explored\n")
        c["params"]["runs"] = 4
        del c["result"]["no_verdict"]
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"runs 4/5, rejected 0;")
        self.assertRegex(text, r"hang\s+explored and traced\n")

    def test_trace_runs_without_a_verdict_are_runs_of_the_campaign(self) -> None:
        c = self.fx.campaigns["C-0003"]
        run = {"seed": 3, "result": "unsupported", "reason": "no nodes"}
        good = {"accepted": 1, "rejected": 0, "events": 50, "no_verdict": [run]}
        c["params"]["seeds"] = [2, 3]
        for result, needle in [
            (good, None),
            ({**good, "accepted": 2}, "the runs of result.no_verdict must equal params.runs"),
            ({**good, "accepted": 0, "no_verdict": [run, {**run, "seed": 2}]}, "no run has a verdict"),
            ({**good, "accepted": 0, "no_verdict": [run, run]}, "names a seed twice"),
            ({**good, "no_verdict": [{**run, "seed": 4}]}, "result.no_verdict: seed 4 is not in params.seeds"),
            ({**good, "no_verdict": [{**run, "result": "rejected"}]}, "'rejected' is not one of"),
            ({**good, "accepted": 2, "no_verdict": []}, "[] should be non-empty"),
            ({**good, "no_verdict": [{"seed": 3, "result": "unsupported"}]}, "'reason' is a required property"),
        ]:
            with self.subTest(needle=needle):
                c["result"] = result
                if needle is None:
                    self.assertEqual(self.fx.errors(), [])
                else:
                    self.assertProblem(needle)
        c["result"] = good
        for seeds in (None, [3], [3, 3], [1, 2, 3]):
            with self.subTest(seeds=seeds):
                c["params"]["seeds"] = seeds
                self.assertProblem("params.seeds must give every run a seed of its own")
        del c["params"]["seeds"]
        self.assertProblem("params.seeds must give every run a seed of its own")

    def test_explore_violations_triaged_to_the_corpus_only_do_not_fail_the_target(self) -> None:
        self.fx.model_corpus["explore/corpus/x.json"] = dict(MODEL_BUG, campaign="C-0002")
        c = self.fx.campaigns["C-0002"]
        c["result"]["violations"] = 2
        c["triage"] = [{"corpus": "explore/corpus/x.json"}]
        self.assertEqual(self.fx.errors(), [])
        text = inventory.report(self.fx.check())
        self.assertRegex(text, r"attrd/explore\s+explore\s+reached\s+goal .*, "
                               r"violations 2 \(2 triaged to the corpus only\)")
        self.assertRegex(text, r"partition\s+none\n")
        c["triage"].append({"finding": "F-0001"})
        self.assertRegex(inventory.report(self.fx.check()), r"attrd/explore\s+explore\s+failing")

    def test_model_corpus_directories(self) -> None:
        self.fx.model_corpus["trace/corpus/r1.json"] = MODEL_BUG
        c = self.fx.campaigns["C-0003"]
        c["result"].update(accepted=1, rejected=1)
        c["triage"] = [{"corpus": "trace/corpus/r1.json"}]
        self.assertEqual(self.fx.errors(), [])
        c["triage"] = [{"corpus": "difftest/corpus/scores/a.jsonl"}]
        self.assertProblem("no such file under trace/corpus/")
        self.fx.campaigns["C-0002"]["result"]["violations"] = 1
        self.fx.campaigns["C-0002"]["triage"] = [{"corpus": "trace/corpus/r1.json"}]
        self.assertProblem("no such file under explore/corpus/")

    def test_model_corpus_triage_names_records_of_the_campaign(self) -> None:
        self.fx.model_corpus["trace/corpus/r1.json"] = MODEL_BUG
        self.fx.model_corpus["trace/corpus/README.md"] = "notes"
        self.fx.model_corpus["trace/corpus/bad.json"] = "{"
        c = self.fx.campaigns["C-0005"] = dict(copy.deepcopy(TRACE), id="C-0005")
        c["result"].update(accepted=1, rejected=1)
        for rel in ("trace/corpus/r1.json", "trace/corpus/README.md", "trace/corpus/bad.json"):
            with self.subTest(rel=rel):
                c["triage"] = [{"corpus": rel}]
                self.assertProblem(f"triage entry {{\"corpus\": \"{rel}\"}}: not a record that names C-0005")

    def test_testbed_counts_must_add_up(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"]["passed"] = 2
        self.assertProblem("result.passed + result.failed must equal params.runs")

    def test_testbed_errors_are_among_the_failed_runs(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "passed": 2, "failed": 1, "errors": 1}
        c["triage"] = [{"finding": "F-0001"}]
        self.assertEqual(self.fx.errors(), [])
        c["result"]["errors"] = 2
        self.assertProblem("result.errors (runs that could not be carried out) must be among result.failed")
        c["result"]["errors"] = -1
        self.assertProblem("result.errors: -1 is less than the minimum of 0")

    def test_testbed_result_keys(self) -> None:
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "accepted": 3, "rejected": 0}
        self.assertProblem("result: 'passed' is a required property")

    def test_testbed_goal(self) -> None:
        self.fx.areas["cluster"]["targets"][0]["goal"] = {"compared": 3}
        self.assertProblem("targets[0].goal: 'runs' is a required property")

    def test_testbed_triage_corpus_directory(self) -> None:
        root = self.fx.write()
        (root / "testbed/corpus").mkdir(parents=True)
        (root / "testbed/corpus/r1.json").write_text("{}\n")
        c = self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        c["result"] = {"events": 900, "passed": 2, "failed": 1}
        c["triage"] = [{"corpus": "testbed/corpus/r1.json"}]
        self.assertEqual(self.fx.errors(), [])
        c["triage"] = [{"corpus": "difftest/corpus/scores/a.jsonl"}]
        self.assertProblem("no such file under testbed/corpus/")

    def test_commit_is_full(self) -> None:
        self.fx.campaigns["C-0001"]["commit"] = "abc123"
        self.assertProblem("commit: 'abc123' is not a 'git-sha'")

    def test_commit_in_history(self) -> None:
        root = self.fx.write()
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        subprocess.run([*git, "init", "-q"], cwd=root, check=True)
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "x"], cwd=root, check=True)
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True,
                              check=True).stdout.strip()
        commits = refs.Commits(root)
        self.assertTrue(commits.usable)
        self.assertIsNone(commits.error(head))
        self.assertIn("is not in the repository", commits.error(SHA) or "")
        subprocess.run([*git, "checkout", "-q", "--orphan", "other"], cwd=root, check=True)
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "y"], cwd=root, check=True)
        self.assertIn("is not in the history of HEAD", commits.error(head) or "")

    def test_default_private_dir(self) -> None:
        base = Path(self.tmp.name).resolve()
        self.assertIsNone(inventory.default_private_dir(base))  # not a repository
        self.assertIsNone(inventory.default_private_dir(base / "missing"))
        root = self.fx.write().resolve()
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        subprocess.run([*git, "init", "-q"], cwd=root, check=True)
        private = root / ".git" / "pcmk-private-findings"
        self.assertEqual(inventory.default_private_dir(root), private)
        # the worktrees of a repository share its private findings
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "x"], cwd=root, check=True)
        subprocess.run([*git, "worktree", "add", "-q", str(base / "other")], cwd=root, check=True,
                       capture_output=True)
        self.assertEqual(inventory.default_private_dir(base / "other"), private)

    # corpus

    def test_implementation_bug_needs_finding(self) -> None:
        del self.fx.corpus[0]["finding"]
        self.assertProblem("line 1: (record): 'finding' is a required property")
        self.fx.corpus[0]["finding"] = "F-0042"
        self.assertProblem("line 1: names F-0042, which is not a finding")

    def test_corpus_class(self) -> None:
        self.fx.corpus[0]["class"] = "bug"
        self.assertProblem("line 1: class: 'bug' is not one of")

    def test_corpus_line_needs_a_request_and_a_note(self) -> None:
        del self.fx.corpus[0]["request"]
        self.assertProblem("line 1: (record): 'request' is a required property")
        self.fx.corpus[0]["request"] = {"input": 1}
        self.assertProblem("line 1: request: 'op' is a required property")
        self.fx.corpus[0]["request"] = {"op": "x"}
        del self.fx.corpus[0]["note"]
        self.assertProblem("line 1: (record): 'note' is a required property")

    def test_model_corpus_record(self) -> None:
        self.fx.model_corpus["trace/corpus/README.md"] = "{"  # only the records (*.json) are read
        self.fx.model_corpus["trace/corpus/sub/r1.json"] = MODEL_BUG
        self.fx.model_corpus["explore/corpus/x.json"] = dict(MODEL_BUG, campaign="C-0002")
        self.assertEqual(self.fx.errors(), [])
        self.fx.model_corpus["trace/corpus/sub/r1.json"] = dict(MODEL_BUG, campaign="C-0002")
        self.assertProblem("r1.json: names C-0002, which is not a trace campaign")
        self.fx.model_corpus["trace/corpus/sub/r1.json"] = dict(MODEL_BUG, campaign="C-0042")
        self.assertProblem("r1.json: names C-0042, which is not a campaign")
        self.fx.model_corpus["trace/corpus/sub/r1.json"] = dict(MODEL_BUG, **{"class": "implementation-bug"})
        self.assertProblem("r1.json: class: 'model-bug' was expected")
        self.fx.model_corpus["trace/corpus/sub/r1.json"] = {"class": "model-bug", "campaign": "C-0003"}
        self.assertProblem("r1.json: (record): 'note' is a required property")
        self.fx.model_corpus["trace/corpus/sub/r1.json"] = "{"
        self.assertProblem("r1.json: not valid JSON")

    def test_corpus_lines_that_are_not_json(self) -> None:
        root = self.fx.write()
        with (root / "difftest/corpus/scores/a.jsonl").open("a") as f:
            f.write("\n{\n")
        errors = inventory.check(root, None, lambda: LEAN_NAMES).errors
        self.assertTrue(any("a.jsonl: line 3: not valid JSON" in e for e in errors), errors)

    # documents

    def test_markers(self) -> None:
        ok = ('394 compared <!-- inv {"C-0001": {"result.compared": 12, "params.seed": 0}} -->\n\n'
              '<!-- inv {"C-0003": {"params.faults": ["hang"]}} -->\n\n'
              '```\n<!-- inv {"C-0001": {"result.compared": 1}} -->\n```\n\n'
              '`<!-- inv {"C-0009": {}} -->` <!-- other comment -->\n')
        self.fx.docs["docs/a.md"] = ok
        self.assertEqual(self.fx.errors(), [])
        cases = [
            ('<!-- inv {"C-0001": {"result.compared": 13}} -->', ": C-0001 result.compared is 12, not 13"),
            ('<!-- inv {"C-0001": {"params.seed": false}} -->', ": C-0001 params.seed is 0, not false"),
            ('<!-- inv {"C-0001": {"result.missing": 1}} -->', ": C-0001 result.missing is null, not 1"),
            ('<!-- inv {"C-0009": {"result.compared": 1}} -->', ": no campaign C-0009"),
            ('<!-- inv {"C-0001": 5} -->', " must map campaign ids to objects of keys and values"),
            ('<!-- inv {} -->', " must map campaign ids to objects of keys and values"),
            ('<!-- inv {"C-0001": -->', " is not valid JSON"),
        ]
        for text, problem in cases:
            with self.subTest(text=text):
                self.fx.docs["docs/a.md"] = text + "\n"
                self.assertProblem(f"docs/a.md: line 1: marker{problem}")

    def test_markdown_files_skip_upstream(self) -> None:
        self.fx.docs["upstream/pacemaker/README.md"] = '<!-- inv {"C-0009": {"x": 1}} -->\n'
        self.assertEqual(self.fx.errors(), [])

    def test_marker_positions(self) -> None:
        (line1, empty), (line2, value) = markdown.markers("<!--inv-->\n<!--\ninv\n[1]\n-->\n")
        self.assertIsInstance(empty, json.JSONDecodeError)
        self.assertEqual((line1, line2, value), (1, 2, [1]))
        text = ('<!-- inv [1] --> text after the marker, in the same HTML block\n'
                'more <!-- x --><!-- inv [2] -->\n\n'
                'a paragraph\nwhose second line <!-- inv [3] -->\n')
        self.assertEqual(list(markdown.markers(text)), [(1, [1]), (2, [2]), (5, [3])])
        # several comments in one block, of which some are no markers
        text = ("Text\n\n<div> <!-- x -->\n<!-- inv [1] -->\n<!-- y\n-->\n"
                "<!-- inv [2] --> <!-- inv {\n-->\n<!-- inv [3]\n")
        (a, b, (line, error)) = markdown.markers(text)
        self.assertEqual((a, b, line), ((4, [1]), (7, [2]), 7))  # the last comment is not closed
        self.assertIsInstance(error, json.JSONDecodeError)
        # inline: hard line breaks and comments that span lines count
        text = "a\\\nb <!-- x\ny --> c\nd <!-- inv [1] -->\n"
        self.assertEqual(list(markdown.markers(text)), [(4, [1])])

    def test_marker_at_the_start_of_a_line(self) -> None:
        self.fx.docs["a.md"] = 'Text\n<!-- inv {"C-0001": {"result.compared": 1}} --> 12 compared\n'
        self.assertProblem("a.md: line 2: marker: C-0001 result.compared is 12, not 1")

    # tree-sitter

    def test_c_functions(self) -> None:
        source = b"static char *\nname(int x)\n{\n}\nint (*table)(void);\nvoid\ntwice(void) {}\n" \
                 b"#ifdef X\nvoid twice(void) { }\n#endif\n"
        self.assertEqual(refs.c_functions(source), {"name": [(1, 4)], "twice": [(6, 7), (9, 9)]})
        self.assertEqual(refs.c_functions(b"void (*handler(int sig))(int)\n{\n}\n"), {"handler": [(1, 3)]})

    def test_c_definitions(self) -> None:
        for source, expected in (
            (b"int\nf(void)\n{\n    static int local = 1;\n    struct s { int a; } v;\n}\n", {"f": [(1, 6)]}),
            (b"static const int table[2][2] = {\n    { 1, 2 },\n};\n", {"table": [(1, 3)]}),
            (b"static char *a = NULL, *b;\n", {"a": [(1, 1)], "b": [(1, 1)]}),
            (b"int (*callback)(void);\n", {"callback": [(1, 1)]}),
            (b"\n#define LIMIT 5\n#define ADD(a, b) \\\n    ((a) + (b))\nint x;\n",
             {"LIMIT": [(2, 2)], "ADD": [(3, 4)], "x": [(5, 5)]}),
            (b"typedef struct vote_s {\n    int id;\n} vote_t;\n", {"vote_t": [(1, 3)], "vote_s": [(1, 3)]}),
            (b"typedef void (*cb_t)(int);\n", {"cb_t": [(1, 1)]}),
            (b"enum state {\n    S_IDLE\n};\nunion u { int a; };\n", {"state": [(1, 3)], "u": [(4, 4)]}),
            (b"#ifdef X\nint n = 1;\n#else\nint n = 2;\n#endif\n", {"n": [(2, 2), (4, 4)]}),
            # declared only
            (b"int f(void);\nchar *g(int);\nvoid (*h(int))(int);\nint (k)(void);\n", {}),
            (b"extern int x;\nstruct s;\nenum state now(struct s *p);\n", {}),
            (b"enum state now;\n", {"now": [(1, 1)]}),
            (b"struct { int a; } v;\n", {"v": [(1, 1)]}),
            # a macro that the parser does not know
            (b"G_GNUC_INTERNAL\nfoo_t *f(void);\nint x;\n", {"x": [(3, 3)]}),
            # syntax errors: in a declaration, and in a function whose bounds are lost
            (b"int a b;\nint c;\n", {"c": [(2, 2)]}),
            (b"f(void) {\n int c;\n#ifdef A\n if (x) {\n#endif\n c = 1;\n", {}),
            # a block outside of functions (no error to the parser)
            (b"{\n int c;\n}\nint d;\n", {"d": [(4, 4)]}),
        ):
            with self.subTest(source=source):
                self.assertEqual(refs.c_definitions(source), expected)

    def test_an_upstream_file_that_is_not_utf_8(self) -> None:
        root = self.fx.write()
        (root / refs.UPSTREAM / "lib/x.c").write_bytes(b"int a; /* \xff */\n")
        r = refs.Refs(root, lambda: LEAN_NAMES)
        e = {"path": "lib/x.c", "function": "a", "lines": [1, 1], "excerpt": "int a;"}
        self.assertIsNone(r.upstream_lines_error(e))

    @unittest.skipUnless((ROOT / refs.UPSTREAM / "daemons").is_dir(), "the submodule is not checked out")
    def test_upstream_tables(self) -> None:
        r = refs.Refs(ROOT, lambda: LEAN_NAMES)
        matrix = "daemons/controld/controld_matrix.c"
        for path, name in ((matrix, "fsa_next_states"), (matrix, "fsa_actions"),
                           ("daemons/controld/controld_fsa.h", "crmd_fsa_state"),
                           ("daemons/controld/controld_fsa.h", "I_MESSAGE"),
                           ("daemons/controld/controld_join_dc.c", "max_generation_from")):
            with self.subTest(name=name):
                self.assertIsNone(r.upstream_ref_error({"path": path, "function": name}))
        for path, name in ((matrix, "crmd_fsa_state"), ("lib/services/pcmk-dbus.h", "DBusConnection"),
                           ("lib/common/remote.c", "size_u")):  # a local, under a syntax error
            with self.subTest(name=name):
                self.assertIsNotNone(r.upstream_ref_error({"path": path, "function": name}))

    # every record is checked, whatever is wrong with the one before it

    def test_one_bad_record_does_not_hide_the_next(self) -> None:
        self.fx.corpus = [{"request": {"op": "x"}, "class": "model-bug", "note": "n"},
                          dict(self.fx.corpus[0], finding="F-0008"), dict(self.fx.corpus[0], finding="F-0009")]
        self.fx.docs = {"a.md": '<!-- inv {"C-0077": {"x": 1}, "C-0078": {"x": 1}} -->\n\n<!-- inv [] -->\n\n'
                                '<!-- inv { -->\n\n<!-- inv {"C-0079": {"x": 1}} -->\n',
                        "c.md": '<!-- inv {"C-0080": {"x": 1}} -->\n'}
        record = dict(MODEL_BUG, campaign="C-0090")
        self.fx.model_corpus = {"trace/corpus/a.json": "{", "trace/corpus/c.json": [], "trace/corpus/d.json": record}
        self.fx.areas["attrd"]["targets"][0:0] = [
            dict(self.fx.areas["attrd"]["targets"][1], id="other/x"), self.fx.areas["attrd"]["targets"][1]]
        root = self.fx.write()
        (root / "b.md").write_bytes(b"\xff")
        (root / "trace/corpus/b.json").write_bytes(b"\xff")
        (root / "difftest/corpus/scores/0.jsonl").write_bytes(b"\xff")
        (root / "difftest/corpus/scores/1.jsonl").write_text('{\n\n{"class": 3}\n')
        (root / "findings/README.md").write_text("formats")
        (root / "coverage/campaigns/.gitkeep").write_text("")
        (root / "coverage/campaigns/A.txt").write_text("")
        errors = inventory.check(root, None, lambda: LEAN_NAMES).errors
        for needle in (
            "difftest/corpus/scores/0.jsonl: not valid UTF-8",
            "difftest/corpus/scores/1.jsonl: line 1: not valid JSON",
            "difftest/corpus/scores/1.jsonl: line 3: ",
            "a.jsonl: line 2: names F-0008, which is not a finding",
            "a.jsonl: line 3: names F-0009, which is not a finding",
            "trace/corpus/a.json: not valid JSON", "trace/corpus/b.json: not valid UTF-8",
            "trace/corpus/c.json: ", "trace/corpus/d.json: names C-0090, which is not a campaign",
            "a.md: line 1: marker: no campaign C-0077", "a.md: line 1: marker: no campaign C-0078",
            "a.md: line 3: marker must map", "a.md: line 5: marker is not valid JSON",
            "a.md: line 7: marker: no campaign C-0079",
            "b.md: not valid UTF-8", "c.md: line 1: marker: no campaign C-0080",
            "coverage/attrd.json: target id 'other/x' must start with 'attrd/'",
            "coverage/attrd.json: duplicate target id attrd/trace",
            "coverage/campaigns/A.txt: a file here must be named C-NNNN.json",
        ):
            with self.subTest(needle=needle):
                self.assertTrue(any(needle in e for e in errors), errors)
        self.assertFalse([e for e in errors if "README" in e or ".gitkeep" in e])
        self.assertEqual(sorted(e.split(":")[0] for e in errors if "C-000" in e), [])  # the good ones stay good

    def test_the_targets_after_a_bad_one_are_known(self) -> None:
        self.fx.areas["attrd"]["targets"][0:0] = [dict(self.fx.areas["attrd"]["targets"][1], id="other/x")]
        self.assertEqual(self.fx.errors(),
                         ["coverage/attrd.json: target id 'other/x' must start with 'attrd/'"])

    def test_a_commit_that_is_not_in_the_repository_is_reported(self) -> None:
        root = self.fx.write()
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        subprocess.run([*git, "init", "-q"], cwd=root, check=True)
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "x"], cwd=root, check=True)
        errors = inventory.check(root, None, lambda: LEAN_NAMES).errors
        for cid in ("C-0001", "C-0002", "C-0003"):
            self.assertTrue(any(e.startswith(f"coverage/campaigns/{cid}.json: ") and SHA in e
                                and "is not in the repository" in e for e in errors), errors)
        self.assertEqual(len(errors), 3)

    def test_only_tracked_documents_are_read(self) -> None:
        bad = '<!-- inv {"C-0077": {"x": 1}} -->\n'
        self.fx.docs = {"tracked.md": bad, "docs/naïve.md": bad, "untracked.md": bad, "upstream/u.md": bad,
                        "text.txt": bad}
        root = self.fx.write()
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "tracked.md", "docs", "upstream/u.md", "text.txt"], cwd=root, check=True)
        self.assertEqual([p.relative_to(root).as_posix() for p in markdown_files(root)],
                         ["docs/naïve.md", "tracked.md"])

    def test_a_campaign_is_evidence_of_the_model(self) -> None:
        meta = self.fx.findings["F-0001"]
        meta["status"], meta["evidence"] = "reproduced-model", [{"type": "campaign", "id": "C-0002"}]
        self.assertEqual(self.fx.errors(), [])
        meta["status"] = "reproduced-impl"
        self.assertProblem("status reproduced-impl needs a corpus line")
        meta["evidence"] = [{"type": "campaign", "id": "C-0099"}]
        self.assertProblem('evidence {"type": "campaign", "id": "C-0099"}: no such campaign')

    def test_a_fault_that_the_bounds_exclude_is_not_explored(self) -> None:
        self.fx.campaigns["C-0002"]["params"]["bounds"]["faults"] = {"partition": 1, "hang": 0}
        self.assertRegex(inventory.report(self.fx.check()), r"partition\s+explored\n\s+hang\s+traced\n")
        del self.fx.campaigns["C-0002"]["params"]["bounds"]["faults"]["hang"]
        self.assertRegex(inventory.report(self.fx.check()), r"partition\s+explored\n\s+hang\s+traced\n")

    def test_a_goal_met_exactly_is_reached(self) -> None:
        self.fx.campaigns["C-0001"]["result"] = {"compared": 10, "agree": 10, "disagree": 0, "skipped": 0}
        self.assertRegex(inventory.report(self.fx.check()), r"scores/add\s+difftest\s+reached\s+compared 10/10,")

    def test_a_commit_of_another_branch_is_not_in_the_history(self) -> None:
        root = self.fx.write()
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        for args in (["init", "-q"], ["commit", "-q", "--allow-empty", "-m", "x"], ["checkout", "-q", "-b", "side"],
                     ["commit", "-q", "--allow-empty", "-m", "y"]):
            subprocess.run([*git, *args], cwd=root, check=True)
        side = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True,
                              check=True).stdout.strip()
        subprocess.run([*git, "checkout", "-q", "--detach", "HEAD~1"], cwd=root, check=True)
        self.assertIn("is not in the history of HEAD", refs.Commits(root).error(side) or "")

    def test_a_corpus_line_is_the_one_named(self) -> None:
        root = self.fx.write()
        (root / "difftest/corpus/scores/b.jsonl").write_text("{}\n\n{}\n")
        r = refs.Refs(root, lambda: LEAN_NAMES)
        rel = "difftest/corpus/scores/b.jsonl"
        self.assertEqual([r.corpus_line(rel, n) for n in (1, 2, 3, 4)], [True, False, True, False])
        self.assertFalse(r.corpus_line("difftest/corpus/scores/none.jsonl", 1))
        self.assertIsNone(r.repo_file("findings/../" + rel))
        self.assertIsNone(r.repo_file(str(root / rel)))

    def test_the_ends_of_a_definition_belong_to_it(self) -> None:
        r = refs.Refs(self.fx.write(), lambda: LEAN_NAMES)
        for lines, excerpt in (([1, 1], "int"), ([6, 6], "}"), ([6, 7], "}")):
            with self.subTest(lines=lines):
                self.assertIsNone(r.upstream_lines_error({**ADD, "lines": lines, "excerpt": excerpt}))

    def test_an_explore_triage_names_a_record_of_its_campaign(self) -> None:
        self.fx.model_corpus["explore/corpus/x.json"] = dict(MODEL_BUG, campaign="C-0002")
        self.fx.campaigns["C-0004"] = dict(copy.deepcopy(EXPLORE), id="C-0004",
                                           triage=[{"corpus": "explore/corpus/x.json"}])
        self.assertProblem('triage entry {"corpus": "explore/corpus/x.json"}: not a record that names C-0004')

    def test_ids(self) -> None:
        self.assertTrue(is_id("F", "F-0001"))
        for bad in ("F-001", "F-00001", "C-0001", "F-00a1", "F-a001", "F-000\u0661", "F-\u0661000", "F_0001", 1, None):
            with self.subTest(id=bad):
                self.assertFalse(is_id("F", bad))

    def test_records_after_an_invalid_one_are_checked(self) -> None:
        self.fx.areas["attrd"]["targets"] = 3
        self.fx.areas["cluster"]["fault_model"] = ["no-such-fault"]
        self.fx.findings["F-0002"] = dict(copy.deepcopy(FINDING), id="F-0007")
        self.fx.private.mkdir()
        (self.fx.private / "F-0001.md").write_text(finding_text(FINDING))
        (self.fx.private / "F-0003.md").write_text(finding_text(dict(FINDING, id="F-0008")))
        for needle in ("coverage/attrd.json: ", "fault 'no-such-fault' is not defined",
                       "'id' must be 'F-0002'", "duplicate finding id F-0001", "'id' must be 'F-0003'"):
            self.assertProblem(needle)

    def test_the_whole_report(self) -> None:
        second = dict(copy.deepcopy(FINDING), id="F-0002", title="naming", status="suspected", kind="documentation",
                      subsystem="attrd", evidence=[], upstream_main=None)
        self.fx.findings = {"F-0002": second, "F-0001": self.fx.findings["F-0001"]}
        self.fx.findings["F-0003"] = dict(copy.deepcopy(second), id="F-0003", title="third")
        self.fx.areas["scores"]["targets"].append(
            {"id": "scores/parse", "kind": "difftest", "description": "parse", "upstream": [], "goal": {"compared": 5}})
        self.fx.campaigns["C-0004"] = copy.deepcopy(TESTBED)
        self.fx.campaigns["C-0005"] = dict(copy.deepcopy(TRACE), id="C-0005")
        self.fx.campaigns["C-0005"]["params"]["runs"] = 3
        self.fx.campaigns["C-0005"]["result"]["accepted"] = 3
        inv = self.fx.check()
        self.assertEqual(inv.errors, [])
        inv.findings.reverse()  # the report sorts by id
        self.assertEqual(inventory.report(inv) + "\n", REPORT.read_text(encoding="utf-8"))

    # writing and the command line

    def test_add_campaign_numbers_and_validates(self) -> None:
        root = self.fx.write()
        src = Path(self.tmp.name) / "new.json"
        rec = {k: v for k, v in DIFFTEST.items() if k not in ("id", "triage")}
        rec["result"] = {"compared": 3, "agree": 3, "disagree": 0, "skipped": 1}
        src.write_text(json.dumps(rec))
        path, errors = cli.add_campaign(root, None, src, lambda: LEAN_NAMES)
        self.assertEqual(errors, [])
        assert path is not None
        self.assertEqual(path.name, "C-0004.json")
        self.assertEqual(json.loads(path.read_text())["id"], "C-0004")

    def test_add_campaign_leaves_nothing_when_the_check_fails(self) -> None:
        root = self.fx.write()
        for name, text in (("odd.json", json.dumps(dict(DIFFTEST, area=[]))),
                           ("bad.json", json.dumps({k: v for k, v in DIFFTEST.items() if k != "triage"})),
                           ("list.json", "[]"), ("broken.json", "{")):
            with self.subTest(name=name):
                src = Path(self.tmp.name) / name
                src.write_text(text)
                path, errors = cli.add_campaign(root, None, src, lambda: LEAN_NAMES)
                self.assertIsNone(path)
                self.assertTrue(errors)
                self.assertEqual(sorted(p.name for p in (root / "coverage/campaigns").iterdir()),
                                 ["C-0001.json", "C-0002.json", "C-0003.json"])

    def test_add_campaign_needs_a_consistent_inventory(self) -> None:
        self.fx.campaigns["C-0001"]["result"]["agree"] = 3
        root = self.fx.write()
        src = Path(self.tmp.name) / "new.json"
        src.write_text(json.dumps(TESTBED))
        path, errors = cli.add_campaign(root, None, src, lambda: LEAN_NAMES)
        self.assertIsNone(path)
        self.assertEqual(errors[0], "the inventory has problems already; fix them first")

    def test_new_finding_template_is_valid(self) -> None:
        root = self.fx.write()
        args = argparse.Namespace(title="t", kind="safety", subsystem="attrd", how="explore",
                                  private_finding=False)
        path = cli.new_finding(root, None, args)
        self.assertEqual(path.name, "F-0002.md")
        self.assertEqual(inventory.check(root, None, lambda: LEAN_NAMES).errors, [])
        private = Path(self.tmp.name) / "private"
        path = cli.new_finding(root, private, argparse.Namespace(**{**vars(args), "private_finding": True}))
        self.assertEqual(path, private / "F-0003.md")
        with self.assertRaises(SystemExit):
            cli.new_finding(root, None, argparse.Namespace(**{**vars(args), "private_finding": True}))
        (root / "findings/F-0004.md").write_text("broken")  # numbered past, not overwritten
        path = cli.new_finding(root, private, args)
        self.assertEqual(path.name, "F-0005.md")
        self.assertEqual((root / "findings/F-0004.md").read_text(), "broken")

    def run_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(refs, "lean_names_of", return_value=LEAN_NAMES), \
                redirect_stdout(out), redirect_stderr(err):
            code = cli.main(["--root", str(self.fx.root), "--private", str(self.fx.private), *args])
        return code, out.getvalue(), err.getvalue()

    def test_main_reads_the_default_private_directory(self) -> None:
        root = self.fx.write()
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        private = root / ".git" / "pcmk-private-findings"
        private.mkdir()
        (private / "F-0001.md").write_text(finding_text(FINDING))
        err = io.StringIO()
        with mock.patch.object(refs, "lean_names_of", return_value=LEAN_NAMES), redirect_stderr(err):
            self.assertEqual(cli.main(["--root", str(root), "check"]), 1)
        self.assertIn("duplicate finding id F-0001", err.getvalue())

    def test_main(self) -> None:
        self.fx.write()
        self.assertEqual(self.run_main("check"), (0, "inventory: OK (1 findings, 3 areas, 3 campaigns)\n", ""))
        code, out, _ = self.run_main("report")
        self.assertEqual(code, 0)
        self.assertIn("Area scores", out)
        code, out, _ = self.run_main("new-finding", "--title", "t", "--kind", "crash", "--subsystem", "s",
                                     "--how", "review")
        self.assertEqual((code, Path(out.strip()).name), (0, "F-0002.md"))
        src = Path(self.tmp.name) / "new.json"
        src.write_text(json.dumps(TESTBED))
        self.assertEqual(self.run_main("add-campaign", str(src)), (0, "coverage/campaigns/C-0004.json\n", ""))
        src.write_text("[]")
        code, _, err = self.run_main("add-campaign", str(src))
        self.assertEqual(code, 1)
        self.assertIn("must be a JSON object", err)
        self.fx.campaigns["C-0001"]["result"]["agree"] = 3
        self.fx.write()
        code, _, err = self.run_main("report")
        self.assertEqual(code, 1)
        self.assertIn("inventory: FAILED (1 problems)", err)


class CommandLineTest(unittest.TestCase):
    """What the commands write, and the arguments they need."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.fx = Fixture(Path(self.tmp.name))

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_next_id(self) -> None:
        self.assertEqual(cli.next_id("F", []), "F-0001")
        self.assertEqual(cli.next_id("C", ["C-0009", "C-1234", "C-0010"]), "C-1235")

    def test_new_finding_writes_the_template(self) -> None:
        root = Path(self.tmp.name) / "empty"  # the directory of findings is made if need be
        args = argparse.Namespace(title="naïve score", kind="safety", subsystem="attrd", how="explore",
                                  private_finding=False)
        path = cli.new_finding(root, None, args)
        self.assertEqual(path, root / "findings/F-0001.md")
        text = path.read_text(encoding="utf-8")
        self.assertTrue(text.startswith('```json\n{\n  "id": "F-0001",\n  "title": "naïve score",\n'), text)
        meta, body, error = inventory.parse_finding(text)
        self.assertIsNone(error)
        self.assertRegex(meta["discovered"].pop("date"), r"^\d{4}-\d\d-\d\d$")
        self.assertEqual(meta, {
            "id": "F-0001", "title": "naïve score", "status": "suspected", "kind": "safety", "subsystem": "attrd",
            "upstream": [], "discovered": {"how": "explore"}, "evidence": [], "upstream_main": None,
            "report": None, "fork_issue": None})
        self.assertEqual(body, "\n## Summary\n\nnaïve score\n\n## Evidence\n\n## Reproduction\n\n## Upstream\n")

    def test_add_campaign_numbers_the_record_itself(self) -> None:
        """An id in the file is replaced, the rest is stored as it is, and the private
        findings count for the check."""
        self.fx.private.mkdir()
        hidden = dict(copy.deepcopy(FINDING), id="F-0002")
        (self.fx.private / "F-0002.md").write_text(finding_text(hidden))
        root = self.fx.write()
        src = Path(self.tmp.name) / "new.json"
        rec = dict(copy.deepcopy(TESTBED), id="C-0700")
        rec["params"]["scenario"] = "naïve"
        src.write_text(json.dumps(rec), encoding="utf-8")
        path, errors = cli.add_campaign(root, self.fx.private, src, lambda: LEAN_NAMES)
        self.assertEqual(errors, [])
        assert path is not None
        self.assertEqual(path, root / "coverage/campaigns/C-0004.json")
        text = path.read_text(encoding="utf-8")
        self.assertEqual(json.loads(text), dict(rec, id="C-0004"))
        self.assertTrue(text.startswith('{\n  "id": "C-0004",\n') and '"naïve"' in text, text)
        hidden["id"] = "F-0009"  # a problem of a private finding stops it, too
        (self.fx.private / "F-0002.md").write_text(finding_text(hidden))
        path, errors = cli.add_campaign(root, self.fx.private, src, lambda: LEAN_NAMES)
        self.assertIsNone(path)
        self.assertIn("'id' must be 'F-0002'", errors[1])

    def test_arguments_are_required_and_checked(self) -> None:
        full = {"--title": "t", "--kind": "crash", "--subsystem": "s", "--how": "review"}
        cases: list[list[str]] = [[]]
        for left_out in full:
            cases.append(["new-finding", *(x for k, v in full.items() if k != left_out for x in (k, v))])
        for key in ("--kind", "--how"):
            cases.append(["new-finding", *(x for k, v in dict(full, **{key: "nonsense"}).items() for x in (k, v))])
        for argv in cases:
            with self.subTest(argv=argv), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as cm:
                cli.main(["--root", str(self.fx.root), *argv])
            self.assertEqual(cm.exception.code, 2)
        self.assertFalse((self.fx.root / "findings").exists())

    def test_check_prints_its_problems_to_stderr(self) -> None:
        self.fx.campaigns["C-0001"]["result"]["agree"] = 3
        self.fx.write()
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(refs, "lean_names_of", return_value=LEAN_NAMES), \
                redirect_stdout(out), redirect_stderr(err):
            self.assertEqual(cli.main(["--root", str(self.fx.root), "--private", str(self.fx.private), "check"]), 1)
        self.assertEqual((out.getvalue(), err.getvalue()), (
            "", "inventory: coverage/campaigns/C-0001.json: result.compared must equal agree + disagree\n"
                "inventory: FAILED (1 problems)\n"))


if __name__ == "__main__":
    unittest.main()
