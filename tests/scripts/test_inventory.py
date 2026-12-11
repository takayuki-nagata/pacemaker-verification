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
from scripts.inventory import cli, markdown, refs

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
        return inventory.check(self.write(), self.private, lambda: LEAN_NAMES)

    def errors(self) -> list[str]:
        return self.check().errors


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

    def test_explore_not_reached_when_incomplete(self) -> None:
        self.fx.campaigns["C-0002"]["result"]["complete"] = False
        self.assertRegex(inventory.report(self.fx.check()), r"attrd/explore\s+explore\s+open")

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

    def test_marker_at_the_start_of_a_line(self) -> None:
        self.fx.docs["a.md"] = 'Text\n<!-- inv {"C-0001": {"result.compared": 1}} --> 12 compared\n'
        self.assertProblem("a.md: line 2: marker: C-0001 result.compared is 12, not 1")

    # tree-sitter

    def test_c_functions(self) -> None:
        source = b"static char *\nname(int x)\n{\n}\nint (*table)(void);\nvoid\ntwice(void) {}\n" \
                 b"#ifdef X\nvoid twice(void) { }\n#endif\n"
        self.assertEqual(refs.c_functions(source), {"name": [(1, 4)], "twice": [(6, 7), (9, 9)]})
        self.assertEqual(refs.c_functions(b"void (*handler(int sig))(int)\n{\n}\n"), {"handler": [(1, 3)]})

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


if __name__ == "__main__":
    unittest.main()
