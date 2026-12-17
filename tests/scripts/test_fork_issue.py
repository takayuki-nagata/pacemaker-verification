# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/fork_issue.py, without network: gh is replaced by a fake."""

from __future__ import annotations

import io
import json
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest import mock

from scripts import fork_issue, inventory
from scripts.inventory import refs
from tests.scripts.test_inventory import LEAN_NAMES, Fixture, finding_text

ROOT = Path(__file__).resolve().parents[2]
URL = f"https://github.com/{inventory.FORK_REPO}/issues/7"
FORK = {"full_name": inventory.FORK_REPO, "fork": True, "has_issues": True,
        "parent": {"full_name": "ClusterLabs/pacemaker"}}


class FakeGh:
    """Answers `gh api repos/...` with a repository, `gh issue create` with a URL, and
    `gh issue view`/`edit` with one stored issue (an edit is ignored if `stuck`)."""

    def __init__(self, repo: dict[str, Any] | None = None, url: str = URL) -> None:
        self.repo, self.url = repo or FORK, url
        self.calls: list[tuple[str, ...]] = []
        self.issue = {"title": "old title", "body": "old body", "state": "OPEN"}
        self.stuck = False

    def __call__(self, *args: str, stdin: str | None = None) -> str:
        self.calls.append(args)
        if args[0] == "api":
            return json.dumps(self.repo)
        if args[:2] == ("issue", "view"):
            assert args[2:] == ("7", "--repo", inventory.FORK_REPO, "--json", "title,body,state,url")
            return json.dumps({"url": self.url, **self.issue})
        if args[:2] == ("issue", "edit"):
            assert args[2:] == ("7", "--repo", inventory.FORK_REPO, "--title", args[6],
                                "--body-file", "-") and stdin
            if not self.stuck:
                self.issue = dict(self.issue, title=args[6], body=stdin)
            return URL + "\n"
        assert args[:2] == ("issue", "create") and stdin
        return f"Creating issue\n{self.url}\n"

    def edits(self) -> int:
        return sum(c[:2] == ("issue", "edit") for c in self.calls)


class LeaksTest(unittest.TestCase):
    def test_leaks(self) -> None:
        for text in ("see ClusterLabs/pacemaker#3456",
                     "https://github.com/ClusterLabs/pacemaker/pull/12",
                     "https://github.com/clusterlabs/pacemaker/issues/7",
                     "thanks @someone for", "(@someone)", "*@someone*", "@a-b's",
                     "<p>hi @someone</p>", "<details><summary>thanks @someone</summary>\n\nx\n</details>",
                     'text <b title="@someone">x</b>'):
            with self.subTest(text=text):
                self.assertTrue(fork_issue.leaks(text))
        for text in ("lib/common/scores.c:pcmk__add_scores",
                     "https://github.com/ClusterLabs/pacemaker/blob/Pacemaker-2.1.11/a.c#L1-L2",
                     "`@param` and user@example and service@node1", "#12 on the fork",
                     "```\n@param x\n```", "~~~\nsee @a\n~~~", "    indented @code", "a @ b", "@-x", "@é"):
            with self.subTest(text=text):
                self.assertEqual(fork_issue.leaks(text), [])

    def test_mentions_are_named(self) -> None:
        self.assertEqual(fork_issue.mentions("hi @alice-1, and @bob."), ["@alice-1", "@bob"])

    def test_source_link(self) -> None:
        self.assertEqual(
            fork_issue.source_link({"path": "lib/common/scores.c", "function": "pcmk__add_scores",
                                    "lines": [167, 191]}),
            "[`lib/common/scores.c:pcmk__add_scores`](https://github.com/ClusterLabs/pacemaker/"
            "blob/Pacemaker-2.1.11/lib/common/scores.c#L167-L191)")

    def test_finding_link(self) -> None:
        link = fork_issue.finding_link("F-0003")
        self.assertEqual(link, "[`findings/F-0003.md`](https://github.com/takayuki-nagata/"
                               "pacemaker-verification/blob/main/findings/F-0003.md)")
        self.assertEqual(fork_issue.leaks(link), [])

    def test_committed_findings_make_clean_issues(self) -> None:
        inv = inventory.check(ROOT, None)
        for f in inv.findings:
            with self.subTest(finding=f.id):
                title, body = fork_issue.issue_text(f)
                self.assertTrue(title.startswith(f"[{f.id}] "))
                self.assertEqual(fork_issue.leaks(title + "\n\n" + body), [])
                # the status is this project's judgement, and the issue says how it was made
                self.assertTrue(body.startswith(
                    f"- **Status:** {f.meta['status']} ({f.meta['kind']}, {f.meta['subsystem']}), "
                    "as this project judges it; not reviewed by Pacemaker's developers\n"))
                self.assertIn("developed with AI coding agents", body.rsplit("\n---\n", 1)[1])
                self.assertIn(fork_issue.finding_link(f.id), body.rsplit("\n---\n", 1)[1])

    def test_fork_issue_pattern(self) -> None:
        self.assertTrue(inventory.is_fork_issue(f"https://github.com/{inventory.FORK_REPO}/issues/1"))
        for bad in ("https://github.com/ClusterLabs/pacemaker/issues/1",
                    f"https://github.com/{inventory.FORK_REPO}/issues/01",
                    f"https://github.com/{inventory.FORK_REPO}/pull/1"):
            self.assertFalse(inventory.is_fork_issue(bad), bad)


class MainTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.fx = Fixture(Path(self.tmp.name))
        self.fx.findings["F-0001"]["upstream_main"] = None
        self.fx.write()
        self.gh = FakeGh()

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def run_main(self, *args: str) -> tuple[int | str | None, str]:
        return self.run_main_err(*args)[:2]

    def run_main_err(self, *args: str) -> tuple[int | str | None, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(refs, "lean_names_of", return_value=LEAN_NAMES), \
                mock.patch.object(fork_issue, "_gh", self.gh), redirect_stdout(out), redirect_stderr(err):
            try:
                code: int | str | None = fork_issue.main(
                    ["--root", str(self.fx.root), "--private", str(self.fx.private), *args])
            except SystemExit as e:
                code = e.code
        return code, out.getvalue(), err.getvalue()

    def with_issue(self, *, current: bool = True) -> None:
        """Give F-0001 the fork issue #7; with `current`, the fake gh holds its current text."""
        self.fx.findings["F-0001"]["fork_issue"] = URL
        self.fx.write()
        if current:
            with mock.patch.object(refs, "lean_names_of", return_value=LEAN_NAMES):
                inv = inventory.check(self.fx.root, self.fx.private)
            title, body = fork_issue.issue_text(next(f for f in inv.findings if f.id == "F-0001"))
            self.gh.issue = {"title": title, "body": body, "state": "OPEN"}

    def test_show(self) -> None:
        code, out = self.run_main("F-0001")
        self.assertEqual(code, 0)
        self.assertIn("Title: [F-0001] overflow", out)
        self.assertIn("[`lib/common/scores.c:pcmk__add_scores`]", out)
        self.assertEqual(self.gh.calls, [])

    def test_post_records_the_url(self) -> None:
        path = self.fx.root / "findings/F-0001.md"
        before = inventory.parse_finding(path.read_text(encoding="utf-8"))
        self.assertEqual(self.run_main("F-0001", "--post"), (0, f"fork-issue: created {URL}; "
                                                                "recorded in findings/F-0001.md\n"))
        meta, body, error = inventory.parse_finding(path.read_text(encoding="utf-8"))
        self.assertIsNone(error)
        self.assertEqual((meta, body), (dict(before[0], fork_issue=URL), before[1]))
        assert isinstance(meta, dict)
        self.assertEqual(list(meta), list(before[0]))  # the key stays in its place
        self.assertEqual([c[:2] for c in self.gh.calls], [("api", f"repos/{inventory.FORK_REPO}"),
                                                          ("issue", "create")])
        code, _ = self.run_main("F-0001", "--post")
        self.assertIn(f"already has {URL}; use --update", str(code))

    def test_post_keeps_non_ascii_text(self) -> None:
        self.fx.findings["F-0001"]["title"] = "naïve — score"
        self.fx.write()
        self.assertEqual(self.run_main("F-0001", "--post")[0], 0)
        text = (self.fx.root / "findings/F-0001.md").read_text(encoding="utf-8")
        self.assertIn('"title": "naïve — score"', text)

    def test_show_an_existing_issue(self) -> None:
        self.with_issue()
        live = dict(self.gh.issue)
        self.gh.issue = dict(live, body=live["body"].rstrip("\n").replace("\n", "\r\n"))
        self.assertEqual(self.run_main("F-0001"), (0, f"fork-issue: issue #7 is up to date ({URL})\n"))
        self.gh.issue = dict(live, title="old title", state="CLOSED")
        code, out, err = self.run_main_err("F-0001")
        self.assertEqual(code, 0)
        self.assertIn("fork-issue: issue #7 is closed\n", out)
        self.assertIn("--- issue #7 (title)\n+++ findings/F-0001.md (title)\n", out)
        self.assertIn("-old title\n+[F-0001] overflow", out)
        self.assertNotIn("(body)", out)
        self.assertIn("run again with --update", err)
        self.assertEqual(self.gh.edits(), 0)
        self.assertNotIn(("api", f"repos/{inventory.FORK_REPO}"), self.gh.calls)  # only read

    def test_update(self) -> None:
        self.with_issue()
        wanted = dict(self.gh.issue)
        self.gh.issue = dict(wanted, body="old body")
        self.assertEqual(self.run_main("F-0001", "--update"), (0, f"fork-issue: updated {URL}\n"))
        self.assertEqual(self.gh.issue, wanted)
        self.assertEqual([c[:2] for c in self.gh.calls],
                         [("api", f"repos/{inventory.FORK_REPO}"), ("issue", "view"),
                          ("issue", "edit"), ("issue", "view")])
        self.gh.calls.clear()
        self.assertEqual(self.run_main("F-0001", "--update"),
                         (0, f"fork-issue: issue #7 is up to date ({URL})\n"))
        self.assertEqual(self.gh.edits(), 0)
        self.gh.issue, self.gh.stuck = dict(wanted, body="old body"), True
        code, _ = self.run_main("F-0001", "--update")
        self.assertIn("issue #7 still differs after the update", str(code))
        # a separator that str.splitlines() would take for a line break is still a difference
        self.gh.issue, self.gh.stuck = dict(wanted, body=wanted["body"].replace("\n", "\u2028", 1)), False
        self.assertIn("--- issue #7 (body)", self.run_main("F-0001")[1])

    def test_transferred_issue(self) -> None:
        self.with_issue()
        self.gh.url = "https://github.com/someone/else/issues/3"
        for args in (("F-0001",), ("F-0001", "--update")):
            with self.subTest(args=args):
                code, _ = self.run_main(*args)
                self.assertIn(f"GitHub serves {URL} as {self.gh.url}", str(code))
                self.assertEqual(self.gh.edits(), 0)

    def test_update_refusals(self) -> None:
        code, _ = self.run_main("F-0001", "--update")
        self.assertIn("F-0001 has no fork_issue; use --post", str(code))
        cases: list[tuple[str, dict[str, Any], Any, str]] = [
            ("mention", {"title": "thanks @someone"}, None, "an @mention: @someone"),
            ("upstream", {"title": "see ClusterLabs/pacemaker#1"}, None, "a reference to an upstream"),
            ("not a fork", {}, dict(FORK, fork=False), "is not a fork of"),
            ("other repo", {}, dict(FORK, full_name="someone/pacemaker"), "resolved to"),
            ("no issues", {}, dict(FORK, has_issues=False), "issues are disabled"),
            ("check", {"status": "no-such-status"}, None, "the inventory check fails"),
        ]
        for name, change, repo, problem in cases:
            with self.subTest(case=name):
                self.gh = FakeGh(repo)
                self.fx.findings["F-0001"] = dict(self.fx.findings["F-0001"], **change)
                self.with_issue(current=False)
                code, _ = self.run_main("F-0001", "--update")
                self.assertIn(problem, str(code))
                self.assertEqual(self.gh.edits(), 0)
                self.fx.findings["F-0001"]["title"] = "overflow"
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as cm:
            fork_issue.main(["F-0001", "--post", "--update"])
        self.assertEqual(cm.exception.code, 2)

    def test_default_private_directory(self) -> None:
        """Without --private, a finding in the git directory is known, and refused as private."""
        subprocess.run(["git", "init", "-q"], cwd=self.fx.root, check=True)
        private = self.fx.root / ".git" / "pcmk-private-findings"
        private.mkdir()
        meta = dict(self.fx.findings["F-0001"], id="F-0002", status="suspected", evidence=[])
        (private / "F-0002.md").write_text(finding_text(meta))
        # (the commits that the fixture's campaigns name are in no repository)
        with mock.patch.object(refs, "lean_names_of", return_value=LEAN_NAMES), \
                mock.patch.object(refs.Commits, "error", return_value=None), \
                mock.patch.object(fork_issue, "_gh", self.gh), self.assertRaisesRegex(SystemExit, "is private"):
            fork_issue.main(["--root", str(self.fx.root), "F-0002", "--post"])
        self.assertEqual(self.gh.calls, [])

    def test_refusals(self) -> None:
        cases: list[tuple[str, Any, str]] = [
            ("unknown", None, "no finding F-0009"),
            ("check", None, "the inventory check fails"),
            ("mention", None, "an @mention: @someone"),
            ("upstream", None, "a reference to an upstream issue or pull request"),
            ("private", None, "is private"),
            ("not a fork", dict(FORK, fork=False), "is not a fork of"),
            ("other repo", dict(FORK, full_name="someone/pacemaker"), "resolved to"),
            ("no issues", dict(FORK, has_issues=False), "issues are disabled"),
            ("bad url", "https://github.com/ClusterLabs/pacemaker/issues/7", "unexpected answer from gh"),
        ]
        for name, change, problem in cases:
            with self.subTest(case=name), tempfile.TemporaryDirectory() as d:
                self.fx = Fixture(Path(d))
                self.fx.findings["F-0001"]["upstream_main"] = None
                fid = "F-0001"
                if name == "unknown":
                    fid = "F-0009"
                elif name == "check":
                    self.fx.campaigns["C-0001"]["result"]["agree"] = 3
                elif name == "mention":
                    self.fx.findings["F-0001"]["title"] = "thanks @someone"
                elif name == "upstream":
                    self.fx.findings["F-0001"]["title"] = "see ClusterLabs/pacemaker#1"
                self.fx.write()
                if name == "private":
                    self.fx.private.mkdir()
                    meta = dict(self.fx.findings["F-0001"], id="F-0002", status="suspected", evidence=[])
                    (self.fx.private / "F-0002.md").write_text(finding_text(meta))
                    fid = "F-0002"
                self.gh = FakeGh(change) if isinstance(change, dict) else FakeGh(url=change or URL)
                code, _ = self.run_main(fid, "--post")
                self.assertIn(problem, str(code))
                created = [c for c in self.gh.calls if c[:2] == ("issue", "create")]
                self.assertEqual(len(created), name == "bad url")  # refused before posting
                self.assertNotIn('"fork_issue": "', (self.fx.root / "findings/F-0001.md").read_text())


if __name__ == "__main__":
    unittest.main()
