# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/fork_issue.py (without network: only the text it would post)."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import fork_issue  # noqa: E402
import inventory  # noqa: E402


class ForkIssueTest(unittest.TestCase):
    def test_leaks(self):
        for text in ("see ClusterLabs/pacemaker#3456",
                     "https://github.com/ClusterLabs/pacemaker/pull/12",
                     "https://github.com/clusterlabs/pacemaker/issues/7",
                     "thanks @someone for"):
            with self.subTest(text=text):
                self.assertTrue(fork_issue.leaks(text))
        for text in ("lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11",
                     "https://github.com/ClusterLabs/pacemaker/blob/Pacemaker-2.1.11/a.c#L1-L2",
                     "`@param` and user@example", "#12 on the fork"):
            with self.subTest(text=text):
                self.assertEqual(fork_issue.leaks(text), [])

    def test_source_link(self):
        self.assertEqual(
            fork_issue.source_link("lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11",
                                   [167, 191]),
            "[`lib/common/scores.c:pcmk__add_scores`](https://github.com/ClusterLabs/pacemaker/"
            "blob/Pacemaker-2.1.11/lib/common/scores.c#L167-L191)")

    def test_committed_findings_make_clean_issues(self):
        inv = inventory.check(ROOT, None)
        for f in inv.findings:
            with self.subTest(finding=f.path.stem):
                title, body = fork_issue.issue_text(f)
                self.assertTrue(title.startswith(f"[{f.path.stem}] "))
                self.assertEqual(fork_issue.leaks(title + "\n" + body), [])

    def test_fork_issue_pattern(self):
        self.assertTrue(inventory.FORK_ISSUE.fullmatch(
            f"https://github.com/{inventory.FORK_REPO}/issues/1"))
        self.assertIsNone(inventory.FORK_ISSUE.fullmatch(
            "https://github.com/ClusterLabs/pacemaker/issues/1"))


if __name__ == "__main__":
    unittest.main()
