# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/guard_upstream.py, the hook that keeps tools from writing upstream."""

import importlib.util
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "guard_upstream.py"
spec = importlib.util.spec_from_file_location("guard_upstream", SCRIPT)
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)


def bash(command: str, cwd: str = "/work") -> dict:
    return {"tool_name": "Bash", "cwd": cwd, "tool_input": {"command": command}}


BLOCKED = [
    bash("gh issue create --title x --body y"),
    bash("gh issue comment 12 --body y"),
    bash("gh issue create -R ClusterLabs/pacemaker --title x"),
    bash("gh issue create --repo=ClusterLabs/pacemaker --title x"),
    bash("cd upstream/pacemaker && gh pr create --fill"),
    bash("GH_TOKEN=t gh pr comment 3 --body x"),
    bash("gh release create v1"),
    bash("gh api repos/ClusterLabs/pacemaker/issues -f title=x"),
    bash("gh api --method POST repos/ClusterLabs/pacemaker/issues/1/comments"),
    bash("gh api graphql -f query='mutation { addComment(input: {}) { clientMutationId } }'"),
    bash("cd upstream/pacemaker && git push origin HEAD"),
    bash("git -C upstream/pacemaker push"),
    bash("git push", cwd="/work/upstream/pacemaker"),
    bash("git push https://github.com/ClusterLabs/pacemaker.git main"),
    bash("curl -X POST https://api.github.com/repos/ClusterLabs/pacemaker/issues"),
    bash("curl -d '{}' https://api.github.com/repos/clusterlabs/pacemaker/issues"),
    {"tool_name": "mcp__github__create_issue",
     "tool_input": {"owner": "ClusterLabs", "repo": "pacemaker", "title": "x"}},
    {"tool_name": "mcp__github__add_issue_comment",
     "tool_input": {"owner": "clusterlabs", "repo": "pacemaker", "issue_number": 1}},
]

ALLOWED = [
    bash("gh issue create --repo takayuki-nagata/pacemaker --title x --body-file f"),
    bash("gh issue create -R https://github.com/takayuki-nagata/pacemaker --title x"),
    bash("gh issue list"),
    bash("gh issue view 3 --repo ClusterLabs/pacemaker"),
    bash("gh pr list --repo ClusterLabs/pacemaker"),
    bash("gh api repos/ClusterLabs/pacemaker/commits/main"),
    bash("gh api -X PATCH repos/takayuki-nagata/pacemaker -F has_issues=true"),
    bash("git push origin main"),
    bash("git -C upstream/pacemaker log -1"),
    bash("curl -s https://api.github.com/repos/ClusterLabs/pacemaker"),
    bash("echo gh issue create"),
    {"tool_name": "mcp__github__get_issue",
     "tool_input": {"owner": "ClusterLabs", "repo": "pacemaker", "issue_number": 1}},
    {"tool_name": "mcp__github__create_issue",
     "tool_input": {"owner": "takayuki-nagata", "repo": "pacemaker", "title": "x"}},
    {"tool_name": "Read", "tool_input": {"file_path": "x"}},
]


class GuardTest(unittest.TestCase):
    def test_blocked(self):
        for payload in BLOCKED:
            with self.subTest(payload=payload):
                self.assertIsNotNone(guard.decide(payload))

    def test_allowed(self):
        for payload in ALLOWED:
            with self.subTest(payload=payload):
                self.assertIsNone(guard.decide(payload))

    def test_exit_codes(self):
        def run(stdin: str) -> int:
            return subprocess.run([sys.executable, "-I", str(SCRIPT)], input=stdin,
                                  capture_output=True, text=True).returncode
        self.assertEqual(run(json.dumps(BLOCKED[0])), 2)
        self.assertEqual(run(json.dumps(ALLOWED[0])), 0)
        self.assertEqual(run("not json"), 2)


if __name__ == "__main__":
    unittest.main()
