# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/guard.py, the Claude Code hook that stops obvious slips in shell commands."""

from __future__ import annotations

import contextlib
import io
import json
import unittest
from typing import Any
from unittest import mock

from scripts import guard

FORK_REPO = "takayuki-nagata/pacemaker"
PROJECT_REPO = "takayuki-nagata/pacemaker-verification"


def bash(command: str) -> dict[str, Any]:
    return {"tool_name": "Bash", "cwd": "/work", "tool_input": {"command": command}}


DENIED = [
    "git commit --no-verify -m x",
    "git commit --no-veri -m x",
    "git push --no-verify origin main",
    "git -C sub commit -n -m x",
    "git commit -anm x",
    "make && git commit -n",
    "(cd sub; git commit -n)",
    "GIT_EDITOR=true git commit -n",
    "rm -rf .git",
    "rm .git/index",
    "mv sub/.git/config /tmp/x",
    "gh issue create --title x --body y",
    "gh issue comment 12 --body y",
    "gh issue create -R ClusterLabs/pacemaker --title x",
    "gh issue create --repo=ClusterLabs/pacemaker --title x",
    "cd upstream/pacemaker && gh pr create --fill",
    "GH_TOKEN=t gh pr comment 3 --body x",
    "gh release create v1",
    f"gh issue create --repo {FORK_REPO} --title x --body 'thanks @someone'",
    f"gh issue comment 1 --repo {FORK_REPO} --body 'see ClusterLabs/pacemaker#3'",
    "gh api repos/ClusterLabs/pacemaker/issues -f title=x",
    "gh api --method POST repos/ClusterLabs/pacemaker/issues/1/comments",
    "gh api graphql -f query='mutation { addComment(input: {}) { clientMutationId } }'",
    "echo ok\ngit commit -n -m x",
    "# commit without the hooks\ngit commit -n -m x",
    "echo hi # note\nrm -rf .git",
    "git commit -m fix#12 && git commit -n",
    "git commit \\\n  -n -m x",
    "cat > f <<'EOF'\nIt doesn't work\nEOF\ngit commit -n -m x",
    "gh repo edit --description x",
    f"gh repo edit --description x {PROJECT_REPO}",
    "gh repo edit ClusterLabs/pacemaker --description x",
    "gh repo edit someone/other --add-topic x",
    f"gh repo edit {PROJECT_REPO}-old --add-topic x",
    f"gh repo edit --repo {PROJECT_REPO}x --add-topic x",
    f"gh repo edit {PROJECT_REPO} --description 'a model of ClusterLabs code'",
    f"gh repo delete {PROJECT_REPO} --yes",
    f"gh repo rename -R {PROJECT_REPO} other",
    f"gh issue create --repo {PROJECT_REPO} --title x",
    "gh issue -R ClusterLabs/pacemaker create -t x",
    "gh pr --repo ClusterLabs/pacemaker create --fill",
    f"gh issue -R {PROJECT_REPO} create -t x",
    "gh label -R someone/other create x",
    "gh issue --repo=ClusterLabs/pacemaker create -t x",
    f"gh issue -R {FORK_REPO} -R someone/other create -t x",
    f"gh issue create --repo {FORK_REPO} --repo=someone/other -t x",
    f"gh issue create -R {FORK_REPO} -Rsomeone/other -t x",
    f"gh issue create -R {FORK_REPO} -R=someone/other -t x",
    f"gh issue create -R {FORK_REPO} -R {FORK_REPO} -t x",
    f"gh repo edit {PROJECT_REPO} --repo someone/other --add-topic x",
    "gh issue create -Rsomeone/other -t x",
    "gh api -X GET -X POST repos/ClusterLabs/pacemaker/issues -f title=x",
    "gh api --method=GET -XPOST repos/ClusterLabs/pacemaker/issues/1/comments",
    f"gh pr merge 1 -R {FORK_REPO} -sR someone/other",
    f"gh issue comment 1 -R {FORK_REPO} -eRsomeone/other",
    "gh api -iX POST repos/ClusterLabs/pacemaker/issues/1/lock",
    "gh api -X GET -iXPOST repos/ClusterLabs/pacemaker/issues/1/lock",
    "gh api repos/ClusterLabs/pacemaker/issues -ftitle=x",
    "gh api repos/ClusterLabs/pacemaker/issues -iFtitle=x",
    "gh api -X POST repos/{owner}/{repo}/issues -f title=x",
    "gh api repos/{owner}/{repo}/issues -f title=x",
    "gh issue create -t x -R",
]

ASKED = [
    "git config core.hooksPath /dev/null",
    "git -c core.hooksPath=/dev/null commit -m x",
    "git commit-tree HEAD^{tree} -m x",
    "git config --unset core.hooksPath",
    "git config set core.hooksPath x",
]

ALLOWED = [
    f"gh issue create --repo {FORK_REPO} --title x --body-file f",
    f"gh issue create -R https://github.com/{FORK_REPO} --title x",
    "gh issue list",
    "gh issue view 3 --repo ClusterLabs/pacemaker",
    "gh pr list --repo ClusterLabs/pacemaker",
    "gh api repos/ClusterLabs/pacemaker/commits/main",
    f"gh api -X PATCH repos/{FORK_REPO} -F has_issues=true",
    "git commit -m 'no verification needed'",
    "git commit -m nothing",
    "git commit -F msg.txt",
    "git log -n 3",
    "git -C upstream/pacemaker log -1",
    "rm -rf .lake/build",
    "rm .gitignore.orig",
    "echo git commit -n",
    "echo gh issue create",
    "ls -la",
    "git config --get core.hooksPath",
    "git log -S hooksPath",
    "git config core.hooksPath",
    "git config --get-regexp hookspath",
    "git commit -m 'Remove the core.hooksPath override'",
    "git commit -m 'unbalanced",
    "cat > f <<'EOF'\nIt doesn't work\nEOF",
    "git commit -F - <<'EOF'\nDon't skip\nEOF",
    "# a comment\nls",
    "gh api -X GET search/issues -f q='repo:ClusterLabs/pacemaker crm_simulate'",
    "gh api --method GET repos/ClusterLabs/pacemaker/pulls -F per_page=100",
    f"gh issue create \\\n  --repo {FORK_REPO} --title x --body-file f",
    f"gh repo edit {PROJECT_REPO} --add-topic lean4 --description x",
    f"gh repo edit https://github.com/{PROJECT_REPO}/ --homepage x",
    f"gh repo edit {PROJECT_REPO.upper()} --add-topic x",
    f"gh repo edit {FORK_REPO} --enable-issues",
    "gh repo view ClusterLabs/pacemaker",
    f"gh issue -R {FORK_REPO} create -t x",
    "gh issue -R ClusterLabs/pacemaker list",
    "gh issue --repo ClusterLabs/pacemaker view 3",
    "gh issue -R",
    f"gh issue create -R{FORK_REPO} -t x",
    "gh api -XGET repos/ClusterLabs/pacemaker/pulls -F per_page=100",
    "gh api repos/{owner}/{repo}/pulls",
    f"gh api -X PATCH repos/{FORK_REPO} --field=has_wiki=false",
    f"gh pr merge 1 -sR {FORK_REPO}",
    "gh api graphql -F owner='{owner}' -F name='{repo}' -f query='query($owner:String!,"
    "$name:String!){repository(owner:$owner,name:$name){id}}'",
]


class GuardTest(unittest.TestCase):
    def test_denied(self) -> None:
        for command in DENIED:
            with self.subTest(command=command):
                self.assertEqual((guard.decide(bash(command)) or ("none",))[0], "deny")

    def test_asked(self) -> None:
        for command in ASKED:
            with self.subTest(command=command):
                self.assertEqual((guard.decide(bash(command)) or ("none",))[0], "ask")

    def test_allowed(self) -> None:
        for command in ALLOWED:
            with self.subTest(command=command):
                self.assertIsNone(guard.decide(bash(command)))

    def test_reasons(self) -> None:
        """Each rule answers for its own case, not another rule."""
        cases = {
            "rm -rf .git": ".git directory",
            "git push --no-verify origin main": "--no-verify",
            "git -C sub commit -n -m x": "commit -n",
            "gh issue create --title x": "only write to the fork",
            "gh issue -R ClusterLabs/pacemaker create -t x": "gh issue create may only write",
            "gh repo edit --description x": "fork or this repository",
            f"gh issue -R {FORK_REPO} -R someone/other create -t x": "more than once",
            f"gh issue create --repo {FORK_REPO} --body '@someone'": "@mention",
            "gh api repos/ClusterLabs/pacemaker/issues -f title=x": "write to the upstream",
            "gh api repos/{owner}/{repo}/issues -f title=x": "{owner}/{repo}",
            "git -c core.hooksPath=/dev/null commit -m x": "core.hooksPath",
            "git config core.hooksPath /dev/null": "core.hooksPath",
        }
        for command, reason in cases.items():
            with self.subTest(command=command):
                self.assertIn(reason, (guard.decide(bash(command)) or ("", ""))[1])

    def test_other_tools(self) -> None:
        self.assertIsNone(guard.decide({"tool_name": "Read", "tool_input": {"file_path": ".git/x"}}))

    def run_main(self, stdin: str) -> tuple[int, str]:
        out = io.StringIO()
        with mock.patch("sys.stdin", io.StringIO(stdin)), contextlib.redirect_stdout(out):
            code = guard.main()
        return code, out.getvalue()

    def test_main_output(self) -> None:
        code, out = self.run_main(json.dumps(bash("git commit -n")))
        self.assertEqual(code, 0)
        decision = json.loads(out)["hookSpecificOutput"]
        self.assertEqual(decision["hookEventName"], "PreToolUse")
        self.assertEqual(decision["permissionDecision"], "deny")
        self.assertIn("hooks", decision["permissionDecisionReason"])
        self.assertEqual(self.run_main(json.dumps(bash("ls"))), (0, ""))

    def test_errors_ask(self) -> None:
        for stdin in ("not json", "[]", json.dumps({"tool_name": "Bash", "tool_input": "x"})):
            with self.subTest(stdin=stdin):
                code, out = self.run_main(stdin)
                self.assertEqual(code, 0)
                self.assertEqual(json.loads(out)["hookSpecificOutput"]["permissionDecision"], "ask")
