# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/check_public_safety.py.

Run with the other tests (see AGENTS.md, "Checks"). The positive examples are
assembled from pieces at run time, so that this file itself passes the public-safety check.
"""

from __future__ import annotations

import contextlib
import io
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import NamedTuple
from unittest import mock

from scripts import check_public_safety as ps

ROOT = Path(__file__).resolve().parents[2]


class Result(NamedTuple):
    returncode: int
    stdout: str
    stderr: str

# Pieces of positive examples.
HOME = "/" + "home/" + "alice/"
VAR_HOME = "/var" + "/home/" + "alice/"
MAC_HOME = "/" + "Users/" + "alice/"
PLAN_DIR = "~/.claude/" + "plans/"
PROJ_DIR = ".claude/" + "projects/"
PLAN_NAME = "plans/" + "curious-" + "churning-" + "eagle.md"
SESSION_PLAN_NAME = "curious-" + "churning-" + "eagle-of-" + "0123abcd-" + "4567-89ab-cdef-" + "0123456789ab.md"
IP = "192." + "168.1.20"
HOST = "build01." + "intern" + "al"
KEY = "-----BEGIN " + "OPENSSH PRIVATE KEY" + "-----"
GH_TOKEN = "gh" + "p_" + "a" * 36
AWS = "AK" + "IA" + "ABCDEFGHIJKLMNOP"
ANTHROPIC = "sk-" + "ant-" + "x" * 24
ASSIGN = "api_key" + ' = "' + "q" * 16 + '"'


def rules_hit(text: str, local: list[ps.Rule] | None = None) -> set[str]:
    scanner = ps.Scanner(local or [], [])
    scanner.scan_text("t", text)
    return {f.rule for f in scanner.findings}


class GenericRules(unittest.TestCase):
    def test_positive(self) -> None:
        cases = {
            "home-path": [HOME, VAR_HOME, MAC_HOME, "C:" + "\\" + "Users" + "\\bob"],
            "claude-local-state": [PLAN_DIR, PROJ_DIR],
            "claude-plan-name": [PLAN_NAME, SESSION_PLAN_NAME],
            "private-ipv4": [IP, "10." + "0.0.1", "172." + "20.3.4"],
            "internal-hostname": [HOST, "nas" + ".local", "pi" + ".lan"],
            "secret-private-key": [KEY],
            "secret-github-token": [GH_TOKEN],
            "secret-aws-key": [AWS],
            "secret-anthropic-key": [ANTHROPIC],
            "secret-assignment": [ASSIGN],
        }
        for rule, texts in cases.items():
            for text in texts:
                with self.subTest(rule=rule, text=text):
                    self.assertIn(rule, rules_hit(f"see {text} here"))

    def test_negative(self) -> None:
        for text in [
            "/usr/share/doc",
            "~/.elan/env",
            "settings" + ".local.json",
            "CLAUDE" + ".local.md",
            "version 10.1.2",
            "8.8.8.8",
            "172.32.0.1",
            "token = get_token()",
            "github.com/ClusterLabs/pacemaker",
            "lake env lean --run scripts/lean/CheckEnv.lean",
            "docs/load-testing-guide.md",
            "nas.local.example.com",
            "see ClusterLabs/pacemaker#12",  # only commit messages are checked for this
        ]:
            with self.subTest(text=text):
                self.assertEqual(rules_hit(text), set())

    def test_internal_hostname_ends_a_sentence(self) -> None:
        self.assertIn("internal-hostname", rules_hit("copied it to " + "nas" + ".local."))

    def test_upstream_reference_in_messages(self) -> None:
        for text in [
            "Fixes ClusterLabs/" + "pacemaker#3456",
            "see https://github.com/clusterlabs/" + "pacemaker/pull/12",
        ]:
            with self.subTest(text=text):
                scanner = ps.Scanner([], [])
                ps.scan_message_text(scanner, "m", f"Subject\n\n{text}\n")
                self.assertEqual({f.rule for f in scanner.findings}, {"upstream-reference"})
        scanner = ps.Scanner([], [])
        ps.scan_message_text(scanner, "m", "Pin https://github.com/ClusterLabs/pacemaker/blob/x/a.c\n")
        self.assertEqual(scanner.findings, [])

    def test_bare_plan_name_in_messages(self) -> None:
        bare = "snappy-" + "dancing-" + "otter.md"
        self.assertEqual(rules_hit(f"see {bare}"), set())  # files: an ordinary name
        scanner = ps.Scanner([], [])
        ps.scan_message_text(scanner, "m", f"Implement {bare}\n")
        self.assertEqual({f.rule for f in scanner.findings}, {"claude-plan-name"})

    def test_inline_waiver(self) -> None:
        waived = f"{IP}  # public-safety: allow private-ipv4 documentation example"
        self.assertEqual(rules_hit(waived), set())
        no_reason = f"{IP}  # public-safety: allow private-ipv4"
        self.assertIn("private-ipv4", rules_hit(no_reason))

    def test_secrets_cannot_be_waived(self) -> None:
        text = f"{GH_TOKEN}  # public-safety: allow secret-github-token test"
        self.assertIn("secret-github-token", rules_hit(text))

    def test_masking(self) -> None:
        self.assertEqual(ps.mask("abcdefgh"), "abc*****")
        self.assertEqual(ps.mask("abc"), "***")

    def test_own_sources_are_clean(self) -> None:
        for rel in ["scripts/check_public_safety.py", "tests/scripts/test_public_safety.py"]:
            with self.subTest(file=rel):
                self.assertEqual(rules_hit((ROOT / rel).read_text(encoding="utf-8")), set())


class LocalDenylist(unittest.TestCase):
    def test_literal_and_regex(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "denylist.txt"
            path.write_text("# comment\n\nSecretHost\nre:\\bXY-\\d+\\b\n", encoding="utf-8")
            local = ps.load_denylist(path)
        self.assertEqual(len(local), 2)
        self.assertTrue(rules_hit("on secrethost now", local))
        self.assertTrue(rules_hit("see XY-12", local))
        self.assertFalse(rules_hit("see XY-a", local))

    def test_local_entries_cannot_be_waived(self) -> None:
        local = [ps._rule("local-denylist:1", "zzz")]
        text = "zzz # public-safety: allow local-denylist reason"
        self.assertTrue(rules_hit(text, local))


class GitModes(unittest.TestCase):
    """Run the check's main as the hooks do, in a scratch repository."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        }
        self.git("init", "-q", "-b", "main")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def git(self, *args: str) -> str:
        return subprocess.run(
            ["git", *args], cwd=self.repo, env=self.env, check=True, capture_output=True, text=True
        ).stdout

    def run_check(self, *args: str, stdin: str = "") -> Result:
        out, err = io.StringIO(), io.StringIO()
        with (
            contextlib.chdir(self.repo),
            mock.patch.dict(os.environ, self.env, clear=True),
            mock.patch("sys.stdin", io.StringIO(stdin)),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            code = ps.main(list(args))
        return Result(code, out.getvalue(), err.getvalue())

    def write(self, name: str, text: str) -> None:
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def test_staged_and_tree(self) -> None:
        self.write("ok.txt", "nothing to see\n")
        self.git("add", "ok.txt")
        self.assertEqual(self.run_check("--staged").returncode, 0)
        self.write("bad.txt", f"build in {VAR_HOME}src\n")
        self.assertEqual(self.run_check("--tree").returncode, 1)
        self.assertEqual(self.run_check("--staged").returncode, 0)  # not staged yet
        self.git("add", "bad.txt")
        result = self.run_check("--staged")
        self.assertEqual(result.returncode, 1)
        self.assertIn("bad.txt (staged):1: [home-path]", result.stderr)
        self.assertNotIn("alice", result.stderr)  # masked

    def test_forbidden_file_name(self) -> None:
        self.write("CLAUDE" + ".local.md", "notes\n")
        self.git("add", "-A")
        result = self.run_check("--staged")
        self.assertEqual(result.returncode, 1)
        self.assertIn("forbidden-file", result.stderr)

    def test_large_file_not_read(self) -> None:
        (self.repo / "big.bin").write_bytes(b"\0" * (ps.MAX_BLOB_BYTES + 1))
        self.git("add", "big.bin")
        result = self.run_check("--staged")
        self.assertIn("large-file", result.stderr)
        allow = "big.bin large-file test fixture\n"
        self.write(".public-safety-allow", allow)
        self.git("add", ".public-safety-allow")
        self.assertEqual(self.run_check("--staged").returncode, 0)

    def test_message_relative_to_a_subdirectory(self) -> None:
        self.write("sub/msg", f"Add a check\n\nTested on {IP}\n")
        out, err = io.StringIO(), io.StringIO()
        with (
            contextlib.chdir(self.repo / "sub"),
            mock.patch.dict(os.environ, self.env, clear=True),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            self.assertEqual(ps.main(["--message", "msg"]), 1)
        self.assertIn("private-ipv4", err.getvalue())

    def test_message_skips_comments(self) -> None:
        self.write("msg", f"Add a check\n\n# {IP} is only in a comment\n")
        self.assertEqual(self.run_check("--message", "msg").returncode, 0)
        self.write("msg", f"Add a check\n\nTested on {IP}\n")
        self.assertEqual(self.run_check("--message", "msg").returncode, 1)

    def test_local_denylist(self) -> None:
        common = Path(self.git("rev-parse", "--absolute-git-dir").strip())
        (common / "public-safety").mkdir()
        (common / "public-safety" / "denylist.txt").write_text("MyLab\n", encoding="utf-8")
        self.write("note.txt", "ran it in mylab yesterday\n")
        self.assertEqual(self.run_check("--tree").returncode, 1)
        self.assertEqual(self.run_check("--tree", "--no-local").returncode, 0)

    def test_history_and_push(self) -> None:
        self.write("a.txt", "fine\n")
        self.git("add", "a.txt")
        self.git("commit", "-q", "-m", "first")
        self.assertEqual(self.run_check("--history").returncode, 0)
        self.write("a.txt", f"server {HOST}\n")
        self.git("commit", "-q", "-am", "second")
        head = self.git("rev-parse", "HEAD").strip()
        self.assertEqual(self.run_check("--history").returncode, 1)
        push = f"refs/heads/main {head} refs/heads/main {'0' * 40}\n"
        result = self.run_check("--push", stdin=push)
        self.assertEqual(result.returncode, 1)
        self.assertIn("internal-hostname", result.stderr)
        first = self.git("rev-parse", "HEAD~1").strip()
        self.git("commit", "-q", "--amend", "-m", f"second, see {IP}")
        head = self.git("rev-parse", "HEAD").strip()
        result = self.run_check("--push", stdin=f"refs/heads/main {head} refs/heads/main {first}\n")
        self.assertIn("message:1: [private-ipv4]", result.stderr)

    def start_merge(self, side_text: str = "side\n") -> None:
        """Branches main and side that both changed a.txt, and a merge of side left open."""
        self.write("a.txt", "base\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")
        self.git("checkout", "-q", "-b", "side")
        self.write("a.txt", "from side\n")
        self.write("side.txt", side_text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "side")
        self.git("checkout", "-q", "main")
        self.write("a.txt", "from main\n")
        self.git("commit", "-q", "-am", "main")
        with self.assertRaises(subprocess.CalledProcessError):  # a.txt conflicts
            self.git("merge", "-q", "--no-commit", "side")

    def test_content_a_merge_introduces(self) -> None:
        """A conflict's resolution and a file added during the merge are in no parent."""
        self.start_merge()
        self.write("a.txt", f"server {HOST}\n")
        self.write("added.txt", f"server {IP}\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "merge")
        head = self.git("rev-parse", "HEAD").strip()
        main = self.git("rev-parse", "HEAD^1").strip()
        push = f"refs/heads/main {head} refs/heads/main {main}\n"
        for result in (self.run_check("--history"), self.run_check("--push", stdin=push)):
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"commit {head[:12]}:a.txt:1: [internal-hostname]", result.stderr)
            self.assertIn(f"commit {head[:12]}:added.txt:1: [private-ipv4]", result.stderr)

    def test_merge_does_not_repeat_its_parents(self) -> None:
        """What a parent holds is that parent's finding, not the merge's as well."""
        self.start_merge(side_text=f"server {HOST}\n")
        self.write("a.txt", "resolved\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "merge")
        side = self.git("rev-parse", "side").strip()
        result = self.run_check("--history")
        self.assertIn(f"commit {side[:12]}:side.txt:1: [internal-hostname]", result.stderr)
        self.assertIn("FAILED (1 findings in 4 commits", result.stderr)

    def test_merge_of_three_parents(self) -> None:
        self.write("a.txt", "base\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")
        tree = self.git("rev-parse", "HEAD^{tree}").strip()
        parents = [self.git("commit-tree", tree, "-p", "HEAD", "-m", m).strip() for m in "xyz"]
        self.write("a.txt", f"server {HOST}\n")
        self.git("add", "-A")
        tree = self.git("write-tree").strip()
        args = [arg for parent in parents for arg in ("-p", parent)]
        merge = self.git("commit-tree", tree, *args, "-m", "merge").strip()
        self.git("reset", "-q", "--hard", merge)
        result = self.run_check("--history")
        self.assertIn(f"commit {merge[:12]}:a.txt:1: [internal-hostname]", result.stderr)
        self.assertIn("FAILED (1 findings in 5 commits", result.stderr)

    def test_symlink_replaced_by_a_file(self) -> None:
        """git reports a change of type (T), not a modification; the content is new."""
        (self.repo / "a.txt").symlink_to("elsewhere")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "link")
        (self.repo / "a.txt").unlink()
        self.write("a.txt", f"server {HOST}\n")
        self.git("add", "-A")
        result = self.run_check("--staged")
        self.assertIn("a.txt (staged):1: [internal-hostname]", result.stderr)
        self.git("commit", "-q", "-m", "file")
        result = self.run_check("--history")
        self.assertEqual(result.returncode, 1)
        self.assertIn(":a.txt:1: [internal-hostname]", result.stderr)

    @unittest.skipUnless(shutil.which("ssh-keygen"), "needs ssh-keygen to sign a commit")
    def test_signed_commits_with_show_signature(self) -> None:
        """log.showSignature puts the signature check before a signed commit's record."""
        key = self.repo / "key"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)], check=True)
        self.git("config", "gpg.format", "ssh")
        self.git("config", "user.signingkey", f"{key}.pub")
        self.git("config", "log.showSignature", "true")
        self.write("a.txt", "fine\n")
        self.git("add", "a.txt")
        self.git("commit", "-q", "-S", "-m", "signed")
        result = self.run_check("--history")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("1 commits", result.stdout)

    def test_push_of_a_new_branch_by_remote(self) -> None:
        """A new branch sends what the named remote lacks, even if another remote has it."""
        for name in ("origin", "other"):
            self.git("init", "-q", "--bare", str(self.repo / f"{name}.git"))
            self.git("remote", "add", name, str(self.repo / f"{name}.git"))
        self.write("a.txt", f"server {HOST}\n")
        self.git("add", "a.txt")
        self.git("commit", "-q", "-m", "first")
        self.git("push", "-q", "other", "main")
        head = self.git("rev-parse", "HEAD").strip()
        push = f"refs/heads/main {head} refs/heads/main {'0' * 40}\n"
        self.assertEqual(self.run_check("--push", stdin=push).returncode, 0)  # some remote has it
        self.assertEqual(self.run_check("--push", "--remote", "other", stdin=push).returncode, 0)
        result = self.run_check("--push", "--remote", "origin", stdin=push)
        self.assertEqual(result.returncode, 1)
        self.assertIn("internal-hostname", result.stderr)
        url = str(self.repo / "origin.git")  # a URL: no remote-tracking branches to trust
        self.assertEqual(self.run_check("--push", "--remote", url, stdin=push).returncode, 1)

    def test_remote_needs_push(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            self.run_check("--tree", "--remote", "origin")

    def test_missing_object(self) -> None:
        with contextlib.chdir(self.repo), ps.Objects() as objects, self.assertRaises(RuntimeError):
            objects.read("0" * 40)
