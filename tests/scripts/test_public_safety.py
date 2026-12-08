# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/check_public_safety.py and scripts/check_lean_hygiene.py.

Run with the other tests (see AGENTS.md, "Checks"). The positive examples are
assembled from pieces at run time, so that this file itself passes the public-safety check.
"""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import NamedTuple
from unittest import mock

from scripts import check_lean_hygiene as lh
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
PLAN_NAME = "curious-" + "churning-" + "eagle.md"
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
            "claude-plan-name": [PLAN_NAME],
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
            "lake env lean --run scripts/lean/CheckAxioms.lean",
        ]:
            with self.subTest(text=text):
                self.assertEqual(rules_hit(text), set())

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


class LeanHygiene(unittest.TestCase):
    def problems(self, path: str, src: str) -> list[str]:
        return lh.check(path, src)

    def test_forbidden_tokens(self) -> None:
        for token in ["sorry", "admit", "native_decide", "axiom foo : False"]:
            with self.subTest(token=token):
                self.assertTrue(self.problems("PcmkVerif/Proofs/X.lean", f"theorem t : True := by {token}\n"))
        self.assertTrue(self.problems("PcmkVerif/Model/X.lean", "@[implemented_by f] def g := 1\n"))
        self.assertTrue(self.problems("PcmkVerif/Model/X.lean", "unsafe def g := 1\n"))

    def test_comments_and_strings_ignored(self) -> None:
        src = '-- sorry\n/- admit /- nested sorry -/ -/\ndef s := "native_decide"\n'
        self.assertEqual(self.problems("PcmkVerif/Model/X.lean", src), [])

    def test_identifiers_containing_tokens(self) -> None:
        src = "def sorryCount := 1\ndef my_axiom_list := 2\ntheorem foo.admit' : True := trivial\n"
        self.assertEqual(self.problems("PcmkVerif/Model/X.lean", src), [])

    def test_partial_only_in_cli(self) -> None:
        src = "partial def loop : Nat → Nat := fun n => loop n\n"
        self.assertTrue(self.problems("PcmkVerif/Model/X.lean", src))
        self.assertEqual(self.problems("PcmkVerif/Cli/Main.lean", src), [])

    def test_layering(self) -> None:
        self.assertTrue(self.problems("PcmkVerif/Spec/X.lean", "import PcmkVerif.Model.Basic\n"))
        self.assertTrue(self.problems("PcmkVerif/Model/X.lean", "import PcmkVerif.Proofs.Basic\n"))
        self.assertTrue(self.problems("PcmkVerif.lean", "import PcmkVerif.Cli.Main\n"))
        self.assertEqual(self.problems("PcmkVerif/Model/X.lean", "import PcmkVerif.Spec.Basic\n"), [])
        self.assertEqual(self.problems("PcmkVerif/Proofs/X.lean", "import PcmkVerif.Model.Basic\n"), [])
