# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/setup_local.sh, run as a shell script on scratch repositories, and of
the pre-push hook's refusal of upstream URLs.

Nothing here connects anywhere: the push URLs are read with `git remote get-url --push`,
which applies the rewriting rules without pushing.
"""

from __future__ import annotations

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "setup_local.sh"
UPSTREAM_URLS = [
    "https://github.com/ClusterLabs/pacemaker.git",
    "https://github.com/clusterlabs/pacemaker",
    "git@github.com:ClusterLabs/pacemaker.git",
    "ssh://git@github.com/clusterlabs/pacemaker.git",
]


class SetupLocal(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / "work"
        self.env = {
            "PATH": os.environ["PATH"],
            "HOME": str(Path(self.tmp.name) / "home"),
            "USER": "qzxwvj",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        }
        self.git(Path(self.tmp.name), "init", "-q", "-b", "main", str(self.repo))
        self.git(self.repo, "remote", "add", "origin", "https://example.com/me/work.git")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def git(self, cwd: Path, *args: str) -> str:
        return subprocess.run(
            ["git", *args], cwd=cwd, env=self.env, check=True, capture_output=True, text=True
        ).stdout

    def setup_local(self) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["bash", str(SCRIPT)], cwd=self.repo, env=self.env, check=True, capture_output=True, text=True
        )

    def push_url(self, cwd: Path, url: str) -> str:
        self.git(cwd, "remote", "add", "probe", url)
        try:
            return self.git(cwd, "remote", "get-url", "--push", "probe").strip()
        finally:
            self.git(cwd, "remote", "remove", "probe")

    def state(self) -> tuple[str, str, str]:
        common = self.repo / ".git"
        return (
            self.git(self.repo, "config", "--list", "--local"),
            (common / "info" / "exclude").read_text(encoding="utf-8"),
            (common / "public-safety" / "denylist.txt").read_text(encoding="utf-8"),
        )

    def test_upstream_is_not_pushable(self) -> None:
        sub = self.repo / "upstream" / "pacemaker"
        self.git(self.repo, "init", "-q", str(sub))
        self.git(sub, "remote", "add", "origin", UPSTREAM_URLS[0])
        self.setup_local()
        for where in (self.repo, sub):
            for url in UPSTREAM_URLS:
                with self.subTest(where=where.name, url=url):
                    self.assertTrue(self.push_url(where, url).startswith("/dev/null/"))
        self.assertEqual(self.git(sub, "remote", "get-url", "--push", "origin").strip(), "no-push")
        # Other repositories keep their push URL.
        self.assertEqual(self.push_url(self.repo, "git@github.com:someone/pacemaker.git"),
                         "git@github.com:someone/pacemaker.git")
        self.assertEqual(self.git(self.repo, "remote", "get-url", "--push", "origin").strip(),
                         "https://example.com/me/work.git")

    def test_uninitialized_submodule_leaves_this_repository_alone(self) -> None:
        (self.repo / "upstream" / "pacemaker").mkdir(parents=True)
        self.setup_local()
        self.assertEqual(self.git(self.repo, "remote", "get-url", "--push", "origin").strip(),
                         "https://example.com/me/work.git")

    def test_idempotent(self) -> None:
        self.setup_local()
        first = self.state()
        self.setup_local()
        self.assertEqual(self.state(), first)
        self.assertEqual(self.git(self.repo, "config", "core.hooksPath").strip(), ".githooks")

    def test_denylist_skips_words_of_the_tracked_files(self) -> None:
        self.setup_local()
        denylist = (self.repo / ".git" / "public-safety" / "denylist.txt").read_text(encoding="utf-8")
        self.assertIn("qzxwvj", denylist.splitlines())

        other = self.repo / ".git" / "public-safety" / "denylist.txt"
        other.unlink()
        (self.repo / "README").write_text("Built on Qzxwvj 24.04.\n", encoding="utf-8")
        self.git(self.repo, "add", "README")
        result = self.setup_local()
        self.assertNotIn("qzxwvj", other.read_text(encoding="utf-8").splitlines())
        self.assertIn("not denylisted", result.stderr)


class PrePushHook(unittest.TestCase):
    def run_hook(self, url: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["bash", str(ROOT / ".githooks" / "pre-push"), "probe", url],
            cwd=ROOT, input="", capture_output=True, text=True, check=False,
        )

    def test_refuses_upstream_in_any_spelling(self) -> None:
        for url in [*UPSTREAM_URLS, "https://github.com/CLUSTERLABS/pacemaker"]:
            with self.subTest(url=url):
                result = self.run_hook(url)
                self.assertEqual(result.returncode, 1)
                self.assertIn("nothing is ever pushed to ClusterLabs", result.stderr)

    def test_other_urls_go_to_the_content_check(self) -> None:
        result = self.run_hook("git@github.com:someone/pacemaker-verification.git")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("0 commits to push", result.stdout)
