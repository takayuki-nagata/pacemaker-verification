#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Check that what the repository would publish holds nothing unfit for a public repository.

Run it with `python3 -I` from anywhere inside the work tree. Modes (one per run):

  --tree            tracked files and untracked files that are not ignored (the work tree)
  --staged          the staged version of every added or modified file (pre-commit hook)
  --message FILE    a commit message (commit-msg hook); lines starting with '#' are skipped
  --push            the commits a push would send, read from the pre-push hook's stdin
  --history         every commit reachable from any ref (content, messages, identities)

Two sets of rules apply:

* the generic rules below, which live in the repository and also run in CI; and
* the local denylist, `<git common dir>/public-safety/denylist.txt`, which is never
  committed and holds environment-specific strings. One entry per line: a literal string
  (matched case-insensitively) or `re:<regular expression>`; `#` starts a comment.

A line may carry `public-safety: allow <rule> <reason>` to waive one generic rule on that
line; secrets and the local denylist cannot be waived. `.public-safety-allow` waives a rule
for whole files: one `<glob> <rule> <reason>` per line.

The matched text is printed masked, so that the report itself leaks as little as possible.
Exit status: 0 when nothing is found, 1 when something is, 2 on usage or git errors.
"""

from __future__ import annotations

import argparse
import fnmatch
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

MAX_BLOB_BYTES = 1024 * 1024
ZERO_SHA = "0" * 40

# Rules whose findings cannot be waived by a comment in the scanned text itself.
UNWAIVABLE_PREFIXES = ("secret-", "local-denylist")


@dataclass(frozen=True)
class Rule:
    name: str
    pattern: re.Pattern[str]


def _rule(name: str, regex: str, flags: int = 0) -> Rule:
    return Rule(name, re.compile(regex, flags))


# Each regular expression is written so that its own source text does not match it (for
# example `project[s]` instead of `projects`), so this file passes its own check.
GENERIC_RULES: tuple[Rule, ...] = (
    _rule("home-path", r"(?<![\w.~])/(?:var/)?home/[A-Za-z0-9._-]+/"),
    _rule("home-path", r"(?<![\w.])/User[s]/[A-Za-z0-9._ -]+/"),
    _rule("home-path", r"\b[A-Za-z]:\\User[s]\\"),
    _rule("claude-local-state", r"\.claude[/\\](?:plan[s]|project[s])[/\\]"),
    _rule("claude-plan-name", r"\b[a-z]+-[a-z]+ing-[a-z]+(?:-of-[0-9a-f-]{36})?\.m[d]\b"),
    _rule(
        "private-ipv4",
        r"(?<![\d.])(?:10\.\d{1,3}|192\.168|172\.(?:1[6-9]|2\d|3[01]))\.\d{1,3}\.\d{1,3}(?![\d.])",
    ),
    _rule(
        "internal-hostname",
        r"\b[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.(?:loca[l]|la[n]|interna[l]|cor[p]|home\.arp[a])(?![\w.-])",
    ),
    _rule("secret-private-key", r"-----BEGIN (?:[A-Z0-9]+ )*PRIVATE KE[Y]-----"),
    _rule("secret-github-token", r"\b(?:gh[pousr]_[A-Za-z0-9]{36,}|github_pat_[A-Za-z0-9_]{50,})\b"),
    _rule("secret-aws-key", r"\bAKIA[0-9A-Z]{16}\b"),
    _rule("secret-slack-token", r"\bxox[abposr]-[A-Za-z0-9-]{10,}"),
    _rule("secret-anthropic-key", r"\bsk-ant-[A-Za-z0-9_-]{20,}"),
    _rule(
        "secret-assignment",
        r"""(?i)\b(?:api[_-]?key|secret|passw(?:or)?d|token)\s*[:=]\s*['"][^'"\s]{12,}['"]""",
    ),
)

# Files that must never be published, whatever they hold.
FORBIDDEN_FILES: tuple[str, ...] = (
    ".env",
    ".env.*",
    "*.pem",
    "*.key",
    "*.p12",
    "id_rsa*",
    "id_ed25519*",
    "settings.local.json",
    "CLAUDE.local.md",
)

ALLOW_MARK = re.compile(r"public-safety:\s*allow\s+([a-z0-9-]+)\s+\S")


@dataclass(frozen=True)
class Finding:
    where: str
    rule: str
    text: str

    def render(self) -> str:
        return f"{self.where}: [{self.rule}] {mask(self.text)}"


def mask(text: str) -> str:
    text = text.strip()
    if len(text) <= 4:
        return "*" * len(text)
    return text[:3] + "*" * (len(text) - 3)


def git(*args: str, input_bytes: bytes | None = None) -> bytes:
    proc = subprocess.run(
        ["git", *args], input=input_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    )
    if proc.returncode != 0:
        err = proc.stderr.decode(errors="replace").strip()
        raise RuntimeError(f"git {' '.join(args)}: {err}")
    return proc.stdout


def load_denylist(path: Path) -> list[Rule]:
    rules: list[Rule] = []
    if not path.is_file():
        return rules
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        entry = raw.strip()
        if not entry or entry.startswith("#"):
            continue
        name = f"local-denylist:{lineno}"
        if entry.startswith("re:"):
            rules.append(_rule(name, entry[3:]))
        else:
            rules.append(_rule(name, re.escape(entry), re.IGNORECASE))
    return rules


def load_file_allows(root: Path) -> list[tuple[str, str]]:
    path = root / ".public-safety-allow"
    allows: list[tuple[str, str]] = []
    if not path.is_file():
        return allows
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 2)
        if len(parts) < 3:
            raise ValueError(f".public-safety-allow: need '<glob> <rule> <reason>': {line}")
        allows.append((parts[0], parts[1]))
    return allows


class Scanner:
    def __init__(self, local_rules: list[Rule], file_allows: list[tuple[str, str]]):
        self.local_rules = local_rules
        self.file_allows = file_allows
        self.findings: list[Finding] = []

    def _waived_for_file(self, path: str | None, rule: str) -> bool:
        if path is None or rule.startswith(UNWAIVABLE_PREFIXES):
            return False
        return any(
            fnmatch.fnmatch(path, glob) and rule.split(":")[0] == allowed
            for glob, allowed in self.file_allows
        )

    def scan_text(self, label: str, text: str, path: str | None = None) -> None:
        for lineno, line in enumerate(text.splitlines(), 1):
            waived = set(ALLOW_MARK.findall(line))
            for rule in (*GENERIC_RULES, *self.local_rules):
                for m in rule.pattern.finditer(line):
                    if rule.name in waived and not rule.name.startswith(UNWAIVABLE_PREFIXES):
                        continue
                    if self._waived_for_file(path, rule.name):
                        continue
                    self.findings.append(Finding(f"{label}:{lineno}", rule.name, m.group(0)))

    def scan_path_name(self, label: str, path: str) -> None:
        base = path.rsplit("/", 1)[-1]
        if any(fnmatch.fnmatch(base, pat) for pat in FORBIDDEN_FILES):
            self.findings.append(Finding(label, "forbidden-file", base))
        # The path itself may carry environment-specific names.
        self.scan_text(f"{label} (path)", path, path)

    def scan_large(self, label: str, path: str, size: int) -> None:
        """A file too large to read: only the name and size rules apply."""
        self.scan_path_name(label, path)
        if not self._waived_for_file(path, "large-file"):
            self.findings.append(Finding(label, "large-file", f"{size} bytes"))

    def scan_blob(self, label: str, path: str, data: bytes) -> None:
        self.scan_path_name(label, path)
        if b"\0" in data[:8192]:
            return  # binary: only the name and size rules apply
        self.scan_text(label, data.decode("utf-8", errors="replace"), path)


def is_gitlink(mode: str) -> bool:
    return mode == "160000"


def scan_tree(scanner: Scanner, root: Path) -> None:
    gitlinks = set()
    for entry in git("ls-files", "-s", "-z").split(b"\0"):
        if entry and is_gitlink(entry.split(b" ", 1)[0].decode()):
            gitlinks.add(entry.split(b"\t", 1)[1].decode())
    out = git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    for raw in sorted(set(out.split(b"\0"))):
        path = raw.decode()
        if not path or path in gitlinks:
            continue
        full = root / path
        if full.is_file() and not full.is_symlink():
            size = full.stat().st_size
            if size > MAX_BLOB_BYTES:
                scanner.scan_large(path, path, size)
            else:
                scanner.scan_blob(path, path, full.read_bytes())
        else:
            scanner.scan_path_name(path, path)


def staged_entries() -> list[tuple[str, str, str]]:
    """(mode, blob sha, path) of every staged file that is added, copied or modified."""
    out = git("diff", "--cached", "--raw", "-z", "--no-renames", "--diff-filter=ACM")
    fields = out.split(b"\0")
    entries = []
    for i in range(0, len(fields) - 1, 2):
        meta, path = fields[i].decode(), fields[i + 1].decode()
        _, new_mode, _, new_sha, _ = meta.lstrip(":").split(" ")
        entries.append((new_mode, new_sha, path))
    return entries


def scan_object(scanner: Scanner, label: str, path: str, sha: str) -> None:
    """Scan a blob of the object store, without loading it when it is too large."""
    size = int(git("cat-file", "-s", sha).decode())
    if size > MAX_BLOB_BYTES:
        scanner.scan_large(label, path, size)
    else:
        scanner.scan_blob(label, path, git("cat-file", "blob", sha))


def scan_staged(scanner: Scanner) -> None:
    for mode, sha, path in staged_entries():
        if is_gitlink(mode):
            scanner.scan_path_name(f"{path} (staged)", path)
            continue
        scan_object(scanner, f"{path} (staged)", path, sha)


def scan_message_text(scanner: Scanner, label: str, text: str) -> None:
    kept = []
    for line in text.splitlines():
        if line.startswith("# ------------------------ >8"):
            break  # `git commit -v` diff follows
        kept.append("" if line.startswith("#") else line)
    scanner.scan_text(label, "\n".join(kept))


def scan_commits(scanner: Scanner, revs: list[str]) -> int:
    commits = [c for c in git("rev-list", *revs).decode().split() if c]
    for sha in commits:
        short = sha[:12]
        ident = git("show", "-s", "--format=%an <%ae>%n%cn <%ce>", sha).decode()
        # Identities are checked against the local denylist only: the commit e-mail is a
        # deliberate choice of the maintainer, not an accident.
        for line in ident.splitlines():
            for rule in scanner.local_rules:
                for m in rule.pattern.finditer(line):
                    scanner.findings.append(Finding(f"commit {short} identity", rule.name, m.group(0)))
        scan_message_text(scanner, f"commit {short} message", git("show", "-s", "--format=%B", sha).decode())
        out = git("diff-tree", "-r", "-z", "--root", "--no-commit-id", "--no-renames", "--diff-filter=ACM", sha)
        fields = out.split(b"\0")
        for i in range(0, len(fields) - 1, 2):
            meta, path = fields[i].decode(), fields[i + 1].decode()
            _, new_mode, _, new_sha, _ = meta.lstrip(":").split(" ")
            label = f"commit {short}:{path}"
            if is_gitlink(new_mode):
                scanner.scan_path_name(label, path)
            else:
                scan_object(scanner, label, path, new_sha)
    return len(commits)


def push_revs(stdin_text: str) -> list[list[str]]:
    ranges = []
    for line in stdin_text.splitlines():
        parts = line.split()
        if len(parts) != 4:
            continue
        _, local_sha, _, remote_sha = parts
        if local_sha == ZERO_SHA:
            continue  # branch deletion: nothing is sent
        if remote_sha == ZERO_SHA:
            ranges.append([local_sha, "--not", "--remotes"])
        else:
            ranges.append([f"{remote_sha}..{local_sha}"])
    return ranges


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--tree", action="store_true")
    mode.add_argument("--staged", action="store_true")
    mode.add_argument("--message", metavar="FILE")
    mode.add_argument("--push", action="store_true")
    mode.add_argument("--history", action="store_true")
    parser.add_argument(
        "--no-local", action="store_true", help="ignore the local denylist (what CI sees)"
    )
    args = parser.parse_args(argv)

    try:
        root = Path(git("rev-parse", "--show-toplevel").decode().strip())
        common = Path(git("rev-parse", "--git-common-dir").decode().strip())
        if not common.is_absolute():
            common = Path.cwd() / common
        os.chdir(root)
        local_rules = [] if args.no_local else load_denylist(common / "public-safety" / "denylist.txt")
        scanner = Scanner(local_rules, load_file_allows(root))
        what = ""
        if args.tree:
            scan_tree(scanner, root)
            what = "work tree"
        elif args.staged:
            scan_staged(scanner)
            what = "staged files"
        elif args.message:
            scan_message_text(scanner, "commit message", Path(args.message).read_text(encoding="utf-8"))
            what = "commit message"
        elif args.push:
            count = sum(scan_commits(scanner, revs) for revs in push_revs(sys.stdin.read()))
            what = f"{count} commits to push"
        elif args.history:
            count = scan_commits(scanner, ["--all"]) if git("rev-parse", "--all").strip() else 0
            what = f"{count} commits"
    except (RuntimeError, ValueError, OSError) as e:
        print(f"public-safety: error: {e}", file=sys.stderr)
        return 2

    source = "generic rules only" if args.no_local else f"generic rules + {len(local_rules)} local entries"
    if not scanner.findings:
        print(f"public-safety: OK ({what}; {source})")
        return 0
    for f in scanner.findings:
        print(f"public-safety: {f.render()}", file=sys.stderr)
    print(
        f"public-safety: FAILED ({len(scanner.findings)} findings in {what}; {source}). "
        "Remove the text, or waive a generic rule with a reason (see the module docstring).",
        file=sys.stderr,
    )
    return 1


if __name__ == "__main__":
    sys.exit(main())
