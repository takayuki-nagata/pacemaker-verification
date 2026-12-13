#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Check that what the repository would publish holds nothing unfit for a public repository.

Run it with `python3 -I` from anywhere inside the work tree. Modes (one per run):

  --tree            tracked files and untracked files that are not ignored (the work tree)
  --staged          the staged version of every added or changed file (pre-commit hook)
  --message FILE    a commit message (commit-msg hook); lines starting with '#' are skipped
  --push            the commits a push would send, read from the pre-push hook's stdin;
                    --remote NAME passes the hook's first argument, the remote's name or URL
  --history         every commit reachable from any ref (content, messages, identities)

Two sets of rules apply:

* the generic rules below, which live in the repository and also run in CI; and
* the local denylist, `<git common dir>/public-safety/denylist.txt`, which is never
  committed and holds environment-specific strings. One entry per line: a literal string
  (matched case-insensitively) or `re:<regular expression>`; `#` starts a comment.

Commit messages are also checked for references to upstream issues and pull requests
(UPSTREAM_REFERENCE_RULES), which GitHub would cross-reference on upstream's side, and
for bare plan names (MESSAGE_RULES).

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


# The patterns are written as they are; none matches its own source text (a test checks
# that this file passes). Should one ever do so, waive it for this file in .public-safety-allow.
GENERIC_RULES: tuple[Rule, ...] = (
    _rule("home-path", r"(?<![\w.~])/(?:var/)?home/[A-Za-z0-9._-]+/"),
    _rule("home-path", r"(?<![\w.])/Users/[A-Za-z0-9._ -]+/"),
    _rule("home-path", r"\b[A-Za-z]:\\Users\\"),
    _rule("claude-local-state", r"\.claude[/\\](?:plans|projects)[/\\]"),
    # The names Claude Code gives to plan files: three words with a session id, or three
    # words in a plans directory. Other names of that shape (load-testing-guide.md) pass.
    _rule(
        "claude-plan-name",
        r"\b[a-z]+-[a-z]+ing-[a-z]+-of-[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\.md\b"
        r"|\bplans/[a-z]+-[a-z]+ing-[a-z]+\.md\b",
    ),
    _rule(
        "private-ipv4",
        r"(?<![\d.])(?:10\.\d{1,3}|192\.168|172\.(?:1[6-9]|2\d|3[01]))\.\d{1,3}\.\d{1,3}(?![\d.])",
    ),
    # Not followed by another label (`nas.local.example.com` is public), but a full stop
    # that ends a sentence does not hide the name.
    _rule(
        "internal-hostname",
        r"\b[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.(?:local|lan|internal|corp|home\.arpa)(?![\w-])(?!\.[\w-])",
    ),
    _rule("secret-private-key", r"-----BEGIN (?:[A-Z0-9]+ )*PRIVATE KEY-----"),
    _rule("secret-github-token", r"\b(?:gh[pousr]_[A-Za-z0-9]{36,}|github_pat_[A-Za-z0-9_]{50,})\b"),
    _rule("secret-aws-key", r"\bAKIA[0-9A-Z]{16}\b"),
    _rule("secret-slack-token", r"\bxox[abposr]-[A-Za-z0-9-]{10,}"),
    _rule("secret-anthropic-key", r"\bsk-ant-[A-Za-z0-9_-]{20,}"),
    _rule(
        "secret-assignment",
        r"""(?i)\b(?:api[_-]?key|secret|passw(?:or)?d|token)\s*[:=]\s*['"][^'"\s]{12,}['"]""",
    ),
)

# A reference to an upstream issue or pull request in a commit message makes GitHub add a
# cross-reference to that issue's timeline once the commit is pushed to a public repository.
# Files do not, so these rules apply to commit messages only. scripts/fork_issue.py applies
# them to the issues it writes.
UPSTREAM_REFERENCE_RULES: tuple[Rule, ...] = (
    _rule("upstream-reference", r"clusterlabs/pacemaker#\d+", re.IGNORECASE),
    _rule(
        "upstream-reference",
        r"github\.com/clusterlabs/[\w.-]+/(?:issues|pull|discussions)/\d+",
        re.IGNORECASE,
    ),
)

# Rules for commit messages only. A message has no reason to name a file of the shape of a
# plan's name, so there the bare name is enough; in files it would catch ordinary names.
MESSAGE_RULES: tuple[Rule, ...] = (
    *UPSTREAM_REFERENCE_RULES,
    _rule("claude-plan-name", r"\b[a-z]+-[a-z]+ing-[a-z]+\.md\b"),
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
        ["git", *args], input=input_bytes, capture_output=True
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

    def scan_text(
        self, label: str, text: str, path: str | None = None, extra: tuple[Rule, ...] = ()
    ) -> None:
        for lineno, line in enumerate(text.splitlines(), 1):
            waived = set(ALLOW_MARK.findall(line))
            for rule in (*GENERIC_RULES, *extra, *self.local_rules):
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


# The changes that bring content: T is a change of type, such as a symlink made a file.
CONTENT_CHANGES = "--diff-filter=ACMT"


def raw_entries(out: bytes) -> list[tuple[str, str, str]]:
    """(new mode, new blob sha, path) of every entry of git's raw diff format with -z.

    An entry starts with one colon per parent, then has each parent's mode, the new mode,
    each parent's sha, the new sha and the status.
    """
    fields = out.split(b"\0")
    entries = []
    for i in range(0, len(fields) - 1, 2):
        meta, path = fields[i].decode(), fields[i + 1].decode()
        values = meta.lstrip(":").split(" ")
        parents = len(meta) - len(meta.lstrip(":"))
        entries.append((values[parents], values[-2], path))
    return entries


def staged_entries() -> list[tuple[str, str, str]]:
    """(mode, blob sha, path) of every staged file whose content or type is new."""
    return raw_entries(git("diff", "--cached", "--raw", "-z", "--no-renames", CONTENT_CHANGES))


class Objects:
    """Blobs of the object store, read through one `git cat-file --batch` process."""

    def __init__(self) -> None:
        self.proc: subprocess.Popen[bytes] | None = None

    def __enter__(self) -> Objects:
        return self

    def __exit__(self, exc_type: object, *exc: object) -> None:
        if self.proc is not None:
            assert self.proc.stdin is not None and self.proc.stdout is not None
            if exc_type is not None:
                self.proc.kill()  # it may be blocked writing a blob nobody reads any more
            self.proc.stdin.close()
            self.proc.stdout.close()
            self.proc.wait()

    def read(self, sha: str) -> tuple[int, bytes | None]:
        """The blob's size and content; None for content larger than MAX_BLOB_BYTES."""
        if self.proc is None:
            self.proc = subprocess.Popen(
                ["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
            )
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(sha.encode() + b"\n")
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().split()
        if len(header) != 3:
            raise RuntimeError(f"git cat-file: cannot read object {sha}")
        size = int(header[2])
        if size <= MAX_BLOB_BYTES:
            data = self.proc.stdout.read(size)
            self.proc.stdout.read(1)  # the newline after the content
            return size, data
        remaining = size + 1
        while remaining:  # too large to scan: skip it without holding it in memory
            chunk = self.proc.stdout.read(min(remaining, 1 << 16))
            if not chunk:
                raise RuntimeError(f"git cat-file: object {sha} is truncated")
            remaining -= len(chunk)
        return size, None


def scan_object(scanner: Scanner, objects: Objects, label: str, path: str, sha: str) -> None:
    size, data = objects.read(sha)
    if data is None:
        scanner.scan_large(label, path, size)
    else:
        scanner.scan_blob(label, path, data)


def scan_staged(scanner: Scanner, objects: Objects) -> None:
    for mode, sha, path in staged_entries():
        if is_gitlink(mode):
            scanner.scan_path_name(f"{path} (staged)", path)
            continue
        scan_object(scanner, objects, f"{path} (staged)", path, sha)


def scan_message_text(scanner: Scanner, label: str, text: str) -> None:
    kept = []
    for line in text.splitlines():
        if line.startswith("# ------------------------ >8"):
            break  # `git commit -v` diff follows
        kept.append("" if line.startswith("#") else line)
    scanner.scan_text(label, "\n".join(kept), extra=MESSAGE_RULES)


def scan_commits(scanner: Scanner, objects: Objects, revs: list[str]) -> int:
    # One record per commit: sha, identities, message, each ended by a NUL.
    # --no-show-signature: log.showSignature would put the signature check before each record.
    out = git("log", "-z", "--no-show-signature", "--format=%H%x00%an <%ae>%n%cn <%ce>%x00%B", *revs, "--")
    fields = out.decode(errors="replace").split("\0")
    count = 0
    for i in range(0, len(fields) - 2, 3):
        sha, ident, message = fields[i].strip(), fields[i + 1], fields[i + 2]
        short = sha[:12]
        count += 1
        # Identities are checked against the local denylist only: the commit e-mail is a
        # deliberate choice of the maintainer, not an accident.
        for line in ident.splitlines():
            for rule in scanner.local_rules:
                for m in rule.pattern.finditer(line):
                    scanner.findings.append(Finding(f"commit {short} identity", rule.name, m.group(0)))
        scan_message_text(scanner, f"commit {short} message", message)
        # -c: of a merge, the files that differ from every parent. What a parent holds is
        # scanned with that parent's commits, or is already where the push goes.
        out = git("diff-tree", "-c", "-r", "-z", "--root", "--no-commit-id", "--no-renames", CONTENT_CHANGES, sha)
        for new_mode, new_sha, path in raw_entries(out):
            label = f"commit {short}:{path}"
            if is_gitlink(new_mode):
                scanner.scan_path_name(label, path)
            else:
                scan_object(scanner, objects, label, path, new_sha)
    return count


def push_revs(stdin_text: str, remote: str | None = None) -> list[list[str]]:
    """The revisions a push sends, from the pre-push hook's stdin.

    A new branch sends what the remote does not have yet. With the remote's name (the hook's
    first argument), that is what none of its remote-tracking branches has; with a URL, which
    has no remote-tracking branches, it is the branch's whole history. Without `remote`,
    what no remote-tracking branch of any remote has.
    """
    if remote is None:
        known = ["--not", "--remotes"]
    elif remote in git("remote").decode().split():
        known = ["--not", f"--remotes={remote}"]
    else:
        known = []
    ranges = []
    for line in stdin_text.splitlines():
        parts = line.split()
        if len(parts) != 4:
            continue
        _, local_sha, _, remote_sha = parts
        if local_sha == ZERO_SHA:
            continue  # branch deletion: nothing is sent
        if remote_sha == ZERO_SHA:
            ranges.append([local_sha, *known])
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
        "--remote", metavar="NAME", help="with --push: the remote's name or URL (the hook's first argument)"
    )
    parser.add_argument(
        "--no-local", action="store_true", help="ignore the local denylist (what CI sees)"
    )
    args = parser.parse_args(argv)
    if args.remote is not None and not args.push:
        parser.error("--remote goes with --push")
    message = Path(args.message).resolve() if args.message else None  # before the chdir

    try:
        root = Path(git("rev-parse", "--show-toplevel").decode().strip())
        common = Path(git("rev-parse", "--git-common-dir").decode().strip())
        if not common.is_absolute():
            common = Path.cwd() / common
        os.chdir(root)
        local_rules = [] if args.no_local else load_denylist(common / "public-safety" / "denylist.txt")
        scanner = Scanner(local_rules, load_file_allows(root))
        what = ""
        with Objects() as objects:
            if args.tree:
                scan_tree(scanner, root)
                what = "work tree"
            elif args.staged:
                scan_staged(scanner, objects)
                what = "staged files"
            elif message is not None:
                scan_message_text(scanner, "commit message", message.read_text(encoding="utf-8"))
                what = "commit message"
            elif args.push:
                revs = push_revs(sys.stdin.read(), args.remote or None)
                count = sum(scan_commits(scanner, objects, r) for r in revs)
                what = f"{count} commits to push"
            elif args.history:
                count = scan_commits(scanner, objects, ["--all"]) if git("rev-parse", "--all").strip() else 0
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
