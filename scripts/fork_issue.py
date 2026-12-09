#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Publish a finding as an issue on the maintainer's fork of Pacemaker.

    uv run --locked --group dev python scripts/fork_issue.py F-NNNN          show the issue
    uv run --locked --group dev python scripts/fork_issue.py F-NNNN --post   create it, record its URL

This is the only way the project's tools write an issue. Nothing is ever filed on the
upstream repository (ClusterLabs/pacemaker); reporting upstream is the maintainer's
decision and is done by hand (the finding's `report`).

Before posting, the script checks through GitHub's API that the target repository is the
fork (FORK_REPO in scripts/inventory/schema.py), that it is a fork of ClusterLabs/pacemaker
and that it has issues enabled. It refuses:

- text that would reach upstream from the fork: a reference to an upstream issue or pull
  request (the rules commit messages are checked with), which adds a cross-reference
  there, or an @mention outside code (code spans and blocks, which a Markdown parser tells
  apart; raw HTML is searched as it is written);
- a private finding (one in the private directory: the fork is public);
- a finding that already has a `fork_issue`;
- anything while the inventory check reports a problem.

The issue's body is the finding's Markdown, with links to the pinned source. After posting,
the URL is written to the finding's `fork_issue` (its metadata is rewritten as JSON), which
is then committed like any other change of the finding.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

if __package__ in (None, ""):  # run as a file (python path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts import check_public_safety, inventory  # noqa: E402
from scripts.inventory import markdown  # noqa: E402

DEFAULT_ROOT = Path(__file__).resolve().parents[1]
UPSTREAM_REPO = "ClusterLabs/pacemaker"
PINNED_TAG = f"Pacemaker-{inventory.PACEMAKER}"
# characters that may not come right before an @ that mentions someone (as in user@host)
NOT_BEFORE_MENTION = frozenset("_.`")


def _gh(*args: str, stdin: str | None = None) -> str:
    out = subprocess.run(["gh", *args], input=stdin, capture_output=True, text=True)
    if out.returncode != 0:
        raise SystemExit(f"fork-issue: gh {' '.join(args[:2])} failed: {out.stderr.strip()}")
    return out.stdout


def source_link(ref: dict[str, Any]) -> str:
    """A link to a function ({"path", "function"}) or to lines ("lines": [first, last]) of
    the pinned upstream source."""
    url = f"https://github.com/{UPSTREAM_REPO}/blob/{PINNED_TAG}/{ref['path']}"
    if "lines" in ref:
        url += f"#L{ref['lines'][0]}-L{ref['lines'][1]}"
    return f"[`{ref['path']}:{ref['function']}`]({url})"


def issue_text(finding: inventory.Finding) -> tuple[str, str]:
    m = finding.meta
    title = f"[{m['id']}] {m['title']}"
    facts = [
        f"- **Status:** {m['status']} ({m['kind']}, {m['subsystem']})",
        f"- **Version:** Pacemaker {inventory.PACEMAKER} (`{PINNED_TAG}`)",
        f"- **Found by:** {m['discovered']['how']}, {m['discovered']['date']}",
    ]
    if m["upstream"]:
        facts.append("- **Code:** " + ", ".join(source_link(r) for r in m["upstream"]))
    um = m.get("upstream_main")
    if um:
        facts.append(f"- **Upstream main:** {um['result']} at `{um['commit'][:12]}` "
                     f"(checked {um['checked']})")
    for e in m["evidence"]:
        if e.get("type") == "upstream":
            facts.append(f"- **Source lines:** {source_link(e)}")
    body = "\n".join(facts) + "\n\n" + finding.body.strip() + "\n\n---\n" + (
        f"Recorded as `findings/{m['id']}.md` of pacemaker-verification. This issue is on a "
        "fork; it has not been reported to ClusterLabs/pacemaker.\n")
    return title, body


def mentions(text: str) -> list[str]:
    """The @names in Markdown text, outside code spans and blocks."""
    found = []
    for t in markdown.plain_text(text):
        for i, ch in enumerate(t):
            if ch != "@" or not t[i + 1:i + 2].isalnum() or not t[i + 1].isascii():
                continue
            if i and (t[i - 1].isalnum() or t[i - 1] in NOT_BEFORE_MENTION):
                continue
            end = i + 1
            while end < len(t) and t[end].isascii() and (t[end].isalnum() or t[end] == "-"):
                end += 1
            found.append(t[i:end])
    return found


def leaks(text: str) -> list[str]:
    """What in the text would notify someone or show up upstream."""
    refs = [f"a reference to an upstream issue or pull request: {m.group(0)}"
            for rule in check_public_safety.UPSTREAM_REFERENCE_RULES for m in rule.pattern.finditer(text)]
    return refs + [f"an @mention: {name}" for name in mentions(text)]


def check_fork() -> None:
    repo = json.loads(_gh("api", f"repos/{inventory.FORK_REPO}"))
    parent = (repo.get("parent") or {}).get("full_name", "")
    if repo.get("full_name", "").lower() != inventory.FORK_REPO.lower():
        raise SystemExit(f"fork-issue: {inventory.FORK_REPO} resolved to {repo.get('full_name')}")
    if not repo.get("fork") or parent.lower() != UPSTREAM_REPO.lower():
        raise SystemExit(f"fork-issue: {inventory.FORK_REPO} is not a fork of {UPSTREAM_REPO}")
    if not repo.get("has_issues"):
        raise SystemExit(f"fork-issue: issues are disabled on {inventory.FORK_REPO}")


def set_fork_issue(finding: inventory.Finding, url: str) -> None:
    """Record the issue's URL in the finding's metadata, keeping its body."""
    inventory.write_finding(finding.path, dict(finding.meta, fork_issue=url), finding.body)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    ap.add_argument("finding", help="F-NNNN")
    ap.add_argument("--post", action="store_true", help="create the issue (default: show it)")
    ap.add_argument("--private", type=Path, help="private findings directory")
    ap.add_argument("--root", type=Path, default=DEFAULT_ROOT, help=argparse.SUPPRESS)
    args = ap.parse_args(argv)

    root = args.root.resolve()
    private = args.private or inventory.default_private_dir(root)
    inv = inventory.check(root, private)
    if inv.errors:
        raise SystemExit("fork-issue: the inventory check fails; fix it first:\n  " + "\n  ".join(inv.errors))
    found = [f for f in inv.findings if f.id == args.finding]
    if not found:
        raise SystemExit(f"fork-issue: no finding {args.finding}")
    finding = found[0]
    if finding.private:
        raise SystemExit(f"fork-issue: {args.finding} is private; it is not published before "
                         "it has been disclosed to upstream")
    if finding.meta["fork_issue"]:
        raise SystemExit(f"fork-issue: {args.finding} already has {finding.meta['fork_issue']}")

    title, body = issue_text(finding)
    found_leaks = leaks(title + "\n\n" + body)
    if found_leaks:
        raise SystemExit("fork-issue: the issue would reach upstream or notify someone; reword "
                         "the finding:\n  " + "\n  ".join(found_leaks))
    if not args.post:
        print(f"Repository: {inventory.FORK_REPO}\nTitle: {title}\n\n{body}")
        print("(not posted; run again with --post)", file=sys.stderr)
        return 0
    check_fork()
    url = _gh("issue", "create", "--repo", inventory.FORK_REPO, "--title", title,
              "--body-file", "-", stdin=body).strip().splitlines()[-1]
    if not inventory.is_fork_issue(url):
        raise SystemExit(f"fork-issue: unexpected answer from gh: {url}")
    set_fork_issue(finding, url)
    print(f"fork-issue: created {url}; recorded in {finding.path.relative_to(root)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
