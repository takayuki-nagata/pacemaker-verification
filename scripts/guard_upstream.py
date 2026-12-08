#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Claude Code PreToolUse hook: never write to the upstream repository.

Pacemaker's upstream (ClusterLabs/pacemaker) receives nothing from this project's tools:
no issues, pull requests, comments, releases or pushes. Reports to upstream are made by
the maintainer by hand. Details of findings go to issues on the maintainer's fork
(FORK below), through scripts/fork_issue.py.

The hook reads the tool call as JSON on standard input and exits with 2 (which blocks the
call and shows the reason) when the call:

- runs `gh issue|pr|release|repo ...` with a subcommand that writes, unless it names the
  fork with --repo/-R (without --repo, gh picks the parent of a fork clone: upstream);
- runs `gh api` with a method other than GET (or with fields, which make it a POST) on a
  path of the upstream owner, or a GraphQL mutation;
- runs `git push` to the upstream repository, or from inside the upstream submodule;
- runs curl or wget with a method other than GET or with data, on upstream's API;
- calls a GitHub MCP tool that is not a read (get_, list_, search_) on the upstream owner.

The checks read the command as text; they are a guard against mistakes, not a sandbox.
"""

from __future__ import annotations

import json
import re
import shlex
import sys
from typing import Any

FORK = "takayuki-nagata/pacemaker"
UPSTREAM_OWNER = "clusterlabs"
UPSTREAM = re.compile(r"clusterlabs/pacemaker", re.I)
GH_WRITE = {
    "issue": {"create", "new", "comment", "edit", "close", "reopen", "delete", "lock",
              "unlock", "pin", "unpin", "transfer", "develop"},
    "pr": {"create", "new", "comment", "edit", "close", "reopen", "merge", "review",
           "ready", "lock", "unlock", "update-branch"},
    "release": {"create", "edit", "delete", "upload", "delete-asset"},
    "repo": {"edit", "rename", "delete", "archive", "unarchive", "sync"},
    "label": {"create", "edit", "delete", "clone"},
}
MCP_READ = re.compile(r"(^|__)(get|list|search)_")
SEGMENT_SPLIT = re.compile(r"\n|;|&&|\|\||\||`|\$\(|\)")


def _tokens(segment: str) -> list[str]:
    try:
        return shlex.split(segment, comments=True)
    except ValueError:
        return segment.split()


def _strip_env(tokens: list[str]) -> list[str]:
    i = 0
    while i < len(tokens) and (re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*=.*", tokens[i])
                               or tokens[i] in ("env", "command", "exec", "sudo", "nohup")):
        i += 1
    return tokens[i:]


def _option(tokens: list[str], *names: str) -> str | None:
    for i, t in enumerate(tokens):
        for n in names:
            if t == n and i + 1 < len(tokens):
                return tokens[i + 1]
            if n.startswith("--") and t.startswith(n + "="):
                return t[len(n) + 1:]
    return None


def check_gh(tokens: list[str]) -> str | None:
    args = tokens[1:]
    if not args:
        return None
    group = args[0]
    if group in GH_WRITE:
        sub = next((a for a in args[1:] if not a.startswith("-")), None)
        if sub in GH_WRITE[group]:
            repo = _option(args, "--repo", "-R")
            if repo is None:
                return (f"gh {group} {sub} without --repo: in a clone of a fork gh targets the "
                        f"upstream repository; pass --repo {FORK}")
            if repo.lower().removeprefix("https://github.com/").rstrip("/") != FORK:
                return f"gh {group} {sub} --repo {repo}: only {FORK} may be written"
        return None
    if group == "api":
        method = (_option(args, "--method", "-X") or "").upper()
        fields = any(a in ("-f", "-F", "--field", "--raw-field", "--input")
                     or a.startswith(("--field=", "--raw-field=", "--input="))
                     for a in args)
        writes = (method not in ("", "GET")) or (method == "" and fields)
        target = " ".join(args)
        if writes and re.search(r"clusterlabs/", target, re.I):
            return "gh api write to the upstream repository"
        if "graphql" in args and "mutation" in target:
            return "gh api GraphQL mutation (use gh issue create --repo for the fork)"
    return None


def check_git(tokens: list[str], cwd: str) -> str | None:
    args = tokens[1:]
    where = cwd
    while args and args[0] in ("-C", "-c"):
        if args[0] == "-C" and len(args) > 1:
            where = where + "/" + args[1]
        args = args[2:]
    if not args or args[0] != "push":
        return None
    text = " ".join(args)
    if UPSTREAM.search(text):
        return "git push to the upstream repository"
    if re.search(r"(^|/)upstream/pacemaker(/|$)", where):
        return "git push from inside the upstream submodule"
    return None


def check_http(tokens: list[str]) -> str | None:
    text = " ".join(tokens)
    if not re.search(r"api\.github\.com/repos/clusterlabs/", text, re.I) and not (
            "api.github.com/graphql" in text and UPSTREAM.search(text)):
        return None
    method = (_option(tokens, "-X", "--request", "--method") or "GET").upper()
    data = any(t.startswith(("-d", "--data", "--json", "-F", "--form", "--post", "-T",
                             "--upload")) for t in tokens[1:])
    if method != "GET" or data:
        return f"{tokens[0]} write to upstream's API"
    return None


def check_bash(command: str, cwd: str) -> str | None:
    cd = cwd
    for segment in SEGMENT_SPLIT.split(command):
        tokens = _strip_env(_tokens(segment.strip()))
        if not tokens:
            continue
        prog = tokens[0].rsplit("/", 1)[-1]
        if prog == "cd" and len(tokens) > 1:
            cd = tokens[1] if tokens[1].startswith("/") else cd + "/" + tokens[1]
            continue
        reason = None
        if prog == "gh":
            reason = check_gh(tokens)
        elif prog == "git":
            reason = check_git(tokens, cd)
        elif prog in ("curl", "wget", "http", "https", "xh"):
            reason = check_http(tokens)
        if reason:
            return reason
    return None


def check_mcp(tool: str, tool_input: dict[str, Any]) -> str | None:
    if "github" not in tool.lower() or MCP_READ.search(tool):
        return None
    owner = str(tool_input.get("owner", "")).lower()
    repo = str(tool_input.get("repo", tool_input.get("repository", ""))).lower()
    if owner == UPSTREAM_OWNER or UPSTREAM.search(repo) or UPSTREAM.search(json.dumps(tool_input)):
        return f"{tool} on the upstream repository"
    return None


def decide(payload: dict[str, Any]) -> str | None:
    tool = payload.get("tool_name", "")
    tool_input = payload.get("tool_input") or {}
    if tool == "Bash":
        return check_bash(str(tool_input.get("command", "")), str(payload.get("cwd", "")))
    if tool.startswith("mcp__"):
        return check_mcp(tool, tool_input)
    return None


def main() -> int:
    try:
        payload = json.load(sys.stdin)
    except (ValueError, OSError) as e:
        print(f"guard_upstream: unreadable hook input ({e}); blocking to be safe", file=sys.stderr)
        return 2
    reason = decide(payload)
    if reason:
        print(f"guard_upstream: blocked: {reason}. Nothing may be created on "
              f"ClusterLabs/pacemaker; finding details go to issues on {FORK} "
              f"(scripts/fork_issue.py). See AGENTS.md, \"Upstream and licensing\".",
              file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
