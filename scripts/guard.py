#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Claude Code PreToolUse hook for Bash: stop the obvious slips.

It reads the tool call as JSON on standard input and answers on standard output with a
permission decision (deny or ask, with the reason), or with nothing to let the call go on
to the usual permission rules. It denies:

- git with `--no-verify`, or `git commit -n` (the hooks must run; AGENTS.md);
- rm or mv of something inside a `.git` directory;
- `gh issue|pr|release|repo|label` subcommands that write, unless --repo/-R names the fork
  (without --repo, gh picks the upstream repository from the submodule or a fork clone),
  and such writes whose arguments name ClusterLabs or @mention someone; `gh repo edit` may
  also name the fork or this repository right after `edit` (gh takes it there); --repo/-R
  given more than once (gh would use the last value);
- `gh api` calls that write to a ClusterLabs path or to a path with `{owner}`/`{repo}`
  (gh fills them in from the current repository, which may be upstream; any --method/-X
  other than GET is a write; a GraphQL query may use them), and GraphQL mutations;

and asks the user before git commands that set `core.hooksPath` (`git config`, `git -c`)
or write commits by hand (`commit-tree`). An error of its own also makes it ask: it never
blocks every tool.

It splits the command with shlex (line by line if the whole does not split, as with an
apostrophe in a heredoc) and looks at each simple command. It is a guard
against mistakes, not a sandbox: what a shell would only reveal by running it (variables,
substitutions, nested shells, aliases, scripts) passes, and so does a line that does not
split on its own when the whole text does not split either (a quoted argument spread over
lines, in a command that also has a heredoc with an apostrophe). The rest of the boundary is
elsewhere: git itself refuses pushes to ClusterLabs (scripts/setup_local.sh and the
pre-push hook), `.claude/settings.json` denies the GitHub MCP tools and file-tool writes
to `.git/`, and asks before changes of the hooks, this file and the settings.
"""

from __future__ import annotations

import json
import re
import shlex
import sys
from pathlib import PurePosixPath
from typing import Any

FORK = "takayuki-nagata/pacemaker"
PROJECT = "takayuki-nagata/pacemaker-verification"  # this repository
GH_WRITE = {
    "issue": {"create", "new", "comment", "edit", "close", "reopen", "delete", "lock",
              "unlock", "pin", "unpin", "transfer", "develop"},
    "pr": {"create", "new", "comment", "edit", "close", "reopen", "merge", "review",
           "ready", "lock", "unlock", "update-branch"},
    "release": {"create", "edit", "delete", "upload", "delete-asset"},
    "repo": {"edit", "rename", "delete", "archive", "unarchive", "sync"},
    "label": {"create", "edit", "delete", "clone"},
}
SEPARATORS = {";", "&", "&&", "|", "||", "|&", "(", ")", "\n"}
WRAPPERS = {"env", "command", "exec", "sudo", "nohup", "time", "builtin", "xargs"}
MENTION = re.compile(r"(?<![\w`.])@[A-Za-z0-9][A-Za-z0-9-]*")
GIT_OPTIONS_WITH_VALUE = {"-C", "-c", "--git-dir", "--work-tree", "--namespace"}
GH_OPTIONS_WITH_VALUE = {"-R", "--repo"}  # may come before the subcommand

Decision = tuple[str, str]  # ("deny" or "ask", reason)


def tokens(text: str) -> list[str]:
    """The words and operators of shell text. `#` is a word like any other, so that a
    comment cannot hide the lines after it; a comment's words then form a harmless command."""
    lexer = shlex.shlex(text.replace("\n", " ; "), posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    lexer.commenters = ""
    return list(lexer)


def commands(text: str) -> list[list[str]]:
    """The simple commands of a command line, as lists of words.

    Text that does not split as a whole (an apostrophe in a heredoc's body, say) is split
    line by line instead, leaving out the lines that do not split on their own.
    """
    text = text.replace("\\\n", " ")  # continuation lines
    try:
        toks = tokens(text)
    except ValueError:
        toks = []
        for line in text.splitlines():
            try:
                toks += [*tokens(line), ";"]
            except ValueError:
                continue
    result: list[list[str]] = [[]]
    for token in toks:
        if token in SEPARATORS:
            result.append([])
        else:
            result[-1].append(token)
    words = []
    for cmd in result:
        i = 0
        while i < len(cmd) and ("=" in cmd[i] and not cmd[i].startswith("-") or cmd[i] in WRAPPERS):
            i += 1
        if cmd[i:]:
            words.append(cmd[i:])
    return words


def check_git(args: list[str]) -> Decision | None:
    sub, i = None, 0
    while i < len(args):
        a = args[i]
        if a.startswith("--no-veri"):
            return "deny", "git --no-verify skips the hooks (AGENTS.md: never bypass them)"
        if sub is None and a in GIT_OPTIONS_WITH_VALUE:
            if a == "-c" and "hookspath" in "".join(args[i + 1:i + 2]).lower():
                return "ask", "git -c core.hooksPath changes which hooks run"
            i += 2
            continue
        if sub is None and not a.startswith("-"):
            sub = a
        elif sub == "commit" and re.fullmatch(r"-[A-Za-z]+", a):
            for ch in a[1:]:
                if ch == "n":
                    return "deny", "git commit -n skips the hooks (AGENTS.md: never bypass them)"
                if ch in "mFcCtSu":  # takes the rest of the word as its value
                    break
        i += 1
    if sub == "commit-tree":
        return "ask", "git commit-tree writes a commit without the hooks"
    config = args[args.index("config") + 1:] if sub == "config" else []
    if (any("hookspath" in a.lower() for a in config)
            and (len([a for a in config if not a.startswith("-")]) > 1  # a name alone reads
                 or any(a in ("--unset", "--unset-all") for a in config))
            and not any(a in ("get", "--get", "--get-all", "--get-regexp", "-l", "--list")
                        for a in config)):
        return "ask", "git config core.hooksPath changes which hooks run"
    return None


def check_rm_mv(args: list[str]) -> Decision | None:
    for a in args:
        if not a.startswith("-") and ".git" in PurePosixPath(a).parts:
            return "deny", f"removing or moving {a} inside a .git directory"
    return None


def check_gh(args: list[str]) -> Decision | None:
    if not args:
        return None
    group = args[0]
    if group in GH_WRITE:
        at = subcommand(args)
        sub = args[at] if at < len(args) else None
        if sub not in GH_WRITE[group]:
            return None
        repos, allowed = values(args, "--repo", "-R"), {FORK}
        if len(repos) > 1:
            return "deny", (f"gh {group} {sub}: --repo/-R given more than once (gh uses the "
                            "last value); name the repository once")
        repo = repos[0] if repos else None
        if group == "repo" and sub == "edit":
            allowed.add(PROJECT)
            if repo is None and at + 1 < len(args) and not args[at + 1].startswith("-"):
                repo = args[at + 1]  # gh repo edit [<repository>]
        if repo is None or repo.lower().removeprefix("https://github.com/").rstrip("/") not in allowed:
            if len(allowed) > 1:
                return "deny", (f"gh repo edit may only write to the fork or this repository, "
                                f"named right after edit ({FORK} or {PROJECT}); without it, "
                                "gh may pick the upstream repository")
            return "deny", (f"gh {group} {sub} may only write to the fork, named with --repo "
                            f"{FORK} (without --repo, gh may pick the upstream repository)")
        text = " ".join(args)
        if "clusterlabs" in text.lower() or MENTION.search(text):
            return "deny", (f"gh {group} {sub}: text naming ClusterLabs or an @mention would "
                            "reach upstream; use scripts/fork_issue.py")
        return None
    if group == "api":
        methods = values(args, "--method", "-X")
        fields = bool(values(args, "-f", "-F", "--field", "--raw-field", "--input")) or any(
            a in ("-f", "-F", "--field", "--raw-field", "--input") for a in args)
        # fields alone make it a POST; gh uses the last --method, but any other than GET counts
        writes = any(m.upper() != "GET" for m in methods) if methods else fields
        text = " ".join(args)
        if "graphql" in args and "mutation" in text:
            return "deny", "gh api GraphQL mutation (use gh issue create --repo for the fork)"
        if writes and "clusterlabs/" in text.lower():
            return "deny", "gh api write to the upstream repository"
        if writes and "graphql" not in args and ("{owner}" in text or "{repo}" in text):
            return "deny", ("gh api write through {owner}/{repo}, which gh fills in from the "
                            "current repository (perhaps upstream); name the repository")
    return None


def subcommand(args: list[str]) -> int:
    """The index of the first word after the group that is neither an option nor the value
    of one (`gh issue -R <repo> create`), or len(args)."""
    i = 1
    while i < len(args) and args[i].startswith("-"):
        i += 2 if args[i] in GH_OPTIONS_WITH_VALUE else 1
    return min(i, len(args))


def values(args: list[str], *names: str) -> list[str]:
    """Every value given to the options `names` (long `--opt` or short `-o`), in order: `--opt
    v`, `--opt=v`, `-o v`, `-ov`, `-o=v`, and short options bundled after others (`-so v`,
    `-sov`); gh, like other cobra programs, keeps only the last one. A bundle is read up to
    the first of `names`, so letters that belong to another option's value may be taken for
    one of them (`-ftext`): that only makes the guard stricter."""
    longs = {n for n in names if n.startswith("--")}
    shorts = {n[1:] for n in names if not n.startswith("--")}
    found = []
    for i, a in enumerate(args):
        rest = None
        if a.startswith("--"):
            name, eq, value = a.partition("=")
            if name in longs:
                rest = value if eq else ""
        elif a.startswith("-"):
            for j, c in enumerate(a[1:], start=2):
                if c in shorts:
                    rest = a[j:].removeprefix("=")
                    break
                if not c.isalpha():
                    break
        if rest == "" and i + 1 < len(args) and not (a.startswith("--") and "=" in a):
            found.append(args[i + 1])
        elif rest:
            found.append(rest)
    return found


def decide(payload: dict[str, Any]) -> Decision | None:
    if payload.get("tool_name") != "Bash":
        return None
    for words in commands(str((payload.get("tool_input") or {}).get("command", ""))):
        prog, args = PurePosixPath(words[0]).name, words[1:]
        checker = {"git": check_git, "gh": check_gh, "rm": check_rm_mv, "mv": check_rm_mv}.get(prog)
        decision = checker(args) if checker else None
        if decision:
            return decision
    return None


def main() -> int:
    try:
        decision = decide(json.load(sys.stdin))
    except Exception as e:  # noqa: BLE001 - never block every tool: ask instead
        decision = ("ask", f"guard: could not check the call ({type(e).__name__}: {e})")
    if decision:
        verdict, reason = decision
        print(json.dumps({"hookSpecificOutput": {
            "hookEventName": "PreToolUse",
            "permissionDecision": verdict,
            "permissionDecisionReason": f"{reason}. See AGENTS.md and scripts/guard.py.",
        }}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
