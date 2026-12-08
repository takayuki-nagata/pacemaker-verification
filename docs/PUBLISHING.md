# Public safety and publishing

The repository is private for now and is meant to become public. This document describes how
the repository keeps out what must not be published, and what to do before publishing.

## What must stay out

- absolute paths of home directories, and names of hosts, containers and private networks;
- credentials, tokens and private keys;
- references to notes, plans and other files that exist only on a maintainer's machine;
- files that are local by nature (local settings, local agent instructions).

This applies to file contents, file names, commit messages and author identities, over the
whole history, not only the current tree.

## How it is enforced

| Where | When | What |
|---|---|---|
| `.githooks/pre-commit` | before each commit | `check_public_safety.py --staged` (generic rules and local denylist), `check_lean_hygiene.py --staged`, and `gitleaks` if it is installed |
| `.githooks/commit-msg` | before each commit | `check_public_safety.py --message`: the generic rules, the local denylist, and references to upstream issues and pull requests |
| `.githooks/pre-push` | before each push | refuses a push to ClusterLabs; `check_public_safety.py --push --remote <name>`: contents, messages and identities of every commit the remote does not have yet |
| `scripts/check_all.sh` | before each commit (manually) | `check_public_safety.py --tree` |
| `.github/workflows/public-safety.yml` | on push and pull request | generic rules over the whole history and tree, and gitleaks (pinned version, checksum verified) |

The **generic rules** live in `scripts/check_public_safety.py`; see its docstring for the
list. The **local denylist** lives in the git directory (`public-safety/denylist.txt` under
`git rev-parse --git-common-dir`), so it is never committed; `scripts/setup_local.sh`
creates it with this machine's user name, home directory, host name and container name
(leaving out, with a warning, a value the tracked files already contain as a word: a common
word there would fail every check), and maintainers add their own private strings. CI cannot see the local denylist; it relies on
the hooks for it.

Findings are printed masked. Fix a finding by removing the text, and by rewriting the
commit if it is already committed but not yet pushed. A generic rule may be waived for one
line with `public-safety: allow <rule> <reason>`, or for files in `.public-safety-allow`
(`<glob> <rule> <reason>` per line), when the text is meant to be public. Secrets and local
denylist entries cannot be waived.

## Checklist before making the repository public

1. Every maintainer runs, in an up-to-date clone with their local denylist:
   `python3 -I scripts/check_public_safety.py --history` and `--tree`.
2. The `public-safety` workflow is green on the default branch.
3. Review `git log --format='%an <%ae>%n%cn <%ce>' | sort -u`: every identity is one its
   owner agreed to publish.
4. Review the branches and tags that will be pushed (`git for-each-ref`); delete what is not
   meant to be public.
5. Review `.public-safety-allow` and the inline waivers (`git grep -n 'public-safety: allow'`).
6. Check that `LICENSE` and the license headers are in place, and that no upstream file has
   been copied into the repository outside the submodule.
7. Review GitHub-side state that is not in git: issues, pull requests, wiki, Actions logs
   and artifacts, secrets and variables.
