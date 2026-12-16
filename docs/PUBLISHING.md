# Public safety and publishing

The repository is public, or kept private only until it is first published. This document describes how the repository keeps out what must not be
published, and what to do when making it public.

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

## Checklist for making the repository public

### Before the switch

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
   (of failed runs too) and artifacts, secrets and variables.
8. Run gitleaks locally over every ref of the clone (`gitleaks git --redact
   --log-opts=--all .`): the workflow sees only what has been pushed.
9. Read the messages of annotated tags, if there are any: no check scans them.
10. Check that no finding is a suspected security problem that has not been disclosed
    (`findings/README.md`), and read the issues on the fork that publish findings.
11. Check that issues, the wiki, discussions and projects are disabled: pull requests and
    issues are not accepted (`README.md`).
12. Review every version of the oracle image's package (old tags and `latest` included)
    and delete those not meant to be public: making the package public publishes all of
    them.

### The switch

The repository's visibility and that of the oracle image's package on GitHub's container
registry are separate settings, and the image `README.md` names can be pulled only once
its package is public. A package cannot be made private again once public, so first check
the image's `SOURCES.md` (`oracle/write-sources.sh`) and the license texts it installs.

1. Make the repository public.
2. Make the package `pcmk-verif-ci` public.

### Right after the switch

1. Protect the default branch, and the tags, against force pushes and deletion.
2. Check that secret scanning and push protection are on.
3. Require approval for Actions runs on pull requests from outside contributors' forks.
4. From a machine without credentials: clone with the submodule and run
   `scripts/check_all.sh`; pull the image and run `oracle/smoke.sh` in it (`README.md`).
5. Run the `ci` and `public-safety` workflows by hand (changing the visibility starts
   none) and check that they pass.
