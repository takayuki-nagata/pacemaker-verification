#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# One-time local setup after cloning; running it again changes nothing.
#  - points git at the hooks in .githooks/
#  - excludes Claude Code's local files from git (in .git/info/exclude, never committed)
#  - makes ClusterLabs unpushable, from this repository and from the upstream submodule
#    (nothing is ever pushed to ClusterLabs)
#  - creates the local denylist of the public-safety check with environment-specific
#    strings of this machine (in the git directory, never committed)
set -euo pipefail

command -v git >/dev/null || { echo "setup-local: git not found on PATH" >&2; exit 2; }
cd "$(git rev-parse --show-toplevel)"
common=$(git rev-parse --git-common-dir)

git config core.hooksPath .githooks
echo "setup-local: core.hooksPath = .githooks"

# Nothing is ever pushed to upstream. git rewrites the push URL of every remote and every
# URL given to `git push` that starts with one of these prefixes into a path that does not
# exist, so the push fails before anything is sent. pushInsteadOf compares case-sensitively,
# so only the usual spellings are listed; the pre-push hook refuses the others.
no_push_base=/dev/null/pushing-to-ClusterLabs-is-disabled/
deny_push() {  # deny_push <git -C directory>
  local prefix host
  for host in https://github.com/ git@github.com: ssh://git@github.com/; do
    for prefix in "${host}ClusterLabs/" "${host}clusterlabs/"; do
      if ! git -C "$1" config --get-all "url.$no_push_base.pushInsteadOf" | grep -qxF -- "$prefix"; then
        git -C "$1" config --add "url.$no_push_base.pushInsteadOf" "$prefix"
        echo "setup-local: $1: pushes to $prefix are refused"
      fi
    done
  done
}
deny_push .
# Only once the submodule is checked out: before that, git -C would reach this repository.
if [[ -e upstream/pacemaker/.git ]]; then
  deny_push upstream/pacemaker
  # Its own remotes also get a push URL that fails, whatever their URL is.
  for remote in $(git -C upstream/pacemaker remote); do
    if [[ "$(git -C upstream/pacemaker config --get "remote.$remote.pushurl" || true)" != no-push ]]; then
      git -C upstream/pacemaker config "remote.$remote.pushurl" no-push
      echo "setup-local: upstream/pacemaker: remote $remote cannot be pushed to"
    fi
  done
fi

exclude="$common/info/exclude"
mkdir -p "$(dirname "$exclude")"
touch "$exclude"
add_exclude() {
  grep -qxF -- "$1" "$exclude" || { echo "$1" >>"$exclude"; echo "setup-local: excluded $1"; }
}
for pattern in \
  /CLAUDE.local.md \
  /.claude/settings.local.json \
  /.claude/skills/ \
  '**/.claude/scheduled_tasks.lock' \
  '**/.claude/scheduled_tasks.json' \
  '**/.claude/routines/.state/' \
  '**/.claude/worktrees/' \
  '**/.claude/checkpoints/' \
  '**/.claude/mailbox/' \
  '**/.claude/agent-registry.json' \
  '**/.claude/agent-memory-local' \
  '**/.claude/first-run' \
  '**/.claude/assistant-daemon-state.json'; do
  add_exclude "$pattern"
done

denylist="$common/public-safety/denylist.txt"
mkdir -p "$(dirname "$denylist")"
if [[ ! -e "$denylist" ]]; then
  cat >"$denylist" <<'HEADER'
# Local denylist of the public-safety check (scripts/check_public_safety.py).
# Never committed. One entry per line: a literal string (case-insensitive) or re:<regex>.
HEADER
  echo "setup-local: created $denylist"
fi
add_deny() {
  local value="$1"
  # Skip empty, short or generic values that would only produce noise.
  [[ ${#value} -ge 4 ]] || return 0
  case "$value" in localhost|localhost.localdomain|toolbox|toolbx|runner|root|user) return 0 ;; esac
  grep -qxF -- "$value" "$denylist" && return 0
  # A value the tracked files already contain as a word is either a common word (a
  # distribution's name as host name, say), which would fail every check, or already
  # public: either way a person has to look at it.
  if git grep -qiwF -e "$value"; then
    echo "setup-local: warning: a local value (user, home or host name) occurs in the tracked" \
      "files; not denylisted. Check whether it is private, and add it by hand if it is." >&2
    return 0
  fi
  echo "$value" >>"$denylist"
  echo "setup-local: denylisted a local value"
}
add_deny "${USER:-}"
add_deny "${HOME:-}"
add_deny "$(hostname 2>/dev/null || true)"
if [[ -f /run/.containerenv ]]; then
  add_deny "$(sed -n 's/^name="\(.*\)"$/\1/p' /run/.containerenv)"
fi
echo "setup-local: done. Review $denylist and add anything else that must stay private."
