#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# Check that the upstream submodule is checked out at the recorded commit, that the commit
# is the one the tag names, and that nobody changed anything inside it.
set -euo pipefail

TAG="Pacemaker-2.1.11"
SUB="upstream/pacemaker"

command -v git >/dev/null || { echo "check-upstream: git not found on PATH" >&2; exit 2; }
cd "$(git rev-parse --show-toplevel)"

recorded=$(git ls-files -s -- "$SUB" | awk '$1 == "160000" { print $2 }')
if [[ -z "$recorded" ]]; then
  echo "check-upstream: $SUB is not a submodule in the index" >&2; exit 1
fi
if [[ ! -e "$SUB/.git" ]]; then
  echo "check-upstream: $SUB is not checked out; run: git submodule update --init" >&2; exit 1
fi

status=$(git submodule status -- "$SUB")
case "${status:0:1}" in
  " ") ;;
  "+") echo "check-upstream: $SUB is not at the recorded commit $recorded" >&2; exit 1 ;;
  "-") echo "check-upstream: $SUB is not initialized" >&2; exit 1 ;;
  *)   echo "check-upstream: unexpected submodule status: $status" >&2; exit 1 ;;
esac

head=$(git -C "$SUB" rev-parse HEAD)
tagged=$(git -C "$SUB" rev-parse -q --verify "refs/tags/$TAG^{commit}" || true)
if [[ -z "$tagged" ]]; then
  # A fresh shallow clone may lack the tag; fetch only that tag.
  git -C "$SUB" fetch -q --depth 1 origin tag "$TAG"
  tagged=$(git -C "$SUB" rev-parse "refs/tags/$TAG^{commit}")
fi
if [[ "$head" != "$tagged" || "$recorded" != "$tagged" ]]; then
  echo "check-upstream: $TAG is $tagged, but the index records $recorded and $SUB is at $head" >&2
  exit 1
fi

if [[ -n "$(git -C "$SUB" status --porcelain --untracked-files=all)" ]]; then
  echo "check-upstream: $SUB has local changes; the upstream tree is read-only:" >&2
  git -C "$SUB" status --short >&2
  exit 1
fi

echo "check-upstream: OK ($SUB at $TAG, ${tagged:0:12})"
