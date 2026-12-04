#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
#
# The single definition of the oracle image's tag and build args (oracle/Containerfile).
#
#   oracle/image-tag.sh            prints three lines: tag=<12 hex>, LEAN_TOOLCHAIN=..., PCMK_COMMIT=...
#   oracle/image-tag.sh --files    prints the build context's files (relative to oracle/), NUL-separated
#
# The tag is a sha256 over `git ls-files -s` of lean-toolchain, the upstream/pacemaker gitlink
# and every file under oracle/ except oracle/harness/ (built inside jobs, not into the image):
# git's index, sorted by path, so every checkout with the same index gets the same tag.
# It refuses when those files differ from the index or oracle/ has untracked files, because
# such a tag could not be reproduced from a clean checkout: stage them first (git add).
set -euo pipefail

die() { echo "image-tag: $*" >&2; exit 1; }
command -v git >/dev/null || die "git not found on PATH"
cd "$(git rev-parse --show-toplevel)"

inputs=(lean-toolchain upstream/pacemaker oracle ':(exclude)oracle/harness')
context=(oracle ':(exclude)oracle/harness')

if ! git diff --quiet --ignore-submodules=all -- "${inputs[@]}"; then
    git diff --stat --ignore-submodules=all -- "${inputs[@]}" >&2
    die "these files differ from the index; stage them (git add) or restore them first"
fi
untracked=$(git ls-files --others --exclude-standard -- "${context[@]}")
[ -z "$untracked" ] || die "untracked files under oracle/ (git add them, or ignore them):"$'\n'"$untracked"

if [ "${1:-}" = "--files" ]; then
    git ls-files -z -- "${context[@]}" | while IFS= read -r -d '' f; do printf '%s\0' "${f#oracle/}"; done
    exit 0
fi
[ $# -eq 0 ] || die "usage: oracle/image-tag.sh [--files]"

index=$(git ls-files -s -- "${inputs[@]}")
grep -q $'\tlean-toolchain$' <<<"$index" || die "lean-toolchain is not in the index (git add lean-toolchain)"
grep -q $'\toracle/Containerfile$' <<<"$index" || die "oracle/Containerfile is not in the index (git add oracle)"
pcmk=$(awk '$1 == "160000" && $4 == "upstream/pacemaker" { print $2 }' <<<"$index")
[ -n "$pcmk" ] || die "upstream/pacemaker is not a submodule in the index"
toolchain=$(git show :lean-toolchain | tr -d '[:space:]')
[ -n "$toolchain" ] || die "lean-toolchain is empty"

tag=$(LC_ALL=C sort <<<"$index" | sha256sum | cut -c 1-12)
echo "tag=$tag"
echo "LEAN_TOOLCHAIN=$toolchain"
echo "PCMK_COMMIT=$pcmk"
