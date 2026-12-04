#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# Re-check every declaration of the project with leanchecker, the kernel checker bundled
# with the toolchain, from the compiled .olean files (run `lake build` first).
#
# leanchecker (v4.36.0) is run once per module under PcmkVerif/: given several modules, or
# the library root PcmkVerif.lean (which only imports), it crashes with a segmentation
# fault. `--fresh`, which also replays the Lean core, takes minutes per module.
set -euo pipefail

for cmd in git lake; do
  command -v "$cmd" >/dev/null || { echo "leanchecker: $cmd not found on PATH" >&2; exit 2; }
done
cd "$(git rev-parse --show-toplevel)"

mapfile -t modules < <(
  git ls-files --cached --others --exclude-standard -- 'PcmkVerif/*.lean' \
    | sed -e 's/\.lean$//' -e 's|/|.|g' | sort -u
)
if [[ ${#modules[@]} -eq 0 ]]; then
  echo "leanchecker: no modules found" >&2; exit 1
fi
for module in "${modules[@]}"; do
  lake env leanchecker "$module" || { echo "leanchecker: FAILED on $module" >&2; exit 1; }
done
echo "leanchecker: OK (${#modules[@]} modules)"
