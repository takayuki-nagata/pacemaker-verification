#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# Re-check every declaration of the project with leanchecker, the kernel checker bundled
# with the toolchain, from the compiled .olean files (run `lake build` first).
#
# leanchecker (v4.36.0) takes a module M as every module named M or M.*, and replays them
# in parallel; given more than one module, it may crash with a segmentation fault (not on
# every run). So it is run once per module, and a module that has submodules (such as the
# library root PcmkVerif) is skipped: its submodules are checked one by one, and
# CheckEnv.lean requires such a module to declare no constants. That skip is sound only
# together with CheckEnv.lean, which also requires every file here to be imported (an
# unimported file could make a module look like it has submodules); check_all.sh runs both.
# leanchecker finds a module's submodules among the .olean files, so a stale one left after
# renaming a module brings the crash back (`lake clean` removes it). `--fresh`, which checks
# exactly one module but also replays the Lean core, takes minutes per module.
set -euo pipefail

for cmd in git lake; do
  command -v "$cmd" >/dev/null || { echo "leanchecker: $cmd not found on PATH" >&2; exit 2; }
done
cd "$(git rev-parse --show-toplevel)"

mapfile -t all < <(
  git ls-files --cached --others --exclude-standard -- PcmkVerif.lean 'PcmkVerif/*.lean' \
    | sed -e 's/\.lean$//' -e 's|/|.|g' | sort -u
)
modules=()
skipped=0
for module in "${all[@]}"; do
  parent=0
  for other in "${all[@]}"; do
    [[ $other == "$module".* ]] && { parent=1; break; }
  done
  if [[ $parent -eq 1 ]]; then skipped=$((skipped + 1)); else modules+=("$module"); fi
done
if [[ ${#modules[@]} -eq 0 ]]; then
  echo "leanchecker: no modules found" >&2; exit 1
fi
for module in "${modules[@]}"; do
  lake env leanchecker "$module" || { echo "leanchecker: FAILED on $module" >&2; exit 1; }
done
echo "leanchecker: OK (${#modules[@]} modules; ${skipped} with submodules skipped)"
