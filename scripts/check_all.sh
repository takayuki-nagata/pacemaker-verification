#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# The checks that must pass before every commit (see AGENTS.md).
set -euo pipefail

for cmd in git python3 lake uv; do
  if ! command -v "$cmd" >/dev/null; then
    echo "check-all: $cmd not found on PATH (for lake, install elan and source its env file;" \
      "for uv, see https://docs.astral.sh/uv/)" >&2
    exit 2
  fi
done
cd "$(git rev-parse --show-toplevel)"

step() { echo "==> $*"; "$@"; }

step lake build
step lake exe pcmk-model --version
step scripts/run_leanchecker.sh
step python3 -I scripts/check_lean_hygiene.py
step scripts/check_upstream.sh
step lake env lean --run scripts/lean/CheckAxioms.lean
step lake env lean --run scripts/lean/SpecLock.lean --check
step scripts/check_python.sh
step scripts/check_shell.sh
step scripts/check_tests.sh
step python3 -I scripts/inventory.py check
step python3 -I scripts/check_public_safety.py --tree
echo "check-all: OK"
