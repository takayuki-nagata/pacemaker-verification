#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# The Python tests (tests/), in one pytest run under branch coverage, in uv's environment at
# the versions uv.lock pins. Then every measured file must keep the coverage that
# scripts/check_coverage.py records for it. The settings are in pyproject.toml; the data
# goes to .lake/coverage/.
set -euo pipefail

command -v uv >/dev/null || {
  echo "check-tests: uv not found on PATH (https://docs.astral.sh/uv/)" >&2
  exit 2
}
cd "$(git rev-parse --show-toplevel)"

rm -rf .lake/coverage
mkdir -p .lake/coverage
run() { uv run --locked --group dev "$@"; }
run coverage run -m pytest -q
run coverage json --quiet -o .lake/coverage/report.json
python3 -I scripts/check_coverage.py .lake/coverage/report.json
