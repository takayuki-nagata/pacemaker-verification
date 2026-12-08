#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# Lint and type checks of the project's Python: ruff and mypy, at the versions uv.lock pins
# (the dev group of pyproject.toml). uv comes from PATH; it fetches the locked tools on
# first use. The settings, and what each tool covers, are in pyproject.toml.
set -euo pipefail

command -v uv >/dev/null || {
  echo "check-python: uv not found on PATH (https://docs.astral.sh/uv/)" >&2
  exit 2
}
cd "$(git rev-parse --show-toplevel)"

uv run --locked --group dev ruff check .
uv run --locked --group dev mypy
