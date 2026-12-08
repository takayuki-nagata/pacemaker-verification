#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# Checks of the shell scripts and the GitHub workflows, with the tools uv.lock pins (the dev
# group of pyproject.toml):
# - ShellCheck: every file of the work tree that git tracks or does not ignore, named *.sh or
#   starting with a #! line for sh or bash (the submodule is not this project's);
# - actionlint: .github/workflows/*.yml, with ShellCheck over their run: steps;
# - zizmor: the same workflows, for security problems; --offline, so that the result does
#   not depend on the network or a token (the audits that need GitHub's API, such as
#   impostor commits, are not run).
set -euo pipefail

command -v uv >/dev/null || {
  echo "check-shell: uv not found on PATH (https://docs.astral.sh/uv/)" >&2
  exit 2
}
cd "$(git rev-parse --show-toplevel)"

# Regular files only: the submodule's gitlink is a directory, and a file deleted from the
# work tree but not from the index is skipped. One awk reads the first line of every file.
mapfile -d '' candidates < <(git ls-files -z --cached --others --exclude-standard)
regular=()
for f in "${candidates[@]}"; do
  [ -f "$f" ] && [ ! -L "$f" ] && regular+=("./$f") # ./: awk must not read a=b or -x as such
done
mapfile -t files < <(awk 'FNR == 1 {
    if (FILENAME ~ /\.sh$/ || $0 ~ /^#!.*[\/ ](ba)?sh( |$)/) print substr(FILENAME, 3)
    nextfile
  }' "${regular[@]}")
[ ${#files[@]} -gt 0 ] || { echo "check-shell: no shell scripts found" >&2; exit 1; }

echo "check-shell: shellcheck on ${#files[@]} files"
uv run --locked --group dev shellcheck -- "${files[@]}"
uv run --locked --group dev actionlint
uv run --locked --group dev zizmor --offline --no-progress .github/workflows
