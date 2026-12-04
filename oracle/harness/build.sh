#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Build the oracle harnesses against the Pacemaker installed in the oracle image:
#   oracle/harness/build.sh <output directory>
# Run inside the image (see oracle/Containerfile); PCMK_PREFIX overrides /opt/pacemaker.
# Checks first that libcrmcommon exports the internal symbols the harnesses declare.
set -euo pipefail

[ $# -eq 1 ] || { echo "usage: build.sh <output directory>" >&2; exit 2; }
out=$1
prefix=${PCMK_PREFIX:-/opt/pacemaker}
here=$(cd "$(dirname "$0")" && pwd)
lib="$prefix/lib/libcrmcommon.so"

[ -e "$lib" ] || { echo "build.sh: $lib not found (run inside the oracle image)" >&2; exit 1; }
symbols=$(nm -D --defined-only "$lib")
for sym in pcmk__add_scores pcmk__score_red pcmk__score_yellow pcmk__score_green \
           pcmk_parse_score pcmk_readable_score char2score; do
    grep -qE "[[:space:]]$sym\$" <<<"$symbols" || { echo "build.sh: $lib does not export $sym" >&2; exit 1; }
done

mkdir -p "$out"
cc -std=c11 -O2 -Wall -Wextra -Werror \
    -I"$prefix/include/pacemaker" \
    "$here/scores.c" -o "$out/scores" \
    -L"$prefix/lib" -Wl,-rpath,"$prefix/lib" -lcrmcommon
echo "build.sh: built $out/scores"
