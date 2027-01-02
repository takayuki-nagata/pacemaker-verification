#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Build the oracle harnesses (every oracle/harness/*.c, each into a program of its name)
# against the Pacemaker installed in the oracle image:
#   oracle/harness/build.sh <output directory>
# Run inside the image (see oracle/Containerfile); PCMK_PREFIX overrides /opt/pacemaker, and
# HARNESS_CFLAGS adds compiler flags. Against the sanitizer build, the harness must be built
# with the same sanitizers (ASan's runtime has to come first):
#   PCMK_PREFIX=/opt/pacemaker-san HARNESS_CFLAGS="-fsanitize=address,undefined" build.sh DIR
# The flags come from the pkg-config files Pacemaker installs (libcib's too, for cib.c, and
# libpe_status's and libpe_rules's, for rules.c and placement.c, and libpacemaker's, for
# placement.c);
# pacemaker.pc lists GLib and libxml2 only as private requirements, so they are named here
# to be linked. A harness that declares an internal symbol the library does not export
# fails to link.
set -euo pipefail

[ $# -eq 1 ] || { echo "usage: build.sh <output directory>" >&2; exit 2; }
out=$1
prefix=${PCMK_PREFIX:-/opt/pacemaker}
here=$(cd "$(dirname "$0")" && pwd)
pc="$prefix/lib/pkgconfig"

[ -e "$pc/pacemaker.pc" ] || { echo "build.sh: $pc/pacemaker.pc not found (run inside the oracle image)" >&2; exit 1; }
flags=$(PKG_CONFIG_PATH="$pc" pkg-config --cflags --libs pacemaker pacemaker-cib pacemaker-pe_status pacemaker-pe_rules libpacemaker glib-2.0 libxml-2.0)

mkdir -p "$out"
for src in "$here"/*.c; do
    name=$(basename "$src" .c)
    # shellcheck disable=SC2086  # HARNESS_CFLAGS and flags are lists of flags
    cc -std=c11 -D_GNU_SOURCE -O2 -Wall -Wextra -Werror ${HARNESS_CFLAGS:-} \
        "$src" -o "$out/$name" $flags -Wl,-rpath,"$prefix/lib"
    echo "build.sh: built $out/$name"
done
