#!/bin/sh
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Build cib-txn-invalid.c against the Pacemaker the test-bed nodes run (the sanitizer build
# in /opt/pacemaker-san) and run it, to reproduce finding F-0015. Invoked as a command step
# of the cib-transaction-invalid scenario; the driver copies this script and its source into
# the shared control directory (/testbed-ctl/clients), so the build happens on the node, with
# the node's cc and the same prefix the daemons use (their IPC sockets then match).
#
# Built with the sanitizers, like oracle/harness/build.sh, so it loads the sanitizer
# libraries cleanly; the program itself is expected to be clean, so it leaves no report.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
prefix=${PCMK_PREFIX:-/opt/pacemaker-san}
pc="$prefix/lib/pkgconfig"
out=${OUT:-/tmp/cib-txn-invalid}

[ -e "$pc/pacemaker-cib.pc" ] || {
    echo "cib-txn-invalid.sh: $pc/pacemaker-cib.pc not found (run inside the oracle image)" >&2
    exit 1
}
flags=$(PKG_CONFIG_PATH="$pc" pkg-config --cflags --libs pacemaker pacemaker-cib glib-2.0 libxml-2.0)

# shellcheck disable=SC2086  # flags is a list of compiler and linker flags
cc -std=c11 -D_GNU_SOURCE -Wall -Wextra -Werror -fsanitize=address,undefined -O1 -g \
    "$here/cib-txn-invalid.c" -o "$out" $flags -Wl,-rpath,"$prefix/lib"

exec "$out"
