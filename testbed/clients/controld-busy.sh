#!/bin/sh
# SPDX-License-Identifier: GPL-2.0-or-later
#
# controld-busy.sh SECONDS: build controld-busy.c against the Pacemaker the test-bed nodes run
# (the sanitizer build in /opt/pacemaker-san), as cib-txn-invalid.sh does, and keep this node's
# controller busy until it has used SECONDS of user time. A command step of the scenarios
# controld-finalize-vote and controld-sync-timeout. It gives up after 50 s, before the driver
# would (60 s).
set -eu

here=$(cd "$(dirname "$0")" && pwd)
prefix=${PCMK_PREFIX:-/opt/pacemaker-san}
pc="$prefix/lib/pkgconfig"
out=${OUT:-/tmp/controld-busy}

flags=$(PKG_CONFIG_PATH="$pc" pkg-config --cflags --libs pacemaker glib-2.0 libxml-2.0)

# shellcheck disable=SC2086  # flags is a list of compiler and linker flags
cc -std=c11 -D_GNU_SOURCE -Wall -Wextra -Werror -fsanitize=address,undefined -O1 -g \
    "$here/controld-busy.c" -o "$out" $flags -Wl,-rpath,"$prefix/lib"

exec "$out" "$(pgrep -f 'libexec/pacemaker/pacemaker-controld( |$)')" "$1" 50
