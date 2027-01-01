#!/bin/sh
# SPDX-License-Identifier: GPL-2.0-or-later
#
# node-stop.sh: stop Pacemaker and then corosync on this node in good order, as an administrator
# does before the node is removed from the cluster or rebooted. A command step of the scenarios
# controld-remove-* and controld-fence-news-*. The node's first process goes on, so a crash-reboot
# fault follows, which ends it and has the test bed boot the node again at the heal, or a fencing.
set -eu

# stop PROGRAM SECONDS: ask it to end, and wait until it has
stop() {
    pkill -TERM -x "$1" || { echo "node-stop.sh: $1 does not run" >&2; exit 1; }
    left=$(($2 * 5))
    while pgrep -x "$1" >/dev/null; do
        left=$((left - 1))
        [ "$left" -gt 0 ] || { echo "node-stop.sh: $1 did not end within $2 s" >&2; exit 1; }
        sleep 0.2
    done
}

stop pacemakerd 40
stop corosync 10
