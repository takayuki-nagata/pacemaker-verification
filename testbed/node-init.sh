#!/bin/sh
# SPDX-License-Identifier: GPL-2.0-or-later
#
# The first process of a test-bed node (PID 1 of its namespaces); started by testbed/lab.py
# with TESTBED_NODE, TESTBED_DISK, TESTBED_CTL and the daemons' environment.
# Mounts the node's disk and fresh volatile directories, starts corosync and, once corosync
# answers, pacemakerd; then reaps processes until the node is killed.
set -eu

disk=$TESTBED_DISK
hostname "$TESTBED_NODE"

# The node's disk (kept across a crash) and its volatile state (lost on a crash).
mount --bind "$disk/etc-corosync" /etc/corosync
mount --bind "$disk/var-lib-corosync" /var/lib/corosync
mount --bind "$disk/var-lib-pacemaker" /var/lib/pacemaker
mount --bind "$disk/var-log" /var/log
mount -t tmpfs -o mode=0755 tmpfs /run
mount -t tmpfs -o mode=1777 tmpfs /dev/shm
mount -t tmpfs -o mode=1777 tmpfs /tmp
mkdir -p /testbed-ctl
mount --bind "$TESTBED_CTL" /testbed-ctl
mkdir -p /run/corosync /run/crm

echo "$(date -u +%FT%T.%N) $TESTBED_NODE: starting corosync"
corosync -f &
tries=0
until corosync-cmapctl -g totem.cluster_name >/dev/null 2>&1; do
    tries=$((tries + 1))
    [ "$tries" -lt 300 ] || { echo "corosync did not answer" >&2; exit 1; }
    sleep 0.1
done

echo "$(date -u +%FT%T.%N) $TESTBED_NODE: starting pacemakerd"
pacemakerd &

# PID 1 must reap orphans; the shell's `wait` only knows its own children.
exec python3 -I -c '
import os, time
while True:
    try:
        os.waitpid(-1, 0)
    except ChildProcessError:
        time.sleep(1)
'
