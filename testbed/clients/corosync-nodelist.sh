#!/bin/sh
# SPDX-License-Identifier: GPL-2.0-or-later
#
# corosync-nodelist.sh remove NODE | restore | reload: take a node out of the list of nodes in this
# node's corosync.conf (as testbed/lab.py writes it), put the file back as it was, or have corosync
# on all nodes that are up read their files again. Edit the file on every node that is up before the
# reload. A command step of the scenarios controld-remove-*.
set -eu

conf=${COROSYNC_CONF:-/etc/corosync/corosync.conf}

case "${1:-}" in
    remove)
        [ ! -e "$conf.all" ] || { echo "corosync-nodelist.sh: a node is out already" >&2; exit 1; }
        cp "$conf" "$conf.all"
        # a block "node { ... }" is kept back until its end shows whether it has the name
        awk -v name="${2:?a node}" '
            $1 == "node" && $2 == "{" { block = ""; inside = 1; drop = 0 }
            inside {
                block = block $0 "\n"
                if ($1 == "name:" && $2 == name) { drop = 1; found = 1 }
                if ($1 == "}") { inside = 0; if (!drop) printf "%s", block }
                next
            }
            { print }
            END { exit !found }
        ' "$conf.all" > "$conf.new" || {
            rm "$conf.all" "$conf.new"
            echo "corosync-nodelist.sh: no node $2 in $conf" >&2
            exit 1
        }
        cat "$conf.new" > "$conf"
        rm "$conf.new" ;;
    restore)
        [ -e "$conf.all" ] || { echo "corosync-nodelist.sh: no node is out" >&2; exit 1; }
        cat "$conf.all" > "$conf"
        rm "$conf.all" ;;
    reload)
        corosync-cfgtool -R ;;
    *)
        echo "usage: corosync-nodelist.sh remove NODE | restore | reload" >&2
        exit 2 ;;
esac
