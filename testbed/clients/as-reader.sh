#!/bin/sh
# SPDX-License-Identifier: GPL-2.0-or-later
#
# as-reader.sh COMMAND [ARG...]: run a command as the user tb-reader, who is in the group haclient
# and so may connect to Pacemaker's daemons, but is subject to its ACLs, unlike root and hacluster.
# The user is created when there is none. A command step of the scenario controld-remove-refused,
# whose ACLs let this user read the CIB only.
set -eu

user=tb-reader
id "$user" >/dev/null 2>&1 || useradd --no-create-home --gid haclient "$user"
exec runuser -u "$user" -- "$@"
