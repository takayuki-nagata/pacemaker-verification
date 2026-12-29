#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-or-later
# The host's side of the test bed's stops at points of code; testbed/probe.py describes the
# exchange of files. Run it on the host of the test bed's container, as the user that runs
# the container, with sudo for bpftrace (a kernel with BTF; testbed/README.md), from a copy
# outside the directory the container mounts (the container could change this file there):
#
#   host-probe.sh DIR          serve the requests in DIR (the work tree's .lake/probe as the
#                              host sees it, an absolute path) until DIR/quit exists
#   host-probe.sh --check FILE check a request and print the bpftrace program it makes
#
# Only values that pass the fixed rules below go into a fixed program: a daemon and an
# object of the lists, a C identifier, nodes nodeN, entry or return, and a stop of at most
# MAX_STOP_LIMIT seconds. The file to probe is found in the container's tree, which the
# container controls: its path must have plain characters and no link below the process's
# root. The program stops one process (SIGSTOP from the probe), prints it and ends; this
# script then lets the process go on by itself when the test bed has not done so within
# max_stop seconds, when it cancels the request, or when this script ends. bpftrace runs
# with --unsafe for signal() alone (no system()). The helper works inside DIR (its working
# directory, so that a later change of the path does not move it) and replaces files there,
# never writing through a link.
# BPFTRACE replaces "sudo bpftrace" and PROBE_PREFIX the build's directory as seen through
# the daemon's /proc/<pid>/root (both for the tests).
set -uo pipefail

BPFTRACE=${BPFTRACE:-sudo bpftrace}
ARM_WAIT=60      # seconds bpftrace may take to attach
MAX_STOP_LIMIT=60 # testbed/probe.py MAX_STOP_LIMIT
STOP_WAIT=600    # seconds a probe may wait for its stop (testbed/probe.py STOP_WAIT)
POLL=0.05
held=""          # the pid of a process stopped and not yet seen going on

why=""
path=""
refuse() {
  why=$1
  return 1
}

# read_request FILE: sets daemon, object, function, where, nodes and max_stop, or sets `why`.
read_request() {
  daemon="" object="" function="" where="" nodes="" max_stop=""
  local line k v
  [ -f "$1" ] && [ ! -L "$1" ] || { refuse "not a regular file"; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    k=${line%%=*}
    v=${line#*=}
    [ "$k" != "$line" ] || { refuse "a line is not key=value"; return 1; }
    case $k in
      daemon) daemon=$v ;;
      object) object=$v ;;
      function) function=$v ;;
      where) where=$v ;;
      nodes) nodes=$v ;;
      max_stop) max_stop=$v ;;
      *) refuse "unknown key"; return 1 ;;
    esac
  done <"$1"
  case $daemon in
    pacemaker-attrd | pacemaker-based | pacemaker-controld | pacemaker-execd | \
      pacemaker-fenced | pacemaker-schedulerd) ;;
    *) refuse "daemon not allowed"; return 1 ;;
  esac
  case $object in
    "$daemon" | libcib | libcrmcluster | libcrmcommon) ;;
    *) refuse "object not allowed"; return 1 ;;
  esac
  [[ $function =~ ^[A-Za-z_][A-Za-z0-9_]{0,127}$ ]] || { refuse "function is not a C identifier"; return 1; }
  [[ $where == entry || $where == return ]] || { refuse "where is not entry or return"; return 1; }
  [[ $nodes =~ ^node[0-9]{1,2}(,node[0-9]{1,2})*$ ]] || { refuse "nodes are not nodeN,..."; return 1; }
  [[ $max_stop =~ ^[1-9][0-9]?$ ]] && [ "$max_stop" -le "$MAX_STOP_LIMIT" ] ||
    { refuse "max_stop is not 1 to $MAX_STOP_LIMIT"; return 1; }
}

# plain BASE REL: BASE/REL is a regular file, and no component of REL is a link (an
# absolute link below /proc/<pid>/root would lead into the host's own tree).
plain() {
  local p=$1 c
  local IFS=/
  for c in $2; do
    p=$p/$c
    [ -L "$p" ] && return 1
  done
  [ -f "$p" ]
}

# object_path: sets `path`, the file to probe, through the first process of the daemon in
# whose root it is found (a daemon's short-lived children come and go), or PROBE_PREFIX; or
# sets `why`.
object_path() {
  local pid
  if [ -n "${PROBE_PREFIX:-}" ]; then
    find_object "$PROBE_PREFIX" ""
    return
  fi
  for pid in $(pgrep -f "libexec/pacemaker/$daemon( |\$)"); do
    find_object "/proc/$pid/root" opt/pacemaker-san/ && return 0
  done
  [ -n "$why" ] || why="no $daemon runs"
  return 1
}

# find_object BASE BUILD: sets `path` to the object's file in BASE/BUILD, or sets `why`.
find_object() {
  local base=$1 build=$2 rel f name
  path=""
  if [ "$object" = "$daemon" ]; then
    rel=${build}libexec/pacemaker/$daemon
    plain "$base" "$rel" && path=$base/$rel
  else
    for f in "$base/${build}lib/$object".so.*; do
      name=${f##*/}
      [[ $name =~ ^lib(cib|crmcluster|crmcommon)\.so\.[0-9]+(\.[0-9]+)*$ ]] || continue
      rel=${build}lib/$name
      plain "$base" "$rel" && { path=$base/$rel; break; }
    done
  fi
  [ -n "$path" ] || { refuse "no plain file for $object"; return 1; }
  [[ $path =~ ^[A-Za-z0-9/._+-]+$ ]] || { refuse "the path of $object has other characters"; return 1; }
}

# program PATH: the bpftrace program of the request read last.
program() {
  local probe=uprobe cond="" n
  [ "$where" = return ] && probe=uretprobe
  for n in ${nodes//,/ }; do
    cond="${cond:+$cond || }\$n == \"$n\""
  done
  cat <<EOF
BEGIN { printf("ARMED\n"); }
$probe:$1:$function /comm == "${daemon:0:15}" && @done == 0/ {
  \$n = curtask->nsproxy->uts_ns->name.nodename;
  if ($cond) { @done = 1; signal("SIGSTOP"); printf("STOP %s %d\n", \$n, pid); exit(); }
}
EOF
}

# put ID SUFFIX TEXT: write ID.SUFFIX (in DIR, the working directory) by renaming a
# private file over it: a link the container put there is replaced, not followed.
put() {
  printf '%b' "$3" >"$work/put" && mv -fT -- "$work/put" "$1.$2" ||
    echo "host-probe: cannot write $1.$2" >&2
}

state() { ps -o stat= -p "$1" 2>/dev/null | cut -c1; }

# cancelled ID: the test bed no longer wants the stop, or the helper is to quit.
cancelled() { [ -e "$1.cancel" ] || [ -e quit ]; }

# end BPID: stop bpftrace (sudo passes the signal on) and wait for it.
end() {
  kill "$1" 2>/dev/null
  wait "$1" 2>/dev/null
}

# go_on FILE: let every process go on that bpftrace's output FILE names as stopped.
go_on() {
  local pid
  while read -r _ _ pid; do
    kill -CONT "$pid" 2>/dev/null || true
  done < <(grep '^STOP ' "$1")
}

# handle ID: serve one request.
handle() {
  local id=$1 prog out=$work/$1.out bpid t node pid
  local -a stops
  # Take at most 4 KiB of a regular file (no link, no directory, no FIFO), then remove it.
  if [ -f "$id.request" ] && [ ! -L "$id.request" ]; then
    head -c 4096 -- "$id.request" >"$work/$id.request" 2>/dev/null
  else
    : >"$work/$id.request"
  fi
  rm -f -- "$id.request" 2>/dev/null
  if ! read_request "$work/$id.request" || ! object_path; then
    put "$id" error "refused: $why\n"
    return 0
  fi
  prog=$(program "$path")
  $BPFTRACE -B line -q --unsafe -e "$prog" >"$out" 2>&1 &
  bpid=$!
  t=0
  until grep -qx ARMED "$out"; do
    if ! kill -0 "$bpid" 2>/dev/null; then
      grep -qx ARMED "$out" && break # written after the look above
      put "$id" error "bpftrace ended: $(tail -n 3 "$out")\n"
      return 0
    fi
    if cancelled "$id" || [ "$t" -ge $((ARM_WAIT * 20)) ]; then
      end "$bpid"
      go_on "$out" # it may have stopped one meanwhile
      put "$id" error "not attached (cancelled or timed out)\n"
      return 0
    fi
    sleep "$POLL"
    t=$((t + 1))
  done
  put "$id" armed ""
  t=0
  until grep -q '^STOP ' "$out"; do
    if ! kill -0 "$bpid" 2>/dev/null; then
      grep -q '^STOP ' "$out" && break # written after the look above
      put "$id" error "bpftrace ended without a stop: $(tail -n 3 "$out")\n"
      return 0
    fi
    if cancelled "$id"; then
      end "$bpid"
      go_on "$out" # it may have stopped one meanwhile
      return 0
    fi
    if [ "$t" -ge $((STOP_WAIT * 20)) ]; then
      end "$bpid"
      go_on "$out"
      put "$id" error "no stop within $STOP_WAIT s\n"
      return 0
    fi
    sleep "$POLL"
    t=$((t + 1))
  done
  t=$(date +%s%N)
  wait "$bpid" 2>/dev/null
  mapfile -t stops < <(grep '^STOP ' "$out")
  if [ "${#stops[@]}" -ne 1 ]; then # two processes passed the probe at once
    go_on "$out"
    put "$id" error "${#stops[@]} processes stopped at once; all went on\n"
    return 0
  fi
  read -r _ node pid <<<"${stops[0]}"
  held=$pid
  put "$id" stopped "node=$node\npid=$pid\ntime=$t\n"
  t=0
  while [ "$(state "$pid")" != T ] && [ "$t" -lt 20 ]; do # the signal is taken on the way out
    sleep "$POLL"
    t=$((t + 1))
  done
  t=0
  while [ "$(state "$pid")" = T ]; do
    if cancelled "$id"; then
      break
    fi
    if [ "$t" -ge $((max_stop * 20)) ]; then
      kill -CONT "$pid" 2>/dev/null
      put "$id" expired ""
      break
    fi
    sleep "$POLL"
    t=$((t + 1))
  done
  kill -CONT "$pid" 2>/dev/null # goes on in any case (cancelled, quit, or a stop not yet taken)
  held=""
}

serve() {
  local dir=$1 req id seen=" "
  [[ $dir == /* ]] || { echo "host-probe: DIR must be an absolute path" >&2; exit 2; }
  if ! { mkdir -p -- "$dir" && [ ! -L "$dir" ] && [ "$(realpath -e -- "$dir")" = "${dir%/}" ] &&
    cd -- "$dir"; }; then
    echo "host-probe: $dir is not a plain directory" >&2
    exit 2
  fi
  work=$(mktemp -d) || exit 2
  trap 'if [ -n "$held" ]; then kill -CONT "$held"; fi; jobs -p | xargs -r kill; rm -rf "$work"' EXIT
  put helper version "bpftrace=$($BPFTRACE --version 2>&1 | head -n 1)\n"
  echo "host-probe: serving $dir" >&2
  while [ ! -e quit ]; do
    for req in *.request; do
      [ -e "$req" ] || [ -L "$req" ] || continue
      id=${req%.request}
      if [[ $seen == *" $id "* ]]; then
        continue # one that could not be removed (a directory)
      elif [[ $id =~ ^[0-9a-f]{16}$ ]]; then
        seen="$seen$id "
        handle "$id"
        echo "host-probe: $id done" >&2
      else
        rm -f -- "$req"
      fi
    done
    sleep 0.2
  done
}

case ${1:-} in
  --check)
    [ $# -eq 2 ] || { echo "usage: $0 --check FILE" >&2; exit 2; }
    read_request "$2" || { echo "host-probe: refused: $why" >&2; exit 1; }
    object_path || { echo "host-probe: refused: $why" >&2; exit 1; }
    program "$path"
    ;;
  "" | -*)
    echo "usage: $0 DIR | --check FILE" >&2
    exit 2
    ;;
  *)
    [ $# -eq 1 ] || { echo "usage: $0 DIR" >&2; exit 2; }
    serve "$1"
    ;;
esac
