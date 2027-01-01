# SPDX-License-Identifier: GPL-2.0-or-later
"""Checks of a run made from outside, without a model of Pacemaker.

Each check returns (ok, details). A run passes when every check passes. The checks read
the run directory (sanitizer logs), the merged trace (events.jsonl) and the final
snapshot the driver took after every fault had healed and the cluster had settled.

    sanitizer       no AddressSanitizer or UBSan report from any process
    crash           no subdaemon exited unexpectedly, and every daemon runs at the end. In
                    the window after a daemon was killed on purpose (see `cascades`), one
                    respawn of that daemon on that node is expected, and one of each daemon
                    that exits by design when it loses the killed one (DEPENDENTS)
    bad-news        no log line of the kinds that mean an internal error (crit, election
                    storms, assertions, I_ERROR). In the same window, lost connections and
                    the controller's I_ERROR on losing the killed daemon are expected on that
                    node; storms, loops and assertions never are. CIB digest mismatches,
                    which the CIB manager repairs by resending its CIB, are counted, not
                    failed
    single-dc       at the end every node sees every node online and the same DC
    cib-agree       at the end every node has the same CIB (version and content)
    cib-replace-split
                    no CIB manager applied a replacement of the CIB (a peer's sync) that
                    another rejected because its own CIB was newer: the one that applied it
                    lost updates the other kept (finding F-0010). Read from the CIB
                    managers' logs, in the order of each node's file
    cib-failed-create
                    a `cibadmin --create` that failed left nothing behind: a query by XPath
                    gives the same after it as before it (finding F-0017). Judged only where
                    the driver made the same query on the same node before and after, with no
                    other command than queries of the CIB in between. That a failed change has
                    no effect is this project's expectation (it holds for the sections other
                    than status), not something Pacemaker's documentation is known to promise
    removed-gone    a node that `crm_node --remove` removed with success is gone: until it is
                    booted again, or removed once more, no query of the nodes in the CIB finds it
                    (findings F-0028 and F-0029), and no `crm_node --list`, which gives what the
                    controller of its node knows, names it. Judged only by such queries of the driver.
                    That the node also stays away is this project's expectation
    dc-missing      no node goes without a DC for 150 s in which the driver injects and heals nothing
                    (finding F-0030). Judged only by the driver's `crmadmin -D`. The time is longer
                    than dc-deadtime and election-timeout by default (20 s and 2 min): after the one a
                    controller that waits starts an election, and after the other the one that
                    started an election takes itself for the winner. That there is a DC then is this
                    project's expectation
    lost-noticed    a node that the driver turned off or crashed 60 s ago or earlier, and did not boot
                    since, is no member of the cluster in the CIB. Judged only by the driver's queries
                    for its node_state. That the cluster knows by then is this project's expectation
    attrd-converge  at the end every node gives the same value of every attribute used
    wait-local      a client of attrd_updater --wait=local is answered only while its node
                    applies an update of its own, never one that came from another node:
                    upstream answers the waiting client whose key equals the call ID of the
                    update being applied, without checking which node sent it (finding
                    F-0004). Read from the attribute manager's log, in the
                    order of each node's file
    wait-cluster-stable
                    a client of attrd_updater --wait=cluster that is answered successfully
                    is answered only after every peer of its node's attribute manager has
                    applied the value (finding F-0005: upstream waits only for the peers
                    whose protocol version it has received since they last joined). Judged
                    only where the peers did not change, the manager did not restart and no
                    wait timed out on that node during the request; read from the attribute
                    managers' logs and the driver's commands
    exclusive       no primitive was active on two nodes at once: a start counts from when
                    it begins until a stop ends successfully or the node is powered off,
                    which the test bed does for real when it fences
    quiesce         the cluster settled (S_IDLE, all nodes online) after the faults healed

The lines of the attribute manager that wait-local and wait-cluster-stable read, and those of
the CIB manager and the controller that cib-replace-split reads, are those of the calls
testbed/logcat.py lists, read by their call; a line of those daemons that names no call fails
the checks that read them, since it may be one of those calls. The words bad-news and
crash look for may come from any call and are matched in the text.

`error:` lines are counted in the summary but are not a failure by themselves: several are
expected under injected faults.

Crashes are seen through pacemakerd's respawns and the sanitizer reports, not through core
files: where cores go is the kernel's core_pattern, which belongs to the host and which the
test bed cannot set (a host that pipes cores to its own handler keeps them out of the
container's sight), and AddressSanitizer by default turns off core dumps of the subdaemons
(its disable_coredump option on 64-bit systems).
"""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path
from typing import Any, NamedTuple

from testbed import logcat

DAEMONS = ("pacemakerd", "pacemaker-attrd", "pacemaker-based", "pacemaker-controld",
           "pacemaker-execd", "pacemaker-fenced", "pacemaker-schedulerd")
RESPAWN = re.compile(r"Respawning (\S+) subdaemon after unexpected exit")
# The lines Pacemaker 2.1.11 logs for these conditions (and glibc's message of a failed
# assert(), should a daemon's standard error reach a log)
BAD_NEWS = (
    "election storm detected",  # lib/cluster/election.c: "<name> election storm detected"
    "We appear to be in an election loop",  # daemons/controld/controld_timers.c
    "share the same cluster nodeid",  # lib/cluster/membership.c
    "Triggered fatal assertion",  # lib/common/results.c
    "I_ERROR",  # daemons/controld/controld_fsa.c: "Input I_ERROR received in state ..."
)
FAILED_ASSERTION = re.compile(r"Assertion .* failed")
# After an injected daemon-crash the other subdaemons of that node may lose their connection
# to it, exit and be respawned (or the node be fenced): expected for this long, on that node.
CASCADE_NS = 120 * 1_000_000_000
# The fault event is recorded after pkill returns, and log times have millisecond precision.
CASCADE_EARLY_NS = 1_000_000_000
# crit lines that follow from losing a daemon of the same node
CASCADE_NEWS = re.compile(r"Lost connection to |Connection to .* (closed|lost)|shutting down")
# Subdaemons that exit by design when they lose the connection to the killed one, so that
# pacemakerd respawns them too
DEPENDENTS = {
    "pacemaker-based": (
        "pacemaker-attrd",  # daemons/attrd/attrd_cib.c:attrd_cib_destroy_cb -> attrd_shutdown
        "pacemaker-controld",  # daemons/controld/controld_cib.c:handle_cib_disconnect -> I_ERROR
        "pacemaker-fenced",  # daemons/fenced/fenced_cib.c:cib_connection_destroy -> stonith_shutdown
    ),
    "pacemaker-execd": (
        "pacemaker-controld",  # daemons/controld/controld_execd.c:lrm_connection_destroy -> I_ERROR
    ),
}
# The controller's I_ERROR on losing the killed daemon, named by the function that raised it
# (daemons/controld/controld_fsa.c): "Input I_ERROR received in state ... from <function>",
# the transition it causes, "State transition ... -> S_RECOVERY | input=I_ERROR ...
# origin=<function>", and at debug "Processing I_ERROR: [ state=... origin=<function> ]"
DISCONNECT_ERRORS = {
    "pacemaker-based": re.compile(r"I_ERROR\b.*(from |origin=)handle_cib_disconnect\b"),
    "pacemaker-execd": re.compile(r"I_ERROR\b.*(from |origin=)lrm_connection_destroy\b"),
}
# Faults that change the membership, and with it what every node's daemons do, whichever
# node they are injected on
MEMBERSHIP_FAULTS = {"partition", "hang", "crash-reboot", "fence-failure"}
# The CIB manager compares digests with its peers and, when they differ, logs this and
# resends its CIB to them: the designed repair, expected after partitions and rejoins.
# Counted in the summary; whether the CIBs agree in the end is cib-agree's question.
CIB_RESYNC = re.compile(r"Local CIB .* differs from ")
VOLATILE_CIB_ATTRS = ("cib-last-written", "update-origin", "update-client", "update-user",
                      "execution-date", "have-quorum")
CIB_VERSION = ("admin_epoch", "epoch", "num_updates")  # attributes of the CIB's root
PRIMITIVES = ("p1", "p2")


def sanitizer(run_dir: Path, nodes: list[str]) -> tuple[bool, list[str]]:
    found = []
    for n in nodes:
        for p in sorted((run_dir / n / "var-log" / "sanitizer").glob("*")):
            if p.is_file() and p.stat().st_size > 0:
                head = p.read_text(errors="replace").strip().splitlines()[:3]
                found.append(f"{n}: {p.name}: {' | '.join(head)}")
    return not found, found


class Window(NamedTuple):
    node: str
    daemon: str
    lo: int
    hi: int


def _fault_nodes(ev: dict[str, Any]) -> set[str]:
    if "node" in ev:
        return {ev["node"]}
    if "nodes" in ev:
        return set(ev["nodes"])
    return {n for g in ev.get("groups", []) for n in g}


def _closes(ev: dict[str, Any], node: str) -> bool:
    """Whether a driver event ends the window of an earlier kill on `node`: what follows it
    may be its doing rather than the kill's. A fault, or the end of a fault, that involves
    the node or changes the membership; the end of every fault; a node powered off or on
    (fencing, crash-reboot, heal), which changes the membership. Another kill on the node
    opens its own window; a kill on another node, or the end of a kill (pacemakerd respawns
    the daemon by itself), leaves the window open."""
    typ, fid = ev.get("type"), ev.get("id")
    if typ in ("heal-all", "power"):
        return True
    if typ not in ("fault", "heal"):
        return False
    if fid == "daemon-crash":
        return typ == "fault" and node in _fault_nodes(ev)
    return node in _fault_nodes(ev) or fid in MEMBERSHIP_FAULTS


def cascades(events: list[dict[str, Any]]) -> list[Window]:
    """The windows after each injected daemon-crash. A window opens CASCADE_EARLY_NS before
    the recorded kill and closes CASCADE_NS later, or CASCADE_EARLY_NS before the next driver
    event that `_closes` it, if sooner; but it lasts at least until that event or until
    CASCADE_EARLY_NS after the kill, whichever comes first: what follows the kill closely,
    before the event, is taken as the kill's doing. (So the end never moves back as the
    closing event comes later.)"""
    driver = sorted((ev for ev in events if ev.get("src") == "driver"), key=lambda ev: ev["t"])
    windows = []
    for i, ev in enumerate(driver):
        if ev.get("type") != "fault" or ev.get("id") != "daemon-crash":
            continue
        end = ev["t"] + CASCADE_NS
        for later in driver[i + 1:]:
            if later["t"] - CASCADE_EARLY_NS > end:
                break
            if _closes(later, ev["node"]):
                floor = min(later["t"], ev["t"] + CASCADE_EARLY_NS)
                end = min(end, max(later["t"] - CASCADE_EARLY_NS, floor))
                break
        windows.append(Window(ev["node"], ev["daemon"], ev["t"] - CASCADE_EARLY_NS, end))
    return windows


def _windows_at(windows: list[Window], node: str, t: int) -> list[Window]:
    return [w for w in windows if w.node == node and w.lo <= t <= w.hi]


def crash(nodes: list[str], events: list[dict[str, Any]], snapshot: dict[str, Any]) -> tuple[bool, list[str]]:
    """Unexpected respawns. Each window after an injected daemon-crash explains one respawn,
    on its node, of the killed daemon and of each of its DEPENDENTS; any other respawn (a
    second one in the window, one of an unrelated daemon, one outside every window) counts."""
    windows = cascades(events)
    budget = [{w.daemon: 1, **dict.fromkeys(DEPENDENTS.get(w.daemon, ()), 1)} for w in windows]
    unexplained: dict[tuple[str, str], int] = defaultdict(int)
    for ev in sorted(events, key=lambda ev: ev.get("t", 0)):
        if ev.get("type") != "log" or not ev.get("src", "").endswith("/pacemakerd"):
            continue
        m = RESPAWN.search(ev.get("msg", ""))
        if not m:
            continue
        node, daemon = ev["src"].split("/")[0], m.group(1)
        for i, w in enumerate(windows):
            if w.node == node and w.lo <= ev["t"] <= w.hi and budget[i].get(daemon, 0) > 0:
                budget[i][daemon] -= 1
                break
        else:
            unexplained[(node, daemon)] += 1
    problems = [f"{n}: {d} exited unexpectedly {k} time(s) that no daemon kill explains"
                for (n, d), k in sorted(unexplained.items())]
    for n in nodes:
        missing = [d for d in DAEMONS if d not in snapshot.get(n, {}).get("daemons", [])]
        if missing:
            problems.append(f"{n}: not running at the end: {', '.join(missing)}")
    return not problems, problems


def bad_news(events: list[dict[str, Any]]) -> tuple[bool, list[str], int, int]:
    """Lines that mean an internal error. In the window of a kill on the line's node, the
    controller's I_ERROR on losing the killed daemon and crit lines about lost connections
    are expected; every other line of BAD_NEWS or a failed assertion (storms, loops) is not."""
    found, errors, resyncs = [], 0, 0
    windows = cascades(events)
    for ev in events:
        if ev.get("type") != "log":
            continue
        if ev.get("sev") == "error":
            errors += 1
        msg = ev.get("msg", ev.get("raw", ""))
        here = _windows_at(windows, ev["src"].split("/")[0], ev.get("t", 0))
        if any(text in msg for text in BAD_NEWS) or FAILED_ASSERTION.search(msg):
            if not any(w.daemon in DISCONNECT_ERRORS and DISCONNECT_ERRORS[w.daemon].search(msg)
                       for w in here):
                found.append(f"{ev['src']}: {ev.get('sev', '?')}: {msg[:200]}")
        elif CIB_RESYNC.search(msg):
            resyncs += 1
        elif ev.get("sev") in ("crit", "alert", "emerg") and not (here and CASCADE_NEWS.search(msg)):
            found.append(f"{ev['src']}: {ev.get('sev', '?')}: {msg[:200]}")
    return not found, found[:50], errors, resyncs


def _line(ev: dict[str, Any]) -> logcat.Line | None:
    """The line of the log event `ev` as testbed/logcat.py reads it, or None for one of a call it
    does not list. A line that does not fit its call's format is not read either."""
    try:
        return logcat.parse(ev)
    except logcat.LogFormatError:
        return None


def _daemon_lines(events: list[dict[str, Any]], *daemons: str
                  ) -> tuple[dict[str, list[dict[str, Any]]], list[str]]:
    """The log lines of the daemons by node, in the order of the events, and a problem for every
    node and daemon with lines that name no call (logcat.names_call): those would be skipped
    without a sign."""
    by_node: dict[str, list[dict[str, Any]]] = defaultdict(list)
    unnamed: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for ev in events:
        node, _, prog = str(ev.get("src", "")).partition("/")
        if ev.get("type") == "log" and prog in daemons:
            if logcat.names_call(ev):
                by_node[node].append(ev)
            else:
                unnamed[node, prog].append(ev)
    problems = [f"{node}: {len(evs)} lines of {prog} name no call, the first: "
                f"{evs[0].get('msg', evs[0].get('raw', ''))[:200]!r}"
                for (node, prog), evs in sorted(unnamed.items())]
    return by_node, problems


def _attrd_lines(events: list[dict[str, Any]]) -> tuple[dict[str, list[dict[str, Any]]], list[str]]:
    """The log lines of the attribute managers by node (see _daemon_lines)."""
    return _daemon_lines(events, "pacemaker-attrd")


# The reasons cib_process_replace gives for keeping a CIB that is newer than the replacement
NEWER = ("admin_epoch", "epoch", "num_updates")


def cib_replace_split(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """A replacement of the CIB that some CIB managers applied while others rejected it because
    their CIB was newer (finding F-0010).

    A sync to all (sync_our_cib after a join) reaches every CIB manager, its sender's
    included, in corosync's order, after the same updates; one that rejects it has counted
    updates ordered before it that the replacement lacks, so one that applies it ends without
    them, whether it had applied them or not. The same replacement is told by its sender and
    version, counted in the order of each node's log (the k-th replacement of that sender and
    version on one node is the k-th on another). Only replacements that their sender logged
    as well are judged: the DC's ping sends its CIB to one peer at a time, and those
    replacements, which only their receiver logs, are separate messages. Rejections for
    another reason than a newer version (a digest that does not match) are not counted.

    A replacement every node rejects, or every node applies, is not judged. Limits: a node
    that missed a sync (down, parted, or its CIB manager restarting) while the sender sends
    one of the same version again counts them differently from the others, and a ping's
    replacement of the same sender and version as a sync to all is counted with it. Each
    problem names the DC that the controller of each node that applied it knew of when it
    did, by its last `Set DC` or `Unset DC` line; a new process of the controller knows none
    until it logs one."""
    by_node, found = _daemon_lines(events, "pacemaker-based", "pacemaker-controld")
    # (sender, version, k) -> node -> (applied, the DC it knew if so, else the reason)
    seen: dict[tuple[str, str, int], dict[str, tuple[bool, str]]] = defaultdict(dict)
    for node, evs in sorted(by_node.items()):
        dc, controller, count = "none", None, defaultdict[tuple[str, str], int](int)
        for ev in sorted(evs, key=lambda e: e.get("seq", 0)):
            if ev["src"].endswith("/pacemaker-controld") and ev.get("pid") != controller:
                dc, controller = "none", ev.get("pid")  # a new controller knows no DC
            line = _line(ev)
            if line is None:
                continue
            f = line.fields
            if line.kind == "dc-set":
                dc = f["dc"]
            elif line.kind == "dc-unset":
                dc = "none"
            elif line.kind in ("cib-replaced", "cib-replace-rejected"):
                version = f"{f['admin_epoch']}.{f['epoch']}.{f['num_updates']}"
                key = (f["peer"], version)
                applied = line.kind == "cib-replaced"
                seen[(*key, count[key])][node] = (applied, dc if applied else f["reason"])
                count[key] += 1
    for (peer, version, _), outcome in seen.items():
        if peer not in outcome:
            continue
        took = {n: dc for n, (ok, dc) in outcome.items() if ok}
        rejected = {n: why for n, (ok, why) in outcome.items() if not ok and why in NEWER}
        if took and rejected:
            found.append(f"replacement {version} from {peer}: applied by "
                         + ", ".join(f"{n} (DC {dc})" for n, dc in sorted(took.items()))
                         + ", rejected by "
                         + ", ".join(f"{n} ({why} greater)" for n, why in sorted(rejected.items())))
    return not found, found[:50]


class Command(NamedTuple):
    """A command of the driver: `end` is None when it may still have an effect after it."""
    node: str
    argv: list[str]
    start: int
    end: int | None
    rc: int | None
    stdout: str


# What a command exits with that lost its connection, or gave up waiting for the answer
# (CRM_EX_OSERR for ECOMM, when the daemon goes before it answers, CRM_EX_DISCONNECT,
# CRM_EX_TIMEOUT): its request may still be carried out
UNANSWERED = (71, 102, 124)


def _commands(events: list[dict[str, Any]]) -> list[Command]:
    """The commands the driver issued, in the order they began."""
    driver = [ev for ev in events if ev.get("src") == "driver"]
    ends = {ev["op_id"]: ev for ev in driver if ev.get("type") == "op-end"}
    out = []
    for ev in driver:
        if ev.get("type") == "op-start":
            end = ends.get(ev["op_id"], {})
            # one that timed out, here or by itself, may still have its effect
            done = end.get("rc") not in (None, *UNANSWERED)
            out.append(Command(ev["node"], ev["argv"], ev["t"], end["t"] if done else None,
                               end.get("rc"), end.get("stdout", "")))
    return sorted(out, key=lambda c: c.start)


def _cibadmin(c: Command, *options: str) -> bool:
    """Whether the command is a cibadmin with one of the options, spelled as given."""
    return c.argv[0] == "cibadmin" and any(o in c.argv for o in options)


FOUND, NO_SUCH = 0, 105  # what a query of cibadmin exits with (CRM_EX_OK, CRM_EX_NOSUCH)


def _queries(commands: list[Command]) -> dict[tuple[str, tuple[str, ...]], Command]:
    """The queries by XPath that were answered (that something matches, or that nothing does),
    by node and command line; the last of each."""
    return {(c.node, tuple(c.argv)): c for c in commands
            if _cibadmin(c, "-A", "--xpath") and c.rc in (FOUND, NO_SUCH)}


def cib_failed_create(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Failed `cibadmin --create` commands after which a query by XPath gives something else
    than before.

    The commands are split by those that are not queries of the CIB. For a failed create, the
    last of each query between the command before it and the create is compared with the last of
    the same query on the same node between the create and the command after it: exit status
    (matches or none) and output. Not judged: a query that overlaps a command that is not a query,
    or follows one without a normal end (it may take effect at any time), one that failed
    otherwise, and one without its counterpart.

    What else changes the CIB is not told apart: the query must select only what the test
    bed's own commands write. A peer processes the create a little later than the node that
    answers the client, so a query on a peer must leave it time (a wait for the cluster to
    settle does). The trace keeps the last 2000 characters of an output, so a difference before
    them is not seen: the query must match little."""
    commands, found = _commands(events), []
    others = [i for i, c in enumerate(commands) if not _cibadmin(c, "-Q", "--query")]
    busy = float("-inf")  # until when the commands before the create that are not queries ran
    for k, i in enumerate(others):
        create = commands[i]
        first = others[k - 1] + 1 if k else 0
        last = others[k + 1] if k + 1 < len(others) else len(commands)
        free, busy = busy, max(busy, float("inf") if create.end is None else create.end)
        if create.end is None or create.rc == 0 or not _cibadmin(create, "-C", "--create"):
            continue
        until = commands[last].start if last < len(commands) else float("inf")
        before = _queries([q for q in commands[first:i]
                           if q.start > free and q.end is not None and q.end < create.start])
        after = _queries([q for q in commands[i + 1:last]
                          if q.start > busy and q.end is not None and q.end < until])
        for key, was in sorted(before.items()):
            now = after.get(key)
            if now is not None and (was.rc, was.stdout) != (now.rc, now.stdout):
                found.append(f"{was.node}: {' '.join(create.argv)} on {create.node} failed with "
                             f"{create.rc}, but {' '.join(was.argv)} changed: exit {was.rc} "
                             f"{was.stdout.strip()[:200]!r} before, exit {now.rc} "
                             f"{now.stdout.strip()[:200]!r} after")
    return not found, found[:50]


def _removal(c: Command) -> str | None:
    """The node that a `crm_node --remove` is to remove, also if another program runs it. Only a name is
    understood, given as `-R NAME`, `--remove NAME` or `--remove=NAME`."""
    words = c.argv[c.argv.index("crm_node") + 1:] if "crm_node" in c.argv else []
    for i, word in enumerate(words):
        if word in ("-R", "--remove"):
            return words[i + 1] if i + 1 < len(words) else None
        if word.startswith("--remove="):
            return word.partition("=")[2]
    return None


def _shows_node(c: Command, node: str) -> tuple[str, bool] | None:
    """For a query that tells whether the cluster has the node: what it asks, and whether it does."""
    if _cibadmin(c, "-Q", "--query") and f"//nodes/node[@uname='{node}']" in c.argv and c.rc in (FOUND, NO_SUCH):
        return "the nodes of the CIB", c.rc == FOUND
    if c.argv[0] == "crm_node" and ("-l" in c.argv or "--list" in c.argv) and c.rc == 0:
        return "the nodes that the controller knows", any(node in line.split()[1:2] for line in c.stdout.splitlines())
    return None


def removed_gone(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Nodes that are still there, or there again, after `crm_node --remove` succeeded.

    Judged are the queries by the driver that began after the command had ended, on any node, and ended
    before the driver boots the node or another command begins to remove it, whatever comes of that:
    `cibadmin --query --xpath "//nodes/node[@uname='NODE']"` and `crm_node --list`. The messages that
    the command sends may be handled later than it ends, so the driver has to leave time for that
    before it asks for what a controller knows. For each query and node, the first answer that has the
    removed node is reported, with whether an earlier one had not."""
    commands, found = _commands(events), []
    boots = [(ev["node"], ev.get("begun", ev["t"])) for ev in events if ev.get("src") == "driver"
             and ((ev.get("type") == "power" and ev.get("state") == "on")
                  or (ev.get("type") == "heal" and ev.get("id") == "crash-reboot"))]
    for i, c in enumerate(commands):
        node = _removal(c)
        if node is None or c.rc != 0 or c.end is None:
            continue
        until = min([t for n, t in boots if n == node and t > c.end]
                    + [d.start for d in commands[i + 1:] if _removal(d) == node], default=float("inf"))
        gone: set[tuple[str, str]] = set()
        told: set[tuple[str, str]] = set()
        for q in commands[i + 1:]:
            shown = _shows_node(q, node)
            if shown is None or q.end is None or q.start <= c.end or q.end >= until:
                continue
            what, there = shown
            if not there:
                gone.add((what, q.node))
            elif (what, q.node) not in told:
                told.add((what, q.node))
                found.append(f"{node}, removed on {c.node}, is {'again' if (what, q.node) in gone else 'still'} "
                             f"among {what} on {q.node}")
    return not found, found[:50]


DC_ANSWER = re.compile(r"^Designated Controller is: (.*\S)", re.MULTILINE)
DC_WAIT = 150 * 10**9  # ns; longer than dc-deadtime (20 s) and election-timeout (2 min)


def dc_missing(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Nodes that knew of no DC for DC_WAIT, by the answers to the driver's `crmadmin -D` there.

    Of the answers of one node without a DC, with none between them that names one, and no fault, heal or change
    of a node's power by the driver under way, the first ended DC_WAIT or longer before the last began. What the
    node knew between its answers is not seen. A query that fails, or answers something else, tells nothing."""
    disturbed = [(ev.get("begun", ev["t"]), ev["t"]) for ev in events if ev.get("src") == "driver"
                 and ev.get("type") in ("fault", "heal", "heal-all", "power")]
    since: dict[str, int] = {}  # node -> when its first answer without a DC ended
    found: dict[str, str] = {}
    for c in _commands(events):
        if c.argv != ["crmadmin", "-D"] or c.end is None or c.rc != 0:
            continue
        answer = DC_ANSWER.search(c.stdout)
        if answer is None:
            continue
        if answer[1] != "not yet elected":
            since.pop(c.node, None)
            continue
        start = since.get(c.node)
        if start is None or any(begun <= c.end and start <= t for begun, t in disturbed):
            since[c.node] = c.end
        elif c.start - start >= DC_WAIT:
            found[c.node] = f"{c.node} named no DC in its answers over {(c.start - start) // 10**9} s"
    return not found, sorted(found.values())


LOST_WAIT = 60 * 10**9  # ns; Corosync takes a few seconds here (testbed/lab.py, token)
NODE_STATE = re.compile(r"//node_state\[@uname='([^']+)'\]")


def lost_noticed(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Nodes that are off and still members in the CIB, by the answers to the driver's `cibadmin --query` for
    `//node_state[@uname='NODE']` that began LOST_WAIT or longer after the node went down, and ended before the
    driver boots it. The trace keeps only the end of a long answer, and one that is no whole element tells nothing:
    `-n` keeps it short. The CIB gives since when a node is a member (in_ccm), or 0."""
    off: dict[str, list[tuple[int, float]]] = defaultdict(list)  # node -> when it went down and was booted
    for ev in events:
        if ev.get("src") != "driver":
            continue
        typ, crash = ev.get("type"), ev.get("id") == "crash-reboot"
        if (typ == "power" and ev.get("state") == "off") or (typ == "fault" and crash):
            off[ev["node"]].append((ev["t"], float("inf")))
        elif (typ == "power" and ev.get("state") == "on") or (typ == "heal" and crash):
            booted = ev.get("begun", ev["t"])
            off[ev["node"]] = [(down, min(up, booted)) for down, up in off[ev["node"]]]
    found: dict[tuple[str, str], str] = {}
    for c in _commands(events):
        asked = NODE_STATE.fullmatch(c.argv[-1]) if _cibadmin(c, "-Q", "--query") else None
        state = _xml(c.stdout) if asked and c.rc == 0 and c.end is not None else None
        if asked is None or state is None or state.get("in_ccm") in (None, "0", "false"):
            continue
        for down, up in off[asked[1]]:
            if c.start - down >= LOST_WAIT and (c.end or 0) < up:
                found.setdefault((asked[1], c.node), f"{asked[1]} is a member in the CIB of {c.node} "
                                 f"{(c.start - down) // 10**9} s after it went down")
    return not found, sorted(found.values())


def wait_local(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Clients waiting for the local sync point answered while their node applied an update
    from another node. The attribute manager logs each value it applies (`Setting ...` or,
    at trace level, `... is unchanged`, with the node the update came from), then answers the
    waiting client, then `Processed <operation> request`; a client answered after values that
    all came from other nodes, since the last request processed, was answered by another
    node's update. An answer after no applied value (an update of the delay only) is not
    judged. A new process of the attribute manager starts afresh."""
    by_node, found = _attrd_lines(events)
    for node, evs in sorted(by_node.items()):
        senders: list[str] = []
        pid = None
        for ev in sorted(evs, key=lambda e: e.get("seq", 0)):
            line = _line(ev)
            if ev.get("pid") != pid:  # a new process: what the old one applied is gone
                pid, senders = ev.get("pid"), []
            if line is None:
                continue
            if line.kind in ("set", "same"):
                senders.append(line.fields["peer"])
            elif line.kind == "request":
                senders = []
            elif (line.kind == "alert" and line.fields["wait"] == "local" and senders
                  and node not in senders):
                found.append(f"{node}: client {line.fields['client']} answered while applying an "
                             f"update from {', '.join(sorted(set(senders)))}")
    return not found, found[:50]


def _applied(ev: dict[str, Any]) -> tuple[str, str, str] | None:
    """The attribute, the host and the value of a line that applies a value (`set`, `same`)."""
    line = _line(ev)
    if line is None or line.kind not in ("set", "same"):
        return None
    f = line.fields
    return f["attr"], f["host"], f["new"] if line.kind == "set" else f["value"]


def _node_lost(line: logcat.Line | None) -> str | None:
    """The cluster node a `node-state` line says is no longer a member."""
    if (line is None or line.kind != "node-state" or line.fields["type"] != "Cluster"
            or line.fields["state"] == "member"):
        return None
    return line.fields["node"]


def cluster_update(argv: list[str], node: str) -> tuple[str, str, str] | None:
    """The attribute, the host and the value of an `attrd_updater -U` or `-B` command issued on
    `node` that waits for the cluster sync point; None for any other command. Recognises the
    options as the test bed spells them: separate short options and long options with a
    separate value or `=` (not `-Wcluster`, nor the hidden alias `-v` of `-U`)."""
    if not argv or argv[0] != "attrd_updater":
        return None
    opts: dict[str, str] = {}
    names = {"-n": "-n", "--name": "-n", "-U": "-U", "--update": "-U", "-B": "-U",
             "--update-both": "-U", "-N": "-N", "--node": "-N", "-W": "-W", "--wait": "-W"}
    i = 0
    while i < len(argv):
        a = argv[i]
        key, eq, val = a.partition("=")
        if key in names and key.startswith("--") and eq:
            opts[names[key]] = val
        elif a in names and i + 1 < len(argv):
            opts[names[a]] = argv[i + 1]
            i += 1
        i += 1
    if opts.get("-W") != "cluster" or "-n" not in opts or "-U" not in opts:
        return None
    return opts["-n"], opts.get("-N", node), opts["-U"]


def _processes(evs: list[dict[str, Any]]) -> list[list[dict[str, Any]]]:
    """A node's attribute manager lines, in time order, split by process: a new process begins
    with its start line, or a line of another pid (a pid may be used again after a reboot)."""
    out: list[list[dict[str, Any]]] = []
    for e in sorted(evs, key=lambda e: e["t"]):
        if (not out or ((line := _line(e)) is not None and line.kind == "start")
                or e.get("pid") != out[-1][-1].get("pid")):
            out.append([])
        out[-1].append(e)
    return out


def wait_cluster(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Clients of attrd_updater --wait=cluster answered successfully before some peer of
    their node's attribute manager had applied the value.

    The peers are those the manager's current process logged as peers when the request began
    (`Node X[i] is now a peer`), less those it logged as no longer peers or as no longer
    members (`Cluster node X[i] is now lost`, or in another state than member). A peer applied
    the value when it logged `Setting A[H]... -> V` or, at trace level, `A[H] from ... is
    unchanged (V)`, between the start and the end of the command. Log lines have
    milliseconds and the driver's events nanoseconds: both ends are taken to the millisecond
    and included, so a line in the client's last millisecond counts as before its answer.

    Not judged: requests during which the manager logged a change of a peer, or a peer as
    no longer a member, or restarted, or during which a wait for confirmations timed out on
    that node (it answers the client then)."""
    procs: dict[str, list[list[dict[str, Any]]]] = defaultdict(list)
    by_node, found = _attrd_lines(events)
    for node, evs in by_node.items():
        procs[node] = _processes(evs)
    starts = {ev["op_id"]: ev for ev in events
              if ev.get("src") == "driver" and ev.get("type") == "op-start"}
    for end in events:
        if end.get("src") != "driver" or end.get("type") != "op-end" or end.get("rc") != 0:
            continue
        start = starts.get(end["op_id"])
        if start is None or (want := cluster_update(start["argv"], start["node"])) is None:
            continue
        node, lo, hi = start["node"], start["t"] // 1_000_000, end["t"] // 1_000_000
        began = [p for p in procs[node] if p[0]["t"] // 1_000_000 <= hi]
        if not began or began[-1][0]["t"] // 1_000_000 >= lo:
            continue  # no manager yet, or it restarted during the request
        current = began[-1]
        peers = {node}
        for e in (x for x in current if x["t"] // 1_000_000 < lo):
            line = _line(e)
            if line is not None and line.kind == "peer":
                (peers.add if line.fields["change"] == "now" else peers.discard)(line.fields["node"])
            elif (lost := _node_lost(line)) is not None:
                peers.discard(lost)
        during = [_line(e) for e in current if lo <= e["t"] // 1_000_000 <= hi]
        if any((x is not None and x.kind in ("peer", "timed-out")) or _node_lost(x) in peers
               for x in during):
            continue
        late = []
        for peer in sorted(peers):
            if not any(_applied(e) == want
                       for e in by_node[peer] if lo <= e["t"] // 1_000_000 <= hi):
                late.append(peer)
        if late:
            found.append(f"{node}: {' '.join(start['argv'])} answered (op {end['op_id']}) before "
                         f"{', '.join(late)} applied {want[0]}[{want[1]}]={want[2]}")
    return not found, found[:50]


def _xml(text: str) -> ET.Element | None:
    try:
        return ET.fromstring(text)
    except ET.ParseError:
        return None


def single_dc(nodes: list[str], snapshot: dict[str, Any]) -> tuple[bool, list[str]]:
    problems, dcs = [], set()
    for n in nodes:
        root = _xml(snapshot.get(n, {}).get("crm_mon", ""))
        if root is None:
            problems.append(f"{n}: no crm_mon output")
            continue
        dc = root.find(".//current_dc")
        name = dc.get("name") if dc is not None and dc.get("present") == "true" else None
        dcs.add(name)
        online = {e.get("name") for e in root.iter("node") if e.get("online") == "true"}
        if set(nodes) - online:
            problems.append(f"{n}: sees offline: {', '.join(sorted(set(nodes) - online))}")
    if len(dcs) != 1 or None in dcs:
        problems.append(f"DCs seen: {sorted(str(d) for d in dcs)}")
    return not problems, problems


def _canonical(e: ET.Element) -> str:
    attrs = {k: v for k, v in e.attrib.items() if k not in VOLATILE_CIB_ATTRS}
    inner = "".join(_canonical(c) for c in sorted(e, key=lambda c: (c.tag, c.get("id", ""))))
    return f"<{e.tag} {sorted(attrs.items())}>{inner}</{e.tag}>"


def cib_agree(nodes: list[str], snapshot: dict[str, Any]) -> tuple[bool, list[str]]:
    versions, contents, problems = {}, {}, []
    for n in nodes:
        root = _xml(snapshot.get(n, {}).get("cib", ""))
        if root is None:
            problems.append(f"{n}: no CIB")
            continue
        versions[n] = tuple(root.attrib.pop(k, None) for k in CIB_VERSION)  # not content
        contents[n] = _canonical(root)
    if len(set(versions.values())) > 1:
        problems.append(f"versions differ: {versions}")
    if len(set(contents.values())) > 1:
        problems.append("contents differ between " + ", ".join(sorted(contents)))
    return not problems, problems


def attrd_converge(nodes: list[str], snapshot: dict[str, Any]) -> tuple[bool, list[str]]:
    problems = []
    names = sorted({a for n in nodes for a in snapshot.get(n, {}).get("attrs", {})})
    for a in names:
        views = {n: tuple(sorted(map(tuple, snapshot.get(n, {}).get("attrs", {}).get(a, []))))
                 for n in nodes}
        if len(set(views.values())) > 1:
            problems.append(f"{a}: " + "; ".join(f"{n}={list(v)}" for n, v in views.items()))
    return not problems, problems


def exclusive(events: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Overlapping activity of a primitive on two nodes, from the ledger and power events."""
    active: dict[str, dict[str, int]] = defaultdict(dict)  # rsc -> node -> since
    problems = []
    for ev in events:
        src, typ = ev.get("src"), ev.get("type")
        if typ == "ledger" and ev.get("rsc") in PRIMITIVES:
            rsc, node = ev["rsc"], ev["node"]
            if ev.get("op") == "start" and ev.get("phase") == "begin":
                others = [m for m in active[rsc] if m != node]
                if others:
                    problems.append(f"{rsc}: start on {node} at {ev['t']} while active on "
                                    f"{', '.join(others)}")
                active[rsc].setdefault(node, ev["t"])
            elif ev.get("op") == "stop" and ev.get("phase") == "end" and ev.get("rc") == 0:
                active[rsc].pop(node, None)
        elif src == "driver" and ((typ == "power" and ev.get("state") == "off")
                                  or (typ == "fault" and ev.get("id") == "crash-reboot")):
            for rsc in active:
                active[rsc].pop(ev["node"], None)
    return not problems, problems


def run_all(run_dir: Path, nodes: list[str], events: list[dict[str, Any]], snapshot: dict[str, Any],
            quiesced: bool) -> dict[str, Any]:
    results = {}
    ok, d = sanitizer(run_dir, nodes)
    results["sanitizer"] = {"ok": ok, "details": d}
    ok, d = crash(nodes, events, snapshot)
    results["crash"] = {"ok": ok, "details": d}
    ok, d, errors, resyncs = bad_news(events)
    results["bad-news"] = {"ok": ok, "details": d, "error_lines": errors, "cib_resyncs": resyncs}
    for name, fn in (("single-dc", single_dc), ("cib-agree", cib_agree),
                     ("attrd-converge", attrd_converge)):
        ok, d = fn(nodes, snapshot)
        results[name] = {"ok": ok, "details": d}
    ok, d = cib_replace_split(events)
    results["cib-replace-split"] = {"ok": ok, "details": d}
    ok, d = cib_failed_create(events)
    results["cib-failed-create"] = {"ok": ok, "details": d}
    ok, d = removed_gone(events)
    results["removed-gone"] = {"ok": ok, "details": d}
    ok, d = dc_missing(events)
    results["dc-missing"] = {"ok": ok, "details": d}
    ok, d = lost_noticed(events)
    results["lost-noticed"] = {"ok": ok, "details": d}
    ok, d = wait_local(events)
    results["wait-local"] = {"ok": ok, "details": d}
    ok, d = wait_cluster(events)
    results["wait-cluster-stable"] = {"ok": ok, "details": d}
    ok, d = exclusive(events)
    results["exclusive"] = {"ok": ok, "details": d}
    results["quiesce"] = {"ok": quiesced, "details": [] if quiesced else ["did not settle"]}
    return results
