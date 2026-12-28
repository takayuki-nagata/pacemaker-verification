# SPDX-License-Identifier: GPL-2.0-or-later
"""Reduce a run of the test bed to the trace of its CIB managers that
`pcmk-model validate --model cib` reads (the form is in PcmkVerif/Cli/CibTrace.lean, what it
means in PcmkVerif/Model/Cib/Trace.lean).

For every node, the lines of pacemaker-based and pacemaker-controld in the order of the
node's log become observations; only lines of the calls testbed/logcat.py lists are read, by
their kind there, and every other line is left out. A line of those daemons that names no
call (logcat.names_call) makes the run one the reducer cannot read, and so does a controller
that logged nothing at debug level from its own files (testbed/lab.py's PCMK_debug names it
since the join is observed): the trace would miss lines of its join. The driver's faults and
the changes of the CIB managers' process group become one more sequence. Times are in
milliseconds and do not decrease within a sequence (a node's log is in the order of `seq`,
and a line may carry a time a little before the line above it: it gets that line's time). The
trace ends where the driver's activity ends (`activity-end`, or `heal-all` in a run without
it).

    kind of line (testbed/logcat.py)    observation
    cib-forwarded, to all, of an update forwarded
    cib-completed of an update from a node  applied, with the version, or failed (rc=-6)
    cib-replaced, cib-replace-rejected  replaced, not-applied
    cib-wrote                           wrote, if it changes the version on the node's disk
    dc-set, naming the node itself      set-dc (on the DC only)
    join-answered                       answered, if the DC accepted the answer (below)
    join-accepted                       offered, if a join-finalized follows before the next
                                        join-round of the node, else nothing
    join-finalized                      finalized, with the node it syncs from (the node
                                        itself for "from local CIB")
    cib-digest                          digested, with the version and the digest
    cib-differs                         differs, with the versions of the primary and the peer
    cib-demoted                         demoted, if the node was the primary (below)
    sync-failed                         sync-failed, if a copy was refused as older (below)

**Requests.** The updates are `cib_modify`, `cib_delete`, `cib_create` and
`cib_commit_transact` (UPDATES). Every forwarding of one to all is a request of the trace of
its own, numbered in the order of the forwardings. The ID of a request (origin/client/call)
is not unique: a client's call IDs start again in every process, and the daemons' after a
reboot. A node processes the requests of one origin in the order the origin forwarded them
(corosync's total order), but not all of them: not those forwarded while the two did not see
each other in the group. So a node's processings of an ID are matched to its forwardings in
order: the origin's own, each to the first forwarding before it of its operation that the
origin made since it last booted (what it had sent and not received is lost); another
node's, each to a forwarding before it of its operation that it could have received: made
while the node was not down; the node had the origin in its view at the processing and logged
no view without it from the forwarding on (a member gets the messages of a configuration
before the change that ends it); and, where the origin processed it, the origin had the node
in its view at that processing (it gets its own message in the configuration it sent it in),
and the two gave no key different values, else the origin had the node in a view that held
within VIEW ms of the forwarding (a member logs a change some time after it: a heuristic, for
an origin that crashed before it processed its own request). When the
first and the last such matching differ, which forwarding a processing was is not clear, and
the run is not supported. A request is what the patchsets of its processing show (the lines of
`cib-patchset` since the last `Diff: ---` or `Local-only Change:` line before its
`cib-completed`), joined over the nodes that processed it: they must give no key two values,
and a transaction as many requests on every node, but a node may show a change that another's
patchset does not (the element was already there). A transaction's requests are the processings
with origin `local` before its commit, each with its own patchset; the commit becomes a
`transaction` of them, and every other update a `patch`. Forwardings of a `cib_sync` to one
node or of an upgrade (`cib_upgrade`), processings of `cib_replace` (whose outcome
`cib-replaced` and `cib-replace-rejected` show) and of other operations that change nothing are
left out. An update that failed otherwise than below or was forwarded to one node, a processing
that no forwarding explains, and another operation that changes the CIB (CHANGING) make the run
unsupported.

**Conditions.** A node may lack an element that the others have, above all after a restart, which
drops the status section, and one request then does different things. Two forms are recognized,
and the request gets the element it needs (`needs`), taken from the changes of the nodes that
have it:
- a `cib_modify` that failed on a node with "No such device or address" (rc=-6): the element of
  its section that the other nodes changed something in (`/cib/status/node_state[@id='2']`) was
  missing there, and the request is `strict`. The log does not show what the request named: it
  may be an element deeper in the section, as when `crm_attribute` changes an attribute that it
  found (its nvpair alone; else everything from the `node_state` on). Without the element of the
  section the deeper one is missing too, so on a node that failed, a request that fails in the
  model had to fail; where only the deeper one is missing there, the model makes the change, and
  the trace is not accepted. Of a node that made the change nothing checks that the deeper element
  was there, as nothing does for a request that failed on no node.
  When the others changed several elements of the section, or created or removed that element, the
  run is not supported; and when they changed nothing, as the element had the value already, their
  logs do not name it. Then the driver's record may: when a single `crm_attribute` that the driver
  ran on the origin was running at the forwarding (one that the driver recorded no exit status of,
  as it timed out or could not run, counts as running from then on: the tool may not have ended),
  and it set an attribute of a node for good (`-N NODE -n NAME -l forever -v VALUE`), the request
  is taken for its update (a guess: the log names the client, not the process), which changes the
  nvpair of that name of that node. The one nvpair that the run's changes show with that name in
  the `instance_attributes` of that node is needed, and the request sets its value: where the value
  was another, the model counts a version that the node's log does not have. Nothing else checks
  the guess: a wrong one passes when its nvpair had the value already and was missing on the node
  that failed too. Had the tool not found the nvpair, it would have sent the whole `node` element,
  which fails only where that is missing, and the nvpair with it. Without such a command, or with
  no such nvpair or several, or with a value that the tool expands (`name++`, `name+=N`), the run
  is not supported. A request that failed on every node that processed it, as one of a node alone
  in its part of a partition may, needs an element that no request creates: it changes no CIB, as
  the log says, and nothing checks that it had to fail;
- a `cib_delete` by an XPath with one condition `//TAG[@ATTR='VALUE']/...`: the element TAG that
  the other nodes removed something in must have that attribute with that value. When there are
  several, the run is not supported.
Other conditions make no `needs`, among them those in a transaction and the XPaths with another
form (`/cib/status/node_state[@uname='node2']/...`, `[@id='a' and @call-id='3']`): where the nodes
differ in what matches, the trace is rejected.

**Keys and values.** An attribute of an element, by the element's XPath as the patchset
writes it (`/cib/status/node_state[@id='1']`, an element with an ID by it), is one key, and the
element itself one more (attribute ""); a key is in the configuration section when its path is
under `/cib/configuration` (upstream's `is_config_change`), in the section "cib" when it is an
attribute of `/cib` that a CIB manager keeps when it starts (all but `dc-uuid`), else in the status
section. The values are numbered in order of appearance, the same text the same number. A patchset line

    +  PATH:  @a=v, @b=w       sets attributes      -- PATH:  @a, @b     removes attributes
    ++ PATH:  <element .../>   creates an element under PATH, with its attributes and the
                               elements in it, on the lines that follow (`++` and indented)
    -- PATH, -- PATH (n)       removes an element: every key of the trace under PATH
    +~ PATH moved to offset n  nothing (the model has no order)
    Diff: --- and Diff: +++    the versions (left out), as Local-only Change: (a copy with the
                               same version but another content)

The attributes of `/cib` that record versions and who made the last change (VOLATILE) are
left out, even when a client set one. Values are read as the patchset writes them: one that contains `, @` would be cut
there; the test bed's workloads use no such values.

**Contents.** An `applied` has the changes of the node's own patchset (`changes`; of a transaction,
that of the commit), and a `replaced` those of the patchset that "Completed cib_replace" follows,
which a node cut off by a crash or by the end of the trace may lack. The model compares its contents
with them. The changes of a request are read from the same patchsets, those of all nodes together.

**Writes to disk.** A write is logged by a child process, which writes the CIB as it was when it
started (`num_updates` 0, without the status section) while the CIB manager goes on, and a CIB
manager writes the same version many times (after every transaction of the attribute manager, and
when it starts). So only a write of another version than the one before on the node is an
observation, and it goes right after the last observation before the line, since the node started,
that shows the node's CIB with that `admin_epoch` and `epoch`, with the time of that one. The times
of the others are in `rewrites`, a list for each node: such a write may still put another CIB on
the disk, as after a change of `have-quorum`, and the times tell the search where to try one;
nothing compares them. The line comes before the file is put in place, so a node that crashed in
between starts from the version before; its CIB manager writes that one again when it starts, which
no observation since explains, and the run is not supported (when it holds another by the time it
writes, the trace goes on with the wrong disk). Neither is a run with a write that failed, or with
a CIB on disk that a CIB manager could not use though it had written one. Nor is one in which a
node crashed when its log leaves open what the last write wrote: a copy with the same `admin_epoch`
and `epoch` but another configuration replaced its CIB between the last two lines, or while the
last one was logged, and the write may have started before it.

**The join.** The offers a DC accepts in a round that it starts again (`join-round`) before it
finalizes, or that the trace ends in, are left out: the next round forgets the best offer they
made, so they have no effect on the CIBs, and the model need not run such a round, which may
not even show the DC taking over. The answer that such an offer came with is matched to it by the
node, the DC, the number of the join and the second it was made in, which the reference of the
DC's line has (`ref`); a line says the time up to CLOCK ms before that. A node may answer more than
once in a second, and the DC accept fewer (it drops, without a line, those it receives while it
is not collecting offers), so an acceptance takes the latest answer before it that no later one
took: a guess, which matters when the node's CIB changed between those answers. An acceptance
without an answer makes the run unsupported, and so does an answer at which the node's CIB, as its
log shows it, had another version than the DC says the offer had (`join-generation`, for the
best offers only). The answers that no DC accepted, or only in an offer that is left out, are left out.

**The end of the primary, and failed syncs.** A CIB manager that is no longer the primary ("We
are now in R/O mode") makes a `demoted`, unless the node's controller had not taken over as DC
since: the model makes it the primary only then. A DC that could not sync the CIB it asked
another node for, as its CIB manager refused the copy as older (OLDER), makes a `sync-failed`,
right after the refusal of the last copy from that node, with the time of that one: the model
does both in one step. (A guess, when it refused another copy from that node before the line.)
A run without such a refusal is not supported. A sync that failed for another reason makes no
observation.

**Faults.** From the driver: a node powered off (fencing) or crashed (`crash-reboot`) while it
runs is `crash`; a node powered on, or started again by the heal of a `crash-reboot` while it
was not powered off, is `boot`. A `crash-reboot` that does not keep the disk, and a
`daemon-crash` of a daemon in KILLED (pacemaker-execd for the controller it takes along), a
pacemaker-based or pacemaker-controld that started again (another pid) while its node ran, and
an asymmetric partition make the run unsupported (a kill of another daemon, a `delay`, and the
driver's partitions and hangs as such, nothing).
From the CIB managers' process group (`cpg-left`, `cpg-joined` and `cpg-member` of group
`cib`): members that left it " via cluster exit" while they ran make a `partition`, and members
that joined it " via cluster join" a `merge`, each from the first line about the change to the
last within CHANGE ms of it (a partition from the begin of a driver's `partition`, `hang` or
`delay` before it, if one is not longer ago than STALE ms, as the members went on alone from
then; a delay only when no partition or hang began then). A `crash` takes effect by the last
line of a member about the node leaving, and a
`boot` by the last line about the node's CIB manager joining " via cpg_join". The groups of a
partition are the members' views after it (the members that logged nothing, as a frozen node,
one more group), split off one at a time when there are more than two; the part of a merge is
the members' view after it, merged from the parts it covers one at a time. A node that leaves
the group for another reason while it runs, a joining node whose view is not a part of the
others, or views that do not fit the parts make the run unsupported. A member's lines of one
change are those of one event number of one process, those that leave or join first (a
container's process may have the pid of the one before it). The node named `node<i>` has the
node ID i, as in the test bed, and the nodes are numbered in that order. The driver's observations are
in the order they took effect (a boot when the node's CIB manager joined the group), and one
that begins before the observation above it begins with that one instead.

**Digests.** A node's answer to a primary's request for digests makes a `digested`, with the digest
numbered in order of appearance. The primary logs the answers that it compares and finds to differ, and
each makes a `differs`; it logs nothing of those that agree, or that it ignores. The trace lists the
keys of the attributes that Pacemaker leaves out of a digest (FILTERED) as `undigested`. The bound on the
rounds of digests (`pings`) is the number of answers in the trace: a round that no node answered
shows nowhere, and several nodes may have answered different rounds.

    python3 -I testbed/reduce_cib.py RUN_DIR

prints the trace of the run (its events.jsonl) as JSON; the exit status is 2, with the
reason, when the run is not supported.
"""

from __future__ import annotations

import re
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import logcat, reduce_common  # noqa: E402
from testbed.reduce_common import UnsupportedError, activity_end, daemon_log, parsed, spanned  # noqa: E402

DAEMONS = ("pacemaker-based", "pacemaker-controld")
UPDATES = {"cib_modify", "cib_delete", "cib_create", "cib_commit_transact"}
# operations that change the CIB other than the updates and the replacement of a copy
CHANGING = {"cib_erase", "cib_bump", "cib_apply_diff", "cib_upgrade"}
# attributes of /cib that record versions and who made the last change
VOLATILE = {"admin_epoch", "epoch", "num_updates", "cib-last-written", "update-origin",
            "update-client", "update-user"}
# attributes of any element that a digest leaves out (pcmk__xa_filterable in lib/common/digest.c)
FILTERED = {"crm-debug-origin", "cib-last-written", "update-origin", "update-client", "update-user"}
# the attribute of /cib that a CIB manager drops when it starts, as it does the status section
DC_UUID = "dc-uuid"
# the daemons whose kill the model does not cover
KILLED = {"pacemakerd", "pacemaker-based", "pacemaker-controld", "pacemaker-execd"}
# rc of an update of an element that is missing (-ENXIO, "No such device or address")
MISSING = "-6"
# why a sync fails when the DC's own CIB manager refused the copy (-pcmk_err_old_data)
OLDER = "Update was older than existing configuration"
# a condition on an element in the XPath of a cib_delete
CONDITION = re.compile(r"//([\w-]+)\[@([\w-]+)='([^']*)'\]")
GROUP = "cib"
NODE_DOWN, NODE_UP, PROC_JOIN = " via cluster exit", " via cluster join", " via cpg_join"
# How long (ms) after its first line a line of the process group belongs to the same change.
CHANGE = 1000
# How long (ms) a change of the group may take to reach every member, for which members saw
# one another when a request was forwarded.
VIEW = 300
# How long (ms) after the line of an answer to an offer of a join its reference may be made.
CLOCK = 100
# the reference of a request to join, with the second it was made in
REFERENCE = re.compile(r"join_request-crmd-([0-9]+)-[0-9]+")
# How long (ms) before a partition the begin of a driver's fault may be its cause.
STALE = 30000

# A change of a key: (path, attribute or "" for the element itself or "*" for the removal of the
# element and everything under it, value or None for none).
Change = tuple[str, str, str | None]


def element_changes(parent: str, xml: list[str]) -> list[Change]:
    """The keys an element created under `parent` sets, from the lines of its XML."""
    if len(xml) > 1 and xml[0].endswith("/>"):
        xml = [xml[0][:-2] + ">", *xml[1:]]  # the start tag of an element with children
    try:
        root = ET.fromstring("".join(xml))
    except ET.ParseError as e:
        raise UnsupportedError(f"a created element that does not parse ({e}): {''.join(xml)[:200]!r}") from e
    out: list[Change] = []

    def walk(at: str, e: ET.Element) -> None:
        path = at + "/" + e.tag + (f"[@id='{e.get('id')}']" if e.get("id") is not None else "")
        out.append((path, "", ""))
        out.extend((path, k, v) for k, v in e.attrib.items())
        for child in e:
            walk(path, child)

    walk(parent, root)
    return out


def path_and_attrs(rest: str) -> tuple[str, list[str]]:
    """`PATH:  @a=v, @b=w` taken apart: the path and the items after `@`."""
    path, sep, attrs = rest.partition(":  ")
    if not sep or not attrs.startswith("@"):
        raise UnsupportedError(f"a patchset line without attributes: {rest[:200]!r}")
    return path, attrs[1:].split(", @")


def patchset_changes(lines: list[str]) -> list[Change]:
    """The changes the lines of a patchset make, in order."""
    out: list[Change] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if line.startswith(("Diff: ", "Local-only Change: ", "+~ ")):
            continue
        if line.startswith("++ /"):
            parent, sep, first = line[3:].partition(":  ")
            if not sep:
                raise UnsupportedError(f"a patchset line {line[:200]!r}")
            xml = [first.strip()]
            while i < len(lines) and lines[i].startswith("++ ") and not lines[i].startswith("++ /"):
                xml.append(lines[i][3:].strip())
                i += 1
            out += element_changes(parent, xml)
        elif line.startswith("+  /"):
            path, items = path_and_attrs(line[3:])
            for item in items:
                name, eq, value = item.partition("=")
                if not eq:
                    raise UnsupportedError(f"a patchset line {line[:200]!r}")
                if not (path == "/cib" and name in VOLATILE):
                    out.append((path, name, value))
        elif line.startswith("-- /") and ":  " in line:
            path, items = path_and_attrs(line[3:])
            out += [(path, name, None) for name in items if not (path == "/cib" and name in VOLATILE)]
        elif line.startswith("-- /"):
            path = line[3:].strip()
            head, sep, tail = path.rpartition(" (")
            if sep and tail.endswith(")") and tail[:-1].isdigit():
                path = head
            out.append((path, "*", None))
        else:
            raise UnsupportedError(f"a patchset line {line[:200]!r}")
    return out


def changes_disk(lines: list[str]) -> bool:
    """Whether the lines of a patchset change what a write to disk holds besides the versions:
    anything but the status section (and but the order of elements). A change of `dc-uuid`
    counts, though a CIB manager drops that attribute when it starts."""
    for line in lines:
        if not line.startswith(("+  /", "++ /", "-- /")):
            continue
        path = line[3:]
        if path.startswith("/cib:  @"):
            if any(item.partition("=")[0] not in VOLATILE for item in path_and_attrs(path)[1]):
                return True
        elif not path.startswith("/cib/status"):
            return True
    return False


def merged(changes: list[list[Change]]) -> list[Change]:
    """The changes of one request as several nodes made them, which must agree."""
    out: list[Change] = []
    seen: dict[tuple[str, str], str | None] = {}
    for one in changes:
        for path, attr, value in one:
            if (path, attr) in seen:
                if seen[(path, attr)] != value:
                    raise UnsupportedError(f"nodes made one request differently: {path} {attr!r}")
                continue
            seen[(path, attr)] = value
            out.append((path, attr, value))
    return out


# What a node's processing of a request did: the changes of a patch, or of each request of a
# transaction.
Content = list[Change] | list[list[Change]]


class Processing(NamedTuple):
    """A node's processing of a request: when (ms), the operation, what it did, the position
    of its observation in the node's sequence, the `seq` of its line, the section it names, and
    whether the node refused it as an element was missing."""

    t: int
    op: str
    content: Content
    pos: int
    seq: int
    section: str = ""
    failed: bool = False


def compatible(a: Processing, b: Processing) -> bool:
    """Whether two processings of one operation may be of one request: with no key given two
    values (and for a transaction, as many requests, each so). One that failed shows no value."""
    def agree(x: list[Change], y: list[Change]) -> bool:
        try:
            merged([x, y])
        except UnsupportedError:
            return False
        return True
    if a.section != b.section:
        return False
    if a.op != "cib_commit_transact":
        return agree(a.content, b.content)  # type: ignore[arg-type]
    return len(a.content) == len(b.content) and all(
        agree(x, y) for x, y in zip(a.content, b.content, strict=True))  # type: ignore[arg-type]


class NodeAttribute(NamedTuple):
    """A permanent attribute of a node that a `crm_attribute` sets."""

    node: str
    name: str
    value: str


def node_attribute(argv: list[str]) -> NodeAttribute | None:
    """What `crm_attribute -N NODE -n NAME -l forever -v VALUE` sets; none for another command, or a
    value that the tool may expand (`name++`, `name+=N`)."""
    options = dict(zip(argv[1::2], argv[2::2], strict=False))
    if (argv[:1] != ["crm_attribute"] or len(argv) != 9 or set(options) != {"-N", "-n", "-l", "-v"}
            or options["-l"] != "forever" or "+" in options["-v"]):
        return None
    return NodeAttribute(options["-N"], options["-n"], options["-v"])


def set_by(driver: list[dict[str, Any]], origin: str, t: int) -> NodeAttribute | None:
    """What the `crm_attribute` that the driver ran on `origin` at `t` (ms) sets, if it was the only
    one then and sets a permanent attribute of a node. One without an exit status may still run:
    it timed out (or never ran, when the node was down)."""
    ends = {ev["op_id"]: ev["t"] // 1_000_000 for ev in driver
            if ev.get("type") == "op-end" and ev.get("rc") is not None}
    running = [ev["argv"] for ev in driver if ev.get("type") == "op-start" and ev["node"] == origin
               and ev["argv"][:1] == ["crm_attribute"]
               and ev["t"] // 1_000_000 <= t <= ends.get(ev["op_id"], t)]
    return node_attribute(running[0]) if len(running) == 1 else None


class Request:
    """A request of the trace: its operation, its origin, and the changes each node that
    processed it made (for a transaction, of each of its requests)."""

    def __init__(self, op: str) -> None:
        self.op = op
        self.changes: dict[str, list[Change]] = {}
        self.subs: dict[str, list[list[Change]]] = {}
        self.section = ""
        self.failed: set[str] = set()  # the nodes it failed on

    def unshown(self) -> bool:
        """Whether it is an update of the nodes section that failed on a node as an element was
        missing, and that the others, which had it, processed without a change."""
        return (self.section == "nodes" and bool(self.failed) and self.failed != set(self.changes)
                and not any(self.changes.values()))

    def needs(self, changes: list[Change]) -> list[Change]:
        """The elements without which the request does nothing (the module's documentation),
        with their values, from the `changes` it made."""
        if self.failed and self.failed == set(self.changes):
            return [("/cib/status/?" if self.section == "status" else "/cib/configuration/?", "", "")]
        if self.failed:
            root = "/cib/status/" if self.section == "status" else f"/cib/configuration/{self.section}/"
            tops = {root + path[len(root):].split("/", 1)[0] for path, _, _ in changes
                    if path.startswith(root)}
            if len(tops) != 1 or any(path in tops and attr in ("", "*") for path, attr, _ in changes):
                raise UnsupportedError(f"a failed {self.op} of section {self.section}, whose missing "
                                       "element the other nodes do not show")
            return [(tops.pop(), "", "")]
        conditions = set(CONDITION.findall(self.section)) if self.op == "cib_delete" else set()
        if len(conditions) != 1:
            return []
        tag, attr, value = conditions.pop()
        at = re.compile(rf"(.*?/{re.escape(tag)}(?:\[@id='[^']*'\])?)/")
        found = {m[1] for path, _, _ in changes if (m := at.match(path + "/"))}
        if attr == "id":  # part of the path, so of the key
            return []
        if len(found) > 1:
            raise UnsupportedError(f"a cib_delete of {self.section}, which matched several elements")
        return [(path, attr, value) for path in found]


def nvpair(attribute: NodeAttribute, index: dict[str, int], known: set[tuple[str, str, str | None]]) \
        -> str | None:
    """The path of the nvpair of a node's permanent attribute, if the changes `known` show just one."""
    if attribute.node not in index:
        return None
    at = f"/cib/configuration/nodes/node[@id='{attribute.node.removeprefix('node')}']/"
    found = {path for path, attr, value in known if path.startswith(at) and attr == "name"
             and value == attribute.name
             and re.fullmatch(r"instance_attributes\[[^/]*\]/nvpair\[[^/]*\]", path[len(at):])}
    return found.pop() if len(found) == 1 else None


class Keys:
    """The keys and values of a trace, numbered in order of appearance."""

    def __init__(self, known: set[tuple[str, str]]) -> None:
        self.known = sorted(known)
        self.ids: dict[tuple[str, str], dict[str, Any]] = {}
        self.count = {"configuration": 0, "status": 0, "cib": 0}
        self.values: dict[str, int] = {}

    def key(self, path: str, attr: str) -> dict[str, Any]:
        if (path, attr) not in self.ids:
            section = ("configuration" if path.startswith("/cib/configuration") else
                       "cib" if path == "/cib" and attr not in ("", DC_UUID) else "status")
            self.ids[(path, attr)] = {"section": section, "id": self.count[section]}
            self.count[section] += 1
        return self.ids[(path, attr)]

    def value(self, text: str) -> int:
        return self.values.setdefault(text, len(self.values) + 1)

    def json(self, changes: list[Change]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for path, attr, value in changes:
            if attr == "*":
                out += [{"key": self.key(p, a), "value": None} for p, a in self.known
                        if p == path or p.startswith(path + "/")]
            else:
                out.append({"key": self.key(path, attr),
                            "value": None if value is None else self.value(value)})
        return out


class Answer(NamedTuple):
    """A node's answer to an offer of a join: when (ms), its position in the node's sequence, and
    the version the node's CIB had, if the log shows one since the node started."""

    t: int
    pos: int
    holds: str | None


class Acceptance:
    """A DC's acceptance of an offer: when (ms), its position in the DC's sequence, the node, the
    number of the join, the second in which the node answered, and the version of the offer when
    the DC says it."""

    def __init__(self, t: int, pos: int, member: str, join: str, ref: str) -> None:
        self.t, self.pos, self.member, self.join, self.ref = t, pos, member, join, ref
        self.generation: str | None = None

    def second(self) -> int:
        if (m := REFERENCE.fullmatch(self.ref)) is None:
            raise UnsupportedError(f"a request to join with the reference {self.ref!r}")
        return int(m[1])


class Node:
    """The reduction of one node's lines of pacemaker-based and pacemaker-controld."""

    def __init__(self, name: str, index: dict[str, int], forwards: dict[str, list[str]]) -> None:
        self.name, self.index, self.forwards = name, index, forwards
        self.seq: list[dict[str, Any] | None] = []
        self.block: list[str] = []
        self.subs: list[list[Change]] = []
        self.forwarded: Counter[str] = Counter()
        # the processings of each request ID: (when, operation, content, position in seq)
        self.procs: dict[str, list[Processing]] = {}
        self.offers: list[int] = []  # the positions of the offers of the current round
        self.disk = "0.0"  # the admin_epoch and epoch on disk (without a file, those it creates)
        self.has_file = False
        # A copy with the CIB's admin_epoch and epoch replaces it, from its line on until its
        # "Completed" (`replacing`), with a line of a write in between, which is of a write begun
        # before the copy (`overtaken`); such a copy changed what a write holds since the last
        # line of a write (`replaced`); and what the last write wrote is not clear (`unsure`).
        self.replacing = False
        self.overtaken = False
        self.replaced = False
        self.unsure = False
        self.copy: dict[str, Any] | None = None  # a `replaced` whose "Completed" is still to come
        # the position of the last observation since the node started that shows its CIB with an
        # admin_epoch and epoch, and the writes (and a failed sync, which goes before them) to put
        # after the observation at a position
        self.shown: dict[str, int] = {}
        self.writes: dict[int, list[dict[str, Any]]] = {}
        self.rewrites: list[int] = []  # when (ms) it logged a write that left the version on disk
        self.primary = False  # its controller took over as DC, and it is the primary since
        self.refused: dict[str, int] = {}  # by the peer, the last copy that it refused, since it started
        self.now = 0  # and its time (ms), which that of its observation may be after
        self.at = 0  # the `seq` of the line being read
        self.holds: str | None = None  # the version of its CIB, once shown since it started
        # its answers to offers of a join, by the DC and the join, and as DC its acceptances, with
        # the one that is best so far
        self.answers: dict[tuple[str, str], list[Answer]] = {}
        self.accepted: list[Acceptance] = []
        self.best: Acceptance | None = None

    def node(self, name: str) -> int:
        if name not in self.index:
            raise UnsupportedError(f"a node the run does not have: {name!r}")
        return self.index[name]

    def add(self, t: int, holds: str | None = None, **obs: Any) -> None:
        """Append an observation, which may show the version the node's CIB has (`holds`)."""
        if holds is not None:
            self.holds = holds
            self.shown[holds.rpartition(".")[0]] = len(self.seq)
        self.seq.append({"t": t, **obs})

    def wrote(self, f: dict[str, str]) -> None:
        """The node wrote its CIB to disk."""
        ver = f"{f['admin_epoch']}.{f['epoch']}"
        self.has_file = True
        self.unsure, self.replaced = self.replaced, False
        self.overtaken = self.replacing
        if ver == self.disk:
            self.rewrites.append(self.now)
            return
        at = self.shown.get(ver)
        if at is None:
            raise UnsupportedError(f"{self.name} wrote version {ver}.0 to disk, which its log does "
                                   f"not show it to hold since it started from {self.disk}.0")
        after = self.seq[at]
        assert after is not None
        self.disk = ver
        self.writes.setdefault(at, []).append(
            {"t": after["t"], "kind": "wrote", "version": f"{ver}.0"})

    def sync_failed(self, f: dict[str, str]) -> None:
        """The node, a DC, could not sync from another, whose copy its CIB manager refused."""
        at = self.refused.pop(f["host"], None)
        if at is None:
            raise UnsupportedError(f"{self.name} could not sync from {f['host']}, with no refusal of a copy")
        copy = self.seq[at]
        assert copy is not None
        self.writes.setdefault(at, []).insert(
            0, {"t": copy["t"], "kind": "sync-failed", "host": self.node(f["host"])})

    def line(self, t: int, line: logcat.Line) -> None:
        f, kind = line.fields, line.kind
        if kind == "cib-patchset":
            if f["text"].startswith(("Diff: ---", "Local-only Change: ")):
                self.block = []
            self.block.append(f["text"])
        elif kind == "cib-forwarded":
            if f["host"] != "all" and f["op"] == "cib_sync" or f["op"] == "cib_upgrade":
                return
            if f["host"] != "all":
                raise UnsupportedError(f"a {f['op']} forwarded to {f['host']} on {self.name}")
            if f["op"] not in UPDATES:
                raise UnsupportedError(f"a forwarded {f['op']} on {self.name}")
            base = f"{f['origin']}/{f['client']}/{f['call']}"
            rid = self.forwards[base][self.forwarded[base]]
            self.forwarded[base] += 1
            self.add(t, kind="forwarded", rid=rid)
        elif kind == "cib-completed":
            self.completed(t, f)
        elif kind == "cib-replaced":
            self.replacing = (version(f, "old_").rpartition(".")[0]
                              == version(f).rpartition(".")[0])
            self.overtaken = False
            self.add(t, version(f), kind="replaced", **{"from": self.node(f["peer"])},
                     old=version(f, "old_"), new=version(f))
            self.copy = self.seq[-1]
        elif kind == "cib-replace-rejected":
            self.add(t, version(f, "cur_"), kind="not-applied", **{"from": self.node(f["peer"])},
                     new=version(f), old=version(f, "cur_"))
            self.refused[f["peer"]] = len(self.seq) - 1
        elif kind == "sync-failed" and f["error"] == OLDER:
            self.sync_failed(f)
        elif kind == "cib-digest":
            self.add(t, version(f), kind="digested", **{"from": self.node(f["host"])},
                     version=version(f), digest=f["digest"])
        elif kind == "cib-differs":
            if "_" in (f["peer_admin_epoch"], f["peer_epoch"], f["peer_num_updates"]):
                raise UnsupportedError(f"{self.name} compared a digest without a version")
            self.add(t, version(f), kind="differs", **{"from": self.node(f["peer"])},
                     own=version(f), other=version(f, "peer_"))
        elif kind == "cib-demoted":
            if self.primary:
                self.add(t, kind="demoted")
            self.primary = False
        elif kind == "cib-wrote":
            self.wrote(f)
        elif kind == "cib-write-failed":
            raise UnsupportedError(f"a write to disk that failed on {self.name}: {f['error']}")
        elif kind == "cib-disk-unusable" and self.has_file:
            raise UnsupportedError(f"{self.name} could not use the CIB on its disk")
        elif kind == "dc-set" and f["dc"] == self.name:
            self.primary = True
            self.add(t, kind="set-dc", dc=self.node(self.name))
        elif kind == "join-answered":
            self.answers.setdefault((f["dc"], f["join"]), []).append(
                Answer(self.now, len(self.seq), self.holds))
            self.add(t, kind="answered", dc=self.node(f["dc"]))
        elif kind == "join-round":
            self.drop_offers()
            self.best = None
        elif kind == "join-generation":
            if self.best is not None:
                self.best.generation = version(f)
        elif kind == "join-accepted":
            one = Acceptance(self.now, len(self.seq), f["node"], f["join"], f["ref"])
            if "with first" in line.site.fmt or "best" in f:
                self.best = one
            self.accepted.append(one)
            self.offers.append(len(self.seq))
            self.add(t, kind="offered", dc=self.node(self.name), member=self.node(f["node"]))
        elif kind == "join-finalized":
            self.offers = []
            self.add(t, kind="finalized", dc=self.node(self.name),
                     host=self.node(f.get("host", self.name)))

    def completed(self, t: int, f: dict[str, str]) -> None:
        op, origin = f["op"], f["origin"]
        block, self.block = self.block, []
        if op in CHANGING:
            raise UnsupportedError(f"a {op} on {self.name}")
        if op not in UPDATES:
            if op == "cib_replace":
                self.subs = []
                if self.replacing and changes_disk(block):
                    # the write after one that the copy overtook begins after the copy
                    self.unsure = self.unsure or self.overtaken
                    self.replaced = not self.overtaken
                self.replacing = self.overtaken = False
                if self.copy is not None:
                    self.copy["changes"] = patchset_changes(block)
                    self.copy = None
            return
        failed = f["rc"] == MISSING and op == "cib_modify" and origin != "local"
        if f["rc"] != "0" and not failed:
            raise UnsupportedError(f"a failed {op} on {self.name}: {f['result']}")
        if origin == "local":  # a request of a transaction
            self.subs.append(patchset_changes(block))
            return
        base = f"{origin}/{f['client']}/{f['call']}"
        changes = patchset_changes(block)
        content: Content = self.subs if op == "cib_commit_transact" else changes
        self.subs = []
        self.procs.setdefault(base, []).append(
            Processing(t, op, content, len(self.seq), self.at, f["section"], failed))
        self.add(t, version(f), kind="failed" if failed else "applied",
                 **{"from": self.node(origin)}, rid=None, version=version(f),
                 **({} if failed else {"changes": changes}))

    def crashed(self) -> None:
        """The node booted after a crash: what its daemons had begun before is lost (the
        requests of a transaction not committed, a patchset, the offers of a round not
        finalized)."""
        if self.unsure or self.overtaken:
            raise UnsupportedError(f"{self.name} crashed after a write to disk that a copy of the "
                                   "same version came close to")
        self.replacing = self.replaced = False
        self.copy = None
        self.primary = False
        self.drop_offers()
        self.subs, self.block, self.shown, self.refused = [], [], {}, {}
        self.holds = self.best = None

    def drop_offers(self) -> None:
        """Leave out the offers accepted since the last finalization."""
        for i in self.offers:
            self.seq[i] = None
        self.offers = []

    def end(self) -> list[dict[str, Any]]:
        return [o for i, one in enumerate(self.seq)
                for o in ([] if one is None else [one]) + self.writes.get(i, [])]


def version(f: dict[str, str], prefix: str = "") -> str:
    return ".".join(f[prefix + k] for k in ("admin_epoch", "epoch", "num_updates"))


class GroupChange(NamedTuple):
    """One member's line about a change of the process group: when (ms), the member, the
    nodes that left and joined (with the reasons), the members after it, and the `seq` of its
    last line."""

    t: int
    seq: int
    observer: str
    left: dict[str, str]
    joined: dict[str, str]
    members: frozenset[str]


def group_changes(logs: dict[str, list[dict[str, Any]]]) -> list[GroupChange]:
    """The changes of the CIB managers' process group, as each member logged them, by time."""
    out = []
    for observer, lines in logs.items():
        current: dict[str, Any] | None = None
        for ev in lines:
            line = parsed(ev)
            if line is None or not line.kind.startswith("cpg-") or line.fields.get("group") != GROUP:
                continue
            f = line.fields
            # The counter starts again in a new process, whose pid may be the old one's (a
            # container's), but a change's lines that leave and join come before its members.
            event = (ev.get("pid"), f["event"])
            if current is None or current["event"] != event or (
                    line.kind != "cpg-member" and current["members"]):
                if current is not None:
                    out.append(finish(observer, current))
                current = {"event": event, "t": 0, "left": {}, "joined": {}, "members": set()}
            current["t"], current["seq"] = ev["t"] // 1_000_000, ev["seq"]
            name = f"node{f['node']}"  # the test bed's node<i> has the node ID i
            if line.kind == "cpg-left":
                current["left"][name] = f["reason"]
            elif line.kind == "cpg-joined":
                current["joined"][name] = f["reason"]
            else:
                current["members"].add(name)
        if current is not None:
            out.append(finish(observer, current))
    return sorted(out, key=lambda c: c.t)


def finish(observer: str, c: dict[str, Any]) -> GroupChange:
    return GroupChange(c["t"], c["seq"], observer, c["left"], c["joined"], frozenset(c["members"]))


class Faults:
    """The faults of a run for the driver's sequence, and the parts of the CIB managers'
    process group that they leave, to tell the groups of a partition and the parts a merge
    covers."""

    def __init__(self, nodes: list[str], driver: list[dict[str, Any]], changes: list[GroupChange]) -> None:
        self.index = {n: i for i, n in enumerate(nodes)}
        self.driver, self.changes = driver, changes
        self.parts: list[set[str]] = []
        self.out: list[dict[str, Any]] = []
        self.down_at: dict[str, list[tuple[int, int]]] = {}
        self.reboots: dict[str, list[tuple[int, int]]] = {}  # (crash, next boot), ms

    def events(self, cut: int | None) -> list[tuple[int, str, Any]]:
        """The faults to make, by the time they began: (t, kind, what)."""
        out: list[tuple[int, str, Any]] = []
        up: set[str] = set()
        fenced: set[str] = set()
        anchors: list[tuple[int, int]] = []  # (rank, begin): a delay ranks after the others
        for ev in self.driver:
            t, typ, node = ev["t"] // 1_000_000, ev["type"], str(ev.get("node"))
            begun = ev.get("begun", ev["t"]) // 1_000_000
            if cut is not None and ev["t"] >= cut:
                break
            if typ == "power" and ev.get("state") == "on" and node not in up:
                up.add(node)
                fenced.discard(node)
                out.append((t, "boot", node))
            elif typ == "power" and ev.get("state") == "off":
                fenced.add(node)
                if node in up:
                    up.discard(node)
                    out.append((t, "crash", node))
            elif typ in ("fault", "heal") and ev.get("id") == "crash-reboot":
                if typ == "fault":
                    if ev.get("disk", "keep") != "keep":
                        raise UnsupportedError(f"a crash-reboot with the disk {ev.get('disk')}")
                    if node in up:
                        up.discard(node)
                        out.append((begun, "crash", node))
                elif node not in up and node not in fenced:
                    up.add(node)
                    out.append((begun, "boot", node))
            elif typ == "fault" and ev.get("id") == "daemon-crash" and ev.get("daemon") in KILLED:
                raise UnsupportedError(f"a kill of {ev.get('daemon')}")
            elif typ == "fault" and ev.get("id") in ("partition", "hang", "delay"):
                if ev.get("asymmetric"):
                    raise UnsupportedError("an asymmetric partition")
                anchors.append((ev.get("id") == "delay", begun))
        # A node's CIB manager is gone from its crash until it joined the group again, or
        # until the node's next crash if it did not before that: the others may see the old
        # one leave only after the node is powered on again. The node itself is down until it
        # boots.
        down_at: dict[str, list[tuple[int, int]]] = {}
        for t, kind, node in out:
            if kind == "crash":
                boot = next((b for b, k, n in out if n == node and k == "boot" and b > t), 2**62)
                again = next((b for b, k, n in out if n == node and k == "crash" and b > t), 2**62)
                back = next((c.t for c in self.changes if boot <= c.t < again
                             and c.joined.get(node) == PROC_JOIN), again)
                down_at.setdefault(node, []).append((t, back))
                self.reboots.setdefault(node, []).append((t, boot))
        self.down_at = down_at
        lefts = [c for c in self.changes if any(r == NODE_DOWN and not crashed(down_at, n, c.t)
                                                for n, r in c.left.items())]
        used: set[int] = set()
        for first, group in clusters(lefts):
            # the latest partition or hang before it, else the latest delay, that no earlier
            # partition began with: a delay begun between a partition and its detection is not
            # its cause
            near = [(r, a) for r, a in anchors if first - STALE <= a <= first and a not in used]
            begun = max((a for r, a in near if r == min(r for r, _ in near)), default=first)
            used.add(begun)
            out.append((begun, "partition", group))
        joins = [c for c in self.changes if NODE_UP in c.joined.values()]
        for _, group in clusters(joins):
            out.append((group[0].t, "merge", group))
        unexplained = [(c.observer, n, r) for c in self.changes for n, r in c.left.items()
                       if r != NODE_DOWN and not crashed(down_at, n, c.t)]
        if unexplained:
            observer, n, r = unexplained[0]
            raise UnsupportedError(f"{n} left the CIB managers' group{r} on {observer}")
        cut_ms = None if cut is None else cut // 1_000_000
        return sorted((e for e in out if cut_ms is None or e[0] < cut_ms), key=lambda e: e[0])

    def make(self, cut: int | None) -> list[dict[str, Any]]:
        """The driver's sequence. The parts change, and the observations are made, in the
        order the changes took effect: a boot when the node's CIB manager joined the group,
        which need not be the order of the boots. An observation whose begin is before the one
        above it begins with that one instead (its window ends where it did)."""
        events = self.events(cut)
        when = [self.joined(t, what) if kind == "boot" else t for t, kind, what in events]
        for _, (t, kind, what) in sorted(zip(when, events, strict=True), key=lambda x: x[0]):
            getattr(self, kind)(t, what)
        for above, o in zip(self.out, self.out[1:], strict=False):
            if o["t"] < above["t"]:
                end = o["t"] + o.pop("span", 0)
                o["t"] = above["t"]
                if end > o["t"]:
                    o["span"] = end - o["t"]
        return self.out

    def joined(self, t: int, node: str) -> int:
        """When (ms) the CIB manager of `node`, started at `t`, had joined the group, as its
        last member said so."""
        # until its next crash (a leave seen late may be the process before this one's)
        until = min((a for a, _ in self.down_at.get(node, []) if a > t), default=2**62)
        return max((c.t for c in self.changes if t <= c.t <= until
                    and c.joined.get(node) == PROC_JOIN), default=t)

    def ids(self, nodes: set[str] | frozenset[str]) -> list[int]:
        return sorted(self.index[n] for n in nodes)

    def part_of(self, node: str) -> set[str] | None:
        return next((p for p in self.parts if node in p), None)

    def boot(self, t: int, node: str) -> None:
        until = self.joined(t, node)
        own = next((c for c in self.changes if t <= c.t <= until and c.observer == node
                    and c.joined.get(node) == PROC_JOIN), None)
        others = set() if own is None else set(own.members) - {node}
        if others:
            part = next((p for p in self.parts if p == others), None)
            if part is None:
                raise UnsupportedError(f"{node} joined the CIB managers {sorted(others)}, not a part")
            part.add(node)
        else:
            self.parts.append({node})
        self.out.append(spanned(t, until, kind="boot", node=self.index[node]))

    def crash(self, t: int, node: str) -> None:
        part = self.part_of(node)
        if part is not None:
            part.discard(node)
            if not part:
                self.parts.remove(part)
        back = next((b for a, b in self.down_at.get(node, []) if a == t), 2**62)  # its CIB manager back
        seen = [c.t for c in self.changes if t <= c.t < back and node in c.left]
        until = max((x for x in seen if x <= (seen[0] if seen else t) + CHANGE), default=t)
        self.out.append(spanned(t, until, kind="crash", node=self.index[node]))

    def partition(self, t: int, group: list[GroupChange]) -> None:
        gone = {n for c in group for n, r in c.left.items() if r == NODE_DOWN}
        part = next((p for p in self.parts if gone & p), None)
        if part is None:
            raise UnsupportedError(f"{sorted(gone)} left a part they were not in")
        views = {c.observer: c.members for c in group if c.observer in part}
        groups = sorted({frozenset(v & part) for v in views.values()}, key=lambda g: sorted(g))
        rest = part - set().union(*groups)
        if rest:
            groups.append(frozenset(rest))
        if sum(len(g) for g in groups) != len(part) or len(groups) < 2:
            raise UnsupportedError(f"views {sorted(map(sorted, groups))} do not split the part {sorted(part)}")
        until = group[-1].t
        self.parts.remove(part)
        left = set(part)
        for g in groups[:-1]:
            left -= g
            self.out.append(spanned(t, until, kind="partition",
                                    groups=sorted([self.ids(g), self.ids(left)])))
        self.parts += [set(g) for g in groups]

    def merge(self, t: int, group: list[GroupChange]) -> None:
        view = frozenset().union(*(c.members for c in group))
        covered = [p for p in self.parts if p & view]
        if set().union(*covered) != view:
            raise UnsupportedError(f"the CIB managers {sorted(view)} merged, not whole parts")
        if len(covered) < 2:
            return
        covered.sort(key=lambda p: min(self.index[n] for n in p))
        joined = set(covered[0])
        for p in covered[1:]:
            joined |= p
            self.out.append(spanned(t, group[-1].t, kind="merge", part=self.ids(joined)))
        self.parts = [p for p in self.parts if not p & view] + [joined]


def crashed(down_at: dict[str, list[tuple[int, int]]], node: str, t: int) -> bool:
    """Whether `node` was down (from its crash until its CIB manager joined the group again,
    or until its next crash) at `t` (ms)."""
    return any(a <= t <= b for a, b in down_at.get(node, []))


def clusters(changes: list[GroupChange]) -> list[tuple[int, list[GroupChange]]]:
    """Lines of the group grouped into changes: each with the lines within CHANGE ms of its first."""
    out: list[tuple[int, list[GroupChange]]] = []
    for c in changes:
        if out and c.t - out[-1][0] <= CHANGE:
            out[-1][1].append(c)
        else:
            out.append((c.t, [c]))
    return out


def node_order(name: str) -> tuple[int, str]:
    """Nodes in the order of their IDs (node<i> has ID i, as in the test bed)."""
    tail = name.removeprefix("node")
    return (int(tail), "") if tail.isdigit() else (2**31, name)


def restarts(n: str, logs: list[dict[str, Any]], driver: list[dict[str, Any]]) -> None:
    """Raise if a daemon of node `n` started again with no reboot of the node: a restart the
    model does not have, as of a daemon that exited by itself or with another it depends on."""
    boots = [ev["t"] for ev in driver if ev.get("node") == n and (
        ev.get("type") == "power" or ev.get("id") == "crash-reboot")]
    last: dict[str, tuple[Any, int]] = {}
    for ev in logs:
        if "pid" not in ev:
            continue
        daemon = ev["src"].split("/", 1)[1]
        if daemon in last and last[daemon][0] != ev["pid"] and not any(
                last[daemon][1] <= b <= ev["t"] for b in boots):
            raise UnsupportedError(f"{daemon} of {n} started again (pid {last[daemon][0]} to "
                                   f"{ev['pid']}) while the node ran")
        last[daemon] = (ev["pid"], ev["t"])


# A node's view of the group from a point of its log on: (ms, seq, members).
View = tuple[int, int, frozenset[str]]


def views(logs: dict[str, list[dict[str, Any]]], changes: list[GroupChange],
          down_at: dict[str, list[tuple[int, int]]]) -> dict[str, list[View]]:
    """Each node's view of the CIB managers' group over its log: the members after each change
    it logged, and none from a crash of it on (from its first line after the crash: the driver's
    begin of a crash is a little before the node stops)."""
    out: dict[str, list[View]] = {n: [] for n in logs}
    for c in changes:
        out[c.observer].append((c.t, c.seq, c.members))
    for n, downs in down_at.items():
        for a, b in downs:
            first = next((ev for ev in logs.get(n, []) if ev["t"] // 1_000_000 >= a), None)
            t, seq = (b, 2**62) if first is None else (max(a, first["t"] // 1_000_000), first["seq"])
            out.setdefault(n, []).append((t, seq, frozenset()))
    for v in out.values():
        v.sort(key=lambda x: (x[1], bool(x[2])))  # a crash before a change logged at its line
    return out


def saw(view: list[View], node: str, t: int) -> bool:
    """Whether `node` was in a view that held within VIEW ms of `t` (ms): a member logs a change
    of the group some time after the configuration it was in changed."""
    held = [m for at, _, m in view if at <= t - VIEW][-1:] + [
        m for at, _, m in view if t - VIEW < at <= t + VIEW]
    return any(node in m for m in held)


def down(view: list[View], downs: list[tuple[int, int]], t: int) -> bool:
    """Whether a node with `view` and `downs` (its crashes and next boots, ms) was down at `t`:
    from its first line after a crash (its empty view) to the boot. A message sent after the boot
    that it did not receive `received` tells apart."""
    starts = [at for at, _, m in view if not m]
    return any(next((x for x in starts if x >= a), b) <= t <= b for a, b in downs)


def held(view: list[View], node: str, seq: int) -> bool:
    """Whether `node` was in the view a node had at its line `seq`."""
    before = [m for _, s, m in view if s < seq]
    return bool(before) and node in before[-1]


def received(view: list[View], origin: str, t: int, seq: int) -> bool:
    """Whether a node with `view` may have received at its line `seq` a message `origin` sent at
    `t` (ms): the node had the origin in its view at that line, and logged no view without it
    from `t` to there. A member gets the messages of a configuration before the change that
    ends it, and those of a later one only in a view that has the sender again."""
    before = [(at, m) for at, s, m in view if s < seq]
    return bool(before) and origin in before[-1][1] and all(origin in m for at, m in before if at > t)


def assign(n: str, base: str, procs: list[Processing], fws: list[str], at: dict[str, int],
           allowed: Callable[[int, Processing], bool]) -> list[str]:
    """The forwardings of request ID `base` (`fws`, in order) that node `n`'s processings of it
    were: each after its forwarding, in order, and `allowed(i, proc)`. When that leaves more
    than one choice, the run is not supported."""
    def ok(i: int, pr: Processing) -> bool:
        return at[fws[i]] <= pr.t and allowed(i, pr)
    left: list[int] = []
    for pr in procs:
        i = next((i for i in range(left[-1] + 1 if left else 0, len(fws)) if ok(i, pr)), None)
        if i is None:
            raise UnsupportedError(f"{n} processed {base} at {pr.t} ms, which no forwarding explains")
        left.append(i)
    right: list[int] = []
    for pr in reversed(procs):
        i = next(i for i in range((right[-1] if right else len(fws)) - 1, -1, -1) if ok(i, pr))
        right.append(i)
    if left != right[::-1]:
        raise UnsupportedError(f"{n} processed {base} {len(procs)} of {len(fws)} times: "
                               "which forwardings is not clear")
    return [fws[i] for i in left]


def resolve(base: str, readers: list[Node], fws: list[str], requests: dict[str, Request],
            at: dict[str, int], seen: dict[str, list[View]],
            reboots: dict[str, list[tuple[int, int]]]) -> None:
    """Which forwarding of request ID `base` each node's processing of it was, recorded in the
    request and the node's `applied` observation. The origin processes its own forwardings in
    the order it made them, and none of them after its next boot; another node, those it received
    (`received`), not made while it was down, of those the origin sent to it: that the origin
    processed in a view with the node (`held`) and did the same with, or else made while it saw
    the node in the group (`saw`)."""
    origin = base.split("/", 1)[0]
    mine: dict[int, Processing] = {}

    def by_origin(i: int, pr: Processing) -> bool:
        return requests[fws[i]].op == pr.op

    def own(i: int, pr: Processing) -> bool:
        return by_origin(i, pr) and not any(at[fws[i]] <= boot <= pr.t
                                            for _, boot in reboots.get(origin, []))

    for r in sorted(readers, key=lambda r: r.name != origin):
        procs = r.procs.get(base)
        if not procs:
            continue
        if r.name == origin:
            rids = assign(r.name, base, procs, fws, at, own)
            mine = {fws.index(rid): pr for rid, pr in zip(rids, procs, strict=True)}
        else:
            def got(i: int, pr: Processing, n: str = r.name,
                    mine: dict[int, Processing] = mine) -> bool:
                t = at[fws[i]]
                if not (by_origin(i, pr) and received(seen[n], origin, t, pr.seq)
                        and not down(seen[n], reboots.get(n, []), t)):
                    return False
                if i in mine:  # the origin received it in the view it sent it in
                    return held(seen[origin], n, mine[i].seq) and compatible(mine[i], pr)
                return saw(seen[origin], n, t)
            rids = assign(r.name, base, procs, fws, at, got)
        for rid, pr in zip(rids, procs, strict=True):
            req = requests[rid]
            req.section = pr.section
            if pr.failed:
                req.failed.add(r.name)
            if pr.op == "cib_commit_transact":
                req.subs[r.name] = pr.content  # type: ignore[assignment]
            else:
                req.changes[r.name] = pr.content  # type: ignore[assignment]
            obs = r.seq[pr.pos]
            assert obs is not None
            obs["rid"] = rid


def match_answers(readers: dict[str, Node]) -> None:
    """Find the answer that every acceptance of an offer in the trace took, and leave out the
    other answers (the module's documentation). Of the acceptances of one node's answers to one
    join, the last takes the latest answer that fits it, then the one before. An acceptance that
    was left out takes its answer too, so that no other does, and the answer is left out with it."""
    taken: dict[str, set[int]] = {n: set() for n in readers}
    shown: dict[str, set[int]] = {n: set() for n in readers}
    for dc, r in readers.items():
        for a in reversed(r.accepted):
            left_out = r.seq[a.pos] is None
            answers = readers[a.member].answers.get((dc, a.join), []) if a.member in readers else []
            second = a.second()
            fits = [x for x in answers if x.t <= a.t and x.pos not in taken[a.member]
                    and second in (x.t // 1000, (x.t + CLOCK) // 1000)]
            if left_out:
                if fits:
                    taken[a.member].add(fits[-1].pos)
                continue
            if not fits:
                raise UnsupportedError(f"{dc} accepted an offer of {a.member} at {a.t} ms, which no "
                                       "answer of that node explains")
            answer = fits[-1]
            if None not in (answer.holds, a.generation) and answer.holds != a.generation:
                raise UnsupportedError(f"{a.member} offered {dc} version {a.generation}, but its log "
                                       f"shows {answer.holds} when it answered")
            taken[a.member].add(answer.pos)
            shown[a.member].add(answer.pos)
    for n, r in readers.items():
        for x in (x for one in r.answers.values() for x in one):
            if x.pos not in shown[n]:
                r.seq[x.pos] = None


Logs = dict[str, list[dict[str, Any]]]


def node_logs(events: list[dict[str, Any]], nodes: list[str], driver: list[dict[str, Any]],
              cut: int | None) -> tuple[Logs, Logs]:
    """Every node's lines of the daemons, all of them and those before the `cut` (ns)."""
    logs: Logs = {}
    kept: Logs = {}
    for n in nodes:
        logs[n] = daemon_log(events, n, DAEMONS)
        stop = next((i for i, ev in enumerate(logs[n]) if cut is not None and ev["t"] >= cut),
                    len(logs[n]))
        kept[n] = logs[n][:stop]
        if not any(ev.get("sev") == "debug" and str(ev.get("loc")).startswith("controld_")
                   for ev in kept[n] if ev["src"].endswith("/pacemaker-controld")):
            # the DC's acceptances of offers and finalizations from its own CIB would be missing
            raise UnsupportedError(f"the controller of {n} did not log at debug level")
        restarts(n, kept[n], driver)
    return logs, kept


class Forwardings:
    """The updates that the nodes forwarded to all: the requests of the trace by their ID there,
    those of each request ID of the log in order, and when each was forwarded (ms)."""

    def __init__(self, kept: Logs) -> None:
        self.requests: dict[str, Request] = {}
        self.of: dict[str, list[str]] = {}
        self.at: dict[str, int] = {}
        for lines in kept.values():
            for ev in lines:
                line = parsed(ev)
                if line is not None and line.kind == "cib-forwarded" and line.fields["host"] == "all" \
                        and line.fields["op"] in UPDATES:
                    f = line.fields
                    base = f"{f['origin']}/{f['client']}/{f['call']}"
                    rid = f"{base}#{len(self.of.setdefault(base, []))}"
                    self.of[base].append(rid)
                    self.requests[rid] = Request(f["op"])
                    self.at[rid] = ev["t"] // 1_000_000


def read_node(r: Node, lines: list[dict[str, Any]], reboots: list[tuple[int, int]]) -> None:
    """Give a node's `lines` to its reader. What the process that died in one of the `reboots` had
    not finished by its last line is lost: cleared at the boot."""
    last = 0
    boots = sorted(b for _, b in reboots)
    for ev in lines:
        while boots and ev["t"] // 1_000_000 >= boots[0]:
            boots.pop(0)
            r.crashed()
        line = parsed(ev)
        if line is None or line.kind in logcat.DESIGN_KINDS:
            continue
        t = last = max(last, ev["t"] // 1_000_000)
        r.at, r.now = ev["seq"], ev["t"] // 1_000_000
        r.line(t, line)


def shown_changes(requests: dict[str, Request], seqs: list[list[dict[str, Any]]]) -> set[Change]:
    """Every change that the run shows, but the removals of whole elements."""
    of_requests = [ch for req in requests.values()
                   for ch in [*req.changes.values(), *(c for subs in req.subs.values() for c in subs)]]
    of_nodes = [o["changes"] for seq in seqs for o in seq if "changes" in o]
    return {c for ch in of_requests + of_nodes for c in ch if c[1] != "*"}


def request_json(rid: str, req: Request, keys: Keys, attribute: tuple[str, str] | None) -> dict[str, Any]:
    """The request `rid` as the trace has it. `attribute` is the path and the value of the nvpair
    that it is taken to set when the log does not show what it changes."""
    if req.op == "cib_commit_transact":
        subs = list(req.subs.values())
        if len({len(x) for x in subs}) > 1:
            raise UnsupportedError(f"nodes made transaction {rid} of different requests")
        return {"op": "transaction", "requests": [
            keys.json(merged(list(one))) for one in zip(*subs, strict=True)]}
    changes = merged(list(req.changes.values()))
    needs: list[Change]
    if attribute is not None:
        path, value = attribute
        changes, needs = [(path, "value", value)], [(path, "", "")]
    else:
        needs = req.needs(changes)
    out: dict[str, Any] = {"op": "patch", "changes": keys.json(changes)}
    if needs:
        out["needs"] = keys.json(needs)
    if req.failed:
        out["strict"] = True
    return out


def set_attribute(rid: str, req: Request, t: int, driver: list[dict[str, Any]], index: dict[str, int],
                  shown: set[Change]) -> tuple[str, str] | None:
    """The path and the value of the nvpair that a request forwarded at `t` (ms) whose change the
    log does not show sets, if the driver's record tells (the module's documentation)."""
    if not req.unshown():
        return None
    origin, client, _ = rid.split("/")
    if client != "crm_attribute" or (asked := set_by(driver, origin, t)) is None:
        return None
    path = nvpair(asked, index, shown)
    return None if path is None else (path, asked.value)


def number_observations(seqs: list[list[dict[str, Any]]], number: dict[str, int], keys: Keys) -> None:
    """Put numbers for the requests, the keys and values, and the digests in the observations."""
    digests: dict[str, int] = {}
    for seq in seqs:
        for o in seq:
            if "rid" in o:
                o["request"] = number[o.pop("rid")]
            if "changes" in o:
                o["changes"] = keys.json(o["changes"])
            if "digest" in o:
                o["digest"] = digests.setdefault(o["digest"], len(digests))


def reduce(events: list[dict[str, Any]]) -> dict[str, Any]:
    """The trace of a run's events (events.jsonl)."""
    driver = [ev for ev in events if ev.get("src") == "driver"]
    nodes = sorted({ev["node"] for ev in driver if ev.get("type") == "power"}, key=node_order)
    if not nodes:
        raise UnsupportedError("no nodes")
    index = {n: i for i, n in enumerate(nodes)}
    cut = activity_end(driver)
    logs, kept = node_logs(events, nodes, driver, cut)
    changes = group_changes({n: [ev for ev in logs[n] if ev["src"].endswith("/pacemaker-based")]
                             for n in nodes})
    faults = Faults(nodes, driver, changes)
    driver_seq = faults.make(cut)
    # A node processes a request only after its origin forwarded it, which may come later in
    # the order of the nodes: every forwarding is numbered first, in the order of its origin.
    forwarded = Forwardings(kept)
    requests, at = forwarded.requests, forwarded.at
    readers = {n: Node(n, index, forwarded.of) for n in nodes}
    for n, r in readers.items():
        read_node(r, kept[n], faults.reboots.get(n, []))
    # Which forwarding each processing was. The origin processes its own forwardings in the
    # order it made them (none after its next boot); another node, those it received, which
    # did what the origin's did, while it saw the origin in the group.
    seen = views(logs, changes, faults.down_at)
    for base in sorted({b for r in readers.values() for b in r.procs}):
        resolve(base, list(readers.values()), forwarded.of.get(base, []), requests, at, seen, faults.reboots)
    for r in readers.values():
        r.drop_offers()  # of a round the trace ends in
    match_answers(readers)
    seqs = [r.end() for r in readers.values()]
    shown = shown_changes(requests, seqs)
    # Keys and values are numbered as they appear: in the requests, then in the observations.
    keys = Keys({(p, a) for p, a, _ in shown})
    order = sorted(requests, key=lambda rid: at[rid])  # stable: a node's own order
    out_requests = [request_json(rid, requests[rid], keys,
                                 set_attribute(rid, requests[rid], at[rid], driver, index, shown))
                    for rid in order]
    number_observations(seqs, {rid: i for i, rid in enumerate(order)}, keys)
    return {"nodes": len(nodes), "pings": sum(o["kind"] == "digested" for seq in seqs for o in seq),
            "undigested": [key for (_, attr), key in keys.ids.items() if attr in FILTERED],
            "rewrites": [r.rewrites for r in readers.values()], "requests": out_requests,
            "sequences": [*seqs, driver_seq], "node_names": nodes}


def main(argv: list[str] | None = None) -> int:
    return reduce_common.main("reduce_cib", reduce, __doc__, argv)


if __name__ == "__main__":
    sys.exit(main())
