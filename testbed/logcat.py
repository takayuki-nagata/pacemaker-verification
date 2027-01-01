# SPDX-License-Identifier: GPL-2.0-or-later
"""The log lines of Pacemaker 2.1.11 that the test bed reads, by the call that logs them.

Every line of a Pacemaker daemon's log file names its call: `(func@file.c:line)`, with the
file name only (the build's `__FILE__`), and its message is what a fixed format string made
of the call's arguments. SITES lists the calls the test bed reads: the upstream file, the
function and the line of the call, its format string and a name for each of its
conversions. A line is looked up by its call, not by its text, and its arguments are taken
apart by the format string: `parse` gives the kind of the line and its fields by name.
tests/scripts/test_logcat.py checks every entry against the pinned upstream source (the
function holds the call on that line, and the call's format is the one written here), so a
move to another release shows every call that moved or changed.

The format strings are written as the compiler sees them, with these macros expanded:
MACROS (CRM_XS is libqb's QB_XS where libqb has it: the log file shows `|` either way, and
CRM_CORE_DIR, a directory chosen when Pacemaker is built, is read as a field). A conversion
`%s` (`%.Ns` too) matches any text, `%d`, `%i` any integer and `%u`, `%lu`, `%llu` any
natural number, `%x` one in hexadecimal, with the lengths `l`, `ll` and `z`, a width and `#`;
`%p` matches an address. Where text and conversions do not
determine how a message splits, the fields take the shortest text that lets the rest of the
message match, from the first field on; `values` names the strings a field can be where
that would split wrongly (two conversions next to each other, a field before an optional
part). So a value that contains the text which follows its field in the format (`Setting
A[H]: X -> Y` with an old value that contains ` -> `) is cut at its first occurrence; the
test bed's workloads use no such values.

Some calls log a message that was formatted earlier, `crm_debug("%s", msg)`: such a site
names the line of the call that made the message (`built`) and that call's format. A dump
of an XML tree (`crm_log_xml_trace(xml, "Reply")`) logs one line per element, `Reply` then
the element's line as the XML is printed: its sites have `xml` set and the text as `fmt`,
and its lines parse into the element's name (`element`, "" for an end tag) and attributes.
A dump of a patchset (`pcmk__log_xml_patchset`) logs one line per line of its text, which
has no single format: its site has `raw` set and no format, and its lines parse into the
whole message (`text`), for the reader to take apart (testbed/reduce_cib.py).

REASONS lists, in the same form, calls that log nothing but make the reason that the line of
a processed request shows; `reason` reads such a text, and the test checks them likewise.

The lines of corosync name no call and are not here (testbed/reduce_attrd.py reads its
membership lines), nor are the words testbed/checks.py looks for in every line of every
daemon (an internal error may come from any of many calls).
"""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from functools import cache
from typing import Any, NamedTuple

MACROS = {"CRM_XS": "|", "PRIu32": "u", "PRIu64": "lu", "CRM_CORE_DIR": "%s",
          "PCMK__OP_FMT": "%s_%s_%u", "PCMK_OPT_CLUSTER_DELAY": "cluster-delay"}
# A printf conversion of the forms above, or `%%`
CONVERSION = re.compile(r"%(?:%|#?\d*(\.\d+)?(l|ll|z)?([sdiupx]))")
FIELD = {"s": ".*?", "d": "-?[0-9]+", "i": "-?[0-9]+", "u": "[0-9]+", "x": "(?:0x)?[0-9a-f]+",
         "p": r"0x[0-9a-f]+|\(nil\)"}
# what pcmk_exec_status_str returns (include/crm/common/results.h)
EXEC_STATUSES = ("pending", "complete", "Cancelled", "Timed Out", "NOT SUPPORTED", "Error",
                 "Hard error", "Fatal error", "Not installed", "Internal communication failure",
                 "Cannot execute now", "No fence device", "CIB secrets unavailable", "UNKNOWN!")


class Site(NamedTuple):
    """A call that logs a line: its kind (several calls may share one), where it is upstream,
    its format string, the names of the conversions in order, and the strings some fields
    can be (tried in this order)."""

    kind: str
    file: str  # the path in upstream/pacemaker
    func: str
    line: int
    fmt: str
    fields: tuple[str, ...] = ()
    values: dict[str, tuple[str, ...]] = {}
    built: int | None = None  # the line of the call that formatted the message logged here
    xml: bool = False
    raw: bool = False  # a dump of a patchset: the message is kept whole, as `text`


# The table is not mutated: it is built when the module is imported, where mutmut sees no
# test reach it, and tests/scripts/test_logcat.py checks every entry against the upstream
# source instead (which the mutation runs do not copy).
# pragma: no mutate start
def _reasons() -> list[Site]:
    """The calls that make the reason of a request's result, which the line `request` shows
    in its field `reason`: they log nothing themselves."""
    ipc = "daemons/attrd/attrd_ipc.c"
    absent = ("Attribute %s does not exist", ("attr",))
    return [
        # an update of an attribute the node does not know: one of several in a request, and one
        Site("no-attribute", ipc, "attrd_client_update", 421, *absent),
        Site("no-attribute", ipc, "attrd_client_update", 465, *absent),
    ]


def _sites() -> list[Site]:
    corosync = "daemons/attrd/attrd_corosync.c"
    messages = "daemons/attrd/attrd_messages.c"
    ipc = "daemons/attrd/attrd_ipc.c"
    sync = "daemons/attrd/attrd_sync.c"
    elections = "daemons/attrd/attrd_elections.c"
    election = "lib/cluster/election.c"
    join_dc = "daemons/controld/controld_join_dc.c"
    attrd = "daemons/attrd/pacemaker-attrd.c"
    cpg = "lib/cluster/cpg.c"
    request = ("Processed %s request from %s %s: %s%s%s%s",
               ("op", "origin_type", "origin", "status", "open", "reason", "close"),
               {"origin_type": ("client", "peer", "originator"), "status": EXEC_STATUSES,
                "open": (" (", ""), "close": (")", "")})
    count = ("%d clients now on waitlist", ("count",))
    upd = "update_attr_on_host"
    return [
        # values applied
        Site("set", corosync, upd, 282,
             "Setting %s[%s]%s%s: %s -> %s | from %s with %s write delay and node XML ID %s",
             ("attr", "host", "in", "set_type", "old", "new", "peer", "delay", "xml_id"),
             {"in": (" in ", "")}),
        Site("same", corosync, upd, 321, "%s[%s] from %s is unchanged (%s), forcing write",
             ("attr", "host", "peer", "value")),
        Site("same", corosync, upd, 325, "%s[%s] from %s is unchanged (%s)",
             ("attr", "host", "peer", "value")),
        Site("kept", corosync, upd, 277, "%s[%s]: local value '%s' takes priority over '%s' from %s",
             ("attr", "host", "mine", "theirs", "peer")),
        # peers and members
        Site("peer", corosync, "attrd_peer_change_cb", 184, "Node %s[%u] is %s a peer",
             ("node", "id", "change"), {"change": ("now", "no longer")}),
        Site("node-state", corosync, "attrd_peer_change_cb", 174, "%s node %s[%u] is now %s",
             ("type", "node", "id", "state"), {"type": ("Cluster", "Remote")}),
        Site("node-state", corosync, "attrd_peer_change_cb", 190, "%s node %s[%u] is now %s (was %s)",
             ("type", "node", "id", "state", "was"), {"type": ("Cluster", "Remote")}),
        Site("sync-to", corosync, "attrd_peer_sync", 593, "Syncing values to %s", ("peer",)),
        Site("protocol-all", messages, "attrd_send_protocol", 334,
             "Broadcasting attrd protocol version %s for node %s[%u]", ("version", "node", "id")),
        Site("protocol-to", messages, "attrd_send_protocol", 341,
             "Sending attrd protocol version %s for node %s[%u] to node %s[%u]",
             ("version", "node", "id", "peer", "peer_id")),
        # requests
        Site("request", messages, "attrd_handle_request", 306, *request, 297),
        Site("request", messages, "attrd_handle_request", 308, *request, 297),
        Site("reply", messages, "attrd_handle_request", 284, "Reply", xml=True),
        Site("broadcast", ipc, "attrd_client_update", 470, "Broadcasting %s[%s]=%s%s",
             ("attr", "host", "value", "writer"), {"writer": (" (writer)", "")}),
        Site("query", ipc, "attrd_client_query", 194, "Query arrived from %s", ("client",)),
        Site("regex", ipc, "expand_regexes", 255, "Setting %s to %s", ("regex", "value")),
        Site("delay", "daemons/attrd/attrd_attributes.c", "attrd_update_dampening", 106,
             "Update attribute %s delay to %dms (%s)", ("attr", "ms", "readable")),
        Site("no-delay", "daemons/attrd/attrd_attributes.c", "attrd_update_dampening", 110,
             "Update attribute %s to remove delay", ("attr",)),
        # waiting clients
        Site("waitlist", sync, "attrd_add_client_to_waitlist", 166,
             "Added client %s to waitlist for %s sync point", ("client", "wait")),
        Site("waitlist-size", sync, "attrd_add_client_to_waitlist", 168, *count),
        Site("client-left", sync, "attrd_remove_client_from_waitlist", 216, *count),
        Site("alert", sync, "attrd_ack_waitlist_clients", 257,
             "Alerting client %s for reached %s sync point", ("client", "wait")),
        Site("waitlist-size", sync, "attrd_ack_waitlist_clients", 270, *count),
        Site("timed-out", sync, "confirmation_timeout_cb", 379,
             "Timed out waiting for confirmations for client %s", ("client",)),
        # the writer
        Site("election-started", elections, "attrd_start_election_if_needed", 55,
             "Starting an election to determine the writer"),
        Site("presumed", elections, "attrd_handle_election_op", 100,
             "Election lost, presuming %s is writer for now", ("peer",)),
        Site("other-writer", elections, "attrd_check_for_new_writer", 124,
             "Detected another attribute writer (%s), starting new election", ("peer",)),
        Site("new-writer", elections, "attrd_check_for_new_writer", 129,
             "Recorded new attribute writer: %s (was %s)", ("peer", "was")),
        Site("won", elections, "attrd_declare_winner", 140,
             "Recorded local node as attribute writer (was %s)", ("was",)),
        Site("lost-writer", elections, "attrd_remove_voter", 152, "Lost attribute writer %s",
             ("peer",)),
        Site("lost-voter", elections, "attrd_remove_voter", 172,
             "Checking election status upon loss of voter %s", ("peer",)),
        # the election (lib/cluster)
        Site("election-timed-out", election, "election_timer_cb", 53,
             "%s timed out, declaring local node as winner", ("name",)),
        Site("vote-started", election, "election_vote", 325, "Started %s round %d",
             ("name", "round")),
        Site("votes-missing", election, "election_check", 395, "%s still waiting on %d of %d votes",
             ("name", "missing", "members")),
        Site("vote-ignored", election, "election_count_vote", 589,
             "Not counting %s round %d %s from %s because no election in progress",
             ("name", "round", "op", "peer")),
        Site("vote-done", election, "election_count_vote", 659,
             "Processed %s round %d %s (current round %d) from %s (%s)",
             ("name", "round", "op", "current", "peer", "reason")),
        Site("vote-pass", election, "election_count_vote", 682,
             "%s round %d (owner node ID %s) pass: %s from %s (%s)",
             ("name", "round", "owner", "op", "peer", "reason")),
        Site("vote-lost", election, "election_count_vote", 708,
             "%s round %d (owner node ID %s) lost: %s from %s (%s)",
             ("name", "round", "owner", "op", "peer", "reason")),
        # messages of the process group (lib/cluster/cpg.c): one sent, with the sender's number
        # for it (counted per process), and one that passed the checks of a receiver it was for
        Site("cpg-send", cpg, "send_cpg_text", 1061,
             "Queueing CPG message %u to %s (%llu bytes, %d bytes compressed payload): %.200s",
             ("id", "target", "bytes", "size", "payload")),
        Site("cpg-send", cpg, "send_cpg_text", 1066,
             "Queueing CPG message %u to %s (%llu bytes, %d bytes payload): %.200s",
             ("id", "target", "bytes", "size", "payload")),
        # the process group's changes of membership, as a process sees them: a member that
        # left, one that joined (with the reason, " via cpg_join" for a process that joined
        # it), and then every member
        Site("cpg-left", cpg, "node_left", 651,
             "Group %s event %d: %s (node %u pid %u) left%s",
             ("group", "event", "name", "node", "pid", "reason")),
        Site("cpg-joined", cpg, "pcmk__cpg_confchg_cb", 723,
             "Group %s event %d: node %u pid %u joined%s",
             ("group", "event", "node", "pid", "reason")),
        Site("cpg-member", cpg, "pcmk__cpg_confchg_cb", 739,
             "Group %s event %d: %s (node %u pid %u) is member",
             ("group", "event", "name", "node", "pid")),
        Site("cpg-deliver", cpg, "check_message_sanity", 405,
             "Verified %d-byte %sCPG message %d from %s[%u]@%s to %s@%s",
             ("bytes", "compressed", "id", "sender_type", "pid", "sender", "host_type", "host"),
             {"compressed": ("compressed ", "")}),
        # the CIB manager replacing its CIB with one a peer synced (lib/cib), and the DC as
        # the controller knows it
        Site("cib-replace-rejected", "lib/cib/cib_ops.c", "cib_process_replace", 385,
             "Replacement %d.%d.%d from %s not applied to %d.%d.%d:"
             " current %s is greater than the replacement",
             ("admin_epoch", "epoch", "num_updates", "peer", "cur_admin_epoch", "cur_epoch",
              "cur_num_updates", "reason")),
        Site("cib-replaced", "lib/cib/cib_ops.c", "cib_process_replace", 391,
             "Replaced %d.%d.%d with %d.%d.%d from %s",
             ("old_admin_epoch", "old_epoch", "old_num_updates", "admin_epoch", "epoch",
              "num_updates", "peer")),
        # the CIB manager: a request it sends to every node (or one), one it processed (with
        # the version its CIB reached), the lines of the patchset of a change it made, and its
        # answer to a request for digests
        Site("cib-forwarded", "daemons/based/based_callbacks.c", "forward_request", 952,
             "Forwarding %s operation for section %s to %s (origin=%s/%s/%s)",
             ("op", "section", "host", "origin", "client", "call")),
        Site("cib-completed", "daemons/based/based_callbacks.c", "cib_process_request", 1211,
             "Completed %s operation for section %s: %s (rc=%d, origin=%s/%s/%s,"
             " version=%s.%s.%s)",
             ("op", "section", "result", "rc", "origin", "client", "call", "admin_epoch",
              "epoch", "num_updates")),
        Site("cib-patchset", "lib/cib/cib_utils.c", "cib_perform_op", 535, "", raw=True),
        Site("cib-digest", "daemons/based/based_messages.c", "cib_process_ping", 174,
             "Reporting our current digest to %s: %s for %s.%s.%s",
             ("host", "digest", "admin_epoch", "epoch", "num_updates")),
        # as the primary, that an answer to its last request has another digest (the peer's
        # version is "_" in a part that the answer lacks)
        Site("cib-differs", "daemons/based/based_callbacks.c", "process_ping_reply", 486,
             "Local CIB %s.%s.%s.%s differs from %s: %s.%s.%s.%s %p",
             ("admin_epoch", "epoch", "num_updates", "digest", "peer", "peer_admin_epoch",
              "peer_epoch", "peer_num_updates", "peer_digest", "address")),
        # its controller lost an election: it is no longer the primary
        Site("cib-demoted", "daemons/based/based_messages.c", "cib_process_readwrite", 104,
             "We are now in R/O mode"),
        # its writes of its CIB to disk, by a child process: one written (the file is put in
        # place after this line), and one that failed, after which it writes no more; and at its
        # start, a CIB on disk that it cannot use (or none)
        Site("cib-wrote", "lib/cib/cib_file.c", "cib_file_write_with_digest", 1006,
             "Wrote version %s.%s.0 of the CIB to disk (digest: %s)",
             ("admin_epoch", "epoch", "digest")),
        Site("cib-write-failed", "daemons/based/based_io.c", "cib_diskwrite_complete", 390,
             "%s: process %d exited %d", ("error", "pid", "status")),
        Site("cib-write-failed", "daemons/based/based_io.c", "cib_diskwrite_complete", 393,
             "%s: process %d terminated with signal %d (%s)%s",
             ("error", "pid", "signal", "text", "core")),
        Site("cib-write-failed", "daemons/based/based_io.c", "write_cib_contents", 426,
             "Disabling disk writes after fork failure: %s", ("error",)),
        Site("cib-disk-unusable", "daemons/based/based_io.c", "readCibXmlFile", 219,
             "Primary configuration corrupt or unusable, trying backups in %s", ("dir",)),
        Site("dc-set", "daemons/controld/controld_utils.c", "update_dc", 739, "Set DC to %s (%s)",
             ("dc", "version")),
        Site("dc-unset", "daemons/controld/controld_utils.c", "update_dc", 745,
             "Unset DC (was %s)", ("was",)),
        # the controller going from one state to another, with the input that made it
        Site("fsa-transition", "daemons/controld/controld_fsa.c", "do_state_transition", 612,
             "State transition %s -> %s | input=%s cause=%s origin=%s",
             ("from", "to", "input", "cause", "origin")),
        # a node's answer to an offer of a join, with the version its CIB manager gave it before
        # (the DC's lines name the answer by `ref`, which the answer's line lacks, but which has
        # the second it was made in)
        Site("join-answered", "daemons/controld/controld_join_client.c", "join_query_callback", 173,
             "Respond to join offer join-%s from %s", ("join", "dc")),
        # the DC's join (at debug, but for a finalization that syncs from another node): an
        # offer it accepted, in three forms (the first of the round, better than the best so
        # far, another), and its finalization, which syncs from its own CIB or another node's; and
        # the version of the best offer, after a better one and after the finalization
        Site("join-round", join_dc, "start_join_round", 159, "Starting new join round join-%d",
             ("join",)),
        Site("join-accepted", join_dc, "do_dc_join_filter_offer", 498,
             "Accepting join-%d request from %s (with first CIB generation) | ref=%s",
             ("join", "node", "ref")),
        Site("join-accepted", join_dc, "do_dc_join_filter_offer", 521,
             "Accepting join-%d request from %s (with better CIB generation than current best"
             " from %s) | ref=%s", ("join", "node", "best", "ref")),
        Site("join-accepted", join_dc, "do_dc_join_filter_offer", 533,
             "Accepting join-%d request from %s | ref=%s", ("join", "node", "ref")),
        Site("join-finalized", join_dc, "do_dc_join_finalize", 615,
             "Finalizing join-%d for %d node%s (sync'ing from local CIB)",
             ("join", "count", "plural")),
        Site("join-finalized", join_dc, "do_dc_join_finalize", 623,
             "Finalizing join-%d for %d node%s (sync'ing CIB from %s)",
             ("join", "count", "plural", "host")),
        Site("sync-failed", join_dc, "finalize_sync_callback", 653,
             "Could not sync CIB from %s in join-%d: %s", ("host", "join", "error")),
        Site("join-generation", join_dc, "do_dc_join_filter_offer", 525, "New max generation",
             xml=True),
        Site("join-generation", join_dc, "do_dc_join_finalize", 618, "Requested CIB version",
             xml=True),
        Site("join-generation", join_dc, "do_dc_join_finalize", 626, "Requested CIB version",
             xml=True),
        # the process
        Site("dir-changed", "lib/common/logging.c", "crm_log_init", 1002,
             "Changed active directory to %s", ("dir",)),
        Site("start", attrd, "main", 138, "Starting Pacemaker node attribute manager%s",
             ("suffix",)),
        Site("shutdown", attrd, "main", 196, "Shutting down attribute manager"),
        Site("exit", "lib/common/results.c", "crm_exit", 947, "Exiting %s | with status %d (%s: %s)",
             ("name", "status", "text", "desc")),
    ]


def _design_sites() -> list[Site]:
    """The calls that testbed/design_controld.py and testbed/reduce_controld.py read, or one of them."""
    election = "lib/cluster/election.c"
    fsa = "daemons/controld/controld_fsa.c"
    fsa_queue = "daemons/controld/controld_messages.c"
    timers = "daemons/controld/controld_timers.c"
    dc_election = "daemons/controld/controld_election.c"
    dc_peers = "daemons/controld/controld_callbacks.c"
    fencing = "daemons/controld/controld_fencing.c"
    join_dc = "daemons/controld/controld_join_dc.c"
    te_actions = "daemons/controld/controld_te_actions.c"
    te_events = "daemons/controld/controld_te_events.c"
    te_utils = "daemons/controld/controld_te_utils.c"
    execd = "daemons/controld/controld_execd.c"
    cib = ("admin_epoch", "epoch", "num_updates", "func", "line")
    event = ("graph", "action", "key", "node")
    return [
        # the end of the connection to the CIB manager, from which on the controller minds no node
        Site("cib-lost", "daemons/controld/controld_cib.c", "handle_cib_disconnect", 40,
             "Lost connection to the CIB manager, shutting down"),
        # an election: a vote that a recent loss outweighs, and a win by the number of the answers
        Site("vote-damped", election, "election_count_vote", 700,
             "Ignoring %s round %d (owner node ID %s) pass vs %s because we lost less than %ds ago at %s",
             ("name", "round", "owner", "peer", "seconds", "time")),
        Site("vote-won", election, "election_check", 390, "%s won by local node", ("name",)),
        # the processor time that a daemon compares: read anew, and its own against a vote's
        Site("cpu-read", election, "get_uptime", 237, "Current CPU usage is: %lds, %ldus", ("sec", "usec")),
        Site("cpu-more", election, "compare_age", 256, "Win: %ld vs %ld (seconds)", ("sec", "peer_sec")),
        Site("cpu-less", election, "compare_age", 259, "Lose: %ld vs %ld (seconds)", ("sec", "peer_sec")),
        Site("cpu-more", election, "compare_age", 262, "Win: %ld.%06ld vs %ld.%06ld (usec)",
             ("sec", "usec", "peer_sec", "peer_usec")),
        Site("cpu-less", election, "compare_age", 266, "Lose: %ld.%06ld vs %ld.%06ld (usec)",
             ("sec", "usec", "peer_sec", "peer_usec")),
        # a message of another DC, which a controller that has or is one drops
        Site("dc-conflict", "daemons/controld/controld_utils.c", "update_dc", 715,
             "Not updating DC to %s (%s): we are also a DC", ("dc", "version")),
        Site("dc-conflict", "daemons/controld/controld_utils.c", "update_dc", 718,
             "New DC %s is not %s", ("dc", "known")),
        # the state machine of the controller: an input it takes from its queue, an action that
        # stops it, the end of a pass that leaves something to do, and an error, which puts off the
        # actions that are left
        Site("fsa-input", fsa, "s_crmd_fsa", 230, "Processing %s: [ state=%s cause=%s origin=%s ]",
             ("input", "state", "cause", "origin")),
        Site("fsa-stall", fsa_queue, "register_fsa_input_adv", 76,
             "Stalling the FSA pending further input: source=%s cause=%s data=%p queue=%d",
             ("source", "cause", "data", "queue")),
        Site("fsa-exit", fsa, "s_crmd_fsa", 282,
             "Exiting the FSA: queue=%d, fsa_actions=%#llx, stalled=%s", ("queue", "actions", "stalled"),
             {"stalled": ("true", "false")}),
        Site("fsa-reset", fsa_queue, "register_fsa_error_adv", 48, "Resetting the current action list"),
        # its timers: one that it starts, one that runs already or has no time set, and one that
        # runs out, with the phases of the join when that is the timer of the first
        Site("timer-started", timers, "controld_start_timer", 123,
             "Started %s (inject %s if pops after %ums, source=%d)", ("timer", "input", "ms", "source")),
        Site("timer-runs", timers, "controld_start_timer", 127,
             "%s already running (inject %s if pops after %ums, source=%d)",
             ("timer", "input", "ms", "source")),
        Site("timer-popped", timers, "crm_timer_popped", 177,
             "%s just popped in state %s! | input=%s time=%ums", ("timer", "state", "input", "ms")),
        Site("timer-popped", timers, "crm_timer_popped", 182, "%s just popped | input=%s time=%ums",
             ("timer", "input", "ms")),
        Site("timer-phases", timers, "crm_timer_popped", 197, "Welcomed: %d, Integrated: %d",
             ("welcomed", "integrated")),
        # its start, its giving up, its votes, its role as the DC, and what has it raise inputs: a
        # message of another DC, the loss of its DC (from its process group, or from the
        # membership), a client's change of the CIB, and a message of its DC
        Site("controller-started", "daemons/controld/controld_control.c", "do_started", 499,
             "Pacemaker controller successfully started and accepting connections"),
        Site("recovers", "daemons/controld/controld_control.c", "do_recover", 515,
             "Fast-tracking shutdown in response to errors"),
        Site("not-voting", dc_election, "do_election_vote", 94, "Not voting in election, we're in state %s",
             ("state",)),
        Site("not-electing", dc_election, "do_election_check", 135,
             "Ignoring election check because we are not in an election"),
        Site("dc-takeover", dc_election, "do_dc_takeover", 220, "Taking over DC status for this partition"),
        Site("dc-release", dc_election, "do_dc_release", 264, "Releasing the role of DC"),
        Site("dc-released", dc_election, "do_dc_release", 269, "DC role released"),
        Site("other-dc", dc_peers, "crmd_ha_msg_filter", 49, "Another DC detected: %s (op=%s)",
             ("peer", "op")),
        Site("controller-node", dc_peers, "peer_update_callback", 154, "%s node %s is now %s (was %s)",
             ("type", "node", "state", "was"), {"type": ("Cluster", "Remote")}),
        Site("controller-peer", dc_peers, "peer_update_callback", 183,
             "Node %s is %s a peer | DC=%s old=%#07x new=%#07x", ("node", "change", "dc", "old", "new"),
             {"change": ("now", "no longer")}),
        Site("dc-died", dc_peers, "peer_update_callback", 226, "Our peer on the DC (%s) is dead", ("dc",)),
        Site("dc-left", "daemons/controld/controld_membership.c", "reap_dead_nodes", 43,
             "Our DC node (%s) left the cluster", ("dc",)),
        Site("cib-changed", "daemons/controld/controld_cib.c", "do_cib_updated", 55,
             "Received CIB diff notification: DC=%s", ("is_dc",)),
        Site("cib-edited", "daemons/controld/controld_cib.c", "do_cib_updated", 88,
             "Populating nodes and starting an election after %s event triggered by %s",
             ("event", "client")),
        Site("offer-raised", fsa_queue, "handle_request", 1145, "Raising I_JOIN_OFFER: join-%s", ("join",)),
        Site("verdict-raised", fsa_queue, "handle_request", 1150, "Raising I_JOIN_RESULT: join-%s", ("join",)),
        Site("dc-queried", "daemons/controld/controld_join_client.c", "do_cl_join_query", 57,
             "Querying for a DC"),
        Site("announces", "daemons/controld/controld_join_client.c", "do_cl_join_announce", 85,
             "Announcing availability"),
        # the DC records itself in the CIB as a join ends
        Site("dc-recorded", join_dc, "do_dc_join_final", 1029,
             "Ensuring DC, quorum and node attributes are up-to-date"),
        # whether the DC's transition has an action that takes a node down: asked as the DC loses the node
        # or sees it appear, as its status is deleted from the CIB, and for a request of an inactive node
        # (then with the node's name in place of its ID)
        Site("down-expected", "daemons/controld/controld_te_events.c", "match_down_event", 413,
             "Shutdown action %d (%s) found for node %s", ("action", "key", "node")),
        Site("down-unexpected", "daemons/controld/controld_te_events.c", "match_down_event", 417,
             "No reason to expect node %s to be down", ("node",)),
        # a node was fenced
        Site("fenced", fencing, "handle_fence_notification", 571,
             "Peer %s was%s terminated (%s) by %s on behalf of %s@%s: %s%s%s%s | event=%s",
             ("target", "not", "action", "executioner", "client", "origin", "result", "open", "reason",
              "close", "event"), {"not": ("", " not")}),
        # what the DC asks of the fencer, and what it makes of the answers
        Site("fence-requested", fencing, "controld_execute_fence_action", 986,
             "Requesting fencing (%s) targeting node %s | action=%s timeout=%i%s%s",
             ("type", "node", "action", "timeout", "delayed", "delay"), {"delayed": (" priority_delay=", "")}),
        Site("fence-told", fencing, "tengine_stonith_callback", 803,
             "Result of fence operation %d: %d (%s) | key=%s", ("call", "rc", "reason", "key")),
        Site("fence-outdated", fencing, "tengine_stonith_callback", 816,
             "Ignoring fence operation %d result: Not from current transition | "
             "complete=%s action=%d uuid=%s (vs %s) transition=%d (vs %d)",
             ("call", "complete", "action", "uuid", "ours", "graph", "current")),
        Site("fence-succeeded", fencing, "tengine_stonith_callback", 849,
             "Fence operation %d for %s succeeded", ("call", "node")),
        Site("fence-failed", fencing, "tengine_stonith_callback", 907,
             "Fence operation %d for %s failed: %s (aborting transition and giving up for now)",
             ("call", "node", "reason")),
        Site("fence-retried", fencing, "tengine_stonith_callback", 912,
             "Fence operation %d for %s failed: %s (aborting transition)", ("call", "node", "reason")),
        Site("fence-limit", fencing, "too_many_st_failures", 130,
             "Too many failures (%d) to fence %s, giving up", ("count", "node")),
        # what follows its transition
        Site("te-ended", te_actions, "notify_crmd", 753, "Transition %d status: %s - %s", ("graph", "next", "why"),
             {"next": ("stop", "done", "restart", "shutdown")}),
        # what a controller makes of the news, and what it remembers in case it becomes the DC
        Site("fenced-self", fencing, "handle_fence_notification", 549,
             "We were allegedly just fenced by %s for %s!", ("executioner", "origin")),
        Site("fenced-external", fencing, "handle_fence_notification", 611,
             "External fencing operation from %s fenced %s", ("client", "node")),
        Site("fenced-dc", fencing, "handle_fence_notification", 623, "Fencing target %s was our DC", ("node",)),
        Site("fenced-maybe-dc", fencing, "handle_fence_notification", 625,
             "Fencing target %s may have been our DC", ("node",)),
        Site("fenced-purged", fencing, "purge_stonith_cleanup", 356,
             "Purging %s from stonith cleanup list", ("node",)),
        Site("fenced-cleanup", fencing, "execute_stonith_cleanup", 379,
             "Marking %s, target of a previous stonith action, as clean", ("node",)),
        # the two changes of the CIB for a node that was fenced (the second for other nodes too)
        Site("fenced-recorded", fencing, "update_node_state_after_fencing", 267,
             "Updating node state for %s after fencing (call %d)", ("node", "call")),
        Site("state-deleted", "daemons/controld/controld_cib.c", "controld_delete_node_state", 382,
             "Deleting %s (via CIB call %d) | xpath=%s", ("what", "call", "xpath")),
        # the join as the DC sees it: its offers, and whom it makes none
        Site("offer-inactive", join_dc, "join_make_offer", 209,
             "Not making join-%d offer to inactive node %s", ("join", "node")),
        Site("offer-membership", join_dc, "join_make_offer", 235,
             "Making join-%d offers based on membership event %llu", ("join", "seq")),
        Site("offer-known", join_dc, "join_make_offer", 240,
             "Not making join-%d offer to already known node %s (%s)", ("join", "node", "phase")),
        Site("offer-made", join_dc, "join_make_offer", 253,
             "Sending join-%d offer to %s", ("join", "node")),
        Site("offers-all", join_dc, "do_dc_join_offer_all", 283,
             "Waiting on join-%d requests from %d outstanding node%s", ("join", "count", "plural")),
        Site("offers-appeared", join_dc, "do_dc_join_offer_one", 302,
             "Making join-%d offers to any unconfirmed nodes because an unknown node joined", ("join",)),
        Site("offers-one", join_dc, "do_dc_join_offer_one", 346,
             "Waiting on join-%d requests from %d outstanding node%s", ("join", "count", "plural")),
        # the requests that it does not accept, and how many it accepted
        Site("request-ignored", join_dc, "do_dc_join_filter_offer", 416,
             "Ignoring join-%d request from %s because we are on join-%d", ("join", "node", "current")),
        Site("request-rejected", join_dc, "do_dc_join_filter_offer", 451,
             "Rejecting join-%d request from node %s because we failed to sync its CIB in join-%d | ref=%s",
             ("join", "node", "failed", "ref")),
        Site("request-inactive", join_dc, "do_dc_join_filter_offer", 464,
             "Rejecting join-%d request from inactive node %s | ref=%s", ("join", "node", "ref")),
        Site("request-inactive", join_dc, "do_dc_join_filter_offer", 467,
             "Rejecting join-%d request from inactive node %s | ref=%s", ("join", "node", "ref")),
        Site("request-rejected", join_dc, "do_dc_join_filter_offer", 473,
             "Rejecting invalid join-%d request from node %s missing CIB generation | ref=%s",
             ("join", "node", "ref")),
        Site("request-rejected", join_dc, "do_dc_join_filter_offer", 480,
             "Rejecting join-%d request from node %s because feature set %s is incompatible with ours "
             "(%s) | ref=%s", ("join", "node", "theirs", "ours", "ref")),
        Site("request-rejected", join_dc, "do_dc_join_filter_offer", 491,
             "Rejecting join-%d request from %s (with first CIB generation) due to unknown schema "
             "version %s | ref=%s", ("join", "node", "schema", "ref")),
        Site("request-rejected", join_dc, "do_dc_join_filter_offer", 513,
             "Rejecting join-%d request from %s (with better CIB generation than current best from %s) "
             "due to unknown schema version %s | ref=%s", ("join", "node", "best", "schema", "ref")),
        Site("accepted-count", join_dc, "do_dc_join_filter_offer", 554,
             "%d node%s currently integrated in join-%d", ("count", "plural", "join")),
        # its check of how far the join is
        Site("check-membership", join_dc, "check_join_state", 956,
             "join-%d: Membership changed from %llu to %llu | highest=%llu state=%s for=%s",
             ("join", "old", "seq", "highest", "state", "by")),
        Site("check-over", join_dc, "check_join_state", 970,
             "join-%d: Integration of %d peer%s complete | state=%s for=%s",
             ("join", "count", "plural", "state", "by")),
        Site("check-no-cib", join_dc, "check_join_state", 980,
             "join-%d: Delaying finalization until we have CIB | state=%s for=%s", ("join", "state", "by")),
        Site("check-welcomed", join_dc, "check_join_state", 988,
             "join-%d: Still waiting on %d welcomed node%s | state=%s for=%s",
             ("join", "count", "plural", "state", "by")),
        Site("check-integrated", join_dc, "check_join_state", 997,
             "join-%d: Still waiting on %d integrated node%s | state=%s for=%s",
             ("join", "count", "plural", "state", "by")),
        Site("check-finalized", join_dc, "check_join_state", 1006,
             "join-%d: Still waiting on %d finalized node%s | state=%s for=%s",
             ("join", "count", "plural", "state", "by")),
        Site("check-complete", join_dc, "check_join_state", 1013,
             "join-%d: Complete | state=%s for=%s", ("join", "state", "by")),
        Site("join-phase", join_dc, "crmd_join_phase_log", 1055,
             "join-%d: %s=%s", ("join", "node", "phase")),
        # what it counts as it goes on to the second phase, and from the join to the scheduler
        Site("some-silent", fsa, "do_state_transition", 682,
             "%d cluster node%s failed to respond to join offer", ("count", "plural")),
        Site("all-answered", fsa, "do_state_transition", 687,
             "All cluster nodes (%d) responded to join offer", ("count",)),
        Site("count-unconfirmed", fsa, "check_join_counts", 545,
             "%d cluster node%s failed to confirm join", ("count", "plural")),
        Site("count-all", fsa, "check_join_counts", 555,
             "Sole active cluster node is fully joined"),
        Site("count-all", fsa, "check_join_counts", 557,
             "All %d active cluster nodes are fully joined", ("count",)),
        Site("count-more", fsa, "check_join_counts", 561,
             "New election needed because more nodes confirmed join than are in membership (%d > %u)",
             ("count", "active")),
        Site("count-membership", fsa, "check_join_counts", 566,
             "New join needed because membership changed (%llu -> %llu)", ("old", "seq")),
        Site("count-fewer", fsa, "check_join_counts", 571,
             "Only %d of %u active cluster nodes fully joined (%d did not respond to offer)",
             ("count", "active", "silent")),
        # the end of the join: what it waits for, the end of a synchronization, and the verdicts
        Site("finalize-unanswered", join_dc, "do_dc_join_finalize", 583,
             "Waiting on join-%d requests from %d outstanding node%s before finalizing join",
             ("join", "count", "plural")),
        Site("finalize-nobody", join_dc, "do_dc_join_finalize", 591,
             "Finalization not needed for join-%d at the current time", ("join",)),
        Site("finalize-delayed", join_dc, "do_dc_join_finalize", 605,
             "Delaying join-%d finalization while transition in progress", ("join",)),
        Site("sync-no-dc", join_dc, "finalize_sync_callback", 666,
             "Sync'ed CIB for join-%d but no longer DC", ("join",)),
        Site("sync-late", join_dc, "finalize_sync_callback", 669,
             "Sync'ed CIB for join-%d but no longer in S_FINALIZE_JOIN (%s)", ("join", "state")),
        Site("sync-notifies", join_dc, "finalize_sync_callback", 684,
             "Notifying %d node%s of join-%d results", ("count", "plural", "join")),
        Site("verdict-sent", join_dc, "finalize_join_for", 909,
             "%sing join-%d request from %s", ("verdict", "join", "node"), {"verdict": ("Acknowledg", "Nack")}),
        # the confirmations
        Site("confirm-ignored", join_dc, "do_dc_join_ack", 747,
             "Ignoring '%s' message from %s while waiting for '%s'", ("op", "node", "due")),
        Site("confirm-early", join_dc, "do_dc_join_ack", 760,
             "Ignoring out-of-sequence join-%d confirmation from %s (currently %s not %s)",
             ("join", "node", "phase", "due")),
        Site("confirm-other-round", join_dc, "do_dc_join_ack", 768,
             "Rejecting join-%d confirmation from %s because currently on join-%d", ("join", "node", "current")),
        Site("confirm-taken", join_dc, "do_dc_join_ack", 810,
             "Updating local node history for join-%d from query result", ("join",)),
        Site("confirm-taken", join_dc, "do_dc_join_ack", 816,
             "Updating local node history from join-%d confirmation because query failed", ("join",)),
        Site("confirm-taken", join_dc, "do_dc_join_ack", 822,
             "Updating node history for %s from join-%d confirmation", ("node", "join")),
        Site("confirm-recorded", join_dc, "join_node_state_commit_callback", 708,
             "join-%d node history update (via CIB call %d) for node %s complete", ("join", "call", "node")),
        # the join as the node sees it that joins
        Site("offer-discarded", "daemons/controld/controld_join_client.c", "do_cl_join_offer_respond", 128,
             "Discarding cluster join offer from node %s (expected %s)", ("dc", "known")),
        Site("offer-forgotten", "daemons/controld/controld_join_client.c", "join_query_callback", 165,
             "Membership is in flux, not continuing join-%s", ("join",)),
        Site("verdict-rejects", "daemons/controld/controld_join_client.c", "do_cl_join_finalize_respond", 280,
             "Shutting down because cluster join with leader %s failed | join-%d NACK'd", ("dc", "join")),
        Site("verdict-own", "daemons/controld/controld_join_client.c", "do_cl_join_finalize_respond", 290,
             "Discarding our own welcome - we're no longer the DC"),
        Site("verdict-discarded", "daemons/controld/controld_join_client.c", "do_cl_join_finalize_respond", 295,
             "Discarding %s from node %s (expected from %s)", ("op", "dc", "known")),
        Site("verdict-confirmed", "daemons/controld/controld_join_client.c", "do_cl_join_finalize_respond", 319,
             "Confirming join-%d: sending local operation history to %s", ("join", "dc")),
        # the membership and the quorum, and the transitions of the DC
        Site("membership-changed", "daemons/controld/controld_membership.c", "post_cache_update", 65,
             "Updated cache after membership event %d.", ("seq",)),
        Site("quorum-written", "daemons/controld/controld_membership.c", "crm_update_quorum", 433,
             "Updating quorum status to %s", ("quorum",)),
        Site("te-inactive", "daemons/controld/controld_transition.c", "do_te_control", 49,
             "Transitioner is now inactive"),
        Site("te-active", "daemons/controld/controld_transition.c", "do_te_control", 86,
             "Transitioner is now active"),
        Site("te-cancels", "daemons/controld/controld_transition.c", "do_te_invoke", 110,
             "Cancelling the transition: %sactive", ("in",), {"in": ("in", "")}),
        Site("te-runs", "daemons/controld/controld_transition.c", "do_te_invoke", 171,
             "Processing graph %d (ref=%s) derived from %s", ("graph", "ref", "file")),
        Site("te-complete", "daemons/controld/controld_te_utils.c", "te_graph_trigger", 88,
             "Transition %d is now complete", ("graph",)),
        # what the DC orders in a transition, and what it makes of the results
        Site("te-named", "daemons/controld/controld_transition.c", "do_te_control", 67,
             "Registering TE UUID: %s", ("uuid",)),
        Site("te-redundant", "daemons/controld/controld_transition.c", "do_te_invoke", 148,
             "Transition is redundant: %s expected but %s received", ("expected", "received")),
        Site("action-ordered", te_actions, "execute_rsc_action", 404,
             "Initiating %s operation %s%s on %s%s | action %d",
             ("task", "key", "locally", "node", "no_wait", "action"),
             {"locally": (" locally", ""), "no_wait": (" without waiting", "")}),
        Site("pseudo-done", te_actions, "execute_pseudo_action", 74,
             "Pseudo-action %d (%s) fired and confirmed", ("action", "key")),
        Site("te-abort-suppressed", te_utils, "abort_transition_graph", 363,
             "Abort %s suppressed: state=%s (%scomplete)", ("text", "state", "in"), {"in": ("in", "")}),
        Site("te-aborted", te_utils, "abort_transition_graph", 403,
             "Transition %d aborted: %s | source=%s:%d complete=%s",
             ("graph", "text", "func", "line", "complete")),
        Site("te-aborted", te_utils, "abort_transition_graph", 413,
             "Transition %d aborted by %s.%s: %s | cib=%d.%d.%d source=%s:%d path=%s complete=%s",
             ("graph", "element", "id", "text", *cib, "path", "complete")),
        Site("te-aborted", te_utils, "abort_transition_graph", 442,
             "Transition %d aborted by deletion of %s: %s | cib=%d.%d.%d source=%s:%d path=%s complete=%s",
             ("graph", "id", "text", *cib, "path", "complete")),
        Site("te-aborted", te_utils, "abort_transition_graph", 450,
             "Transition %d aborted by %s doing %s %s=%s: %s | cib=%d.%d.%d source=%s:%d path=%s complete=%s",
             ("graph", "id", "op", "name", "value", "text", *cib, "path", "complete")),
        Site("te-aborted", te_utils, "abort_transition_graph", 463,
             "Transition %d aborted by operation %s '%s' on %s: %s | magic=%s cib=%d.%d.%d source=%s:%d complete=%s",
             ("graph", "key", "op", "node", "text", "magic", *cib, "complete")),
        Site("te-aborted", te_utils, "abort_transition_graph", 476,
             "Transition %d aborted by %s '%s' on %s: %s | cib=%d.%d.%d source=%s:%d complete=%s",
             ("graph", "element", "op", "node", "text", *cib, "complete")),
        Site("te-aborted", te_utils, "abort_transition_graph", 486,
             "Transition %d aborted by %s.%s '%s': %s | cib=%d.%d.%d source=%s:%d path=%s complete=%s",
             ("graph", "element", "id", "op", "text", *cib, "path", "complete")),
        Site("event-invalid", te_events, "process_graph_event", 574,
             "Transition %d action %d (%s on %s): %s", (*event, "status")),
        Site("event-other", te_events, "process_graph_event", 580,
             "Transition %d action %d (%s on %s): expected '%s' but got '%s' | "
             "target-rc=%d rc=%d call-id=%d event='%s'",
             (*event, "expected", "got", "target_rc", "rc", "call", "why")),
        Site("event-other", te_events, "process_graph_event", 588,
             "Transition %d action %d (%s on %s): %s | rc=%d target-rc=%d call-id=%d",
             (*event, "why", "rc", "target_rc", "call")),
        Site("event-confirmed", te_events, "process_graph_event", 594,
             "Transition %d action %d (%s on %s) confirmed: %s | rc=%d call-id=%d", (*event, "got", "rc", "call")),
        Site("event-confirmed", te_events, "process_graph_event", 602,
             "Transition %d action %d (%s on %s): expected '%s' but got '%s' | target-rc=%d rc=%d call-id=%d",
             (*event, "expected", "got", "target_rc", "rc", "call")),
        Site("time-up", "daemons/controld/controld_te_callbacks.c", "action_timer_callback", 690,
             "Node %s did not send %s result (via %s) within %dms (action timeout plus cluster-delay)",
             ("node", "task", "via", "ms")),
        Site("action-offline", te_events, "fail_incompletable_actions", 140,
             "Action %d (%s) was pending on %s (offline)", ("action", "key", "id")),
        Site("action-unordered", te_events, "fail_incompletable_actions", 146,
             "Action %d (%s) is scheduled for %s (offline)", ("action", "key", "id")),
        # what a node does with an order
        Site("agent-asked", execd, "do_lrm_invoke", 1590, "Retrieving metadata for %s (%s%s%s:%s) asynchronously",
             ("rsc", "standard", "colon", "provider", "type"), {"colon": (":", "")}),
        Site("op-requested", execd, "do_lrm_rsc_op", 1987,
             "Requesting local execution of %s operation for %s on %s | transition_key=%s op_key=%s_%s_%u",
             ("task", "rsc", "node", "name", "key_rsc", "key_task", "interval")),
        Site("op-refused", execd, "do_lrm_rsc_op", 1995,
             "Discarding attempt to perform action %s on %s in state %s (shutdown=%s)",
             ("task", "rsc", "state", "shutdown")),
        Site("op-pending", "daemons/controld/controld_cib.c", "controld_record_pending_op", 757,
             "Recording pending %s-interval %s for %s on %s in the CIB", ("interval", "task", "rsc", "node")),
        Site("op-result", execd, "log_executor_event", 2209, "%s", ("text",)),
        # what a node does as a client, or the DC, has the history of a resource erased, or of all that it
        # has: what it drops from its executor, whom it tells and the mark that it sets
        Site("erase-all", execd, "force_reprobe", 1043, "Clearing resource history on node %s", ("node",)),
        Site("erase-executor", execd, "delete_resource", 971, "Removing resource %s from executor for %s%s%s",
             ("rsc", "sys", "as", "user"), {"as": (" as ", ""), "user": ("", "root", "hacluster")}),
        Site("erase-pending", execd, "delete_resource", 981,
             "Deletion of resource '%s' from executor is pending", ("rsc",)),
        Site("erase-answered", execd, "notify_deleted", 669, "Notifying %s on %s that %s was%s deleted",
             ("sys", "host", "rsc", "not"), {"not": ("", " not")}),
        Site("erase-marked", execd, "controld_trigger_delete_refresh", 653,
             "Triggering a refresh after %s cleaned %s", ("sys", "rsc")),
        # the end of an operation whose resource the executor does not have any more, and one that
        # the executor does not begin
        Site("result-unrecorded", execd, "process_lrm_event", 2332,
             "Not recording %s result in CIB because resource information was removed since it was initiated",
             ("key",)),
        Site("result-unrecordable", execd, "process_lrm_event", 2340, "Unable to record %s result in CIB: %s",
             ("key", "why")),
        Site("erase-complete", execd, "process_lrm_event", 2437, "Deletion of resource '%s' complete after %s",
             ("rsc", "key")),
        Site("op-unstarted", execd, "do_lrm_rsc_op", 2059,
             "Could not initiate %s action for resource %s locally: %s | rc=%d", ("task", "rsc", "why", "rc")),
        # a node that a client has removed, or that none known is
        Site("node-forgotten", "lib/cluster/membership.c", "pcmk__cluster_forget_cluster_node", 473,
             "Removed %u inactive node%s with %s from the membership cache", ("count", "plural", "criterion"),
             {"plural": ("s", "")}),
        Site("node-kept", "lib/cluster/membership.c", "pcmk__cluster_forget_cluster_node", 483,
             "No inactive cluster nodes%s%s to remove from the membership cache", ("with", "criterion"),
             {"with": (" with ", "")}),
        Site("quorum-changed", "lib/cluster/corosync.c", "quorum_notification_cb", 278,
             "Quorum acquired | membership=%lu members=%lu", ("seq", "members")),
        Site("quorum-changed", "lib/cluster/corosync.c", "quorum_notification_cb", 281,
             "Quorum lost | membership=%lu members=%lu", ("seq", "members")),
    ]
# pragma: no mutate end


SITES = _sites() + _design_sites()
# the kinds of lines that the reducer of the CIB managers has to pass over: they take the time of an observation from
# the lines before it too, so that a trace would change with what the check of the design reads
DESIGN_KINDS = frozenset(s.kind for s in _design_sites())
REASONS = _reasons()


class Line(NamedTuple):
    """A parsed log line: the call that logged it and its fields by name."""

    site: Site
    fields: dict[str, str]

    @property
    def kind(self) -> str:
        return self.site.kind


class LogFormatError(ValueError):
    """A line of a listed call whose message does not fit the call's format."""


def basename(path: str) -> str:
    return path.rsplit("/", 1)[-1]


@cache
def _index() -> dict[tuple[str, str, int], Site]:
    out: dict[tuple[str, str, int], Site] = {}
    for s in SITES:
        key = (s.func, basename(s.file), s.line)
        if key in out:
            raise ValueError(f"two sites at {key}")
        out[key] = s
    return out


def pattern(site: Site) -> re.Pattern[str]:
    """The regular expression made of a site's format string (see the module's docstring)."""
    return _pattern(site.fmt, site.fields, tuple(sorted(site.values.items())))


@cache
def _pattern(fmt: str, fields: tuple[str, ...], values: tuple[tuple[str, tuple[str, ...]], ...]) -> re.Pattern[str]:
    choices = dict(values)
    parts, names, at = [], iter(fields), 0
    for m in CONVERSION.finditer(fmt):
        parts.append(re.escape(fmt[at:m.start()]))
        at = m.end()
        if m[0] == "%%":
            parts.append("%")
            continue
        name = next(names, None)
        if name is None:
            raise ValueError(f"more conversions than fields in {fmt!r}")
        sub = ("|".join(re.escape(v) for v in choices[name]) if name in choices else FIELD[m[3]])
        parts.append(f"(?P<{name}>{sub})")
    if next(names, None) is not None:
        raise ValueError(f"more fields than conversions in {fmt!r}")
    parts.append(re.escape(fmt[at:]))
    return re.compile("".join(parts), re.DOTALL)


def names_call(ev: dict[str, Any]) -> bool:
    """Whether the log event `ev` names the call that logged it, as every line of a Pacemaker
    daemon does: a line that does not (a log format without `(func@file.c:line)`, or one
    testbed/trace.py could not take apart) cannot be looked up here, so a reader that
    skipped it would miss it without a sign."""
    return "msg" in ev and bool(ev.get("func")) and bool(ev.get("loc"))


def site_of(ev: dict[str, Any]) -> Site | None:
    """The listed call that logged the event `ev` (a log line of testbed/trace.py), if any."""
    file, _, line = str(ev.get("loc", "")).rpartition(":")
    if not file or not (line.isascii() and line.isdigit()):
        return None
    return _index().get((str(ev.get("func", "")), file, int(line)))


def parse(ev: dict[str, Any]) -> Line | None:
    """The kind and fields of the log line `ev`, or None when no listed call logged it.
    Raises LogFormatError when a listed call did, but the message does not fit its format."""
    site = site_of(ev)
    if site is None:
        return None
    msg = str(ev.get("msg", ""))
    if site.raw:
        return Line(site, {"text": msg})
    if site.xml:
        fields = _xml_line(site.fmt, msg)
        if fields is None:
            raise LogFormatError(f"not a line of an XML dump {site.fmt!r}: {msg!r}")
        return Line(site, fields)
    m = pattern(site).fullmatch(msg)
    if m is None:
        raise LogFormatError(f"{site.func}@{basename(site.file)}:{site.line}: {msg!r} does not "
                             f"fit {site.fmt!r}")
    return Line(site, m.groupdict())


def reason(text: str) -> Line | None:
    """The kind and fields of the reason `text` of a request's result (the field `reason` of a
    line `request`), or None when no call of REASONS makes it."""
    return next((Line(s, m.groupdict()) for s in REASONS if (m := pattern(s).fullmatch(text))), None)


def _xml_line(text: str, msg: str) -> dict[str, str] | None:
    """The element (name and attributes, with `element` for the name) on one line of an XML
    dump: a start tag, an empty element, or an end tag (element "")."""
    if not msg.startswith(text + " "):
        return None
    tag = msg[len(text):].strip()
    if tag.startswith("</") and tag.endswith(">"):
        return {"element": ""}
    if not tag.startswith("<") or not tag.endswith(">"):
        return None
    try:
        e = ET.fromstring(tag if tag.endswith("/>") else tag[:-1] + "/>")
    except ET.ParseError:
        return None
    return {**e.attrib, "element": e.tag}
