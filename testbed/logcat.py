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

MACROS = {"CRM_XS": "|", "PRIu32": "u", "CRM_CORE_DIR": "%s"}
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
    """The calls that only testbed/design_controld.py reads."""
    election = "lib/cluster/election.c"
    fsa = "daemons/controld/controld_fsa.c"
    fsa_queue = "daemons/controld/controld_messages.c"
    timers = "daemons/controld/controld_timers.c"
    dc_election = "daemons/controld/controld_election.c"
    dc_peers = "daemons/controld/controld_callbacks.c"
    join_dc = "daemons/controld/controld_join_dc.c"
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
        # the DC records itself in the CIB as a join ends
        Site("dc-recorded", join_dc, "do_dc_join_final", 1029,
             "Ensuring DC, quorum and node attributes are up-to-date"),
    ]
# pragma: no mutate end


SITES = _sites() + _design_sites()
# the kinds of lines that the reducers have to pass over: they take the time of an observation from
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
