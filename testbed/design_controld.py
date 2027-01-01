# SPDX-License-Identifier: GPL-2.0-or-later
"""Check runs of the test bed against the design properties of the controllers' election, join and
transitions, of what clients ask of them and of the fencing of nodes
(PcmkVerif/Model/Controld/Design.lean), straight from the logs: no model takes part.

    python3 -I testbed/design_controld.py RUN_DIR...

prints, as JSON, for every property how many times it was judged (`judged`), how many times the
log does not tell (`open`) and the violations; the exit status is 1 when there is one. Under
`happened` it lists the situations that are named at the end.

A property is judged per process of a controller, from the line in which it changes to its
directory. A *step* is what the controller logs from one input that it takes from its queue to the
next; votes are counted without an input, and so are in the step before. The checks see less than
the properties say:

    table       the state after each input of TABLE, and that the next input meets that state; that
                the actions of WATCHED are done in the step of an input that has them, and only
                there; open in a step that is stalled, or whose actions an error puts off
    entered     a node that enters the election or S_PENDING forgets its DC; it gives up when, and
                only when, it enters S_RECOVERY or the table says so; the timers of the join start
                as their state is entered and in no other step; no timer runs out in a state
                that stops it. Not that the CIB manager becomes a secondary
    role        whether the node is the DC, as it logs that with each change of the CIB, against its
                takeovers and releases
    raised      an input whose cause is logged (RAISED) has one, and each cause raises its input
                within LATE ms of a process that is not stalled (else open). For a message to the
                DC, which is not logged as it comes, only that the node is the DC; open when it was
                a short while before. That a DC which leaves the process group is noticed; not that
                one which leaves the membership is, that a node which is itself lost raises an
                error, or that a node which appears raises an input
    preferred   the result of a comparison with a vote, by the processor times that are logged for it
                or, when these are equal, by the names; open when the feature sets decide, which are
                not logged
    cpu-kept    when the processor time is read again; that a comparison uses the time read last;
                and that the time in a vote is the one that the sender had read last
    counted     which votes are taken up, lost by, and recorded, from the votes and results before,
                and from the state and the members; a lost vote, and no other message, is answered
                with a no-vote. A message that is superseded is not logged
    reaction    the input that the result raises, and that a node that lost forgets its DC, not
                that its CIB manager becomes a secondary; open for an input that a message which is
                not logged may have raised
    voting      a vote, or the input raised instead, in the step of each input that has the node vote
    won         the count of the answers that are missing, that a node wins with that count and not
                before, or as its timer runs out while that runs
    stopped     a stall ends the pass of the state machine, with something left to do. Not when
                the state machine begins anew

The phases of the join are not logged as they change, but the DC lists and counts them often. They
are followed from its offers, acceptances, rejections, verdicts and the confirmations, and those of a
node that left or was fenced are not certain until the next such line (design_controld_join.py checks these):

    phase       the phases that are listed and counted, and those that a verdict or a confirmation
                needs, against the phases followed. The two kinds of a rejection are one
    offered     that a round's offers go to all active members, those because a node appeared to all
                that have none, and those for a node that asked to it and the DC; which node asked is
                not logged. That only a new round has a new number, in all lines that name it
    judged      that a request is ignored for its round only, and rejected for a failed
                synchronization, or as the node is no active member, when and only when that is so.
                The feature set and the schema are not logged for a request that is accepted
    join-check  the line of each check, its counts and what it raises, and that the check is made
                after a request, offers to nodes that appeared, a finalization for nobody and a
                record of a node. Not that it is made as a node leaves
    join-count  the line of the check before the scheduler, its counts and what it raises
    finalizing  what the DC does to finalize, the count, and whether a transition runs
    waiting     that the state machine stops at an action that has a transition stop, and to
                finalize, when and only when a transition runs
    synced      what follows each end of a synchronization, and who is sent a verdict. One that
                succeeds shows only by what follows it; that a node whose CIB could not be had is
                barred is in `judged`
    dc-written  the DC writes itself at the end of a join and as the quorum changes, and no node does
                otherwise
    from-dc     whom a node takes for the DC, whose messages it drops, and that it then asks again
    offer-answered  that the last offer is answered, to the DC that is known, or dropped when none is
                known. One that a newer offer supersedes is not logged, and one whose
                answer takes long is open
    verdict     that a node answers a verdict, with its round, and what that raises; that the DC sent
                that verdict (open without its log). Not that a rejected controller stays down

The transitions are followed from the lines of the DC, and what a node does with an order from its own
(design_controld_orders.py checks these):

    ordered     that an action is ordered only while a transition runs, in a state that goes on with one,
                and once. Not that its inputs have ended, the priorities or the limits, which are not
                logged
    over        a transition is over only when every action that it ordered has ended or was given up,
                and one begins only when the one before is over. Not that it is over as soon as that;
                the line may come again for the last one
    aborted     the state in which an abort is done or suppressed, whether the transition ran, and its
                number. Not the priority, nor that the scheduler is asked
    answer-taken  the state in which a transition begins. Not that an answer is outdated, which is
                counted below
    order-taken a start follows the question to the agent; the state in which an action is refused or not.
                Not that a stop asks no agent, as the question does not name the action (so another
                action of the resource can be taken for the start that waits), nor whether the sender is
                the DC, which the statement leaves out too
    reported    what begins is recorded as pending, if `record-pending` is not turned off, as in no run of
                the test bed. Not how a result reaches the DC
    result-matched  a result that ends an action has the number of the transition that runs and of an action
                that it ordered and that has not ended, or was given up as its node was lost; the
                reason why another does not end one. Open for a refusal and for a result for another DC,
                whose line does not tell enough
    numbered    a process keeps its name, no other has it, and the numbers go up while it stays the DC
    time-up     an action whose time is up was ordered that long before and had not ended, and the next
                abort is for it. Not what is recorded. Only for actions on resources
    node-lost   an action that is given up as its node is lost was ordered or not, as the line says. Not
                that all of them are given up
    role-change a controller orders nothing, and runs no transition, between losing the role of the DC and
                getting a new one from the scheduler

What clients ask for is followed on the node that does it (design_controld_clients.py checks these). The log
does not have the requests themselves, so one that nothing is done for does not show:

    erase-taken a resource that is dropped from the executor is followed at once by the answer, or by the
                line that the erasure waits, which needs an operation under way; a resource that was not
                dropped is told to be deleted; with the first answer, all the requests that wait for the
                resource are answered. Open for an answer at once with an operation under way, whose
                end may be on its way, and for a wait that only a repeated operation, ordered at any
                time before, or one that an earlier process of the controller began, can explain. Not a
                request that the CIB manager refuses first, nor that the entry in the CIB is deleted, and
                when
    erased-result  a result is left out of the CIB only for a resource that this process had dropped at some
                time before (open in a later process of the node), and then its history is erased. Not that
                others are recorded, nor that the DC is told
    unregistered   an operation that the executor does not begin as it lacks the resource, which was dropped
                at some time before, raises I_FAIL. Open for other errors, and in a later process of the
                node that did not drop it
    erase-seen  the mark in the configuration is set after each answer, unless it was the DC that asked.
                Not what the DC makes of the erasure
    forget      a node that is forgotten by its name is not active. Open if it is named by its ID, or none
                is forgotten

What the controllers make of the fencing of a node (design_controld_fencing.py checks these):

    fence-answered  the DC asks, and takes an answer only for a node whose fencing its present transition asked
                for and while that runs; a success is recorded at once (open for a second one); an answer that
                is dropped is for another transition, or comes when none runs or to a controller that is not the
                DC. Not that the action ends
    fence-news  after the news of a success the DC records it, and minds a fencing that it did not ask for (open
                for one that the controller of another node asked for, whose name may be the same); another
                controller says that the target was its DC, or may have been, when and only when it had that one
                or none, and then records it if its own fencer did it. Not that it goes on or exits as its own
                node was fenced, but that it has no news of that as of another. Open for a node that the process did
                not see, which it may not know, and as an earlier process of the node may have asked
    fenced-written  the node's state is deleted after each such record, and neither comes without a cause.
                Not what the record says
    cleanup     a new DC records each node that it remembers and no other (open once a node was forgotten); a
                node that joined a DC forgets them
    fence-counted  the number of failures, where the DC gives up for it. Open once a node was forgotten
    fence-failed   the transition is aborted after each failure, and as it ends another is to follow, unless the
                DC gives up. Open if it gives up and another follows, which something else may have asked for.
                Not that the connection to the fencer is lost
    down-expected  as the controller of a node leaves, that is expected when and only when the present
                transition asked for its fencing. Not for a node that shuts down, nor for a deletion in the CIB,
                whose line gives no name

Situations, which violate no property and may lead to a problem:

    join-underway   a node confirms a join while an operation that is not repeated is under way, or an
                order waits for the agent
    begun-for-earlier-dc  a node begins what a node ordered that is not the DC which it joined last (one
                that is the DC again is not told apart)
    ended-by-another  a result ends another operation, or one on another resource, instance or node
    ended-after-loss  a result comes for an action that was given up as its node was lost
    ordered-in-election  an action is ordered in S_ELECTION
    numbered-again  a controller that is the DC again gets a transition with a number that it had before,
                or a lower one
    outdated-transition  the DC begins a transition that it has just found outdated
    erase-waits     an erasure waits for the end of an operation
    erased-underway a history is erased, and clients that asked are told, while an operation that is not
                repeated is under way
    registered-anew an operation is ordered on a resource whose erasure waits
    begun-unregistered  an operation begins on a resource that the executor does not have
    fenced-back a node is recorded as fenced that came back after the DC asked for its fencing or, if the DC did
                not, after it left at any time before
    listed-back a node is remembered as fenced that came back after it left at any time before
    fenced-unrecorded   news that a third node was fenced come while the DC is gone and not yet forgotten, so
                that this controller neither records nor remembers it
    fencing-given-up    a fencing failed for want of a device or too often, so that no other transition follows
    fencing-taken-for-own  the DC does not mind a fencing that the controller of another node asked for

What a process that ends had still to do is open. An error that is raised outside a step puts off
the actions of the step before too, so that one missing there is open and no violation.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import (  # noqa: E402
    design_controld_clients,
    design_controld_fencing,
    design_controld_join,
    design_controld_orders,
    logcat,
)
from testbed.design_cib import Report, run_checks  # noqa: E402

PROPERTIES = ("table", "entered", "role", "raised", "preferred", "cpu-kept", "counted", "reaction",
              "voting", "won", "stopped", *design_controld_join.PROPERTIES,
              *design_controld_orders.PROPERTIES, *design_controld_clients.PROPERTIES,
              *design_controld_fencing.PROPERTIES)
DAEMON = "pacemaker-controld"

STATES = ("S_IDLE", "S_ELECTION", "S_INTEGRATION", "S_FINALIZE_JOIN", "S_NOT_DC", "S_POLICY_ENGINE",
          "S_RECOVERY", "S_RELEASE_DC", "S_STARTING", "S_PENDING", "S_STOPPING", "S_TERMINATE",
          "S_TRANSITION_ENGINE", "S_HALT")
# `designTable` of the Lean module: input, states (without S_), the state after (= for the same) and
# the actions. A pair that is not here stays in its state and does nothing.
ROWS = """
I_NODE_JOIN: IDLE FINALIZE_JOIN POLICY_ENGINE TRANSITION_ENGINE > INTEGRATION offerOne
I_NODE_JOIN: INTEGRATION > = offerOne
I_NODE_JOIN: STARTING > RECOVERY
I_JOIN_OFFER: IDLE INTEGRATION FINALIZE_JOIN POLICY_ENGINE TRANSITION_ENGINE > = answerOffer
I_JOIN_OFFER: ELECTION > = vote
I_JOIN_OFFER: NOT_DC > PENDING dcTimerStop answerOffer
I_JOIN_OFFER: RECOVERY RELEASE_DC PENDING > = dcTimerStop answerOffer
I_JOIN_REQUEST: IDLE FINALIZE_JOIN POLICY_ENGINE TRANSITION_ENGINE > INTEGRATION offerOne
I_JOIN_REQUEST: INTEGRATION > = takeRequest
I_JOIN_RESULT: IDLE POLICY_ENGINE TRANSITION_ENGINE > INTEGRATION offerAll
I_JOIN_RESULT: INTEGRATION FINALIZE_JOIN > = answerVerdict takeConfirmation
I_JOIN_RESULT: NOT_DC > PENDING announce
I_JOIN_RESULT: STARTING > RECOVERY
I_JOIN_RESULT: PENDING > = answerVerdict
I_ELECTION: IDLE INTEGRATION FINALIZE_JOIN NOT_DC POLICY_ENGINE PENDING TRANSITION_ENGINE > ELECTION vote
I_ELECTION: ELECTION HALT > = vote
I_ELECTION_DC: IDLE NOT_DC POLICY_ENGINE TRANSITION_ENGINE > INTEGRATION vote
I_ELECTION_DC: ELECTION > INTEGRATION dcTimerStop takeOver offerAll
I_ELECTION_DC: INTEGRATION > = vote offerAll
I_ELECTION_DC: FINALIZE_JOIN > INTEGRATION vote offerAll
I_ELECTION_DC: RELEASE_DC > = vote
I_ELECTION_DC: STARTING > RECOVERY
I_DC_TIMEOUT: IDLE INTEGRATION FINALIZE_JOIN POLICY_ENGINE RELEASE_DC TRANSITION_ENGINE > RECOVERY
I_DC_TIMEOUT: ELECTION > = vote
I_DC_TIMEOUT: NOT_DC PENDING > ELECTION vote
I_DC_TIMEOUT: HALT > ELECTION
I_NOT_DC: IDLE INTEGRATION FINALIZE_JOIN POLICY_ENGINE TRANSITION_ENGINE > RECOVERY dcTimerStop release released
I_NOT_DC: ELECTION > = dcTimerStop voteLate
I_NOT_DC: RECOVERY RELEASE_DC > = dcTimerStop release released
I_NOT_DC: STARTING > RECOVERY
I_NOT_DC: PENDING > NOT_DC dcTimerStop
I_PENDING: IDLE ELECTION INTEGRATION FINALIZE_JOIN > PENDING dcTimerStop release dcTimerStart released
I_PENDING: POLICY_ENGINE TRANSITION_ENGINE > PENDING dcTimerStop release dcTimerStart released
I_PENDING: NOT_DC > PENDING dcTimerStop dcTimerStart
I_PENDING: RELEASE_DC PENDING > = dcTimerStop dcTimerStart
I_PENDING: STARTING > PENDING query dcTimerStart
I_RELEASE_DC: IDLE ELECTION INTEGRATION FINALIZE_JOIN > RELEASE_DC dcTimerStop release released
I_RELEASE_DC: POLICY_ENGINE TRANSITION_ENGINE > RELEASE_DC dcTimerStop release released
I_RELEASE_DC: RECOVERY RELEASE_DC > = dcTimerStop release released
I_RELEASE_DC: STARTING > RECOVERY
I_RELEASE_SUCCESS: IDLE INTEGRATION FINALIZE_JOIN POLICY_ENGINE STARTING TRANSITION_ENGINE > RECOVERY
I_RELEASE_SUCCESS: RELEASE_DC > PENDING
I_INTEGRATED: INTEGRATION > FINALIZE_JOIN finalize
I_INTEGRATED: STARTING PENDING > RECOVERY
I_FINALIZED: FINALIZE_JOIN > POLICY_ENGINE recordDc
I_FINALIZED: STARTING PENDING > RECOVERY
I_ERROR: IDLE INTEGRATION FINALIZE_JOIN > RECOVERY dcTimerStop recover release voteLate released
I_ERROR: POLICY_ENGINE TRANSITION_ENGINE HALT > RECOVERY dcTimerStop recover release voteLate released
I_ERROR: ELECTION > RECOVERY dcTimerStop recover release released
I_ERROR: NOT_DC RELEASE_DC STARTING PENDING > RECOVERY recover
I_ERROR: RECOVERY > = dcTimerStop release released
I_ERROR: STOPPING > TERMINATE
I_FAIL: IDLE NOT_DC > RECOVERY
I_FAIL: ELECTION HALT > RELEASE_DC
I_FAIL: INTEGRATION > = offerAll
I_FAIL: FINALIZE_JOIN POLICY_ENGINE > INTEGRATION offerAll
I_FAIL: RECOVERY > = dcTimerStop release released
I_FAIL: STARTING PENDING > STOPPING
I_FAIL: TRANSITION_ENGINE > POLICY_ENGINE
"""


def _table() -> dict[tuple[str, str], tuple[str, frozenset[str]]]:
    """(state, input) -> (state, actions)."""
    rows = [(i, states.split(), to.split()) for i, _, rest in
            (line.partition(":") for line in ROWS.strip().splitlines())
            for states, _, to in [rest.partition(">")]]
    out = {(s, i): (s, frozenset[str]()) for i, _, _ in rows for s in STATES}
    for i, states, (to, *actions) in rows:
        for s in states:
            out[f"S_{s}", i] = (f"S_{s if to == '=' else to}", frozenset(actions))
    return out


TABLE = _table()
# the kinds of lines that show an action, with the actions and the property that a missing or a
# misplaced one violates
WATCHED = {
    "vote-started": (("vote", "voteLate"), "voting"), "dc-takeover": (("takeOver",), "table"),
    "dc-release": (("release",), "table"), "dc-released": (("released",), "table"),
    "join-round": (("offerAll",), "table"), "dc-recorded": (("recordDc",), "table"),
    "dc-queried": (("query",), "table"), "recovers": (("recover",), "entered"),
}
JOIN_TIMERS = {"Integration Timer": "S_INTEGRATION", "Finalization Timer": "S_FINALIZE_JOIN"}
DC_TIMER = "Election Trigger"  # that of a node without a DC (dc-deadtime), whatever its name
NO_VOTERS = ("S_STARTING", "S_RECOVERY", "S_STOPPING", "S_TERMINATE")
# the inputs whose cause is logged, with the function that raises them
RAISED = {("I_DC_TIMEOUT", "crm_timer_popped"), ("I_ELECTION", "crm_timer_popped"),
          ("I_INTEGRATED", "crm_timer_popped"), ("I_ELECTION", "do_timer_control"),
          ("I_ELECTION", "peer_update_callback"), ("I_ELECTION", "reap_dead_nodes"),
          ("I_ELECTION", "crmd_ha_msg_filter"), ("I_ELECTION", "do_cib_updated"),
          ("I_ELECTION_DC", "election_win_cb"), ("I_ELECTION_DC", "finalize_sync_callback"),
          ("I_JOIN_OFFER", "route_message"), ("I_JOIN_RESULT", "route_message"),
          *design_controld_join.RAISED, *design_controld_clients.RAISED}
FOR_DC = {("I_NODE_JOIN", "route_message"), ("I_JOIN_REQUEST", "route_message"),
          ("I_NODE_JOIN", "peer_update_callback")}
INELIGIBLE = ("Not eligible", "We are not part of the cluster", "Peer is not part of our cluster")
COUNTER, VOTER = "do_election_count_vote", "do_election_vote"
# How long (ms) an input may take to be processed after its cause, a silence of the process counting
# for at most SILENCE (it may be stopped).
LATE, SILENCE = 5000, 1000
# How long (ms) before its line the time may have been read that the line depends on.
LAG = 50
STORM = DAMPEN = 2  # seconds

Cpu = tuple[int, ...]  # seconds, and microseconds where they are logged


class Expected(NamedTuple):
    """An input that something raised: which, by which function, for which property, when (ms that
    count) and where."""

    input: str
    origin: str
    prop: str
    since: int
    where: str


class Step:
    """What a controller does from one input to the next."""

    def __init__(self, state: str, input: str, origin: str, where: str) -> None:
        self.state, self.input, self.to, self.where = state, input, state, where
        self.origin = origin  # the function that raised the input
        row = TABLE.get((state, input))
        # the actions; None when the design properties do not say
        self.actions: set[str] | None = None if row is None else set(row[1])
        self.seen: set[str] = set()  # the kinds of lines of actions, and the timers started
        self.put_off = False  # whether actions may be left for later


class Vote(NamedTuple):
    """A vote that a controller sent: when (ms), the round and the processor time in it."""

    t: int
    round: str
    cpu: Cpu


def after(now: int, then: int, seconds: int) -> set[bool]:
    """Whether more than `seconds` whole seconds of the clock are between the times (ms) of two
    lines: both answers when it depends on how long before the lines the clock was read."""
    return {(now - a) // 1000 - (then - b) // 1000 > seconds for a in (0, LAG) for b in (0, LAG)}


def cpu(f: dict[str, str], prefix: str = "") -> Cpu:
    return tuple(int(f[prefix + k]) for k in ("sec", "usec") if prefix + k in f)


class Controller:
    """The controller of one node, over its processes."""

    def __init__(self, node: str, report: Report) -> None:
        self.node, self.report = node, report
        self.votes: list[Vote] = []  # over the processes
        self.compared: list[tuple[int, str, str, Cpu, str]] = []  # when, whose vote, round, time, where
        # the verdicts that it sent as the DC, and those that it met: when, to or from whom, the round,
        # whether it accepts (and where)
        self.verdicts: list[tuple[int, str, str, bool]] = []
        self.confirmed: list[tuple[int, str, str, bool, str]] = []
        self.named: list[design_controld_orders.Named] = []
        self.begun: list[design_controld_orders.Begun] = []
        self.processes = 0
        self.start(0)

    def start(self, t: int) -> None:
        self.now, self.awake = t, 0
        self.processes += 1
        self.state: str | None = None
        self.step: Step | None = None
        self.left: set[str] = set()  # kinds of lines of actions that were put off
        self.dc, self.started = False, False
        self.known: str | None = None  # the node it takes for the DC
        self.forget: tuple[str, str] | None = None  # the property and place of a line `dc-unset` due
        self.timers: set[str] = set()  # those that run
        self.expected: list[Expected] = []
        self.overdue: list[Expected] = []  # those that a stall holds up, already counted as open
        self.released: int | None = None  # when it stopped being the DC (ms that count)
        self.could: dict[str, int] = {}  # the inputs that a message could raise, and when it last could
        self.no_cib = False  # whether it lost its CIB manager
        self.stalled = False  # whether the pass of the state machine is to end
        self.held = False  # whether the last pass was stalled
        self.dying: str | None = None  # where the DC left the process group
        # the election
        self.standing = "start"  # start, waiting, lost or won
        self.running = False  # its timer
        self.round = ""
        self.voters: set[str] = set()
        self.active: dict[str, set[str]] = {"member": set(), "peer": set()}
        self.lost_at: int | None = None
        self.cpu: Cpu | None = None
        self.used_at: int | None = None  # when it used its processor time last
        self.read = False  # whether it just read it
        self.comparison: tuple[bool, dict[str, str]] | None = None  # for the vote being counted
        self.damped = False
        self.answer: tuple[str, str] | None = None  # the node a no-vote is due to, and where
        self.join = design_controld_join.Join(self)
        self.orders = design_controld_orders.Orders(self)
        self.clients = design_controld_clients.Clients(self)
        self.fencing = design_controld_fencing.Fencing(self)
        self.uncounted: str | None = None  # where it recorded an answer, before it counts them

    def judge(self, prop: str, ok: bool, where: str, what: str) -> None:
        self.report.judge(prop, ok, where, what)

    def end(self) -> None:
        """The process logs nothing more: what it had still to do is not known."""
        due = [e.prop for e in self.expected]
        due += [self.forget[0]] if self.forget is not None else []
        due += ["counted"] if self.answer is not None else []
        due += ["won"] if self.uncounted is not None else []
        due += ["raised"] if self.dying is not None else []
        if self.step is not None and self.step.actions is not None:
            due += [prop for kind, (actions, prop) in WATCHED.items()
                    if self.step.actions.intersection(actions) and kind not in self.step.seen]
        if self.step is not None:
            due += ["entered" for timer, state in JOIN_TIMERS.items()
                    if self.step.to == state != self.step.state and timer not in self.step.seen]
        for prop in due + self.join.end() + self.orders.end() + self.clients.end() + self.fencing.end():
            self.report.open[prop] += 1

    def tick(self, t: int) -> None:
        self.awake += min(max(t - self.now, 0), SILENCE)
        self.now = t

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        self.fencing.line(kind, f, where)
        if kind in design_controld_fencing.KINDS:
            return
        self.clients.line(kind, f, where)
        if kind in design_controld_clients.KINDS:
            return
        if kind in design_controld_orders.KINDS:
            self.orders.line(kind, f, where)
            return
        self.join.settles(kind, where)
        if (raises := self.reaction()) is not None:
            self.could[raises] = self.awake
        if kind.startswith("fsa-") or kind.startswith("vote-") and kind != "vote-won":
            self.owes(where)
        if self.dying is not None and kind not in ("dc-died", "controller-peer"):
            self.judge("raised", False, self.dying, "the DC left, and no election is called")
            self.dying = None
        if kind in WATCHED:
            self.action(kind, where)
        handler = getattr(self, "on_" + kind.replace("-", "_"), None)
        if handler is not None:
            handler(f, where)
        self.join.line(kind, f, where)
        self.orders.line(kind, f, where)

    # the state machine

    def expect(self, input: str, origin: str, where: str, prop: str = "raised") -> None:
        self.expected.append(Expected(input, origin, prop, self.awake, where))

    def on_fsa_input(self, f: dict[str, str], where: str) -> None:
        self.close(where)
        state, taken = f["state"], f["input"]
        if self.stalled:
            self.judge("stopped", False, where, "goes on after a stall")
        if self.state is not None:
            self.judge("table", state == self.state, where, f"in {state}, but was in {self.state}")
        self.raised(taken, f["origin"], where)
        self.stalled = self.held = False
        self.state, self.step = state, Step(state, taken, f["origin"], where)
        self.join.begins(self.step, where)
        if "dcTimerStop" in (self.step.actions or ()):
            self.timers.discard(DC_TIMER)

    def raised(self, input: str, origin: str, where: str) -> None:
        late = [e for e in self.expected if self.awake - e.since > LATE]
        found = next((e for e in self.expected if (e.input, e.origin) == (input, origin)), None)
        if found is not None:
            self.expected.remove(found)
            self.judge(found.prop, True, where, "")
        elif (held := next((e for e in self.overdue if (e.input, e.origin) == (input, origin)), None)) is not None:
            self.overdue.remove(held)
        elif (input, origin) in FOR_DC or (input, origin) == ("I_JOIN_RESULT", "route_message"):
            if not self.dc and self.recent(self.released):
                self.report.open["raised"] += 1  # it came while the node was the DC
            else:
                self.judge("raised", self.dc, where, f"{input} in a node that is not the DC")
        elif (input, origin) in RAISED:
            self.judge("raised", False, where, f"{input} by {origin} without a cause")
        elif origin == COUNTER:
            # by a message that was superseded, which is not logged
            if self.recent(self.could.get(input)):
                self.report.open["reaction"] += 1
            else:
                self.judge("reaction", False, where, f"{input}, but its last election: {self.standing}")
        elif origin == VOTER:
            self.judge("voting", False, where, f"{input} in place of a vote that was not due")
        for e in late:
            if e in self.expected:
                self.expected.remove(e)
                if self.held:
                    self.report.open[e.prop] += 1
                    self.overdue.append(e)
                else:
                    self.judge(e.prop, False, e.where, f"{e.input} by {e.origin} does not come")

    def recent(self, since: int | None) -> bool:
        """Whether an input that was raised then may be processed only now."""
        return since is not None and (self.held or self.awake - since <= LATE)

    def on_fsa_transition(self, f: dict[str, str], where: str) -> None:
        step, to = self.step, f["to"]
        if step is None:
            return
        self.judge("table", (f["from"], f["input"]) == (step.state, step.input), where,
                   f"{f['from']} on {f['input']}, but processed {step.input} in {step.state}")
        step.to = self.state = to
        if to in ("S_ELECTION", "S_PENDING") and self.known is not None:
            self.forget = ("entered", where)
        for timer, state in (*JOIN_TIMERS.items(), (DC_TIMER, "S_PENDING")):
            if to != state:
                self.timers.discard(timer)
        if to != "S_ELECTION" and f["from"] != "S_RELEASE_DC":
            self.running = False
        if step.actions is not None and to == "S_RECOVERY":
            step.actions.add("recover")

    def close(self, where: str) -> None:
        """The step is over."""
        step, self.step = self.step, None
        if step is None:
            return
        self.join.closes(step)
        if step.actions is not None:
            to = TABLE[step.state, step.input][0]
            self.judge("table", step.to == to, step.where, f"{step.state} on {step.input}: {step.to}")
            for kind, (actions, prop) in WATCHED.items():
                if not step.actions.intersection(actions):
                    continue
                if kind in step.seen:
                    self.judge(prop, True, where, "")
                elif step.put_off:
                    self.report.open[prop] += 1
                    self.left.add(kind)
                elif kind != "vote-started" or not self.barred(step):
                    self.judge(prop, False, step.where, f"{step.input} in {step.state}: no {kind}")
        for timer, state in JOIN_TIMERS.items():
            if step.to == state != step.state:
                if step.put_off and timer not in step.seen:
                    self.report.open["entered"] += 1
                    self.left.add(timer)
                else:
                    self.judge("entered", timer in step.seen, step.where, f"{state} without its timer")

    def barred(self, step: Step) -> bool:
        """Whether the node does not vote as it is not to: the line of that is not always there."""
        return step.to in NO_VOTERS or not self.started or not self.member(self.node)

    def allowed(self, what: str, actions: Iterable[str]) -> bool:
        """Whether the step does one of these actions, once, or they were put off before."""
        step = self.step
        if step is None:
            return False
        again = what in step.seen
        step.seen.add(what)
        if step.actions is not None and not again and step.actions.intersection(actions):
            return True
        if what in self.left:
            self.left.discard(what)
            return True
        return step.actions is None

    def action(self, kind: str, where: str) -> None:
        actions, prop = WATCHED[kind]
        ok = self.allowed(kind, actions)
        if not ok:  # what is there is judged at the end of the step
            what = f"{self.step.input} in {self.step.state}" if self.step else "no input"
            self.judge(prop, False, where, f"{kind} on {what}")

    def on_fsa_stall(self, f: dict[str, str], where: str) -> None:
        self.stalled = True
        if self.step is not None:
            self.step.put_off = True

    def on_fsa_exit(self, f: dict[str, str], where: str) -> None:
        rest = int(f["queue"]) > 0 or int(f["actions"], 16) > 0
        self.judge("stopped", self.stalled == (f["stalled"] == "true") and rest, where,
                   f"queue {f['queue']}, actions {f['actions']}, stalled {f['stalled']}")
        self.held, self.stalled = self.stalled, False

    def on_fsa_reset(self, f: dict[str, str], where: str) -> None:
        if self.step is not None:
            self.step.put_off = True

    def on_controller_started(self, f: dict[str, str], where: str) -> None:
        self.started = True

    def on_not_voting(self, f: dict[str, str], where: str) -> None:
        self.judge("voting", f["state"] in NO_VOTERS and f["state"] == self.state, where,
                   f"does not vote in {f['state']}, state {self.state}")
        self.expect("I_RELEASE_DC" if self.dc else "I_PENDING", VOTER, where, "voting")

    # the timers

    def on_timer_started(self, f: dict[str, str], where: str) -> None:
        timer = f["timer"]
        self.timers.add(timer)
        if timer in JOIN_TIMERS:
            state = JOIN_TIMERS[timer]
            entered = self.step is not None and self.step.to == state != self.step.state
            allowed = self.allowed(timer, ())
            self.judge("entered", entered or allowed, where, f"{timer} starts in {self.state}")
        elif timer == DC_TIMER:
            if self.dc:
                self.expect("I_ELECTION", "do_timer_control", where)
            self.judge("table", self.allowed(timer, ("dcTimerStart",)), where,
                       f"{timer} starts in {self.state}")

    def on_timer_runs(self, f: dict[str, str], where: str) -> None:
        self.on_timer_started(f, where)
        if f["ms"] == "0":
            self.timers.discard(f["timer"])

    def on_timer_popped(self, f: dict[str, str], where: str) -> None:
        timer = f["timer"]
        if timer == DC_TIMER or timer in JOIN_TIMERS:
            self.judge("entered", timer in self.timers, where, f"{timer} runs out in {self.state}")
            self.timers.discard(timer)
        if timer == DC_TIMER:
            self.expect("I_DC_TIMEOUT", "crm_timer_popped", where)
        elif timer == "Finalization Timer" and self.state == "S_FINALIZE_JOIN":
            self.expect("I_ELECTION", "crm_timer_popped", where)

    def on_timer_phases(self, f: dict[str, str], where: str) -> None:
        self.expect("I_ELECTION" if f["welcomed"] == "0" else "I_INTEGRATED", "crm_timer_popped", where)

    # the DC and the other nodes

    def on_dc_takeover(self, f: dict[str, str], where: str) -> None:
        self.dc = True

    def on_dc_release(self, f: dict[str, str], where: str) -> None:
        self.dc, self.released = False, self.awake

    def on_cib_changed(self, f: dict[str, str], where: str) -> None:
        self.judge("role", f["is_dc"] == str(self.dc).lower(), where, f"DC={f['is_dc']}")

    def on_dc_set(self, f: dict[str, str], where: str) -> None:
        self.owes(where)
        self.known = f["dc"]

    def on_dc_unset(self, f: dict[str, str], where: str) -> None:
        if self.forget is not None:
            self.judge(self.forget[0], True, where, "")
        self.known = self.forget = None

    def owes(self, where: str) -> None:
        """What was due at once did not come."""
        if self.forget is not None:
            self.judge(self.forget[0], False, self.forget[1], f"does not forget {self.known}")
            self.forget = None
        if self.answer is not None:
            self.judge("counted", False, self.answer[1], f"no no-vote to {self.answer[0]}")
            self.answer = None
        if self.uncounted is not None:
            self.judge("won", False, self.uncounted, "does not count the answers")
            self.uncounted = None

    def on_dc_conflict(self, f: dict[str, str], where: str) -> None:
        self.left |= {"dc-queried", DC_TIMER}  # it asks for a DC again

    def on_controller_node(self, f: dict[str, str], where: str) -> None:
        if f["type"] == "Cluster":
            self.seen(f["node"], "member", f["state"] == "member")

    def on_controller_peer(self, f: dict[str, str], where: str) -> None:
        if f["change"] == "no longer" and f["node"] == self.known != self.node and self.started \
                and not self.no_cib and self.state not in ("S_STOPPING", "S_TERMINATE"):
            self.dying = where
        self.seen(f["node"], "peer", f["change"] == "now")

    def seen(self, node: str, part: str, there: bool) -> None:
        if there:
            self.active[part].add(node)
            return
        self.active[part].discard(node)
        self.voters.discard(node)
        if node == self.known:
            self.lost_at = None

    def on_cib_lost(self, f: dict[str, str], where: str) -> None:
        self.no_cib = True  # it minds no node any more

    def on_dc_died(self, f: dict[str, str], where: str) -> None:
        self.judge("raised", f["dc"] == self.known and not self.dc, where,
                   f"{f['dc']} died, but the DC is {self.known}")
        self.dying = None
        self.expect("I_ELECTION", "peer_update_callback", where)

    def on_dc_left(self, f: dict[str, str], where: str) -> None:
        self.judge("raised", f["dc"] == self.known and not self.dc, where,
                   f"{f['dc']} left, but the DC is {self.known}")
        self.expect("I_ELECTION", "reap_dead_nodes", where)

    def on_other_dc(self, f: dict[str, str], where: str) -> None:
        self.judge("raised", self.dc, where, "minds another DC, but is none")
        if self.state != "S_ELECTION":
            self.expect("I_ELECTION", "crmd_ha_msg_filter", where)

    def on_cib_edited(self, f: dict[str, str], where: str) -> None:
        self.judge("raised", self.dc, where, "calls for an election, but is not the DC")
        self.expect("I_ELECTION", "do_cib_updated", where)

    def on_sync_failed(self, f: dict[str, str], where: str) -> None:
        self.expect("I_ELECTION_DC", "finalize_sync_callback", where)

    def on_offer_raised(self, f: dict[str, str], where: str) -> None:
        self.expect("I_JOIN_OFFER", "route_message", where)

    def on_verdict_raised(self, f: dict[str, str], where: str) -> None:
        self.expect("I_JOIN_RESULT", "route_message", where)

    # the election

    def use(self, where: str) -> None:
        """The node uses its processor time, which it reads again after a pause only."""
        if self.used_at is None:
            self.judge("cpu-kept", self.read, where, "uses a processor time that it never read")
        else:
            self.judge("cpu-kept", self.read in after(self.now, self.used_at, STORM), where,
                       f"{'read' if self.read else 'kept'} {self.now - self.used_at} ms after the last use")
        self.used_at, self.read = self.now, False

    def on_cpu_read(self, f: dict[str, str], where: str) -> None:
        self.cpu, self.read = cpu(f), True

    def compare(self, more: bool, f: dict[str, str], where: str) -> None:
        self.use(where)
        mine, theirs = cpu(f), cpu(f, "peer_")
        self.judge("cpu-kept", self.cpu is not None and self.cpu[:len(mine)] == mine, where,
                   f"compares {mine}, but read {self.cpu}")
        self.judge("preferred", mine > theirs if more else mine < theirs, where, f"{mine} against {theirs}")
        self.comparison = (more, f)

    def on_cpu_more(self, f: dict[str, str], where: str) -> None:
        self.compare(True, f, where)

    def on_cpu_less(self, f: dict[str, str], where: str) -> None:
        self.compare(False, f, where)

    def on_vote_started(self, f: dict[str, str], where: str) -> None:
        self.use(where)
        self.judge("voting", self.started and self.state not in NO_VOTERS and self.member(self.node), where,
                   f"votes in {self.state}, a member: {self.member(self.node)}")
        self.standing, self.running, self.round, self.voters = "waiting", True, f["round"], set()
        if self.cpu is not None:
            self.votes.append(Vote(self.now, f["round"], self.cpu))

    def prefers(self, f: dict[str, str], where: str) -> bool | None:
        """Whether the node is preferred to the sender of the vote; None when that is not told."""
        found, self.comparison = self.comparison, None
        if f["reason"] == "Uptime" and found is None:
            self.judge("preferred", False, where, "decides by a processor time that it did not compare")
        if f["reason"] == "Host name":
            self.use(where)
            return self.node.lower() <= f["peer"].lower()
        if found is not None:
            theirs = cpu(found[1], "peer_")
            self.compared.append((self.now, f["peer"], f["round"], theirs, where))
        elif f["reason"] == "Version":
            self.use(where)  # the times were equal
        return found[0] if found is not None and f["reason"] == "Uptime" else None

    def compared_as(self, wins: bool, f: dict[str, str], where: str) -> None:
        prefers = self.prefers(f, where)
        if prefers is None:
            self.report.open["preferred"] += 1
        else:
            self.judge("preferred", prefers == wins, where, f"{'passes' if wins else 'loses'} by {f['reason']}")

    def eligible(self, f: dict[str, str], where: str) -> None:
        """Judge the reasons for which a vote is taken up or lost by without a look at it."""
        due = (None if self.state is None else "Not eligible" if self.state == "S_STARTING"
               else "We are not part of the cluster" if not self.member(self.node)
               else "Peer is not part of our cluster" if not self.member(f["peer"]) else "")
        if due is not None:
            self.judge("counted", (f["reason"] if f["reason"] in INELIGIBLE else "") == due, where,
                       f"{f['reason']}, but it is: {due or 'one that counts'}")

    def lately(self) -> set[bool]:
        """Whether it lost at most two seconds ago."""
        return {False} if self.lost_at is None else {not x for x in after(self.now, self.lost_at, DAMPEN)}

    def reaction(self) -> str | None:
        """The input that the controller raises when it is told where it stands."""
        if self.standing == "start":
            return "I_ELECTION"
        if self.standing != "lost":
            return None
        return "I_RELEASE_DC" if self.dc else None if self.state == "S_STARTING" else "I_PENDING"

    def told(self, where: str) -> None:
        """The controller is told where the node stands."""
        raises = self.reaction()
        if raises is not None:
            self.expect(raises, COUNTER, where, "reaction")

    def forgets(self, where: str) -> None:
        if self.standing == "lost" and self.known is not None:
            self.forget = ("reaction", where)

    def on_vote_pass(self, f: dict[str, str], where: str) -> None:
        self.eligible(f, where)
        self.compared_as(True, f, where)
        self.judge("counted", False in self.lately(), where, "takes up a vote soon after a loss")
        self.standing, self.lost_at, self.running, self.voters = "start", None, False, set()
        self.told(where)

    def on_vote_damped(self, f: dict[str, str], where: str) -> None:
        self.judge("counted", True in self.lately(), where, "minds a loss that is long ago")
        self.damped = True

    def on_vote_lost(self, f: dict[str, str], where: str) -> None:
        self.eligible(f, where)
        if f["reason"] in ("Version", "Uptime", "Host name"):
            self.compared_as(self.damped, f, where)
        self.damped, self.standing, self.running, self.voters = False, "lost", False, set()
        self.lost_at = self.now
        self.answer = (f["peer"], where)
        self.told(where)

    def on_cpg_send(self, f: dict[str, str], where: str) -> None:
        if 'origin="send_no_vote"' not in f["payload"]:
            return
        to = self.answer[0] if self.answer is not None else None
        self.judge("counted", f["target"] == to, where, f"a no-vote to {f['target']}, due to {to}")
        self.answer = None
        self.forgets(where)

    def on_vote_ignored(self, f: dict[str, str], where: str) -> None:
        self.judge("counted", self.standing != "waiting", where, "ignores a voice that it waits for")
        self.told(where)
        self.forgets(where)

    def on_vote_done(self, f: dict[str, str], where: str) -> None:
        self.eligible(f, where)
        if f["reason"] == "Recorded":
            self.judge("counted", self.standing == "waiting" and f["round"] == f["current"] == self.round
                       and (f["op"] == "no-vote" or f["peer"] == self.node), where,
                       f"records {f['op']} {f['round']} of {f['peer']}: {self.standing} in {self.round}")
            self.voters.add(f["peer"])
            self.uncounted = where
        self.told(where)
        self.forgets(where)

    def members(self) -> int:
        return len(self.active["member"] & self.active["peer"])

    def member(self, node: str) -> bool:
        return node in self.active["member"] & self.active["peer"]

    def on_not_electing(self, f: dict[str, str], where: str) -> None:
        self.judge("won", self.state != "S_ELECTION", where, "does not count the answers in its election")
        self.uncounted = None

    def on_votes_missing(self, f: dict[str, str], where: str) -> None:
        self.uncounted = None
        missing, members = int(f["missing"]), int(f["members"])
        self.judge("won", (missing, members) == (self.members() - len(self.voters), self.members())
                   and missing > 0, where,
                   f"{missing} of {members}, but {sorted(self.voters)} of {self.members()} answered")

    def on_vote_won(self, f: dict[str, str], where: str) -> None:
        self.judge("won", self.state == "S_ELECTION" and 0 < len(self.voters) >= self.members(), where,
                   f"won in {self.state} by {sorted(self.voters)} of {self.members()}")
        self.wins(where)

    def on_election_timed_out(self, f: dict[str, str], where: str) -> None:
        self.judge("won", self.running, where, "its timer runs out, but was stopped")
        self.wins(where)

    def wins(self, where: str) -> None:
        self.uncounted = None
        self.standing, self.running, self.voters = "won", False, set()
        self.expect("I_ELECTION_DC", "election_win_cb", where)


def votes_sent(controllers: dict[str, Controller], report: Report) -> None:
    """Judge the processor times of votes as they were compared against what the senders had read."""
    for c in controllers.values():
        for t, peer, number, theirs, where in c.compared:
            sent = [v.cpu for v in (controllers[peer].votes if peer in controllers else [])
                    if v.t <= t + LAG and v.round == number]
            if not sent:
                report.open["cpu-kept"] += 1
            else:
                report.judge("cpu-kept", any(v[:len(theirs)] == theirs for v in sent), where,
                             f"{theirs} in vote {number} of {peer}, which had read {sent[-1]}")


def verdicts_sent(controllers: dict[str, Controller], report: Report) -> None:
    """Judge the verdicts that nodes met against those that the DCs sent."""
    for c in controllers.values():
        for t, dc, number, accepts, where in c.confirmed:
            if dc not in controllers:
                report.open["verdict"] += 1
            else:
                report.judge("verdict", any(v[0] <= t + LAG and v[1:] == (c.node, number, accepts)
                                            for v in controllers[dc].verdicts), where,
                             f"{dc} sent no such verdict for {number}")


def check(events: Iterable[dict[str, Any]], name: str = "") -> Report:
    """Check the log of one run (its events.jsonl). Raises logcat.LogFormatError for a line of
    a listed call that does not fit its format."""
    report = Report(PROPERTIES)
    logs: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for ev in events:
        node, _, daemon = str(ev.get("src", "")).partition("/")
        if ev.get("type") == "log" and daemon == DAEMON:
            logs[node].append(ev)
    controllers: dict[str, Controller] = {}
    for node, evs in sorted(logs.items()):
        c = controllers[node] = Controller(node, report)
        for ev in sorted(evs, key=lambda e: int(e["seq"])):
            t = int(ev["t"]) // 1_000_000
            line = logcat.parse(ev)
            if line is not None and line.kind == "dir-changed":
                c.end()
                c.start(t)
                continue
            c.tick(t)
            if line is not None:
                c.line(line.kind, line.fields, f"{name} {node} seq {ev['seq']}".strip())
        c.end()
    votes_sent(controllers, report)
    verdicts_sent(controllers, report)
    design_controld_orders.names(controllers.values(), report)
    return report


def main(argv: list[str] | None = None) -> int:
    return run_checks("Check runs against the design properties of the controllers.", check, PROPERTIES, argv)


if __name__ == "__main__":
    sys.exit(main())
