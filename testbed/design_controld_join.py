# SPDX-License-Identifier: GPL-2.0-or-later
"""The part of testbed/design_controld.py that checks the join of the nodes: what a controller does as
the DC that has them join, and as a node that joins. Its docstring says what the checks see."""

from __future__ import annotations

from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING:
    from testbed.design_controld import Controller, Step

PROPERTIES = ("phase", "offered", "judged", "join-check", "join-count", "finalizing", "waiting", "synced",
              "dc-written", "from-dc", "offer-answered", "verdict")
NACKED = ("nack", "nack_quiet")
OLDER = "Update was older than existing configuration"
JOINING = ("S_INTEGRATION", "S_FINALIZE_JOIN")
CHECK, COUNTS, CONFIRM = "check_join_state", "check_join_counts", "do_cl_join_finalize_respond"
SYNCED = "finalize_sync_callback"
# the inputs that the join raises, with the function that does
RAISED = {("I_NODE_JOIN", CHECK), ("I_INTEGRATED", CHECK), ("I_FINALIZED", CHECK), ("I_NODE_JOIN", COUNTS),
          ("I_ELECTION", COUNTS), ("I_NOT_DC", CONFIRM), ("I_ERROR", CONFIRM)}
# the lines that show an action of the table: exactly one of them comes where the table has it
SHOWS = {
    "takeRequest": ("judged", {"join-accepted", "request-rejected", "request-inactive", "request-ignored"}),
    "takeConfirmation": ("verdict", {"confirm-ignored", "confirm-early", "confirm-other-round", "confirm-taken"}),
    "finalize": ("finalizing", {"finalize-unanswered", "finalize-nobody", "finalize-delayed", "join-finalized"}),
    "offerOne": ("offered", {"offers-one", "offers-appeared"}),
}
# the inputs with which the DC has a transition stop, by the state in which it takes them
HALTS = {("S_IDLE", "I_NODE_JOIN"), ("S_TRANSITION_ENGINE", "I_NODE_JOIN"), ("S_IDLE", "I_JOIN_RESULT"),
         ("S_TRANSITION_ENGINE", "I_JOIN_RESULT"), ("S_POLICY_ENGINE", "I_JOIN_RESULT"),
         ("S_FINALIZE_JOIN", "I_FINALIZED")}
OFFERS = {"offer-made", "offer-inactive", "offer-known", "offer-membership"}
# the lines with the number of the round that the DC is in
ROUND = OFFERS | {"offers-all", "offers-appeared", "offers-one", "accepted-count", "check-membership", "check-over",
                  "check-no-cib", "check-welcomed", "check-integrated", "check-finalized", "check-complete",
                  "join-phase", "finalize-unanswered", "finalize-nobody", "finalize-delayed", "join-finalized",
                  "sync-failed", "sync-no-dc", "sync-late", "sync-notifies", "verdict-sent", "confirm-recorded"}


class Checked(NamedTuple):
    """A check of how far the join is that is due: the function that makes it, and where."""

    by: str
    where: str


class Offers:
    """The offers that the DC makes at once: why (`all`, `asked` or `appeared`) and where, to whom, and
    who gets none as the DC made one before."""

    def __init__(self, why: str, where: str) -> None:
        self.why, self.where = why, where
        self.to: list[str] = []
        self.known: set[str] = set()


class Join:
    """The join as one process of a controller sees it."""

    def __init__(self, controller: Controller) -> None:
        self.c = controller
        # the DC
        self.round = 0
        self.phases: dict[str, set[str]] = {}  # what the phase of a node can be; else "none"
        self.membership = self.seq = self.highest = 0  # that of the last offers, the last, the last minded
        self.offers: Offers | None = None
        self.failed: set[str] = set()  # the nodes whose CIB it could not get
        self.best: str | None = None  # the node with the best CIB
        self.have_cib = False
        self.syncs = 0  # how many synchronizations run
        self.graph = "gone"
        self.halted: bool | None = False  # whether a transition ran as the step began; None: it ended meanwhile
        self.judged: str | None = None  # where it judged a request, before it counts the accepted ones
        self.due: Checked | None = None
        self.notifies: str | None = None  # where a synchronization succeeded, before the verdicts
        self.verdicts: dict[str, bool] | None = None  # as they are sent: whether each accepts
        self.verdicts_at = ""
        self.records: str | None = None  # where the DC is to write itself into the CIB
        self.delayed = self.cancels = False  # whether the action just done has the state machine stop
        self.quorum_changed: str | None = None  # where the quorum changed, which it is to write
        # the node that joins
        self.asks: tuple[int, str] | None = None  # when it dropped a message of another DC, and where
        self.offered: list[str] = []  # the rounds of the offers in its queue
        self.answers: tuple[str, int, str] | None = None  # the offer to answer: its round, when, where
        self.slow = False  # whether that takes long, which was counted as open
        self.judgements: list[str] = []  # the rounds of the verdicts in its queue
        self.before: str | None = None  # the node that it took for the DC before this line
        self.verdict: str | None = None  # the round of the one that it processes

    def judge(self, prop: str, ok: bool, where: str, what: str) -> None:
        self.c.judge(prop, ok, where, what)

    # what the DC knows of the nodes

    def phase(self, node: str) -> set[str]:
        return self.phases.get(node, {"none"})

    def count(self, *phases: str) -> tuple[int, int]:
        """How many nodes are in these phases, at least and at most."""
        sets = list(self.phases.values())
        return sum(s <= set(phases) for s in sets), sum(bool(s & set(phases)) for s in sets)

    def counts(self, prop: str, number: str, phases: tuple[str, ...], where: str) -> None:
        low, high = self.count(*phases)
        self.judge(prop, low <= int(number) <= high, where, f"{number} {phases[0]}, but {self.phases}")

    def none(self, prop: str, where: str, *phases: str) -> None:
        self.judge(prop, self.count(*phases)[0] == 0, where, f"none {phases}, but {self.phases}")

    def moves(self, node: str, before: str, after: str) -> None:
        self.phases[node] = {after if p == before else p for p in self.phase(node)}

    def left(self, node: str) -> None:
        """A node left: the DC forgets its phase, now or when it leaves for good."""
        self.phases[node] = self.phase(node) | {"none"}

    def same(self) -> bool:
        return self.membership == self.seq

    # the lines

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        if kind in ROUND:
            self.judge("offered", int(f["join"]) == self.round, where, f"{kind} for {f['join']} in {self.round}")
        step = self.c.step
        for action, (prop, kinds) in SHOWS.items():
            if kind in kinds and not self.c.allowed(action, (action,)):
                what = f"{step.input} in {step.state}" if step else "no input"
                self.judge(prop, False, where, f"{kind} on {what}")
        handler = getattr(self, "on_" + kind.replace("-", "_"), None)
        if handler is not None:
            handler(f, where)

    def at(self, node: str, phase: str, where: str) -> None:
        """The log tells the phase of a node."""
        self.judge("phase", phase in self.phase(node), where, f"{node} is {phase}, not {self.phase(node)}")
        self.phases[node] = {phase}

    def on_join_phase(self, f: dict[str, str], where: str) -> None:
        self.at(f["node"], f["phase"], where)

    def settles(self, kind: str, where: str) -> None:
        """What was due before this line and did not come."""
        self.before = self.c.known
        if kind in ("join-phase", "cpg-send"):  # they come in the middle of what the DC does
            return
        if self.judged is not None and kind not in ("accepted-count", "join-generation"):
            self.judge("join-check", False, self.judged, "does not count the requests that it accepted")
            self.judged = None
        if self.due is not None and not kind.startswith("check-"):
            silent = self.same() and (self.c.state not in JOINING or
                                      self.c.state == "S_INTEGRATION" and self.count("welcomed")[1] > 0)
            self.judge("join-check", silent, self.due.where, f"no check by {self.due.by}: {self.phases}")
            self.due = None
        if self.notifies is not None and kind != "sync-notifies":
            self.judge("synced", False, self.notifies, "no verdicts after a synchronization")
            self.notifies = None
        if self.verdicts is not None and kind != "verdict-sent":
            sent, self.verdicts = self.verdicts, None
            for node in self.c.active["member"] & self.c.active["peer"]:
                if self.phase(node) <= {"integrated", "nack"}:
                    self.judge("synced", node in sent, self.verdicts_at, f"no verdict to {node}")
        if self.offers is not None and kind not in OFFERS | {"offers-all", "offers-one", "dc-unset"}:
            offers = self.offers
            self.made(offers.why)
            if offers.why == "appeared":
                self.due = Checked("do_dc_join_offer_one", offers.where)
                if not kind.startswith("check-"):
                    self.settles(kind, where)
            else:
                self.judge("offered", False, offers.where, "does not count the offers")
        if self.records is not None and kind != "quorum-written":
            self.judge("dc-written", False, self.records, "a join ends, and the DC does not write itself")
            self.records = None
        if kind != "fsa-stall" and not kind.startswith("te-"):
            if self.delayed or self.cancels:
                self.judge("waiting", False, where, "goes on while a transition runs")
            self.delayed = self.cancels = False

    def end(self) -> list[str]:
        """The process logs nothing more: the properties of what it had still to do."""
        due = {"join-check": self.due or self.judged, "synced": self.notifies or self.verdicts,
               "dc-written": self.records or self.quorum_changed,
               "from-dc": self.asks, "offer-answered": self.answers and not self.slow, "offered": self.offers,
               "waiting": self.delayed or self.cancels}
        return [prop for prop, what in due.items() if what]

    # the steps

    def begins(self, step: Step, where: str) -> None:
        self.halted = self.graph == "running"
        self.verdict = None
        if self.quorum_changed is not None:
            self.judge("dc-written", False, self.quorum_changed, "the quorum changes, and the DC does not write itself")
            self.quorum_changed = None
        if step.input == "I_JOIN_OFFER" and self.offered:
            number = self.offered.pop(0)
            if step.actions is not None and "answerOffer" in step.actions:
                self.answers, self.slow = (number, self.c.awake, where), False
        if step.input == "I_JOIN_RESULT" and step.origin == "route_message" and self.judgements \
                and not self.c.dc:  # to the DC it may be a confirmation instead
            self.verdict = self.judgements.pop(0)
        if self.answers is not None and not self.slow and not self.c.recent(self.answers[1]):
            self.c.report.open["offer-answered"] += 1  # its CIB manager may be slow
            self.slow = True
        if self.asks is not None and not self.c.recent(self.asks[0]):
            self.judge("from-dc", False, self.asks[1], "does not ask for a DC again")
            self.asks = None

    def closes(self, step: Step) -> None:
        """The step is over."""
        what = f"{step.input} in {step.state}"
        for action, (prop, _) in SHOWS.items():
            if step.actions is not None and action in step.actions and action not in step.seen:
                if step.put_off:
                    self.c.report.open[prop] += 1
                    self.c.left.add(action)
                else:
                    self.judge(prop, False, step.where, f"{what}: no {action}")
        if step.to == "S_POLICY_ENGINE" != step.state:
            self.judge("join-count", "join-count" in step.seen, step.where, f"{what}: does not look at the join")
        if step.to == "S_FINALIZE_JOIN" != step.state:
            self.judge("phase", "all-answered" in step.seen, step.where, f"{what}: does not count the answers")
        if (step.state, step.input) in HALTS and self.c.dc:
            if self.halted is None or self.halted and step.put_off and "halt" not in step.seen:
                self.c.report.open["waiting"] += 1
            else:
                self.judge("waiting", ("halt" in step.seen) == self.halted, step.where,
                           f"{what}: a transition {'runs' if self.halted else 'does not run'}")
        if step.actions is not None and "answerVerdict" in step.actions \
                and ("own" in step.seen if self.c.dc else self.verdict is not None):
            answered = "answer" in step.seen
            if step.put_off and not answered:
                self.c.report.open["verdict"] += 1
            else:
                self.judge("verdict", answered, step.where, f"{what}: does not answer the verdict")

    def mark(self, what: str) -> None:
        if self.c.step is not None:
            self.c.step.seen.add(what)

    # the nodes and the membership

    def on_controller_node(self, f: dict[str, str], where: str) -> None:
        if f["type"] == "Cluster" and f["state"] != "member":
            self.failed.discard(f["node"])
            self.left(f["node"])

    def on_controller_peer(self, f: dict[str, str], where: str) -> None:
        if f["change"] != "now":
            self.failed.discard(f["node"])
            self.left(f["node"])

    def on_fenced(self, f: dict[str, str], where: str) -> None:
        """The DC forgets the phase of a node that was fenced, though it may still be there, or again."""
        if f["not"] == "":
            self.left(f["target"])

    def on_membership_changed(self, f: dict[str, str], where: str) -> None:
        self.seq = int(f["seq"])
        for node in self.phases:
            if not self.c.member(node):
                self.left(node)

    # offers

    def on_join_round(self, f: dict[str, str], where: str) -> None:
        self.judge("offered", int(f["join"]) == self.round + 1, where, f"round {f['join']} after {self.round}")
        self.round = int(f["join"])
        self.phases, self.best, self.have_cib = {}, None, False
        self.offers = Offers("all", where)

    def on_offers_appeared(self, f: dict[str, str], where: str) -> None:
        self.offers = Offers("appeared", where)

    def offering(self, where: str) -> Offers:
        if self.offers is None:
            self.offers = Offers("asked", where)
        return self.offers

    def on_offer_membership(self, f: dict[str, str], where: str) -> None:
        self.offering(where)
        self.judge("join-check", int(f["seq"]) == self.seq != self.membership, where,
                   f"offers for {f['seq']}, but the membership is {self.seq} after {self.membership}")
        self.membership = int(f["seq"])

    def on_offer_made(self, f: dict[str, str], where: str) -> None:
        offers, node = self.offering(where), f["node"]
        self.judge("join-check", self.same(), where, "does not mind the membership")
        self.judge("offered", self.c.member(node) and node not in offers.to and (
            offers.why != "appeared" or bool(self.phase(node) & {"none", *NACKED})), where,
            f"an offer to {node} ({offers.why}), which is {self.phase(node)}")
        offers.to.append(node)
        self.phases[node] = {"welcomed"}

    def on_offer_inactive(self, f: dict[str, str], where: str) -> None:
        offers = self.offering(where)
        self.judge("offered", not self.c.member(f["node"]), where, f"no offer to {f['node']}, which is active")
        if offers.why == "asked":
            self.phases[f["node"]] = {"none"}

    def on_offer_known(self, f: dict[str, str], where: str) -> None:
        offers = self.offering(where)
        self.judge("offered", offers.why == "appeared" and f["phase"] not in ("none", *NACKED), where,
                   f"no offer to {f['node']}, which is {f['phase']}")
        self.at(f["node"], f["phase"], where)
        offers.known.add(f["node"])

    def made(self, why: str) -> None:
        """All offers were made."""
        offers, self.offers = self.offers, None
        if offers is None:
            return
        active = self.c.active["member"] & self.c.active["peer"]
        if why == "asked":
            others = set(offers.to) - {self.c.node}
            ok = self.c.node in offers.to and len(others) <= 1
        else:
            ok = set(offers.to) | offers.known == active
        self.judge("offered", ok and offers.why == why, offers.where,
                   f"offers ({why}) to {offers.to}, known {offers.known}, active {active}")

    def on_offers_all(self, f: dict[str, str], where: str) -> None:
        self.made("all")
        self.counts("phase", f["count"], ("welcomed",), where)

    def on_offers_one(self, f: dict[str, str], where: str) -> None:
        self.made("asked")
        self.counts("phase", f["count"], ("welcomed",), where)

    # requests

    def on_join_accepted(self, f: dict[str, str], where: str) -> None:
        node = f["node"]
        self.judge("judged", int(f["join"]) == self.round and self.c.member(node) and node not in self.failed
                   and self.c.state == "S_INTEGRATION", where,
                   f"accepts {node} for {f['join']} in {self.round}, failed {self.failed}")
        self.judged = where
        self.moves(node, "welcomed", "integrated")
        if "best" in f or self.best is None:
            self.best = node

    def on_request_rejected(self, f: dict[str, str], where: str) -> None:
        self.rejects(f, "failed" if "failed" in f else "", where)

    def on_request_inactive(self, f: dict[str, str], where: str) -> None:
        self.rejects(f, "inactive", where)

    def rejects(self, f: dict[str, str], said: str, where: str) -> None:
        node = f["node"]
        why = "failed" if node in self.failed else "inactive" if not self.c.member(node) else ""
        self.judge("judged", int(f["join"]) == self.round and why == said, where,
                   f"rejects {node} for {f['join']} in {self.round} as {said or 'another'}, but it is {why or 'fine'}")
        self.phases[node] = set(NACKED)
        self.judged = where

    def on_request_ignored(self, f: dict[str, str], where: str) -> None:
        self.judge("judged", int(f["join"]) != self.round == int(f["current"]), where,
                   f"ignores a request for {f['join']} in {self.round}")
        self.due = Checked("do_dc_join_filter_offer", where)

    def on_accepted_count(self, f: dict[str, str], where: str) -> None:
        self.judged = None
        self.counts("phase", f["count"], ("integrated",), where)
        self.due = Checked("do_dc_join_filter_offer", where)

    # the check of how far the join is

    def checks(self, f: dict[str, str], where: str, state: str | None) -> None:
        if self.due is not None:
            self.judge("join-check", f["by"] == self.due.by, where, f"a check by {f['by']}, not {self.due.by}")
            self.due = None
        if f["by"] == SYNCED:
            self.succeeds(where)
        self.judge("join-check", f["state"] == self.c.state and state in (None, f["state"])
                   and self.same() == (state is not None), where,
                   f"{f['state']} in {self.c.state}, membership {self.seq} after {self.membership}")

    def raises(self, input: str, where: str) -> None:
        self.c.expect(input, CHECK, where, "join-check")

    def on_check_membership(self, f: dict[str, str], where: str) -> None:
        self.checks(f, where, None)
        self.judge("join-check", (int(f["old"]), int(f["seq"]), int(f["highest"]))
                   == (self.membership, self.seq, self.highest), where,
                   f"{f['old']} to {f['seq']} (highest {f['highest']}), but {self.membership} to {self.seq}")
        if self.highest < self.seq:
            self.highest = self.seq
            self.raises("I_NODE_JOIN", where)

    def on_check_over(self, f: dict[str, str], where: str) -> None:
        self.checks(f, where, "S_INTEGRATION")
        self.none("join-check", where, "welcomed")
        self.counts("join-check", f["count"], ("integrated",), where)
        self.raises("I_INTEGRATED", where)

    def on_check_no_cib(self, f: dict[str, str], where: str) -> None:
        self.checks(f, where, "S_FINALIZE_JOIN")
        self.judge("join-check", not self.have_cib, where, "waits for a CIB that it has")

    def on_check_welcomed(self, f: dict[str, str], where: str) -> None:
        self.waits("welcomed", f, where)

    def on_check_integrated(self, f: dict[str, str], where: str) -> None:
        self.waits("integrated", f, where)

    def on_check_finalized(self, f: dict[str, str], where: str) -> None:
        self.waits("finalized", f, where)

    def waits(self, phase: str, f: dict[str, str], where: str) -> None:
        self.checks(f, where, "S_FINALIZE_JOIN")
        order = ("welcomed", "integrated", "finalized")
        self.judge("join-check", self.have_cib, where, "has no CIB")
        for before in order[:order.index(phase)]:
            self.none("join-check", where, before)
        self.counts("join-check", f["count"], (phase,), where)

    def on_check_complete(self, f: dict[str, str], where: str) -> None:
        self.checks(f, where, "S_FINALIZE_JOIN")
        self.notifies = None  # the join is over
        self.judge("join-check", self.have_cib, where, "has no CIB")
        self.none("join-check", where, "welcomed", "integrated", "finalized")
        self.raises("I_FINALIZED", where)

    # the last look at the join

    def on_all_answered(self, f: dict[str, str], where: str) -> None:
        self.mark("all-answered")
        self.none("phase", where, "welcomed")
        self.counts("phase", f["count"], ("integrated",), where)

    def on_some_silent(self, f: dict[str, str], where: str) -> None:
        self.mark("all-answered")
        self.counts("phase", f["count"], ("welcomed",), where)

    def looks(self, where: str) -> None:
        step = self.c.step
        self.judge("join-count", step is not None and step.to == "S_POLICY_ENGINE" != step.state
                   and "join-count" not in step.seen, where, "looks at the join")
        self.mark("join-count")

    def on_count_unconfirmed(self, f: dict[str, str], where: str) -> None:
        self.looks(where)
        self.counts("join-count", f["count"], ("finalized",), where)

    def counted(self, count: int, active: int, where: str) -> None:
        self.looks(where)
        self.none("join-count", where, "finalized")
        self.counts("join-count", str(count), ("confirmed",), where)
        self.judge("join-count", active == self.c.members(), where, f"{active} active, but {self.c.members()}")

    def on_count_all(self, f: dict[str, str], where: str) -> None:
        self.counted(int(f.get("count", 1)), int(f.get("count", 1)), where)

    def on_count_more(self, f: dict[str, str], where: str) -> None:
        self.counted(int(f["count"]), int(f["active"]), where)
        self.judge("join-count", int(f["count"]) > int(f["active"]), where, "an election without a cause")
        self.c.expect("I_ELECTION", COUNTS, where, "join-count")

    def on_count_membership(self, f: dict[str, str], where: str) -> None:
        self.looks(where)
        self.judge("join-count", self.count("confirmed")[0] < self.c.members() and not self.same(), where,
                   f"new offers, membership {self.seq} after {self.membership}")
        self.c.expect("I_NODE_JOIN", COUNTS, where, "join-count")

    def on_count_fewer(self, f: dict[str, str], where: str) -> None:
        self.counted(int(f["count"]), int(f["active"]), where)
        self.judge("join-count", int(f["count"]) < int(f["active"]) and self.same(), where, "goes on without a cause")

    # the end of the join

    def on_finalize_unanswered(self, f: dict[str, str], where: str) -> None:
        self.judge("finalizing", int(f["count"]) > 0, where, "waits for nobody")
        self.counts("finalizing", f["count"], ("welcomed",), where)

    def on_finalize_nobody(self, f: dict[str, str], where: str) -> None:
        self.none("finalizing", where, "welcomed", "integrated", *NACKED)
        self.due = Checked("do_dc_join_finalize", where)

    def finalizes(self, where: str, running: bool) -> None:
        self.none("finalizing", where, "welcomed")
        self.judge("finalizing", (self.graph == "running") == running, where,
                   f"{'waits' if running else 'goes on'}, but the transition is {self.graph}")
        self.have_cib = self.best in (None, self.c.node)

    def on_finalize_delayed(self, f: dict[str, str], where: str) -> None:
        self.finalizes(where, True)
        self.judge("finalizing", self.count("integrated", *NACKED)[1] > 0, where, "waits, but for nobody")
        self.delayed = True
        self.c.left.add("finalize")  # it is tried again

    def on_join_finalized(self, f: dict[str, str], where: str) -> None:
        self.finalizes(where, False)
        self.judge("finalizing", int(f["count"]) > 0, where, "for nobody")
        self.counts("finalizing", f["count"], ("integrated", *NACKED), where)
        self.judge("join-check", self.have_cib == ("host" not in f), where, f"the best CIB is of {self.best}")
        self.syncs += 1

    # the synchronization, and the verdicts

    def answered(self, where: str) -> None:
        self.judge("synced", self.syncs > 0, where, "the end of a synchronization that did not begin")
        self.syncs = max(self.syncs - 1, 0)

    def succeeds(self, where: str) -> None:
        self.answered(where)
        self.have_cib, self.notifies = True, where

    def on_sync_failed(self, f: dict[str, str], where: str) -> None:
        self.answered(where)
        if f["error"] != OLDER:
            self.failed.add(f["host"])

    def on_sync_no_dc(self, f: dict[str, str], where: str) -> None:
        self.answered(where)
        self.judge("synced", not self.c.dc, where, "no verdicts, but it is the DC")

    def on_sync_late(self, f: dict[str, str], where: str) -> None:
        self.answered(where)
        self.judge("synced", self.c.dc and self.c.state == f["state"] != "S_FINALIZE_JOIN", where,
                   f"no verdicts in {self.c.state}")

    def on_sync_notifies(self, f: dict[str, str], where: str) -> None:
        self.judge("synced", self.notifies is not None and self.c.dc and self.c.state == "S_FINALIZE_JOIN", where,
                   f"verdicts in {self.c.state}")
        self.counts("synced", f["count"], ("integrated", *NACKED), where)
        self.notifies, self.verdicts, self.verdicts_at = None, {}, where

    def on_verdict_sent(self, f: dict[str, str], where: str) -> None:
        node, accepts = f["node"], f["verdict"] == "Acknowledg"
        self.judge("synced", self.verdicts is not None and node not in self.verdicts, where, "a verdict alone")
        if self.verdicts is not None:
            self.verdicts[node] = accepts
        self.judge("phase", ("integrated" if accepts else "nack") in self.phase(node) and self.c.member(node), where,
                   f"{f['verdict']}ing {node}, which is {self.phase(node)}")
        if accepts:
            self.phases[node] = {"finalized"}
        self.c.verdicts.append((self.c.now, node, f["join"], accepts))

    # confirmations

    def on_confirm_ignored(self, f: dict[str, str], where: str) -> None:
        if f["node"] == self.c.node:
            self.mark("own")  # its own verdict, which it processes as a node too

    def on_confirm_early(self, f: dict[str, str], where: str) -> None:
        self.judge("phase", f["phase"] != "finalized", where, "ignores a confirmation that is due")
        self.at(f["node"], f["phase"], where)

    def on_confirm_other_round(self, f: dict[str, str], where: str) -> None:
        self.judge("phase", int(f["join"]) != self.round and "finalized" in self.phase(f["node"]), where,
                   f"rejects the confirmation of {f['node']}, which is {self.phase(f['node'])}")
        self.phases[f["node"]] = {"nack"}

    def on_confirm_taken(self, f: dict[str, str], where: str) -> None:
        node = f.get("node", self.c.node)
        self.judge("phase", int(f["join"]) == self.round and "finalized" in self.phase(node), where,
                   f"takes the confirmation of {node}, which is {self.phase(node)}")
        self.phases[node] = {"confirmed"}

    def on_confirm_recorded(self, f: dict[str, str], where: str) -> None:
        self.due = Checked("join_node_state_commit_callback", where)

    # the transitions

    def on_te_inactive(self, f: dict[str, str], where: str) -> None:
        self.graph = "gone"

    def on_te_active(self, f: dict[str, str], where: str) -> None:
        self.graph = "done"

    def on_te_runs(self, f: dict[str, str], where: str) -> None:
        self.graph = "running"
        self.halted = None

    def on_te_complete(self, f: dict[str, str], where: str) -> None:
        self.graph = "done"
        self.halted = None

    def on_te_cancels(self, f: dict[str, str], where: str) -> None:
        runs = f["in"] == ""
        self.judge("waiting", self.c.dc and runs == (self.graph == "running"), where,
                   f"cancels a transition that is {f['in']}active, but {self.graph}")
        self.cancels = runs

    def on_fsa_stall(self, f: dict[str, str], where: str) -> None:
        if f["source"] == "do_te_invoke":
            self.judge("waiting", self.c.dc and self.graph == "running", where, f"stops, but {self.graph}")
            self.mark("halt")
        elif f["source"] == "do_dc_join_finalize":
            self.judge("waiting", self.delayed, where, "stops, but does not wait to finalize")
        self.delayed = self.cancels = False

    # who the DC is, in the CIB

    def on_dc_recorded(self, f: dict[str, str], where: str) -> None:
        if self.c.dc:
            self.records = where

    def on_quorum_changed(self, f: dict[str, str], where: str) -> None:
        if self.c.dc:
            self.quorum_changed = where

    def on_quorum_written(self, f: dict[str, str], where: str) -> None:
        self.judge("dc-written", self.c.dc and ((self.records or self.quorum_changed) is not None), where,
                   "writes who the DC is without a cause")
        self.records = self.quorum_changed = None

    # the node that joins

    def on_dc_set(self, f: dict[str, str], where: str) -> None:
        self.judge("from-dc", self.before is None and (not self.c.dc or f["dc"] == self.c.node), where,
                   f"takes {f['dc']} for the DC, but {self.before} was")

    def on_dc_conflict(self, f: dict[str, str], where: str) -> None:
        self.judge("from-dc", (f["dc"] != self.c.node) if self.c.dc
                   else f.get("known") == self.c.known != f["dc"], where,
                   f"drops a message of {f['dc']}, but knows {self.c.known}")
        self.asks = (self.c.awake, where)

    def on_dc_queried(self, f: dict[str, str], where: str) -> None:
        if self.asks is not None:
            self.judge("from-dc", True, where, "")
        self.asks = None

    def on_offer_raised(self, f: dict[str, str], where: str) -> None:
        self.offered.append(f["join"])

    def on_verdict_raised(self, f: dict[str, str], where: str) -> None:
        self.judgements.append(f["join"])

    def on_offer_discarded(self, f: dict[str, str], where: str) -> None:
        self.judge("from-dc", self.asks is not None, where, f"drops an offer of {f['dc']}")
        self.answers = None

    def answer(self, number: str, ok: bool, where: str, what: str) -> None:
        due, self.answers = self.answers, None
        self.judge("offer-answered", ok and due is not None and due[0] == number, where, f"{what}, due {due}")

    def on_join_answered(self, f: dict[str, str], where: str) -> None:
        self.answer(f["join"], f["dc"] == self.c.known, where,
                    f"answers offer {f['join']} of {f['dc']}, but knows {self.c.known}")

    def on_offer_forgotten(self, f: dict[str, str], where: str) -> None:
        self.answer(f["join"], self.c.known is None, where, f"drops offer {f['join']}, but knows {self.c.known}")

    def verdict_met(self, number: str | None, ok: bool, where: str, what: str) -> None:
        self.mark("answer")
        if number is None and self.verdict is None and self.judgements:
            self.verdict = self.judgements.pop(0)
        elif number is not None and number != self.verdict and number in self.judgements:
            # those before it came to it as the DC, in a state in which it answers none
            del self.judgements[:self.judgements.index(number) + 1]
            self.verdict = number
        self.judge("verdict", ok and self.verdict is not None and number in (None, self.verdict), where,
                   f"{what}, due {self.verdict}")

    def on_verdict_confirmed(self, f: dict[str, str], where: str) -> None:
        self.verdict_met(f["join"], f["dc"] == self.c.known, where,
                         f"confirms {f['join']} to {f['dc']}, but knows {self.c.known}")
        self.c.confirmed.append((self.c.now, f["dc"], f["join"], True, where))
        if not self.c.dc:
            self.c.expect("I_NOT_DC", CONFIRM, where, "verdict")

    def on_verdict_rejects(self, f: dict[str, str], where: str) -> None:
        self.verdict_met(f["join"], True, where, "gives up")
        self.c.confirmed.append((self.c.now, f["dc"], f["join"], False, where))
        self.c.expect("I_ERROR", CONFIRM, where, "verdict")

    def on_verdict_own(self, f: dict[str, str], where: str) -> None:
        self.verdict_met(None, not self.c.dc, where, "drops its own verdict")

    def on_verdict_discarded(self, f: dict[str, str], where: str) -> None:
        self.judge("from-dc", self.asks is not None, where, f"drops a verdict of {f['dc']}")
        self.verdict_met(None, True, where, "")
