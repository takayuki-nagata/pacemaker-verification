# SPDX-License-Identifier: GPL-2.0-or-later
"""The part of testbed/design_controld.py that checks the transitions: what a controller orders as the
DC and makes of the results, and what one does with the orders it gets. Its docstring says what the
checks see."""

from __future__ import annotations

import re
from collections.abc import Iterable
from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING:
    from testbed.design_cib import Report
    from testbed.design_controld import Controller

PROPERTIES = ("ordered", "over", "aborted", "answer-taken", "order-taken", "reported",
              "result-matched", "numbered", "time-up", "node-lost", "role-change")
# what is no property, but may lead to a problem: counted, with where it happened
SITUATIONS = ("join-underway", "begun-for-earlier-dc", "ended-by-another", "ordered-in-election",
              "numbered-again", "ended-after-loss", "outdated-transition")
NO_GRAPH = ("S_STARTING", "S_PENDING", "S_NOT_DC", "S_HALT", "S_STOPPING", "S_TERMINATE")
# the kinds of lines that only these checks read
KINDS = frozenset((
    "te-named", "te-redundant", "action-ordered", "pseudo-done", "te-aborted", "te-abort-suppressed",
    "event-invalid", "event-other", "event-confirmed", "time-up", "action-offline", "action-unordered", "agent-asked",
    "op-requested", "op-refused", "op-pending", "op-result"))
CARRIES_OUT = ("S_NOT_DC", "S_POLICY_ENGINE", "S_TRANSITION_ENGINE")
UNRECORDED = ("notify", "meta-data", "delete", "cancel")
LAG = 50  # ms
INSTANCE = re.compile(r":\d+_")
RESULT = re.compile(r"Result of (?P<task>.+?) operation for (?P<rsc>\S+)(?: on \S+)?: .*"
                    r" graph action (?P<un>un)?confirmed; call=(?P<call>-?\d+) key=(?P<key>\S+)(?: rc=-?\d+)?",
                    re.DOTALL)


class Order(NamedTuple):
    """An action on a resource that the DC ordered: the name of the operation, its node, when and where."""

    key: str
    node: str
    t: int
    where: str
    waits: bool  # whether the DC waits for its result


class Taken(NamedTuple):
    """An order that a node is about to carry out."""

    task: str
    key: str
    name: str  # the transition key
    where: str


class Named(NamedTuple):
    """A name of a controller, as it is told: by which process, and where."""

    uuid: str
    process: int
    where: str


class Begun(NamedTuple):
    """An operation that a node began: for which controller, by its name, and the DC that it had joined."""

    key: str
    uuid: str
    joined: str
    where: str


class Orders:
    """The transitions as one process of a controller sees them."""

    def __init__(self, controller: Controller) -> None:
        self.c = controller
        # the DC
        self.uuid: str | None = None
        self.graph: int | None = None  # the number of its last transition
        self.running = self.active = False
        self.highest = 0  # the highest number of a transition since it became the DC
        self.last = 0  # that before it became the DC again
        self.ordered: dict[int, Order] = {}  # of this transition, by the number of the action
        self.ended: set[int] = set()
        self.lost: set[int] = set()  # those given up as the node was lost, whose result may still come
        self.redundant = False  # whether it just found that an answer of the scheduler is outdated
        self.late: str | None = None  # where the time of an action was up, before the abort
        # the node
        self.asked: list[str] = []  # the resources whose agents it asked what they can do
        self.taken: Taken | None = None
        self.underway: dict[str, Taken] = {}
        self.joined: str | None = None  # the DC of its last join

    def judge(self, prop: str, ok: bool, where: str, what: str) -> None:
        self.c.judge(prop, ok, where, what)

    def happens(self, situation: str, where: str, what: str) -> None:
        self.c.report.happened[situation].append(f"{where}: {what}")

    def end(self) -> list[str]:
        """The process logs nothing more: the properties of what it had still to do."""
        return ["time-up"] * (self.late is not None) + ["reported"] * (self.taken is not None)

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        if self.late is not None and kind != "te-aborted" and not kind.startswith("te-abort-"):
            self.judge("time-up", False, self.late, "the time of an action is up, and nothing is aborted")
            self.late = None
        if self.taken is not None and kind not in ("op-refused", "op-pending"):
            recorded = self.taken.task not in UNRECORDED
            self.judge("reported", not recorded, self.taken.where, f"does not record that {self.taken.key} began")
            self.begins(self.taken, False)
        handler = getattr(self, "on_" + kind.replace("-", "_"), None)
        if handler is not None:
            handler(f, where)

    # the DC

    def on_te_named(self, f: dict[str, str], where: str) -> None:
        name = f["uuid"]
        self.judge("numbered", self.uuid in (None, name), where, f"was named {self.uuid}, is {name}")
        self.c.named.append(Named(name, self.c.processes, where))
        self.uuid = name

    def on_te_active(self, f: dict[str, str], where: str) -> None:
        self.active, self.running, self.graph = True, False, None
        self.last, self.highest = max(self.last, self.highest), 0

    def on_te_inactive(self, f: dict[str, str], where: str) -> None:
        self.active, self.running, self.graph = False, False, None

    def on_te_runs(self, f: dict[str, str], where: str) -> None:
        number = int(f["graph"])
        self.judge("role-change", self.active, where, f"runs transition {number}, but is not active")
        self.judge("over", not self.running, where, f"{number} begins before {self.graph} is over")
        self.judge("numbered", number > self.highest, where, f"{number} comes after {self.highest}")
        if number <= self.last:
            self.happens("numbered-again", where, f"{number}, but had {self.last} before")
        self.graph, self.running, self.highest = number, True, max(self.highest, number)
        self.ordered, self.ended, self.lost = {}, set(), set()
        self.judge("answer-taken", self.c.state == "S_TRANSITION_ENGINE", where, f"begins {number} in {self.c.state}")
        if self.redundant:
            self.happens("outdated-transition", where, f"{number}")
        self.redundant = False

    def on_te_redundant(self, f: dict[str, str], where: str) -> None:
        self.redundant = True

    def on_fsa_input(self, f: dict[str, str], where: str) -> None:
        self.redundant = False

    def waiting(self) -> list[int]:
        return [n for n, o in self.ordered.items() if o.waits and n not in self.ended]

    def on_te_complete(self, f: dict[str, str], where: str) -> None:
        number, waiting = int(f["graph"]), self.waiting()  # it may find so again
        self.judge("over", number == self.graph, where, f"{number} is over, but {self.graph} was the last")
        self.judge("over", not waiting, where, f"{number} is over, but {waiting} did not end")
        self.running = False

    def fires(self, action: int, where: str) -> None:
        self.judge("role-change", self.active, where, f"orders {action}, but is not active")
        self.judge("ordered", self.running and self.c.state not in NO_GRAPH, where,
                   f"orders {action} in {self.c.state}, running: {self.running}")
        self.judge("ordered", action not in self.ordered, where, f"orders {action} again")

    def on_action_ordered(self, f: dict[str, str], where: str) -> None:
        action = int(f["action"])
        self.fires(action, where)
        if self.c.state == "S_ELECTION":
            self.happens("ordered-in-election", where, f["key"])
        self.ordered[action] = Order(f["key"], f["node"], self.c.now, where, not f["no_wait"])

    def on_pseudo_done(self, f: dict[str, str], where: str) -> None:
        action = int(f["action"])
        self.fires(action, where)
        self.ordered[action] = Order(f["key"], "", self.c.now, where, False)

    def ends(self, prop: str, action: int, f: dict[str, str], where: str) -> None:
        """An action of the transition ends: by its result, or as the DC gives it up."""
        order = self.ordered.get(action)
        if action in self.lost:
            self.happens("ended-after-loss", where, f["key"])
        self.judge(prop, order is not None and (action not in self.ended or action in self.lost), where,
                   f"{action} ends, which was {'not ordered' if order is None else 'over'}")
        self.ended.add(action)
        self.lost.discard(action)
        if order is None:
            return
        # the results of an anonymous clone name no instance
        key = order.key if INSTANCE.search(f["key"]) else INSTANCE.sub("_", order.key)
        if key != f["key"] or f["node"] not in (order.node, "unknown node"):
            self.happens("ended-by-another", where, f"{order.key} on {order.node} ends by {f['key']} on {f['node']}")

    def on_event_confirmed(self, f: dict[str, str], where: str) -> None:
        self.judge("result-matched", self.running and int(f["graph"]) == self.graph, where,
                   f"a result of {f['graph']} in {self.graph}, running: {self.running}")
        self.ends("result-matched", int(f["action"]), f, where)

    def on_event_invalid(self, f: dict[str, str], where: str) -> None:
        """A refusal: the line does not say whether it ended an action."""
        action = int(f["action"])
        if self.running and int(f["graph"]) == self.graph:
            if action in self.lost:
                self.happens("ended-after-loss", where, f["key"])
                self.lost.discard(action)
            elif action in self.waiting():
                self.ended.add(action)
        self.c.report.open["result-matched"] += 1

    def on_event_other(self, f: dict[str, str], where: str) -> None:
        now = self.running and int(f["graph"]) == self.graph
        why = f["why"]
        if why == "arrived really late":
            self.judge("result-matched", int(f["graph"]) != self.graph, where, f"{f['graph']} is the last")
        elif why == "arrived late":
            self.judge("result-matched", int(f["graph"]) == self.graph and not self.running, where,
                       f"{f['graph']}, but {self.graph} is the last, running: {self.running}")
        elif why == "arrived after initial scheduling":
            self.judge("result-matched", not now, where, f"{f['graph']} runs")
        else:  # of another DC, of a client, or of an action that the transition does not have
            self.c.report.open["result-matched"] += 1

    def on_te_aborted(self, f: dict[str, str], where: str) -> None:
        self.judge("aborted", self.c.state not in NO_GRAPH, where, f"aborts in {self.c.state}")
        self.judge("aborted", (f["complete"] == "false") == self.running, where,
                   f"complete={f['complete']}, running: {self.running}")
        if self.graph is not None:
            self.judge("aborted", int(f["graph"]) == self.graph, where, f"aborts {f['graph']}, not {self.graph}")
        if self.late is not None:
            self.judge("time-up", f["text"] == "Action lost", where, f"aborts by {f['text']}, not the lost action")
            self.late = None

    def on_te_abort_suppressed(self, f: dict[str, str], where: str) -> None:
        self.judge("aborted", f["state"] == self.c.state and f["state"] in NO_GRAPH, where,
                   f"aborts nothing in {f['state']}, state {self.c.state}")

    def on_time_up(self, f: dict[str, str], where: str) -> None:
        self.judge("time-up", self.running, where, "gives up an action, but nothing runs")
        due = [n for n in self.waiting() if self.ordered[n].node == f["node"]
               and self.c.now - self.ordered[n].t >= int(f["ms"]) - LAG]
        self.judge("time-up", bool(due), where, f"no action on {f['node']} waits for {f['ms']} ms")
        if due:
            self.ended.add(min(due, key=lambda n: self.ordered[n].t))
        self.late = where

    def on_action_offline(self, f: dict[str, str], where: str) -> None:
        action, order = int(f["action"]), self.ordered.get(int(f["action"]))
        self.judge("node-lost", order is not None and action not in self.ended, where,
                   f"gives up {action} as ordered, which was {'not' if order is None else 'over'}")
        self.ended.add(action)
        self.lost.add(action)

    def on_action_unordered(self, f: dict[str, str], where: str) -> None:
        self.judge("node-lost", int(f["action"]) not in self.ordered, where, f"{f['action']} was ordered")
        self.ended.add(int(f["action"]))

    # the node

    def on_agent_asked(self, f: dict[str, str], where: str) -> None:
        self.asked.append(f["rsc"])

    def on_op_requested(self, f: dict[str, str], where: str) -> None:
        task, rsc = f["key_task"], f["rsc"]
        if task == "start":
            self.judge("order-taken", rsc in self.asked, where, f"{task} of {rsc}, whose agent was not asked")
        if rsc in self.asked and task != "stop":  # which may overtake what waits for the agent
            self.asked.remove(rsc)
        self.taken = Taken(task, f"{f['key_rsc']}_{task}_{f['interval']}", f["name"], where)

    def begins(self, taken: Taken, refused: bool, shutdown: bool = False) -> None:
        self.taken = None
        due = taken.task != "stop" and self.c.state not in CARRIES_OUT or taken.task == "start" and shutdown
        self.judge("order-taken", refused == due, taken.where,
                   f"{'refuses' if refused else 'carries out'} {taken.key} in {self.c.state}")
        if not refused:
            self.underway[taken.key] = taken
            if self.joined is not None:
                self.c.begun.append(Begun(taken.key, taken.name.rpartition(":")[2], self.joined, taken.where))

    def on_op_refused(self, f: dict[str, str], where: str) -> None:
        if self.taken is None:
            self.judge("order-taken", False, where, "refuses what it did not get")
            return
        self.judge("order-taken", f["state"] == self.c.state, where, f"in {f['state']}, not {self.c.state}")
        self.begins(self.taken, True, f["shutdown"] == "true")

    def on_op_pending(self, f: dict[str, str], where: str) -> None:
        taken = self.taken
        begun = None if taken is None else taken.key.rpartition("_")[0]
        self.judge("reported", begun == f"{f['rsc']}_{f['task']}", where,
                   f"records {f['task']} of {f['rsc']} as begun, not {taken.key if taken else 'any'}")
        if taken is not None:
            self.begins(taken, False)

    def on_op_result(self, f: dict[str, str], where: str) -> None:
        m = RESULT.fullmatch(f["text"])
        if m is None:
            self.judge("reported", False, where, f"cannot read {f['text']!r}")
            return
        self.underway.pop(m["key"], None)

    def on_verdict_confirmed(self, f: dict[str, str], where: str) -> None:
        self.joined = f["dc"]
        # a repeated check is under way for good
        for key, taken in self.underway.items():
            if key.endswith("_0"):
                self.happens("join-underway", where, f"{key}, begun at {taken.where}, joins {f['dc']}")
        for rsc in self.asked:
            self.happens("join-underway", where, f"an order for {rsc} that waits for its agent, joins {f['dc']}")


def names(controllers: Iterable[Controller], report: Report) -> None:
    """Judge that no two processes have one name, and find what was begun for a DC before the last."""
    controllers = list(controllers)
    owners: dict[str, tuple[str, int]] = {}
    for c in controllers:
        for uuid, process, where in c.named:
            owner = owners.setdefault(uuid, (c.node, process))
            report.judge("numbered", owner == (c.node, process), where, f"{uuid} is the name of {owner[0]}")
    for c in controllers:
        for key, uuid, joined, where in c.begun:
            if uuid in owners and owners[uuid][0] != joined:
                report.happened["begun-for-earlier-dc"].append(
                    f"{where}: {key} for {owners[uuid][0]}, but joined {joined}")
