# SPDX-License-Identifier: GPL-2.0-or-later
"""The part of testbed/design_controld.py that checks what the controllers make of the fencing of a node: of the
answers of the fencer, of its news and of its failures. Its docstring says what the checks see."""

from __future__ import annotations

from collections import Counter
from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING:
    from testbed.design_controld import Controller

PROPERTIES = ("fence-answered", "fence-news", "fenced-written", "cleanup", "fence-counted", "fence-failed",
              "down-expected")
SITUATIONS = ("fenced-back", "listed-back", "fenced-unrecorded", "fencing-given-up", "fencing-taken-for-own")
KINDS = frozenset((
    "fence-requested", "fence-told", "fence-outdated", "fence-succeeded", "fence-failed", "fence-retried",
    "fence-limit",
    "fenced-recorded", "fenced-cleanup", "fenced-purged", "fenced-self", "fenced-external",
    "fenced-dc", "fenced-maybe-dc", "state-deleted", "te-ended"))
ABORTS = ("te-aborted", "te-abort-suppressed")
ALL = "all state for node "  # what is deleted of a node that was fenced
CONTROLLER = "pacemaker-controld."  # the name of a controller that asks for a fencing, before its process number


class Due(NamedTuple):
    """A line that has to come next: the property, its kinds, its node ("" for any), where that arose, and whether
    it is sure to come."""

    prop: str
    kinds: tuple[str, ...]
    node: str
    where: str
    sure: bool = True


class Request(NamedTuple):
    """A fencing that the DC asked for."""

    node: str
    unfences: bool


class Fencing:
    """The fencing of nodes as one process of a controller sees it."""

    def __init__(self, controller: Controller) -> None:
        self.c = controller
        self.due: list[Due] = []  # what has to come next, in order
        self.nested = False  # whether something else is done first, for the line that is due
        self.seen: set[str] = set()  # the nodes that it knows
        # the DC
        self.asked: dict[int, Request] = {}  # of its last transition, by the number of the action
        self.answered: set[str] = set()  # the nodes for which one of these was answered with a success
        self.own: set[str] = set()  # the nodes whose fencing it ever asked for
        self.out: set[str] = set()  # the nodes that it asked to be fenced, or that left, and that are not back
        self.back: set[str] = set()  # those of them that came back
        self.leaving: str | None = None  # the node whose controller just left
        self.again: list[bool] = []  # for each failure in its last transition, whether another is to follow
        self.name: str | None = None  # the name by which it asks the fencer
        # any node
        self.failures: Counter[str] = Counter()
        self.forgot = False  # whether a node was forgotten, of which the line may not tell the name
        self.listed: list[str] = []  # those to record if it becomes the DC
        # where it became the DC or joined one, as long as it deals with these, and the lines that do
        self.settles: tuple[str, tuple[str, ...]] | None = None
        self.external: tuple[str, str, str, str] | None = None  # the client, its node, the target and where

    def judge(self, prop: str, ok: bool, where: str, what: str) -> None:
        self.c.judge(prop, ok, where, what)

    def happens(self, situation: str, where: str, what: str) -> None:
        self.c.report.happened[situation].append(f"{where}: {what}")

    def end(self) -> list[str]:
        """The process logs nothing more: the properties of what it had still to do."""
        return ([d.prop for d in self.due] + ["cleanup"] * (self.settles is not None)
                + ["fence-news"] * (self.external is not None))

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        if not self.passes(kind, f):
            self.follows(kind, f, where)
        if kind not in ("down-expected", "down-unexpected", "state-deleted"):  # of its attributes, as it leaves
            self.leaving = None
        handler = getattr(self, "on_" + kind.replace("-", "_"), None)
        if handler is not None:
            handler(f, where)

    def passes(self, kind: str, f: dict[str, str]) -> bool:
        """Whether the line is of something that the controller does before the one that is due: before it records
        a node that it does not take for lost yet, it does all that the loss brings about."""
        due = self.due[0] if self.due else None
        if due is None:
            return False
        if "fenced-recorded" in due.kinds and f.get("node") == due.node and (
                kind == "controller-node" and f["state"] != "member"
                or kind == "controller-peer" and f["change"] == "no longer"):
            self.nested = True
        if kind == "fsa-input" or kind in due.kinds or kind in KINDS - {"state-deleted"}:
            self.nested = False
        return self.nested

    def follows(self, kind: str, f: dict[str, str], where: str) -> None:
        """Judge the line by what had to come next."""
        node = f["what"].removeprefix(ALL) if kind == "state-deleted" else f.get("node")
        if self.due:
            due = self.due.pop(0)
            ok = kind in due.kinds and due.node in ("", node)
            if ok or due.sure:
                self.judge(due.prop, ok, due.where,
                           f"no {due.kinds[0]} of {due.node or 'any node'} follows, but {kind}")
            else:
                self.c.report.open[due.prop] += 1
                self.external = None
            if not ok:
                self.due.clear()
        elif kind == "fenced-recorded":
            self.judge("fenced-written", False, where, f"records {f['node']}, which nothing said was fenced")
        elif kind == "state-deleted" and f["what"].startswith(ALL):
            self.judge("fenced-written", False, where, f"deletes the state of {node}, which it does not record")
        if self.external is not None and kind not in ("fenced-recorded", "state-deleted"):
            self.outsider(kind == "fenced-external")
        elif kind == "fenced-external":
            self.judge("fence-news", False, where, f"minds a fencing of {f['node']} of which it had no news")
        if self.settles is not None and kind not in self.settles[1]:
            self.judge("cleanup", not self.listed, self.settles[0], f"{', '.join(self.listed)} is still remembered")
            self.listed, self.settles = [], None

    def records(self, prop: str, node: str, where: str, sure: bool = True) -> None:
        """The controller is to record next that the node was fenced."""
        self.due += [Due(prop, ("fenced-recorded",), node, where, sure),
                     Due("fenced-written", ("state-deleted",), node, where)]

    # the nodes

    def goes(self, node: str) -> None:
        self.seen.add(node)
        self.out.add(node)
        self.back.discard(node)

    def returns(self, node: str) -> None:
        self.seen.add(node)
        if node in self.out:
            self.out.discard(node)
            self.back.add(node)

    def on_controller_node(self, f: dict[str, str], where: str) -> None:
        if f["type"] == "Cluster" and f["state"] == "member":
            self.returns(f["node"])
            self.listed = [n for n in self.listed if n != f["node"]]
        elif f["type"] == "Cluster":
            self.seen.add(f["node"])

    def on_controller_peer(self, f: dict[str, str], where: str) -> None:
        if f["change"] == "now":
            self.returns(f["node"])
        else:
            self.goes(f["node"])
            self.leaving = f["node"]

    def on_node_forgotten(self, f: dict[str, str], where: str) -> None:
        self.forgot = True  # also its number, which is 0 now
        self.seen.clear()
        self.c.report.open["fence-counted"] += 1

    # the DC's requests and the answers

    def on_te_runs(self, f: dict[str, str], where: str) -> None:
        self.asked, self.answered, self.again = {}, set(), []

    def on_fence_requested(self, f: dict[str, str], where: str) -> None:
        self.judge("fence-answered", self.c.dc, where, f"has {f['node']} fenced, but is not the DC")
        self.asked[int(f["action"])] = Request(f["node"], f["type"] == "on")
        self.own.add(f["node"])
        self.goes(f["node"])
        self.answered.discard(f["node"])

    def counts(self, f: dict[str, str], where: str) -> Request | None:
        """The request that an answer is for, which has to be one of the transition that runs."""
        found = next((r for r in self.asked.values() if r.node == f["node"]), None)
        self.judge("fence-answered", self.c.dc and self.c.orders.running and found is not None, where,
                   f"takes an answer for {f['node']}: DC {self.c.dc}, running {self.c.orders.running}, "
                   f"{'asked' if found else 'not asked'}")
        return found

    def on_fence_succeeded(self, f: dict[str, str], where: str) -> None:
        request = self.counts(f, where)
        self.failures[f["node"]] = 0
        if f["node"] in self.answered:  # the DC may have taken it for done
            self.c.report.open["fence-answered"] += 1
        elif request is None or not request.unfences:
            self.records("fence-answered", f["node"], where)
        self.answered.add(f["node"])

    def on_fence_failed(self, f: dict[str, str], where: str) -> None:
        self.counts(f, where)
        self.failures[f["node"]] += 1
        self.again.append(False)
        self.happens("fencing-given-up", where, f"{f['node']}: {f['reason']}")
        self.due.append(Due("fence-failed", ABORTS, "", where))

    def on_fence_retried(self, f: dict[str, str], where: str) -> None:
        self.counts(f, where)
        self.failures[f["node"]] += 1
        self.again.append(True)
        self.due.append(Due("fence-failed", ("fence-limit", *ABORTS), "", where))

    def on_te_abort_suppressed(self, f: dict[str, str], where: str) -> None:
        self.again = []  # nothing is to follow

    def on_te_ended(self, f: dict[str, str], where: str) -> None:
        """What follows the transition: the largest of what its aborts asked for."""
        again, self.again = self.again, []
        if not again:
            return
        if not any(again) and f["next"] in ("restart", "shutdown"):  # for something else
            self.c.report.open["fence-failed"] += 1
        else:
            self.judge("fence-failed", f["next"] in (("restart", "shutdown") if any(again) else ("stop",)), where,
                       f"{f['next']} follows, but another transition is {'' if any(again) else 'not '}to")

    def on_fence_limit(self, f: dict[str, str], where: str) -> None:
        self.again[-1:] = [False]
        count = self.failures[f["node"]]
        if self.forgot:
            self.c.report.open["fence-counted"] += 1
        else:
            self.judge("fence-counted", int(f["count"]) == count, where,
                       f"counts {f['count']} for {f['node']}, not {count}")
        self.happens("fencing-given-up", where, f"{f['node']}: {f['count']} failures")
        self.due.append(Due("fence-failed", ABORTS, "", where))

    def on_fence_outdated(self, f: dict[str, str], where: str) -> None:
        orders = self.c.orders
        self.judge("fence-answered", self.c.dc and (f["complete"] == "true" or f["uuid"] != f["ours"]
                                                    or f["graph"] != f["current"]), where,
                   f"drops an answer for {f['graph']} in {f['current']}, DC: {self.c.dc}")
        if orders.graph is not None:
            now = (int(f["current"]), f["complete"] == "false")
            self.judge("fence-answered", now == (orders.graph, orders.running), where,
                       f"is in {f['current']}, complete={f['complete']}, but in {orders.graph}, "
                              f"running: {orders.running}")

    def on_fence_told(self, f: dict[str, str], where: str) -> None:
        self.judge("fence-answered", not self.c.dc, where, "drops an answer, but is the DC")

    # the news

    def on_fenced(self, f: dict[str, str], where: str) -> None:
        node = f["target"]
        if f["not"]:
            self.failures[node] += not self.c.dc
            return
        self.judge("fence-news", node != self.c.node, where, "goes on after its own fencing")
        known = node in self.seen  # else it may know it from the CIB
        if self.c.dc:
            self.external = (f["client"], f["origin"], node, where)
            self.records("fence-news", node, where, known)
            return
        self.failures[node] = 0
        if self.c.known in (None, node):
            kind = "fenced-maybe-dc" if self.c.known is None else "fenced-dc"
            self.due.append(Due("fence-news", (kind,), node, where, known))
            if f["executioner"] == self.c.node:
                self.records("fence-news", node, where)
        elif not self.c.member(self.c.known):
            self.happens("fenced-unrecorded", where, f"{node}, as the DC {self.c.known} is gone")

    def outsider(self, minded: bool) -> None:
        """The DC has recorded news, and minds now that it did not ask for this fencing, or does not."""
        assert self.external is not None
        (client, origin, node, where), self.external = self.external, None
        mine = client.startswith(CONTROLLER) and origin == self.c.node and node in self.own
        if not client.startswith(CONTROLLER) or mine:
            if mine and minded and self.name != client:  # an earlier process of the node may have asked
                self.c.report.open["fence-news"] += 1
                return
            self.judge("fence-news", minded != mine, where, f"{client}@{origin} had {node} fenced, minded: {minded}")
            self.name = client if mine else self.name
            return
        self.c.report.open["fence-news"] += 1  # its name may be the same
        if not minded:
            self.happens("fencing-taken-for-own", where, f"{node}, by {client}@{origin}")

    def on_fenced_self(self, f: dict[str, str], where: str) -> None:
        self.judge("fence-news", True, where, "")

    def on_fenced_dc(self, f: dict[str, str], where: str) -> None:
        self.judge("fence-news", self.c.known in (None, f["node"]), where,
                   f"takes {f['node']} for the DC, which is {self.c.known}")
        self.listed.append(f["node"])
        if f["node"] in self.back:
            self.happens("listed-back", where, f["node"])

    def on_fenced_maybe_dc(self, f: dict[str, str], where: str) -> None:
        self.on_fenced_dc(f, where)

    # what it records

    def on_fenced_recorded(self, f: dict[str, str], where: str) -> None:
        node = f["node"]
        if node in self.back:
            self.happens("fenced-back", where, f"{node}, whose phase is {' or '.join(sorted(self.c.join.phase(node)))}")
            self.back.discard(node)  # the same fencing may be recorded twice
        self.seen.add(node)
        self.nested = int(f["call"]) < 0  # the CIB refused it at once, which aborts the transition

    def on_dc_takeover(self, f: dict[str, str], where: str) -> None:
        if self.listed:
            self.settles = (where, ("fenced-cleanup", "fenced-recorded", "state-deleted"))

    def on_fenced_cleanup(self, f: dict[str, str], where: str) -> None:
        self.judge("cleanup", self.settles is not None and f["node"] in self.listed[:1], where,
                   f"records {f['node']}, but remembers {self.listed}")
        if f["node"] in self.listed:
            self.listed.remove(f["node"])
        self.records("cleanup", f["node"], where, not self.forgot)  # its ID may be lost

    def on_fenced_purged(self, f: dict[str, str], where: str) -> None:
        self.judge("cleanup", self.settles is not None and f["node"] in self.listed[:1], where,
                   f"forgets {f['node']} in {self.c.state}, but remembers {self.listed}")
        self.listed = self.listed[1:]

    def on_fsa_transition(self, f: dict[str, str], where: str) -> None:
        if f["to"] == "S_NOT_DC" and self.listed:
            self.settles = (where, ("fenced-purged",))

    # the loss of a node that is being fenced

    def on_down_expected(self, f: dict[str, str], where: str) -> None:
        request = self.asked.get(int(f["action"]))
        if f["key"].startswith("stonith-"):
            self.judge("down-expected", request is not None and self.leaving in (None, request.node), where,
                       f"expects by {f['key']} that {self.leaving or f['node']} is down, which was not asked for")
        self.leaving = None

    def on_down_unexpected(self, f: dict[str, str], where: str) -> None:
        if self.leaving is not None:
            asked = self.leaving in {r.node for r in self.asked.values() if not r.unfences}
            self.judge("down-expected", not asked, where, f"does not expect {self.leaving} to be down")
            self.leaving = None
