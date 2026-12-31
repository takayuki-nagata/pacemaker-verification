# SPDX-License-Identifier: GPL-2.0-or-later
"""The part of testbed/design_controld.py that checks what the controllers do on the requests of clients:
to erase the history of a resource, and to forget a node. Its docstring says what the checks see."""

from __future__ import annotations

import re
from collections import Counter
from typing import TYPE_CHECKING, NamedTuple

if TYPE_CHECKING:
    from testbed.design_controld import Controller

PROPERTIES = ("erase-taken", "erased-result", "unregistered", "erase-seen", "forget")
SITUATIONS = ("erase-waits", "erased-underway", "registered-anew", "begun-unregistered")
KINDS = frozenset((
    "erase-executor", "erase-pending", "erase-answered", "erase-marked", "erase-complete", "erase-all",
    "result-unrecorded", "result-unrecordable", "op-unstarted", "node-forgotten", "node-kept"))
RAISED = {("I_FAIL", "do_lrm_rsc_op")}
# the lines at which what the controller does at one go is over
OVER = KINDS | {"fsa-input", "op-requested"}
DC = "tengine"  # the DC's transition, as it asks for an erasure
UNKNOWN = "19"  # ENODEV: the executor does not have the resource
KEY = re.compile(r"(?P<rsc>.+?)_(?:migrate_to|migrate_from|[^_]+)_\d+")  # the name of an operation


def resource(key: str) -> str:
    """The resource of an operation."""
    m = KEY.fullmatch(key)
    return key if m is None else m["rsc"]


class Due(NamedTuple):
    """What has to come next: the property, the kind of the line, its resource, and where that arose."""

    prop: str
    kind: str
    rsc: str
    where: str


class Clients:
    """The requests of clients as one process of a controller sees them."""

    def __init__(self, controller: Controller) -> None:
        self.c = controller
        self.waiting: Counter[str] = Counter()  # by resource, the requests that are not answered yet
        self.dropped: set[str] = set()  # the resources that it had the executor drop at some time
        self.repeated: set[str] = set()  # those with a repeated operation, which it ordered at some time
        # whether the node had a controller before, whose operations and erasures the executor may still have
        # (the first process is counted twice, as it is before and after the line of its directory)
        self.later = controller.processes > 2
        self.due: Due | None = None
        self.taken: str | None = None  # the resource that it just dropped on a request
        self.all = False  # whether it erases all that the node has, which no property is about
        self.answering: tuple[str, str] | None = None  # the resource whose waiting requests are due answers, and where

    def judge(self, prop: str, ok: bool, where: str, what: str) -> None:
        self.c.judge(prop, ok, where, what)

    def happens(self, situation: str, where: str, what: str) -> None:
        self.c.report.happened[situation].append(f"{where}: {what}")

    def end(self) -> list[str]:
        """The process logs nothing more: the properties of what it had still to do."""
        return ([self.due.prop] if self.due is not None else []) + ["erase-taken"] * self.waiting.total()

    def underway(self, rsc: str) -> list[str]:
        """The operations on the resource whose (first) results it has not taken."""
        taken = self.c.orders.taken
        keys = [*self.c.orders.underway, *([] if taken is None else [taken.key])]
        return [k for k in keys if resource(k) == rsc]

    def once(self, rsc: str) -> list[str]:
        """Those that are not repeated."""
        return [k for k in self.underway(rsc) if k.endswith("_0")]

    def had_dropped(self, prop: str, rsc: str, where: str, what: str) -> None:
        """Judge that the resource was dropped, which a controller before this one may have done."""
        if rsc not in self.dropped and self.later:
            self.c.report.open[prop] += 1
        else:
            self.judge(prop, rsc in self.dropped, where, what)

    def answered(self) -> None:
        """The answers to the requests that waited are over."""
        if self.answering is not None:
            (rsc, since), self.answering = self.answering, None
            self.judge("erase-taken", not self.waiting[rsc], since,
                       f"{self.waiting[rsc]} earlier requests to erase {rsc} are not answered")

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        if kind not in OVER:
            return
        if self.due is not None:
            due, self.due = self.due, None
            self.judge(due.prop, (kind, f.get("rsc")) == (due.kind, due.rsc), due.where,
                       f"no {due.kind} of {due.rsc} follows, but {kind}")
        if self.all and kind == "erase-pending":
            self.answering = None
        if kind not in ("erase-answered", "erase-marked"):
            self.answered()
        if self.taken is not None and kind not in ("erase-pending", "erase-answered"):
            self.judge("erase-taken", False, where, f"{kind} follows as {self.taken} was dropped")
            self.taken = None
        if self.all and kind not in ("erase-executor", "erase-pending", "erase-answered", "erase-marked"):
            self.all = False
        handler = getattr(self, "on_" + kind.replace("-", "_"), None)
        if handler is not None:
            handler(f, where)

    def on_erase_all(self, f: dict[str, str], where: str) -> None:
        self.all = True

    def on_erase_executor(self, f: dict[str, str], where: str) -> None:
        self.dropped.add(f["rsc"])
        if self.all:  # which has no request, and answers those that wait
            self.answering = (f["rsc"], where)
        else:
            self.taken = f["rsc"]

    def on_erase_pending(self, f: dict[str, str], where: str) -> None:
        rsc, taken, self.taken = f["rsc"], self.taken, None
        if self.all:
            return
        self.judge("erase-taken", taken == rsc, where, f"waits to erase {rsc}, but dropped {taken}")
        # a later run of a repeated operation counts for a fence device
        if not self.underway(rsc) and (rsc in self.repeated or self.later):
            self.c.report.open["erase-taken"] += 1
        else:
            self.judge("erase-taken", bool(self.underway(rsc)), where,
                       f"waits to erase {rsc}, but nothing is under way")
        self.waiting[rsc] += 1
        self.happens("erase-waits", where, f"{rsc}, for {', '.join(self.underway(rsc)) or 'what is not known'}")

    def on_erase_answered(self, f: dict[str, str], where: str) -> None:
        rsc, taken, self.taken = f["rsc"], self.taken, None
        if f["sys"] != DC:
            self.due = Due("erase-seen", "erase-marked", rsc, where)
        waited = self.answering is not None and self.answering[0] == rsc and self.waiting[rsc] > 0
        if self.once(rsc) and not f["not"] and (self.all or not waited):  # once for the requests answered together
            self.happens("erased-underway", where, f"{rsc}, with {', '.join(self.once(rsc))}")
        if waited:
            self.waiting[rsc] -= 1
            return
        self.answered()
        if taken is None:  # the executor did not have it
            self.judge("erase-taken", not f["not"], where, f"tells that {rsc} was not deleted, which was not dropped")
        else:
            self.judge("erase-taken", taken == rsc, where, f"answers for {rsc}, but dropped {taken}")
            if self.once(rsc):  # its end may be on its way
                self.c.report.open["erase-taken"] += 1
        self.answering = (rsc, where)

    def on_erase_marked(self, f: dict[str, str], where: str) -> None:
        self.judge("erase-seen", f["sys"] != DC, where, f"sets the mark as the DC had {f['rsc']} erased")

    def on_result_unrecorded(self, f: dict[str, str], where: str) -> None:
        rsc = resource(f["key"])
        self.had_dropped("erased-result", rsc, where, f"does not record {f['key']}, but dropped no {rsc}")
        self.due = Due("erased-result", "erase-complete", rsc, where)

    def on_result_unrecordable(self, f: dict[str, str], where: str) -> None:
        rsc = resource(f["key"])
        self.had_dropped("erased-result", rsc, where, f"cannot record {f['key']}, but dropped no {rsc}")

    def on_erase_complete(self, f: dict[str, str], where: str) -> None:
        rsc = f["rsc"]
        self.had_dropped("erased-result", rsc, where, f"erases {rsc}, which it did not have dropped")
        if self.once(rsc):
            self.happens("erased-underway", where, f"{rsc}, with {', '.join(self.once(rsc))}")
        self.answering = (rsc, where)

    def on_op_requested(self, f: dict[str, str], where: str) -> None:
        if f["interval"] != "0":
            self.repeated.add(f["rsc"])
        if self.waiting[f["rsc"]]:
            self.happens("registered-anew", where, f"{f['rsc']}, whose erasure waits")

    def on_op_unstarted(self, f: dict[str, str], where: str) -> None:
        if f["rc"] != UNKNOWN:  # any error has it fail
            self.c.report.open["unregistered"] += 1
            self.c.expect("I_FAIL", "do_lrm_rsc_op", where)
            return
        self.had_dropped("unregistered", f["rsc"], where, f"the executor lacks {f['rsc']}")
        self.happens("begun-unregistered", where, f"{f['task']} of {f['rsc']}")
        self.c.expect("I_FAIL", "do_lrm_rsc_op", where, "unregistered")

    def named(self, f: dict[str, str]) -> str | None:
        """The node that a request names, if by its name."""
        what, _, value = f["criterion"].partition("=")
        return value if what == "uname" else None

    def on_node_forgotten(self, f: dict[str, str], where: str) -> None:
        node = self.named(f)
        if node is None:
            self.c.report.open["forget"] += 1
            return
        self.judge("forget", not self.c.member(node), where, f"forgets {node}, which is active")

    def on_node_kept(self, f: dict[str, str], where: str) -> None:
        """No node was forgotten: the one that is named is active, or was not known."""
        self.c.report.open["forget"] += 1
