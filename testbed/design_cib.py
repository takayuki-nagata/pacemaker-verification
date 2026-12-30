# SPDX-License-Identifier: GPL-2.0-or-later
"""Check runs of the test bed against the design properties of the replicated CIB
(PcmkVerif/Model/Cib/Design.lean), straight from the logs: no model takes part, and the
reducer of trace validation (testbed/reduce_cib.py) does not either.

    python3 -I testbed/design_cib.py RUN_DIR...

prints, as JSON, for every property how many lines it judged (`judged`), how many it left open
because the log does not tell (`open`) and the violations; the exit status is 1 when there is one.

A property is judged per process of a daemon: a CIB manager's from the line in which it changes
to its directory (a container's process may have the pid of the one before it), a
controller's from that line too. The checks see less than the properties say:

    version-kept      the version after each request, against the one before
    counted           a modify or delete that succeeds: the count, by whether its patchset
                      names the configuration section
    commit-counted    a commit, in the same way; open after a refused replacement, since the
                      commit may then count moves that no request made (finding F-0014)
    failure-keeps     the version only: not the contents, which the log does not show, nor
                      a replacement that is logged as taken and then refused
    missing           a delete succeeds, a modify fails only as its element is missing
    replaced          a replacement is taken when not lower than the version before, else refused,
                      and a copy (a replacement for a controller, crmd) leaves the version it
                      came with; open for one of a section or a client, which count on, and
                      for a copy after a digest, which names no client
    write-pending     a write follows every commit, replacement, upgrade and change of the
                      configuration within WRITE ms, of which a silence of the process counts for
                      at most SILENCE (it may be stopped; open when its log ends before), and
                      every write has such a cause since the write before it, or the one before
                      that was under way; open once a write has failed with an exit code, as
                      none follows
    written           a write has the admin_epoch and epoch of a version the process held since the
                      write before it
    started           the first write of a process has the version that the node wrote last, or,
                      when that was within WRITE ms (counted alike) of the process's end, the one
                      before (the line comes before the file is put in place)
    digest-copy       a digest that a primary finds to differ: from its own, which is the one that it
                      logged last as it answered its own request (its CIB did not change since),
                      with the version it holds, and the peer's is one that the peer logged with that
                      version as it answered; open when its own is not in the log. Not that a
                      primary finds each digest that differs, as an answer that it ignores is not
                      logged, nor that it sends the copy
    best-offer        whether an accepted request is logged as the first, a better one (and than
                      whose) or another; that a request logged as neither should have been the
                      best is not seen, as the line has no version
    offer-version     the version of the best offer, where the DC logs it, against the one that the
                      CIB manager of the node held when the node answered (the answers of the node
                      to this join in the second that the request's reference has, or REFERENCE ms
                      before it, and before the DC accepted it); open when that log does not tell
                      the version or the answers differ in it, and when the node held the offered
                      version less than READ ms before, as it reads the version a little before
                      the line of its answer
    finalized         the node whose CIB a finalized join asks for
    table             the state each input of TABLE leads to, and a new round before the next end
                      of the offers where the table has one; not the inputs that leave the state,
                      which are not logged, nor the other actions
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
from typing import Any, NamedTuple

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import logcat  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402

PROPERTIES = ("version-kept", "counted", "commit-counted", "failure-keeps", "missing", "replaced",
              "write-pending", "written", "started", "digest-copy", "best-offer", "offer-version",
              "finalized", "table")
MODIFY, DELETE, COMMIT, UPGRADE = "cib_modify", "cib_delete", "cib_commit_transact", "cib_upgrade"
MISSING = "-6"  # -ENXIO, "No such device or address"
CONFIGURATION = "/cib/configuration"
# How long (ms) a write to disk may take to be logged after its cause, and how much of a silence of
# the process counts for that.
WRITE, SILENCE = 5000, 1000
# How long (ms) before the line of its answer to an offer of a join a node may have read its version,
# and how long after that line the reference of the answer may be made.
READ, REFERENCE = 1000, 100

IDLE, ELECTION, INTEGRATION, FINALIZE, NOT_DC, POLICY, RELEASE, PENDING, TRANSITION, RECOVERY = (
    "S_IDLE", "S_ELECTION", "S_INTEGRATION", "S_FINALIZE_JOIN", "S_NOT_DC", "S_POLICY_ENGINE",
    "S_RELEASE_DC", "S_PENDING", "S_TRANSITION_ENGINE", "S_RECOVERY")
STATES = (IDLE, ELECTION, INTEGRATION, FINALIZE, NOT_DC, POLICY, RELEASE, PENDING, TRANSITION,
          RECOVERY)
ALL, ONE, PROCESS, END, NONE = "offerAll", "offerOne", "processRequest", "finalize", "none"


def _table() -> dict[tuple[str, str], tuple[str, str]]:
    """The table `designTable` of the Lean module: (state, input) -> (state, join action)."""
    stays = {s: (s, NONE) for s in STATES}
    offers = dict.fromkeys((IDLE, INTEGRATION, FINALIZE, POLICY, TRANSITION), (INTEGRATION, ONE))
    rounds = dict.fromkeys((ELECTION, INTEGRATION, FINALIZE), (INTEGRATION, ALL))
    joins = dict.fromkeys((IDLE, NOT_DC, POLICY, TRANSITION), (INTEGRATION, NONE))
    lost = {PENDING: (RECOVERY, NONE)}
    rows = {
        "I_NODE_JOIN": stays | offers,
        "I_JOIN_REQUEST": stays | offers | {INTEGRATION: (INTEGRATION, PROCESS)},
        "I_ELECTION": {s: (s if s in (RELEASE, RECOVERY) else ELECTION, NONE) for s in STATES},
        "I_ELECTION_DC": stays | rounds | joins,
        "I_INTEGRATED": stays | lost | {INTEGRATION: (FINALIZE, END)},
        "I_FINALIZED": stays | lost | {FINALIZE: (POLICY, NONE)},
        "I_RELEASE_DC": {s: (s if s in (NOT_DC, PENDING, RECOVERY) else RELEASE, NONE) for s in STATES},
    }
    return {(s, i): to for i, row in rows.items() for s, to in row.items()}


TABLE = _table()

Version = tuple[int, int, int]
Digest = tuple[str, Version]


def version(f: dict[str, str], prefix: str = "") -> Version:
    return (int(f[prefix + "admin_epoch"]), int(f[prefix + "epoch"]), int(f[prefix + "num_updates"]))


class Report:
    """What the checks found, by property."""

    def __init__(self, properties: tuple[str, ...] = PROPERTIES) -> None:
        self.judged = dict.fromkeys(properties, 0)
        self.open = dict.fromkeys(properties, 0)
        self.violations: dict[str, list[str]] = {p: [] for p in properties}
        # situations that violate nothing and may lead to a problem, with where they came about
        self.happened: defaultdict[str, list[str]] = defaultdict(list)

    def judge(self, prop: str, ok: bool, where: str, what: str) -> None:
        self.judged[prop] += 1
        if not ok:
            self.violations[prop].append(f"{where}: {what}")

    def add(self, other: Report) -> None:
        for p in self.judged:
            self.judged[p] += other.judged[p]
            self.open[p] += other.open[p]
            self.violations[p] += other.violations[p]
        for situation, where in other.happened.items():
            self.happened[situation] += where

    def to_json(self) -> dict[str, Any]:
        out: dict[str, Any] = {p: {"judged": self.judged[p], "open": self.open[p],
                                   "violations": self.violations[p]} for p in self.judged}
        return out | {"happened": dict(self.happened)} if self.happened else out


class Manager:
    """The CIB manager of one node, over its processes."""

    def __init__(self, node: str, report: Report) -> None:
        self.node, self.report = node, report
        self.written: list[tuple[int, int]] = []  # the versions on disk, over the processes
        self.usable = True  # whether the node's disk is known to hold them
        # what it held from when (ms, `seq`) on, over the processes
        self.history: list[tuple[int, int, Version | None]] = []
        # the digests it logged, when (ms) and for whom, and those of peers that it found to differ
        self.answers: list[tuple[int, str, Digest]] = []
        self.compared: list[tuple[int, str, Digest, str]] = []
        self.start(0)
        self.waiting.clear()  # what comes before the first start is not known

    def start(self, t: int) -> None:
        """A new process: it holds what it read from disk, and is to write it again."""
        self.version: Version | None = None
        self.mine: Digest | None = None  # its last answer to its own request for digests
        self.held: set[tuple[int, int]] = set()  # since the last write
        self.patch: bool | None = None  # whether the last patchset names the configuration
        self.refused = self.taken = False  # the last replacement, until its request completes
        self.fresh = True
        self.last, self.awake = t, 0  # the last line, and the time (ms) that counts for WRITE
        self.causes = 1  # of writes that are still to come: the start is one
        self.waiting: list[int] = [0]  # since when (awake) a write is due
        self.wrote_at: int | None = None  # its last write (awake)
        self.failed = False  # whether a write failed, after which none follows

    def end(self) -> None:
        """The process logs nothing more."""
        for since in self.waiting:
            if self.version is None or self.failed or self.awake - since < WRITE:
                self.report.open["write-pending"] += 1
            else:
                self.report.judge("write-pending", False, self.node,
                                  f"no write in the last {self.awake - since} ms of a process")
        if self.wrote_at is not None and self.awake - self.wrote_at >= WRITE:
            self.written = self.written[-1:]  # it is in place

    def tick(self, t: int) -> None:
        self.awake += min(max(t - self.last, 0), SILENCE)
        self.last = t

    def cause(self) -> None:
        # one write under way and one pending at most
        self.causes = min(self.causes + 1, 2)
        self.waiting.append(self.awake)

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        if kind == "cib-patchset":
            self.patch = bool(self.patch) or CONFIGURATION in f["text"]
        elif kind == "cib-disk-unusable":
            self.usable = False
        elif kind == "cib-write-failed":
            # a writer that a signal ended does not stop the writes
            self.failed = self.failed or "signal" not in f
        elif kind == "cib-digest":
            digest = (f["digest"], version(f))
            self.answers.append((self.last, f["host"], digest))
            if f["host"] == self.node:
                self.mine = digest
        elif kind == "cib-differs":
            self.differs(f, where)
        elif kind == "cib-wrote":
            self.wrote((int(f["admin_epoch"]), int(f["epoch"])), where)
        elif kind in ("cib-replaced", "cib-replace-rejected"):
            self.replacement(kind == "cib-replaced", f, where)
        elif kind == "cib-completed":
            self.completed(f, where)
            self.patch = None

    def wrote(self, v: tuple[int, int], where: str) -> None:
        if self.fresh:
            self.fresh = False
            if self.written and self.usable:
                self.report.judge("started", v in self.written[-2:], where,
                                  f"wrote {v} first, the node wrote {self.written[-2:]} last")
            else:
                self.report.open["started"] += 1
        else:
            self.report.judge("written", v in self.held, where,
                              f"wrote {v}, which it did not hold since its last write")
        # the next write starts after this one, from what the process holds then
        self.held = {v if self.version is None else self.version[:2]}
        self.written.append(v)
        self.usable = True
        late = self.awake - self.waiting[0] if self.waiting else 0
        self.report.judge("write-pending", self.causes > 0 and late < WRITE, where,
                          f"a write {late} ms after its cause" if self.causes else "a write without a cause")
        self.causes = max(self.causes - 1, 0)
        self.waiting = []
        self.wrote_at = self.awake

    def differs(self, f: dict[str, str], where: str) -> None:
        own, judge = (f["digest"], version(f)), self.report.judge
        judge("digest-copy", f["digest"] != f["peer_digest"], where, f"{f['digest']} is no other digest")
        if self.version is not None:
            judge("digest-copy", own[1] == self.version, where, f"compared {own[1]}, held {self.version}")
        if self.mine is None:
            self.report.open["digest-copy"] += 1
        else:
            judge("digest-copy", own == self.mine, where, f"compared {own}, but answered {self.mine}")
        if "_" not in (f["peer_admin_epoch"], f["peer_epoch"], f["peer_num_updates"]):
            self.compared.append((self.last, f["peer"], (f["peer_digest"], version(f, "peer_")), where))

    def replacement(self, taken: bool, f: dict[str, str], where: str) -> None:
        new = version(f)
        before = version(f, "old_" if taken else "cur_")
        self.report.judge("replaced", taken == (new >= before), where,
                          f"{new} {'taken' if taken else 'refused'} over {before}")
        if self.version is not None:
            self.report.judge("replaced", before == self.version, where,
                              f"replaced {before}, but held {self.version}")
        if taken:
            self.version = new
            self.held.add(new[:2])
        self.refused, self.taken = not taken, taken

    def completed(self, f: dict[str, str], where: str) -> None:
        op, ok, after, before = f["op"], f["rc"] == "0", version(f), self.version
        judge = self.report.judge
        if op == DELETE:
            judge("missing", ok, where, f"a delete failed (rc={f['rc']})")
        elif op == MODIFY:
            judge("missing", ok or f["rc"] == MISSING, where, f"a modify failed (rc={f['rc']})")
        if f["origin"] == "local":
            return  # a request of a transaction: the version is that of a working copy
        if op == "cib_replace":
            if ok:
                if self.taken and f["client"] == "crmd":
                    judge("replaced", after == before, where, f"left {after} for a copy at {before}")
                else:
                    self.report.open["replaced"] += 1
                if before is not None:
                    judge("version-kept", after >= before, where, f"{op} from {before} to {after}")
                self.cause()
            elif before is not None:
                if self.taken:  # refused after all, for its schema or features
                    self.held.discard(before[:2])
                else:
                    judge("failure-keeps", after == before, where, f"failed from {before} to {after}")
            self.version = after
            self.held.add(after[:2])
            self.taken = False
            return
        config = bool(self.patch)
        self.version = after
        self.held.add(after[:2])
        if ok and (op in (COMMIT, UPGRADE) or config):
            self.cause()
        if before is None:
            return
        what = f"{op} from {before} to {after}, configuration {'' if config else 'not '}changed"
        judge("version-kept", after >= before, where, what)
        a, e, n = before
        if not ok:
            judge("failure-keeps", after == before, where, what)
        elif op in (MODIFY, DELETE):
            want = before if self.patch is None else (a, e + 1, 0) if config else (a, e, n + 1)
            judge("counted", after == want, where, what)
        elif op == COMMIT:
            if self.refused:
                self.report.open["commit-counted"] += 1
            else:
                good = (after == before if self.patch is None
                        else after[0] == a and after[1] >= e + 2 and after[2] == 0 if config
                        else after[0] == a and (after[1] > e or after[1] == e and after[2] >= n + 2))
                judge("commit-counted", good, where, what)
            self.refused = False


class Offer(NamedTuple):
    """An offer that a DC accepted: when (ms), whose, in which join, and the request's reference."""

    t: int
    node: str
    join: str
    ref: str


class Controller:
    """The controller of one node, over its processes."""

    def __init__(self, node: str, report: Report) -> None:
        self.node, self.report = node, report
        # over the processes: its answers to offers (ms, `seq`), by DC and join, and as DC the
        # versions it logged of its best offer, with the place of the line
        self.answers: dict[tuple[str, str], list[tuple[int, int]]] = defaultdict(list)
        self.offers: list[tuple[Offer, Version, str]] = []
        self.start(0)

    def start(self, t: int) -> None:
        self.now = t
        self.offer: Offer | None = None  # the best one
        self.best: str | None = None
        self.owed = False  # a new round of the join

    def end(self) -> None:
        pass

    def tick(self, t: int) -> None:
        self.now = t

    def line(self, kind: str, f: dict[str, str], where: str) -> None:
        judge = self.report.judge
        if kind in ("join-first", "join-better"):
            self.offer = Offer(self.now, f["node"], f["join"], f["ref"])
        if kind == "join-round":
            self.best, self.offer, self.owed = None, None, False
        elif kind == "join-generation":
            if self.offer is not None:
                self.offers.append((self.offer, version(f), where))
        elif kind == "join-first":
            judge("best-offer", self.best is None, where, f"first offer, but {self.best} is best")
            self.best = f["node"]
        elif kind == "join-better":
            judge("best-offer", self.best == f["best"], where,
                  f"better than {f['best']}, but {self.best} is best")
            self.best = f["node"]
        elif kind == "join-accepted":
            judge("best-offer", self.best is not None, where, "not the first, but none is best")
        elif kind == "join-finalized":
            source = f.get("host", self.node)
            judge("finalized", source == (self.best or self.node), where,
                  f"asks {source}, but {self.best} is best")
            judge("table", not self.owed, where, "finalized without the new round")
            self.owed = False
        elif kind == "fsa-transition" and f["from"] in STATES:
            to = TABLE.get((f["from"], f["input"]))
            if to is not None:
                judge("table", f["to"] == to[0], where, f"{f['from']} on {f['input']}: {f['to']}")
                self.owed = to[1] == ALL or (self.owed and f["to"] in (INTEGRATION, FINALIZE))


def _held(history: list[tuple[int, int, Version | None]], t: int, seq: int) -> list[Version | None]:
    """What a CIB manager held at line `seq` (at `t` ms), and before that within READ ms."""
    before = [h for h in history if h[1] < seq]
    late = [v for since, _, v in before if since > t - READ]
    return [v for _, _, v in before[-len(late) - 1:]][::-1] or [None]


def offer_versions(managers: dict[str, Manager], controllers: dict[str, Controller],
                   report: Report) -> None:
    """Judge the versions of the best offers against what the nodes held when they answered."""
    for dc, c in sorted(controllers.items()):
        for offer, v, where in c.offers:
            member, manager = controllers.get(offer.node), managers.get(offer.node)
            second = offer.ref.split("-")[2:3]
            helds = [_held(manager.history, t, seq)
                     for t, seq in (member.answers.get((dc, offer.join), []) if member else [])
                     if t <= offer.t and second in ([str(t // 1000)], [str((t + REFERENCE) // 1000)])
                     ] if manager else []
            if helds and all(h[0] == v for h in helds):
                report.judge("offer-version", True, where, "")
            elif not helds or any(None in h or v in h for h in helds):
                report.open["offer-version"] += 1
            else:
                report.judge("offer-version", False, where,
                             f"{offer.node} offered {v}, but held {helds[-1][0]} when it answered")


def peer_digests(managers: dict[str, Manager], report: Report) -> None:
    """Judge the digests of peers that a primary found to differ against those that they logged."""
    for node, manager in sorted(managers.items()):
        for t, peer, digest, where in manager.compared:
            sent = managers[peer].answers if peer in managers else []
            report.judge("digest-copy", any(at <= t and host == node and d == digest for at, host, d in sent),
                         where, f"{peer} did not answer {digest}")


def _kind(line: logcat.Line, msg: str) -> str:
    """The kind of the line, with the three forms of an accepted request to join apart."""
    if line.kind != "join-accepted":
        return line.kind
    return ("join-better" if "best" in line.fields else
            "join-first" if "(with first CIB generation)" in msg else "join-accepted")


def check(events: Iterable[dict[str, Any]], name: str = "") -> Report:
    """Check the log of one run (its events.jsonl). Raises logcat.LogFormatError for a line of
    a listed call that does not fit its format."""
    report = Report()
    logs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for ev in events:
        node, _, daemon = str(ev.get("src", "")).partition("/")
        if ev.get("type") == "log" and daemon in ("pacemaker-based", "pacemaker-controld"):
            logs[node, daemon].append(ev)
    managers: dict[str, Manager] = {}
    controllers: dict[str, Controller] = {}
    for (node, daemon), evs in sorted(logs.items()):
        reader: Manager | Controller
        if daemon == "pacemaker-based":
            reader = managers[node] = Manager(node, report)
        else:
            reader = controllers[node] = Controller(node, report)
        for ev in sorted(evs, key=lambda e: int(e["seq"])):
            t = int(ev["t"]) // 1_000_000
            line = logcat.parse(ev)
            if line is not None and line.kind == "dir-changed":
                reader.end()
                reader.start(t)
                if isinstance(reader, Manager):
                    reader.history.append((t, int(ev["seq"]), None))
                continue
            reader.tick(t)
            if line is not None:
                f, where = line.fields, f"{name} {node} seq {ev['seq']}".strip()
                reader.line(_kind(line, str(ev["msg"])), f, where)
                if isinstance(reader, Manager):
                    if not reader.history or reader.history[-1][2] != reader.version:
                        reader.history.append((t, int(ev["seq"]), reader.version))
                elif line.kind == "join-answered":
                    reader.answers[f["dc"], f["join"]].append((t, int(ev["seq"])))
        reader.end()
    offer_versions(managers, controllers, report)
    peer_digests(managers, report)
    return report


Check = Callable[[Iterable[dict[str, Any]], str], Report]


def check_run(check: Check, run_dir: Path) -> Report:
    return check(read_jsonl(run_dir / "events.jsonl"), run_dir.name)


def run_checks(description: str, check: Check, properties: tuple[str, ...], argv: list[str] | None) -> int:
    """The command line of a check of runs: prints the sum of their reports."""
    ap = argparse.ArgumentParser(description=description)
    ap.add_argument("runs", nargs="+", type=Path, metavar="RUN_DIR")
    ap.add_argument("--jobs", type=int, default=1, help="runs to check at the same time")
    args = ap.parse_args(argv)
    total = Report(properties)
    if args.jobs > 1:
        with ProcessPoolExecutor(args.jobs) as pool:
            for report in pool.map(partial(check_run, check), args.runs):
                total.add(report)
    else:
        for run in args.runs:
            total.add(check_run(check, run))
    print(json.dumps(total.to_json(), indent=2))
    return 1 if any(total.violations.values()) else 0


def main(argv: list[str] | None = None) -> int:
    return run_checks("Check runs against the design properties of the CIB.", check, PROPERTIES, argv)


if __name__ == "__main__":
    sys.exit(main())
