# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/logcat.py: every listed call is in the pinned upstream source as listed,
lines parse into their fields, and every call of the files with the modeled code is either listed
or among those that testbed/unread.py says are not read."""

from __future__ import annotations

import ast
import codecs
import re
import unittest
from collections import Counter
from collections.abc import Collection
from functools import cache
from pathlib import Path

from tree_sitter import Node

from scripts.inventory.refs import _parser, c_functions
from testbed import logcat, unread
from testbed.logcat import Site

ROOT = Path(__file__).resolve().parents[2]
# the macros that log a line (include/crm/common/logging.h)
LOGGING = {"crm_trace", "crm_debug", "crm_info", "crm_notice", "crm_warn", "crm_err", "crm_crit",
           "do_crm_log", "do_crm_log_unlikely"}
UPSTREAM = ROOT / "upstream" / "pacemaker"
# the macro that logs a patchset, one line per line of its text
RAW = {"pcmk__log_xml_patchset"}


@cache
def _source(rel: str) -> tuple[Node, dict[str, list[tuple[int, int]]]] | None:
    path = UPSTREAM / rel
    if not path.is_file():
        return None
    data = path.read_bytes()
    return _parser().parse(data).root_node, c_functions(data)


@cache
def _basenames() -> dict[str, int]:
    out: dict[str, int] = {}
    for p in UPSTREAM.rglob("*.c"):
        out[p.name] = out.get(p.name, 0) + 1
    return out


def _calls(root: Node, line: int) -> list[Node]:
    """The calls that begin on `line` (from 1)."""
    out, stack = [], [root]
    while stack:
        node = stack.pop()
        if node.start_point[0] + 1 > line or node.end_point[0] + 1 < line:
            continue
        if node.type == "call_expression" and node.start_point[0] + 1 == line:
            out.append(node)  # not the calls in its arguments
        else:
            stack.extend(node.children)
    return out


# what the logging macros hand a line to: libqb, and the library's functions for text and XML
SINKS = {"qb_log", "qb_logt", "qb_log_from_external_source", "crm_log_output_fn",
         "pcmk_log_xml_as", "pcmk__log_xml_changes_as", "pcmk__log_xml_patchset_as"}


def _macros(source: bytes, sinks: Collection[str]) -> set[str]:
    """The function-like macros defined in `source` that use one of `sinks`, or each other (not a
    plain name for one, `#define LOG crm_info`, nor a macro of another header). Read as text: the
    parser takes a macro with a comment in its body for something else."""
    text = source.decode().replace("\\\n", " ")
    bodies = {m[1]: set(re.findall(r"\w+", m[2]))
              for m in re.finditer(r"^[ \t]*#[ \t]*define[ \t]+(\w+)\((.*)$", text, re.M)}
    out: set[str] = set()
    while new := {m for m, words in bodies.items() if m not in out and words & (out | set(sinks))}:
        out |= new
    return out


@cache
def _log_macros() -> frozenset[str]:
    """The macros of Pacemaker's logging headers that log a line."""
    headers = b"".join(p.read_bytes() for p in
                       sorted((UPSTREAM / "include" / "crm" / "common").glob("logging*.h")))
    return frozenset(_macros(headers, SINKS))


def _log_calls(root: Node, macros: Collection[str]) -> list[int]:
    """The lines (from 1) on which the calls of `macros` begin."""
    out, stack = [], [root]
    while stack:
        node = stack.pop()
        if node.type == "call_expression" and _callee(node) in macros:
            out.append(node.start_point[0] + 1)
        stack.extend(node.children)
    return sorted(out)


# files that the model of the controllers cites for one fact each, which nothing accounts for call
# by call: what a controller knows of its resources, the main loop's triggers and the options'
# defaults; how the scheduler numbers its transitions and how an action is named; and the quorum and
# the members that corosync tells, whose lines tell the model's membership too, but for those that
# logcat.py lists (`quorum-changed`) without any reducer reading them. And files of the scheduler and
# the executor, whose processes no reducer reads: how the first reads the record of a resource and orders a
# start again, and in which order the second, with the library that runs the agents for it, carries operations
# out; and how the controller gives them to it (trace validation has no resource). And the fencer's library: that an
# answer which does not come in time counts as a failure; and the fencer, which trace validation takes as it
# comes: how requests are merged and in which order it tells of their end
CITED_ONCE = {"daemons/controld/controld_execd.c", "daemons/fenced/fenced_remote.c",
              "lib/cluster/corosync.c", "lib/common/actions.c",
              "lib/fencing/st_client.c", "lib/common/mainloop.c", "lib/common/options.c",
              "lib/pacemaker/pcmk_graph_producer.c",
              "daemons/controld/controld_execd_state.c",
              "daemons/execd/execd_commands.c", "lib/pacemaker/pcmk_sched_primitive.c",
              "lib/pengine/pe_actions.c", "lib/pengine/unpack.c", "lib/services/services.c"}


def cited_files() -> set[str]:
    """The .c files that the docstrings of the models name (`upstream:`), but for CITED_ONCE."""
    model = ROOT / "PcmkVerif" / "Model"
    sources = [p.read_text(encoding="utf-8") for p in
               [model / "Election.lean", *(p for area in ("Attrd", "Cib", "Controld")
                                           for p in (model / area).glob("*.lean"))]]
    cited = {m for t in sources for m in re.findall(r"\b((?:lib|daemons)/[\w./-]+\.c):\w", t)}
    assert cited >= CITED_ONCE, "a file of CITED_ONCE that no model cites"
    return cited - CITED_ONCE


def missing_files(table: Collection[str]) -> set[str]:
    """The files that a list of calls that are not read must have, and has not."""
    daemons = {str(p.relative_to(UPSTREAM)) for d in ("attrd", "based")
               for p in (UPSTREAM / "daemons" / d).glob("*.c")}
    return (cited_files() | daemons) - set(table)


def read_kinds() -> set[str]:
    """The strings in the code of the reducers: the kinds of lines that they read, among others."""
    trees = [ast.parse((ROOT / "testbed" / f"reduce_{m}.py").read_text(encoding="utf-8"))
             for m in ("attrd", "cib", "common", "controld", "group")]
    return {n.value for t in trees for n in ast.walk(t)
            if isinstance(n, ast.Constant) and isinstance(n.value, str)}


def unread_errors(table: dict[str, dict[str, dict[str, tuple[int, ...]]]]) -> list[str]:
    """What is wrong with a list of calls that are not read, compared with the upstream source
    and the catalog."""
    errors = []
    for file, functions in table.items():
        src = _source(file)
        if src is None:
            errors.append(f"no file {file}")
            continue
        root, defined = src
        listed = [s.line for s in logcat.SITES if s.file == file]
        for func, reasons in functions.items():
            lines = [n for ns in reasons.values() for n in ns]
            errors += [f"{file}:{n} is not in a definition of {func}" for n in lines
                       if not any(a <= n <= b for a, b in defined.get(func, []))]
            listed += lines
        macros = _log_macros() | _macros((UPSTREAM / file).read_bytes(), _log_macros())
        want, have = Counter(_log_calls(root, macros)), Counter(listed)
        errors += [f"{file}:{n} logs and is not accounted for" for n in sorted(want - have)]
        errors += [f"{file}:{n} is listed twice or does not log" for n in sorted(have - want)]
    return errors


def _string(node: Node) -> str | None:
    """The text of a string literal, or of literals and macros next to each other (MACROS);
    None for anything else, or a macro that is not listed. A macro read as a field stands
    for no argument of the call."""
    if node.type == "string_literal":
        raw = (node.text or b"").decode()
        return codecs.decode(raw[1:-1], "unicode_escape")
    if node.type == "concatenated_string":
        parts = []
        for child in node.named_children:
            if child.type == "identifier":
                name = (child.text or b"").decode()
                if name not in logcat.MACROS:
                    return None
                parts.append(logcat.MACROS[name])
            else:
                text = _string(child)
                if text is None:
                    return None
                parts.append(text)
        return "".join(parts)
    return None


def _format(call: Node) -> tuple[str | None, int]:
    """The first argument of a call that is a string, and the number of conversions the
    arguments after it fill: one each, and one for each CRM_CORE_DIR in the string, which is read
    as a field."""
    args = call.child_by_field_name("arguments")
    named = args.named_children if args is not None else []
    for i, a in enumerate(named):
        if (text := _string(a)) is not None:
            macros = [c for c in a.named_children if c.type == "identifier" and c.text == b"CRM_CORE_DIR"]
            return text, len([x for x in named[i + 1:] if x.type != "comment"]) + len(macros)
    return None, 0


def _assigned(call: Node) -> str | None:
    """The variable a call's result is assigned to."""
    parent = call.parent
    if parent is None or parent.type != "assignment_expression":
        return None
    left = parent.child_by_field_name("left")
    return (left.text or b"").decode() if left is not None else None


def _logged(call: Node) -> str | None:
    """The variable a call logs with `"%s"`."""
    args = call.child_by_field_name("arguments")
    named = [] if args is None else [a for a in args.named_children if a.type != "comment"]
    return (named[-1].text or b"").decode() if named and named[-1].type == "identifier" else None


def _callee(call: Node) -> str:
    f = call.child_by_field_name("function")
    return (f.text or b"").decode() if f is not None else ""


def _conversions(fmt: str) -> int:
    return sum(1 for m in logcat.CONVERSION.finditer(fmt) if m[0] != "%%")


def site_errors(site: Site, callees: Collection[str] = LOGGING) -> list[str]:
    """What is wrong with a listed call (of one of `callees`, unless it is a dump), compared with
    the upstream source."""
    src = _source(site.file)
    if src is None:
        return [f"no file {site.file}"]
    root, functions = src
    if _basenames().get(logcat.basename(site.file)) != 1:
        return [f"{logcat.basename(site.file)} names more than one file of upstream"]
    if not any(a <= site.line <= b for a, b in functions.get(site.func, [])):
        return [f"line {site.line} is not in a definition of {site.func}"]
    calls = _calls(root, site.line)
    if len(calls) != 1:
        return [f"{len(calls)} calls begin on line {site.line}"]
    fmt, args = _format(calls[0])
    callee = _callee(calls[0])
    if site.raw or callee in RAW:
        if not site.raw or callee not in RAW:
            return [f"the call {callee} is {'not ' if site.raw else ''}a dump of a patchset"]
        return [] if not site.fmt and not site.fields else ["a dump of a patchset has no format"]
    if site.xml != callee.startswith("crm_log_xml_"):
        return [f"the call {callee} is {'not ' if site.xml else ''}a dump of XML"]
    if not site.xml and callee not in callees:
        return [f"the call on line {site.line} is {callee}, which does not log"]
    if site.xml:
        return [] if fmt == site.fmt and not args else [f"the call dumps {fmt!r}, not {site.fmt!r}"]
    if site.built is not None:
        if fmt != "%s" or args != 1:
            return [f"the call on line {site.line} does not log a message made before"]
        if not any(a <= site.built <= b for a, b in functions[site.func]):
            return [f"line {site.built} is not in a definition of {site.func}"]
        made = _calls(root, site.built)
        if len(made) != 1:
            return [f"{len(made)} calls begin on line {site.built}"]
        if _callee(made[0]) != "crm_strdup_printf" or _assigned(made[0]) != _logged(calls[0]):
            return [f"line {site.built} does not make the message that line {site.line} logs"]
        fmt, args = _format(made[0])
    errors = []
    if fmt != site.fmt:
        errors.append(f"the call's format is {fmt!r}, not {site.fmt!r}")
    elif args != _conversions(fmt):
        errors.append(f"{args} arguments for {_conversions(fmt)} conversions")
    try:
        logcat.pattern(site)
    except (ValueError, KeyError) as e:
        errors.append(f"{e!r}")
    errors += [f"values of {k}, not a field" for k in site.values if k not in site.fields]
    return errors


def ev(site: Site, msg: str, func: str | None = None, loc: str | None = None) -> dict[str, object]:
    return {"func": func or site.func, "loc": loc or f"{logcat.basename(site.file)}:{site.line}",
            "msg": msg}


def site(kind: str, line: int | None = None) -> Site:
    return next(s for s in logcat.SITES if s.kind == kind and line in (None, s.line))


class Catalog(unittest.TestCase):
    def test_every_site_is_upstream(self) -> None:
        for s in logcat.SITES:
            with self.subTest(site=f"{s.kind} {s.file}:{s.line}"):
                self.assertEqual(site_errors(s), [])

    def test_every_reason_is_upstream(self) -> None:
        makes = {"pcmk__format_result"}
        for s in logcat.REASONS:
            with self.subTest(reason=f"{s.kind} {s.file}:{s.line}"):
                self.assertEqual(site_errors(s, makes), [])
                for w in (s._replace(line=s.line + 1), s._replace(fmt="Attribute %s"),
                          s._replace(func="attrd_client_query")):
                    self.assertNotEqual(site_errors(w, makes), [])

    def test_sites_differ(self) -> None:
        self.assertEqual(len(logcat._index()), len(logcat.SITES))

    def test_a_wrong_site_is_found(self) -> None:
        s = site("set")
        wrong = [s._replace(line=s.line + 1), s._replace(func="attrd_peer_sync"),
                 s._replace(fmt=s.fmt.replace("Setting", "Set")), s._replace(file="daemons/attrd/x.c"),
                 s._replace(file="daemons/attrd/attrd_ipc.c"),
                 s._replace(fields=s.fields[:-1]), s._replace(values={"no": ("a",)})]
        for w in wrong:
            with self.subTest(site=w):
                self.assertNotEqual(site_errors(w), [])
        r = site("request", 308)
        for w in (r._replace(built=298), r._replace(built=None), r._replace(built=200)):
            with self.subTest(site=w):
                self.assertNotEqual(site_errors(w), [])
        x = site("reply")
        for w in (x._replace(fmt="Request"), x._replace(xml=False)):
            with self.subTest(site=w):
                self.assertNotEqual(site_errors(w), [])

    def test_a_dump_of_a_patchset(self) -> None:
        p = site("cib-patchset")
        line = logcat.parse(ev(p, "+  /cib:  @num_updates=1"))
        assert line is not None
        self.assertEqual(line.fields, {"text": "+  /cib:  @num_updates=1"})
        for w in (p._replace(raw=False), p._replace(fmt="x"), p._replace(line=p.line + 1),
                  site("cib-completed")._replace(raw=True)):
            with self.subTest(site=w):
                self.assertNotEqual(site_errors(w), [])

    def test_a_call_that_does_not_log_is_refused(self) -> None:
        s = Site("x", "daemons/attrd/attrd_ipc.c", "attrd_client_update", 465,
                 "Attribute %s does not exist", ("attr",))
        self.assertEqual(site_errors(s), ["the call on line 465 is pcmk__format_result, which does not log"])
        r = site("request", 308)
        self.assertEqual(site_errors(r._replace(built=296)), ["0 calls begin on line 296"])

    def test_real_lines(self) -> None:
        """Lines of the test bed's runs, one for each call with fields of fixed values: the
        fields are named in the order of the call's arguments."""
        lines = {
            ("set", 282): ("Setting #attrd-protocol[node1] in instance_attributes: (unset) -> 6 | "
                           "from node1 with no write delay and node XML ID 1",
                           {"attr": "#attrd-protocol", "host": "node1", "peer": "node1", "new": "6"}),
            ("peer", 184): ("Node node2[2] is now a peer", {"node": "node2", "id": "2", "change": "now"}),
            ("node-state", 174): ("Cluster node node1[1] is now in unknown state",
                                  {"type": "Cluster", "node": "node1", "state": "in unknown state"}),
            ("node-state", 190): ("Cluster node node1[1] is now member (was in unknown state)",
                                  {"node": "node1", "state": "member", "was": "in unknown state"}),
            ("request", 306): ("Processed update-delay request from client 15ef6ebd: Error (Attribute "
                               "a1 does not exist)", {"op": "update-delay", "origin_type": "client",
                                                      "origin": "15ef6ebd", "status": "Error",
                                                      "reason": "Attribute a1 does not exist"}),
            ("request", 308): ("Processed update request from peer node2: complete",
                               {"origin_type": "peer", "origin": "node2", "status": "complete"}),
            ("broadcast", 470): ("Broadcasting a1[node2]=v1 (writer)",
                                 {"attr": "a1", "host": "node2", "value": "v1", "writer": " (writer)"}),
            ("cpg-deliver", 405): ("Verified 754-byte CPG message 12 from attrd[31]@node2 to "
                                   "attrd@<all>",
                                   {"bytes": "754", "compressed": "", "id": "12",
                                    "sender_type": "attrd", "pid": "31", "sender": "node2",
                                    "host_type": "attrd", "host": "<all>"}),
            ("controller-node", 154): ("Cluster node node1 is now member (was in unknown state)",
                                       {"type": "Cluster", "node": "node1", "state": "member",
                                        "was": "in unknown state"}),
            ("controller-peer", 183): ("Node node1 is now a peer | DC=<none> old=0000000 new=0x4000000",
                                       {"node": "node1", "change": "now", "dc": "<none>",
                                        "old": "0000000", "new": "0x4000000"}),
            ("verdict-sent", 909): ("Acknowledging join-1 request from node2",
                                    {"verdict": "Acknowledg", "join": "1", "node": "node2"}),
            ("fenced", 571): ("Peer node3 was terminated (reboot) by node1 on behalf of pacemaker-controld.29@node1: "
                              "OK | event=ec8a7b44", {"target": "node3", "not": "", "origin": "node1"}),
            ("fence-requested", 986): ("Requesting fencing (reboot) targeting node node2 | action=1 timeout=40",
                                       {"type": "reboot", "node": "node2", "action": "1", "delayed": ""}),
            ("te-ended", 753): ("Transition 7 status: restart - Stonith failed",
                                {"graph": "7", "next": "restart", "why": "Stonith failed"}),
            ("te-cancels", 110): ("Cancelling the transition: inactive", {"in": "in"}),
            ("action-ordered", 404): ("Initiating stop operation pc_stop_0 locally on node2 | action 2",
                                      {"task": "stop", "key": "pc_stop_0", "locally": " locally",
                                       "node": "node2", "no_wait": "", "action": "2"}),
            ("te-abort-suppressed", 363): ("Abort Peer Halt suppressed: state=S_PENDING (complete)",
                                           {"text": "Peer Halt", "state": "S_PENDING", "in": ""}),
            ("agent-asked", 1590): ("Retrieving metadata for p1 (ocf:testbed:Probe) asynchronously",
                                    {"rsc": "p1"}),  # what is in the parentheses splits in more than one way
            ("erase-executor", 971): ("Removing resource p1 from executor for crm_resource as root",
                                      {"rsc": "p1", "sys": "crm_resource", "as": " as ", "user": "root"}),
            ("erase-answered", 669): ("Notifying crm_resource on node3 that p1 was not deleted",
                                      {"sys": "crm_resource", "host": "node3", "rsc": "p1", "not": " not"}),
            ("node-forgotten", 473): ("Removed 1 inactive node with uname=node3 from the membership cache",
                                      {"count": "1", "plural": "", "criterion": "uname=node3"}),
            ("node-kept", 483): ("No inactive cluster nodes with id=3 to remove from the membership cache",
                                 {"with": " with ", "criterion": "id=3"}),
            ("fsa-exit", 282): ("Exiting the FSA: queue=0, fsa_actions=0x2, stalled=true",
                                {"queue": "0", "actions": "0x2", "stalled": "true"}),
        }
        for (kind, n), (msg, want) in lines.items():
            line = logcat.parse(ev(site(kind, n), msg))
            assert line is not None
            self.assertEqual({k: line.fields[k] for k in want}, want)
        self.assertEqual({(s.kind, s.line) for s in logcat.SITES if s.values}, set(lines))

    def test_a_shared_file_name_is_refused(self) -> None:
        s = site("set")._replace(file="lib/common/utils.c", func="pcmk__daemon_can_write", line=1)
        self.assertEqual(site_errors(s), ["utils.c names more than one file of upstream"])


class Unread(unittest.TestCase):
    def test_every_call_is_accounted_for(self) -> None:
        self.assertLessEqual(LOGGING | RAW | {"crm_perror", "crm_log_xml_trace", "pcmk__config_err"},
                             _log_macros())
        self.assertEqual(unread_errors(unread.UNREAD), [])
        self.assertEqual(missing_files(unread.UNREAD), set())
        for f in (f for group in unread.OTHER_FILES.values() for f in group):
            self.assertTrue((UPSTREAM / f).is_file(), f)
        for f in [*unread.UNREAD, *unread.LIBQB]:
            self.assertEqual(_basenames().get(logcat.basename(f), 0), f in unread.UNREAD, f)

    def test_a_wrong_list_is_found(self) -> None:
        file, func = "daemons/attrd/attrd_cib.c", "attribute_timer_cb"
        good = unread.UNREAD[file]
        for lines, error in (((), "logs and is not accounted for"),
                             ((234, 234), "is listed twice or does not log"),
                             ((233,), "is listed twice or does not log")):
            with self.subTest(lines=lines):
                errors = unread_errors({file: {**good, func: {unread.GAP: lines}}})
                self.assertTrue([e for e in errors if e.endswith(error)], errors)
        self.assertEqual(unread_errors({file: {**good, func: {}, "write_attribute": {
            **good["write_attribute"], unread.GAP: (234,)}}}),
                         [f"{file}:234 is not in a definition of write_attribute"])
        self.assertEqual(unread_errors({"daemons/attrd/x.c": {}}), ["no file daemons/attrd/x.c"])

    def test_a_missing_file_is_found(self) -> None:
        for f in ("lib/common/patchset.c", "lib/cluster/election.c", "daemons/based/based_io.c",
                  "daemons/controld/controld_join_dc.c", "daemons/controld/controld_transition.c"):
            self.assertEqual(missing_files(set(unread.UNREAD) - {f}), {f})

    def test_kinds_that_no_reducer_reads(self) -> None:
        only = [k for kinds in unread.CATALOG_ONLY.values() for k in kinds]
        self.assertEqual(sorted({s.kind for s in logcat.SITES} - read_kinds()), sorted(only))

    def test_a_macro_of_the_file_that_logs(self) -> None:
        """Such as `cs_repeat` of cpg.c, whose lines name the line of its call."""
        source = (b"#define again(x) do { x; crm_info(\"again\"); } while (0)\n"
                  b"#define twice(x) again(x); again(x)\n#define none(x) (x)\n"
                  b"void f(void) {\n    twice(1);\n    none(2);\n}\n")
        macros = _macros(source, LOGGING)
        self.assertEqual(macros, {"again", "twice"})
        self.assertEqual(_log_calls(_parser().parse(source).root_node, macros), [5])

    def test_reasons(self) -> None:
        reasons = {unread.PLUMBING, unread.FAILURE, unread.REPEATS, unread.OUTSIDE, unread.GAP}
        self.assertEqual({r for fs in unread.UNREAD.values() for rs in fs.values() for r in rs}, reasons)
        self.assertLessEqual(set(unread.OTHER_FILES), reasons - {unread.GAP})

    def test_unlisted(self) -> None:
        def log(loc: str, src: str = "node1/pacemaker-attrd", **more: str) -> dict[str, str]:
            return {"type": "log", "src": src, "loc": loc, **more}
        s = site("set")
        known = [log(f"{logcat.basename(s.file)}:{s.line}"), log("attrd_cib.c:234"),
                 log("../../include/crm/common/internal.h:98"), log("ringbuffer.c:1"),
                 log("new.c:1", src="node1/pacemaker-execd"), log("", raw="x"),
                 {"type": "log", "src": "node1/pacemaker-attrd"}, {"type": "unparsed", "raw": "x"},
                 {**log("new.c:1"), "type": "fault"}]
        self.assertEqual(unread.unlisted(known), {})
        self.assertEqual(unread.unlisted([
            *known, log("new.c:1"), log("attrd_cib.c:235"), log("../x/new.c:1"),
            log("b.c:2", src="node2/pacemaker-based"), log("c.c:3", src="pacemaker-controld")]),
            {"attrd_cib.c:235": 1, "b.c:2": 1, "c.c:3": 1, "new.c:1": 2})


class Parse(unittest.TestCase):
    def test_reason(self) -> None:
        line = logcat.reason("Attribute r a does not exist")
        assert line is not None
        self.assertEqual((line.kind, line.fields), ("no-attribute", {"attr": "r a"}))
        for text in ("", "Attribute a1 does not exist (x)", "An Attribute a1 does not exist"):
            with self.subTest(text=text):
                self.assertIsNone(logcat.reason(text))

    def test_fields(self) -> None:
        s = site("set")
        line = logcat.parse(ev(s, "Setting a1[node2] in instance_attributes: (unset) -> v1 | from "
                                  "node1 with no write delay and node XML ID 2"))
        assert line is not None
        self.assertEqual(line.kind, "set")
        self.assertEqual(line.fields, {"attr": "a1", "host": "node2", "in": " in ",
                                       "set_type": "instance_attributes", "old": "(unset)",
                                       "new": "v1", "peer": "node1", "delay": "no", "xml_id": "2"})
        line = logcat.parse(ev(s, "Setting a1[node2]: x -> y | from node1 with 5s write delay and "
                                  "node XML ID 2"))
        assert line is not None
        self.assertEqual((line.fields["in"], line.fields["set_type"], line.fields["delay"]),
                         ("", "", "5s"))

    def test_shortest_split(self) -> None:
        line = logcat.parse(ev(site("set"), "Setting a[h]: x -> y -> z | from p with no write "
                                            "delay and node XML ID 1"))
        assert line is not None
        self.assertEqual((line.fields["old"], line.fields["new"]), ("x", "y -> z"))

    def test_values(self) -> None:
        b = site("broadcast")
        for msg, value, writer in (("Broadcasting a[h]=v (writer)", "v", " (writer)"),
                                   ("Broadcasting a[h]=v", "v", ""),
                                   ("Broadcasting a[h]=", "", "")):
            line = logcat.parse(ev(b, msg))
            assert line is not None
            self.assertEqual((line.fields["value"], line.fields["writer"]), (value, writer))
        r = site("request", 308)
        line = logcat.parse(ev(r, "Processed update request from client c1: complete"))
        assert line is not None
        self.assertEqual(line.fields, {"op": "update", "origin_type": "client", "origin": "c1",
                                       "status": "complete", "open": "", "reason": "", "close": ""})
        line = logcat.parse(ev(r, "Processed update-delay request from client c1: Error (Attribute "
                                  "a1 does not exist)"))
        assert line is not None
        self.assertEqual((line.fields["status"], line.fields["reason"]),
                         ("Error", "Attribute a1 does not exist"))
        with self.assertRaises(logcat.LogFormatError):
            logcat.parse(ev(r, "Processed update request from user c1: complete"))

    def test_numbers(self) -> None:
        line = logcat.parse(ev(site("votes-missing"), "election-attrd still waiting on 2 of 3 votes"))
        assert line is not None
        self.assertEqual(line.fields, {"name": "election-attrd", "missing": "2", "members": "3"})
        with self.assertRaises(logcat.LogFormatError):
            logcat.parse(ev(site("votes-missing"), "election-attrd still waiting on x of 3 votes"))
        with self.assertRaises(logcat.LogFormatError):
            logcat.parse(ev(site("peer"), "Node node2[-2] is now a peer"))
        line = logcat.parse(ev(site("vote-started"), "Started election-attrd round -1"))
        assert line is not None
        self.assertEqual(line.fields["round"], "-1")

    def test_names_call(self) -> None:
        named = {"func": "f", "loc": "f.c:1", "msg": ""}
        self.assertTrue(logcat.names_call(named))
        for gone in ("func", "loc", "msg"):
            with self.subTest(gone=gone):
                self.assertFalse(logcat.names_call({k: v for k, v in named.items() if k != gone}))
                if gone != "msg":
                    self.assertFalse(logcat.names_call({**named, gone: ""}))

    def test_not_listed(self) -> None:
        s = site("set")
        msg = "Setting a1[node2]: x -> y | from n with no write delay and node XML ID 2"
        self.assertIsNone(logcat.parse(ev(s, msg, func="other")))
        self.assertIsNone(logcat.parse(ev(s, msg, loc="attrd_corosync.c:283")))
        self.assertIsNone(logcat.parse(ev(s, msg, loc="attrd_ipc.c:282")))
        self.assertIsNone(logcat.parse({"func": s.func, "msg": msg}))
        self.assertIsNone(logcat.parse({"func": s.func, "loc": "attrd_corosync.c", "msg": msg}))
        self.assertIsNone(logcat.parse({"func": s.func, "loc": "attrd_corosync.c:x", "msg": msg}))
        self.assertIsNone(logcat.parse({"func": s.func, "loc": ":282", "msg": msg}))
        self.assertIsNone(logcat.parse({"func": s.func, "loc": "attrd_corosync.c:²", "msg": msg}))
        self.assertEqual(logcat.basename("attrd_corosync.c"), "attrd_corosync.c")
        for listed, error in ((s, f"update_attr_on_host@attrd_corosync.c:282: '' does not fit {s.fmt!r}"),
                              (site("reply"), "not a line of an XML dump 'Reply': ''")):
            with self.subTest(site=listed.kind), self.assertRaises(logcat.LogFormatError) as cm:
                logcat.parse({"func": listed.func, "loc": f"{logcat.basename(listed.file)}:{listed.line}"})
            self.assertEqual(str(cm.exception), error)
        with self.assertRaises(logcat.LogFormatError) as cm:
            logcat.parse(ev(s, "Setting a1"))
        self.assertIn("update_attr_on_host@attrd_corosync.c:282", str(cm.exception))

    def test_xml(self) -> None:
        x = site("reply")
        cases = {
            'Reply   <build_query_reply t="attrd" attr_name="a&amp;1">':
                {"element": "build_query_reply", "t": "attrd", "attr_name": "a&1"},
            'Reply     <node attr_host="node2" attr_value="v1"/>':
                {"element": "node", "attr_host": "node2", "attr_value": "v1"},
            "Reply   </build_query_reply>": {"element": ""},
        }
        for msg, fields in cases.items():
            line = logcat.parse(ev(x, msg))
            assert line is not None
            self.assertEqual((line.site, line.kind, line.fields), (x, "reply", fields))
        for msg in ("Reply", "Replying <a/>", "Reply a", "Reply <a", "Reply <a b>", "Reply <a/"):
            with self.subTest(msg=msg), self.assertRaises(logcat.LogFormatError) as cm:
                logcat.parse(ev(x, msg))
            self.assertEqual(str(cm.exception), f"not a line of an XML dump 'Reply': {msg!r}")

    def test_patterns(self) -> None:
        s = Site("k", "f.c", "f", 1, "%d%% of %s", ("n", "what"))
        self.assertEqual(logcat.pattern(s).fullmatch("50% of all")["what"], "all")  # type: ignore[index]
        self.assertIsNotNone(logcat.pattern(s._replace(fmt="%llu %.20s %zu %lu", fields=("a", "b", "c", "d")))
                             .fullmatch("1 x 2 3"))
        with self.assertRaises(ValueError):
            logcat.pattern(s._replace(fields=("n",)))
        with self.assertRaises(ValueError):
            logcat.pattern(s._replace(fields=("n", "what", "more")))
        self.assertIsNone(logcat.pattern(s._replace(fmt="a.b", fields=())).fullmatch("axb"))

    def test_index_refuses_twins(self) -> None:
        s = site("set")
        logcat._index.cache_clear()
        try:
            logcat.SITES.append(s._replace(kind="other"))
            with self.assertRaises(ValueError):
                logcat._index()
        finally:
            logcat.SITES.pop()
            logcat._index.cache_clear()


if __name__ == "__main__":
    unittest.main()
