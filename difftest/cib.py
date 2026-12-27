# SPDX-License-Identifier: GPL-2.0-or-later
"""Requests for the CIB and their oracle lines: its versions (lib/cib/cib_ops.c:cib_process_replace
and lib/common/patchset.c:xml_apply_patchset), and sequences of requests on its content
(lib/cib/cib_utils.c:cib_perform_op).

The oracle is oracle/harness/cib.c; see its header for the line format.
"""

from __future__ import annotations

import contextlib
import itertools
import random
import xml.etree.ElementTree as ET
from collections.abc import Iterator
from typing import Any

from difftest.scores import encode_str

INT_MIN = -(2**31)
INT_MAX = 2**31 - 1

FIELDS = ("admin_epoch", "epoch", "num_updates")

# Attribute values around what crm_element_value_int reads: the bounds of int and long long,
# negative values, and strings that are not (only) a decimal integer.
EDGE_VALUES: list[str | None] = [
    None, "0", "1", "-1", "2", "-2", str(INT_MAX), str(INT_MAX - 1), str(INT_MIN),
    str(INT_MIN + 1), str(INT_MAX + 1), str(INT_MIN - 1), "9223372036854775807",
    "9223372036854775808", "-9223372036854775809", "", " ", "abc", "-", "+", " 5", "\t7",
    "+3", "007", "5x", "5 ", "1e3", "0x10", "3.9",
]

# Formats of a patchset: absent (read as 1), the two known ones, and what reads otherwise.
FORMATS: list[str | None] = [None, "1", "2", "0", "3", "-1", "x", "", " 2", "2x", "01", "1 "]


def version(a: str | None, e: str | None, n: str | None) -> dict[str, Any]:
    return {"admin_epoch": a, "epoch": e, "num_updates": n}


# The hand-written patchsets: current versions (plain, absent, negative and invalid, just
# below the overflow and at it), and versions of deletions and additions around (1, 1, 1)
# (one field lower or higher, one field absent), one of additions lexicographically lower
# than its deletions but with a greater num_updates.
PATCH_CURRENT = [version("1", "1", "1"), version(None, None, None), version("-5", "x", "-1"),
                 version("0", "0", str(INT_MAX - 1)), version("0", "0", str(INT_MAX))]
PATCH_REMOVED = [version("1", "1", "0"), version("1", "1", "2"), version("0", "1", "1"),
                 version("1", "2", "1"), version("1", None, "1")]
PATCH_ADDED = [version("1", "1", "2"), version("1", "0", "9")]


# ---- Requests on the content (cib_elements, cib_attributes) ----
#
# The model's content is a map from keys to values. The two operations read the same XML as such
# a map in the two ways the project does:
#   cib_elements    a key is an element, its value the attribute "value" (as the explorations
#                   take the elements that clients set)
#   cib_attributes  an element is two keys: 2n for the element itself (always 1), and 2n + 1 for
#                   its attribute "value" (as testbed/reduce_cib.py takes the test bed's); an
#                   element may be there without the attribute
# In both, a key of the section "cib" is an attribute of the element cib itself.

SECTIONS = ("configuration", "status")
ROOTS = ("have-quorum", "no-quorum-panic", "remote-tls-port")
# What every CIB has besides: patchsets of format 2, and no schema (the requests are made up).
FIXED = {"crm_feature_set": "3.19.6", "validate-with": "none"}

Change = tuple[str, int, int | None]  # section, number, value (None: removed)


def key(section: str, n: int) -> dict[str, Any]:
    return {"section": section, "id": n}


def entries(changes: list[Change]) -> list[dict[str, Any]]:
    return [{"key": key(s, n), "value": v} for s, n, v in changes]


def changes_of(items: list[dict[str, Any]]) -> list[Change]:
    return [(i["key"]["section"], i["key"]["id"], i["value"]) for i in items]


def elements(op: str, changes: list[Change], section: str) -> dict[int, str | None]:
    """The elements of a section that some changes name, in order, each with the value of its
    attribute "value" (None when they do not say one)."""
    out: dict[int, str | None] = {}
    for s, n, v in changes:
        if s != section:
            continue
        if op == "cib_elements":
            out[n] = None if v is None else str(v)
        elif n % 2:
            out[n // 2] = None if v is None else str(v)
        else:
            out.setdefault(n // 2)
    return out


def item(section: str, n: int, value: str | None = None) -> str:
    return f'<item id="{section[0]}{n}"' + (f' value="{value}"/>' if value is not None else "/>")


def section_xml(op: str, changes: list[Change], section: str) -> str:
    items = "".join(item(section, n, v) for n, v in elements(op, changes, section).items())
    return f"<{section}>{items}</{section}>"


def root_attributes(changes: list[Change]) -> str:
    return "".join(f' {ROOTS[n]}="{v}"' for s, n, v in changes if s == "cib")


def cib_xml(op: str, cib: dict[str, Any]) -> str:
    """A whole CIB, its elements in the order of their keys."""
    changes = changes_of(cib["content"])
    head = dict(FIXED) | dict(zip(FIELDS, cib["version"].split("."), strict=True))
    return ("<cib" + "".join(f' {k}="{v}"' for k, v in head.items()) + root_attributes(changes)
            + ">" + "".join(section_xml(op, changes, s) for s in SECTIONS) + "</cib>")


def operation(op: str, r: dict[str, Any]) -> str:
    """The harness's operation for a patch or a modify: <op> <flags> <section> <input>.

    `form` says how a request that can be made in several ways is made (`item` when it is absent);
    pcmk-model ignores it:
    `whole` (an update of the whole CIB), `section` (of its section), `item` (of an element alone),
    `xpath` (a removal by XPath). A modify is of an element alone, and may create it, as
    `cibadmin --modify --allow-create`."""
    changes = changes_of([r] if "key" in r else r["changes"])
    form = r.get("form")
    needs = changes_of(r.get("needs", []))
    sections = [s for s in SECTIONS if any(c[0] == s for c in changes)]
    removes = all(v is None for _, _, v in changes)
    if form == "xpath":
        condition = ""
        if needs:
            [(_, _, value)] = needs
            condition = f" and @value='{value}'"
        path = "|".join(f"//item[@id='{s[0]}{n}'{condition}]"
                        for s in sections for n in elements(op, changes, s))
        return f"delete xm {encode_str(path)} null"
    if form == "whole":
        body = "".join(section_xml(op, changes, s) for s in sections)
        return f"modify - null {encode_str(f'<cib{root_attributes(changes)}>{body}</cib>')}"
    [section] = sections
    if form == "section":
        xml = section_xml(op, changes, section)
    else:
        [xml] = [item(section, n, v) for n, v in elements(op, changes, section).items()]
    flags = "-" if removes or r.get("strict") else "c"
    return f'{"delete" if removes else "modify"} {flags} {encode_str(section)} {encode_str(xml)}'


def perform_line(op: str, inp: dict[str, Any]) -> str:
    out = []
    for r in inp["requests"]:
        if r["op"] == "replace":
            out.append(f'replace - null {encode_str(cib_xml(op, r["cib"]))}')
        elif r["op"] == "transaction":
            forms = r.get("forms", [None] * len(r["requests"]))
            subs = [operation(op, {"changes": c, "form": f})
                    for c, f in zip(r["requests"], forms, strict=True)]
            out.append(" ".join(["commit", str(len(subs)), *subs]))
        else:
            out.append(operation(op, r))
    return " ".join(["perform", encode_str(cib_xml(op, inp["cib"])), str(len(out)), *out])


def content(op: str, text: str) -> tuple[str, list[dict[str, Any]]]:
    """The version and the content of the CIB `text` as the model has them: sorted by key, so the
    order of the elements is not compared. Anything in the CIB that the requests cannot have put
    there raises ValueError."""
    try:
        root = ET.fromstring(text)
    except ET.ParseError as error:
        raise ValueError(f"not XML: {text}") from error
    attributes = dict(root.attrib)
    version_text = ".".join(attributes.pop(f, "") for f in FIELDS)
    items = [e for section in root for e in section]
    if ({k: attributes.pop(k, None) for k in FIXED} != FIXED or [c.tag for c in root] != list(SECTIONS)
            or any(section.attrib for section in root) or any(root.itertext())
            or any(e.tag != "item" or len(e) or "id" not in e.attrib or e.attrib.keys() - {"id", "value"}
                   or (op == "cib_elements" and "value" not in e.attrib) for e in items)):
        raise ValueError(f"not a CIB of these requests: {text}")
    found: list[tuple[int, int, int]] = []
    for at, section in enumerate(root):
        for e in section:
            n = int(e.attrib["id"].removeprefix(section.tag[0]))  # ValueError for another prefix
            value = e.attrib.get("value")
            if op == "cib_elements":
                found.append((at, n, int(e.attrib["value"])))
            else:
                found += [(at, 2 * n, 1)] + ([] if value is None else [(at, 2 * n + 1, int(value))])
    found += [(2, ROOTS.index(k), int(v)) for k, v in attributes.items()]
    names = (*SECTIONS, "cib")
    return version_text, entries([(names[at], n, v) for at, n, v in sorted(found)])


def normalize(op: str, value: object) -> object:
    """The harness answers the CIB as XML after each request, pcmk-model its version and content:
    take the XML apart (`content`, which drops the order of the elements). What is not such an
    answer, or a CIB that the requests cannot make, stays as it is, and so differs from the model's."""
    if op not in CONTENT_OPS or not isinstance(value, list):
        return value
    out: list[object] = []
    for step in value:
        if isinstance(step, dict) and "xml" in step:
            with contextlib.suppress(ValueError):
                v, c = content(op, step["xml"])
                step = {"rc": step.get("rc"), "config": step.get("config"), "version": v, "content": c}
        out.append(step)
    return out


CONTENT_OPS = ("cib_elements", "cib_attributes")


# ---- the hand-written requests on the content ----

def sets(op: str, section: str, n: int, value: int) -> list[Change]:
    """The changes that set element `n` of a section to a value (and create it); not for the
    section "cib", whose keys are attributes."""
    if op == "cib_elements":
        return [(section, n, value)]
    return [(section, 2 * n, 1), (section, 2 * n + 1, value)]


def unsets(op: str, section: str, n: int) -> list[Change]:
    """The changes that remove element `n` of a section."""
    if op == "cib_elements":
        return [(section, n, None)]
    return [(section, 2 * n, None), (section, 2 * n + 1, None)]


def patch(changes: list[Change], form: str) -> dict[str, Any]:
    return {"op": "patch", "changes": entries(changes), "form": form}


def transaction(subs: list[tuple[list[Change], str]]) -> dict[str, Any]:
    return {"op": "transaction", "requests": [entries(c) for c, _ in subs],
            "forms": [f for _, f in subs]}


def whole(v: str, changes: list[Change]) -> dict[str, Any]:
    """A CIB of a version, with its content sorted as the model holds it."""
    order = (*SECTIONS, "cib")
    return {"version": v, "content": entries(sorted(changes, key=lambda c: (order.index(c[0]), c[1])))}


def updating(section: str, n: int, value: int) -> dict[str, Any]:
    """An update of element `n`, which has to be there: the request fails otherwise
    (cib_attributes)."""
    return {"op": "patch", "changes": entries([(section, 2 * n + 1, value)]), "form": "item",
            "needs": entries([(section, 2 * n, 1)]), "strict": True}


def removing_if(section: str, n: int, value: int) -> dict[str, Any]:
    """A removal of element `n` if its attribute has a value; otherwise it does nothing
    (cib_attributes)."""
    return {"op": "patch", "changes": entries([(section, 2 * n, None), (section, 2 * n + 1, None)]),
            "form": "xpath", "needs": entries([(section, 2 * n + 1, value)])}


def single_requests(op: str, base: list[Change]) -> list[dict[str, Any]]:
    """Requests that meet each case once, for a CIB with elements 0 and 1 of both sections at 1
    and the first attribute of cib at 1 (`base`), of version 1.5.3."""
    out: list[dict[str, Any]] = []
    for s in SECTIONS:
        other = SECTIONS[1 - SECTIONS.index(s)]
        for n in (0, 1, 2):  # the first, the last, a missing one
            for v in (1, 2):  # the value it has, another
                out += [patch(sets(op, s, n, v), f) for f in ("item", "section", "whole")]
                if op == "cib_elements":
                    out.append({"op": "modify", "key": key(s, n), "value": v})
                else:
                    out += [updating(s, n, v), removing_if(s, n, v)]
            out += [patch(unsets(op, s, n), f) for f in ("item", "section", "xpath")]
            if op == "cib_attributes":  # the element without its attribute
                out += [patch([(s, 2 * n, 1)], f) for f in ("item", "section", "whole")]
        out += [patch(sets(op, s, 0, 2) + sets(op, s, 2, 1), "section"),
                patch(unsets(op, s, 0) + unsets(op, s, 1), "section"),
                patch(unsets(op, s, 0) + unsets(op, other, 1), "xpath")]
        a, back = (sets(op, s, 0, 2), "section"), (sets(op, s, 0, 1), "section")
        gone, new = (unsets(op, s, 1), "xpath"), (sets(op, s, 2, 1), "section")
        there = (sets(op, other, 0, 2), "whole")
        out += [transaction(t) for t in (
            [a], [back], [a, back], [a, a], [a, there], [there, a], [gone], [new], [gone, new],
            [new, (unsets(op, s, 2), "item")], [gone, (sets(op, s, 1, 1), "item")],
            [(unsets(op, s, 0), "item"), (sets(op, s, 0, 1), "item")])]
    out += [transaction([]), patch([("cib", 0, 1)], "whole"), patch([("cib", 0, 2)], "whole"),
            patch([("cib", 1, 1)], "whole"),
            patch(sets(op, "status", 0, 2) + sets(op, "configuration", 0, 2), "whole")]
    contents = [base, base[:-1], [], [*base[:-1], ("cib", 0, 2)]]
    contents += [[c for c in base if c[0] != s] + sets(op, s, 0, 2) for s in SECTIONS]
    out += [{"op": "replace", "cib": whole(v, c)}
            for v in ("1.5.3", "1.5.2", "1.4.9", "0.9.9", "1.5.4", "1.6.0", "2.0.0") for c in contents]
    return out


def content_requests(op: str) -> Iterator[dict[str, Any]]:
    """Every single request, alone, after a refused replacement, and before and after a change of
    each section; and the counting next to INT_MAX."""
    base = [c for s in SECTIONS for n in (0, 1) for c in sets(op, s, n, 1)] + [("cib", 0, 1)]
    singles = single_requests(op, base)
    old = {"op": "replace", "cib": whole("0.0.0", [])}
    changes = [patch(sets(op, s, n, 3), "section") for s in SECTIONS for n in (0, 2)]
    for r in singles:
        for seq in ([r], [old, r], *([c, r] for c in changes), *([r, c] for c in changes),
                    *([old, c, r] for c in changes)):
            yield {"op": op, "input": {"cib": whole("1.5.3", base), "requests": seq}}
    for v in (f"0.{INT_MAX - 1}.0", f"0.0.{INT_MAX - 1}", f"{INT_MAX}.0.0"):
        for c in changes:
            yield {"op": op, "input": {"cib": whole(v, base), "requests": [c]}}


# The random inputs are not mutated (pyproject.toml, [tool.mutmut]), for the reason given
# in difftest/scores.py; test_cib_random_requests_reach_the_kinds_of_input
# (tests/scripts/test_difftest.py) checks that every kind of input occurs.
# pragma: no mutate start
def small(rng: random.Random) -> str:
    return str(rng.randint(0, 3))


def value(rng: random.Random) -> str | None:
    kind = rng.randrange(6)
    if kind <= 2:
        return small(rng)
    if kind == 3:
        return rng.choice(EDGE_VALUES)
    if kind == 4:
        return str(rng.randint(0, 10**6))
    return str(rng.randint(INT_MIN, INT_MAX))


def random_version(rng: random.Random) -> dict[str, Any]:
    return version(value(rng), value(rng), value(rng))


def near(rng: random.Random, v: dict[str, Any]) -> dict[str, Any]:
    """A version that differs from `v` in one field, often by one: the cases where the
    order of the comparisons matters."""
    w = dict(v)
    f = rng.choice(FIELDS)
    old = w[f]
    if old is not None and old.lstrip("-").isdigit() and rng.randrange(3):
        w[f] = str(int(old) + rng.choice([-1, 1]))
    else:
        w[f] = value(rng)
    return w


def related(rng: random.Random, v: dict[str, Any]) -> dict[str, Any]:
    kind = rng.randrange(4)
    if kind == 0:
        return dict(v)
    if kind == 1:
        return random_version(rng)
    return near(rng, v)


def element(rng: random.Random, current: dict[str, Any]) -> dict[str, Any] | None:
    return None if rng.randrange(4) == 0 else related(rng, current)


def random_patch(rng: random.Random) -> dict[str, Any]:
    current = random_version(rng)
    fmt = rng.choice(["1", "2", "2", rng.choice(FORMATS)])
    return {"current": current, "format": fmt, "removed": element(rng, current),
            "added": element(rng, current), "in_cib": rng.random() < 0.5}


def random_changes(rng: random.Random, op: str) -> tuple[list[Change], str]:
    """The changes of a patch, and a form it can have."""
    section = rng.choice(SECTIONS)
    ns = rng.sample(range(4), rng.choice([1, 1, 1, 2, 3]))
    kind = rng.randrange(8)
    if op == "cib_attributes" and rng.randrange(6) == 0:  # elements without their attributes
        return [(section, 2 * n, 1) for n in ns], "section"
    if kind <= 2:
        return ([c for n in ns for c in sets(op, section, n, rng.randint(1, 3))],
                "section" if len(ns) > 1 else rng.choice(["item", "section"]))
    if kind == 3:
        return [c for s in SECTIONS for n in ns for c in sets(op, s, n, rng.randint(1, 3))], "whole"
    if kind == 4:
        return [("cib", rng.randrange(len(ROOTS)), rng.randint(1, 3))], "whole"
    if kind == 5:
        return [c for s in SECTIONS for n in ns for c in unsets(op, s, n)], "xpath"
    return ([c for n in ns for c in unsets(op, section, n)],
            "section" if len(ns) > 1 else rng.choice(["item", "section", "xpath"]))


def random_content(rng: random.Random, op: str) -> list[Change]:
    return ([c for s in SECTIONS for n in range(4) if rng.random() < 0.6
             for c in sets(op, s, n, rng.randint(1, 3))[:1 if rng.randrange(5) == 0 else 2]]
            + [("cib", n, rng.randint(1, 3)) for n in range(len(ROOTS)) if rng.random() < 0.5])


def random_request(rng: random.Random, op: str, v: list[int], cib: list[Change]) -> dict[str, Any]:
    kind = rng.randrange(10)
    if kind <= 1:
        near_v = list(v)
        near_v[rng.randrange(3)] += rng.choice([-1, 0, 1, 2])
        return {"op": "replace", "cib": whole(".".join(str(max(x, 0)) for x in near_v),
                                              cib if rng.randrange(3) == 0 else random_content(rng, op))}
    if kind <= 4:
        return transaction([random_changes(rng, op) for _ in range(rng.randint(1, 3))])
    if kind <= 6:
        section, n, value = rng.choice(SECTIONS), rng.randrange(4), rng.randint(1, 3)
        if op == "cib_elements":
            return {"op": "modify", "key": key(section, n), "value": value}
        present = rng.choice([None, 1, 2, 3])
        return updating(section, n, value) if present is None else removing_if(section, n, present)
    return patch(*random_changes(rng, op))


def random_content_request(rng: random.Random, op: str) -> dict[str, Any]:
    v = [rng.randint(0, 3) for _ in range(3)]
    cib = random_content(rng, op)
    return {"op": op, "input": {"cib": whole(".".join(map(str, v)), cib),
                                "requests": [random_request(rng, op, v, cib)
                                             for _ in range(rng.randint(1, 4))]}}


# pragma: no mutate end
def requests(seed: int, count: int) -> Iterator[dict[str, Any]]:
    """Every boundary case, then `count` random requests of each operation."""
    grid = [version(*(str(x) for x in t)) for t in itertools.product(range(3), repeat=3)]
    for a in grid:
        for b in grid:
            yield {"op": "cib_replace", "input": {"existing": a, "replacement": b}}
    base = version("1", "1", "1")
    for f in FIELDS:
        for s in EDGE_VALUES:
            w = {**base, f: s}
            yield {"op": "cib_replace", "input": {"existing": base, "replacement": w}}
            yield {"op": "cib_replace", "input": {"existing": w, "replacement": base}}
    for current in PATCH_CURRENT:
        for fmt in FORMATS:
            for removed in (None, current, *PATCH_REMOVED):
                for added in (None, current, *PATCH_ADDED):
                    for in_cib in (False, True):
                        yield {"op": "cib_apply_patchset",
                               "input": {"current": current, "format": fmt, "removed": removed,
                                         "added": added, "in_cib": in_cib}}
    for op in CONTENT_OPS:
        yield from content_requests(op)

    rng = random.Random(seed)
    for _ in range(count):
        a = random_version(rng)
        yield {"op": "cib_replace", "input": {"existing": a, "replacement": related(rng, a)}}
        yield {"op": "cib_apply_patchset", "input": random_patch(rng)}
        for op in CONTENT_OPS:
            yield random_content_request(rng, op)


def encode_version(v: Any) -> str:
    """The three tokens of a version; anything that is not an object reads as absent
    attributes (pcmk-model answers error for it, which is a disagreement anyway)."""
    if not isinstance(v, dict):
        v = {}
    return " ".join(encode_str(v.get(f)) for f in FIELDS)


def to_oracle(req: dict[str, Any]) -> str:
    """The harness line for a request (see difftest/scores.py: to_oracle)."""
    op, inp = req["op"], req["input"]
    if op == "cib_replace":
        return f'replace {encode_version(inp.get("existing"))} {encode_version(inp.get("replacement"))}'
    if op == "cib_apply_patchset":
        removed, added = inp.get("removed"), inp.get("added")
        return " ".join([
            "patch", encode_version(inp.get("current")), encode_str(inp.get("format")),
            "1" if inp.get("in_cib") is True else "0",
            "0" if removed is None else "1", encode_version(removed),
            "0" if added is None else "1", encode_version(added),
        ])
    if op in CONTENT_OPS:
        return perform_line(op, inp)
    raise ValueError(f"not a CIB operation: {op}")
