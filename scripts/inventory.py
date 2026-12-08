#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Check and report the inventory: suspected bugs, the scope of the search, and what was run.

    python3 -I scripts/inventory.py check
    python3 -I scripts/inventory.py report
    python3 -I scripts/inventory.py new-finding --title T --kind K --subsystem S --how H
    python3 -I scripts/inventory.py add-campaign FILE

The inventory (formats in findings/README.md and coverage/README.md):

* findings/F-NNNN.md: one suspected bug of Pacemaker, a JSON metadata block followed by
  Markdown;
* coverage/<area>.json: the scope of an area: its targets with their goals, the faults the
  area's models and tests consider, and what is out of scope;
* coverage/faults.json: the vocabulary of faults, shared by models and the test bed;
* coverage/campaigns/C-NNNN.json: one run that was made (a differential test, an exhaustive
  exploration, a trace validation or test-bed runs judged by external checks), with its
  parameters and results.

Findings that must not be public yet are kept in the same format outside the tree, by
default in `pcmk-private-findings/` inside the git directory (`--private DIR`); `check` and
`report` read them too, and identifiers are shared.

Exit status of `check`: 0 when the inventory is consistent, 1 when it is not, 2 on a usage
error.
"""

from __future__ import annotations

import argparse
import datetime
import json
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, TypeGuard

DEFAULT_ROOT = Path(__file__).resolve().parents[1]
PACEMAKER = "2.1.11"

FINDING_STATUS = (
    "suspected", "reproduced-model", "reproduced-impl", "confirmed",
    "not-a-bug", "intended", "duplicate", "fixed-upstream",
)
FINDING_KIND = ("spec-mismatch", "undefined-behaviour", "crash", "safety", "liveness", "documentation")
FINDING_HOW = ("model-writing", "proof", "difftest", "explore", "trace", "testbed", "review")
EVIDENCE_TYPES = ("lean", "corpus", "campaign", "upstream", "doc")
UPSTREAM_MAIN_RESULT = ("reproduces", "fixed", "unknown")
TARGET_KIND = ("difftest", "explore", "trace", "testbed", "proof")
CAMPAIGN_KIND = ("difftest", "explore", "trace", "testbed")
CORPUS_CLASS = ("model-bug", "implementation-bug", "intended")

FINDING_KEYS = {
    "id", "title", "status", "kind", "subsystem", "upstream", "discovered", "evidence",
    "upstream_main", "report", "fork_issue", "duplicate_of",
}
# Details of a finding are published as an issue on the maintainer's fork of Pacemaker
# (scripts/fork_issue.py); nothing is ever filed upstream by the project's tools.
FORK_REPO = "takayuki-nagata/pacemaker"
FORK_ISSUE = re.compile(r"https://github\.com/" + re.escape(FORK_REPO) + r"/issues/[1-9][0-9]*")
FINDING_REQUIRED = FINDING_KEYS - {"duplicate_of"}
CAMPAIGN_KEYS = {
    "id", "date", "kind", "area", "targets", "commit", "pacemaker", "image", "params",
    "result", "triage",
}
CAMPAIGN_REQUIRED = CAMPAIGN_KEYS - {"image", "triage"}
# kind -> (params, result): required keys
CAMPAIGN_SHAPE = {
    "difftest": (("seed", "count"), ("compared", "agree", "disagree", "skipped")),
    "explore": (("model", "properties", "bounds"), ("states", "complete", "violations")),
    "trace": (("scenario", "faults", "workload", "runs"), ("events", "accepted", "rejected")),
    "testbed": (("scenario", "faults", "workload", "runs"), ("events", "passed", "failed")),
}
FAILURE_KEY = {"difftest": "disagree", "explore": "violations", "trace": "rejected", "testbed": "failed"}
# kind -> (key of the runs that succeeded, key of the runs that failed), for kinds counted in runs
RUN_KEYS = {"trace": ("accepted", "rejected"), "testbed": ("passed", "failed")}
# kind -> the directory a triage entry {"corpus": ...} of its campaigns must be in
CORPUS_DIR = {"difftest": "difftest/corpus/", "explore": "difftest/corpus/",
              "trace": "difftest/corpus/", "testbed": "testbed/corpus/"}

FINDING_ID = re.compile(r"F-\d{4}")
CAMPAIGN_ID = re.compile(r"C-\d{4}")
NAME = re.compile(r"[a-z][a-z0-9-]*")
DATE = re.compile(r"\d{4}-\d{2}-\d{2}")
SHA = re.compile(r"[0-9a-f]{40}")
UPSTREAM_REF = re.compile(r"(?P<path>[\w./+-]+):(?P<func>[A-Za-z_]\w*) @ Pacemaker-" + re.escape(PACEMAKER))
LEAN_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|opaque|class)\s+([^\s:({\[]+)",
    re.M,
)
LEAN_NAMESPACE = re.compile(r"^\s*(namespace|end)\s+([\w.]+)\s*$", re.M)
LEAN_BLOCK_COMMENT = re.compile(r"/-.*?-/", re.S)  # docstrings too; nesting is not handled
LEAN_LINE_COMMENT = re.compile(r"--[^\n]*")


# --------------------------------------------------------------------------- loading


@dataclass
class Finding:
    path: Path
    meta: dict[str, Any]
    body: str
    private: bool = False


@dataclass
class Inventory:
    root: Path
    findings: list[Finding] = field(default_factory=list)
    areas: dict[str, tuple[Path, dict[str, Any]]] = field(default_factory=dict)
    faults: dict[str, Any] | None = None
    campaigns: list[tuple[Path, dict[str, Any]]] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)

    def rel(self, path: Path) -> str:
        try:
            return str(path.relative_to(self.root))
        except ValueError:
            return str(path)

    def err(self, path: Path, msg: str) -> None:
        self.errors.append(f"{self.rel(path)}: {msg}")


def default_private_dir(root: Path) -> Path | None:
    try:
        out = subprocess.run(
            ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
            cwd=root, capture_output=True, text=True, check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    return Path(out) / "pcmk-private-findings"


def read_text(path: Path) -> tuple[str | None, str | None]:
    """(text, error) of a UTF-8 file."""
    try:
        return path.read_text(encoding="utf-8"), None
    except UnicodeDecodeError:
        return None, "not valid UTF-8"
    except OSError as e:
        return None, f"cannot be read: {e.strerror or e}"


def parse_finding(path: Path) -> tuple[dict[str, Any] | None, str, str | None]:
    """(metadata, body, error) of a finding file."""
    text, error = read_text(path)
    if text is None:
        return None, "", error
    if not text.startswith("```json\n"):
        return None, "", "must start with a ```json metadata block"
    end = text.find("\n```\n", len("```json\n") - 1)
    if end < 0:
        return None, "", "the ```json metadata block is not closed"
    try:
        meta = json.loads(text[len("```json\n"):end + 1])
    except json.JSONDecodeError as e:
        return None, "", f"metadata is not valid JSON: {e}"
    if not isinstance(meta, dict):
        return None, "", "metadata must be a JSON object"
    return meta, text[end + len("\n```\n"):], None


def load_json(inv: Inventory, path: Path) -> dict[str, Any] | None:
    text, error = read_text(path)
    if text is None:
        inv.err(path, error or "unreadable")
        return None
    try:
        data = json.loads(text)
    except json.JSONDecodeError as e:
        inv.err(path, f"not valid JSON: {e}")
        return None
    if not isinstance(data, dict):
        inv.err(path, "must be a JSON object")
        return None
    return data


def load(root: Path, private: Path | None) -> Inventory:
    inv = Inventory(root)
    dirs = [(root / "findings", False)] + ([(private, True)] if private and private.is_dir() else [])
    for d, is_private in dirs:
        if not d.is_dir():
            continue
        for path in sorted(d.iterdir()):
            if path.name in (".gitkeep", "README.md"):
                continue
            if not (path.is_file() and path.suffix == ".md" and FINDING_ID.fullmatch(path.stem)):
                inv.err(path, "a finding file must be named F-NNNN.md")
                continue
            meta, body, error = parse_finding(path)
            if meta is None:
                inv.err(path, error or "unreadable")
            else:
                inv.findings.append(Finding(path, meta, body, is_private))
    cov = root / "coverage"
    faults_path = cov / "faults.json"
    if faults_path.is_file():
        inv.faults = load_json(inv, faults_path)
    else:
        inv.err(faults_path, "missing")
    if cov.is_dir():
        for path in sorted(cov.glob("*.json")):
            if path.name == "faults.json":
                continue
            if not path.is_file():
                inv.err(path, "not a file")
                continue
            data = load_json(inv, path)
            if data is not None:
                inv.areas[path.stem] = (path, data)
    camp = cov / "campaigns"
    if camp.is_dir():
        for path in sorted(camp.iterdir()):
            if path.name == ".gitkeep":
                continue
            if not (path.is_file() and path.suffix == ".json" and CAMPAIGN_ID.fullmatch(path.stem)):
                inv.err(path, "a campaign file must be named C-NNNN.json")
                continue
            data = load_json(inv, path)
            if data is not None:
                inv.campaigns.append((path, data))
    return inv


# --------------------------------------------------------------------------- references


class Refs:
    """What references may point at: Lean declarations, upstream functions, corpus lines."""

    def __init__(self, root: Path):
        self.root = root
        self._lean: set[str] | None = None
        self._upstream: dict[str, str | None] = {}

    def lean_names(self) -> set[str]:
        if self._lean is None:
            names: set[str] = set()
            for path in sorted((self.root / "PcmkVerif").rglob("*.lean")):
                src, _ = read_text(path)
                if src is None:
                    continue
                src = LEAN_LINE_COMMENT.sub("", LEAN_BLOCK_COMMENT.sub("", src))
                events = [(m.start(), "ns", m.group(1), m.group(2)) for m in LEAN_NAMESPACE.finditer(src)]
                events += [(m.start(), "decl", None, m.group(1)) for m in LEAN_DECL.finditer(src)]
                stack: list[str] = []
                for _, what, verb, name in sorted(events):
                    if what == "ns":
                        if verb == "namespace":
                            stack.append(name)
                        elif stack and stack[-1] == name:
                            stack.pop()
                    else:
                        names.add(".".join(stack + [name]))
            self._lean = names
        return self._lean

    def upstream_source(self, rel: str) -> str | None:
        if rel not in self._upstream:
            path = self.root / "upstream" / "pacemaker" / rel
            if ".." in Path(rel).parts or not path.is_file():
                self._upstream[rel] = None
            else:
                self._upstream[rel] = path.read_text(encoding="utf-8", errors="replace")
        return self._upstream[rel]

    @staticmethod
    def definition_line(src: str, func: str) -> int | None:
        """Line (from 1) where a C function is defined: its name at column 0, or after its
        return type, followed by '(' on a line that does not end a declaration."""
        pattern = re.compile(r"(?:[A-Za-z_][\w \t*]*[ \t*])?" + re.escape(func) + r"\s*\(")
        for n, line in enumerate(src.splitlines(), 1):
            if pattern.match(line) and not line.rstrip().endswith(";"):
                return n
        return None

    def upstream_error(self, ref: object) -> str | None:
        if not isinstance(ref, str):
            return f"upstream reference {ref!r} must be a string"
        m = UPSTREAM_REF.fullmatch(ref)
        if not m:
            return f"upstream reference {ref!r} must read '<path>:<function> @ Pacemaker-{PACEMAKER}'"
        rel = m.group("path")
        src = self.upstream_source(rel)
        if src is None:
            return f"upstream file {rel} not found in upstream/pacemaker"
        if self.definition_line(src, m.group("func")) is None:
            return f"no definition of {m.group('func')} in upstream {rel}"
        return None

    def repo_file(self, rel: object, under: str = "") -> Path | None:
        if not isinstance(rel, str) or not rel or Path(rel).is_absolute() or ".." in Path(rel).parts:
            return None
        if under and not rel.startswith(under):
            return None
        path = self.root / rel
        return path if path.is_file() else None


# --------------------------------------------------------------------------- checks


def is_date(v: object) -> bool:
    if not isinstance(v, str) or not DATE.fullmatch(v):
        return False
    try:
        datetime.date.fromisoformat(v)
    except ValueError:
        return False
    return True


def is_count(v: object) -> TypeGuard[int]:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def check_faults(inv: Inventory) -> set[str]:
    path = inv.root / "coverage" / "faults.json"
    data = inv.faults
    if data is None:
        return set()
    ids: set[str] = set()
    for key in data:
        if key not in ("faults", "out_of_scope"):
            inv.err(path, f"unknown key {key!r}")
    faults = data.get("faults")
    if not isinstance(faults, list) or not faults:
        inv.err(path, "'faults' must be a non-empty list")
        faults = []
    for f in faults:
        if not isinstance(f, dict) or set(f) != {"id", "description", "model", "inject"}:
            inv.err(path, f"each fault needs exactly id, description, model, inject: {f!r}")
            continue
        if not isinstance(f["id"], str) or not NAME.fullmatch(f["id"]):
            inv.err(path, f"bad fault id {f['id']!r}")
        elif f["id"] in ids:
            inv.err(path, f"duplicate fault id {f['id']}")
        else:
            ids.add(f["id"])
    oos = data.get("out_of_scope")
    if not isinstance(oos, list) or not all(isinstance(s, str) for s in oos):
        inv.err(path, "'out_of_scope' must be a list of strings")
    return ids


def check_upstream_list(inv: Inventory, refs: Refs, path: Path, value: object) -> None:
    if not isinstance(value, list) or not all(isinstance(r, str) for r in value):
        inv.err(path, "'upstream' must be a list of strings")
        return
    for r in value:
        e = refs.upstream_error(r)
        if e:
            inv.err(path, e)


def check_goal(inv: Inventory, refs: Refs, path: Path, tid: str, kind: str, goal: object,
               fault_model: set[str]) -> None:
    where = f"target {tid}: goal"
    if not isinstance(goal, dict):
        inv.err(path, f"{where} must be an object")
        return
    if kind == "difftest":
        if set(goal) != {"compared"} or not is_count(goal["compared"]) or goal["compared"] == 0:
            inv.err(path, f"{where} of a difftest target is {{\"compared\": <positive count>}}")
    elif kind in RUN_KEYS:
        if set(goal) != {"runs"} or not is_count(goal["runs"]) or goal["runs"] == 0:
            inv.err(path, f"{where} of a {kind} target is {{\"runs\": <positive count>}}")
    elif kind == "proof":
        names = goal.get("theorems")
        if set(goal) != {"theorems"} or not isinstance(names, list) or not names:
            inv.err(path, f"{where} of a proof target is {{\"theorems\": [<Lean names>]}}")
            return
        for n in names:
            if not isinstance(n, str) or n not in refs.lean_names():
                inv.err(path, f"{where}: Lean declaration {n!r} not found under PcmkVerif/")
    elif kind == "explore":
        check_bounds(inv, path, where, goal, fault_model)


def check_bounds(inv: Inventory, path: Path, where: str, bounds: object, fault_model: set[str]) -> None:
    if not isinstance(bounds, dict) or not bounds:
        inv.err(path, f"{where} must be a non-empty object of bounds")
        return
    for k, v in bounds.items():
        if k == "faults":
            if not isinstance(v, dict) or not all(is_count(n) for n in v.values()):
                inv.err(path, f"{where}: 'faults' maps fault ids to counts")
                continue
            for fid in v:
                if fid not in fault_model:
                    inv.err(path, f"{where}: fault {fid!r} is not in the area's fault_model")
        elif not is_count(v):
            inv.err(path, f"{where}: bound {k!r} must be a count")


def check_areas(inv: Inventory, refs: Refs, fault_ids: set[str]) -> dict[str, tuple[str, str, set[str]]]:
    """Returns target id -> (area, kind, fault model of the area)."""
    targets: dict[str, tuple[str, str, set[str]]] = {}
    for name, (path, data) in inv.areas.items():
        for key in data:
            if key not in ("area", "targets", "fault_model", "out_of_scope"):
                inv.err(path, f"unknown key {key!r}")
        if data.get("area") != name:
            inv.err(path, f"'area' must be {name!r}, the file name")
        fm = data.get("fault_model", [])
        if not isinstance(fm, list) or not all(isinstance(f, str) for f in fm):
            inv.err(path, "'fault_model' must be a list of fault ids")
            fm = []
        for f in fm:
            if f not in fault_ids:
                inv.err(path, f"fault {f!r} is not defined in coverage/faults.json")
        fault_model = set(fm)
        oos = data.get("out_of_scope", [])
        if not isinstance(oos, list) or not all(isinstance(s, str) for s in oos):
            inv.err(path, "'out_of_scope' must be a list of strings")
        ts = data.get("targets")
        if not isinstance(ts, list) or not ts:
            inv.err(path, "'targets' must be a non-empty list")
            continue
        for t in ts:
            if not isinstance(t, dict):
                inv.err(path, "each target must be an object")
                continue
            extra = set(t) - {"id", "kind", "description", "upstream", "goal"}
            missing = {"id", "kind", "description", "upstream", "goal"} - set(t)
            if extra or missing:
                inv.err(path, f"target {t.get('id')!r}: unknown keys {sorted(extra)}, missing {sorted(missing)}")
                continue
            tid, kind = t["id"], t["kind"]
            if not isinstance(tid, str) or not tid.startswith(name + "/"):
                inv.err(path, f"target id {tid!r} must start with '{name}/'")
                continue
            if tid in targets:
                inv.err(path, f"duplicate target id {tid}")
                continue
            if kind not in TARGET_KIND:
                inv.err(path, f"target {tid}: kind must be one of {', '.join(TARGET_KIND)}")
                continue
            if not isinstance(t["description"], str) or not t["description"]:
                inv.err(path, f"target {tid}: 'description' must be a non-empty string")
            check_upstream_list(inv, refs, path, t["upstream"])
            check_goal(inv, refs, path, tid, kind, t["goal"], fault_model)
            targets[tid] = (name, kind, fault_model)
    return targets


def check_findings(inv: Inventory, refs: Refs, campaign_triage: dict[str, set[str]]) -> dict[str, bool]:
    """Returns finding id -> whether the finding is private."""
    ids: dict[str, Path] = {}
    private: dict[str, bool] = {}
    for f in inv.findings:
        fid = f.meta.get("id")
        if fid != f.path.stem:
            inv.err(f.path, f"'id' must be {f.path.stem!r}, the file name")
        elif fid in ids:
            inv.err(f.path, f"duplicate finding id {fid} (also {inv.rel(ids[fid])})")
        else:
            ids[fid] = f.path
            private[fid] = f.private
    for f in inv.findings:
        m, path = f.meta, f.path
        extra, missing = set(m) - FINDING_KEYS, FINDING_REQUIRED - set(m)
        if extra or missing:
            inv.err(path, f"unknown keys {sorted(extra)}, missing keys {sorted(missing)}")
            continue
        if not isinstance(m["title"], str) or not m["title"]:
            inv.err(path, "'title' must be a non-empty string")
        if m["status"] not in FINDING_STATUS:
            inv.err(path, f"'status' must be one of {', '.join(FINDING_STATUS)}")
        if m["kind"] not in FINDING_KIND:
            inv.err(path, f"'kind' must be one of {', '.join(FINDING_KIND)}")
        if not isinstance(m["subsystem"], str) or not m["subsystem"]:
            inv.err(path, "'subsystem' must be a non-empty string")
        check_upstream_list(inv, refs, path, m["upstream"])
        d = m["discovered"]
        if not (isinstance(d, dict) and set(d) == {"date", "how"} and is_date(d["date"])
                and d["how"] in FINDING_HOW):
            inv.err(path, f"'discovered' is {{\"date\": YYYY-MM-DD, \"how\": one of {', '.join(FINDING_HOW)}}}")
        ev = m["evidence"]
        if not isinstance(ev, list):
            inv.err(path, "'evidence' must be a list")
            ev = []
        for e in ev:
            check_evidence(inv, refs, path, e, campaign_triage)
        um = m["upstream_main"]
        if um is not None and not (
            isinstance(um, dict) and set(um) == {"checked", "commit", "result"} and is_date(um["checked"])
            and isinstance(um["commit"], str) and SHA.fullmatch(um["commit"])
            and um["result"] in UPSTREAM_MAIN_RESULT
        ):
            inv.err(path, "'upstream_main' is null or {\"checked\": date, \"commit\": sha, \"result\": "
                    + " | ".join(UPSTREAM_MAIN_RESULT) + "}")
        if m["report"] is not None and not (isinstance(m["report"], str) and m["report"].startswith("https://")):
            inv.err(path, "'report' is null or an https URL")
        fi = m["fork_issue"]
        if fi is not None and not (isinstance(fi, str) and FORK_ISSUE.fullmatch(fi)):
            inv.err(path, f"'fork_issue' is null or https://github.com/{FORK_REPO}/issues/<n>")
        if fi is not None and f.private:
            inv.err(path, "a private finding has no 'fork_issue': the fork is public")
        status = m["status"]
        if status == "duplicate":
            dup = m.get("duplicate_of")
            if not isinstance(dup, str) or dup not in ids or dup == m["id"]:
                inv.err(path, "a duplicate needs 'duplicate_of', the id of another finding")
            elif private.get(dup) and not f.private:
                inv.err(path, f"'duplicate_of' names {dup}, which is private")
        elif "duplicate_of" in m:
            inv.err(path, "'duplicate_of' is only for status duplicate")
        if status == "fixed-upstream" and not (isinstance(um, dict) and um.get("result") == "fixed"):
            inv.err(path, "status fixed-upstream needs upstream_main.result 'fixed'")
        fid = m["id"]
        in_impl = any(
            isinstance(e, dict) and (
                e.get("type") == "corpus"
                or (e.get("type") == "campaign" and fid in campaign_triage.get(str(e.get("id")), set()))
            )
            for e in ev
        )
        in_source = any(isinstance(e, dict) and e.get("type") == "upstream" for e in ev)
        in_model = in_impl or any(isinstance(e, dict) and e.get("type") in ("lean", "campaign") for e in ev)
        if status == "reproduced-model" and not in_model:
            inv.err(path, "status reproduced-model needs a Lean declaration or a campaign as evidence")
        if status == "reproduced-impl" and not in_impl:
            inv.err(path, "status reproduced-impl needs a corpus line, or a campaign that triaged "
                          "its failures to this finding")
        if status == "confirmed" and not (in_impl or (m["kind"] == "undefined-behaviour" and in_source)):
            inv.err(path, "status confirmed needs a reproduction in Pacemaker (corpus line, or a "
                          "campaign that triaged its failures to this finding) or, for "
                          "undefined-behaviour, the upstream lines that show it")
        if not re.search(r"^## Summary\s*\n\s*\S", f.body, re.M):
            inv.err(path, "the body needs a non-empty '## Summary' section")
    return private


def check_evidence(inv: Inventory, refs: Refs, path: Path, e: object,
                   campaign_triage: dict[str, set[str]]) -> None:
    if not isinstance(e, dict) or e.get("type") not in EVIDENCE_TYPES:
        inv.err(path, f"evidence {e!r}: 'type' must be one of {', '.join(EVIDENCE_TYPES)}")
        return
    t = e["type"]
    if t == "lean":
        if set(e) != {"type", "name"} or not isinstance(e["name"], str) or e["name"] not in refs.lean_names():
            inv.err(path, f"evidence {e!r}: Lean declaration not found under PcmkVerif/")
    elif t == "campaign":
        if set(e) != {"type", "id"} or not isinstance(e["id"], str) or e["id"] not in campaign_triage:
            inv.err(path, f"evidence {e!r}: no such campaign")
    elif t == "upstream":
        error = upstream_lines_error(refs, e)
        if error:
            inv.err(path, f"evidence {e!r}: {error}")
    elif t == "doc":
        if set(e) != {"type", "path"} or refs.repo_file(e["path"]) is None:
            inv.err(path, f"evidence {e!r}: no such file in the repository")
    elif t == "corpus":
        if set(e) != {"type", "path", "line"} or corpus_line(refs, e["path"], e["line"]) is None:
            inv.err(path, f"evidence {e!r}: no such corpus line")


def upstream_lines_error(refs: Refs, e: dict[str, Any]) -> str | None:
    """Evidence {"type": "upstream", "ref": <reference>, "lines": [first, last]}: lines of
    the pinned upstream source, which must include the function's definition."""
    if set(e) != {"type", "ref", "lines"}:
        return "needs exactly type, ref and lines"
    error = refs.upstream_error(e["ref"])
    if error:
        return error
    lines = e["lines"]
    if not (isinstance(lines, list) and len(lines) == 2 and all(is_count(n) and n > 0 for n in lines)
            and lines[0] <= lines[1]):
        return "'lines' is [first, last], from 1"
    m = UPSTREAM_REF.fullmatch(e["ref"])
    assert m is not None  # upstream_error accepted the reference
    src = refs.upstream_source(m.group("path")) or ""
    defined = refs.definition_line(src, m.group("func"))
    if lines[1] > len(src.splitlines()) or defined is None or not lines[0] <= defined <= lines[1]:
        return f"lines {lines} must be in the file and include the definition of {m.group('func')}"
    return None


def corpus_line(refs: Refs, rel: object, line: object) -> str | None:
    p = refs.repo_file(rel, "difftest/corpus/")
    if p is None or not is_count(line) or line == 0:
        return None
    text, _ = read_text(p)
    if text is None:
        return None
    lines = text.splitlines()
    return lines[line - 1] if line <= len(lines) and lines[line - 1].strip() else None


class Commits:
    """Whether a commit is in the history of HEAD, where git can tell (not in a shallow clone)."""

    def __init__(self, root: Path):
        self.root = root
        self.usable = self._git("rev-parse", "--is-shallow-repository") == "false"

    def _git(self, *args: str) -> str | None:
        try:
            r = subprocess.run(["git", *args], cwd=self.root, capture_output=True, text=True)
        except OSError:
            return None
        return r.stdout.strip() if r.returncode == 0 else None

    def error(self, sha: str) -> str | None:
        if not self.usable:
            return None
        if self._git("cat-file", "-e", sha + "^{commit}") is None:
            return f"commit {sha} is not in the repository"
        if self._git("merge-base", "--is-ancestor", sha, "HEAD") is None:
            return f"commit {sha} is not in the history of HEAD"
        return None


def check_campaigns(inv: Inventory, refs: Refs, targets: dict[str, Any], findings: dict[str, bool]) -> None:
    commits = Commits(inv.root)
    for path, c in inv.campaigns:
        if c.get("id") != path.stem:
            inv.err(path, f"'id' must be {path.stem!r}, the file name")
        extra, missing = set(c) - CAMPAIGN_KEYS, CAMPAIGN_REQUIRED - set(c)
        if extra or missing:
            inv.err(path, f"unknown keys {sorted(extra)}, missing keys {sorted(missing)}")
            continue
        check_campaign_body(inv, refs, path, c, targets, findings)
        if isinstance(c["commit"], str) and SHA.fullmatch(c["commit"]):
            error = commits.error(c["commit"])
            if error:
                inv.err(path, error)


def check_campaign_body(inv: Inventory, refs: Refs, path: Path, c: dict[str, Any], targets: dict[str, Any],
                        findings: dict[str, bool]) -> None:
    kind = c["kind"]
    if kind not in CAMPAIGN_KIND:
        inv.err(path, f"'kind' must be one of {', '.join(CAMPAIGN_KIND)}")
        return
    if not is_date(c["date"]):
        inv.err(path, "'date' must be YYYY-MM-DD")
    if not (isinstance(c["commit"], str) and SHA.fullmatch(c["commit"])):
        inv.err(path, "'commit' must be a full commit id")
    if c["pacemaker"] != PACEMAKER:
        inv.err(path, f"'pacemaker' must be {PACEMAKER!r}")
    if "image" in c and not isinstance(c["image"], str):
        inv.err(path, "'image' must be a string")
    area = c["area"]
    if not isinstance(area, str) or area not in inv.areas:
        inv.err(path, f"no coverage/{area}.json for area {area!r}")
        return
    fault_model: set[str] = set()
    ts = c["targets"]
    if not isinstance(ts, list) or not ts:
        inv.err(path, "'targets' must be a non-empty list")
        ts = []
    if not all(isinstance(t, str) for t in ts):
        inv.err(path, "'targets' must be a list of target ids")
        ts = []
    for t in ts:
        if t not in targets or targets[t][0] != area:
            inv.err(path, f"target {t!r} is not a target of area {area}")
        elif targets[t][1] != kind:
            inv.err(path, f"target {t} is a {targets[t][1]} target, not {kind}")
        else:
            fault_model = targets[t][2]
    params, result = c["params"], c["result"]
    if not isinstance(params, dict) or not isinstance(result, dict):
        inv.err(path, "'params' and 'result' must be objects")
        return
    need_p, need_r = CAMPAIGN_SHAPE[kind]
    for k in need_p:
        if k not in params:
            inv.err(path, f"params.{k} is required for a {kind} campaign")
    for k in need_r:
        if k not in result:
            inv.err(path, f"result.{k} is required for a {kind} campaign")
    for k in need_r:
        v = result.get(k)
        if k == "complete":
            if not isinstance(v, bool):
                inv.err(path, "result.complete must be true or false")
        elif k in result and not is_count(v):
            inv.err(path, f"result.{k} must be a count")
    if kind == "difftest":
        if not (isinstance(params.get("seed"), int) and not isinstance(params.get("seed"), bool)):
            inv.err(path, "params.seed must be an integer")
        count = params.get("count")
        if not (is_count(count) and count > 0):
            inv.err(path, "params.count must be a positive count")
        if is_count(result.get("compared")) and is_count(result.get("agree")) and is_count(result.get("disagree")):
            if result["compared"] != result["agree"] + result["disagree"]:
                inv.err(path, "result.compared must equal agree + disagree")
        if "by_target" in result:
            check_by_target(inv, path, ts, result)
        elif len(ts) > 1:
            inv.err(path, "result.by_target is required when a difftest has several targets")
    elif kind == "explore":
        if not (isinstance(params.get("model"), str) and params.get("model")):
            inv.err(path, "params.model must name the model")
        props = params.get("properties")
        if not (isinstance(props, list) and props and all(isinstance(x, str) for x in props)):
            inv.err(path, "params.properties must be a non-empty list of names")
        if "bounds" in params:
            check_bounds(inv, path, "params.bounds", params["bounds"], fault_model)
    elif kind in RUN_KEYS:
        ok, bad = RUN_KEYS[kind]
        if not (isinstance(params.get("scenario"), str) and params.get("scenario")):
            inv.err(path, "params.scenario must name the scenario")
        fs = params.get("faults", [])
        if not isinstance(fs, list) or not all(isinstance(f, str) for f in fs):
            inv.err(path, "params.faults must be a list of fault ids")
            fs = []
        for f in fs:
            if f not in fault_model:
                inv.err(path, f"params.faults: fault {f!r} is not in the area's fault_model")
        wl = params.get("workload", [])
        if not isinstance(wl, list) or not all(isinstance(w, str) for w in wl):
            inv.err(path, "params.workload must be a list of operation names")
        runs = params.get("runs")
        if not (is_count(runs) and runs > 0):
            inv.err(path, "params.runs must be a positive count")
        elif is_count(result.get(ok)) and is_count(result.get(bad)):
            if result[ok] + result[bad] != runs:
                inv.err(path, f"result.{ok} + result.{bad} must equal params.runs")
    failures = result.get(FAILURE_KEY[kind])
    triage = c.get("triage", [])
    if not isinstance(triage, list):
        inv.err(path, "'triage' must be a list")
        triage = []
    for t in triage:
        if isinstance(t, dict) and set(t) == {"finding"} and isinstance(t["finding"], str):
            if findings.get(t["finding"]) is False:
                continue
            if findings.get(t["finding"]):
                inv.err(path, f"triage names {t['finding']}, which is private")
                continue
        corpus = CORPUS_DIR[kind]
        if (isinstance(t, dict) and set(t) == {"corpus"}
                and refs.repo_file(t["corpus"], corpus) is not None):
            continue
        inv.err(path, f"triage entry {t!r}: needs an existing {{\"finding\"}} or {{\"corpus\"}} under {corpus}")
    if is_count(failures) and failures > 0 and not triage:
        inv.err(path, f"result.{FAILURE_KEY[kind]} is {failures}: record the triage (findings or corpus)")


DIFFTEST_COUNTS = ("compared", "agree", "disagree", "skipped")


def check_by_target(inv: Inventory, path: Path, targets: list[Any], result: dict[str, Any]) -> None:
    """result.by_target of a difftest: the counts split by target, adding up to the totals."""
    bt = result["by_target"]
    if not isinstance(bt, dict) or set(bt) != set(targets):
        inv.err(path, "result.by_target must have exactly the campaign's targets as keys")
        return
    for t, counts in bt.items():
        if not (isinstance(counts, dict) and set(counts) == set(DIFFTEST_COUNTS)
                and all(is_count(v) for v in counts.values())):
            inv.err(path, f"result.by_target.{t} needs the counts {', '.join(DIFFTEST_COUNTS)}")
            return
        if counts["compared"] != counts["agree"] + counts["disagree"]:
            inv.err(path, f"result.by_target.{t}: compared must equal agree + disagree")
    for k in DIFFTEST_COUNTS:
        if sum(c[k] for c in bt.values()) != result.get(k):
            inv.err(path, f"result.by_target: the {k} counts do not add up to result.{k}")


def check_corpus(inv: Inventory, findings: dict[str, bool]) -> None:
    base = inv.root / "difftest" / "corpus"
    if not base.is_dir():
        return
    for path in sorted(base.rglob("*.jsonl")):
        text, error = read_text(path)
        if text is None:
            inv.err(path, error or "unreadable")
            continue
        for n, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            try:
                entry = json.loads(line)
            except json.JSONDecodeError as e:
                inv.err(path, f"line {n}: not valid JSON: {e}")
                continue
            cls = entry.get("class") if isinstance(entry, dict) else None
            if cls not in CORPUS_CLASS:
                inv.err(path, f"line {n}: 'class' must be one of {', '.join(CORPUS_CLASS)}")
            elif cls == "implementation-bug":
                fid = entry.get("finding")
                if not isinstance(fid, str) or fid not in findings:
                    inv.err(path, f"line {n}: an implementation-bug needs 'finding', the id of a finding")
                elif findings[fid]:
                    inv.err(path, f"line {n}: names {fid}, which is private")


def campaign_triage(inv: Inventory) -> dict[str, set[str]]:
    """Campaign id -> the findings its triage names."""
    out: dict[str, set[str]] = {}
    for path, c in inv.campaigns:
        names = set()
        triage = c.get("triage")
        for t in triage if isinstance(triage, list) else []:
            if isinstance(t, dict) and isinstance(t.get("finding"), str):
                names.add(t["finding"])
        out[path.stem] = names
    return out


def check(root: Path, private: Path | None = None) -> Inventory:
    inv = Inventory(root)
    try:
        inv = load(root, private)
        refs = Refs(root)
        fault_ids = check_faults(inv)
        targets = check_areas(inv, refs, fault_ids)
        findings = check_findings(inv, refs, campaign_triage(inv))
        check_campaigns(inv, refs, targets, findings)
        check_corpus(inv, findings)
    except Exception as e:  # a malformed record must be reported, never crash the check
        inv.errors.append(f"internal error while checking ({type(e).__name__}: {e}); "
                          "a record has an unexpected shape")
    return inv


# --------------------------------------------------------------------------- report


def bounds_reach(have: dict[str, Any], goal: dict[str, Any]) -> bool:
    for k, v in goal.items():
        if k == "faults":
            hf = have.get("faults", {})
            if not all(hf.get(f, 0) >= n for f, n in v.items()):
                return False
        elif have.get(k, 0) < v:
            return False
    return True


def report(inv: Inventory) -> str:
    out: list[str] = []
    by_status: dict[str, int] = {}
    for f in inv.findings:
        by_status[f.meta.get("status", "?")] = by_status.get(f.meta.get("status", "?"), 0) + 1
    summary = ", ".join(f"{s} {by_status[s]}" for s in FINDING_STATUS if s in by_status)
    out.append(f"Findings: {len(inv.findings)}" + (f" ({summary})" if summary else ""))
    for f in sorted(inv.findings, key=lambda f: f.path.stem):
        m = f.meta
        out.append(f"  {m.get('id')}  {m.get('status'):<16} {m.get('kind'):<20} "
                   f"{m.get('subsystem')}: {m.get('title')}")
    by_target: dict[str, list[dict[str, Any]]] = {}
    for _, c in inv.campaigns:
        for t in c.get("targets", []):
            by_target.setdefault(t, []).append(c)
    for name, (_, data) in sorted(inv.areas.items()):
        out.append("")
        out.append(f"Area {name}")
        for t in data.get("targets", []):
            tid, kind, goal = t["id"], t["kind"], t["goal"]
            cs = by_target.get(tid, [])
            ids = ", ".join(c["id"] for c in cs) or "none"
            if kind == "difftest":
                # the same seed and count generate the same requests: count them once (latest)
                runs: dict[tuple[object, object], dict[str, Any]] = {}
                for c in sorted(cs, key=lambda c: c["id"]):
                    runs[(c["params"]["seed"], c["params"]["count"])] = \
                        c["result"].get("by_target", {}).get(tid, c["result"])
                total = sum(n["compared"] for n in runs.values())
                fails = sum(n["disagree"] for n in runs.values())
                state = "failing" if fails else "reached" if total >= goal["compared"] else "open"
                line = f"compared {total}/{goal['compared']}, disagree {fails}"
            elif kind in RUN_KEYS:
                bad = RUN_KEYS[kind][1]
                total = sum(c["params"]["runs"] for c in cs)
                fails = sum(c["result"][bad] for c in cs)
                state = "failing" if fails else "reached" if total >= goal["runs"] else "open"
                line = f"runs {total}/{goal['runs']}, {bad} {fails}"
            elif kind == "explore":
                done = [c for c in cs if c["result"]["complete"] and bounds_reach(c["params"]["bounds"], goal)]
                fails = sum(c["result"]["violations"] for c in cs)
                state = "failing" if fails else "reached" if done else "open"
                line = f"goal {json.dumps(goal, sort_keys=True)}, violations {fails}"
            else:
                state = "stated"
                line = f"{len(goal['theorems'])} theorems"
                ids = "-"
            out.append(f"  {tid:<32} {kind:<9} {state:<8} {line}; campaigns: {ids}")
        fm = data.get("fault_model", [])
        if fm:
            out.append("  faults:")
            for fid in fm:
                explored = any(
                    c["kind"] == "explore" and c["result"]["complete"] and c["result"]["violations"] == 0
                    and c["params"]["bounds"].get("faults", {}).get(fid, 0) > 0
                    for _, c in inv.campaigns if c.get("area") == name
                )
                traced, tested = (any(
                    c["kind"] == k and fid in c["params"]["faults"] and c["result"][RUN_KEYS[k][1]] == 0
                    for _, c in inv.campaigns if c.get("area") == name
                ) for k in ("trace", "testbed"))
                state = " and ".join(
                    s for s, b in (("explored", explored), ("traced", traced), ("checked", tested)) if b
                ) or "none"
                out.append(f"    {fid:<16} {state}")
            out.append("  (a fault counts as explored, traced or checked only through campaigns without failures)")
        for s in data.get("out_of_scope", []):
            out.append(f"  out of scope: {s}")
    return "\n".join(out)


# --------------------------------------------------------------------------- writing


def next_id(prefix: str, existing: list[str]) -> str:
    nums = [int(i[2:]) for i in existing if re.fullmatch(prefix + r"-\d{4}", i)]
    return f"{prefix}-{max(nums, default=0) + 1:04d}"


def dump(data: dict[str, Any]) -> str:
    return json.dumps(data, indent=2, ensure_ascii=False) + "\n"


FINDING_TEMPLATE = """```json
{meta}```

## Summary

{title}

## Evidence

## Reproduction

## Upstream
"""


def new_finding(root: Path, private: Path | None, args: argparse.Namespace) -> Path:
    inv = load(root, private)
    fid = next_id("F", [f.path.stem for f in inv.findings])
    meta = {
        "id": fid, "title": args.title, "status": "suspected", "kind": args.kind,
        "subsystem": args.subsystem, "upstream": [],
        "discovered": {"date": datetime.date.today().isoformat(), "how": args.how},
        "evidence": [], "upstream_main": None, "report": None, "fork_issue": None,
    }
    dest = (private if args.private_finding else root / "findings")
    if dest is None:
        raise SystemExit("inventory: no private directory (not in a git repository?)")
    dest.mkdir(parents=True, exist_ok=True)
    path = dest / f"{fid}.md"
    path.write_text(FINDING_TEMPLATE.format(meta=dump(meta), title=args.title), encoding="utf-8")
    return path


def add_campaign(root: Path, private: Path | None, source: Path) -> tuple[Path | None, list[str]]:
    """Number the campaign in `source`, store it, and keep it only if the inventory is then
    consistent."""
    text, error = read_text(source)
    try:
        data = json.loads(text) if text is not None else None
    except json.JSONDecodeError as e:
        error = f"not valid JSON: {e}"
        data = None
    if not isinstance(data, dict):
        return None, [f"{source}: {error or 'must be a JSON object'}"]
    before = check(root, private).errors
    if before:
        return None, ["the inventory has problems already; fix them first"] + before
    inv = load(root, private)
    cid = next_id("C", [p.stem for p, _ in inv.campaigns])
    data = {"id": cid, **{k: v for k, v in data.items() if k != "id"}}
    dest = root / "coverage" / "campaigns" / f"{cid}.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(dump(data), encoding="utf-8")
    errors = ["internal error"]
    try:
        errors = check(root, private).errors
    finally:
        if errors:
            dest.unlink()
    if errors:
        return None, errors
    return dest, []


# --------------------------------------------------------------------------- main


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", type=Path, default=DEFAULT_ROOT, help=argparse.SUPPRESS)
    ap.add_argument("--private", type=Path, help="directory of findings kept out of the tree")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check", help="check the inventory")
    sub.add_parser("report", help="print the findings and the coverage")
    nf = sub.add_parser("new-finding", help="create a finding from the template")
    nf.add_argument("--title", required=True)
    nf.add_argument("--kind", required=True, choices=FINDING_KIND)
    nf.add_argument("--subsystem", required=True)
    nf.add_argument("--how", required=True, choices=FINDING_HOW)
    nf.add_argument("--private-finding", action="store_true", help="create it in the private directory")
    ac = sub.add_parser("add-campaign", help="number and store a campaign record")
    ac.add_argument("file", type=Path)
    args = ap.parse_args(argv)

    root = args.root.resolve()
    private = args.private if args.private else default_private_dir(root)
    if args.cmd in ("check", "report"):
        inv = check(root, private)
        for e in inv.errors:
            print(f"inventory: {e}", file=sys.stderr)
        if inv.errors:
            print(f"inventory: FAILED ({len(inv.errors)} problems)", file=sys.stderr)
            return 1
        if args.cmd == "report":
            print(report(inv))
        else:
            print(f"inventory: OK ({len(inv.findings)} findings, {len(inv.areas)} areas, "
                  f"{len(inv.campaigns)} campaigns)")
        return 0
    if args.cmd == "new-finding":
        print(new_finding(root, private, args))
        return 0
    path, errors = add_campaign(root, private, args.file)
    for e in errors:
        print(f"inventory: {e}", file=sys.stderr)
    if path is None:
        return 1
    print(path.relative_to(root))
    return 0


if __name__ == "__main__":
    sys.exit(main())
