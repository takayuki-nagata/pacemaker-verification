# SPDX-License-Identifier: GPL-2.0-or-later
"""The rules that relate the records to each other and to the files they point at.

Each record is first checked against its JSON Schema (schema.py); only records of the
right shape take part in these rules, which can therefore rely on that shape.
"""

from __future__ import annotations

import json
import subprocess
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

from scripts.inventory import markdown
from scripts.inventory.records import UNREAD, Finding, Inventory, load, read_text
from scripts.inventory.refs import Commits, Refs
from scripts.inventory.schema import problems
from testbed import design_cib, design_controld

FAILURE_KEY = {"difftest": "disagree", "explore": "violations", "trace": "rejected", "testbed": "failed"}
# kind -> (key of the runs that succeeded, key of the runs that failed), for kinds counted in runs
RUN_KEYS = {"trace": ("accepted", "rejected"), "testbed": ("passed", "failed")}
# kind -> the directory a triage entry {"corpus": ...} of its campaigns must be in
CORPUS_DIR = {"difftest": "difftest/corpus/", "explore": "explore/corpus/",
              "trace": "trace/corpus/", "testbed": "testbed/corpus/"}
DIFFTEST_COUNTS = ("compared", "agree", "disagree", "skipped")

# area -> the checks of the logs that a design property of the area may name
LOG_CHECKS = {"cib": design_cib.PROPERTIES, "controld": design_controld.PROPERTIES}

Target = tuple[str, str, set[str]]  # area, kind, fault model of the area


class Checker:
    def __init__(self, inv: Inventory, refs: Refs) -> None:
        self.inv, self.refs = inv, refs
        self.err = inv.err
        self.valid_areas: set[str] = set()
        self.private = {f.id: f.private for f in inv.findings}  # every finding file, of any shape

    def valid(self, kind: str, path: Path, value: Any) -> bool:
        found = problems(kind, value)
        for p in found:
            self.err(path, p)
        return not found

    def lean_name(self, path: Path, name: str, where: str, theorem: bool = False) -> None:
        kind = self.refs.lean_kind(name)
        if kind == "":
            self.err(path, f"{where}: Lean declaration {name!r} not found in the library")
        elif theorem and kind not in (None, "theorem"):
            self.err(path, f"{where}: Lean declaration {name!r} is a {kind}, not a theorem")

    def upstream_refs(self, path: Path, refs: list[dict[str, str]]) -> None:
        for ref in refs:
            error = self.refs.upstream_ref_error(ref)
            if error:
                self.err(path, error)

    # faults and areas

    def faults(self) -> set[str] | None:
        """The fault ids; None when faults.json cannot tell them (its own errors say why)."""
        path = self.inv.root / "coverage" / "faults.json"
        if self.inv.faults is UNREAD or not self.valid("faults", path, self.inv.faults):
            return None
        ids = Counter(f["id"] for f in self.inv.faults["faults"])
        for fid in sorted(f for f, n in ids.items() if n > 1):
            self.err(path, f"duplicate fault id {fid}")
        return set(ids)

    def areas(self, fault_ids: set[str] | None) -> dict[str, Target]:
        targets: dict[str, Target] = {}
        for name, (path, data) in self.inv.areas.items():
            if not self.valid("area", path, data):
                continue
            self.valid_areas.add(name)
            if data["area"] != name:
                self.err(path, f"'area' must be {name!r}, the file name")
            fault_model = set(data.get("fault_model", []))
            for f in sorted(fault_model - fault_ids) if fault_ids is not None else []:
                self.err(path, f"fault {f!r} is not defined in coverage/faults.json")
            for t in data["targets"]:
                tid, kind, goal = t["id"], t["kind"], t["goal"]
                if not tid.startswith(name + "/"):
                    self.err(path, f"target id {tid!r} must start with '{name}/'")
                    continue
                if tid in targets:
                    self.err(path, f"duplicate target id {tid}")
                    continue
                targets[tid] = (name, kind, fault_model)
                self.upstream_refs(path, t["upstream"])
                if kind == "proof":
                    for n in goal["theorems"]:
                        self.lean_name(path, n, f"target {tid}", theorem=True)
                if kind == "explore":
                    self.bound_faults(path, f"target {tid}: goal", goal, fault_model)
        return targets

    def bound_faults(self, path: Path, where: str, bounds: dict[str, Any], fault_model: set[str]) -> None:
        for f in sorted(set(bounds.get("faults", {})) - fault_model):
            self.err(path, f"{where}: fault {f!r} is not in the area's fault_model")

    # design properties

    def designs(self) -> None:
        """Every property of a design module has one record, and what a record names exists."""
        for name in sorted(LOG_CHECKS.keys() & self.inv.areas.keys() - self.inv.designs.keys()):
            self.err(self.inv.root / "coverage" / "design" / f"{name}.json",
                     f"missing: area {name} has checks of the logs for design properties")
        for name, (path, data) in self.inv.designs.items():
            if not self.valid("design", path, data):
                continue
            if data["area"] != name:
                self.err(path, f"'area' must be {name!r}, the file name")
            if name not in self.inv.areas:
                self.err(path, f"no coverage/{name}.json for area {name!r}")
            checks = set(LOG_CHECKS.get(name, ()))
            used: set[str] = set()
            for p in data["properties"]:
                pid = p["id"]
                if not pid.startswith(name + "/"):
                    self.err(path, f"property id {pid!r} must start with '{name}/'")
                for way in ("satisfied", "happens"):
                    for n in p[way].get("theorems", []):
                        self.lean_name(path, n, f"property {pid}: {way}", theorem=True)
                for c in p["logs"].get("checks", []):
                    used.add(c)
                    if c not in checks:
                        self.err(path, f"property {pid}: no check {c!r} of the logs in area {name}")
            for key in ("id", "lean"):
                for v, n in sorted(Counter(p[key] for p in data["properties"]).items()):
                    if n > 1:
                        self.err(path, f"duplicate property {key} {v}")
            listed = {p["lean"] for p in data["properties"]}
            defined = self.refs.lean_under(data["module"] + ".design")
            if defined is not None:
                for lean in sorted(set(defined) - listed):
                    self.err(path, f"no record of the design property {lean}")
                for lean in sorted(listed - set(defined)):
                    self.err(path, f"{lean} is no design property of {data['module']}")
            for c in sorted(checks - used):
                self.err(path, f"no property names the check {c!r} of the logs")

    # findings

    def findings(self) -> dict[str, Finding]:
        """The findings of the right shape, by id (the file name); a public and a private
        finding may not share an id."""
        out: dict[str, Finding] = {}
        seen: dict[str, Path] = {}
        for f in self.inv.findings:
            if f.id in seen:
                self.err(f.path, f"duplicate finding id {f.id} (also {self.inv.rel(seen[f.id])})")
                continue
            seen[f.id] = f.path
            if self.valid("finding", f.path, f.meta):
                if f.meta["id"] != f.id:
                    self.err(f.path, f"'id' must be {f.id!r}, the file name")
                out[f.id] = f
        return out

    def finding(self, f: Finding, findings: dict[str, Finding], triaged_by: dict[str, set[str]]) -> None:
        m, path = f.meta, f.path
        self.upstream_refs(path, m["upstream"])
        for e in m["evidence"]:
            self.evidence(path, e)
        if m["fork_issue"] is not None and f.private:
            self.err(path, "a private finding has no 'fork_issue': the fork is public")
        status = m["status"]
        dup = m.get("duplicate_of")
        if status == "duplicate":
            if dup not in findings or dup == f.id:
                self.err(path, "a duplicate needs 'duplicate_of', the id of another finding")
            elif findings[dup].private and not f.private:
                self.err(path, f"'duplicate_of' names {dup}, which is private")
        elif dup is not None:
            self.err(path, "'duplicate_of' is only for status duplicate")
        if status == "fixed-upstream" and (m["upstream_main"] or {}).get("result") != "fixed":
            self.err(path, "status fixed-upstream needs upstream_main.result 'fixed'")
        types = {e["type"] for e in m["evidence"]}
        in_impl = "corpus" in types or any(
            e["type"] == "campaign" and f.id in triaged_by.get(e["id"], set()) for e in m["evidence"])
        in_model = in_impl or bool(types & {"lean", "campaign"})
        if status == "reproduced-model" and not in_model:
            self.err(path, "status reproduced-model needs a Lean declaration or a campaign as evidence")
        if status == "reproduced-impl" and not in_impl:
            self.err(path, "status reproduced-impl needs a corpus line, or a campaign that triaged "
                           "its failures to this finding")
        if status == "confirmed" and not (in_impl or (m["kind"] == "undefined-behaviour" and "upstream" in types)):
            self.err(path, "status confirmed needs a reproduction in Pacemaker (corpus line, or a "
                           "campaign that triaged its failures to this finding) or, for "
                           "undefined-behaviour, the upstream lines that show it")
        if not markdown.section_has_text(f.body, "Summary"):
            self.err(path, "the body needs a non-empty '## Summary' section")

    def evidence(self, path: Path, e: dict[str, Any]) -> None:
        t, error = e["type"], None
        if t == "lean":
            self.lean_name(path, e["name"], "evidence")
        elif t == "campaign" and e["id"] not in self.inv.campaigns:
            error = "no such campaign"
        elif t == "upstream":
            error = self.refs.upstream_lines_error(e)
        elif t == "doc" and self.refs.repo_file(e["path"]) is None:
            error = "no such file in the repository"
        elif t == "corpus" and not self.refs.corpus_line(e["path"], e["line"]):
            error = "no such corpus line"
        if error:
            self.err(path, f"evidence {json.dumps(e)}: {error}")

    # campaigns

    def campaigns(self, targets: dict[str, Target]) -> None:
        commits = Commits(self.inv.root)
        for cid, (path, c) in self.inv.campaigns.items():
            if not self.valid("campaign", path, c):
                continue
            if c["id"] != cid:
                self.err(path, f"'id' must be {cid!r}, the file name")
            self.campaign(path, c, targets)
            error = commits.error(c["commit"])
            if error:
                self.err(path, error)

    def campaign(self, path: Path, c: dict[str, Any], targets: dict[str, Target]) -> None:
        kind, area, params, result = c["kind"], c["area"], c["params"], c["result"]
        if area not in self.inv.areas:
            self.err(path, f"no coverage/{area}.json for area {area!r}")
            return
        if area not in self.valid_areas:
            return  # its targets are unknown: the area's own errors say why
        fault_model: set[str] = set()
        for t in c["targets"]:
            if t not in targets or targets[t][0] != area:
                self.err(path, f"target {t!r} is not a target of area {area}")
            elif targets[t][1] != kind:
                self.err(path, f"target {t} is a {targets[t][1]} target, not {kind}")
            else:
                fault_model = targets[t][2]
        if kind == "difftest":
            self.difftest(path, c["targets"], result)
        elif kind == "explore":
            self.bound_faults(path, "params.bounds", params["bounds"], fault_model)
        else:
            ok, bad = RUN_KEYS[kind]
            for f in params["faults"]:
                if f not in fault_model:
                    self.err(path, f"params.faults: fault {f!r} is not in the area's fault_model")
            if kind == "trace" and "no_verdict" in result:
                self.no_verdict(path, params, result)
            elif result[ok] + result[bad] != params["runs"]:
                self.err(path, f"result.{ok} + result.{bad} must equal params.runs")
            if kind == "trace" and "transitions" in result:
                self.transitions(path, params, result)
            if kind == "trace" and "properties" in result:
                self.properties(path, params, result)
            if result.get("errors", 0) > result[bad]:
                self.err(path, f"result.errors (runs that could not be carried out) must be among result.{bad}")
        triage = c.get("triage", [])
        for t in triage:
            fid = t.get("finding")
            if fid is not None:
                if fid not in self.private:
                    self.err(path, f"triage names {fid}, which is not a finding")
                elif self.private[fid]:
                    self.err(path, f"triage names {fid}, which is private")
            elif (file := self.refs.repo_file(t["corpus"], CORPUS_DIR[kind])) is None:
                self.err(path, f"triage entry {json.dumps(t)}: no such file under {CORPUS_DIR[kind]}")
            elif kind in ("explore", "trace") and record_campaign(file) != c["id"]:
                self.err(path, f"triage entry {json.dumps(t)}: not a record that names {c['id']}")
        failures = result[FAILURE_KEY[kind]]
        if failures > 0 and not triage:
            self.err(path, f"result.{FAILURE_KEY[kind]} is {failures}: record the triage (findings or corpus)")

    def transitions(self, path: Path, params: dict[str, Any], result: dict[str, Any]) -> None:
        """The transitions that the witnesses of the accepted runs took: of a named model, each
        by no more runs than were accepted, and at least once by each run counted for it."""
        if not isinstance(params.get("model"), str):
            self.err(path, "with result.transitions, params.model must name the model")
        for name, n in result["transitions"].items():
            if n["runs"] > result["accepted"]:
                self.err(path, f"result.transitions.{name}: more runs than were accepted")
            if n["steps"] < n["runs"] or (n["runs"] == 0 and n["steps"] > 0):
                self.err(path, f"result.transitions.{name}: {n['steps']} steps do not go with {n['runs']} runs")

    def properties(self, path: Path, params: dict[str, Any], result: dict[str, Any]) -> None:
        """The properties judged on the witnesses of the accepted runs: of a named model, each on no
        more runs than were accepted, at least once on each run counted, and violated by runs of
        the campaign, no more than were accepted."""
        if not isinstance(params.get("model"), str):
            self.err(path, "with result.properties, params.model must name the model")
        for name, p in result["properties"].items():
            if max(p["runs"], len(p["violated"])) > result["accepted"]:
                self.err(path, f"result.properties.{name}: more runs than were accepted")
            if p["checked"] < p["runs"] or (p["runs"] == 0 and p["checked"] > 0):
                self.err(path, f"result.properties.{name}: checked {p['checked']} times does not go "
                               f"with {p['runs']} runs")
            if foreign := sorted(set(p["violated"]) - set(params.get("seeds", []))):
                self.err(path, f"result.properties.{name}: seeds {foreign} are not in params.seeds")

    def no_verdict(self, path: Path, params: dict[str, Any], result: dict[str, Any]) -> None:
        """The runs of a trace validation without a verdict are runs of the campaign, beside
        those that have one."""
        judged = result["accepted"] + result["rejected"]
        if judged + len(result["no_verdict"]) != params["runs"]:
            self.err(path, "result.accepted + result.rejected + the runs of result.no_verdict must equal params.runs")
        if judged == 0:
            self.err(path, "no run has a verdict")
        # a seed names one run, so that it tells which runs have no verdict
        seeds = params.get("seeds")
        if not isinstance(seeds, list) or len(seeds) != params["runs"] or any(seeds.count(s) > 1 for s in seeds):
            self.err(path, "with result.no_verdict, params.seeds must give every run a seed of its own")
            return
        named = [r["seed"] for r in result["no_verdict"]]
        if len(set(named)) != len(named):
            self.err(path, "result.no_verdict names a seed twice")
        for seed in named:
            if seed not in seeds:
                self.err(path, f"result.no_verdict: seed {seed} is not in params.seeds")

    def difftest(self, path: Path, targets: list[str], result: dict[str, Any]) -> None:
        """The counts add up, and with several targets result.by_target splits them."""
        if result["compared"] != result["agree"] + result["disagree"]:
            self.err(path, "result.compared must equal agree + disagree")
        bt = result.get("by_target")
        if bt is None:
            if len(targets) > 1:
                self.err(path, "result.by_target is required when a difftest has several targets")
            return
        if set(bt) != set(targets):
            self.err(path, "result.by_target must have exactly the campaign's targets as keys")
            return
        for t, counts in bt.items():
            if counts["compared"] != counts["agree"] + counts["disagree"]:
                self.err(path, f"result.by_target.{t}: compared must equal agree + disagree")
        for k in DIFFTEST_COUNTS:
            if sum(counts[k] for counts in bt.values()) != result[k]:
                self.err(path, f"result.by_target: the {k} counts do not add up to result.{k}")

    # corpus and documents

    def corpus(self) -> None:
        base = self.inv.root / "difftest" / "corpus"
        for path in sorted(base.rglob("*.jsonl")) if base.is_dir() else []:
            text, error = read_text(path)
            if text is None:
                self.err(path, error or "unreadable")
                continue
            for n, line in enumerate(text.splitlines(), 1):
                if not line.strip():
                    continue
                try:
                    entry = json.loads(line)
                except json.JSONDecodeError as e:
                    self.err(path, f"line {n}: not valid JSON: {e}")
                    continue
                shape = problems("corpus_entry", entry)
                for p in shape:
                    self.err(path, f"line {n}: {p}")
                if shape or entry["class"] != "implementation-bug":
                    continue
                fid = entry["finding"]
                if fid not in self.private:
                    self.err(path, f"line {n}: names {fid}, which is not a finding")
                elif self.private[fid]:
                    self.err(path, f"line {n}: names {fid}, which is private")

    def model_corpus(self) -> None:
        """The records of explore/corpus/ and trace/corpus/: one JSON file each, naming the
        campaign of that kind whose failure it records."""
        for kind in ("explore", "trace"):
            base = self.inv.root / CORPUS_DIR[kind]
            for path in sorted(base.rglob("*.json")) if base.is_dir() else []:
                text, error = read_text(path)
                if text is None:
                    self.err(path, error or "unreadable")
                    continue
                try:
                    entry = json.loads(text)
                except json.JSONDecodeError as e:
                    self.err(path, f"not valid JSON: {e}")
                    continue
                if not self.valid("model_corpus", path, entry):
                    continue
                cid = entry["campaign"]
                if cid not in self.inv.campaigns:
                    self.err(path, f"names {cid}, which is not a campaign")
                elif not isinstance(c := self.inv.campaigns[cid][1], dict) or c.get("kind") != kind:
                    self.err(path, f"names {cid}, which is not a {kind} campaign")

    def documents(self) -> None:
        """Every marker in the Markdown files states values that its campaigns record."""
        for path in markdown_files(self.inv.root):
            text, error = read_text(path)
            if text is None:
                self.err(path, error or "unreadable")
                continue
            for line, value in markdown.markers(text):
                where = f"line {line}: marker"
                if isinstance(value, json.JSONDecodeError):
                    self.err(path, f"{where} is not valid JSON: {value}")
                    continue
                if not (isinstance(value, dict) and value
                        and all(isinstance(v, dict) and v for v in value.values())):
                    self.err(path, f"{where} must map campaign ids to objects of keys and values")
                    continue
                for cid, stated in value.items():
                    if cid not in self.inv.campaigns:
                        self.err(path, f"{where}: no campaign {cid}")
                        continue
                    record = self.inv.campaigns[cid][1]
                    for key, want in stated.items():
                        have = lookup(record, key)
                        if have != want or type(have) is not type(want):
                            self.err(path, f"{where}: {cid} {key} is {json.dumps(have)}, not {json.dumps(want)}")


def record_campaign(path: Path) -> Any:
    """The campaign a record of explore/corpus/ or trace/corpus/ names, or None (its own
    problems are reported by Checker.model_corpus)."""
    text, _ = read_text(path)
    if text is None or path.suffix != ".json":
        return None
    try:
        entry = json.loads(text)
    except json.JSONDecodeError:
        return None
    return entry.get("campaign") if isinstance(entry, dict) else None


def lookup(record: Any, dotted: str) -> Any:
    """The value at a dotted key (`result.compared`), or None when there is none."""
    value = record
    for key in dotted.split("."):
        if not isinstance(value, dict) or key not in value:
            return None
        value = value[key]
    return value


def markdown_files(root: Path) -> list[Path]:
    """The Markdown files git tracks (all of them outside upstream/ and .lake/ where git
    cannot tell)."""
    try:
        out = subprocess.run(["git", "ls-files", "-z", "--", "*.md"], cwd=root,
                             capture_output=True, text=True, check=True).stdout
        names = [n for n in out.split("\0") if n]
    except (OSError, subprocess.CalledProcessError):
        names = [str(p.relative_to(root)) for p in root.rglob("*.md")]
    skip = ("upstream/", ".lake/")
    return sorted(root / n for n in names if not n.startswith(skip) and (root / n).is_file())


def campaign_triage(inv: Inventory) -> dict[str, set[str]]:
    """Campaign id -> the findings its triage names (of campaigns of any shape)."""
    out: dict[str, set[str]] = {}
    for cid, (_, c) in inv.campaigns.items():
        triage = c.get("triage") if isinstance(c, dict) else None
        out[cid] = {t["finding"] for t in triage if isinstance(t, dict) and isinstance(t.get("finding"), str)} \
            if isinstance(triage, list) else set()
    return out


def check(root: Path, private: Path | None = None,
          lean_names: Callable[[], dict[str, str]] | None = None) -> Inventory:
    """Load and check the inventory; the problems are in the result's `errors`."""
    inv = load(root, private)
    refs = Refs(root, lean_names)
    ck = Checker(inv, refs)
    targets = ck.areas(ck.faults())
    ck.designs()
    findings = ck.findings()
    triaged_by = campaign_triage(inv)
    for f in findings.values():
        ck.finding(f, findings, triaged_by)
    ck.campaigns(targets)
    ck.corpus()
    ck.model_corpus()
    ck.documents()
    if refs.lean_error:
        inv.errors.append(f"cannot check the Lean declarations: {refs.lean_error}")
    return inv
