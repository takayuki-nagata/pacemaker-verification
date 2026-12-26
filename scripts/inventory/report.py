# SPDX-License-Identifier: GPL-2.0-or-later
"""The report of a checked inventory: the findings, and per area how far each target and
each fault has come. It relies on the shapes the check established."""

from __future__ import annotations

import json
from typing import Any

from scripts.inventory.checks import RUN_KEYS
from scripts.inventory.records import Inventory
from scripts.inventory.schema import choices


def bounds_reach(have: dict[str, Any], goal: dict[str, Any]) -> bool:
    for k, v in goal.items():
        if k == "faults":
            hf = have.get("faults", {})
            if not all(hf.get(f, 0) >= n for f, n in v.items()):
                return False
        elif have.get(k, 0) < v:
            return False
    return True


def corpus_only(c: dict[str, Any]) -> bool:
    """Whether a campaign's triage names only corpus records, no finding: then its failures
    were errors of our own tools, not of Pacemaker, of the test bed (testbed/corpus/) or of
    the model (explore/corpus/, trace/corpus/). Not used for difftest campaigns, which a
    rerun of the same seed and count replaces. (A campaign with failures has a triage: the
    check requires it.)"""
    return all("corpus" in t for t in c.get("triage", []))


def transitions(campaigns: list[dict[str, Any]]) -> list[str]:
    """For each model, how many of its kinds of transitions the accepted runs of the trace
    campaigns took, and those that none took. Campaigns that did not record them are left out."""
    models: dict[str, list[dict[str, Any]]] = {}
    for c in campaigns:
        if c["kind"] == "trace" and "transitions" in c["result"]:
            models.setdefault(c["params"]["model"], []).append(c)
    out = []
    for model, cs in sorted(models.items()):
        steps: dict[str, int] = {}
        for c in cs:
            for name, n in c["result"]["transitions"].items():
                steps[name] = steps.get(name, 0) + n["steps"]
        never = sorted(name for name, n in steps.items() if n == 0)
        out.append(f"  transitions of the model {model} taken by accepted runs: "
                   f"{len(steps) - len(never)}/{len(steps)}, never {', '.join(never) or 'none'}; "
                   f"campaigns: {', '.join(sorted(c['id'] for c in cs))}")
    return out


def candidates(campaigns: list[dict[str, Any]]) -> list[str]:
    """For each property of a model judged on the witnesses of accepted runs of the trace
    campaigns: to how many runs it applied, and the campaigns with runs whose witness violates it,
    which are candidates to look at, no failures. Campaigns that did not record them are left out."""
    judged: dict[tuple[str, str], list[tuple[str, dict[str, Any]]]] = {}
    for c in campaigns:
        if c["kind"] == "trace":
            for name, p in c["result"].get("properties", {}).items():
                judged.setdefault((c["params"]["model"], name), []).append((c["id"], p))
    out = []  # runs validated in two campaigns count twice
    for (model, name), ps in sorted(judged.items()):
        bad = [f"{cid} ({len(p['violated'])})" for cid, p in sorted(ps) if p["violated"]]
        out.append(f"  property {name} of the model {model} on the runs found for accepted traces: "
                   f"applied to {sum(p['runs'] for _, p in ps)} in {len(ps)} campaigns, "
                   f"candidates for a violation: {', '.join(bad) or 'none'}")
    return out


def report(inv: Inventory) -> str:
    out: list[str] = []
    by_status: dict[str, int] = {}
    for f in inv.findings:
        by_status[f.meta.get("status", "?")] = by_status.get(f.meta.get("status", "?"), 0) + 1
    summary = ", ".join(f"{s} {by_status[s]}" for s in choices("finding", "status") if s in by_status)
    out.append(f"Findings: {len(inv.findings)}" + (f" ({summary})" if summary else ""))
    for f in sorted(inv.findings, key=lambda f: f.path.stem):
        m = f.meta
        out.append(f"  {m.get('id')}  {m.get('status'):<16} {m.get('kind'):<20} "
                   f"{m.get('subsystem')}: {m.get('title')}")
    by_target: dict[str, list[dict[str, Any]]] = {}
    for _, c in inv.campaigns.values():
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
                ok, bad = RUN_KEYS[kind]
                total = sum(c["result"][ok] + c["result"][bad] for c in cs)
                fails = sum(c["result"][bad] for c in cs)
                # failures triaged only to the corpus were errors of the test bed or the
                # model: they are shown, but do not make the target fail
                own = sum(c["result"][bad] for c in cs if corpus_only(c))
                state = "failing" if fails - own else "reached" if total >= goal["runs"] else "open"
                line = f"runs {total}/{goal['runs']}, {bad} {fails}"
                if own:
                    line += f" ({own} triaged to the corpus only)"
                # runs without a verdict count neither for the goal nor as failures
                if undecided := sum(len(c["result"].get("no_verdict", [])) for c in cs):
                    line += f", no verdict {undecided}"
            elif kind == "explore":
                done = [c for c in cs if c["result"]["complete"] and bounds_reach(c["params"]["bounds"], goal)]
                fails = sum(c["result"]["violations"] for c in cs)
                own = sum(c["result"]["violations"] for c in cs if corpus_only(c))
                state = "failing" if fails - own else "reached" if done else "open"
                line = f"goal {json.dumps(goal, sort_keys=True)}, violations {fails}"
                if own:
                    line += f" ({own} triaged to the corpus only)"
            else:
                state = "stated"
                line = f"{len(goal['theorems'])} theorems"
                ids = "-"
            out.append(f"  {tid:<32} {kind:<9} {state:<8} {line}; campaigns: {ids}")
        out += transitions([c for _, c in inv.campaigns.values() if c.get("area") == name])
        out += candidates([c for _, c in inv.campaigns.values() if c.get("area") == name])
        fm = data.get("fault_model", [])
        if fm:
            out.append("  faults:")
            for fid in fm:
                explored = any(
                    c["kind"] == "explore" and c["result"]["complete"] and c["result"]["violations"] == 0
                    and c["params"]["bounds"].get("faults", {}).get(fid, 0) > 0
                    for _, c in inv.campaigns.values() if c.get("area") == name
                )
                traced, tested = (any(
                    c["kind"] == k and fid in c["params"]["faults"] and c["result"][RUN_KEYS[k][1]] == 0
                    and "no_verdict" not in c["result"]
                    for _, c in inv.campaigns.values() if c.get("area") == name
                ) for k in ("trace", "testbed"))
                state = " and ".join(
                    s for s, b in (("explored", explored), ("traced", traced), ("checked", tested)) if b
                ) or "none"
                out.append(f"    {fid:<16} {state}")
            out.append("  (a fault counts as explored, traced or checked only through campaigns without failures;"
                       " as traced, only through those with a verdict on every run)")
        for s in data.get("out_of_scope", []):
            out.append(f"  out of scope: {s}")
    for name, (_, data) in sorted(inv.designs.items()):
        out.append("")
        out.append(f"Design properties of {name} (- : not shown, for the reason in coverage/design/{name}.json)")
        for p in data["properties"]:
            satisfied, happens = (f"{len(p[k]['theorems'])} theorems" if "theorems" in p[k] else "-"
                                  for k in ("satisfied", "happens"))
            logs = ", ".join(p["logs"].get("checks", ["-"]))
            out.append(f"  {p['id']:<20} satisfied {satisfied:<11} happens {happens:<11} logs {logs}")
    return "\n".join(out)
