#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Draw a run of the test bed as a space-time diagram of its attribute or CIB managers, for triage.

    uv run --locked --group dev python scripts/spacetime.py RUN_DIR [--model cib] [-o FILE]

Reduces the run's events.jsonl to the trace the validator of the model reads
(testbed/reduce_attrd.py, or testbed/reduce_cib.py with `--model cib`) and writes one HTML file
(RUN_DIR/spacetime.html, or cib-spacetime.html, unless -o names another) that opens offline: Plotly's JavaScript is
in it. A development tool: it needs Plotly (the dev group of pyproject.toml), and it never
runs pcmk-model.

The diagram has one column per node, time (ms since the first observation) going down. Every
observation is a marker of its kind (the legend shows and hides kinds), with its fields, its
sequence and its index there on hover. For the attribute managers, every message received is an
arrow from the observation `sent` of its sender to the `delivered` of its receiver; for the CIB
managers, every request is one from the `forwarded` of the node that sends it to the `applied`
or `failed` of each node that processes it. A message or request that no node is seen to
receive within the trace (which ends at the driver's activity-end) is marked apart. A copy of
the CIB has no arrow, as no line shows it being sent: the `replaced` or `not-applied` of the
node that gets it names its sender on hover. Faults (the last sequence of the trace) are
markers in a column of their own, with bands over the nodes' columns: a hang until the node's
resume or crash, a partition until the next merge, and the span of each observation of the
faults' sequence (when its effect took hold, as the reducer reads it). The bands are a guide
only: the band of a partition covers every node, whatever its groups (they are in the marker's
hover), and ends at the next merge of any kind, which may be another node's rejoining while the
partition holds.

When the run's directory holds the validator's answer (validate.out.json or
cib-validate.out.json, written by testbed/validate.py) for a rejected or inconclusive trace,
the observations the furthest configuration consumed are drawn solid and the rest faded, the
next observation of every sequence is circled in red, the model's state there is summed up in a
note, and the view starts around them. For an accepted trace, the transitions of the run found
that show no observation (corosync ordering a message, say) are drawn as crosses left of their
node's column, or in the faults' for one of no single node, at the time of the last observation
before them; `order`, which is most of them, is hidden until its entry in the legend is
clicked. The first violation of each property of the model on that run is circled in red. That
run is one explanation of the trace: Pacemaker may have taken another. The positions count in
the trace that was validated, so this needs the trace.json (or cib-trace.json) that
testbed/validate.py wrote beside it to equal the trace reduced now, and the next observations
validate.out.json names to be those of the trace at its positions, or the run it found to
consume the whole trace: otherwise (the reducer changed since, the trace was edited, as in a
mutation experiment, or validate.out.json is left from an earlier validation) nothing is
marked, and a warning says why, on stderr and in the diagram.

Exit status: 0 when the diagram was written, 2 when the run is not supported by the reducer
or on a usage error.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

if __package__ in (None, ""):  # run as a file (python path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import plotly.graph_objects as go  # noqa: E402

from testbed import reduce_attrd, validate  # noqa: E402
from testbed.reduce_common import UnsupportedError  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402

Pos = tuple[int, int]  # (sequence, index in it)

# the width of a node's column taken by observations of the same millisecond, side by side
SAME_MS_STEP = 0.07
SAME_MS_MAX = 8
# the same for transitions without an observation, which go to the left
SILENT_STEP = 0.02
STATE_KEYS = ("status", "writer", "election", "round", "voted", "primary", "dc")
STATE_LISTS = ("inbox", "outbox", "waitlist", "expected")
# how much of the trace before the next observations the view starts with (ms)
VIEW_MS = 2000
# the longest field of an observation shown on hover (a CIB's changes can be hundreds)
FIELD_CHARS = 300
# transitions of the run found that are hidden until asked for
HIDDEN = ("order",)


class Marks:
    """Where the validator stopped: the next position of every sequence, and the state there."""

    def __init__(self, out: dict[str, Any]) -> None:
        self.result: str = out["result"]
        self.positions: list[int] = list(out["positions"])
        self.state: dict[str, Any] = out.get("state") or {}

    def consumed(self, pos: Pos) -> bool:
        return pos[1] < self.positions[pos[0]]

    def next(self, trace: dict[str, Any]) -> list[Pos]:
        return [(j, i) for j, i in enumerate(self.positions) if i < len(trace["sequences"][j])]

    def note(self) -> str:
        """The model's state where the search stopped, a line per node."""
        lines = [f"{self.result}: stopped at positions {self.positions}"]
        for k, n in enumerate(self.state.get("nodes", [])):
            parts = [f"{key}={json.dumps(n[key])}" for key in STATE_KEYS if key in n]
            parts += [f"{key}={len(n[key])}" for key in STATE_LISTS if isinstance(n.get(key), list)]
            lines.append(f"node {k}: " + ", ".join(parts))
        if "parts" in self.state:
            lines.append(f"parts={json.dumps(self.state['parts'])}")
        return "<br>".join(lines)


class Witness:
    """The run that the validator found for an accepted trace: its events, each with how far the
    sequences are consumed after it, and what it says of the model's properties."""

    def __init__(self, out: dict[str, Any]) -> None:
        self.events: list[dict[str, Any]] = out["events"]
        self.properties: dict[str, dict[str, Any]] = out.get("properties", {})

    def before(self, move: int) -> list[int]:
        """How far the sequences are consumed before the move numbered `move` (from 1)."""
        return list(self.events[move - 2]["at"]) if move > 1 else [0] * len(self.events[0]["at"])

    def shown(self, move: int) -> list[Pos]:
        """The observations that the move consumes."""
        return [(j, i) for j, (a, b) in enumerate(zip(self.before(move), self.events[move - 1]["at"],
                                                      strict=True)) for i in range(a, b)]

    def silent(self) -> dict[str, list[int]]:
        """The moves that consume no observation, by the name of their event."""
        moves: dict[str, list[int]] = {}
        for m, e in enumerate(self.events, 1):
            if not self.shown(m):
                moves.setdefault(e["event"], []).append(m)
        return moves

    def place(self, trace: dict[str, Any], move: int) -> tuple[float, int]:
        """Where a move without an observation is drawn: left of its node's column, or of the
        faults', and the time of the last observation before it (the first of the trace, if none)."""
        seqs = trace["sequences"]
        at = self.before(move)
        times = [seqs[j][i - 1]["t"] for j, i in enumerate(at) if i > 0]
        event = self.events[move - 1]
        # an offer names the node offered to as well, but it is a step of the DC
        first, second = ("dc", "node") if event["event"] in ("offer", "reoffer") else ("node", "dc")
        node = event.get(first, event.get(second))
        column = node if isinstance(node, int) else len(seqs) - 1
        return column - 0.15, max(times) if times else min(s[0]["t"] for s in seqs if s)

    def note(self) -> str:
        """What the run says of the properties, a line each."""
        return "<br>".join(
            ["accepted: the run found is one explanation of the trace, not the only one"]
            + [f"{name}: applied {p['checked']} times, violated {p['violated']}"
               + (f", first at move {p['first']['move']}" if p["first"] else "")
               for name, p in sorted(self.properties.items())])


def request_links(trace: dict[str, Any]) -> dict[Pos, Pos]:
    """Of a trace of the CIB managers, the observation `forwarded` that sent the request of every
    `applied` and `failed`."""
    seqs = trace["sequences"]
    sent = {o["request"]: (j, i) for j, s in enumerate(seqs) for i, o in enumerate(s)
            if o["kind"] == "forwarded"}
    return {(j, i): sent[o["request"]] for j, s in enumerate(seqs) for i, o in enumerate(s)
            if o["kind"] in ("applied", "failed") and o["request"] in sent}


def load_marks(run_dir: Path, trace: dict[str, Any],
               model: str = "attrd") -> tuple[Marks | Witness | None, str | None]:
    """The validator's marks for the run, if it has them and they fit `trace`; else why not
    (None when there is nothing to mark)."""
    trace_name, out_name, _ = validate.files(model)
    out_file = run_dir / out_name
    if not out_file.exists():
        return None, None
    out = json.loads(out_file.read_text(encoding="utf-8"))
    if out.get("result") not in ("accepted", "rejected", "inconclusive"):
        return None, None
    saved = run_dir / trace_name
    if not saved.exists():
        return None, f"{out_name} without the {trace_name} it was made from: nothing marked"
    if json.loads(saved.read_text(encoding="utf-8")) != trace:
        return None, (f"{trace_name} differs from the trace reduced now (the reducer changed, or the "
                      "trace was edited): nothing marked")
    seqs = trace["sequences"]
    if out["result"] == "accepted":
        events = out.get("events") or [{}]
        if any("at" not in e for e in events):
            return None, f"{out_name} does not say where its events come in the trace: nothing marked"
        if events[-1]["at"] != [len(s) for s in seqs]:
            return None, (f"the run in {out_name} does not end where the trace does (left from an "
                          "earlier validation?): nothing marked")
        return Witness(out), None
    marks = Marks(out)
    if len(marks.positions) != len(seqs) or len(out.get("next", [])) != len(seqs):
        return None, f"{out_name} has positions for other sequences: nothing marked"
    for j, (i, want) in enumerate(zip(marks.positions, out["next"], strict=True)):
        got = seqs[j][i] if i < len(seqs[j]) else None
        if (want is None) != (got is None) or (
                got is not None and any(got.get(k) != v for k, v in want.items())):
            return None, (f"{out_name} names another next observation of sequence {j} "
                          "than the trace has (left from an earlier validation?): nothing marked")
    return marks, None


def layout_x(trace: dict[str, Any]) -> dict[Pos, float]:
    """The x of every observation: its node's column (the faults' after the nodes'), moved right
    for each earlier observation of the same column in the same millisecond."""
    xs: dict[Pos, float] = {}
    for j, seq in enumerate(trace["sequences"]):
        last, k = None, 0
        for i, o in enumerate(seq):
            k = k + 1 if o["t"] == last else 0
            last = o["t"]
            xs[(j, i)] = j + min(k, SAME_MS_MAX) * SAME_MS_STEP
    return xs


def short(value: Any) -> str:
    text = json.dumps(value)
    return text if len(text) <= FIELD_CHARS else text[:FIELD_CHARS] + "..."


def hover(trace: dict[str, Any], pos: Pos) -> str:
    o = trace["sequences"][pos[0]][pos[1]]
    fields = ", ".join(f"{k}={short(v)}" for k, v in o.items() if k not in ("t", "kind"))
    return f"{o['kind']} [{pos[0]}:{pos[1]}] t={o['t']}<br>{fields}"


def figure(trace: dict[str, Any], links: dict[Pos, Pos], marks: Marks | Witness | None = None,
           warning: str | None = None, title: str = "") -> go.Figure:
    """The space-time diagram of a reduced trace, the links from what a node received to what
    was sent, and where the validator stopped or the run it found."""
    seqs: list[list[dict[str, Any]]] = trace["sequences"]
    names: list[str] = list(trace["node_names"])
    faults = len(seqs) - 1
    times = [o["t"] for s in seqs for o in s]
    t0 = min(times, default=0)
    end = max(times, default=0) - t0
    xs = layout_x(trace)

    def y(pos: Pos) -> int:
        return int(seqs[pos[0]][pos[1]]["t"]) - t0

    fig = go.Figure()
    # bands of the faults, under everything else
    for i, o in enumerate(seqs[faults]):
        start = o["t"] - t0
        cols = [o["node"]] if isinstance(o.get("node"), int) else list(range(faults))
        if o.get("span"):
            for c in cols:
                fig.add_shape(type="rect", x0=c - 0.3, x1=c + 0.9, y0=start, y1=start + o["span"],
                              fillcolor="orange", opacity=0.25, line_width=0, layer="below")
        stop: int | None = None
        if o["kind"] == "hang":
            stop = next((p["t"] - t0 for p in seqs[faults][i + 1:]
                         if p["kind"] in ("resume", "crash") and p.get("node") == o["node"]), end)
        elif o["kind"] == "partition":
            stop = next((p["t"] - t0 for p in seqs[faults][i + 1:] if p["kind"] == "merge"), end)
        if stop is not None:
            for c in cols:
                fig.add_shape(type="rect", x0=c - 0.3, x1=c + 0.9, y0=start, y1=stop,
                              fillcolor="grey", opacity=0.15, line_width=0, layer="below")
    # arrows of the messages, one trace per kind of message
    by_msg: dict[str, list[tuple[Pos, Pos]]] = {}
    for got, sent in sorted(links.items()):
        msg = seqs[sent[0]][sent[1]].get("msg")
        name = f"message {msg}" if msg else f"request {seqs[got[0]][got[1]]['kind']}"
        by_msg.setdefault(name, []).append((sent, got))
    for name, pairs in sorted(by_msg.items()):
        ax: list[float | None] = []
        ay: list[int | None] = []
        size: list[int] = []
        for sent, got in pairs:
            ax += [xs[sent], xs[got], None]
            ay += [y(sent), y(got), None]
            size += [0, 9, 0]
        fig.add_trace(go.Scatter(x=ax, y=ay, mode="lines+markers", name=name,
                                 legendgroup="messages", line={"width": 1}, hoverinfo="skip",
                                 marker={"symbol": "arrow", "angleref": "previous", "size": size}))
    received = set(links.values())
    lost = [(j, i) for j in range(faults) for i, o in enumerate(seqs[j])
            if o["kind"] in ("sent", "forwarded") and (j, i) not in received]
    # the observations, one trace per kind, faded where the validator had not consumed them
    kinds: dict[str, list[Pos]] = {}
    for j, seq in enumerate(seqs):
        for i, o in enumerate(seq):
            kinds.setdefault(o["kind"], []).append((j, i))
    for kind, poss in sorted(kinds.items()):
        opacity = [0.3 if isinstance(marks, Marks) and not marks.consumed(p) else 1.0 for p in poss]
        fig.add_trace(go.Scatter(
            x=[xs[p] for p in poss], y=[y(p) for p in poss], mode="markers", name=kind,
            marker={"size": 7, "opacity": opacity,
                    "symbol": "diamond" if poss[0][0] == faults else "circle"},
            hovertext=[hover(trace, p) for p in poss], hoverinfo="text"))
    if lost:
        fig.add_trace(go.Scatter(
            x=[xs[p] for p in lost], y=[y(p) for p in lost], mode="markers",
            name="sent, not received in the trace", marker={"symbol": "x", "size": 10, "color": "black"},
            hovertext=[hover(trace, p) for p in lost], hoverinfo="text"))
    notes = [warning] if warning else []
    y_range = [end + 50, -50]
    if isinstance(marks, Witness):
        crosses: dict[tuple[float, int], int] = {}  # how many are at a place, side by side
        for event, moves in sorted(marks.silent().items()):
            at = []
            for x, t in (marks.place(trace, m) for m in moves):
                k = crosses[(x, t)] = crosses.get((x, t), -1) + 1
                at.append((x - min(k, SAME_MS_MAX) * SILENT_STEP, t))
            fig.add_trace(go.Scatter(
                x=[x for x, _ in at], y=[t - t0 for _, t in at], mode="markers",
                name=f"unobserved {event}", visible="legendonly" if event in HIDDEN else True,
                marker={"symbol": "cross-thin", "size": 9, "line": {"width": 2}},
                hovertext=[f"{event} (move {m} of the run found)<br>"
                           + ", ".join(f"{k}={short(v)}" for k, v in marks.events[m - 1].items()
                                       if k not in ("event", "at")) for m in moves], hoverinfo="text"))
        for name, p in sorted(marks.properties.items()):
            if p["first"] is None:
                continue
            m = p["first"]["move"]
            shown = [(xs[q], y(q)) for q in (marks.shown(m) if m else [])]
            if not shown:
                x, t = marks.place(trace, m) if m else (faults - 0.15, t0)
                shown = [(x, t - t0)]
            fig.add_trace(go.Scatter(
                x=[x for x, _ in shown], y=[t for _, t in shown], mode="markers",
                name=f"first violation of {name}",
                marker={"symbol": "circle-open", "size": 18, "color": "red", "line": {"width": 3}},
                hovertext=[f"{name} violated first at move {m} of the run found"] * len(shown),
                hoverinfo="text"))
        notes.append(marks.note())
    elif marks is not None:
        nxt = marks.next(trace)
        fig.add_trace(go.Scatter(
            x=[xs[p] for p in nxt], y=[y(p) for p in nxt], mode="markers", name="next (validator)",
            marker={"symbol": "circle-open", "size": 18, "color": "red", "line": {"width": 3}},
            hovertext=[hover(trace, p) for p in nxt], hoverinfo="text"))
        notes.append(marks.note())
        if nxt:
            ys = [y(p) for p in nxt]
            y_range = [max(ys) + VIEW_MS // 4, min(ys) - VIEW_MS]
    fig.update_layout(
        title=title, height=900, hovermode="closest", legend={"groupclick": "toggleitem"},
        xaxis={"tickvals": list(range(len(seqs))), "ticktext": [*names, "faults"],
               "range": [-0.5, len(seqs) - 0.2], "side": "top"},
        yaxis={"title": "ms since the first observation", "range": y_range},
        annotations=[{"text": n, "xref": "paper", "yref": "paper", "x": 0, "y": -0.02 - 0.04 * k,
                      "showarrow": False, "align": "left", "xanchor": "left", "yanchor": "top"}
                     for k, n in enumerate(notes)],
        margin={"b": 60 + 20 * sum(1 + n.count("<br>") for n in notes)})
    return fig


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="scripts/spacetime.py", description=__doc__.split("\n\n")[0])
    ap.add_argument("run", type=Path, help="a run directory of testbed/run.py")
    ap.add_argument("--model", choices=sorted(validate.REDUCERS), default="attrd",
                    help="the model whose trace to draw (default attrd)")
    ap.add_argument("-o", "--output", type=Path,
                    help="the HTML file (default RUN_DIR/spacetime.html, cib-spacetime.html for cib)")
    args = ap.parse_args(argv)
    events_file = args.run / "events.jsonl"
    if not events_file.exists():
        print(f"spacetime: {args.run} is not a run of the test bed (no events.jsonl)", file=sys.stderr)
        return 2
    links: dict[Pos, Pos] = {}
    events = read_jsonl(events_file)
    try:
        if args.model == "attrd":
            trace = reduce_attrd.reduce(events, links)
        else:
            trace = validate.REDUCERS[args.model](events)
            links = request_links(trace)
    except UnsupportedError as e:
        print(f"spacetime: unsupported: {e}", file=sys.stderr)
        return 2
    marks, warning = load_marks(args.run, trace, args.model)
    if warning:
        print(f"spacetime: {warning}", file=sys.stderr)
    out = args.output or args.run / ("spacetime.html" if args.model == "attrd" else f"{args.model}-spacetime.html")
    figure(trace, links, marks, warning, title=args.run.resolve().name).write_html(
        out, include_plotlyjs=True, full_html=True)
    print(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
