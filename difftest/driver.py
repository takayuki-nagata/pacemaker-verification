# SPDX-License-Identifier: GPL-2.0-or-later
"""Run requests through pcmk-model and an oracle, and compare the answers.

A request is a JSON object `{"op": ..., "input": ...}` as pcmk-model takes it. Each
subsystem module (for example `difftest.scores`) generates requests and translates them
into the line its oracle harness reads. Both programs answer one JSON line per request.

Outcome of a request:
* skipped:   pcmk-model answered `unsupported` (outside the modelled subset);
* agree:     both answered `ok` with equal values;
* disagree:  anything else, including an `error` from either side (an `error` is a bug of
             the driver, the harness or the model, never an agreement).
"""

from __future__ import annotations

import json
import subprocess
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
from typing import Any

BATCH = 10000


@dataclass
class Disagreement:
    request: dict[str, Any]
    model: object
    oracle: object


OUTCOMES = ("agree", "disagree", "skipped")


@dataclass
class Summary:
    agree: int = 0
    skipped: int = 0
    disagreements: list[Disagreement] = field(default_factory=list)
    by_op: dict[str, dict[str, int]] = field(default_factory=dict)  # op -> outcome -> count

    @property
    def compared(self) -> int:
        return self.agree + len(self.disagreements)

    def count(self, op: object, outcome: str) -> None:
        tally = self.by_op.setdefault(str(op), dict.fromkeys(OUTCOMES, 0))
        tally[outcome] += 1

    def add(self, other: Summary) -> None:
        self.agree += other.agree
        self.skipped += other.skipped
        self.disagreements.extend(other.disagreements)
        for op, tally in other.by_op.items():
            mine = self.by_op.setdefault(op, dict.fromkeys(OUTCOMES, 0))
            for k in OUTCOMES:
                mine[k] += tally[k]


def compare(requests: Sequence[dict[str, Any]], model: Sequence[object], oracle: Sequence[object]) -> Summary:
    """Classify each request by the two answers given to it."""
    if not (len(requests) == len(model) == len(oracle)):
        raise ValueError(
            f"answer counts differ: {len(requests)} requests, {len(model)} from the model, "
            f"{len(oracle)} from the oracle"
        )
    summary = Summary()
    for req, m, o in zip(requests, model, oracle, strict=True):
        op = req.get("op") if isinstance(req, dict) else None
        if isinstance(m, dict) and set(m) == {"unsupported"}:
            summary.skipped += 1
            summary.count(op, "skipped")
        elif isinstance(m, dict) and isinstance(o, dict) and set(m) == {"ok"} and m == o:
            summary.agree += 1
            summary.count(op, "agree")
        else:
            summary.disagreements.append(Disagreement(req, m, o))
            summary.count(op, "disagree")
    return summary


def run_lines(cmd: Sequence[str], lines: Sequence[str]) -> list[object]:
    """Feed lines to a line-in, JSON-line-out program and parse its answers."""
    proc = subprocess.run(
        list(cmd),
        input="".join(line + "\n" for line in lines),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"{cmd[0]} exited with {proc.returncode}: {proc.stderr.strip()}")
    answers: list[object] = []
    for out in proc.stdout.splitlines():
        try:
            answers.append(json.loads(out))
        except json.JSONDecodeError:
            answers.append({"unparsable": out})
    return answers


def run(
    model_cmd: Sequence[str],
    oracle_cmd: Sequence[str],
    requests: Iterable[dict[str, Any]],
    to_oracle: Callable[[dict[str, Any]], str],
    batch: int = BATCH,
) -> Summary:
    """Run the requests through both programs in batches and compare the answers."""
    summary = Summary()
    pending: list[dict[str, Any]] = []

    def flush() -> None:
        if not pending:
            return
        model = run_lines(model_cmd, [json.dumps(r, separators=(",", ":")) for r in pending])
        oracle = run_lines(oracle_cmd, [to_oracle(r) for r in pending])
        summary.add(compare(pending, model, oracle))
        pending.clear()

    for req in requests:
        pending.append(req)
        if len(pending) >= batch:
            flush()
    flush()
    return summary
