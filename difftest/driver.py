# SPDX-License-Identifier: GPL-2.0-or-later
"""Run requests through pcmk-model and an oracle, and compare the answers.

A request is a JSON object `{"op": ..., "input": ...}` as pcmk-model takes it. Each
subsystem module (for example `difftest.scores`) generates requests and translates them
into the line its oracle harness reads. Both programs answer one JSON line per request.

pcmk-model sees every request first; only the requests it supports go to the oracle (an
input outside the modelled subset may break the C library's assertions, which abort the
harness). When a run of the oracle goes wrong (a non-zero exit status, a count of answers
other than the count of lines, an answer that is not JSON, or anything on standard error,
such as a sanitizer's report), the lines are split in halves and run again, until each
line that goes wrong on its own is found; that line gets the answer `{"fault": ...}`. Then
the lines of the batch that did not fault are run together once more; if that run goes
wrong as well (state shared between lines, a fault at exit), or if no line faulted at all
(also a flaky failure), the batch's failure is kept in `Summary.unattributed`: it is not a
disagreement of any request, but a run with one is not a clean run. Not caught at all: a
line that answers twice in a run with one that does not answer. The count comes out right
and the answers in between are shifted, which shows as disagreements on the wrong requests
unless the shifted answers happen to be equal.

Outcome of a request:
* skipped:   pcmk-model answered `unsupported` (outside the modelled subset);
* agree:     both answered `ok` with equal values (equal after the subsystem's `normalize`,
             where it has one);
* disagree:  anything else, including an `error` from either side or a `fault` of the
             oracle (an `error` or a `fault` is a bug of the driver, the harness, the model
             or Pacemaker, never an agreement).
"""

from __future__ import annotations

import json
import subprocess
from collections.abc import Callable, Iterable, Mapping, Sequence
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
    unattributed: list[dict[str, object]] = field(default_factory=list)  # faults of no line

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
        self.unattributed.extend(other.unattributed)
        for op, tally in other.by_op.items():
            mine = self.by_op.setdefault(op, dict.fromkeys(OUTCOMES, 0))
            for k in OUTCOMES:
                mine[k] += tally[k]


Normalize = Callable[[str, object], object]


def compare(requests: Sequence[dict[str, Any]], model: Sequence[object], oracle: Sequence[object],
            normalize: Normalize | None = None) -> Summary:
    """Classify each request by the two answers given to it. `normalize(op, value)`, where
    given, maps both `ok` values before they are compared; a disagreement keeps them as
    they were."""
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
        elif (isinstance(m, dict) and isinstance(o, dict) and set(m) == {"ok"} == set(o)
              and (m == o if normalize is None
                   else normalize(str(op), m["ok"]) == normalize(str(op), o["ok"]))):
            summary.agree += 1
            summary.count(op, "agree")
        else:
            summary.disagreements.append(Disagreement(req, m, o))
            summary.count(op, "disagree")
    return summary


@dataclass
class Output:
    returncode: int
    stdout: str
    stderr: str


def execute(cmd: Sequence[str], lines: Sequence[str], env: Mapping[str, str] | None = None) -> Output:
    """Feed lines to a program and collect what it wrote."""
    proc = subprocess.run(
        list(cmd),
        input="".join(line + "\n" for line in lines),
        capture_output=True,
        text=True,
        errors="surrogateescape",
        check=False,
        env=None if env is None else dict(env),
    )
    return Output(proc.returncode, proc.stdout, proc.stderr)


def parse(stdout: str) -> list[object]:
    """One answer per line of output; a line that is not JSON becomes `{"unparsable": line}`."""
    answers: list[object] = []
    for out in stdout.splitlines():
        try:
            answers.append(json.loads(out))
        except json.JSONDecodeError:
            answers.append({"unparsable": out})
    return answers


def run_lines(cmd: Sequence[str], lines: Sequence[str]) -> list[object]:
    """Feed lines to a line-in, JSON-line-out program and parse its answers; a non-zero exit
    status is an error (pcmk-model is never expected to fail)."""
    out = execute(cmd, lines)
    if out.returncode != 0:
        raise RuntimeError(f"{cmd[0]} exited with {out.returncode}: {out.stderr.strip()}")
    return parse(out.stdout)


FAULT_TEXT = 2000  # characters kept of each stream of a fault


def fault(out: Output) -> dict[str, object]:
    """The answer of a line that went wrong on its own."""
    return {"fault": {"returncode": out.returncode, "stdout": out.stdout[-FAULT_TEXT:],
                      "stderr": out.stderr[-FAULT_TEXT:]}}


def is_fault(answer: object) -> bool:
    return isinstance(answer, dict) and set(answer) == {"fault"}


def clean_answers(out: Output, count: int) -> list[object] | None:
    """The answers of a run that went right (exit status 0, nothing on standard error, one
    JSON answer per line), or None."""
    answers = parse(out.stdout)
    if (out.returncode == 0 and not out.stderr and len(answers) == count
            and not any(isinstance(a, dict) and set(a) == {"unparsable"} for a in answers)):
        return answers
    return None


def bisect(cmd: Sequence[str], lines: Sequence[str], env: Mapping[str, str] | None,
           out: Output) -> list[object]:
    """The answers to lines whose run `out` went wrong, with a fault for each line that goes
    wrong on its own."""
    if len(lines) == 1:
        return [fault(out)]
    answers: list[object] = []
    for half in (lines[: len(lines) // 2], lines[len(lines) // 2:]):
        half_out = execute(cmd, half, env)
        ok = clean_answers(half_out, len(half))
        answers += ok if ok is not None else bisect(cmd, half, env, half_out)
    return answers


def oracle_lines(cmd: Sequence[str], lines: Sequence[str], env: Mapping[str, str] | None = None,
                 unattributed: list[dict[str, object]] | None = None) -> list[object]:
    """The oracle's answer to each line, with `{"fault": ...}` for each line whose run went
    wrong on its own (see the module's docstring). Always one answer per line. When the run
    went wrong, the lines that did not fault are run once more together; if that run goes
    wrong too (or no line faulted), it is appended to `unattributed` as a fault."""
    if not lines:
        return []
    out = execute(cmd, lines, env)
    ok = clean_answers(out, len(lines))
    if ok is not None:
        return ok
    answers = bisect(cmd, lines, env, out)
    if unattributed is not None:
        rest = [line for line, a in zip(lines, answers, strict=True) if not is_fault(a)]
        if len(rest) == len(lines):
            unattributed.append(fault(out))
        elif rest:
            again = execute(cmd, rest, env)
            if clean_answers(again, len(rest)) is None:
                unattributed.append(fault(again))
    return answers


def run(
    model_cmd: Sequence[str],
    oracle_cmd: Sequence[str],
    requests: Iterable[dict[str, Any]],
    to_oracle: Callable[[dict[str, Any]], str],
    batch: int = BATCH,
    normalize: Normalize | None = None,
    oracle_env: Mapping[str, str] | None = None,
) -> Summary:
    """Run the requests through both programs in batches and compare the answers: the
    model first, then the oracle on the requests the model supports."""
    summary = Summary()
    pending: list[dict[str, Any]] = []

    def flush() -> None:
        if not pending:
            return
        model = run_lines(model_cmd, [json.dumps(r, separators=(",", ":")) for r in pending])
        if len(model) != len(pending):
            raise ValueError(f"answer counts differ: {len(pending)} requests, {len(model)} from the model")
        supported = [i for i, m in enumerate(model) if not (isinstance(m, dict) and set(m) == {"unsupported"})]
        unattributed: list[dict[str, object]] = []
        answers = oracle_lines(oracle_cmd, [to_oracle(pending[i]) for i in supported], oracle_env,
                               unattributed)
        oracle: list[object] = [None] * len(pending)  # what the oracle never saw is skipped
        for i, a in zip(supported, answers, strict=True):
            oracle[i] = a
        batch_summary = compare(pending, model, oracle, normalize)
        batch_summary.unattributed = unattributed
        summary.add(batch_summary)
        pending.clear()

    for req in requests:
        pending.append(req)
        if len(pending) >= batch:
            flush()
    flush()
    return summary
