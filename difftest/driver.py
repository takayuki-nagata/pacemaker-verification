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
disagreement of any request, but a run with one is not a clean run. A run of the oracle
that does not end within the timeout (one for the whole run, whatever its number of lines)
is killed with what it started and has gone wrong like any other (its fault says
`"timeout"`). When a run goes wrong before any has gone right, the oracle is first run with
no lines at all; if that goes wrong too, the oracle fails whatever it is given (a wrong
ASAN_OPTIONS, a harness that does not start or hangs), and the driver stops with
`OracleBrokenError` instead of bisecting every line at two runs each. An oracle that starts
and ends cleanly but goes wrong on every line is still bisected to the end. Only the first
`FAULT_BODIES` faults keep what
the oracle wrote; later ones keep the exit status alone, with `"elided": true`, so that an
implementation bug hit by thousands of requests does not fill the report. Not caught at all: a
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
import os
import signal
import subprocess
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

BATCH = 10000
ORACLE_TIMEOUT = 60.0  # seconds a run of the oracle may take
FAULT_BODIES = 100  # faults that keep what the oracle wrote
KILL_GRACE = 10.0  # seconds to collect the output of a run killed for its timeout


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
    timeout: float | None = None  # the timeout, where the run was killed for exceeding it


def execute(cmd: Sequence[str], lines: Sequence[str], env: Mapping[str, str] | None = None,
            timeout: float | None = None) -> Output:
    """Feed lines to a program and collect what it wrote; a run that exceeds `timeout`
    seconds is killed, with the processes it started (its own session), and keeps what it
    wrote until then."""
    with subprocess.Popen(
        list(cmd),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        errors="surrogateescape",
        env=None if env is None else dict(env),
        start_new_session=True,
    ) as proc:
        data = "".join(line + "\n" for line in lines)
        try:
            stdout, stderr = proc.communicate(data, timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            try:
                stdout, stderr = proc.communicate(timeout=KILL_GRACE)
            except subprocess.TimeoutExpired:  # a process that left the session holds the pipes
                proc.wait()
                stdout, stderr = "", ""
            return Output(proc.returncode, stdout, stderr, timeout)
        except BaseException:  # an interrupt (the session no longer gets the terminal's)
            os.killpg(proc.pid, signal.SIGKILL)
            raise
    return Output(proc.returncode, stdout, stderr)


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


class OracleBrokenError(Exception):
    """The oracle went wrong with no lines to answer (see the module's docstring)."""

    def __init__(self, first: dict[str, object]) -> None:
        super().__init__(f"the oracle goes wrong even with no lines to answer: {first}")
        self.first = first


@dataclass
class OracleRuns:
    """What the driver keeps across the oracle's runs of one differential test."""
    clean: int = 0  # runs that went right
    faults: int = 0  # faults made, of lines and unattributed

    def fault(self, out: Output) -> dict[str, object]:
        """The fault of a run that went wrong."""
        body: dict[str, object] = {"returncode": out.returncode}
        if out.timeout is not None:
            body["timeout"] = out.timeout
        if self.faults < FAULT_BODIES:
            body.update(stdout=out.stdout[-FAULT_TEXT:], stderr=out.stderr[-FAULT_TEXT:])
        else:
            body["elided"] = True
        self.faults += 1
        return {"fault": body}


def is_fault(answer: object) -> bool:
    return isinstance(answer, dict) and set(answer) == {"fault"}


def clean_answers(out: Output, count: int) -> list[object] | None:
    """The answers of a run that went right (exit status 0, nothing on standard error, one
    JSON answer per line), or None."""
    answers = parse(out.stdout)
    if (out.returncode == 0 and out.timeout is None and not out.stderr and len(answers) == count
            and not any(isinstance(a, dict) and set(a) == {"unparsable"} for a in answers)):
        return answers
    return None


def _clean(runs: OracleRuns, out: Output, count: int) -> list[object] | None:
    answers = clean_answers(out, count)
    if answers is not None:
        runs.clean += 1
    return answers


def bisect(cmd: Sequence[str], lines: Sequence[str], env: Mapping[str, str] | None,
           out: Output, timeout: float | None = None, runs: OracleRuns | None = None) -> list[object]:
    """The answers to lines whose run `out` went wrong, with a fault for each line that goes
    wrong on its own."""
    runs = OracleRuns() if runs is None else runs
    if len(lines) == 1:
        return [runs.fault(out)]
    answers: list[object] = []
    for half in (lines[: len(lines) // 2], lines[len(lines) // 2:]):
        half_out = execute(cmd, half, env, timeout)
        ok = _clean(runs, half_out, len(half))
        answers += ok if ok is not None else bisect(cmd, half, env, half_out, timeout, runs)
    return answers


def oracle_lines(cmd: Sequence[str], lines: Sequence[str], env: Mapping[str, str] | None = None,
                 unattributed: list[dict[str, object]] | None = None,
                 timeout: float | None = ORACLE_TIMEOUT,
                 runs: OracleRuns | None = None) -> list[object]:
    """The oracle's answer to each line, with `{"fault": ...}` for each line whose run went
    wrong on its own (see the module's docstring). Always one answer per line. When the run
    went wrong, the lines that did not fault are run once more together; if that run goes
    wrong too (or no line faulted), it is appended to `unattributed` as a fault. `runs`
    carries the counts of earlier calls of the same test. Raises OracleBrokenError."""
    if not lines:
        return []
    runs = OracleRuns() if runs is None else runs
    out = execute(cmd, lines, env, timeout)
    ok = _clean(runs, out, len(lines))
    if ok is not None:
        return ok
    if runs.clean == 0:
        empty = execute(cmd, [], env, timeout)
        if _clean(runs, empty, 0) is None:
            raise OracleBrokenError(runs.fault(empty))
    answers = bisect(cmd, lines, env, out, timeout, runs)
    if unattributed is not None:
        rest = [line for line, a in zip(lines, answers, strict=True) if not is_fault(a)]
        if len(rest) == len(lines):
            unattributed.append(runs.fault(out))
        elif rest:
            again = execute(cmd, rest, env, timeout)
            if _clean(runs, again, len(rest)) is None:
                unattributed.append(runs.fault(again))
    return answers


def run(
    model_cmd: Sequence[str],
    oracle_cmd: Sequence[str],
    requests: Iterable[dict[str, Any]],
    to_oracle: Callable[[dict[str, Any]], str],
    batch: int = BATCH,
    normalize: Normalize | None = None,
    oracle_env: Mapping[str, str] | None = None,
    oracle_timeout: float | None = ORACLE_TIMEOUT,
) -> Summary:
    """Run the requests through both programs in batches and compare the answers: the
    model first, then the oracle on the requests the model supports. Raises OracleBrokenError."""
    summary = Summary()
    runs = OracleRuns()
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
                               unattributed, oracle_timeout, runs)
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
