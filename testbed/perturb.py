#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""How sensitive trace validation is: validate the traces of runs of the test bed again with one
observation removed or altered.

    python3 -I testbed/perturb.py RUN_DIR... --out FILE [--model attrd|cib|controld] [--places N]
        [--factor N] [--max-configs N] [--timeout SECONDS] [--jobs N] [--pcmk-model PATH]

For each run (a directory testbed/run.py wrote), reduces it as testbed/validate.py does and
validates the trace intact, then changed in one place: for every kind of observation, up to
`--places` of them removed, and, for the kinds of `ALTER`, up to as many altered (another node,
value, delay, version, digest, request, kind of message or change of the CIB; the values and delays
are others that clients of the trace set for the same attribute, as one that nobody set would be
refuted at once; a digest is another of the trace; for a message sent that shows it, another state
of the sender's election). Of the controllers' lines, every argument is altered: to another node,
word, state, input or operation of a message, or the next number (of several versions of the CIB,
only the first, so that another may still explain the trace); a list of nodes loses its last, or is
reversed where its order counts. The kinds of the driver's faults are named `drv:KIND`. The
places depend only on the run's name, the change and the kind; more places include those of fewer.
FILE gets one JSON object a line for each validation:

    {"run": NAME, "model": MODEL, "op": "intact" | "drop" | "alter", "kind": KIND,
     "seq": i, "index": i, "obs": {...}, "altered": {...},
     "result": "rejected" | "inconclusive" | "accepted" | "no-answer" | "replay-refused",
     "reason": WHY-NO-ANSWER, "limit": n, "configs": n, "consumed": n, "observations": n, "seconds": x,
     "pcmk_model": SHA256, "trace": SHA256}

A changed trace gets a limit of `--factor` times the configurations that the intact one took, at
least `FLOOR` and at most `--max-configs`. `no-answer` is a validation that ran out of time or was
killed (for want of memory, say, or by a crash of pcmk-model), as `reason` tells. Only `rejected`
says that the validator refuted the change: the search for the others stopped before a verdict,
and an accepted one may still be a trace that Pacemaker can make (a run without a query is as good
a run). An existing FILE is continued (a last line cut short is dropped): validations it has are
not repeated, except those without an answer and those that reached a lower limit than now, whose
last record counts. It is refused if it has validations of a run of the same name with another
pcmk-model or another trace.

This judges the validator, not Pacemaker, so it writes no campaign. It prints the counts for each
change and kind, of all that FILE has of the runs given; and those of all changes but those of what
the validator believes (`GIVEN`: what the trace says of the environment, which is no output of the
model). Exit status: 0 when the trial ran, 1 when
an intact trace was not accepted (its changes are not tried) or the replay refused a witness, 2
when the reducer did not take a run, or on a usage or setup error.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import subprocess
import sys
import time
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

if __package__ in (None, ""):  # run as a file (python3 -I path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import reduce_controld  # noqa: E402
from testbed.reduce_common import UnsupportedError  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402
from testbed.validate import MODEL, REDUCERS, STATUS  # noqa: E402

Trace = dict[str, Any]
Obs = dict[str, Any]
# the new value of a field, from the old one, the trace and the observation
Change = Callable[[Any, Trace, Obs], Any]
FLOOR = 20_000


def next_node(node: int, trace: Trace, _: Obs) -> int:
    return (node + 1) % int(trace["nodes"])


def next_request(request: int, trace: Trace, _: Obs) -> int:
    """The next request with other contents (requests are compared by these), if there is one."""
    requests = trace["requests"]
    after = [*range(request + 1, len(requests)), *range(request)]
    return next((r for r in after if requests[r] != requests[request]), request)


def next_update(version: str, _: Trace, __: Obs) -> str:
    epochs, updates = version.rsplit(".", 1)
    return f"{epochs}.{int(updates) + 1}"


def next_epoch(version: str, _: Trace, __: Obs) -> str:
    admin, epoch, updates = version.split(".")
    return f"{admin}.{int(epoch) + 1}.{updates}"


def one_more(n: int, _: Trace, __: Obs) -> int:
    return n + 1


def other_change(changes: list[dict[str, Any]], trace: Trace, _: Obs) -> list[dict[str, Any]]:
    """The changes with the last value that they set another, which a request of the trace sets for the
    same key, or if none does, the next number."""
    i = next((i for i in range(len(changes) - 1, -1, -1) if changes[i]["value"] is not None), None)
    if i is None:
        return changes
    key, value = changes[i]["key"], changes[i]["value"]
    others = {c["value"] for r in trace["requests"]
              for one in ([r["changes"]] if r["op"] == "patch" else r["requests"])
              for c in one if c["key"] == key and c["value"] not in (None, value)}
    return [*changes[:i], {"key": key, "value": min(others, default=value + 1)}, *changes[i + 1:]]


def other_digest(digest: int, trace: Trace, _: Obs) -> int:
    """The next digest of the trace, or if it has one only, a new one."""
    others = {o["digest"] for seq in trace["sequences"] for o in seq if "digest" in o} - {digest}
    return min((d for d in others if d > digest), default=min(others, default=digest + 1))


def requested(field: str, trace: Trace, obs: Obs) -> list[Any]:
    """What the clients of the trace asked for the attribute of `obs`. (None did for attribute 0, the
    protocol version, whose value is always the same.)"""
    return [o[field] for seq in trace["sequences"] for o in seq
            if o["kind"] == "client" and o["attr"] == obs["attr"] and o[field] is not None]


def other_value(value: str | None, trace: Trace, obs: Obs) -> str | None:
    """Another value that a client set for the attribute (values are compared ignoring case), if any,
    which is not the one that the observation says it replaced."""
    values = {v.lower(): v for v in requested("value", trace, obs)}
    old = (value or "").lower()
    for v in (old, (obs.get("old") or "").lower()):
        values.pop(v, None)
    after = [k for k in sorted(values) if k > old] or sorted(values)
    return values[after[0]] if after else value


def other_reply(values: list[list[Any]], trace: Trace, obs: Obs) -> list[list[Any]]:
    """The values that answer a query, the first of them another."""
    return [[host, other_value(v, trace, obs) if i == 0 else v] for i, (host, v) in enumerate(values)]


def other_delay(delay: int, trace: Trace, obs: Obs) -> int:
    """Another write delay that a client set for the attribute, if any."""
    return min((d for d in requested("delay", trace, obs) if d != delay), default=delay)


def other_message(msg: str, _: Trace, __: Obs) -> str:
    return "confirm" if msg != "confirm" else "update"


def other_state(election: str | None, _: Trace, __: Obs) -> str | None:
    """Another state of the sender's election, if the trace shows one."""
    return election and ("lost" if election != "lost" else "won")


def next_of(*words: str) -> Change:
    """The word after this one, of those that may be in its place."""
    return lambda word, _, __: words[(words.index(word) + 1) % len(words)]


def one_less(nodes: list[int], _: Trace, __: Obs) -> list[int]:
    """The nodes without the last, or if there is none, the first node of the cluster."""
    return nodes[:-1] if nodes else [0]


def other_order(nodes: list[int], _: Trace, __: Obs) -> list[int]:
    return nodes[::-1]


OPERATION = {"vote": "no-vote", "no-vote": "vote", "join_announce": "join_offer", "join_offer": "join_announce",
             "join_request": "join_confirm", "join_confirm": "join_request", "join_ack_nack": "noop",
             "noop": "join_ack_nack"}


def other_operation(op: str, _: Trace, __: Obs) -> str:
    return OPERATION[op]


state = next_of("idle", "election", "integration", "finalizeJoin", "notDc", "policyEngine", "recovery", "releaseDc",
                "starting", "pending", "stopping", "terminate", "transitionEngine", "halt")
# the words of the controllers' lines, by the kind and the field
WORDS: dict[tuple[str, str], Change] = {
    ("controller-node", "state"): next_of("member", "lost"),
    ("controller-peer", "change"): next_of("now", "no longer"),
    ("other-dc", "op"): other_operation,
    ("quorum-written", "quorum"): next_of("true", "false"),
    ("te-cancels", "in"): next_of("active", "inactive"),
    ("verdict-sent", "verdict"): next_of("ack", "nack"),
    ("vote-ignored", "op"): other_operation,
    ("vote-lost", "op"): other_operation,
    ("vote-pass", "op"): other_operation,
}


def controller_line(kind: str) -> list[tuple[str, Change]]:
    """How the arguments of a line of `reduce_controld.LINES` are altered."""
    how: dict[str, Change] = {"n": one_more, "i": next_node, "o": next_node, "s": state}
    return [(field, how[form] if form in how else WORDS[kind, field]) for field, form in reduce_controld.FIELDS[kind]]


# for each model, the fields altered of each kind of observation, and how (not the DC of `set-dc`:
# the model has no node log that another took over)
ALTER: dict[str, dict[str, list[tuple[str, Change]]]] = {
    "attrd": {
        "set": [("new", other_value), ("peer", next_node)],
        "same": [("value", other_value), ("peer", next_node)],
        "kept": [("peer", next_node)],
        "delay": [("delay", other_delay)],
        "counted": [("peer", next_node)],
        "new-writer": [("peer", next_node)],
        "processed": [("peer", next_node)],
        "peer": [("node", next_node)],
        "query": [("values", other_reply)],
        "gave-up": [("left", one_more)],
        "sent": [("msg", other_message), ("election", other_state)],
        "delivered": [("msg", other_message), ("peer", next_node)],
        "drv:daemon-crash": [("node", next_node)],
        "drv:crash": [("node", next_node)],
        "drv:hang": [("node", next_node)],
    },
    "cib": {
        "forwarded": [("request", next_request)],
        "applied": [("version", next_update), ("from", next_node), ("request", next_request),
                    ("changes", other_change)],
        "failed": [("version", next_update)],
        "replaced": [("new", next_update), ("from", next_node), ("changes", other_change)],
        "not-applied": [("new", next_update)],
        "wrote": [("version", next_epoch)],
        "answered": [("dc", next_node)],
        "sync-failed": [("host", next_node)],
        "digested": [("version", next_update), ("from", next_node), ("digest", other_digest)],
        "differs": [("own", next_update), ("other", next_update), ("from", next_node)],
        "offered": [("member", next_node)],
        "finalized": [("host", next_node)],
        "drv:boot": [("node", next_node)],
        "drv:crash": [("node", next_node)],
    },
    # every argument, in their order (`args`)
    "controld": {
        **{kind: fields for kind in reduce_controld.LINES if (fields := controller_line(kind))},
        "confirm-taken": [("join", one_more), ("node", next_node)],
        "cpu-less": [("own", one_more), ("peer", one_more)],
        "cpu-more": [("own", one_more), ("peer", one_more)],
        "fsa-input": [("input", next_of(*map(reduce_controld.camel, sorted(reduce_controld.INPUTS)))),
                      ("state", state)],
        "got": [("from", next_node), ("op", other_operation)],
        "group": [("left", one_less), ("members", one_less)],
        "join-accepted": [("join", one_more), ("node", next_node), ("how", next_of("first", "better", "plain"))],
        "join-finalized": [("join", one_more), ("count", one_more), ("host", next_node)],
        "sent": [("to", lambda to, trace, obs: 0 if to == "all" else next_node(to, trace, obs)),
                 ("op", other_operation)],
        "sync-failed": [("join", one_more), ("host", next_node), ("how", next_of("old", "failed"))],
        "timer-popped": [("timer", next_of(*reduce_controld.TIMERS.values()))],
        "vote-done": [("round", one_more), ("peer", next_node), ("op", other_operation),
                      ("how", next_of("counted", "outside"))],
        # what the environment gives
        "cpu": [("time", one_more)],
        "downs": [("nodes", one_less)],
        "fenced": [("node", next_node)],
        "table": [("nodes", other_order)],
        "version": [("admin_epoch", one_more), ("epoch", one_more), ("num_updates", one_more)],
        "drv:boot": [("node", next_node)],
        "drv:crash": [("node", next_node)],
        "drv:kill": [("node", next_node)],
    },
}
# the kinds of observations that the validator takes from the trace, for each model that has any
GIVEN = {"controld": {"cpu", "downs", "fenced", "table", "version"}}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def altered(obs: Obs, field: str, at: int, change: Change, trace: Trace) -> Obs | None:
    """The observation with another value of the field `field`, which is its argument `at` where it has a
    list of these; None if there is no other or no such field."""
    if "args" in obs:
        args = obs["args"]
        new = {**obs, "args": [*args[:at], change(args[at], trace, obs), *args[at + 1:]]}
    elif field in obs:
        new = {**obs, field: change(obs[field], trace, obs)}
    else:
        return None
    return new if new != obs else None


def changed_at(trace: Trace, j: int, i: int, new: list[dict[str, Any]]) -> Trace:
    """The trace with the observation `i` of sequence `j` replaced by those of `new` (the rest is
    shared with `trace`, not copied: a trace may have tens of thousands of observations)."""
    seqs = list(trace["sequences"])
    seqs[j] = [*seqs[j][:i], *new, *seqs[j][i + 1:]]
    return {**trace, "sequences": seqs}


def trials(trace: Trace, name: str, model: str, places: int) -> Iterator[tuple[dict[str, Any], Trace]]:
    """The changes to try on the trace of the run `name`: what each is (`op`, `kind`, `seq`,
    `index`, `obs`, and `altered` with the `field`) and the changed trace."""
    where: dict[str, list[tuple[int, int]]] = {}
    for j, seq in enumerate(trace["sequences"]):
        for i, o in enumerate(seq):
            kind = o["kind"] if j < trace["nodes"] else f"drv:{o['kind']}"
            where.setdefault(kind, []).append((j, i))

    def shuffled(op: str, kind: str) -> list[tuple[int, int]]:
        found = where.get(kind, [])
        return random.Random(f"{name}/{op}/{kind}").sample(found, len(found))

    for kind in sorted(where):
        for j, i in shuffled("drop", kind)[:places]:
            what = {"op": "drop", "kind": kind, "seq": j, "index": i, "obs": trace["sequences"][j][i]}
            yield what, changed_at(trace, j, i, [])
    for kind, fields in sorted(ALTER[model].items()):
        for at, (field, change) in enumerate(fields):
            made = 0
            for j, i in shuffled(f"alter {field}", kind):
                if made == places:
                    break
                obs = trace["sequences"][j][i]
                new = altered(obs, field, at, change, trace)
                if new is not None:  # there may be no other node, value or request: try elsewhere
                    made += 1
                    yield {"op": "alter", "kind": kind, "field": field, "seq": j, "index": i,
                           "obs": obs, "altered": new}, changed_at(trace, j, i, [new])


def key(r: dict[str, Any]) -> tuple[Any, ...]:
    """What tells a validation from the others of a file."""
    return tuple(r.get(k) for k in ("run", "model", "op", "kind", "field", "seq", "index"))


def ask(trace: Trace, exe: Path, model: str, limit: int, timeout: float,
        more: tuple[str, ...] = ()) -> dict[str, Any]:
    """pcmk-model's verdict on a trace, with the parts `more` of its answer where it has them. Raises
    ValueError when it cannot read the trace, or gives an answer that does not go with its exit status."""
    start = time.monotonic()
    out: dict[str, Any] = {"result": "no-answer", "reason": f"no answer in {timeout:g} seconds"}
    try:
        done = subprocess.run([str(exe), "validate", "--model", model, "--max-configs", str(limit)],
                              input=json.dumps(trace), capture_output=True, text=True, check=False,
                              timeout=timeout)
    except subprocess.TimeoutExpired:
        pass
    else:
        if done.returncode in STATUS.values() and done.stdout.strip():
            out = json.loads(done.stdout)
            if STATUS.get(out["result"]) != done.returncode:
                raise ValueError(f"unexpected result {out['result']} with exit status {done.returncode}")
        elif 0 < done.returncode < 128:
            raise ValueError(f"pcmk-model exited with {done.returncode}: {done.stderr.strip()}")
        else:  # killed by a signal, here or inside a wrapper
            out["reason"] = f"pcmk-model ended with {done.returncode}: {done.stderr.strip()[-200:]}"
    return {"result": out["result"], **({"reason": out["reason"]} if "reason" in out else {}), "limit": limit,
            **{k: out.get(k) for k in ("configs", "consumed", "observations")},
            **{k: out[k] for k in more if k in out},
            "seconds": round(time.monotonic() - start, 1)}


def limit_of(configs: int, factor: int, max_configs: int) -> int:
    """The limit on the configurations for the changes of a trace accepted within `configs`."""
    return min(max_configs, max(FLOOR, factor * configs))


def settled(r: dict[str, Any] | None, limit: int) -> bool:
    """Whether a validation need not be made (again) with this limit on the configurations."""
    return r is not None and r["result"] != "no-answer" and not (
        r["result"] == "inconclusive" and r["limit"] < limit)


def read_records(path: Path, change: str = "op") -> list[dict[str, Any]]:
    """The records of an earlier trial, whose key `change` tells what was changed. A last line that
    was cut short is cut off the file. Raises ValueError, leaving the file as it is, when it has anything else."""
    data = path.read_bytes() if path.exists() else b""
    whole = data[:data.rfind(b"\n") + 1]
    rest = data[len(whole):]
    start = b'{"run": '
    try:
        records = [json.loads(line) for line in whole.splitlines()]
        good = all(isinstance(r, dict) and {"run", "model", change, "result"} <= r.keys() for r in records)
    except ValueError:
        good = False
    if not good or not (rest.startswith(start) or start.startswith(rest)):
        raise ValueError(f"{path} has a line that is no record of a validation")
    if rest:
        with path.open("r+b") as f:
            f.truncate(len(whole))
    return records


def table(records: list[dict[str, Any]]) -> str:
    """The results of the changed traces, for each change and kind."""
    results = ("rejected", "inconclusive", "no-answer", "accepted", "replay-refused")
    rows: dict[tuple[str, str], Counter[str]] = {}
    for r in records:
        if r["op"] != "intact":
            what = f"{r['kind']}.{r['field']}" if "field" in r else r["kind"]
            given = GIVEN.get(r["model"], set())
            for row in ((r["op"], what), (r["op"], "all"), ("all", ""),
                        *([("all", "but what is given")] if given and r["kind"] not in given else [])):
                rows.setdefault(row, Counter())[r["result"]] += 1
    lines = [f"{'':<32}" + "".join(f"{x:>15}" for x in results)]
    for (op, what), n in sorted(rows.items(), key=lambda kv: (kv[0][0] == "all", kv[0][0],
                                                              kv[0][1] == "all", kv[0][1])):
        lines.append(f"{f'{op} {what}'.strip():<32}" + "".join(f"{n[x]:>15}" for x in results))
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="testbed/perturb.py", description=__doc__.split("\n\n")[0])
    ap.add_argument("runs", nargs="+", type=Path, help="run directories of testbed/run.py")
    ap.add_argument("--out", type=Path, required=True, help="where to add a record of each validation")
    ap.add_argument("--model", choices=sorted(ALTER), default="attrd",
                    help="the model to validate against (default attrd)")
    ap.add_argument("--places", type=int, default=3, help="places to change for each kind (default 3)")
    ap.add_argument("--factor", type=int, default=4,
                    help="configurations for a changed trace, in multiples of the intact one's (default 4)")
    ap.add_argument("--max-configs", type=int, default=200_000, help="limit on the configurations")
    ap.add_argument("--timeout", type=float, default=300, help="seconds for each validation")
    ap.add_argument("--jobs", type=int, default=1, help="validations at a time (each may take 2 GB)")
    ap.add_argument("--pcmk-model", type=Path, default=MODEL, help="the pcmk-model executable")
    args = ap.parse_args(argv)
    if not args.pcmk_model.exists():
        print(f"perturb: {args.pcmk_model} not found (lake build)", file=sys.stderr)
        return 2
    exe = digest(args.pcmk_model.read_bytes())
    names: set[str] = set()
    status = 0
    try:
        done = {key(r): r for r in read_records(args.out)}  # the last record of each
        with args.out.open("a", encoding="utf-8") as out:
            for run_dir in args.runs:
                name = run_dir.resolve().name
                try:
                    trace = REDUCERS[args.model](read_jsonl(run_dir / "events.jsonl"))
                except UnsupportedError as e:
                    print(f"{name}: unsupported ({e})")
                    status = 2
                    continue
                names.add(name)
                of = {"run": name, "model": args.model}
                made = {"pcmk_model": exe, "trace": digest(json.dumps(trace).encode())}
                if any(r[k] != made[k] for r in done.values() for k in made
                       if (r["run"], r["model"]) == (name, args.model)):
                    raise ValueError(f"{args.out} has validations of a run {name} with another pcmk-model or "
                                     f"trace (or of another run of that name)")

                def validate(what: dict[str, Any], changed: Trace, limit: int,
                             of: dict[str, Any] = of, made: dict[str, Any] = made) -> dict[str, Any]:
                    return {**of, **what, **ask(changed, args.pcmk_model, args.model, limit, args.timeout),
                            **made}

                def keep(r: dict[str, Any]) -> None:
                    done[key(r)] = r
                    out.write(json.dumps(r) + "\n")
                    out.flush()

                whole = key({**of, "op": "intact"})
                if not settled(done.get(whole), args.max_configs):
                    keep(validate({"op": "intact"}, trace, args.max_configs))
                intact = done[whole]
                if intact["result"] != "accepted":
                    print(f"{name}: the intact trace is {intact['result']}; its changes are not tried")
                    status = max(status, 1)
                    continue
                limit = limit_of(intact["configs"], args.factor, args.max_configs)
                with ThreadPoolExecutor(args.jobs) as pool:
                    todo = [pool.submit(validate, what, changed, limit)
                            for what, changed in trials(trace, name, args.model, args.places)
                            if not settled(done.get(key({**of, **what})), limit)]
                    try:
                        for f in as_completed(todo):
                            keep(f.result())
                    except BaseException:
                        pool.shutdown(cancel_futures=True)
                        raise
                print(f"{name}: accepted within {intact['configs']} configurations; "
                      f"{len(todo)} changes tried, with a limit of {limit}")
    except (OSError, ValueError) as e:
        print(f"perturb: {e}", file=sys.stderr)
        return 2
    mine = [r for r in done.values() if r["model"] == args.model and r["run"] in names]
    print(table(mine))
    return max(status, any(r["result"] == "replay-refused" for r in mine))


if __name__ == "__main__":
    sys.exit(main())
