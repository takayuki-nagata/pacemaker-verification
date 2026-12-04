# Methodology

## Three artifacts

1. **Specification** (`PcmkVerif.Spec`): what Pacemaker should do, stated declaratively
   from its documentation (*Pacemaker Explained* and the man pages of the tools). It is
   small, readable, and reviewed by a person; `spec.lock` records every statement so that a
   change cannot pass unnoticed.
2. **Model** (`PcmkVerif.Model`): an executable Lean program that follows the C code of
   Pacemaker 2.1.11 function by function, with a reference to the upstream function in each
   docstring.
3. **Proofs** (`PcmkVerif.Proofs`): theorems that the model satisfies the specification.

For the daemons, which react to messages, timers, client commands and faults on several
nodes, the model is to be a transition system: a global state made of every node's local
state, the messages in flight and the membership, and one step per event. The
specification will then state properties of the reachable states and of the runs. No such
model exists yet; this section and the next ones say how it will be claimed and checked.

Keeping the specification apart from the model is deliberate: a model copied from the C
code reproduces the code's bugs, and a proof that "the model does what the model does"
says nothing. The specification is the independent reading; where the two cannot be
reconciled, the difference is a finding.

## What is proved

For each theorem in `PcmkVerif.Proofs`: the model satisfies the stated property, for every
input. Trusted base:

- the Lean 4 kernel of the toolchain named in `lean-toolchain` (`scripts/run_leanchecker.sh`
  re-checks the compiled declarations with `leanchecker`);
- the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by
  `scripts/lean/CheckAxioms.lean`; `sorry`, `native_decide`, `implemented_by` and custom
  axioms are rejected);
- the statements themselves: a theorem is only as meaningful as its statement, which is why
  `Spec` changes are reviewed.

## What is explored

No exploration has been made yet. An exploration enumerates every state of a model
reachable within stated bounds (for example 3 nodes, 12 steps, 2 client requests, one
partition and one hang) and checks stated properties of each state or, for bounded
properties of runs, of each run. A complete exploration supports the claim: the model
satisfies the property in every state (or run) reachable within those bounds. It says
nothing beyond them. Only complete enumerations count; random walks find bugs but support
no claim.

The explorer is a `Model`-layer program under the same rules (total, computable, no
forbidden constructs), but its verdict comes from running compiled code, not from the
kernel. The trusted base of an explored claim therefore adds the explorer's code, the Lean
compiler and runtime, the C compiler that builds them, and the record of the run (bounds,
`complete`, number of states), which `scripts/inventory.py` checks for shape only. A
property that matters is proved where possible.

Which method a property gets depends on its kind:

- **Safety** (nothing bad happens, for example a resource is not started elsewhere before
  its node is known to be fenced): proved as an inductive invariant over every event of the
  fault model where possible, and explored within bounds to find counterexamples early.
- **Liveness** (something good eventually happens, for example a single DC after the
  faults stop): it needs fairness and eventual stability, which are not modeled; it is only
  explored in a bounded form, "within k steps after the last fault".

## What is tested

The differential tests feed the same input to Pacemaker 2.1.11 (the oracle: tools such as
`crm_simulate`, `crm_rule` and `iso8601`, or small C harnesses linked with Pacemaker's
libraries) and to `pcmk-model`, normalize both outputs and compare them. Inputs come from
generators and from upstream's regression corpus (`cts/scheduler`), restricted to the
modeled subset; the model answers `unsupported` outside it, and those cases are skipped,
not counted as agreement.

Agreement on the tested inputs is evidence that the model follows the implementation; it is
not a proof. Each disagreement is kept as a regression input and classified as a bug of the
model, a bug of Pacemaker, or an intended difference.

Distributed behaviour is to be tested by trace validation (not built yet): a multi-node
test cluster runs Pacemaker 2.1.11 under injected faults and concurrent client commands,
its logs are reduced to a trace of events, and the model decides whether the trace is one
of its behaviours. A rejected trace is a bug of the model or of Pacemaker. Independently of
the model, the test bed is to check properties visible from outside (for example a
resource active on two nodes) and to run Pacemaker built with sanitizers.

## Fault model

Claims about distributed behaviour hold relative to this fault model and these
assumptions. The vocabulary is `coverage/faults.json`, shared by the models and the test
bed; each area lists the faults it considers (`coverage/<area>.json`, `fault_model`).

- **delay:** any message may be delayed relative to any local event: the models are to
  interleave delivery with every local step. Timers and timeouts fire nondeterministically, which
  over-approximates real time: a counterexample may need an ordering that the configured
  timeouts exclude, and is then classified as not a bug.
- **partition:** the membership splits and later merges.
- **hang:** a node stops and resumes. It is removed from the membership but keeps its own,
  stale view and may act on it (timers, agent results, client requests) before it learns
  of the change.
- **crash-reboot:** a node loses its volatile state (transient attributes, operation
  history, queued messages) and rejoins with the CIB on its disk, possibly an old one.
- **daemon-crash:** one daemon loses its state and is respawned; the others keep theirs.
- **fence-failure** and **agent-failure:** a fencing request or a resource operation ends
  with success, failure or timeout, after any delay.

Client commands (the tools that change attributes, the CIB or resources) arrive at any
node at any time, interleaved with messages and faults; what a command's success
guarantees is part of the specification.

Assumed, and therefore not covered: the correctness of corosync (agreement on membership
and total order of messages within a view), the absence of Byzantine behaviour, and
reliable disks. Clock skew is not modeled yet. Asymmetric partitions may break corosync's
assumptions; the test bed uses them as stress only.

## Inventory

Suspected bugs are kept in `findings/` (one file each, with status, evidence and whether
upstream's development branch still has the problem). The scope of the search is kept in
`coverage/<area>.json` (targets with goals, the faults considered, what is out of scope),
and every run that a claim rests on is a campaign in `coverage/campaigns/` (commit,
parameters, results, and where each failure was triaged). `python3 -I
scripts/inventory.py report` shows the findings and, per target and per fault, what has
been reached.

## Current claims

### Score arithmetic (`lib/common/scores.c`)

Modeled: `pcmk__add_scores`, `pcmk_readable_score` (and `score2char`), `pcmk_parse_score`
with the `strtoll` scan of `pcmk__scan_ll`, and `char2score` (`PcmkVerif.Model.Score`).

**Proved** (`PcmkVerif.Proofs.Score`). The three specification theorems hold for every
score within `±INFINITY` (and, for parsing, every non-`NULL` string of the documented
forms); the facts beyond the documentation hold for every integer:

- `addScores_spec`: addition follows the documented rules (`-INFINITY` added to any score
  is `-INFINITY`; `INFINITY` plus any score other than `-INFINITY` is `INFINITY`) and, as our
  reading of the documented range, adds finite scores as integers bounded to
  `±INFINITY` (`PcmkVerif.Spec.IsScoreAddition`);
- `char2score_spec`: `INFINITY`, `+INFINITY`, `-INFINITY`, `red`, `yellow`, `green` and
  every decimal integer within the bounds read as documented (`PcmkVerif.Spec.IsScoreParser`);
- `readableScore_spec`: every score is displayed as a string that reads back as the same
  score (`PcmkVerif.Spec.IsScoreDisplay`);
- beyond the documentation: addition is commutative, is **not** associative (a finite sum
  that reaches `INFINITY` stays there: `(999999 + 1) + (-1)` is `INFINITY`, while
  `999999 + (1 + (-1))` is 999999), always yields a score, and treats arguments beyond the
  bounds as the bound.

**Tested** (`python3 -I difftest/run.py scores`, harness `oracle/harness/scores.c` linked
with Pacemaker 2.1.11's libcrmcommon; campaign `C-0001` in `coverage/campaigns/`): with
`--seed 0 --count 100000`, 394,149 requests compared, all in agreement; 6,803 requests
outside the modeled subset (integers beyond a C `int`, strings that are not ASCII or
contain NUL) skipped. The requests cover the
boundaries of every comparison in the code, the inputs of upstream's unit tests, edge cases
of `strtoll` (white space, signs, trailing text, values beyond `long long`) and random
requests, with random values for `red`, `yellow` and `green`.

Finding about Pacemaker (`findings/F-0001.md`): `pcmk__add_scores` adds its arguments
before checking them, so arguments near the limits of `int` (for example `INT_MAX` and 1)
overflow a signed `int`, which is undefined behaviour in C. The overflowed sum is never
returned, and the tests agree on such inputs with the build in the oracle image.

Not covered (as `out_of_scope` in `coverage/scores.json`): how the scheduler sets `red`,
`yellow` and `green` from the node health options (they are inputs here), strings that are
not ASCII or contain NUL, and integers beyond a C `int`.

## What is not covered

Anything outside the modeled subset; the parts of Pacemaker the model does not follow (the
cluster stack, I/O, timing, concurrency between daemons unless modeled explicitly); the
XML parsing of the oracle's input and output, which belongs to the test harness; and the
correctness of the C compiler and of the libraries Pacemaker links with.
