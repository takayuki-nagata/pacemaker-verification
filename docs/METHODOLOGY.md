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
specification states properties of the reachable states and of the runs. The attribute
manager has such a model (`PcmkVerif.Model.Attrd`); this section and the next ones say how
it is claimed and checked.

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
  `scripts/lean/CheckEnv.lean`; `sorry`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `partial` outside the command line and custom axioms are rejected);
- the statements themselves: a theorem is only as meaningful as its statement, which is why
  `Spec` changes are reviewed.

## What is explored

An exploration enumerates every state of a model reachable within stated bounds (for example
3 nodes, 12 steps, 2 client requests, one partition and one hang) and checks stated
properties of each state or, for bounded properties of runs, of each run. A complete
exploration supports the claim: the model satisfies the property in every state (or run)
reachable within those bounds. It says nothing beyond them. Only complete enumerations
count; random walks find bugs but support no claim.

The explorer is a `Model`-layer program under the same rules (total, computable, no
forbidden constructs), but its verdict comes from running compiled code, not from the
kernel. The trusted base of an explored claim therefore adds the explorer's code, the Lean
compiler and runtime, the C compiler that builds them, and the record of the run (bounds,
`complete`, number of states), which the inventory (`scripts/inventory/`) checks for shape
only. A
property that matters is proved where possible. That the explorer visits every reachable
state is not proved.

An exploration checks Boolean properties of states and steps. For the attribute manager,
`PcmkVerif.Proofs.Attrd` proves that each check, where it succeeds, establishes the
statement of `PcmkVerif.Spec.Attrd` it stands for; the converse is not proved, so a
counterexample is read by hand before it is triaged. An explored claim also rests on the
model's abstractions, which are part of its trusted base: which of two
candidates beats the other in the election of the writer is a free choice (upstream compares
the CPU time they have used), an election times out only once the running nodes have nothing
left to process and no node is starting, corosync's guarantees hold by
construction (a message waits in its sender's outbox until a step puts it in the total
order, then reaches every member of the sender's part in one step, and at a split each group
misses the same last broadcasts), and the parameter `stable` of
`Spec.Attrd.WaitClusterStable` is a ghost of the model. The module documentation of
`PcmkVerif.Model.Attrd` states them.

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

Distributed behaviour is to be tested by trace validation (not built yet). The traces the
test bed (below) records are reduced to the events of a model, and the model decides
whether each trace is one of its behaviours. A rejected trace is then a bug of the model or
of Pacemaker.

## What is checked

The multi-node test bed (`testbed/`, described in `testbed/README.md`) runs Pacemaker
2.1.11 itself and judges the runs by checks made from outside. A **checked** claim says
that Pacemaker passed those checks in the recorded runs; no model is involved.

- **The cluster.** Three Pacemaker 2.1.11 nodes, built with AddressSanitizer and UBSan, run
  inside one container of the oracle image. Each node is a set of namespaces with its own
  corosync and its own disk, and a cgroup.
- **A run.** Every node issues client commands concurrently while the faults of the fault
  model are injected. Every fault is then healed and the cluster is left to settle.
- **The trace.** The commands with their exit codes and times, the faults, the fencing
  requests, the resource agent's starts and stops, and the daemons' logs are kept as a trace
  of the run.

A run is judged by these checks:

- no sanitizer report;
- no unexpected daemon exit;
- no log line that means an internal error;
- after the cluster settles, one DC and equal CIBs and attribute values on every node;
- an `attrd_updater --wait=local` client is answered only while its node applies an update
  of its own (`wait-local`);
- no primitive active on two nodes at once.

The last check rests on the test bed's fencing, which really powers the fenced node off.
Self-tests are meant to show that the checks detect a fence agent that lies and a
sanitizer report. They passed when the test bed was built but are not recorded as
campaigns yet.

A run that passes shows that, in that run, these checks found nothing. That is evidence
about those schedules of commands and faults, not about others. It also says nothing about
what a command's success guarantees: that needs a model.

The trusted base of these runs consists of:

- the isolation the kernel's namespaces and cgroups give the nodes;
- the driver, the test agents and the checks;
- the parsing of the logs.

Two choices make the test bed differ from a usual deployment:

- **corosync's transport.** corosync uses UDP unicast (`udpu`) instead of knet, which
  needs privileges a rootless container lacks. The membership protocol is the same.
- **The clock.** All nodes share one clock.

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
parameters, results, and where each failure was triaged). `uv run --locked --group dev
python scripts/inventory report` shows the findings and, per target and per fault, what
has been reached.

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
contain NUL) skipped. <!-- inv {"C-0001": {"params.seed": 0, "params.count": 100000,
"result.compared": 394149, "result.disagree": 0, "result.skipped": 6803}} --> The requests cover the
boundaries of every comparison in the code, the inputs of upstream's unit tests, edge cases
of `strtoll` (white space, signs, trailing text, values beyond `long long`) and random
requests, with random values for `red`, `yellow` and `green`.

Finding about Pacemaker (`findings/F-0001.md`): `pcmk__add_scores` adds its arguments
before checking them, so arguments near the limits of `int` (for example `INT_MAX` and 1)
overflow a signed `int`, which is undefined behaviour in C. UBSan reports the overflow when
the harness runs against the sanitizer build. The overflowed sum is never returned, and the
tests agree on such inputs with the build in the oracle image.

Not covered (as `out_of_scope` in `coverage/scores.json`): how the scheduler sets `red`,
`yellow` and `green` from the node health options (they are inputs here), strings that are
not ASCII or contain NUL, and integers beyond a C `int`.

### The attribute manager (`daemons/attrd/`)

Modeled (`PcmkVerif.Model.Attrd`): the attribute values of pacemaker-attrd on each node,
client updates with `--wait` (a client may also give up waiting), the peer messages (updates,
synchronization, confirmations),
the reactions to membership changes (of the attribute manager's process group, so a
crashed attribute manager is lost to its peers and joins again when it starts), the start of
an attribute manager, the attributes' write delays as far as they start elections (a changed
delay, or the end of one after a changed value), with the requests that set them, and the
votes and no-votes of the election of the writer, under the faults delay, partition, hang,
crash and reboot, and crash of an attribute manager (`coverage/attrd.json`). Not modeled:
writing to the CIB (and so what a write delay puts off), how long a write delay lasts,
Pacemaker Remote nodes, and, of `lib/cluster/election.c`, the comparison of the nodes' CPU
time (either may win) and the detection of election storms.

**Specified** (`PcmkVerif.Spec.Attrd`, from `attrd_updater --help` and *Pacemaker
Explained*): `Agreement` (once nothing is in flight and no fault is pending, every member
answers every query alike), `WaitLocal` and `WaitCluster` (what a successful `--wait=local`
or `--wait=cluster` promises, in the help's words), and `WaitClusterStable` (our reading of
`--wait=cluster` for the members that stay members with their attribute manager running).

**Proved** (`PcmkVerif.Proofs.Attrd`): the checks the explorer runs establish these
statements where they succeed (`agreementB_sound`, `waitB_local_sound`,
`waitB_cluster_sound`, `waitStableB_sound`); and two facts behind findings
(`broadcast_value_ignored` for F-0003, `election_sync_overwrites` for F-0007).

**Explored** (`python3 -I explore/run.py attrd`, commit `ef9497d`; every exploration
complete, none stopped by its limit of states). Agreement holds in every settled state
reachable within each of these bounds (1 attribute; a delay of messages is part of every
run):

- C-0022: 3 nodes, 2 client requests, depth 12, no fault: 1,839,727 states, agreement
  checked in 2,647 settled ones.
  <!-- inv {"C-0022": {"params.bounds.nodes": 3, "params.bounds.client_ops": 2, "params.bounds.depth": 12, "result.states": 1839727, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 2647}} -->
- C-0024: 2 nodes, 1 client request, depth 12, one partition: 1,016,864 states, agreement
  checked in 25 settled ones.
  <!-- inv {"C-0024": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 12, "result.states": 1016864, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 25}} -->
- C-0026: 2 nodes, 1 client request, depth 12, one hang: 449,353 states, agreement checked
  in 25 settled ones.
  <!-- inv {"C-0026": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 12, "result.states": 449353, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 25}} -->
- C-0028: 2 nodes, 1 client request, depth 12, one crash and reboot: 736,905 states,
  agreement checked in 115 settled ones.
  <!-- inv {"C-0028": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 12, "result.states": 736905, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 115}} -->
- C-0030: 2 nodes, 1 client request, depth 12, one respawn of an attribute manager: 232,437
  states, agreement checked in 26 settled ones.
  <!-- inv {"C-0030": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 12, "result.states": 232437, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 26}} -->
- C-0032: 3 nodes, 1 client request, depth 10, one crash and reboot: 1,526,227 states,
  agreement checked in 237 settled ones.
  <!-- inv {"C-0032": {"params.bounds.nodes": 3, "params.bounds.client_ops": 1, "params.bounds.depth": 10, "result.states": 1526227, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 237}} -->

The model has changed since that commit (among other things, it now has the messages of the
election), and these explorations have not been repeated: they are claims about the model
of commit `ef9497d`.

These bounds are small: with a fault, few settled states are reached within 12 steps, and
none of the runs of F-0007, which need 2 client requests and a fault, is within them.

In the same bounds, the other properties are violated (campaigns `C-0023`, `C-0025`,
`C-0027`, `C-0029`, `C-0031`). The shortest counterexample of each violated property was
read and triaged to a finding:

- `wait-local` (F-0004): a `--wait=local` client is answered by another node's update with
  the same call ID, in 3 steps without faults;
- `no-undefined-behaviour` (F-0002): a peer leaves while a `--wait=cluster` request waits,
  in 3 steps under each fault;
- `wait-cluster` (F-0006): a node joins, or an attribute manager is respawned, during the
  wait;
- `wait-cluster-stable` (F-0005): a node does not wait for a member whose protocol version
  it has not received.

An earlier exploration of the same bounds, at commit `acf1296` (campaigns `C-0011` to
`C-0021`), found a violation of agreement that was an error of the model's election
(`explore/corpus/attrd-win-before-own-update.json`); the election was changed, and the
review of that change found F-0007.

**Checked** on the test bed: see `C-0010` below.

### The cluster on the test bed (`testbed/`)

**Checked** (campaigns `C-0002` to `C-0010` in `coverage/campaigns/`). No model is
involved: these runs are judged only by the external checks, as they were at the campaigns'
commits.

The first campaigns, `C-0002` to `C-0005` (image `f62c6583f451`), were made with earlier
checks. The checks have changed since, and those campaigns have not been run again, so
their results could differ in either direction under the current checks:

- they failed two kinds of lines that are designed reactions of Pacemaker, and have been
  relaxed for them (`testbed/corpus/`);
- the window in which respawns and lost connections after a daemon kill are allowed now
  opens 1 s before the recorded kill and ends at the next fault, or end of a fault, that
  involves the node or changes the membership, at the end of all faults, and when any node
  is powered off or on;
- a window now explains one respawn of the killed daemon and of each daemon that depends
  on it, not every respawn on the node, and allows only the `I_ERROR` of losing the killed
  daemon; storms, loops and assertions fail even when a line also reads like a lost
  connection;
- the check for core files was removed: where cores go depends on the host's
  `core_pattern`, which the test bed cannot set, so crashes are seen through respawns and
  sanitizer reports (`testbed/README.md`);
- bad-news looked for election storms with a pattern that never matched Pacemaker's line
  (`<name> election storm detected`), and now uses the right one. On 2026-12-05 the logs
  of every run of these campaigns were searched for that line and for election loops,
  without regard to case: none had either, so this did not change any of the results below.

The first campaigns had these results under the earlier checks:

- `attrd-basic`: 20 runs with commands from every node and no faults. All passed.
  <!-- inv {"C-0003": {"params.runs": 20, "result.passed": 20}} -->
- `attrd-faults`: 5 runs, planned with a delay, a partition, a hang, a crash-reboot and a
  daemon kill each. 1 passed. <!-- inv {"C-0004": {"params.runs": 5, "result.passed": 1}} -->
- `cluster-fencing`: 5 runs with failing fencing, failing resource agents and hangs. 3
  passed. <!-- inv {"C-0005": {"params.runs": 5, "result.passed": 3}} -->
- `attrd-wait-cluster`: 3 runs, all failed on F-0002. <!-- inv {"C-0002": {"params.runs": 3, "result.failed": 3}} --> One also failed `bad-news` on a CIB
  digest mismatch notice, a test bed problem.

The later campaigns, `C-0006` and `C-0007` (commit `16b2bd0`, image `b4559eedd19a`), ran
two of these scenarios, `attrd-faults` and `cluster-fencing`, with the checks and the trace
of that commit (`testbed/README.md`). `attrd-basic` and `attrd-wait-cluster` have not been
run again.

- `attrd-faults`: 20 runs. 14 passed.
  <!-- inv {"C-0006": {"params.runs": 20, "result.passed": 14, "result.failed": 6}} -->
  Each of the 6 failures failed only `attrd-converge`, with the end state F-0003
  describes. In each, one or two of a node's own reboot-lifetime attributes (8 in all) were
  empty on that node and had the same value on the two others, and that node had logged
  that its unset value takes priority over that value.
- `cluster-fencing`: 20 runs. All passed.
  <!-- inv {"C-0007": {"params.runs": 20, "result.passed": 20}} -->

Two campaigns, `C-0008` and `C-0009` (commit `b448aae`, image `b4559eedd19a`), ran the
scenarios that reproduce F-0003 by fixed steps rather than by chance (`testbed/README.md`,
"Steps"): the other nodes come to hold a reboot-lifetime value for node1 that node1 does
not have, and node1 rejoins after a restart.

- `attrd-rejoin-restart` (node1 killed and booted again, fencing disabled): 5 runs, all
  failed. <!-- inv {"C-0008": {"params.runs": 5, "result.failed": 5}} -->
- `attrd-rejoin-fenced` (node1 hung and fenced, the fencing confirmed late): 5 runs, all
  failed. <!-- inv {"C-0009": {"params.runs": 5, "result.failed": 5}} -->

Each of these runs failed only `attrd-converge`, with the end state F-0003 describes.

Campaign `C-0010` (commit `acf1296`, image `b4559eedd19a`) ran `attrd-wait-local`, in which
every node sets attributes with `--wait=local`, judged also by the check `wait-local`: 10
runs, 5 failed. <!-- inv {"C-0010": {"params.runs": 10, "result.passed": 5, "result.failed": 5}} -->
Each failure failed only `wait-local`: a client was answered by a peer's update with the
same call ID before its own node had applied its update (F-0004).

The failures were triaged, and every failure in these nine campaigns is accounted for:

- **Test bed problems** (`testbed/corpus/`): checks that took designed reactions of
  Pacemaker for errors.
- **Findings about Pacemaker:**
  - `findings/F-0002.md`: pacemaker-attrd reads the integer keys of a table as pointers
    and crashes when a peer leaves, on every node where an `attrd_updater --wait=cluster`
    request is pending.
  - `findings/F-0003.md`: the broadcast by which a rejoining node restores its own
    attribute value is built with an element name its peers ignore. A stale value
    therefore stays on the other nodes and in the CIB.
  - `findings/F-0004.md`: the call ID by which pacemaker-attrd matches an update to a
    waiting `--wait=local` client is a per-node counter, so a peer's update with the same
    number answers the client early.

`cluster/attrd-workload` has reached its goal of 20 runs without failures, in a campaign
made under the earlier checks (`C-0003`).
`cluster/fencing` has reached its goal: its only failures, in `C-0005`, were problems of
the test bed. `cluster/faults` has more runs than its goal of 20, but fails on F-0003.
`cluster/attrd-wait-cluster` fails on F-0002 (`C-0002`, under the earlier checks).
`cluster/attrd-rejoin` fails on F-0003 (`C-0008`, `C-0009`).
Through `C-0009`, the faults `hang`, `fence-failure` and `agent-failure` have a campaign
without failures. `delay`, `partition`, `crash-reboot` and `daemon-crash` have none,
because every campaign that used them (`C-0004`, `C-0006`, and for `crash-reboot` also
`C-0008`) failed on F-0003.

## What is not covered

Anything outside the modeled subset; the parts of Pacemaker the model does not follow (the
cluster stack, I/O, timing, concurrency between daemons unless modeled explicitly); the
XML parsing of the oracle's input and output, which belongs to the test harness; and the
correctness of the C compiler and of the libraries Pacemaker links with.
