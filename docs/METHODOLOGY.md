# Methodology

## Three artifacts

1. **Specification** (`PcmkVerif.Spec`): what Pacemaker should do, stated declaratively
   from its documentation (*Pacemaker Explained*, *Pacemaker Administration* and the man pages of
   the tools). It is small and meant to be readable. It is the project's reading of the
   documentation, and its changes are approved by the maintainer as "Who checks what" below describes, not by
   Pacemaker's developers; `spec.lock` records every statement so that a change cannot pass
   unnoticed.
2. **Model** (`PcmkVerif.Model`): an executable Lean program that follows the C code of
   Pacemaker 2.1.11 function by function, with a reference to the upstream function in each
   docstring.
3. **Proofs** (`PcmkVerif.Proofs`): theorems that the model satisfies the specification.

Two more kinds of statement help to judge these, and support no proved claim: what the C code does
("Design properties" below) and what we expect beyond the documentation ("Expected properties").

For the daemons, which react to messages, timers, client commands and faults on several
nodes, the model is to be a transition system: a global state made of every node's local
state, the messages in flight and the membership, and one step per event. The
specification states properties of the reachable states and of the runs. The attribute
manager has such a model (`PcmkVerif.Model.Attrd`); this section and the next ones say how
it is claimed and checked.

Keeping the specification apart from the model is deliberate: a model copied from the C
code reproduces the code's bugs, and a proof that "the model does what the model does"
says nothing. The specification is a reading made independently of the C code, from the
documentation; where the two cannot be reconciled, the difference is a finding: a suspected
bug of Pacemaker, of its documentation, or of that reading.

## What is proved

For each theorem in `PcmkVerif.Proofs`: the model satisfies the stated property, for every
input. Trusted base:

- the Lean 4 kernel of the toolchain named in `lean-toolchain` (`scripts/run_leanchecker.sh`
  re-checks the compiled declarations with `leanchecker`);
- the axioms `propext`, `Classical.choice` and `Quot.sound` (checked by
  `scripts/lean/CheckEnv.lean`; `sorry`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `partial` outside the command line and custom axioms are rejected);
- the statements themselves: a theorem is only as meaningful as its statement. That the
  statements of `Spec` say what Pacemaker's documentation means is not checked
  mechanically; it rests on the review described in "Who checks what".

## What is explored

An exploration enumerates every state of a model reachable within stated bounds (for
example 2 nodes, 10 steps, 2 client requests and one partition, as in `C-0053` below) and
checks stated properties of each state or, for bounded properties of runs, of each run. A
complete exploration supports the claim: the model satisfies the property in every state
(or run) reachable within those bounds. It says nothing beyond them. Only complete
enumerations count; random walks find bugs but support no claim.

The explorer is a `Model`-layer program under the same rules (total, computable, no
forbidden constructs), but its verdict comes from running compiled code, not from the
kernel. That in a complete exploration without violations every state and step within the depth
satisfies the properties is proved of the explorer's definitions
(`PcmkVerif.Proofs.Explore.explore_sound`). The trusted base of an explored
claim still adds that the compiled code follows them: the Lean compiler and runtime, the C compiler
that builds them, the code that reads the bounds and writes the result
(`PcmkVerif.Cli`), and the record of the run (bounds, `complete`, number of states), which the
inventory (`scripts/inventory/`) checks for shape only. A property that matters is proved where
possible.

An exploration checks Boolean properties of states and steps. For the copies of the CIB,
`PcmkVerif.Proofs.Cib` proves that each check of `PcmkVerif.Model.Cib.Properties`, where it
succeeds, establishes the statement of `PcmkVerif.Spec.Cib` it stands for (under "CIB
versions" below), and the model's abstractions are stated in the module documentation of
`PcmkVerif.Model.Cib.Cluster`; among them, which node of a part wins the election of the DC
is a free choice, and a node may process a delivered message any number of steps later. For the attribute manager,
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
`PcmkVerif.Model.Attrd` states them. "Approximations of the models" below lists those of both
models by whether they add runs or leave some out.

Which method a property gets depends on its kind:

- **Safety** (nothing bad happens, for example a resource is not started elsewhere before
  its node is known to be fenced): to be proved as an inductive invariant over every event
  of the fault model where possible, and explored within bounds to find counterexamples
  early. So far no invariant of a daemon's model is proved: the safety properties of the
  attribute manager and of the copies of the CIB are only explored within bounds.
- **Liveness** (something good eventually happens, for example a single DC after the
  faults stop): it needs fairness and eventual stability, which are not modeled; it is only
  to be explored in a bounded form, "within k steps after the last fault". So far no
  liveness property is explored.

## What is tested

The differential tests feed the same input to Pacemaker 2.1.11 (the oracle: small C
harnesses linked with Pacemaker's libraries) and to `pcmk-model`, normalize both outputs and
compare them. So far there are five differential tests: of score arithmetic, through
`oracle/harness/scores.c`, with generated inputs, upstream's unit-test inputs among them;
of dates, times and durations, through `oracle/harness/dates.c`, with inputs of the same kinds
(the node's distance from UTC is one of them);
of rules, their conditions and the blocks of options that have them, through `oracle/harness/rules.c`, likewise;
of where the scheduler places a single resource, through `oracle/harness/placement.c`, with generated CIBs;
and of the CIB, through `oracle/harness/cib.c`, with generated inputs: its version checks, and what
sequences of requests make of its content and version. Of the latter, the loop that applies the
requests of a transaction is the harness's own code, which follows the daemon's, as no library has
it; the order of the elements is not compared; and the model answers `unsupported` where the order
matters (`PcmkVerif.Cli.Cib` lists the cases).
Upstream's regression corpus (`cts/scheduler`) is not used yet. Inputs are
restricted to the modeled subset; the model answers `unsupported` outside it, and those
cases are skipped, not counted as agreement, and not given to the oracle. An input on which
the harness, run on that input alone, crashes, gives no answer or more than one, or writes
to standard error (for example a sanitizer's report) is counted as a disagreement; a run
that goes wrong when no input does on its own fails the differential test without a
campaign being recorded.

Agreement on the tested inputs is evidence that the model follows the implementation; it is
not a proof. Each disagreement is kept as a regression input and classified as a bug of the
model, a bug of Pacemaker, or an intended difference.

Distributed behaviour is tested by trace validation, for the attribute manager and, further
below, for the CIB managers and the controllers. The test bed (below) records the daemons' logs and
the faults it injects.
`testbed/reduce_attrd.py` turns a run into the observations the model can make (what each
node logged, in its order, with times, and the faults), and `pcmk-model validate` searches
for a run of the model with those observations. A trace is **accepted** when there is one.
A rejected trace is a bug of the model, of the reducer or of Pacemaker, or one of those that the
monitor is known to refuse (below).

- That an accepted trace is a behaviour of the model is proved up to the observations: the
  search gives a run as a witness, and a replay checks every step of it
  (`PcmkVerif.Proofs.Validate`). The trusted base adds the reducer (which log line means
  what, and from when to when a fault took effect), the model's reading of the observations
  (`PcmkVerif.Model.Attrd.Trace`), and compiled code, as for an exploration.
- A rejection means that the model has no run within the trace's bounds that the monitor accepts, if
  the search tries every kind of event that the monitor allows, though it leaves out those it takes to
  be refused (`Validator.guide`). That is proved (`PcmkVerif.Proofs.Validate.search_rejected`), of the
  definitions; the trusted base adds the same as for an accepted trace. That the search does try
  every such kind is proved for the attribute manager and the controllers (`guide_complete`, and with
  it `search_rejected`, in `PcmkVerif.Proofs.Attrd` and `PcmkVerif.Proofs.Controld`), and
  tested for all three models: for small traces,
  most of them made from runs of the models, which together have every kind of event that a trace can have, `checkGuide` compares the kinds the search tries with all those
  of the model within the trace's bounds, at every configuration the search can reach
  (`tests/lean/TraceCheck.lean`, `tests/lean/CibTraceCheck.lean`,
  `tests/lean/ControldTraceCheck.lean`). For a recorded run that is accepted,
  `pcmk-model validate --check-guide N` compares them at every `N`-th configuration of the run it
  found, not at the others the search can reach; for a rejected one it checks nothing.
  What is proved is about runs from every node down that the monitor accepts. The monitor refuses some
  traces that a run of Pacemaker may well leave (the module documentation of
  `PcmkVerif.Model.Attrd.Trace` lists those we know of). It also takes the observations of a step whole
  if it can, and else, of a step that a crash cut off, the most that match (`validatorWith`,
  `Config.consumeCut`); that taking fewer would never lead to acceptance is not proved.
- That the bounds taken from a trace (`Trace.bounds`) lose no run is proved for the attribute manager:
  after a rejection the model has no run that the monitor accepts within any bounds with the trace's
  nodes and attributes (`PcmkVerif.Proofs.Attrd.rejected_sound`). For the CIB it is tested only in that
  traces made from runs of the model are accepted, and for one bound it is not known (below).
- A search that reaches its limit of configurations is inconclusive. Such a run, and one the
  reducer does not take, has no verdict: a campaign lists it apart (`no_verdict`,
  `coverage/README.md`), and it is evidence neither for the model nor against it.
- The reducers read only log calls that `testbed/logcat.py` lists. The other log calls of the
  source files that hold the modeled code are listed with a reason why they are not read
  (`testbed/unread.py`, which names the few kinds left out), and a test checks against the
  upstream source that no call of these files is missing, and that every `.c` file that the models
  of the daemons cite is among them, but for four that the model of the controllers cites for one fact
  each (`CITED_ONCE` in `tests/scripts/test_logcat.py`). The reasons are our reading, which no check confirms. Some calls tell what
  the models have and no line that is read shows, so trace validation could be stricter there.
  Among them are, of the attribute manager, the end of a write delay, the values removed with a
  node, and how many confirmations a request still waits for and how many clients wait; of the
  CIB managers, the answers to a primary's request for digests that it ignores or finds equal, the start of a
  primary, a CIB being sent, the requests within a transaction, and the elements that a request
  named or did not find; and of the controllers, the inputs
  that wait in the queue of the state machine or are dropped at its end, the timers that it starts and
  stops, why the end of its start waits, that the DC halts a transition for a join, and a message for
  the DC that a node which is not the DC drops. The test bed does not have the CIB manager log
  most of its own yet.
- Acceptance is weaker the less a trace shows. Faults take effect within a span of time, up
  to about 8 seconds where corosync has to notice a loss, and the election's comparison of
  CPU times is free. An attribute manager that is killed, or whose node crashes, in the
  middle of a step logs only the first lines of it: when such a kill or crash follows within
  a second, the monitor lets the trace stop after any of the step's lines but the last (after
  the first, at least), and then takes no line of that node until the kill or crash, though
  the model's step still sends all it would have sent. Pacemaker handles the values of a message
  in the order of a hash table, so a step cut off among them may show any of them: one that it
  failed to handle just before the kill goes unnoticed, and so does an election that it failed
  to start then. In a trial at commit `398fc6d`, one
  run of each scenario of the trace campaigns `C-0033` to `C-0039` below (seed 200) was validated again, intact and with one observation removed
  (up to three of each kind) or altered (up to three of each of nine kinds), with a limit of
  200,000 configurations: at that commit, each of the 20 runs of those campaigns is accepted
  within 188,744. The four intact traces were accepted. Of 267 changed traces (200 removals,
  67 alterations), 154 were rejected, 90 reached the limit without a verdict, and 23, all
  removals, were accepted. The 23 had lost only an observation nothing else in the trace
  depends on: a query; a merge when the running attribute managers were in at most one
  part; one of several identical lines of an election logged within a few milliseconds of
  each other; one of two events that each stop the same attribute manager (its shutdown and
  its node's power-off); or a waiting client giving up, when its attribute manager stopped
  soon after through F-0002 and dropped the client anyway. The trial is not a campaign: it
  judges the validator, not Pacemaker.
- Since commit `deed42f`, a trace also has the messages each attribute manager queued for
  its process group and those it received, with their kind (the test bed traces
  `lib/cluster/cpg.c`). The runs of the trace campaigns before `C-0070` were made without
  these lines, and the reducer now finds them unsupported: their results hold at their
  commits. A trial like the one above, with the reducer and model of commit `80323e7` (and
  the log catalog of `fe2669f`) and with those of `deed42f`, on runs of `attrd-basic`,
  `attrd-wait-local` and `attrd-faults` made with these lines (seed 200, limit 200,000),
  gave the same verdict at both commits to the 3 intact traces and to each of the 99 changes
  of the earlier kinds that were made the same way at both. Of the 90 changes of the earlier
  kinds to the run with faults at each commit, 52 reached the limit; 26 of them were made
  the same way at both and stayed without a verdict: the messages do not shorten the search
  (the intact trace of that run needed 176,634 configurations before and 197,615 after). Of
  45 traces with a `sent` or `delivered` observation removed or altered, 42 were rejected
  and 3 reached the limit.
- Since commit `291c437`, the search tries first the orderings of messages that every node they
  reach shows arriving next (`Validator.rank`): when the trace refuted a wrong ordering only at the
  delivery, often hundreds of observations later, the search could not get back within its limit.
  The rank changes only the order of the search: an acceptance is still replayed, and a rejection
  still means that the search saw every configuration it can reach. The trial above was repeated
  with it (the code of `291c437` before changes in its review that keep what it does) on the same
  traces of the runs of `attrd-basic` and `attrd-faults`, and on 10 of `attrd-wait-local` (the host
  that ran it had too little memory for the others), with the limit of 200,000: each of the 182
  traces got the verdict it got at `deed42f`. The intact trace of the run with faults was accepted
  within 5,275 configurations instead of 197,615, but the 55 of its changes that reached the limit
  at `deed42f` (52 of the earlier kinds, 3 to its messages) still did: the rank did not settle them.
- `testbed/perturb.py` makes such a trial repeatable, for each of the validators, with a smaller limit: four times
  the configurations that the intact trace took, and at least 20,000. An altered value is one that a client of the
  trace set for the same attribute, so that the change is not refuted by a value that nobody set. At commit
  `d569ca0`, on the first run of each scenario of the campaigns `C-0109` to `C-0115` below
  (of `attrd-faults`, that of seed 505), with up to three places for each change and kind:
  - on `attrd-basic`, `attrd-wait-local`, `attrd-election-sync` and `attrd-wait-cluster-merge`, 292
    changed traces: 276 were rejected, 2 reached the limit, and 14 were accepted; all of the
    106 alterations among them were rejected;
  - on `attrd-wait-cluster` and `attrd-faults`, whose runs have nodes that hang and restart, 208 changed
    traces: 23 were rejected, 173 reached the limit, and 12 were accepted.

  The 26 accepted ones had lost a query (10), a merge (12), a client giving up at an attribute manager
  that restarted within about 2 seconds (3), or the second of two crashes of one node with no start of its manager
  between them (1): nothing else in the trace depends on these. So where nodes restart, a changed trace
  mostly ends without a verdict, not with a rejection, and a run without a verdict has to be triaged
  by hand. At commit `be8ba99` the same 500 changes got the same verdicts. The line of a node that
  checks its election because a voter left (`lostVoter`), new since then, was dropped in 6 places:
  3 were rejected (`attrd-wait-cluster-merge`) and 3 reached the limit (`attrd-faults`).
  At commit `0a3e8fb` these 506 changes got the same verdicts again. Another peer in `set`, `same`
  or `kept`, or another state of the election in `sent`, compared since then, was put in 57 places:
  all 36 on the four runs named first above were rejected, and of the 21 on `attrd-wait-cluster`
  and `attrd-faults`, 1 was rejected and 20 reached the limit.
- `testbed/mutate.py` asks the same of a wrong model: would its error have been noticed? It puts one
  error at a time into the model, chosen by hand as misreadings of a C function or of what corosync
  does (`trace/mutants/attrd.json`), and validates saved runs again, with four times the
  configurations that the unchanged model took, and at least 20,000, as the limit. Only a rejection
  counts as noticed. At commit `3c4dbf7`, on the six runs of the trial with changed traces, of 17
  errors 12 were rejected with at least one run, 1 (`kept-value-applied`) reached the limit with one
  run and was accepted with the others, and 4 were accepted with all six. Those five were tried on
  more saved runs, or with the limit of 200,000, and none was rejected:
  - `values-removed-before-gone` (an error that the model had until `79001b3`) makes a difference
    only when a node wins an election because a peer that it waited for left;
    `remove-voter-no-check` also when votes of others are still missing then, which the node logs.
    They were accepted with 31 more runs too. In 24 of 45 saved runs a node logs that it checks its
    election because a peer left, but each time before it had recorded any vote, so that the check
    did nothing; the model did not observe that line then. Now it does (`lostVoter`), and
    `remove-voter-no-check` leaves out the line as well: of the 45 runs, 15 of those 24 reject it,
    the other 9 reach the limit, and the 21 without the line accept it. Whether the
    check is made when a peer leaves still does not show in these runs: a model that logs the line
    and does not check (`remove-voter-logs-only`) is accepted with all 45.
  - `delay-does-not-postpone` was accepted with the same 31 runs. A write to the CIB is not
    observed, so it can show only where a value with a write delay changes on a node that knows no
    writer; no run of the campaigns below took the transition that belongs to this (`dampen`).
  - `split-loses-nothing` was accepted with 30 of them. The other one, a run of `attrd-wait-cluster`
    (seed 506) in which the unchanged model explains the trace with a message lost at a partition,
    reached the limit, also at 200,000.
  - `kept-value-applied` stayed without a verdict on the run of `attrd-faults` at 200,000, and
    reached the limit on another run of `attrd-wait-cluster` (seed 509) as well.
  So with the model of that commit these runs would not have shown five of the errors. The
  share says nothing about errors that nobody thought of. A rejection may also have come from
  the search, which leaves out what cannot help in the unchanged model. Like the trial above,
  this is no campaign.
  At commit `be8ba99`, on the same six runs, `remove-voter-no-check` is rejected with one, reaches
  the limit with one and is accepted with four; the other 16 got the result that they had, and
  `remove-voter-logs-only`, added since then, is accepted with all six.
  At commit `0a3e8fb` these 18 errors got the same results. A nineteenth, `learned-writer-is-a-loss`,
  written to try the state of the election in the messages, is rejected with four of the six runs,
  reaches the limit with one and is accepted with one (`attrd-wait-local`).
- What the accepted runs exercised of the model is counted, in the campaigns that have
  `result.transitions`: how often their witnesses took each kind of transition
  (`coverage/README.md`). A kind that no run took is not tested by them, whatever number of runs was
  accepted; a kind that was taken was used to explain a trace, which another witness might
  explain without it. `scripts/inventory report` lists the kinds that were never taken.
- The properties that explorations check are also judged on the witness of each accepted run, in
  every state and step (`Validator.judge`; in campaigns, `result.properties`). A violation there is
  a candidate to be read, not a verdict on Pacemaker: the witness is one run of the model that
  explains the trace, and Pacemaker may have taken another. That there is none is no evidence
  either that the run kept the property, for the same reason, and because a property is judged only
  where it applies. For the CIB managers, a state in which a node's controller is still to start or a
  DC has still to take an answer to its offer is not judged as settled. An acceptance does not
  depend on any of this.
- Like a differential test, it is evidence about the runs that were made, not proof.

The CIB managers have a validator too (`PcmkVerif.Model.Cib.Trace`, `pcmk-model validate
--model cib`), fed by `testbed/reduce_cib.py` (the claims are under "CIB versions" below). A
trace of them lists every update the daemons made as a request of the model (a daemon's request
or transaction of the elements it set or removed, with numbers standing for their contents,
and, where some nodes lack an element that it changes, the element it needs), and the
observations are each node's sending and processing of every update with the version its CIB
reached or that it failed, what became of every copy of a CIB that replaced a node's, the DC
taking over, each node's answer to an offer of the DC's join, the DC's acceptance of it and its
finalization with the CIB of a node, every write to disk that changes the version there (its
place among the node's other observations is only known up to the version it wrote), a CIB
manager that is no longer the primary, a DC that starts over as its CIB manager refused the
copy it had asked for, and the faults. When a node processes an update or takes a copy, it also
logs what changed in its CIB, and those changes must take the content that the CIB has in the
model before the step to the one after it. The update itself is read from the lines that the
nodes logged of it too, as none shows what the client asked for. So this tests what the nodes
held before, and that they agree, **not** that Pacemaker did what it was asked: a wrong change
that every node that processed the update made alike, or its only one, is not seen, whether
Pacemaker or the reducer is wrong. Nor are the order of elements, the attributes of the element
`cib` that record versions and the last change, a change that sets what the CIB in the model
has already, and a copy whose end the node did not log. A DC may start an election again (a
full join anew) up to as many times as the trace shows DCs taking over, which loses no run:
each needs a DC elected since, and every election shows. A DC may offer a join again up to as
many times as the trace shows it accepting offers, a bound not shown to lose no run. When a DC
finalizes a join, its CIB manager may act on the request to sync later than that, after more
updates, as upstream (the request reaches it over IPC): take the copy of its own CIB, or
forward the request to the node with the best one. Only trace validation allows this; the
explorations let it act at once and do not cover a late one. In the same way, only trace
validation has a node answer the offer of a join in a step before the DC accepts the answer:
the DC compares the version that the node had when it answered, which an update in between
makes older (`designOfferVersion`). In the explorations a node answers as the DC accepts, so
they do not cover such an older offer. And only trace validation lets the CIB manager of a
controller that loses an election cease to be the primary before another node takes over, as
upstream (`designStepDown`); the explorations do not cover a DC that has stepped down while its
part still elects. A trace that ends with a copy still to come is accepted only if it ends
within 15 seconds of the last finalization that asked for that node's CIB, which also excuses
an earlier copy of that node that never came. The search tries first the orderings, copies and
offers that fit what the trace shows next and puts off what the trace shows comes too early or
does not fit (a split, a merge, a start of a node, an election; a request that, by the trace, a
node made only after it sent its CIB to all, while that copy is not sent yet) (`Config.rank`,
`Config.turn`), which changes only the order of the search. The model makes some traces of
correct runs rejected: it takes a node's offer with the version at the log line of the answer,
a little after the node read it (the run is unsupported instead when the DC logs the version it
got); a copy that takes longer than those 15 seconds at the end of a trace is taken for one
that never comes; a node that crashes between the log line of a write to disk and the write
taking effect starts from an older disk than the trace's; an update whose element only some
nodes have is taken to change it on every node, if it is in a transaction or its XPath has a
form that `testbed/reduce_cib.py` does not read; a DC that logs a failed sync after it gave up
the join, for the second of two syncs from one node of which the first came, or for a sync from
one node when it has asked another since, has no such step in the model; and the model has
neither two acceptances of one node after one offer nor requests the DC refuses (see
`PcmkVerif.Model.Cib.Trace`). The same holds as above: an accepted trace is a run of the model,
replayed (`PcmkVerif.Proofs.Cib.checkWitness_accepts`), and the trusted base adds the reducer,
which chooses the keys and values the requests set. A commit of a transaction that counts the
version for changes of the order of elements alone makes a trace rejected, as the model leaves
them out (`applyTransaction`), except in the first transaction after a node refused a
replacement, which may count the version for moves that no request made (`movedTransactions`,
`findings/F-0014.md`). Only trace validation allows that; the explorations do not cover it. The
validation is also weaker in four more respects. A trace that lacks the end of a primary is
accepted all the same, and one that lacks the failure of a sync whose copy was refused is
accepted as if the DC had started an election again. The model lets a node answer an offer that
no DC made, and a DC accept an answer to an earlier round of its join; only the reducer, which
matches answers and acceptances by the number of the join, keeps them apart. And the log does
not say which of several answers of a node in one second the DC accepted: the reducer takes the
latest one, and refuses the run when the DC logs another version for that offer, which it does
for the best offers only. The trace does not show when the controller of a node that starts
begins to run, later than its CIB manager, and upstream's DC offers no join to the node until
then. So the model accepts a trace in which DCs finalize joins without an offer of a node that
has started, any number of times until a DC accepts one of it or it becomes the DC, also when
its controller already ran (`State.starting`; again, the explorations do not cover a controller
that starts later). And an update that failed on every node that processed it, as an element
was missing, does not show which element, so the model accepts the trace also when the update
should not have failed.

The controllers have a validator as well (`PcmkVerif.Model.Controld.Trace`, `pcmk-model validate
--model controld`), fed by `testbed/reduce_controld.py`. Its first campaigns showed an error of the
reducer; what is claimed rests on later ones (see "The DC of a cluster"). Its
observations are what each controller logs as it counts votes, changes its state and takes part in a
join, on either side, with the messages that it sends and gets, and the faults. The model takes the
loose runs (`Cluster.loose`), whose steps are finer than those of the explorations, and which no
budget limits: what a trace does not show is only the ordering of a message, the start of the
state machine, a controller that joins or leaves the process group, and a change of the membership
that corosync did not tell a node as another came after it (`Move.maySilent`). What the model does not
compute it takes from the trace (`Given`): the processor times, the versions of the CIBs, the order in
which a controller goes through the nodes, and the nodes that a transition is having fenced or that were
fenced. So a wrong value there is not seen but by what follows from it, nor is one that is missing: the
model goes on with the one before or, for the version in an answer to an offer, with 0.0.0. No line
says which version of the CIB a controller read for its answer, so the trace names every version that the
node's CIB had between the offer and the answer, and the model may take any of them (`Note.givens`). The DC logs the version of an offer that is
better than those before, and that of the best as it finalizes the join; those lines are observations,
which the model has to give. Nor is anything that is still to happen ever required,
at the end of a trace or within it: an answer of the CIB manager, a change of the membership or a timer
that never comes does not have a trace rejected. When a node crashes or its controller is killed, or the
trace ends, within two seconds (`cutWindow`) of the controller's last line, its last step may have logged
only its first lines. That the search loses no run
that the monitor accepts is proved (`PcmkVerif.Proofs.Controld.search_rejected`).

## What is checked

The multi-node test bed (`testbed/`, described in `testbed/README.md`) runs Pacemaker
2.1.11 itself and judges the runs by checks made from outside. A **checked** claim says
that Pacemaker passed those checks in the recorded runs; no model is involved.

- **The cluster.** Three Pacemaker 2.1.11 nodes (one or two in some scenarios), built with
  AddressSanitizer and UBSan, run inside one container of the oracle image. Each node is a set of namespaces with its own
  corosync and its own disk, and a cgroup.
- **A run.** Every node issues client commands concurrently while the faults of the fault
  model are injected. Every fault is then healed and the cluster is left to settle.
- **The trace.** The commands with their exit codes and times, the faults, the fencing
  requests, the resource agent's starts and stops, and the daemons' logs are kept as a trace
  of the run.

A run is judged by these checks:

- no sanitizer report (of UBSan only in campaigns after `C-0140`, and without the reports that
  `testbed/sanitizer/ubsan.supp` leaves out; see "The cluster on the test bed" below);
- no unexpected daemon exit;
- no log line that means an internal error;
- after the cluster settles, one DC and equal CIBs and attribute values on every node;
- no CIB manager applies a replacement of the CIB that another rejects because its own is
  newer (`cib-replace-split`);
- a `cibadmin --create` that failed leaves nothing behind, judged only where the scenario
  makes the same query before and after it (`cib-failed-create`);
- a node that `crm_node --remove` removed with success is gone from the CIB and unknown to the
  controllers until it is booted again, judged only where the scenario asks (`removed-gone`);
- no node goes without a DC for 150 s in which no fault begins or is healed, by its answers to `crmadmin -D`, judged
  only where the scenario asks (`dc-missing`);
- a node that has been off for 60 s is no member of the cluster in the CIB, judged only where the scenario asks
  (`lost-noticed`);
- an `attrd_updater --wait=local` client is answered only while its node applies an update
  of its own (`wait-local`);
- an `attrd_updater --wait=cluster` client is answered successfully only after every peer
  of its node's attribute manager has applied the value, judged where those peers did not
  change, the manager did not restart and no wait for confirmations timed out during the
  request (`wait-cluster-stable`);
- no primitive active on two nodes at once.

The last check rests on the test bed's fencing, which really powers the fenced node off.
Self-tests are meant to show that the checks detect a fence agent that lies and a
sanitizer report. They passed when the test bed was built, that of the sanitizer report, which
then tried AddressSanitizer alone, again on 2026-12-27 with a report of each sanitizer. They are
not recorded as campaigns.

A run that passes shows that, in that run, these checks found nothing. That is evidence
about those schedules of commands and faults, not about others. It also says nothing about
what a command's success guarantees: that needs a model.

The trusted base of these runs consists of:

- the isolation the kernel's namespaces and cgroups give the nodes;
- the driver, the test agents and the checks;
- the parsing of the logs;
- in runs that stop a daemon at a point of its code, the host's helper
  (`testbed/host-probe.sh`) and bpftrace with the kernel's uprobes, which run as root on the
  host. The probe stops one process and changes nothing in it; the stop is recorded as a
  `delay` (`testbed/README.md`, "Stops at a point of code").

Two choices make the test bed differ from a usual deployment:

- **corosync's transport.** corosync uses UDP unicast (`udpu`) instead of knet, which
  needs privileges a rootless container lacks. The membership protocol is the same.
- **The clock.** All nodes share one clock.

## Who checks what

The project is developed with AI coding agents. Agents write the specification, the model,
the proofs, the test bed, the tools and the findings. Before a change is committed, the
mechanical checks (`scripts/check_all.sh`) run, and a person or an agent that did not write
it is to review it (`docs/REVIEWING.md`; no check enforces the review).

The maintainer directs the work and approves changes of `Spec` and the publication of
findings, after the agents explain them. The maintainer is not a Pacemaker developer, so an
approval means only that an explanation seemed sound; it is not an authoritative statement
of what Pacemaker is meant to do.

So, of a claim:

- what the Lean kernel, the explorer, the differential tests, the trace validator and the
  test bed's checks establish is mechanical, within their trusted bases;
- whether a statement of `Spec` says what the documentation means, and whether a finding
  is a bug of Pacemaker rather than a difference from our reading, rest on the agents'
  work and that review;
- Pacemaker's developers have reviewed none of it. No finding has been reported to them
  yet; a finding's `report` records it once one is.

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

## Approximations of the models

The models of the daemons differ from the C code on purpose in many places. What a difference
does to a claim depends on its direction:

| The model has | An exploration | Trace validation |
|---|---|---|
| **more** runs than Pacemaker | this approximation by itself hides no violation; a counterexample may be a run that Pacemaker does not have | a trace that Pacemaker should not give may be accepted |
| **fewer** runs than Pacemaker | a violation may be missed: "no violation" says nothing of the missing runs | a trace of a correct run may be rejected, or end without a verdict |

Each row below is about one approximation taken alone. As the models also leave runs out, "no
violation" is a statement about the model within its bounds, never about all runs of Pacemaker.

The tables list the approximations by direction: `more`, `fewer`, or `-` where the approximation
does not apply. The directions are our reading of the code and the model. They are not proved, no
check compares them with either, and the list has what we know of. The bounds of an exploration
(numbers of nodes, steps, requests and faults) also leave runs out; they are stated with each
claim and not repeated here. What a reducer refuses gives no verdict, so an operation that only
the reducer keeps away from the model is `-` for trace validation. The module documentation named
in the last column says more. A new model, or a new part of one, adds its rows here.

Of more than one model:

| Approximation | Exploration | Trace validation | Where |
|---|---|---|---|
| Delivered messages and timers may wait any time, without regard to the configured timeouts and intervals (two exceptions: the election's timeout, listed below, and in trace validation the order of the logged times, `Positions.inOrder`) | more | more | `Attrd.Cluster`, `Cib.Cluster` |
| A node (or attribute manager) that starts may join any part of the membership, or none, whatever separated the parts | more | attribute manager: - (its peers' lines show whom it joined); CIB managers and controllers: more (the trace shows that the node started, not which part it joined) | `Attrd.Cluster`, `Cib.Cluster`, `Controld.Cluster` |
| The initial state is one settled cluster with node 0 the writer or the DC (trace validation starts with every node down) | fewer | - | `initial`, `initialDown` |
| Each client request that sets a value (not one that deletes) sets one that no other sets | fewer | - (the values are those of the trace) | `Bounds.values` |
| The handling of a delivery is one step: nothing else happens on that node meanwhile, and a crash comes before or after it (for the attribute manager and the controllers, the monitor lets a crash or the end of the trace cut a step off) | fewer | fewer | `Attrd.Trace`, `Cib.Trace`, `Controld.Trace` |

Of the attribute manager (`PcmkVerif.Model.Attrd`):

| Approximation | Exploration | Trace validation | Where |
|---|---|---|---|
| Which of two candidates wins a comparison in the election is a free choice, made anew each time (upstream compares the CPU time used) | more | more | `Attrd.Node` (`Ctx`) |
| A write delay, where its end starts an election, may end at any time | more | more | `Attrd.Cluster` |
| An attribute manager that ran into undefined behaviour (`findings/F-0002.md`) may stay in the group for any time before it exits | more | - (its peers' lines show when it left) | `Attrd.Cluster` |
| Such a step sends nothing, though upstream may have sent what came before the undefined behaviour | fewer | fewer | `Attrd.Trace` |
| An election times out only once the running nodes have nothing left to process or to send and no node is starting or has failed | fewer | fewer | `Attrd.Cluster` |
| A client that waited closes its connection in the step that answers it | fewer | fewer | `Attrd.Trace` |
| A node does not hang while its attribute manager starts or has failed | fewer | fewer | `Attrd.Cluster` |
| No writes to the CIB, so none that fails and is retried; no detection of election storms | fewer | fewer, where they lead to a line that is read | `Attrd.Node` |
| A manager that shuts down does not stop processing updates before it leaves | fewer | fewer | `Attrd.Trace` |
| Requests other than update, update-both and update-delay (removing a peer, clearing failures, refresh), regular expressions, and several operations in one request are left out | fewer | - (the reducer refuses them) | `Attrd.Types`, `Attrd.Node` |
| Value expansion (`++`), private attributes, utilization sets and Pacemaker Remote nodes are left out | fewer | fewer (the reducer does not look for them, but refuses a line that names a node the run does not have; the test bed's workloads do not use them) | `Attrd.Types` |

Of the copies of the CIB (`PcmkVerif.Model.Cib`). The first group is where the bounds of
trace validation allow what explorations leave out:

| Approximation | Exploration | Trace validation | Where |
|---|---|---|---|
| A node answers the offer of a join in the step in which the DC accepts the answer, so with the version it has then (`Bounds.answers` takes the two apart) | fewer | more: a node may also answer an offer that no DC made, or that is of an earlier round | `Cib.Cluster`, `Cib.Trace` |
| The DC's CIB manager acts on the request to sync in the step that finalizes the join (`Bounds.lateSyncs` allows it later) | fewer | - | `Cib.Cluster` |
| In a part that has a DC, no election starts but at a merge or when a sync fails (`Bounds.reelections` lets the DC start one at any time) | fewer | more | `Cib.Cluster` |
| A DC does not offer a join again on its own (`Bounds.reoffers` allows it at any time, up to a number that is not shown to be enough) | fewer | more, and fewer where the number is too low | `Cib.Cluster` |
| The controller of a node that starts runs as soon as its CIB manager (with `Bounds.reoffers`, it may start later, and DCs finalize without the node until then) | fewer | more, and fewer (see the offer after a start, below) | `State.starting`, `Cib.Trace` |
| A primary whose controller takes over as DC again still compares the answers to a request for digests that it made before, which Pacemaker ignores once its CIB manager has processed that it is the primary; in trace validation it may do either from the step on in which the controller logs the takeover, but not for an answer or a request that comes between the two (`Bounds.takeoverMarks`) | more, and fewer | more, and fewer | `Cib.Cluster` |
| The CIB manager of a DC that lost an election stays the primary until another node takes over (`Bounds.earlyDemotes`) | fewer | - | `Cib.Cluster` |
| A transaction after a refused replacement counts no moves that no request made, `findings/F-0014.md` (`Bounds.moves` allows them, without knowing whether the order of the elements gives any) | fewer | more | `movedTransactions` |
| Nor does a client's replacement of the whole CIB after a refused one, which in Pacemaker may raise `epoch` in the same way | fewer | - (the reducer refuses a client's replacement) | `applyClientReplace` |

| Approximation | Exploration | Trace validation | Where |
|---|---|---|---|
| Any node of a part without a DC, or after a merge, may win the election | more | - (the trace shows the DC) | `Cib.Cluster` |
| The controllers learn of a change of membership, and all nodes of a part of a new DC, in the step in which it happens, so no DC goes on with a join of the old membership | fewer | fewer | `State.unjoin`, `State.afterLoss` |
| An offer after a start goes to the node alone, or to it and the DC, where upstream often does both in turn | fewer | fewer: an offer made later (`reoffer`) always goes to the DC too, so a run in which the DC offers to a late node alone is rejected | `Cib.Cluster`, `Cib.Trace` |
| The DC accepts one answer of a node for each offer; upstream it accepts every answer to the current round that is in flight | fewer | fewer | `Cib.Cluster`, `Cib.Trace` |
| A DC that carries on after a merge offers a join to all nodes that appeared in one step and in the same way, where upstream learns of each separately | fewer | fewer | `State.carriesOn` |
| The answer to a DC's request to sync is matched by its sender, where upstream matches the call | more, and fewer | more, and fewer | `afterSync` |
| A hang is a partition that leaves the node alone: its controller learns of the change in that step, not when it resumes | fewer | fewer | `Cib.Cluster`, `testbed/reduce_cib.py` |
| No node or DC stops in an orderly way while the others run | fewer | - (the reducer refuses a CIB manager that leaves its group while its node runs, other than by a change of corosync's membership) | `Cib.Cluster` |
| The only updates are those of clients that set one element, creating it if it is missing, or replace the CIB: no removal, no update of several elements, no transaction, and none of the updates that the daemons make, such as the DC's of the nodes' states after a join (`Bounds.daemon`) | fewer | - (the trace lists its updates) | `Cib.Cluster` |
| Of the failures of a sync, only a copy refused as older and a best offer from a node that has left start the join again; the DC refuses no offer | fewer | fewer | `Cib.Cluster`, `Cib.Trace` |
| The order of the elements is left out: a transaction or replacement that only moves elements counts no version | fewer | fewer | `Cib.Types`, `applyTransaction` |
| Copies that differ only in the order of the elements, or of the attributes of one, are equal in the model, so the primary sends no copy after comparing digests, which Pacemaker does. In trace validation it may send one, where the trace shows that it found the digests to differ, and nothing checks that the orders do, so a difference of contents that the model has lost passes too (`Bounds.reorders`) | fewer | more | `Cib.Types`, `sameDigest`, `Cib.Cluster` |
| A write to disk is one step and never fails, where upstream a child process writes the CIB as it was when it started | fewer | fewer (the reducer refuses a write that failed) | `Cib.Node` |
| A client's `--replace` is the CIB of the node it asks, with one element changed | fewer | - (the reducer refuses it) | `replacement` |
| A client's request and a transaction never fail (but for an older replacement and, in trace validation, a missing element, `needs`): no refusal by the schema or the ACLs, no `cib_create` of an element that exists (`findings/F-0017.md`), no transaction that a request in it makes fail, or that aborts the CIB manager (`findings/F-0015.md`) | fewer | - (the reducer refuses them) | `Cib.Node` |
| Replacing a section or by XPath, `cib_erase`, `cib_upgrade`, `cib_bump`, applying a patchset, and the legacy mode are left out | fewer | - (the reducer refuses them, or the test bed does not use them) | `Cib.Types` |
| A CIB manager or controller does not crash alone | fewer | - (the reducer refuses it) | `Cib.Cluster` |
| Digests are always intact, and versions do not overflow (`findings/F-0011.md`) | fewer | fewer | `Cib.Node` |

Of the controllers (`PcmkVerif.Model.Controld`). Trace validation takes the loose runs of the model
(`Cluster.loose`), which have more steps than those that are explored. The first group is of one
controller, the second of the cluster, the third of the transitions and the resource that an exploration
has with `Bounds.resource`, and no loose run:

| Approximation | Exploration | Trace validation | Where |
|---|---|---|---|
| A timer with a period of 0, which upstream never starts, runs too | more | - (the trace shows the timers) | `Controld.Node` (`timer`) |
| Whether the last loss of an election is recent is a free choice at each step | more | - (a line tells it where it matters) | `Election` (`Reading`) |
| One event and all that follows from it in the state machine is one step; changes of the membership and answers of the CIB manager that are ready at the same time come after it, where upstream several can come before the state machine runs | fewer | - (the state machine runs in a step of its own, `resume`), but each run of it is one step: fewer | `Controld.Node` (`step`) |
| A controller that finalizes without a transition graph, which upstream reads through a null pointer, is gone | fewer | fewer | `Controld.Node` (`doFinalize`) |
| No shutdown, no Pacemaker Remote nodes, and no nodes that are being fenced unless `Bounds.fencing` is set | fewer | fewer, but for the nodes that the DC is having fenced and those that were, which the trace gives (`downs`, `fenced`) | `Controld.Node` |
| A node that gets an offer from a DC with an incompatible feature set goes on with the join, where upstream it exits | more, but for the exit | more, but for the exit | `Controld.Node` |
| A node of the process group that was lost for a minute does not count as a member again | fewer | fewer | `Controld.Node` (`groupChanged`) |
| Without `Bounds.resource`, the scheduler and the transitions are left out, but for whether one is running: it may end at any time, and the scheduler may be asked to run again while none does (`Budget.transitions`). What else has the state machine run, so that what waits in its queue goes on (the scheduler, the executor, the options of the cluster), is left out | more, and fewer | more: a transition may end, the scheduler may be asked again and the state machine may be woken whenever the trace has lines for it (`wake`); and fewer: as the scheduler answers or is asked to run again the state machine runs at once (`atOnce`), where upstream something else may come before it | `Controld.Node` (`graphStarts`, `graphEnds`, `recalculate`) |
| No failure of the CIB manager but of a synchronization and of the record of a node that joined, none of the executor, and no change of the CIB by a client that calls for an election | fewer | fewer, without the failure of the record too, but for a client's change, which the trace shows (`edited`) | `Controld.Node` |
| Election storms are not detected, which upstream only logs | - | - | `Election` |

| Approximation | Exploration | Trace validation | Where |
|---|---|---|---|
| A timer runs out only when nothing else is left to do in the part of the node, but for as many as `Budget.earlyTimers` allows; then any timer that is set may, whatever its length and that of the others | more, and fewer | more: a timer that is set may run out at any time; the trace shows only that it did | `Controld.Cluster` (`kinds`) |
| The processor times are numbers in every order at the start, 0 after a restart, and grow only by `Budget.cpuTicks`, whatever a controller does | fewer | - (the trace gives them) | `Controld.Cluster` (`cpuOrders`) |
| A step and the ordering of its first message are one step, and a controller waits until all that it sent is ordered: no fault, early timer or step of the CIB comes in between, and a controller that dies alone still sends the rest | fewer | - (messages are ordered later, `order`), but a controller that dies alone may still send the rest: more | `Controld.Cluster` (`Cluster.apply`, `Member.work`) |
| With `Bounds.jointViews`, a change of the membership comes to a controller right after that of the process group, where upstream they come from two connections in any order | fewer | - (they come in any order) | `Controld.Cluster` (`Cluster.newRing`) |
| Of the CIB there are only its version and the DC that it names. What a DC writes of itself reaches all copies of its part at once, never fails, and counts no version | fewer | - for the version (the trace gives it); as in the exploration for the DC that it names, which only the judged properties read | `Controld.Cluster` (`Cluster.apply`) |
| A synchronization copies the CIB as it is when the DC learns that it ended, and fails by itself only if the node asked is gone, then maybe at once, or its CIB is older than the DC's; else within `Budget.cibFailures` | more, and fewer | more: it may end in any way at any time, and the trace shows a failure | `Controld.Cluster` (`Cluster.syncEnd`) |
| A request for the version of the CIB is answered, and never fails | fewer | fewer | `Controld.Cluster` (`gen`) |
| Nodes that stay together miss the same number of the latest messages of those they part from, and a message to one node is not missed | fewer | fewer | `Controld.Cluster` (`Cluster.cuts`) |
| Parts merge two at a time, and a node that boots joins at most one part | fewer | fewer | `Controld.Cluster` (`gen`) |
| A client's change gives a part a version newer than any other, so two parts that both changed never have equal versions | fewer | - | `Controld.Cluster` (`gen`) |
| A cluster that has settled at the start had its DC started first and the others in the order of their names, the same CIB everywhere, and one join | fewer | - (every node starts down) | `Controld.Cluster` (`initial`) |
| Quorum is more than half of the nodes, so a cluster of two nodes loses it at every split. With `Bounds.twoNode`, for two nodes, each has it alone once it has seen the other since it booted, as with Corosync's `two_node` and `wait_for_all` | fewer | fewer | `Controld.Cluster` (`Cluster.quorate`) |
| The CIB manager of a node whose controller gave up for good goes on, where upstream `pacemakerd` stops all of Pacemaker there | more, and fewer | - (the reducer has the node leave the membership) | `Controld.Cluster` (`gen`) |
| `pacemakerd` does not kill a controller that does not answer it | more | more, and fewer: a kill that the driver did not make is rejected | `Controld.Cluster` |
| No node hangs, and all controllers have the same feature set | fewer | fewer; a hang is a partition that leaves the node alone | `Controld.Cluster` |
| A node that crashes keeps its copy of the CIB, as if it had all been written to disk | fewer | - (the trace gives the versions) | `Controld.Cluster` (`gen`) |
| A node is removed only that was down and out of Corosync's configuration from the start; how it is taken out, with the quorum counted anew, is left out. It does not come back, and Corosync's list can always be read | fewer | - | `Controld.Cluster` (`Removal`) |
| `crm_node --remove` has the controllers of the part told, and changes the CIB some time later without waiting for them, in one step with telling the client, so nothing comes between these two; what it asks of the attribute manager and the fencer in between is left out, and that the first controller may refuse it | fewer | - | `Controld.Cluster` (`gen`) |
| Of the nodes in the CIB there is one list, for the entries among the nodes and in the status, kept only where a node is to be removed. It changes as a controller starts, and as a DC ends a join or learns of a membership; what is written of a single node, as after its fencing, is left out. A change gives all copies of the part one version, newer than any other, also where they had not been synchronized yet | more, and fewer | - | `Controld.Cluster` (`Cluster.addNodes`) |

| Approximation (with `Bounds.resource`) | Exploration | Where |
|---|---|---|
| The scheduler is a small function of ours, not Pacemaker's: it probes the nodes of which the record tells nothing before it starts the resource, starts it on any node that has joined, also where a start failed before, orders a start again of which the record says that it is under way, and stops it where it runs twice, where an operation failed, or without quorum or on a node in standby. **What is explored with it holds only for this scheduler** | more, and fewer | `Controld.Graph` (`plans`) |
| Without `Bounds.fencing` no fencing ends: the resource is started nowhere while a node of the cluster has not joined, or after a stop that failed | fewer | `Controld.Graph` (`plans`) |
| With `Bounds.fencing`, which nodes are fenced, and what waits for that, is decided by a small function of ours, which was compared with the answers of `crm_simulate` for some forty states of two nodes. It knows no `node-pending-timeout`, `priority-fencing-delay` or `no-quorum-policy` but the default, and has several nodes fenced at once, as with `concurrent-fencing`, which is off by default | more, and fewer | `Controld.Graph` (`fencingPlans`) |
| The fence device turns the node off, at once and always, unless the fencing fails within `Budget.fenceFailures`; then the node boots again at any time, or never with `Bounds.staysOff`. Devices that only cut a node off, watchdogs, topologies, unfencing and a DC without a device or a connection to its fencer are left out | fewer | `Controld.Cluster` (`Fencing`) |
| The fencer of the node that asks carries a fencing out, or that of another node of the part if that node is the target. A request is merged with one of another client for the same node that is under way in the part; all clients but the controllers count as one, whose requests are not merged with each other. If the executor goes down, the fencing has failed, and those merged with it too; if it is parted from the node that asked, a merged one has failed, and the DC that waits has the answer that it failed | fewer | `Controld.Cluster` (`Cluster.askFencing`, `Cluster.tendFencings`) |
| As a node was turned off, the DC that asked has the answer and then every controller the news before anything else happens, but for as many fencings as `Budget.lateNews` allows. Then these come at any time, to each controller in the order in which its fencer sent them; upstream two that are sent one after the other come apart only as far as the fencer's connection is held up, which has no bound here | more, and fewer | `Controld.Cluster` (`Cluster.urgent`) |
| With `Bounds.fencing`, the CIBs have the states of the nodes. What a controller writes of them, and of a node that was fenced, reaches all copies of its part at once and never fails; the transient attributes are left out. These writes do not make the CIB newer, so as parts meet, other states may win than upstream; only the CIB of a node that went down counts as older than one with the same configuration, which upstream it need not be once the node has written to it on its own | more, and fewer | `Controld.Cluster` (`Member.states`) |
| There is one resource, which runs on one node at a time, without repeated checks, notifications, promotion, migration, or a limit on how many actions are under way | fewer | `Controld.Graph` |
| A start and a stop do what they are for, and a check finds the state as it is; an operation fails only if the node refuses it or the DC gives up waiting for it, or if its resource was erased | fewer | `Controld.Cluster` (`Exec.finish`) |
| The scheduler reads the CIB and answers in one step, so no answer is outdated as it comes | fewer | `Controld.Cluster` (`gen`) |
| That an operation begins or ends, its record in the CIBs of the part and what the DC makes of that are one step, and no write to the record is lost | fewer | `Controld.Cluster` (`Cluster.applyAll`) |
| Where two parts met and there are two DCs for a while, neither does anything on what the other writes of a node that joined or of a result that did not come; upstream that may abort its transition, or end an action of it | more, and fewer | `Controld.Cluster` (`Cluster.applyAll`) |
| A controller learns how operations end as soon as it was started, where upstream it joins the process group before it connects to the executor | fewer | `Controld.Cluster` (`Cluster.hearsEnd`) |
| The DC goes on with its transition at once after each step, where upstream something else may come before it | fewer | `Controld.Transition` (`drive`) |
| Only the DC's copy of the record is kept without `Bounds.fencing`, as every node replaces its record there when it joins a new DC; a DC that synchronizes the CIB from another node keeps its own then | fewer | `Controld.Cluster` (`Member.tidy`) |
| The numbers of the controllers, their terms, the transitions, the rounds of the join and the votes are lowered after each step, so one that starts from the beginning again, or falls behind another, may come to a number that is in use sooner than upstream | more, and fewer | `Controld.Cluster` (`Cluster.tidy`) |
| The scheduler is started again only on a node that is not the DC (`Budget.schedulerRestarts`) | fewer | `Controld.Cluster` (`kinds`) |
| A client asks to have the history of the resource on one node erased (`Budget.erases`), of a controller that has joined the process group and has sent all that it had to send; the entry can always be deleted | fewer | `Controld.Cluster` (`kinds`) |
| What the controller does about an erasure and the deletion of the entry in the CIBs of the part are one step, in which the operations that the executor drops end too, and nothing else comes in between | fewer | `Controld.Transition` (`erase`), `Controld.Cluster` (`Cluster.perform`) |
| The result of a dropped operation reaches a DC on another node before the deletion, or after it, but before it only if nothing else that was sent to that DC waits, and in the same way for every other DC of the part | fewer | `Controld.Cluster` (`Cluster.ways`) |
| Every erasure on the request of a client has the DC decide anew, where upstream one that deletes no entry does not if another one was asked for in the same second; that the client has the failures counted anew too, which is another change that the DC may see, is left out | more, and fewer | `Controld.Cluster` (`erasureShows`) |
| An operation that has been given to the executor is under way at once if no other is, or waits in the library at once if the only other ones were given before an erasure, where upstream there is a moment in which it can be dropped with the resource; if no other is under way, the client is told before that | fewer | `Controld.Cluster` (`Exec.unregister`) |
| Of what the configuration says, there are only the nodes in standby (`Budget.standbys`), which a client such as `crm_standby` changes in the CIBs of a whole part in one step, and every DC of the part sees in it, if it looks at the changes. A client such as `cibadmin`, after which the DC would call for an election too, and standby until the node starts again are left out. Two copies that differ in this may have the same version, if a client changes a part whose copies had not been synchronized yet | more, and fewer | `Controld.Cluster` (`gen`) |
| A DC that connects to its executor anew after a failure does not take the operations under way for failed at once | fewer | `Controld.Node` (`doReconnect`) |

So "no violation" in an exploration of the CIB does not cover, among others, an offer older than
the CIB of the node that made it, a sync that the DC's CIB manager makes late, copies that differ
in order, an update by a daemon, a removal, or a controller that starts later than its CIB manager.

The monitors of trace validation add approximations of their own, about what the logs show. The
module documentation of `Attrd.Trace`, `Cib.Trace` and `Controld.Trace` lists them, by whether they make a trace
rejected or accepted wrongly, and "What is tested" above sums them up. The tables above are about
the models' steps.

## Design properties

A correct model may violate the specification, when Pacemaker does, so the specification cannot
tell an error of the model from one of Pacemaker. A third kind of statement is for that: *design
properties*, which say what the C code does, read from it and written without a procedure, each
about one step. `AGENTS.md` ("Order of writing") has them written
before the model. Five areas have them: the copies of the CIB (`PcmkVerif.Model.Cib.Design`), where
they were written after the model, the controllers (`PcmkVerif.Model.Controld.Design`): the election
of the DC and the join, and the transitions, both written before the model of them, dates and
times (`PcmkVerif.Model.Date.Design`), rules
(`PcmkVerif.Model.Rule.Design`), both written before the model of them, but for one: `designDurationInterval`, on
an interval that is a duration, was added when the model showed that the properties left it out, and where a resource is
placed (`PcmkVerif.Model.Placement.Design`), written before the model of it. They differ

- from the specification: they say what Pacemaker does, not what it should do, rest on no
  documentation, and are not in `spec.lock`. A design property may well describe a bug;
- from the model: they do not say how a step computes its result, and leave open what they do
  not name. The model is not used to write them, but both are readings of the same code.

Those of the CIB are compared in two ways, listed by property in `coverage/design/cib.json` with the
reason where one is missing:

- **with the model**, by theorems (`PcmkVerif.Proofs.CibDesign`) in two directions: what the
  model's functions for a request, a copy, a write, a start and the join do has the property,
  and the model has a step for what the property says can happen. The second is needed because
  a model that lacks a step has every property of that step. It is shown by examples, so only
  for the cases they name. These theorems are about the model alone: they are not **proved**
  claims in the sense above, which relate the model to the specification;
- **with Pacemaker**, by checking the logs of runs of the test bed (`testbed/design_cib.py`), with
  no model involved. The logs show less than the properties say.

What this does not say: that the properties are complete, or that the model has no step beyond
them (the table of the join is not shown to bound the model, which lets elections start and end
freely). A property and the model may share a misreading of the code, which only the logs can
show. The checks of the logs are no part of the test bed's external checks, and no campaign
records them, so this document claims no result of them.

Those of the controllers are listed in `coverage/design/controld.json`. The model of one controller
(`PcmkVerif.Model.Controld`, with that of the elections, `PcmkVerif.Model.Election`) is compared with all
but one of them by theorems (`PcmkVerif.Proofs.ControldDesign`, `PcmkVerif.Proofs.ControldTransition`,
`PcmkVerif.Proofs.ControldClients`, `PcmkVerif.Proofs.ControldFencing`, `PcmkVerif.Proofs.ControldCluster` and `PcmkVerif.Proofs.Election`) like those of the CIB. That the model has a property is shown of its
function for one action or event, mostly for a node with nothing else to do; the record gives the
conditions. For the properties that name something that can happen, examples show that the model has such
a step; they start in one state that we chose, and most run a whole step. Neither says anything of the
cluster (`PcmkVerif.Model.Controld.Cluster`), but for `designRecordSpread`, `designHistory`,
`designEndTold` and `designInTurn`, which are on whose CIB gets what a controller writes, what the DC's then has,
which controller learns how an operation ended, and in which order the executor carries out operations. The one left out
is the table of the states and of 15 of the inputs, `designTable`, which the model
uses itself, so that no theorem about the model can find an error in it. It is compared with upstream's:
a test (`tests/scripts/test_design_controld.py`) reads that from the C code and requires that the two are
the same, with the actions of the election and the join in the order in which the controller does them.

Thirteen are on the transitions: when the DC orders an action and when a transition is over, what an abort
does, which answer of the scheduler the DC carries out, which orders a node carries out, which
controller of the node learns how an operation ended, how a result reaches the DC, whose CIB gets it and
which action it ends, how long the names of the actions last, and
what becomes of an action whose result does not come, whose node is lost or whose DC stops being it. The
theorems on them do not depend on the scheduler, for which the model has only a stand-in.

Nine are on what clients ask for. Seven are on the erasure of the history of a resource, and what
follows from it: what the node does with the request and with the operations of the resource, what the DC
makes of an operation that was dropped before it began and of the erasure, and what a controller does if a
start fails as its resource is gone. Four of them were written before the model of that; `designDroppedTaken`
and `designReconnect` were added while the model was written, as the code was read again for it, and
`designInTurn` after it, as runs of the test bed (`C-0236`) showed the model wrong: it had an operation that was
ordered after an erasure go on next to the one that was still under way. Two are on
the removal of a node: which controllers forget it, and which nodes a controller writes into the CIB.

The last seven are on the fencing of a node, as the controllers see it: which answer of the fencer the DC takes,
what each controller makes of the news that a node was fenced, what is recorded of such a node, which fencings a
new DC records that an earlier one may not have, how failures are counted, when the DC tries again, and that it does
not decide anew as the node goes down. They were written before the model had nodes fenced. The theorems on them are
about a controller that is connected to its fencer and knows every node; `limits` in the record says what else they leave out.

But for `designNodesWritten`, `designHistory`, `designRecordSpread`, `designEndTold`, `designDroppedTaken`,
`designReconnect` and `designInTurn`, all are also compared with Pacemaker, by checking the logs of runs of the test bed
(`testbed/design_controld.py`) like those of the CIB: no model is involved, no campaign records the checks, and this document claims no result of them.
The logs show less than the properties say. The docstring of the script says what each check sees, and
`limits` in the record what it leaves out. What the log does not tell is counted apart from the
violations. Most inputs that the test bed does not bring about, such as a node with another feature set
or a request without a version, are covered by tests of the checks on made-up logs only. So are, of the
transitions, a result that comes after its node was lost and most of the other situations that the script
lists, which did not come about in the runs that we looked at. The scenarios of `C-0196` to `C-0200` (see
"The cluster on the test bed") bring about three others: an action whose time is up, an operation that is
under way as its node joins, and one that begins for an earlier DC. Of what clients ask for, the scenario
`controld-client-ops` brings about that the history of one resource is erased, also during an operation,
`controld-erase-awaited` that an operation begins on a resource that is gone, and `controld-remove-refused` and
`controld-remove-returns` that a node is removed (when a node is removed a second time, the controllers no longer
know it, and the check leaves that open). The rest is covered by tests on made-up logs only, such as an operation that is ordered while an erasure
waits, and the erasure of all that a node has. Of fencing, the runs that we looked at have requests of the DC
that succeeded or failed, up to the number at which it gives up; fencings that the other controllers
remembered as they had no DC, and that the one whose fencer did it also recorded; what a new DC then makes
good, and that the others forget it; a controller that heard of the fencing of its own node; and answers that
came to a controller which was not the DC any more. The scenarios `controld-fence-news-late`,
`controld-fence-news-prompt` and `controld-fenced-back-parted` bring about a fencing that the DC hears of and did
not ask for: in the first when the node has joined again and runs a resource, in the third when it has booted
but not joined. Tests on made-up logs alone cover, among others, a fencing for which there is no device, that of a node that a
controller still has for its DC, a node that the controller had never seen, a change that the CIB refuses at
once, and an answer of an earlier transition.

## Expected properties

Some of what a user of a cluster would take for granted is not in the documentation of Pacemaker, as
far as we know, or only in part: that any request that fails has no effect (documented for
transactions), or that a change that two nodes made does not come undone on one of them. The
specification has no place for it, as it rests on the documentation. Such statements are kept as
*expected properties*. They are expectations of this project: they have no authority, are not in
`spec.lock`, and were not approved by the maintainer. That Pacemaker violates one is an observation,
not a proof that it has a bug. Each names the harm of a violation and the faults under which it is
expected. `AGENTS.md` ("Order of writing") has them written first, before the specification, which
then takes those that the documentation supports. The copies of the CIB have four
(`PcmkVerif.Model.Cib.Expect`), written after the specification, the model and the findings, so
that they say little of what such statements find when written first. The controllers have twenty-three
(`PcmkVerif.Model.Controld.Expect`). Four are on the election of the DC and the join, written before
the documentation and the code were read for them, though with the outline known from the model of the
CIB's copies. Five are on the transitions: they were drafted in words after one file of that code had
been read, and put in Lean after the rest. Seven are on what an administrator asks for with the clients
(to erase the history of a resource, to remove a node, standby): they were drafted in words before the
documentation and the code were read for that, and put in Lean after both. Seven are on the fencing of nodes,
written in the same way. See the end of this section. Dates and times have three
(`PcmkVerif.Model.Date.Expect`): two were thought of in words before the C
code of dates was read and put in Lean after it, and the third was added because of what the code does.
Rules have nine (`PcmkVerif.Model.Rule.Expect`). One, on the conditions on the date and time, was written after
the code was read and because of it; the model violates it. It is weaker than
the specification: it tells the violations that last from those of a moment. Four, on how conditions
are combined and on those on node attributes, were thought of in words before the documentation and the code were
read for that and put in Lean after both. Two of them (the order of
conditions, and one condition more) follow from the specification but for rules that it leaves open. The model
violates the one on opposite comparisons, for an empty `value`. The last four, on blocks of options with rules and scores,
were written after the documentation and the code were read, with suspected bugs in mind; the model violates two of them
(see "Blocks of options with rules"). Where a resource is placed has five (`PcmkVerif.Model.Placement.Expect`), written after
the documentation and the code were read, some with suspected bugs in mind; the model violates one of them
(see "The placement of a resource").

`expectNotRolledBack` is about a change that the sender of a copy has and the copy lacks. It says
nothing where the sender lacks the change: that leaves out what is lost by design (the changes of
the side of a partition that is replaced at the merge), but also other losses, such as the second
ending of `findings/F-0010.md`, where the node that lost updates replaces the CIBs of its peers. And
it compares elements, not changes, so it also fails in some cases without such a change (its
docstring names them); a violation has to be read.

| Property | Statement, in short | How it is compared |
|---|---|---|
| `expectFailureKeeps` | a request that fails changes nothing | a theorem for the requests the model has, which are not all (no `cib_create`); the test bed's check `cib-failed-create` |
| `expectEpochAsked` | `epoch` rises only for a change of the configuration that the request makes | a theorem, and an example of the model that violates it (after a refused replacement); the logs of the test bed |
| `expectNotRolledBack` | a copy of a peer's CIB undoes nothing that both nodes have | explored (`not-rolled-back`), violated; the logs of the test bed |
| `expectConverges` | once nothing else happens, a few comparisons of digests leave the copies alike | explored (`converges`), violated; at the end of a run, the test bed's check `cib-agree` |

The theorems are in `PcmkVerif.Proofs.CibExpect`. They are about the model and are not **proved**
claims in the sense above, which relate it to the specification. An exploration of these
properties is an explored claim about an expectation of ours, and is to be named as such.

Two explorations checked these two properties together with the two of the specification
(`python3 -I explore/run.py cib`, commit `ec590da`; both complete), with 2 nodes, 2 client changes, no
pings and depth 15, and otherwise the bounds given under "CIB versions" below. All four are violated in both. The shortest counterexample of each
property was read and triaged; the other violations were not read one by one.

- C-0102, 1 crash and restart: 2,398,090 states, 209 violations. `not-rolled-back` was checked in
  62,914 steps at which a node takes a peer's copy, `converges` in 875 settled states.
  <!-- inv {"C-0102": {"params.bounds.nodes": 2, "params.bounds.modifies": 2, "params.bounds.pings": 0, "params.bounds.depth": 15, "params.bounds.faults.crash-reboot": 1, "result.states": 2398090, "result.complete": true, "result.violations": 209, "result.applicable.not-rolled-back": 62914, "result.applicable.converges": 875}} -->
- C-0103, 1 partition: 1,518,607 states, 73 violations. `not-rolled-back` was checked in 10,075
  steps, `converges` in 336 states.
  <!-- inv {"C-0103": {"params.bounds.nodes": 2, "params.bounds.modifies": 2, "params.bounds.pings": 0, "params.bounds.depth": 15, "params.bounds.faults.partition": 1, "result.states": 1518607, "result.complete": true, "result.violations": 73, "result.applicable.not-rolled-back": 10075, "result.applicable.converges": 336}} -->

The shortest counterexamples of `not-rolled-back` take 15 steps in both: a node that is behind takes
a copy that the DC made before a change of the configuration that both have since made
(`findings/F-0010.md`). Those of `converges` are those of `agreement` (`findings/F-0013.md`), and
those of `join-highest` have the form of `findings/F-0012.md`.

`testbed/expect_cib.py` looks for violations of two of them in the logs of runs, with no model
involved. It sees changes, not the elements the statement is about, and tells which change is the
same on two nodes by its message. Like the checks of the design properties, it is no part of the
test bed's external checks, no campaign records it, and this document claims no result of it.

The findings about the CIB that violate a statement of either kind:

| Finding | Specification (documentation) | Expected property |
|---|---|---|
| F-0010 | `Agreement`, where the copies stay apart | `expectNotRolledBack`; `expectConverges`, where they stay apart |
| F-0012 | `JoinHighest`; `Agreement`, where the DC is left behind (read from the code) | `expectConverges` in that case |
| F-0013 (in the model only) | `Agreement` | `expectConverges` |
| F-0014 | none | `expectEpochAsked` |
| F-0017 | none | `expectFailureKeeps` |

F-0014 and F-0017 thus have a statement that they violate, which the specification does not give
them. `expectConverges` adds little to `Agreement`: only a cluster whose copies would keep
changing. The other findings about the CIB (F-0011, F-0015 and F-0016: an overflow, an abort and a
use after free) violate no statement here.

The first three of the expected properties of the controllers (in the table below) are decided on the
states of the model of a cluster of them (`PcmkVerif.Model.Controld.Properties`) and explored: see "The
DC of a cluster" below for the results. No check of the logs looks for them. (The check `single-dc` of
the test bed comes near `expectOneDc`.) For `expectOneDc` and `expectAllCounted`, theorems show that
what is decided establishes the property (`PcmkVerif.Proofs.ControldCluster`); for `expectSettles` only
that there is a run of the model that settles, as two fair runs are followed from a state and not all
of them. The documentation supports part of `expectOneDc`, which is stated in `PcmkVerif.Spec.Controld`; of
the others it says less than they do, as their docstrings record.

`expectRecordMatches` and the five on the transitions, the next in the table, are decided too, in
explorations with a resource (`Bounds.resource`), and theorems of the same module relate what is decided to
the statement; for `expectTransitionEnds` they show no more than for `expectSettles`. What they say goes only
as far as the model's bookkeeping of the resource means what its docstrings say, and holds only for the
scheduler and the fencing that the model assumes ("Approximations of the models"). "The DC of a cluster" below
has the results: most of the six are violated. Their docstrings say what the documentation supports, and four statements of
`PcmkVerif.Spec.Controld` give the part that is definite enough ("The DC of a cluster" below). (The check `exclusive` of the test
bed comes near `expectNotActiveTwice`, but also counts nodes that were parted.)

Of the seven on the clients, the next in the table, the first three are on the erasure of the history of a
resource. They are decided in explorations with a resource in which clients ask for that (`Budget.erases`),
and theorems relate what is decided to the statements, as for the five. `expectCheckedAfterErase` is violated
("The DC of a cluster" below), and runs of the model that violate it and `expectNotActiveTwice` are replayed in
`tests/lean/ControldClusterCheck.lean`. Pacemaker was not seen to violate it: in 9 of the 10 runs of the test bed
that provoke F-0026 (`C-0235`), the node joined anew, and Pacemaker's scheduler had the resource checked there
before it was started again; in the other the node was fenced. Of the failures
that `expectFailureErased` is about, the model has only that a DC gave up waiting for an operation, which no
result and no report of a node brings back into the record; so that nothing violates it there would say little.

The last two of these, on standby, are decided and related to the statements in the same way, where clients put nodes in
standby (`Budget.standbys`). A request counts only if it was made while all nodes were up and could
communicate: others may be lost by design when parts meet, and one made while a node was down is left out too.
One that counts is in every copy of the CIB, so it cannot be lost in the model, and the scheduler, which is
ours, starts nothing on such a node. So `expectNoStartInStandby` cannot be violated in the model, and that it
holds there says nothing of Pacemaker. An exploration of the other two can show only whether the DC decides
anew after the request, whether its record is right about where the resource runs, and whether a start that was
ordered before the request is made good.

The two on the removal of a node are about a cluster without a resource (`Bounds.removed`, `Budget.removals`):
its last node was stopped and taken out of Corosync's configuration before the start, and a client removes it
with `crm_node`. `expectRemovedStaysOut` is decided in explorations, and a theorem relates that to the
statement. It counts from the moment when the client is told, while no nodes are parted, and no more once a copy of the CIB from which the
node had been deleted, and to which no DC had added it again, was replaced by one in which it was not deleted.
`expectRemovesOnlyNamed` is no property of an
exploration: a theorem shows it of the two functions that remove a node from what a controller knows and from
the list in the CIB. `RemovedGone` and `expectRemovedStaysOut` are violated in the explorations, and runs that
violate them are replayed in the same file. (The check `removed-gone` of the test bed comes near `RemovedGone` and
`expectRemovedStaysOut`, but also counts nodes that were parted.) No check of the logs looks for violations of the seven.
Their docstrings quote what
the documentation says of the requests, and three statements of `PcmkVerif.Spec.Controld` give the part that
is definite enough (`StandbyEmpty`, `ErasedRechecked` and `RemovedGone`).

The seven on fencing are the last in the table. Functions decide the first five on the steps of the model with a
resource and `Bounds.fencing`, and theorems relate them to the statements (`PcmkVerif.Proofs.ControldCluster`).
What they ask of the past, such as which nodes a DC lost and whether these were off since, the model keeps in marks
(`Controld.Cluster`, `Watch`) that nothing else reads; that the marks say this is not shown, only tested on single runs
(`tests/lean/ControldClusterCheck.lean`). They are kept by part: a DC counts as told of a fencing as soon as
any controller in its part was, so some violations are not seen; after parts split or met, a node may count as told
that was not, or the reverse, so `expectFencedOnce` may be found violated where it is not, and missed, as it is after any
partition. For a start, lost nodes do not count while the DC has yet to hear of any change of the membership, nor does a
node whose history was erased, or a start that was given up and never began. As the fence device of the model is honest,
only the news of an earlier fencing violate `expectFencingReal` there. Nothing decides `expectFencingRetried` and `expectFencedStops`, for which
the model lacks what they are about: a DC that looks again after a time, and a device that leaves a node running. The
explorations are in "The DC of a cluster"; `expectLateNewsHarmless` had nothing to apply to in any of them, and single runs
that violate it, `expectFencedBeforeStart` and `expectFencingReal` are replayed. No check of the logs looks for violations of the seven. Their docstrings quote what the documentation says of fencing, and say what they add. That a node which
was fenced can come back was drafted with them, but says no more than `expectAllCounted`; the explorations of
that one have no node that was fenced, so they say nothing of this case. (The check `exclusive` of the test bed
also counts nodes that were parted, and so comes near what `expectFencedBeforeStart` is to prevent.)

| Property | Statement, in short |
|---|---|
| `expectOneDc` | a part of the cluster that has settled has one DC, and all its nodes agree which |
| `expectAllCounted` | the DC of a settled part counts exactly the nodes that are there |
| `expectSettles` | a part settles by itself once no request and no fault comes any more: elections and joins end |
| `expectRecordMatches` | when a node has joined, the DC decides from a record of what really ran there when it reported |
| `expectOrdersCurrent` | a node does not begin what an earlier DC ordered once it has joined a new one |
| `expectNotActiveTwice` | a resource that is meant to run once does not run on two nodes that can communicate |
| `expectResultOwn` | the DC takes no other result for that of an operation it ordered |
| `expectRecordCurrent` | in a settled part, the record of each resource is that of the last operation on it |
| `expectTransitionEnds` | once no request and no fault comes any more, every transition ends |
| `expectCheckedAfterErase` | after the history of a resource was erased, the DC finds out its state there before it starts it anywhere |
| `expectEraseHarmless` | to erase the history of a resource that runs well does not stop it |
| `expectFailureErased` | in a settled part, a failure that was erased is not in the record again |
| `expectRemovedStaysOut` | in a settled part, no node takes one that was removed for a node of the cluster, and no CIB has it |
| `expectRemovesOnlyNamed` | to remove a node leaves the others as they are |
| `expectStandbyEmpty` | in a settled part, no resource runs on a node in standby, unless it cannot be stopped |
| `expectNoStartInStandby` | a transition that is decided after a DC of the part knew that a node is in standby starts nothing there |
| `expectFencedBeforeStart` | nothing is started while it may still run on another node: that node is fenced first, or the resource known to have stopped there |
| `expectFencingReal` | a node that the DC takes for fenced was really off since there was a reason to fence it |
| `expectFencedForCause` | no node that is well is fenced, unless somebody wants it |
| `expectFencedOnce` | a node is not fenced twice for the same reason |
| `expectLateNewsHarmless` | late news of a fencing do not touch a node that is back in the cluster, nor what is recorded of it |
| `expectFencingRetried` | a fencing that failed is tried again as long as there is a reason for it |
| `expectFencedStops` | a node that learns that it was fenced, and still runs, stops its resources and its part in the cluster |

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

Suspected bug of Pacemaker (`findings/F-0001.md`): `pcmk__add_scores` adds its arguments
before checking them, so arguments near the limits of `int` (for example `INT_MAX` and 1)
overflow a signed `int`, which is undefined behaviour in C. UBSan reports the overflow when
the harness runs against the sanitizer build. The overflowed sum is never returned, and the
tests agree on such inputs with the build in the oracle image.

Not covered (as `out_of_scope` in `coverage/scores.json`): how the scheduler sets `red`,
`yellow` and `green` from the node health options (they are inputs here), strings that are
not ASCII or contain NUL, and integers beyond a C `int`.

### Dates and times (`lib/common/iso8601.c`)

Modeled (`PcmkVerif.Model.Date`): the calendar, adding to a date/time, comparing two, the seconds
since the epoch, and reading date/times and durations from texts.

**Proved** (`PcmkVerif.Proofs.Date`, `PcmkVerif.Proofs.DateRead`), against the calendar and the
instants of the specification (`PcmkVerif.Spec.Date`):

- `read_utc`, `read_spaced`: a valid date/time of the years 1583 to 9999 that ends in `Z`, or that
  has a space before its distance from UTC as in the documentation's example, is read as the instant
  it names, whatever the time zone of the node;
- `read_iso_ignores_zone`, `not_isDateReader`: with the distance right after the time
  (`2024-01-01T00:00:00+09:00`), as ISO 8601 writes it, the distance is ignored, and the time gets the
  one that the code takes for the node's own (for a node less than a day from UTC). That one is wrong
  by twice the minutes for a node that is hours and minutes west of UTC: -02:30 for -03:30
  (`localOffset_west`). So the model does **not** meet the specification
  (`PcmkVerif.Spec.Date.IsDateReader`), which asks for both forms;
- beyond the documentation: years and months have the lengths of the calendar, and days its numbers
  (`yearDays_eq`, `monthDays_eq`, `ordinalDay_eq`, `gregorian_eq`); adding days moves the day by exactly as
  many, unless that leads before year 1 or to the last year that a C `int` holds (`addDays_number`);
- also beyond it, for date/times of the years 2 to 9999, on a day that the year has, up to 24:00:00
  and less than a day from UTC: the seconds since the epoch are those of the instant
  (`sinceEpoch_eq`; `sinceEpoch_instant` ties it to the instants of the specification, for the years
  1583 to 9999), and two of them compare as the instants they name if neither comes to 24:00:00 in UTC
  (`compare_instants`); if one does, they need not (`compare_same_instant`).

That the model has the design properties of this area is proved for all but that of durations; of our
three expectations, one is proved for days and seconds only (additions never go back), and two are
refuted by examples
(`expect_sameInstant_violated`, `expect_yearKeepsDate_violated`). Neither is a proved claim ("Design
properties", "Expected properties").

**Tested** (`python3 -I difftest/run.py dates`, harness `oracle/harness/dates.c` linked with
Pacemaker 2.1.11's libcrmcommon; campaign `C-0262`, commit `eea8d5a`, image `c3b9afde49ea`):
with `--seed 0 --count 100000`, 806,667 requests compared, all in agreement; 16,333 requests
outside the modeled subset skipped.
<!-- inv {"C-0262": {"params.seed": 0, "params.count": 100000, "result.compared": 806667, "result.disagree": 0, "result.skipped": 16333}} -->
The requests cover some dates of upstream's tests, hand-written texts that a lenient reader may take
otherwise, the boundaries of years, months and days with every unit, amounts up to the limits of a C
`int`, nodes at several distances from UTC, and random requests.

Suspected bugs of Pacemaker, found while the model was written. The model follows Pacemaker in the
first four, so the test agrees on them:

- `findings/F-0034.md`: adding years keeps the day of the year, so 1 March 2024 plus a year is
  2 March 2025, and 31 December of a leap year gives a day that does not exist (against an expectation of ours);
- `findings/F-0035.md`: a distance from UTC without a space before it is ignored (against the
  specification; fixed on upstream's development branch);
- `findings/F-0036.md`: a time that comes to midnight stays at 24:00:00 of the day before, and compares
  as earlier than the same instant (against an expectation of ours, and for rules against the
  specification: see "Conditions of rules on the date and time");
- `findings/F-0037.md`: a node hours and minutes west of UTC reads times without a distance from UTC an
  hour early (against what the code means to do);
- `findings/F-0038.md`: logging a duration of `INT_MIN` seconds is undefined behaviour in C; the model
  answers `unsupported` (also fixed on the development branch).

Not covered (as `out_of_scope` in `coverage/dates.json`): among others, a time without a date,
periods, how dates are displayed, and the rules of time zones. Nothing is proved about the ISO week,
which is modeled and has a differential test.

### Conditions of rules on the date and time (`lib/common/rules.c`)

Modeled (`PcmkVerif.Model.Rule`): evaluating a `date_expression` (`gt`, `lt`, `in_range` with an end or a
duration, and `date_spec`), the time of the next change that it gives, and the re-check of the cluster
that the scheduler asks for then.

**Proved** (`PcmkVerif.Proofs.Rule`, `PcmkVerif.Proofs.RuleSpec`), against the specification
(`PcmkVerif.Spec.Rule`):

- `isDateSpecEvaluator`: in the years 1583 to 9999, a `date_spec` with documented ranges passes just when
  the clock's date and time are within every range that is set, on a clock with any distance from UTC (`weeks`, `weekyears` and
  `moon` are not specified);
- `passes_iff`: once their start and end are read, `gt`, `lt` and `in_range` pass just when the
  specification says so, if the current time, the start and the end are in the years 2 to 9999 and do not
  come to 24:00:00 in UTC. For a duration, whose years and months are not specified, the end is the time it
  leads to, and the times on the way there (after the weeks, the days, and so on) have to be in those years,
  too, as an addition does not go below year 1;
- `scheduled_next`: under the same conditions, from 1970 on, and if the time offered is in those years,
  the re-check asked for is when the expression next changes, if it ever does;
- where a time comes to 24:00:00 in UTC the model does **not** meet the specification (`not_isTimeEvaluator`,
  `not_isRecheckScheduler`). In the example (`window_missed`) a window starts at midnight UTC, and a node
  five hours west of UTC evaluates it in that very second: the window has not begun for it, and it asks
  for no re-check;
- `not_impliesMidnight`: nor is a date without a time read as the date at 00:00:00, which the specification
  asks for: the first is read in UTC, the second in the time zone of the node.

The model has the design properties of these conditions (for the next change, if the start and the end are in
the years 1 to 2147483645), and
violates our expectation on them in the same example (`expect_notMissed_violated`). Neither is a proved claim
("Design properties", "Expected properties").

**Tested** (`python3 -I difftest/run.py rules`, harness `oracle/harness/rules.c` linked with
Pacemaker 2.1.11's libcrmcommon and libpe_status; campaign `C-0263`, commit `2c89175`, image
`c3b9afde49ea`): with `--seed 0 --count 100000`, 312,155 requests compared, all in agreement; 264 requests
outside the modeled subset skipped.
<!-- inv {"C-0263": {"params.seed": 0, "params.count": 100000, "result.compared": 312155, "result.disagree": 0, "result.skipped": 264}} -->
The requests cover the documentation's examples and some of upstream's tests, each start and end a second
before, at and after it on nodes at several distances from UTC, missing and refused attributes, the numbers
around those that each attribute of a `date_spec` can have, and random requests; of the random conditions about
a third have a start at midnight UTC.

Suspected bugs of Pacemaker, found while the model was written. The model follows Pacemaker in all but the
last, so the test agrees on them:

- `findings/F-0036.md`: at the start of a window at midnight UTC a node west of UTC takes the window for one
  that has not begun, and no re-check is scheduled (against the specification; `crm_simulate` shows it, too);
- `findings/F-0039.md`: a date without a time is read in UTC, and the same date with a time in the time zone of
  the node (against the specification);
- `findings/F-0034.md`: a duration of a year from 1 March of a leap year ends a day late;
- `findings/F-0040.md`: large hours, minutes or weeks of a duration overflow a C `int`, which is undefined
  behaviour; the model answers `unsupported` (fixed on upstream's development branch).

Not covered (as `out_of_scope` in `coverage/rules.json`): among others, daylight saving time, and the timer of the
controller that wakes the scheduler for a re-check.

### Whole rules, and their other conditions (`lib/common/rules.c`)

Modeled (`PcmkVerif.Model.Rule.Conditions`, `PcmkVerif.Model.Rule.Compare`, `PcmkVerif.Model.Rule.Interval`): how the
conditions of a rule, and rules in it, are combined; `expression` (node attributes, with their types, the sources of the
value and the submatches of a pattern), `rsc_expression` and `op_expression`; how versions are compared and intervals
read.

**Proved**, against the specification (`PcmkVerif.Spec.RuleConditions`), for rules in which every comparison of versions
ends:

- `isRuleEvaluator`, `isResourceEvaluator`, `isOperationEvaluator`: conditions are combined, if every rule
  has one, and resources and operations matched, as documented, for an interval written like a timeout with a whole
  number. ISO 8601 durations as intervals are not specified; the model, like the code, counts them from day 1 and
  year 1, so that `P1D` is 0 (`designDurationInterval`), which the documentation does not say;
- `evaluateAttribute_defined`, `evaluateAttribute_documented`, `evaluate_opposites`: so are `defined` and `not_defined`, and
  the comparison of two values, unless `value` is empty, a zero with a minus sign is compared as a number, or the
  comparison of two versions does not end. That versions which are the same text are equal is proved for those of
  numbers up to 2147483647 and dots (`compareRests_same`); for others that end, such as `1.0-1`, it is not proved;
- in the cases excepted the model **can** fail to meet the specification (`not_isAttributeEvaluator`, from `-0`, which is not
  equal to `0` as a number). By examples, an attribute that is empty is not equal to `value=""`, while one that is not
  there is (`empty_notEqual`), and the comparison of `1.0-rc1` with itself, or of `1.0` with `1.0a`, never ends
  (`version_endless`).

The model has the design properties of these parts. Of our expectations it meets that the order of conditions does
not matter, that one condition more narrows an `and` and widens an `or`, and that a rule whose answer changes with time
alone is evaluated again by then (`expect_ruleRechecked`: from 1970 on, for rules without a `date_spec` whose times can
be read, are in the years 2 to 9999 and do not come to 24:00:00 in UTC). These three, too, are for
rules whose evaluation ends. It violates that of two opposite comparisons
just one is satisfied, for an empty `value` (`expect_opposites_violated`). None of these is a proved claim.

**Tested** (`python3 -I difftest/run.py rules`, as above; campaign `C-0264`, commit `bb72c9d`, image `c3b9afde49ea`): with
`--seed 0 --count 100000`, 751,153 requests compared, those on conditions on the date and time among them, all in agreement; 6,106
requests outside the modeled subset skipped. Of whole rules 137,536 were compared, of versions 101,296, of intervals 100,071 and
of texts with submatches 100,072.
<!-- inv {"C-0264": {"params.seed": 0, "params.count": 100000, "result.compared": 751153, "result.disagree": 0, "result.skipped": 6106}} -->
The requests cover every pair of 44 values by every type with `eq`, `lt` and `lte` (some are outside the modeled
subset, and skipped), every operation with values that are missing, rules of up to three conditions in every order,
and random rules up to three deep. For two versions whose comparison never ends, the harness says so after 20 ms of
processor time, and the model agrees.

Suspected bugs of Pacemaker, found while the model was written. The model follows Pacemaker in all but the second,
which is outside it, so the test agrees on them:

- `findings/F-0044.md`: the comparison of two versions may never end, and hangs what evaluates the rule (fixed on upstream's
  development branch, as are `F-0046`, `F-0048` and `F-0049`);
- `findings/F-0045.md`: rules whose `id-ref`s lead back to one of them are evaluated until the stack overflows (on upstream's development
  branch fixed only for a rule that names one around it, by reading);
- `findings/F-0046.md`: an empty `value` counts as none (against the specification);
- `findings/F-0047.md`: as a number, `-0` is not equal to `0` (against the specification);
- `findings/F-0048.md`: an interval that is an ISO 8601 duration is a day short, so that `P1D` is 0;
- `findings/F-0049.md`: `1.0-1` is a higher version than `1.0-2`;
- `findings/F-0050.md`: two things that the documentation does not say of comparisons.

Not covered (as `out_of_scope` in `coverage/rules.json`): among others, what an `id-ref` refers to, the matching of
patterns, and the score and the role of a rule.

### Blocks of options with rules (`lib/pengine/rules.c`)

Modeled (`PcmkVerif.Model.Rule.Blocks`): `pe_eval_nvpairs`, with which Pacemaker reads `instance_attributes`,
`meta_attributes`, `utilization` and `cluster_property_set`: which blocks apply, in which order they are evaluated, and which
of several values for one name counts. Its callers differ in two things: the ID that they name as the first block, and whether a
later value replaces an earlier one.

**Proved**, against the specification (`PcmkVerif.Spec.RuleBlocks`), for blocks with different IDs, scores that are
integers from -1000000 to 1000000 or missing, each name once in a block and no value `#default`, read into an
empty table; whether the rules of a block are satisfied is an input here:

- `isOptionReader`: if values stay and `cib-bootstrap-options` is named, as the scheduler and the controller do it, the options of
  the cluster are as documented. The documentation leaves open which of two other sets with one score counts;
- `attributes_distinct`, `isAttributeReader_overwrite`: the values of attributes are as documented if values stay and no two
  blocks have the same score, and in any case if values are replaced. Pacemaker replaces them for the `meta_attributes` of
  operations and the transient attributes of nodes, but not for the `instance_attributes` of a resource, of which alone the
  specification speaks;
- otherwise the model **can** fail to meet the specification. If values stay, the block that is listed last counts among those with
  equal scores, not the one listed first (`not_isAttributeReader`, `equalScores_lastListed`). If values are replaced, as the CIB
  manager does it, the bootstrap set gives way to any other (`not_isOptionReader`, `bootstrap_overwritten`).

The model has the design properties of this part. Of our expectations it meets that a block whose rule is not satisfied is as if it
were not there, and that values which change with time alone are read again by then, if the caller asks for that time
(`expect_valuesRechecked`, under the conditions of `expect_ruleRechecked`). It violates that a
block with a lower score does not change what one with a higher score says, by the value `#default` (`expect_lowerYields_violated`),
and that two readers have the same value for an option of the cluster (`expect_oneValue_violated`). None of these is a proved claim.

**Tested** (`python3 -I difftest/run.py rules`, as above; campaign `C-0265`, commit `a0c0f1e`, image `c3b9afde49ea`): with
`--seed 0 --count 100000`, 859,637 requests compared, those on conditions and whole rules among them, all in agreement; 10,108
requests outside the modeled subset skipped. Of blocks 108,531 were compared.
<!-- inv {"C-0265": {"params.seed": 0, "params.count": 100000, "result.compared": 859637, "result.disagree": 0, "result.skipped": 10108}} -->
The requests cover the documentation's examples, every pair of 15 scores (some of them cannot be read), three blocks that apply or
not with equal and other scores, every list of up to three of 9 names and values in a block, rules that change with time, and up to
six random blocks.

Suspected bugs of Pacemaker, found while the model was written. The model follows Pacemaker in the first three, so the test agrees on them; the others
are outside it:

- `findings/F-0051.md`: of blocks with the same score the one listed last counts (against the specification);
- `findings/F-0052.md`: where the CIB manager reads the options of the cluster, `enable-acl` among them, the bootstrap set gives way to
  any other (against the specification; fixed on upstream's development branch);
- `findings/F-0053.md`: the value `#default` removes what a block with a higher score, or an earlier source, says;
- `findings/F-0054.md`: the controller does not read its options again when a rule on the time changes them (by reading only);
- `findings/F-0055.md`: a date and time without an offset is read with the node's current offset, so that it is an hour off across a
  change to or from daylight saving time, and a time in the hour that the clocks repeat comes twice.

Not covered (as `out_of_scope` in `coverage/rules.json`): among others, which elements a caller reads one after the other, such as a
resource's own before `rsc_defaults`, and what an `id-ref` refers to.

### The placement of a resource (`lib/pacemaker/pcmk_sched_location.c` and others)

Modeled (`PcmkVerif.Model.Placement`): which node the scheduler chooses for a primitive resource when no other resource has a say in
it. That is: what location constraints are made of the configuration, with their rules and patterns; the scores that they, the health
of the nodes, the stickiness and the failures of the resource give each node; and the choice of a node. Further, how the fail counts of
a resource are found and when they expire, and where its meta-attributes come from. The state of the nodes, and the node where the resource is
active, are an input.

**Proved**, against the specification (`PcmkVerif.Spec.Placement`), of what the model makes of numbers and of whether a rule is
satisfied on a node. How it reads these from the texts of the configuration is not part of these theorems, and left to the differential test:

- `place_spec`: for every `node-health-strategy` but `custom`, the resource gets a node with the highest score among those on which it may
  run, and none only if there is no such node. This is for the inputs that the specification covers (`Valid`): nodes with different names;
  scores from -1000000 to 1000000; the attribute of each `score-attribute` on every node where its rule is satisfied; each constraint with
  `exclusive` discovery for some node; a stickiness and a threshold that are not negative; fewer than 1000000 failures where the threshold is
  0; and the resource active on one node at most, which is one of these. Left out as well, as the specification has no place for them, are
  the `score` that a node may have of its own in the configuration, and fencing that is enabled without a fence device. The
  specification allows more than one result where the documentation leaves it open, such as for equal scores;
- `place_not_spec`: for `custom` the model violates the specification. The documentation has that strategy not take the health of a node into
  account, but it keeps a resource off a node with a red health attribute;
- `effectiveFailures_spec`: failures expire as documented, all at once when `failure-timeout` has passed since the last one;
- `failureSum_spec`: the fail counts of a resource are added together as documented if its ID has no `.` (and no
  operation has an empty name);
  `failureSum_not_spec`: with one, the failures of another resource can count as well, those of `db-1` for `db.1`.

The model has the design properties of this area (`PcmkVerif.Proofs.PlacementDesign`, `PcmkVerif.Proofs.PlacementFailures`;
`limits` in `coverage/design/placement.json` says for which inputs each is shown). Of our expectations it meets that a resource is not
placed where a constraint gives `-INFINITY` (`expect_banned`; also outside the inputs of the specification, but not for a resource that is active
on several nodes, which the model leaves out), and, for the inputs of the specification, that it stays where it was
placed, that the loss of another node does not move it, and that one more preference for its node does not either (`expect_stays`,
`expect_loserIrrelevant`, `expect_preferenceKeeps`). It violates that in an opt-in cluster a resource is placed only where a constraint
names the node: a positive health enables a node as well (`expect_optIn_not`); without the health of nodes it is so,
for the inputs of the specification (`expect_optIn`). None of these is a proved claim.

**Tested** (`python3 -I difftest/run.py placement --harness DIR`, which has the scheduler of Pacemaker read a CIB for each request;
campaign `C-0266`, commit `2c2f01d`, image `c3b9afde49ea`): with `--seed 0 --count 100000`, 309,424 requests compared, all in
agreement; 1,127 requests outside the modeled subset skipped. Of placements 109,267 were compared (the node, the score and the mode of
discovery of each node, and the time of the next check), of fail counts 100,233 and of meta-attributes 99,924.
<!-- inv {"C-0266": {"params.seed": 0, "params.count": 100000, "result.compared": 309424, "result.disagree": 0, "result.skipped": 1127}} -->
The requests cover every pair of 19 scores for one node (some of them cannot be read), every role with every mode of discovery, every strategy of the
health of nodes with its colours, every pair of 6 states of two nodes with the resource on either or none, fail counts of other resources
and around the timeout, and random configurations of up to three nodes and four constraints. Some have values that the schema of the CIB refuses, which the
harness does not check. Where the resource is active, and that a node is unclean, the harness sets by hand; the other states come from the CIB. So there
are requests with a managed resource that is active on a node which is cleanly offline, which the scheduler never finds so in a CIB.

Suspected bugs of Pacemaker, found while the model was written. The model follows Pacemaker in each, so the test agrees on them:

- `findings/F-0056.md`: with the strategy `custom` the health of a node still bans resources (against the specification);
- `findings/F-0057.md`: the failures of `db-1` count for `db.1` (against the specification);
- `findings/F-0058.md`: in an opt-in cluster a positive health enables a node that no constraint names (against an expectation of ours; the
  documentation is not clear);
- `findings/F-0059.md`: of nodes with the same score, the current one and then the lesser name is chosen, not the one listed first (against one of
  two places of the documentation, which the specification leaves open);
- `findings/F-0060.md`: a constraint for the promoted role with `exclusive` discovery can keep a resource off every node, a promotable clone as well (clones are
  outside the model).

Two things that the documentation does not say, and that are no findings: a negative `resource-stickiness` has no effect, and a
`score-attribute` that a node does not have gives `-INFINITY` there.

Not covered (as `out_of_scope` in `coverage/placement.json`): among others, how the state of a node and the place of a resource are read
from the CIB, a resource that is active on several nodes, more than one resource, colocation, and anything but primitives on cluster nodes.

### CIB versions (`lib/cib/cib_ops.c`, `lib/common/patchset.c`)

Modeled (`PcmkVerif.Model.Cib.Version`): how the CIB manager reads the version attributes
`admin_epoch`, `epoch` and `num_updates` (`crm_element_value_int`, `cib_version_details`),
the version check of `cib_process_replace` on a replacement of the whole CIB, and the
version check of `xml_patch_version_check` as `xml_apply_patchset` makes it on a patchset
without changes. Not modeled: digests (the model of the copies below compares CIBs where
Pacemaker compares their digests), the body of a patchset, and replacing a section or by
XPath.

Modeled as well, explored within bounds and tested below
(`PcmkVerif.Model.Cib.Types`, `Node` and `Cluster`): the copies of the CIB that the CIB
managers of a cluster keep alike, as a transition system to be explored. Each node applies
every client's change (`cibadmin --modify`, `--replace`, and a daemon's request or transaction
that sets or removes several elements, which may need an element with a value and otherwise
does nothing or fails; explorations do not use them) itself, in the order corosync delivers it,
and counts its own version; the DC's join collects the nodes' versions and has the node with
the best one send its CIB to all (`sync_our_cib`); the primary requests digests and sends its
CIB to a node whose digest differs; a node writes its CIB to disk in a later step and starts
again from disk, without the status section but with the attributes of the element `cib` itself
(`have-quorum`, say; all but `dc-uuid`). The content of a CIB is abstracted to a map from elements of the
configuration and status sections, and those attributes, to values. Which controller is the DC, and
when it runs a full join, is over-approximated (any node of a part without a DC, after a change
of membership; when a part without a DC merges with one that has one, that DC may also carry on
and offer the nodes that appeared a join; and a DC may start an election again, as when a
client other than the cluster's daemons changes the nodes or status section, which explorations
do not use); the other CIB managers stop being primary in later steps of their own (upstream before
another node takes over, which only trace validation allows). A join
offered to a node that starts keeps the best offer of the last round, and is offered to that
node alone (on the change of membership) or to it and the DC again (on the node's request to
join; upstream both often happen in turn, and the model takes one of them; a DC may also offer
a join again to a node and to itself, or to itself alone, at any time while it runs a join, as
on another request to join, which explorations do not use); a join goes on without the nodes
that part from the DC; when the node of its best offer has left by the time it finalizes, or
the DC's CIB manager refuses as older the copy it asked for, the join starts again. The rest of
the join, other failures of a sync, a client's `cibadmin --modify` of a missing element without
`--allow-create`, and the arithmetic at `INT_MAX` are left out. The faults are partition,
merge, and crash with a later start.

**Specified** (`PcmkVerif.Spec.Cib`, from *Pacemaker Explained*, "CIB Properties": "the
cluster asks the node with the highest (`admin_epoch`, `epoch`, `num_updates`) tuple to
replace the configuration on all the nodes"; the fields are nonnegative integers, "32-bit
nonnegative integer value (0 to 2,147,483,647)" by "Configuration Value Types"). Our
reading, which the maintainer approved on the strength of its explanation (see "Who checks
what"): versions are ordered lexicographically in that order, and between valid versions
(every field in that range) the check of a replacement, by version alone, takes every
higher version and refuses every lower one. The documentation says nothing of the same
version, nor of what happens with fields beyond the range, and neither does the
specification.

Of the copies among the nodes (`PcmkVerif.Spec.Cib.Agreement` and `JoinHighest`, from the
same sentence and from the introduction: "The *CIB manager* (`pacemaker-based`) keeps the
CIB synchronized across the cluster"; for `Agreement` also from the note in *Pacemaker
Administration*: "Pacemaker immediately synchronizes changes to all active members of the
cluster"), also approved on the strength of its explanation:
once a cluster has settled, the running nodes of each part hold the same CIB, version and
content, the status section included; and the CIB that a node a join asked copies to all
nodes, as it is copied, is not lower than the CIB any node that can communicate with the DC
held when the DC asked for it, whether or not that node answered the join (less nodes that
part from the node asked in between).
Settled means that nothing more happens without a new request or fault, the CIB managers'
periodic comparison of the copies included. The documentation says "immediately" of changes
to the configuration, but not within what time or after which faults, nor at what moment "the highest tuple" is measured (an update some node had
applied when the DC asked comes before the request in corosync's order, so a node that only
lags behind in delivery does not count as older, unless it parts from the node asked in
between); which of the nodes with the highest tuple is
asked is left open, and so is a copy the DC makes of its own CIB, which it takes outside
corosync's order.

**Proved** (`PcmkVerif.Proofs.Cib`):

- `replaceCheck_spec`: the comparison of `cib_process_replace` satisfies the specification
  (`PcmkVerif.Spec.IsReplaceCheck`);
- `processReplace_spec`: so does the whole check, from the attributes written in decimal,
  for replacements without a digest (the documented range of a field is that of a C `int`
  from 0 up);
- beyond the documentation: a replacement with the same version is applied
  (`replaceCheck_same`); a field beyond the documented range reads as -1, so that a node
  at (0, 0, 0) refuses a replacement at (0, 2147483648, 0) and a node at (0, 2147483648,
  0) takes one at (0, 0, 5) (`processReplace_beyond_range`; the differential tests include
  such fields, and Pacemaker agrees with the model on them; `findings/F-0011.md`); when
  `num_updates` of the current version is not `INT_MAX`, a patchset passes the version
  check exactly when its version of deletions is the current version and some field of its
  version of additions is greater than that of deletions (`patchVersionCheck_ok_iff`). The
  current version reads absent and negative fields as 0, an absent version of deletions is
  the current version, and an absent version of additions is the current version with
  `num_updates` one higher. This is not the lexicographic order: a patchset that lowers
  `epoch` from 5 to 4 and raises `num_updates` passes. When `num_updates` is `INT_MAX` the
  model gives no answer (`patchVersionCheck_overflow`), because the C code computes
  `num_updates + 1` in a signed `int` on every check;
- of the steps of the model of the copies, in its arithmetic, which does not overflow (so
  not at `INT_MAX`, `findings/F-0011.md`): `cibadmin --modify` and `--replace`, and a daemon's
  request or transaction, leave a node's CIB as it was or raise its version lexicographically
  (`applyModify_version`, `applyClientReplace_version`, `applyPatch_version`,
  `applyTransaction_version`), and a copy of a CIB that
  replaces a node's is taken, with its own version and content, exactly when the check of
  `cib_process_replace` finds it no older (`processCopy_cib`);
- of the checks that the explorations of the copies are to make
  (`PcmkVerif.Model.Cib.Properties`): where the check of agreement holds, every part of the
  state that the rounds of digests described below lead to satisfies `Spec.Cib.Agreement`
  (`agreementB_sound`; from a settled state that is the state itself,
  `repaired_of_settledB`), and where the check of a join's
  request holds, the request satisfies `Spec.Cib.JoinHighest` (`joinHighestB_sound`, for
  versions without negative fields, which the model's steps do not produce: it takes the
  versions of the specification as the model holds them). The check of agreement is made,
  from every state in which nothing is on its way, no node is unjoined and no join is
  unfinished, of the state that rounds of the primaries' digests lead to (one round after
  another while a round changes a copy, at most one more than the number of nodes; a state
  still changing after that is not checked, nor is a cluster whose copies would keep
  changing at every round), since the budget of pings of an exploration may no
  longer allow them; each round is a run of the model (`pingRound_reaches`,
  `repair_rounds`). That state counts as settled when one more round changes no copy, or does
  not come to rest within its steps (so that it is checked rather than passed over).
  Settledness is a parameter of `Spec.Cib.Snapshot` (a statement about a snapshot that is
  never settled holds trivially); that this check of it matches the specification's account
  of a settled cluster is our argument, not a theorem.

**Explored** (`python3 -I explore/run.py cib`, commit `8cd9ce9`; every exploration complete,
none stopped by its limit of states). The bounds have 1 element of the configuration and 1 of
the status section; a delay of messages is part of every run; the number of a step at which
`join-highest` applies counts the copies that a node other than the DC made at a join's
request. Both checks above hold in every state reachable within each of these bounds:

- C-0090: 3 nodes, 1 client change, 1 round of pings, 1 partition (and the merge after it),
  depth 12: 6,871,266 states, agreement checked in 37 settled ones, the highest CIB at a join
  in 646 steps.
  <!-- inv {"C-0090": {"params.bounds.nodes": 3, "params.bounds.modifies": 1, "params.bounds.pings": 1, "params.bounds.depth": 12, "params.bounds.faults.partition": 1, "result.states": 6871266, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 37, "result.applicable.join-highest": 646}} -->
- C-0092: 3 nodes, 1 client change, no pings, 1 crash and restart, depth 12: 911,790
  states, agreement checked in 80 settled ones, the highest CIB at a join in 922 steps.
  <!-- inv {"C-0092": {"params.bounds.nodes": 3, "params.bounds.modifies": 1, "params.bounds.pings": 0, "params.bounds.depth": 12, "params.bounds.faults.crash-reboot": 1, "result.states": 911790, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 80, "result.applicable.join-highest": 922}} -->

With 2 nodes and depth 14 they do not hold. The shortest counterexample of each property was
read and triaged; the other violations were not read one by one.

- C-0091: 1 client change, 1 round of pings, 1 partition: 740,231 states, 2 violations, of
  agreement only (`findings/F-0013.md`).
  <!-- inv {"C-0091": {"params.bounds.nodes": 2, "params.bounds.modifies": 1, "params.bounds.pings": 1, "params.bounds.depth": 14, "params.bounds.faults.partition": 1, "result.states": 740231, "result.complete": true, "result.violations": 2, "result.applicable.agreement": 85, "result.applicable.join-highest": 573}} -->
- C-0093: 2 client changes, no pings, 1 crash and restart: 1,585,561 states, 65 violations, of
  both properties (`findings/F-0012.md`, `findings/F-0013.md`).
  <!-- inv {"C-0093": {"params.bounds.nodes": 2, "params.bounds.modifies": 2, "params.bounds.pings": 0, "params.bounds.depth": 14, "params.bounds.faults.crash-reboot": 1, "result.states": 1585561, "result.complete": true, "result.violations": 65, "result.applicable.agreement": 541, "result.applicable.join-highest": 5368}} -->
- C-0094: 2 client changes, no pings, 1 partition: 1,014,792 states, 9 violations, of both
  properties (the same findings).
  <!-- inv {"C-0094": {"params.bounds.nodes": 2, "params.bounds.modifies": 2, "params.bounds.pings": 0, "params.bounds.depth": 14, "params.bounds.faults.partition": 1, "result.states": 1014792, "result.complete": true, "result.violations": 9, "result.applicable.agreement": 142, "result.applicable.join-highest": 1693}} -->

In `findings/F-0012.md` the DC offers a join to one node alone, which restarted from an older
disk or was parted from the DC, and asks that node for its CIB (also seen on the test bed;
upstream's development branch has since fixed it when that CIB is older than the DC's own). In
`findings/F-0013.md` a DC that lost a change syncs its older CIB, which its peers reject, and
its pings cannot repair the difference (it needs a peer that answers the join from before a
change it was already sent; the finding says when that can happen).

Earlier versions of the model gave other results. C-0082 (the bounds of C-0091) and C-0084
(those of C-0090) found no violation, as every merge ended in an election there; C-0083,
C-0086 and C-0087 are superseded by C-0092 and C-0093.

No exploration was seen to reach the path of `findings/F-0010.md` to copies that stay apart. The
model's tests (`tests/lean/CibCheck.lean`) replay two such runs, of 36 steps with three nodes and of
24 with two; neither is known to be the shortest. Its first part, a copy that undoes a change on one
node, was found by exploration ("Expected properties" above). The bounds are small: one or two client
changes, at most three nodes, and runs of 12 to 14 steps, so a join, a fault and a change
fit in one run only in few orders.

**Tested** (`python3 -I difftest/run.py cib`, harness `oracle/harness/cib.c` linked with
Pacemaker 2.1.11's libcrmcommon and libcib; campaign `C-0081`): with `--seed 0 --count
100000`, 195,812 requests compared, all in agreement; 8,451 requests skipped, all of the
check of a patchset (the overflow at `INT_MAX`, and format 1 patchsets that pass the check,
whose body is not modeled). <!-- inv {"C-0081": {"params.seed": 0, "params.count": 100000,
"result.compared": 195812, "result.disagree": 0, "result.skipped": 8451}} --> The requests
cover every pair of versions of a replacement with fields from 0 to 2, attribute values
around what `crm_element_value_int` reads (absent, empty, negative, the bounds of `int` and
`long long`, trailing text, no digits) in every field, patchsets of every format (absent,
1, 2, unknown, invalid) with their versions absent or present, and random versions that
differ in one field, often by one. The harness puts the versions where Pacemaker looks for
them, so which element of a patchset Pacemaker reads them from is not compared, only what
it reads; and since format 1 patchsets that pass the check are skipped, the comparison
cannot tell format 1 from format 2 among the patchsets that pass.

**Tested** as well (the same command and harness; campaign `C-0139`, commit `6277955`, image
`c3b9afde49ea`, which makes the comparison above again, with other random requests): what
sequences of one to four requests make of the content of a CIB, in two readings of it as a map
(`cib_elements`: an element is a key and one attribute its value; `cib_attributes`: the element and
its attribute are two keys, as trace validation reads a CIB). With `--seed 0 --count 100000`,
94,237 and 94,976 sequences compared, all in agreement; 7,777 and 7,458 skipped.
<!-- inv {"C-0139": {"params.seed": 0, "params.count": 100000,
"result.by_target.cib/cib_elements.compared": 94237,
"result.by_target.cib/cib_attributes.compared": 94976,
"result.by_target.cib/cib_elements.skipped": 7777,
"result.by_target.cib/cib_attributes.skipped": 7458, "result.disagree": 0}} -->
After each request, its result (done, refused as older, or an element missing), the content, the
version, and whether libcib takes the request for a change of the configuration (not for a
replacement) are compared. The requests set, create and remove elements, alone, several at once
or in a transaction, set attributes of `cib`, update an element that has to be there, remove one if
its attribute has a value, and replace the whole CIB. What this does not show:

- the commit of a transaction is not Pacemaker's code: the daemon's loop over the requests
  (`based_commit_transaction`) is in no library, so the harness has its own; `cib_perform_op`,
  which applies each request and the whole, is libcib's;
- the order of the elements is not compared, and sequences in which it matters to the version are
  skipped: a transaction or replacement that moves elements, and one that succeeds after a refused
  replacement (`findings/F-0014.md`). The counting is tested up to `INT_MAX`; no request passes it;
- replacements are those of a client, which count the version, not the copies of a join, which
  keep theirs;
- the CIBs are made up, with flat sections, small numbers of elements and no schema
  (`validate-with="none"`). Access control, requests that fail within a transaction, a request that
  both sets and removes, digests and the write to disk do not occur, nor do the attributes that
  record who made the last change, and when (`cib_no_mtime`).

**Tested** also, by trace validation (`testbed/validate.py --model cib`, commit `ba644c6`,
image `c3b9afde49ea`): the model of the copies has the traces of these 25 runs among its
behaviours. In this campaign and in all those of this section up to `C-0118`, the CIBs were compared
by their versions, not their contents.

- `cib-faults` (commands that change the CIB from every node; in each run a partition, a crash
  that keeps the disk, a hang, a delay and a kill of the attribute manager, with fencing): 10 of
  10 runs accepted. In every run nodes restart from the CIB on their disk, whose writes the
  trace shows.
  <!-- inv {"C-0095": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->

- `cib-partitions` (the same commands; two partitions, a delay and a kill of the attribute
  manager, which this model does not have, in each run; fencing disabled, so no node restarts):
  5 of 5.
  <!-- inv {"C-0097": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `cib-merge-sync-stop` (the stop of a CIB manager after a merge that opens the window of
  `findings/F-0010.md`; no node restarts): 10 of 10.
  <!-- inv {"C-0096": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->

The ten runs of `cib-faults` were made at commit `8cd9ce9` with seeds fixed beforehand (5900 to
5909), but the model and the reducer that accept them all are later, and were changed because of
them. As they were when the runs were made, 6 were accepted. The validation of seed 5904 ended
without a verdict at 200,000 configurations: a DC had finalized a join without a node that had
just started, whose controller did not run yet, which the model did not allow. Seeds 5905 to 5907
were unsupported: an update failed on the only node that processed it, just after that node had
started. Both changes make the validation weaker (see `PcmkVerif.Model.Cib.Trace`), so these ten
runs are not a test of the present model on runs it had not seen. Six runs of the scenario while
it was being written (seeds 5700 to 5705) had been used to correct the model before.

Ten more runs of `cib-faults`, made afterwards with new seeds (5910 to 5919) and validated at
`ba644c6` with nothing changed for them, are such a test, and only 5 were accepted (seeds 5910,
5911, 5914, 5916 and 5918). None was rejected, but 5 have no verdict. A campaign of trace
validation could not hold such runs at that time, so these ten are not recorded as one. The five:

- seed 5912 ended without one at 200,000 configurations: an update changed the version of a
  node's CIB between its answer to the join and the DC's acceptance, so the DC asked another
  node for its CIB than the model did, which then took the version at the acceptance;
- seed 5917 ended without one, too, as the search took an update and the acceptance of an offer,
  logged a millisecond apart on two nodes, in the wrong order and did not come back to it. With
  the time of that acceptance moved by a millisecond, which leaves only the right order, the trace
  is accepted, so the model has a run with these observations and that one time moved;
- seed 5919 ended without one after a node sent its CIB to all: the trace does not show when the
  node took that copy, and where the search got furthest it had not taken it before updates that
  the node sent later;
- seeds 5913 and 5915 are unsupported: an update failed on one node and the others do not show
  which element it needs, and an update's number occurs both before and after a restart.

So the validator took 5 of these 10 runs, which it was not adapted to, and the claim above is about
the 25 runs listed, not about the scenario.

The validator was then changed because of these five runs: a node's answer to a join is a step of
its own, which reads the version, apart from the DC's acceptance (seed 5912), and its place among
the other steps of that node fixes the order that the search missed in seed 5917; the search puts off
requests that would overtake a copy that their sender had to send before them; and the reducer takes
the two forms of failed and lost updates of seeds 5913 and 5915. At commit `5086748` it accepts all
ten runs and the 25 above (campaigns C-0105 to C-0107), which says nothing about runs it had not seen.
<!-- inv {"C-0105": {"params.runs": 20, "result.accepted": 20, "result.rejected": 0}, "C-0106": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}, "C-0107": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->

For that, ten more runs of `cib-faults` were made at `5086748` with new seeds, fixed beforehand (5920
to 5929), and validated at the same commit, with nothing changed for them. 8 were accepted (all but
5926 and 5927), none was rejected, and 2 have no verdict. Campaign C-0108 is the same validation of
the same logs repeated at `2c056bd`, once a campaign could hold runs without a verdict, with the same
result for every run. The model, the search and the reducer of these traces had not changed since
`5086748`; new were only a check of the node numbers in a trace and how `validate.py` handles and
records the results.
<!-- inv {"C-0108": {"params.runs": 10, "result.accepted": 8, "result.rejected": 0}} -->
The two without a verdict:

- seed 5926 ended without one at 200,000 configurations. Where the search got furthest, one node had
  just restarted, and another had not taken the copy that the DC had sent to it alone after a
  ping. The two CIBs then differed only in the order of their elements: Pacemaker's digest covers
  that order, but the model leaves it out, so its two CIBs were equal there and its DC sent no copy;
- seed 5927 is unsupported: an update failed on a node that had just restarted, and on the others
  it succeeded without changing their CIBs, so their logs do not show which element it needs.

So of the runs of this scenario that the validator had not seen, it took 5 of 10 before these changes
and 8 of 10 after them (for ten later ones, see below).

These ten runs and those of `cib-partitions` and `cib-merge-sync-stop` were validated again at
commit `b838074`, which counts the transitions that a witness takes (campaigns `C-0116` to
`C-0118`), with the same result for every run (seed 5926 also without a verdict at 300,000
configurations). The 23 accepted runs took 16 of the model's 19 kinds of transitions. `modify`
and `replace` stand for the clients of an exploration, and no trace has them. No witness took
`demote`, a controller telling its CIB manager that it is no longer the DC. It did happen: the
logs show it (`We are now in R/O mode`) 20 times, in all 15 runs of `cib-partitions` and
`cib-merge-sync-stop`. But the reducer left that line out then, and the witnesses explain the
runs without it, so these campaigns do not test what the model says of it. Nor did the reducer
then read the line of a DC whose sync failed.
<!-- inv {"C-0116": {"params.runs": 5, "result.accepted": 5, "result.transitions.demote.steps": 0}, "C-0117": {"params.runs": 10, "result.accepted": 8, "result.rejected": 0, "result.transitions.demote.steps": 0}, "C-0118": {"params.runs": 10, "result.accepted": 10, "result.transitions.demote.steps": 0}} -->

These 25 runs (those of `C-0116` to `C-0118`) were validated once more at commit `be8ba99`, with
the contents of the CIBs compared, and with the lines of a primary that steps down and of a DC
whose sync failed (campaigns `C-0126` to `C-0128`). Every run got the same result: 23 accepted,
seed 5926 without a verdict at 300,000 configurations, seed 5927 unsupported. In the accepted
runs the nodes logged changes with 40,780 of the 56,405 updates that they processed and with 55
of the 449 copies that they took; with the others they logged no change that is compared (the
order of elements is not). The witnesses now take `demote` in the 15 runs of `cib-partitions`
and `cib-merge-sync-stop`, 20 times, once for each line, and so 17 of the 19 kinds. A failed
sync shows in 4 of the runs of `cib-faults` (seeds 5921, 5922, 5924 and 5925). The new
observations were written with some of these runs, so this says nothing about runs that the
validator had not seen. They found one error of the model, corrected in `861274a`: a node that
restarted lost the attributes of the element `cib`, such as `have-quorum`, which its disk keeps.
<!-- inv {"C-0126": {"params.runs": 5, "result.accepted": 5, "result.transitions.demote.steps": 10}, "C-0127": {"params.runs": 10, "result.accepted": 8, "result.rejected": 0, "result.transitions.demote.steps": 0}, "C-0128": {"params.runs": 10, "result.accepted": 10, "result.transitions.demote.steps": 10}} -->

At commit `0a3e8fb` every run got the same result again (campaigns `C-0136` to `C-0138`), and the
witnesses were judged by the properties of the model. `agreement` and `converges` are violated in
one run of `cib-partitions` (seed 5813) and three of `cib-merge-sync-stop` (seeds 650, 654 and
656); `not-rolled-back` in one of `cib-partitions` (seed 5814), one of `cib-faults` (seed 5920)
and seven of `cib-merge-sync-stop`; and `join-highest` in four of `cib-faults` (seeds 5921, 5922,
5924 and 5925). The external checks had failed in these runs of `cib-faults` and
`cib-merge-sync-stop`, and had been triaged to F-0012 in the four and to F-0010 in the others
("The cluster on the test bed"); seeds 5813 and 5814 are the two of `cib-partitions` in which one
node took a copy that its peers refused as older (F-0010, below). We did not read the violations
one by one.
<!-- inv {"C-0136": {"result.accepted": 5, "result.properties.agreement.violated": [5813], "result.properties.converges.violated": [5813], "result.properties.not-rolled-back.violated": [5814]}, "C-0137": {"result.accepted": 8, "result.properties.join-highest.violated": [5921, 5922, 5924, 5925], "result.properties.not-rolled-back.violated": [5920]}, "C-0138": {"result.accepted": 10, "result.properties.agreement.violated": [650, 654, 656], "result.properties.converges.violated": [650, 654, 656], "result.properties.not-rolled-back.violated": [651, 652, 653, 655, 656, 657, 658]}} -->

The two causes were then found, and the validation was changed for them:

- in seed 5926, one is the order of the elements: when node2 took the copy of the DC, it logged six
  moves of elements and no other change. Trace validation now takes the line of the DC on different
  digests as an observation, and lets its CIBs differ in their order there. The other came to light
  only with that: before a crash node2 had written its CIB to disk again with the same version, but
  another `have-quorum`, which the search did not try. The reducer now tells the search when such
  writes happened;
- in seed 5927, the driver's record of its commands names the element: the one that `crm_attribute`
  was setting for a node at that time. The reducer now takes it from there.

The digests that the CIB managers send to the DC's are observations too: two CIBs with the same
digest have to be equal in the model, but for what a digest leaves out. Different digests say
nothing of the contents, as the order may be the reason. The traces of the 25 runs have 131 such
answers, and one line on different digests (seed 5926). The logs have more, as a trace ends with the
driver's activity: among them a second such line, in seed 5814, after which the node that took the
copy logged two moves of elements and no other change.

At commit `a950043` all 25 runs are accepted (campaigns `C-0142` to `C-0144`). As the validation was
changed for seeds 5926 and 5927, this says nothing about runs that it had not seen; and only seed
5926 needs the CIBs to differ in their order, so nothing else tests that step.

<!-- inv {"C-0142": {"result.accepted": 5, "result.properties.agreement.violated": [5813], "result.properties.converges.violated": [5813], "result.properties.join-highest.violated": [], "result.properties.not-rolled-back.violated": [5814]}, "C-0143": {"result.accepted": 10, "result.rejected": 0, "result.properties.agreement.violated": [5926], "result.properties.converges.violated": [5926], "result.properties.join-highest.violated": [5921, 5922, 5924, 5925], "result.properties.not-rolled-back.violated": [5920, 5926]}, "C-0144": {"result.accepted": 10, "result.properties.agreement.violated": [650, 654, 656], "result.properties.converges.violated": [650, 654, 656], "result.properties.join-highest.violated": [], "result.properties.not-rolled-back.violated": [651, 652, 653, 655, 656, 657, 658]}} -->

For that, ten more runs of `cib-faults` were made at `a950043` with new seeds, fixed beforehand
(5930 to 5939), and validated at the same commit with nothing changed for them: all ten were
accepted (campaign `C-0141`), with at most 300,000 configurations. Nine took between 47,000 and
56,000, but seed 5938 took 226,339, so it would have had no verdict with the limit of 200,000 used
for the ten runs before. Their traces have 67 answers with digests and no line on different ones. So
of the runs of this scenario that the validator had not seen, it took 5 of 10, then 8 of 10, then 10
of 10 (9 with the earlier limit). The numbers are small: another run may still end without a
verdict.

<!-- inv {"C-0141": {"params.runs": 10, "params.max_configs": 300000, "result.accepted": 10, "result.rejected": 0, "result.properties.agreement.violated": [5939], "result.properties.converges.violated": [5939], "result.properties.join-highest.violated": [5930, 5931, 5932, 5934, 5937], "result.properties.not-rolled-back.violated": [5939]}} -->

The witnesses of these ten violate `join-highest` in the five runs in which the external checks
found F-0012 (seeds 5930, 5931, 5932, 5934 and 5937), and `agreement`, `converges` and
`not-rolled-back` in seed 5939, one of the three with F-0010 ("The cluster on the test bed"). The
violations in seed 5939 begin where the log shows node3 without updates that the others have. In the
25 runs the properties are violated as before, and in seed 5926, which had no witness then,
`agreement`, `converges` and `not-rolled-back` are, a run with F-0010 as well.

So the model has runs in which a copy that lacks updates ordered before it replaces a node's
CIB while its peers reject it, as F-0010 describes: this happened in every run of
`cib-merge-sync-stop` and in 2 of `cib-partitions` (seeds 5813 and 5814). The runs of these
two scenarios were made at commit `2b49391`, with seeds not used before. The model, the reducer
and the search had been corrected with other runs of the same scenarios. One run (seed 5813)
still reached the limit of 200,000 configurations at that commit; the order in which the search
tries splits was changed for it (`Config.turn`), nothing else, and all 15 were accepted at
`7985989` (campaigns C-0088 and C-0089). C-0096 and C-0097 validated the same runs again, after
the model was changed for runs with restarts.

An accepted run need not pass the test bed's external checks: besides these failures of
`cib-replace-split`, seed 5811 failed `exclusive`, as can happen without fencing, and seed 5814
failed `wait-local` (`findings/F-0004.md`).

An acceptance is replayed, but a missing one says little. In a trial at commit `7985989`, seven
changes each to the trace of a run of `cib-merge-sync-stop` (seed 642) and to the first 1,201
observations of one of `cib-partitions` (seed 5801), a version raised or an observation removed,
all ended without a verdict at 40,000 configurations: none was accepted, and none rejected. The
intact traces were accepted within 17,669 and 13,672. So a trace without a verdict has to be
triaged by hand like a rejected one. This trial is no campaign.

A trial with `testbed/perturb.py` (described with the attribute manager's validation above) at commit `d569ca0` gave a similar picture: most
changed traces ended without a verdict. Of 66
changes to the trace of the run of `cib-merge-sync-stop` with seed 650, up to three for each change and kind of
observation, with a limit of 70,532 configurations (four times what the intact trace took), 6 were
rejected, 54 reached the limit and 6 were accepted. Of 28 changes to that of `cib-faults` with seed 5920,
one for each change and kind, with a limit of 111,398 (twice what the intact trace took), 3 were rejected, 23 reached
the limit and 2 were accepted. Of the 49 altered traces, 4 were rejected and 45 reached the
limit; none was accepted within it. The 8 accepted ones had
lost a line that the model can do without: a write to disk (4), which it may leave out; a node
taking over as DC once more (3), one election fewer; and the DC's acceptance of a node's offer
in the first join (1), which the model takes for a node whose controller started later. So the
validation of the CIB managers rarely refutes a changed trace within such limits.

Comparing the contents did not change that. At commit `be8ba99` the same 94 changes got the same
verdicts, and of 8 of new kinds none was rejected: the 7 that alter a value among the changes
that a node logged reached the limit, and the trace of seed 650 without the line of a primary that
steps down was accepted: the node then stays the primary in the model, and nothing else in the
trace contradicts that.

Nor did comparing the digests. At commit `a950043`, of 80 changes to the trace of seed 650, with a
limit of 56,412 configurations, 9 were rejected, 62 reached the limit and 9 were accepted; of 34 to
that of seed 5920, with a limit of 101,092, 3 were rejected, 19 reached the limit, 8 had no answer
within 300 seconds and 4 were accepted. Of the 9 answers with a digest that were altered, 8 reached
the limit. The other was accepted: the change gave the only digest in the trace of seed 5920 another
number, which leaves nothing to compare it with. The other accepted changes had lost a line that the
model can do without, among them the 3 answers with digests.

Errors put into the model (`testbed/mutate.py`, also described above) were rarely noticed either. At
commit `3c4dbf7`, 14 errors (`trace/mutants/cib.json`) were tried on the runs of
`cib-merge-sync-stop` with seed 650, `cib-partitions` with seed 5810 and `cib-faults` with seed
5920, with four times the configurations that the unchanged model took, and at most 200,000, as the
limit: 2 were rejected with at least one run (an unchanged update that counts, and a DC that does
not win ties between equal offers), 8 reached the limit with at least one run, and 4 were accepted
with all three. Seven of the twelve that were not rejected, the 4 accepted ones among them, were
then tried on further runs of `cib-faults`: seeds 5901, 5907, 5914 and 5921, chosen because nodes
refuse a copy of the CIB there (`findings/F-0012.md`, `findings/F-0014.md`), which three of the
seven errors are about, and, for the error in the exchange of digests (`ping-ignores-changes`),
5923, 5925 and 5928, whose witnesses use it. None was rejected, but of the 4 accepted ones 3 now
reached the limit:

- `transaction-not-written` (with seeds 5907 and 5914), `no-false-moves` (5907, 5914 and 5921) and
  `ping-ignores-changes` (5925). So these runs may need the part of the model that the error
  changes: within the limit, the search found no run of the changed model that explains them.
- `refused-sync-goes-on` was accepted with every run. With it, the witnesses for the four seeds with
  a refused copy let the DC start its election again once (`reelect`), which the unchanged model's
  do not: trace validation allows that at any time, up to a number of times (`Bounds.reelections`),
  and it has the effect that the error leaves out. So the validation of that commit could not tell
  whether the model has this step right.

At commit `be8ba99`, where the validation also reads the line of a DC whose sync failed, the four
seeds with a refused copy no longer accept `refused-sync-goes-on`: all four reach the limit (at most
200,000 configurations). That is no rejection either, and the three runs without such a copy still
accept it. On those three runs, the other 13 errors came out as before, counted as above. Two
errors were added since then. `start-drops-cib-attributes`, which the model had until `861274a`,
reached the limit with five of the seven runs and was accepted with the other two (seeds 650 and
5810). `copy-leaves-status`, a copy that does not replace the status section, was tried on the
first three only: it reached the limit with two, and had no answer within 1,200 seconds with the
third (seed 5810). None of the runs rejected either of them.

At commit `a950043` three errors in the exchange of digests were tried on the runs with seeds 650,
5810, 5920, 5925 and 5926, with four times the configurations that the unchanged model took, at most
200,000, and 300 seconds as the limits. `ping-ignores-changes` had no verdict with any of them: it
reached the limit with seed 650 and had no answer in time with the others. `ping-always-copies`, a
copy also when the CIBs are equal, had none with three and was accepted with seeds 5920 and 5925.
`ping-compares-versions`, which sends a copy only when the versions differ, was accepted with all
five, with as many configurations as the unchanged model took. So no run shows that a primary sends
a copy to a node with the same version and another content; in seed 5926 the model takes the copy
for one of another order. That step rests on our reading of the code alone.

The four errors that the model once had (corrected in `f1eb045`, `9bb98ed`, `d1ecc47` and
`861274a`) are among those without a verdict. A missing verdict is thus the usual sign of an
error in this model, not a rejection, and is to be triaged as one; an acceptance of a run tells
something only about the steps that the run needs.

Suspected bug of Pacemaker (`findings/F-0011.md`): the documentation gives the version
fields the range of a 32-bit nonnegative integer, but does not say what happens when a
field at the maximum, `INT_MAX`, is to be incremented. Three places add one without
checking: the check of a patchset's version above, the advance of the version on every
update (`xml_create_patchset`), and `update_counter`. That is signed overflow, undefined
behaviour in C; UBSan reports it in the check of a patchset when the harness runs against
the sanitizer build, and in all three places on the test bed (`C-0145`), where the field wrapped
around. A negative `num_updates` stays, and the CIB then no longer conforms to its schema; an
overflow of `epoch` or `admin_epoch` is refused with the change that causes it. A CIB with a
negative field, or one beyond the range, which is not rejected but read as -1
(`processReplace_beyond_range` above), counts as older than it is.

Not covered (as `out_of_scope` in `coverage/cib.json`): digests and the body of a patchset,
format 1 patchsets that pass the check, patchsets applied without the version check,
`num_updates` at `INT_MAX` in the check of a patchset, strings that are not ASCII or contain
NUL, replacing a section or by XPath, the legacy mode of the CIB managers, a crash of a CIB
manager or a controller alone, and, in the trace validation, the contents of the CIBs beyond
their versions (in the campaigns up to `C-0118`) and the order of their elements.

### The DC of a cluster (`daemons/controld/`)

**Specified** (`PcmkVerif.Spec.Controld`), of a part of the cluster that can communicate, once it has
settled; our reading, which the maintainer approved on the strength of its explanation (see "Who
checks what"):

- `OneDc`: exactly one of its running controllers is the DC (*Pacemaker Administration*: "At any
  given time, one node in a Pacemaker cluster will be elected DC");
- `DcRecorded`: the CIB of each of its nodes names that DC (*Pacemaker Explained*, `dc-uuid`:
  "Node ID of the cluster's current designated controller (DC)");
- `LongestRunning`: none of its controllers has been running longer than the DC's (*Pacemaker
  Administration*: "Pacemaker ensures that the longest-running node is the cluster's DC").

And of what the DC orders and what is recorded of it, approved in the same way; all four quote *Pacemaker
Explained*, and their docstrings say what they read into it:

- `SilenceFails`: the DC considers an action failed for which it got no response within the action's
  timeout and `cluster-delay` together;
- `ProbedFirst`: on a node that first starts, a resource is probed before anything else is done with it
  there, unless probes are turned off (guest nodes are meant too, though it can happen that the cluster
  starts a resource without a probe on a guest that it has just started);
- `HistoryTellsLast`: when nothing is under way, the entry with the highest `call-id` in the history of
  a resource is the action that was executed last since the history was cleared, where a repeated check
  counts from its first run and cancelled ones, and those whose failure was cleared, are left out;
- `FailedStopHolds`: with the default `on-fail` and `requires`, a resource that is meant to run on one
  node at a time, other than a fence device, and failed to stop on a node is not started elsewhere
  before the node is fenced or the resource is known to be stopped there; with fencing disabled, also
  once the node has left the cluster or does not respond.

Functions decide these four on the states and steps of the model with a resource, and theorems relate them
to the statements (`PcmkVerif.Proofs.ControldCluster`). The explorations are below; none of the four is tested.
That the model probes first and holds a resource after a failed stop comes from its scheduler, which is
ours, so it says nothing of Pacemaker's. They were written after the C code of the transitions had been read, so they do not come from ignorance of it.

And of the fencing that comes before a start, approved in the same way, of cluster nodes only (*Pacemaker
Explained*, `requires`):

- `FencedFirst`: before a resource that requires fencing is started, every node that was lost, on which a resource
  failed to stop, or that was not seen since the cluster started (unless `startup-fencing` is false) has been
  fenced, and the partition has quorum unless `no-quorum-policy` is `ignore` or `freeze`. This is meant also of a
  node on which the resource never ran.

A function decides it on the starts that a DC of the model orders with `Bounds.fencing`, for the nodes that the DC had to
have fenced as far as it knew when its transition was made, and a theorem relates that to the statement, where quorum is
taken for given, as the scheduler is ours. The explorations with fencing below found it kept within their bounds, but runs that violate it are replayed
(`tests/lean/ControldClusterCheck.lean`), and nothing compares it with Pacemaker. It was written after the C
code of the controllers on fencing had been read.

And of what clients ask for, approved in the same way, of cluster nodes only. They were written after the C code
had been read for these requests. Functions decide `ErasedRechecked` and `StandbyEmpty` on the states of the
model with a resource, and `RemovedGone` on those without one, and theorems relate them to the statements. The explorations are below;
none of the three is proved or tested:

- `StandbyEmpty`: once the cluster has nothing left to do, the only resources that are active on a node in
  standby, as far as the DC knows, are those that are unmanaged, failed to stop or have to wait for another one, unless the node still
  has to be fenced (*Pacemaker Administration*: "A cluster node in standby mode will not run resources");
- `ErasedRechecked`: after the history of a resource on a node was erased, an operation on it there has ended
  by the time the cluster has nothing left to do, if the node stays up and does not have to be fenced, the
  resource stays configured, and checks there are not turned off (`crm_resource`, `--refresh`: "Delete resource's history
  (including failures) so its current state is rechecked"), but not that nothing is started before that;
- `RemovedGone`: a stopped node that was taken out of Corosync's configuration, and of whose removal a client
  was told that it succeeded, is neither among the nodes of the CIB nor known to a controller of the part (`crm_node`,
  `--remove`), but not that it stays away. In the model, only a change of the CIB that fails can violate it: one
  that does not fail is the same step as the client being told, and every controller that handles the message
  forgets the node, which is down, and does not learn of it again.

`OneDc` and `LongestRunning` were drafted before the C code of the controllers was read for them,
though that the election compares processor time was known from the attribute manager, which uses
the same code; `DcRecorded` was added afterwards. The statements say nothing of a cluster that never
settles. Nothing here specifies the election or the join themselves: not that they end, nor which
nodes the DC takes in. Of the join, only the version of the CIB that it copies is specified
(`PcmkVerif.Spec.Cib.JoinHighest`).

**Modeled** (`PcmkVerif.Model.Controld`): the controllers in the election and the join, with the
faults of `PcmkVerif.Model.Controld.Cluster`. "Approximations of the models" lists what is left out.

**Explored** at commit `da32ee9`: the three statements, the expected properties `expectOneDc` and
`expectAllCounted`, something of `expectSettles` (`settles`: see "Expected properties"), and that no
controller reads a transition graph that is not there (`graph-present`). In all of these
explorations a change of the membership comes to a controller right after that of the process group
(`joint_views`), though Pacemaker learns of them from two connections. "All states" are those of
the model within the faults named, and "settled" is the number of states with a settled part, the only ones
of which the first five properties say anything:

| Campaigns | Nodes, start | Faults | States | Settled | Violated |
|---|---|---|---|---|---|
| `C-0146`, `C-0147` | 2, settled | 1 partition | 95,983 (all) | 138 | `LongestRunning` (42 steps) |
| `C-0148`, `C-0149` | 2, before the start | none | 2,975 (all) | 12 | `LongestRunning` (36 steps) |
| `C-0150` | 2, settled | 1 controller dies | 43,824 (all) | 22 | none |
| `C-0151` | 2, settled | 1 node crashes and boots | 705,332 (all) | 346 | none |
| `C-0152` | 3, settled | 1 partition | 1,449,115 (to a depth of 12 steps) | 7,137 | none |
| `C-0153`, `C-0154` | 2, before the start | 1 failure of the CIB manager | 89,113 (to a depth of 600 steps) | 44 | `expectAllCounted`, `expectOneDc` (54 steps), `settles` (27 steps); `LongestRunning` was not asked |
| `C-0155` | 1, before the start | 1 failure of the CIB manager | 60 (all) | 4 | `expectAllCounted` (20 steps); nothing else was asked |

<!-- inv {"C-0146": {"result.states": 95983, "result.exhausted": true, "result.violations": 0, "result.applicable.one-dc": 138}, "C-0147": {"result.states": 95983, "result.exhausted": true, "result.violations": 9}, "C-0148": {"result.states": 2975, "result.exhausted": true, "result.violations": 0, "result.applicable.one-dc": 12}, "C-0149": {"result.states": 2975, "result.exhausted": true, "result.violations": 6}} -->
<!-- inv {"C-0150": {"result.states": 43824, "result.exhausted": true, "result.violations": 0, "result.applicable.one-dc": 22}, "C-0151": {"result.states": 705332, "result.exhausted": true, "result.violations": 0, "result.applicable.one-dc": 346}, "C-0152": {"result.states": 1449115, "result.complete": true, "result.violations": 0, "params.bounds.depth": 12, "result.applicable.one-dc": 7137}} -->
<!-- inv {"C-0153": {"result.states": 89113, "result.complete": true, "result.violations": 0, "params.bounds.depth": 600, "result.applicable.one-dc": 44}, "C-0154": {"result.states": 89113, "result.violations": 12}, "C-0155": {"result.states": 60, "result.exhausted": true, "result.violations": 1, "result.applicable.all-counted": 4}} -->

A twelfth step is early in a run of three nodes: the explorations of two nodes needed 36 to 54 steps to
violate a property of settled states. So `C-0152` says little of three nodes: that it finds
`LongestRunning` kept is because no violation is that near. `C-0156` asked only for `graph-present`, with two
nodes, a controller that dies, one more transition, one use of processor time and one early
timer: 5,190,482 states (all), and it is violated (45 steps).
<!-- inv {"C-0156": {"result.states": 5190482, "result.exhausted": true, "result.violations": 28}} -->
None of these has two faults of the environment in one run, or the membership and the process group apart.

`C-0248`, at commit `7203dec`, has a partition and a crash in one run, of two nodes that are settled at the start: `OneDc`,
`expectOneDc` and `expectAllCounted` are violated in 15 steps (F-0030). It was stopped at 1,300,000 states, before it had all to
a depth of 15, so it shows the violation and no more.
<!-- inv {"C-0248": {"result.states": 1300000, "result.complete": false, "params.bounds.depth": 15, "result.violations": 6}} -->

**Explored with a resource** at commit `8ec0488`: the statements on the transitions above, and the expected
properties on the records and the transitions ("Expected properties"), with two nodes, `joint_views`, and one
resource that runs on one of them at the start. This holds only for the scheduler that the model assumes,
which is a small function of ours, and without `Bounds.fencing`, so that no fencing ever ends and nothing starts while a node that
was lost has not joined again. A "move" is a client that has the resource moved, "another transition" one
that is asked for without a reason, and an "early timer" one that runs out, that of an operation included,
though the nodes have something to do. The properties of the election and the join were asked as well.
They repeat `C-0201` to `C-0210`, and those `C-0186` to `C-0195`, which were made with errors of the model.
What a controller writes while it elects or joins reached only its own CIB, and so did what the DC writes of a
node that joined or of a result that did not come (`designRecordSpread`, the first ten). How an operation ended
was lost if the controller that had begun it was gone, though another one ran on the node by then
(`designEndTold`, all twenty). Besides, the scheduler that the model assumes has changed: it orders a start again
now that is under way by the record, as Pacemaker's does. Of the numbers of states, the last two changes alter
only those of the explorations with a partition and with all of a dying controller, a move and another
transition. Each time the same properties are violated within the same bounds, by shortest runs of the same
length. Requests of clients for standby and for the removal of a node were added to the model since; these explorations
have none, and those with requests are in the next table:

| Campaigns | Beyond the resource | States | Settled | Violated (steps of the shortest run) |
|---|---|---|---|---|
| `C-0211` | 2 moves, 2 other transitions | 396 (all) | 96 | none |
| `C-0212` | the same and 1 early timer | 7,728 (all) | 534 | `expectNotActiveTwice` (10) |
| `C-0213` | 1 controller dies | 198,024 (all) | 92 | none |
| `C-0214` | 1 controller dies, 1 other transition | 417,420 (all) | 184 | none |
| `C-0215`, `C-0216` | 1 controller dies, 1 move | 339,528 (all) | 408 | `expectNotActiveTwice`, `expectRecordCurrent`, `HistoryTellsLast` (56 each); `FailedStopHolds` was not asked |
| `C-0217` | 1 partition | 509,352 (all) | 432 | `LongestRunning` (41), `expectRecordCurrent`, `HistoryTellsLast` (42 each), `expectOrdersCurrent` (50), `expectRecordMatches` (55), `expectNotActiveTwice` (56) |
| `C-0218` | 1 controller dies, 1 move, 1 other transition | 727,458 (to a depth of 38 steps) | 208 | `expectOrdersCurrent` (16), `expectRecordMatches` (35), `expectNotActiveTwice` (37) |
| `C-0219` | 1 controller dies, 1 move, 1 early timer | 1,019,080 (to a depth of 39 steps) | 128 | `expectNotActiveTwice` (39) |
| `C-0220` | 1 node crashes and boots | 883,272 (to a depth of 28 steps) | 440 | none |

<!-- inv {"C-0211": {"result.states": 396, "result.complete": true, "result.violations": 0, "result.exhausted": true, "result.applicable.one-dc": 96}, "C-0212": {"result.states": 7728, "result.complete": true, "result.violations": 870, "result.exhausted": true, "result.applicable.one-dc": 534}, "C-0213": {"result.states": 198024, "result.complete": true, "result.violations": 0, "result.exhausted": true, "result.applicable.one-dc": 92}, "C-0214": {"result.states": 417420, "result.complete": true, "result.violations": 0, "result.exhausted": true, "result.applicable.one-dc": 184}, "C-0215": {"result.states": 339528, "result.complete": true, "result.violations": 0, "result.exhausted": true, "result.applicable.one-dc": 408}} -->
<!-- inv {"C-0216": {"result.states": 339528, "result.complete": true, "result.violations": 80, "result.exhausted": true}, "C-0217": {"result.states": 509352, "result.complete": true, "result.violations": 467, "result.exhausted": true, "result.applicable.one-dc": 432}, "C-0218": {"result.states": 727458, "result.complete": true, "result.violations": 1132, "params.bounds.depth": 38, "result.applicable.one-dc": 208}, "C-0219": {"result.states": 1019080, "result.complete": true, "result.violations": 16, "params.bounds.depth": 39, "result.applicable.one-dc": 128}, "C-0220": {"result.states": 883272, "result.complete": true, "result.violations": 0, "params.bounds.depth": 28, "result.applicable.one-dc": 440}} -->

A campaign with violations is credited only to the targets of the properties that were violated, though the
others held in it too. The depth of `C-0219` was chosen because the first violation is there.

The shortest run of each violation was read. But for that of `LongestRunning`, they come from three causes,
which are findings (F-0023 to F-0025, below). In the cases that were tried, Pacemaker
itself does the same on the test bed, where the conditions of each were provoked (`C-0196` to `C-0199`, see
"The cluster on the test bed"). What the table does not show:

- `expectResultOwn`, `ProbedFirst` and what is asked of `expectTransitionEnds` (that some run ends the
  transition) were violated nowhere. But a replayed run outside of these bounds violates the first: once the
  scheduler of a node that was the DC before has been started again and its node becomes the DC again, a late
  result ends another action that has the same name (`sameNames` in `tests/lean/ControldClusterCheck.lean`).
- `FailedStopHolds` applied only with early timers, and only to answers of the scheduler after a stop that
  failed, which had nothing started. So nothing was put to the test but our own scheduler.
- `SilenceFails` was asked of the steps in which the timer of an action runs out, not of whether it does in
  time, and there were such steps only with early timers (`C-0212` and `C-0219`). Nor was there anything to
  ask `ProbedFirst` of in `C-0213` and `C-0214`, or `expectTransitionEnds` in `C-0213`.
  <!-- inv {"C-0212": {"result.applicable.silence-fails": 252}, "C-0213": {"result.applicable.silence-fails": 0, "result.applicable.probed-first": 0, "result.applicable.expect-transition-ends": 0}, "C-0214": {"result.applicable.silence-fails": 0, "result.applicable.probed-first": 0}, "C-0215": {"result.applicable.silence-fails": 0}, "C-0219": {"result.applicable.silence-fails": 20636}} -->
- 28 steps are few after the crash of a node: the violations after other faults took 35 steps and more, but
  for one.

**Explored with requests of clients**, at commit `219894f` with an erasure and at commit `0134493` without one:
the erasure of the history of the resource and
standby with the two nodes and the resource above, under the same assumptions, and the removal of a third node
that is down, without a resource. Each asked for the statements and expected properties on its request, and for
those of the other explorations with a resource, or, where there is none, of those without:

| Campaign | Requests and faults | States | Settled | Violated (steps of the shortest run) |
|---|---|---|---|---|
| `C-0240` | 2 erasures, 1 other transition | 2,586 (all) | 264 | none |
| `C-0241` | 1 erasure, 1 move, 1 other transition | 74,618 (all) | 354 | `expectCheckedAfterErase` (7), `expectNotActiveTwice` (41), `expectRecordMatches` (56), `expectRecordCurrent`, `HistoryTellsLast` (60 each) |
| `C-0242` | the same and 1 early timer | 223,844 (to a depth of 28 steps) | 1941 | `expectCheckedAfterErase` (7), `expectNotActiveTwice` (10) |
| `C-0243` | 1 erasure, 1 partition | 494,544 (to a depth of 14 steps) | 1065 | none |
| `C-0244` | 1 erasure, 1 move, 1 other transition, 1 controller dies | 435,176 (to a depth of 16 steps) | 276 | `expectCheckedAfterErase` (7), `expectOrdersCurrent` (16) |
| `C-0245` | 1 erasure, 1 controller dies | 446,166 (to a depth of 30 steps) | 36 | none |
| `C-0227` | 2 requests for standby, 1 move, 1 other transition | 2,538 (all) | 348 | none |
| `C-0228` | 1 request for standby, 1 controller dies | 440,368 (to a depth of 30 steps) | 36 | `expectOrdersCurrent` (16) |
| `C-0229` | 1 request for standby, 1 partition | 356,700 (to a depth of 14 steps) | 1326 | none |
| `C-0246` | 1 request for standby, 1 erasure | 54,590 (all) | 226 | `expectCheckedAfterErase` (7), `expectRecordMatches` (56), `expectRecordCurrent`, `HistoryTellsLast` (61 each) |
| `C-0231` | 1 removal, 1 change of the CIB that fails | 150 (all) | 42 | `RemovedGone` (2), `expectRemovedStaysOut` (4) |
| `C-0232` | 1 removal, 1 node crashes and boots | 595,118 (to a depth of 14 steps) | 498 | `expectRemovedStaysOut` (7) |
| `C-0233` | 1 removal, 1 partition | 871,494 (to a depth of 18 steps) | 1572 | none |
| `C-0234` | 1 removal, 1 controller dies | 944,676 (to a depth of 34 steps) | 106 | `expectRemovedStaysOut` (34) |

<!-- inv {"C-0223": {"result.states": 228900, "result.violations": 5116}} -->
<!-- inv {"C-0240": {"result.states": 2586, "result.complete": true, "result.violations": 0, "result.applicable.one-dc": 264, "result.exhausted": true}, "C-0241": {"result.states": 74618, "result.complete": true, "result.violations": 2892, "result.applicable.one-dc": 354, "result.exhausted": true}, "C-0242": {"result.states": 223844, "result.complete": true, "result.violations": 4200, "result.applicable.one-dc": 1941, "params.bounds.depth": 28}, "C-0243": {"result.states": 494544, "result.complete": true, "result.violations": 0, "result.applicable.one-dc": 1065, "params.bounds.depth": 14}, "C-0244": {"result.states": 435176, "result.complete": true, "result.violations": 186, "result.applicable.one-dc": 276, "params.bounds.depth": 16}, "C-0245": {"result.states": 446166, "result.complete": true, "result.violations": 0, "result.applicable.one-dc": 36, "params.bounds.depth": 30}, "C-0227": {"result.states": 2538, "result.complete": true, "result.violations": 0, "result.applicable.one-dc": 348, "result.exhausted": true}} -->
<!-- inv {"C-0228": {"result.states": 440368, "result.complete": true, "result.violations": 32, "result.applicable.one-dc": 36, "params.bounds.depth": 30}, "C-0229": {"result.states": 356700, "result.complete": true, "result.violations": 0, "result.applicable.one-dc": 1326, "params.bounds.depth": 14}, "C-0246": {"result.states": 54590, "result.complete": true, "result.violations": 104, "result.applicable.one-dc": 226, "result.exhausted": true}, "C-0231": {"result.states": 150, "result.complete": true, "result.violations": 60, "result.applicable.one-dc": 42, "result.exhausted": true}, "C-0232": {"result.states": 595118, "result.complete": true, "result.violations": 4, "result.applicable.one-dc": 498, "params.bounds.depth": 14}, "C-0233": {"result.states": 871494, "result.complete": true, "result.violations": 0, "result.applicable.one-dc": 1572, "params.bounds.depth": 18}, "C-0234": {"result.states": 944676, "result.complete": true, "result.violations": 8, "result.applicable.one-dc": 106, "params.bounds.depth": 34}} -->

The shortest run of each violation was read. That of `expectCheckedAfterErase` is F-0026, the one of
`expectNotActiveTwice` with an early timer F-0027, that of `RemovedGone` and of `expectRemovedStaysOut` with a
change that fails F-0028, and the other two of `expectRemovedStaysOut` F-0029. All others come from F-0023 to
F-0025; in `C-0241` and `C-0246` they need no fault, as the controller that the erasure makes exit (F-0026) is
started again and joins. In the cases that were tried, Pacemaker itself does the same as in F-0026 to F-0029 on the
test bed, where the conditions of each were provoked (`C-0235` to `C-0238`, see "The cluster on the test bed"). Of
F-0026 that is the start that fails and the controller that exits, not the start without a check, which is the
choice of our scheduler. The explorations with an erasure repeat `C-0221` to `C-0226` and `C-0230`, in which the model
still let an operation that is ordered after the erasure run next to one that is under way, which Pacemaker does
not (`designInTurn`). Only the one with an early timer came out otherwise, with fewer states and violations than
before (`C-0223`), and the shortest run of each violation is the same in all of them. Without an erasure the model
has no such operation, so the others were not repeated. What the table does not show:

- `StandbyEmpty`, `ErasedRechecked`, `expectStandbyEmpty` and `expectEraseHarmless` were violated nowhere. For
  standby that says little, as the scheduler that heeds it is ours ("Expected properties").
- `expectCheckedAfterErase` had nothing to apply to in `C-0240`, `C-0243` and `C-0245`, and
  `expectFailureErased` applied only in `C-0242`, to 231 states and steps.
- In two explorations with a fault, few states with a request had settled within the depth: `expectStandbyEmpty`
  applied to 24 in `C-0228`, and `expectRemovedStaysOut` to 12 in `C-0233`. The latter did not come as far as a replayed run, in which
  a removal in one part is undone when the parts meet (F-0029).
  <!-- inv {"C-0242": {"result.applicable.expect-failure-erased": 231}, "C-0228": {"result.applicable.expect-standby-empty": 24}, "C-0233": {"result.applicable.expect-removed-stays-out": 12}, "C-0240": {"result.applicable.expect-checked-after-erase": 0, "result.applicable.expect-failure-erased": 0}, "C-0243": {"result.applicable.expect-checked-after-erase": 0}, "C-0245": {"result.applicable.expect-checked-after-erase": 0}} -->

**Explored with fencing** at commit `7203dec`: `FencedFirst` but for quorum, the first four of the expected properties on
fencing, `OneDc`, `expectOneDc` and `expectAllCounted`, with two nodes, `joint_views`, Corosync's `two_node`, and one resource
that runs on one of them at the start. This holds only for the scheduler and the fence device of the model, which are
small functions of ours ("Approximations of the models"): the device never reports a success while the node is on, and nothing
here compares the scheduler with Pacemaker's. A "request" is a client that has a node fenced, and "stays off" means that a
node that is fenced does not boot again. Unless the table says otherwise, the news of a fencing come before anything else happens.

| Campaign | Bounds | States | Violated |
|---|---|---|---|
| `C-0255` | 1 request, stays off | 260 (all) | none |
| `C-0256` | 1 controller dies, stays off | 218,672 (all) | none |
| `C-0250` | 1 request | 157,968 (to a depth of 19 steps) | none |
| `C-0251` | 1 controller dies, 1 fencing fails | 253,420 (to a depth of 20 steps) | none |
| `C-0252` | 1 node crashes and boots | 344,260 (to a depth of 17 steps) | none |
| `C-0253` | 1 partition | 326,899 (to a depth of 18 steps) | none |
| `C-0254` | 1 request, news of 1 fencing late | 395,436 (to a depth of 14 steps) | none |
| `C-0249` | 1 partition, stays off; only the three on the DC asked | 244,159 (to a depth of 20 steps) | `OneDc`, `expectOneDc`, `expectAllCounted` (19 steps; F-0030) |

<!-- inv {"C-0255": {"result.states": 260, "result.exhausted": true, "result.violations": 0}, "C-0256": {"result.states": 218672, "result.exhausted": true, "result.violations": 0}, "C-0250": {"result.states": 157968, "result.complete": true, "params.bounds.depth": 19, "result.violations": 0}, "C-0251": {"result.states": 253420, "result.complete": true, "params.bounds.depth": 20, "result.violations": 0}} -->
<!-- inv {"C-0252": {"result.states": 344260, "result.complete": true, "params.bounds.depth": 17, "result.violations": 0}, "C-0253": {"result.states": 326899, "result.complete": true, "params.bounds.depth": 18, "result.violations": 0}, "C-0254": {"result.states": 395436, "result.complete": true, "params.bounds.depth": 14, "result.violations": 0}, "C-0249": {"result.states": 244159, "result.complete": true, "params.bounds.depth": 20, "result.violations": 30}} -->

What the table does not show:

- The depths of those that were cut are early in a run, so that nothing was violated there says little. `tests/lean/ControldClusterCheck.lean` replays
  runs that violate `FencedFirst`, `expectFencedBeforeStart`, `expectFencingReal` and `expectLateNewsHarmless`, which lie
  outside these bounds. No campaign has a partition together with a request or with late news: an exploration of these
  together was run and found violations. Two kinds of them were then reproduced on the test bed (F-0031, F-0032), but that
  exploration is not recorded as a campaign, and it is no evidence for the others.
- `expectFencedOnce` had something to apply to only in `C-0251` and `C-0254`, `expectLateNewsHarmless` in none.
  <!-- inv {"C-0250": {"result.applicable.expect-fenced-once": 0}, "C-0252": {"result.applicable.expect-fenced-once": 0}, "C-0253": {"result.applicable.expect-fenced-once": 0}, "C-0255": {"result.applicable.expect-fenced-once": 0}, "C-0256": {"result.applicable.expect-fenced-once": 0}, "C-0254": {"result.applicable.expect-late-news-harmless": 0}} -->
- Two violations near the bounds of the table are undecided: we do not know whether they are errors of the model. No campaign records
  them as such, and they are not in the inventory. One step beyond `C-0250`, in 20 steps, a DC that was told of a
  fencing handles only then, when the node has booted, that the node had left, and has it fenced again (`expectFencedOnce`): the
  message would have to be held up for as long as a node takes to boot. And within the bounds of `C-0249`, in 20 steps, a
  DC handles the loss of the other node only after the parts have met, and writes it into the CIB of both; the other, a DC too, then
  has the first fenced, and itself (`expectFencedForCause`). That may come of our approximation that such a write reaches all copies at once.
- `C-0247`, at commit `4f76b16`, found an error of the model: the CIB of a node that had booted alone replaced that of the
  other (`explore/corpus/controld-booted-cib-replaces.json`). Of its 24 violations of `expectFencedOnce` probably only some come of
  that: the corrected model has 16 within the same bounds, of the first undecided kind above.
  <!-- inv {"C-0247": {"result.violations": 24, "params.bounds.depth": 20}} -->

**Tested** by trace validation (`pcmk-model validate --model controld`, see "What is tested"): 75 runs
of the test bed, made at commit `448bf96` (image `c3b9afde49ea`) with seeds fixed beforehand and
validated with that commit's model, reducer and default limit, have traces that are among the behaviours
of the model. None was rejected and none ended without a verdict. The claim is about these runs, and about
the observations that the reducer takes from them:

| Campaign | Scenario | Seeds | Accepted |
|---|---|---|---|
| `C-0178` | `controld-voter-leaves` | 10 to 19 | 10 of 10 |
| `C-0179` | `controld-integration-timeout` | 10 to 19 | 10 of 10 |
| `C-0180` | `controld-vote-damped` | 10 to 19 | 10 of 10 |
| `C-0181` | `controld-finalize-vote` | 20 to 29 | 10 of 10 |
| `C-0182` | `controld-sync-timeout` | 20 to 29 | 10 of 10 |
| `C-0183` | `controld-sync-timeout-alone` | 20 to 29 | 10 of 10 |
| `C-0184` | `cib-partitions` | 5840 to 5844 | 5 of 5 |
| `C-0185` | `cib-faults` | 5955 to 5964 | 10 of 10 |

<!-- inv {"C-0178": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0179": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0180": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0181": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->
<!-- inv {"C-0182": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0183": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0184": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}, "C-0185": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->

- The runs are new, but the scenarios are not independent of the validator: it was made and corrected
  with other seeds of the last five, and the first three were written to bring about situations that it
  had not met until then. Trial runs of these three with other seeds were validated before, but nothing
  was changed for them: the model, the reducer and the validator are those of commit `b2ed2b9`, with which
  the trials below were made.
- The model has the behaviour of F-0019 and F-0020 where the runs show it: the runs of the model found for
  all of `C-0181` violate `graph-present`, and those for all of `C-0183` violate `all-counted`. For
  `C-0182`, the other scenario of F-0020, only the accepted lines show it (the synchronization that fails
  and what follows); no property but `longest-running` is violated there. The runs found for
  54 of the 75 runs violate `longest-running`, which F-0021 leads one to expect; we did not read them one
  by one. No other property was violated.
  <!-- inv {"C-0181": {"result.properties.graph-present.violated": [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]}, "C-0183": {"result.properties.all-counted.violated": [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]}} -->
- An accepted trace tells little where the validator takes values from the trace or cannot see the
  difference; what it was shown to notice, and what not, follows the first campaigns below.

The **first campaigns** are no evidence for the validator as it is now. It had been made with 60 recorded
runs, all of which it accepts. Of the first 45 runs
that it had not seen, made and validated at commit `660584d` (image `c3b9afde49ea`; campaigns `C-0165`
to `C-0169`), it accepted 44 and rejected one, of `controld-sync-timeout` (seed 15). The reducer was
wrong there, not the model or Pacemaker: it gave a later version of the CIB than the one that the DC had
read for its own answer to an offer (`trace/corpus/controld-version-read-earlier.json`). That is
corrected, and the corrected validator accepts all 105 runs; but it was corrected with these runs, so
no claim is made from them. The goals of these targets (`coverage/controld.json`) were therefore set so
that these campaigns alone do not reach them.
<!-- inv {"C-0165": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0166": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}, "C-0167": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0168": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}, "C-0169": {"params.runs": 10, "result.accepted": 9, "result.rejected": 1}} -->
How much this validation notices was tried with `testbed/mutate.py` and `testbed/perturb.py` (described
with the attribute manager's validation above), at the state of commit `b2ed2b9`, on eight runs of those
with which the validator was made: the runs with seed 0 of the three scenarios `controld-finalize-vote`,
`controld-sync-timeout` and `controld-sync-timeout-alone`, those of `cib-partitions` with seeds 5830 and
5831, and those of `cib-faults` with seeds 5920, 5929 and 5941. This trial is no campaign.

- **Errors put into the model** (`trace/mutants/controld.json`, 30, chosen before the first trial), with a
  limit of 200,000 configurations: 20 were rejected with at least one of the eight runs, and 10 were
  accepted with all. No search came near the limit (the longest took 25,310 configurations).
  - The limit and the way to judge were changed after results were known. Before the first trial we had
    asked for two thirds of the errors to be rejected and at most a quarter to end without a verdict, with
    four times the configurations of the unchanged model, and at least 20,000, as the limit. The first trial
    just met that (20 rejected, none at the limit, 10 accepted). After the correction of the reducer it
    was missed: 17 were rejected, 3 reached the limit and 10 were accepted. With eight times the
    configurations it was 20, 0 and 10. Many rejections needed nearly 20,000 configurations, so that the
    share said more about the limit than about the validator. We dropped the criterion and give every
    result instead.
  - Of the 10 that were accepted, three are about situations that no saved run had. Three scenarios
    were then written to bring these about (`controld-voter-leaves`, `controld-integration-timeout` and
    `controld-vote-damped`; see `testbed/README.md`). One run of each (seed 2) rejects its error:
    `voter-not-removed`, `integration-timer-reversed` and `loss-not-damped`. Since the scenarios were made
    for these errors, that shows only that the validator can notice them.
  - The other seven were accepted with these three runs too. For each we looked for the reason, in the 105
    runs saved until then:
    - `tie-to-higher-name`: no election was decided by the names, for which two controllers must have used
      the same processor time to the microsecond.
    - `phases-skipped`, `confirmation-of-any-round` and `confirmation-of-any-round-logged`: no controller
      logged that it refused a change of phase, or a confirmation of another round. The model with each of
      these errors also has the same number of states as without it, and no violation, within the bounds of
      `C-0146`, `C-0148` and `C-0150`. So these may be cases against which the C code guards and which do
      not come about.
    - `start-keeps-message`: 27 runs have a controller that got an offer while it still started, but the end
      of the start does not read the message, and no line tells whether it was kept.
    - `split-loses-nothing`: in the runs of the model that the search found, no message was under way to a
      node as it was parted from the sender: a model that always loses all such messages accepts the 105
      runs with the same number of configurations.
    - `membership-after-state-machine`: another order of the steps explains the same lines. The validator
      cannot tell whether the model has this order right.
- **Changed traces** (up to one place for each change and kind of observation), with four times the
  configurations of the intact trace, and at least 20,000, as the limit: of 1,225 changes, 917 were
  rejected, 278 reached the limit and 30 were accepted.
  - None of the 661 altered lines was accepted (500 were rejected, 161 reached the limit).
  - Of 494 lines left out, 11 were accepted. Nine of these are about an answer of the CIB manager
    (`confirm-recorded`, `sync-late` and `offer-forgotten`), which the model lets be late without end; the
    others are a `finalize-delayed` and a `te-cancels`.
  - The other 19 accepted changes are to what the model takes from the trace (`Given`; 70 changes):
    versions of the CIB (10), nodes fenced or to be fenced (5), processor times (3) and the order of the
    nodes (1). Of several versions that an answer may have had, only the first is altered. So a wrong
    value there often goes unnoticed.

The check `single-dc` of the test bed is related but weaker than `OneDc`: `crm_mon` on every node names
the same DC. It does not look at which controller acts as the DC.

Suspected bugs of Pacemaker. F-0019, F-0020 and F-0023 to F-0029 were reproduced on the test bed, where
each of their conditions was provoked (`C-0157` to `C-0159`, `C-0196` to `C-0199` and `C-0235` to `C-0238`, see
"The cluster on the test bed"); of F-0023 the third case that it describes, of F-0025 the case of a stop, of F-0026
that of the DC, and of F-0029 that of a DC which writes before it handles the message were not tried there, or not
in a campaign. F-0021 was seen on a real cluster for controllers that were started within about a second of each
other. F-0031 and F-0032, about fencing, were reproduced there too (`C-0257`, `C-0258`),
and so were F-0030 (`C-0261`) and F-0033 (`C-0260`). F-0022 was not reproduced on one:

- `findings/F-0019.md`: a DC that loses an election while the end of a join waits for a
  transition reads a transition graph that is gone (`graph-present`);
- `findings/F-0020.md`: a DC whose synchronization of the CIB from itself fails once rejects itself
  in every join from then on (`expectOneDc`, `expectAllCounted`, `settles`);
- `findings/F-0021.md`: `LongestRunning` does not hold, as the election compares the
  feature sets, the processor time that the controllers used and the names of the nodes, not how
  long they have run (`PcmkVerif.Model.Controld.Design.designPreferred`);
- `findings/F-0022.md`: a controller that does not answer keeps all others from joining, though one
  that hangs altogether should be killed by `pacemakerd` first. This is outside of what the explorations
  cover, and shown by a replayed run of the model, which has no `pacemakerd` that checks its daemons;
- `findings/F-0023.md`: a start that waits for the metadata of the agent begins although a later stop, a
  new DC or a new join has overtaken it (`expectOrdersCurrent`, `expectNotActiveTwice`);
- `findings/F-0024.md`: an operation that is under way as a node joins is missing in the history that the
  DC gets, so the DC may have a resource started twice (`expectRecordMatches`);
- `findings/F-0025.md`: the confirmation of a join replaces a newer result of an operation by an older
  history (`expectRecordCurrent`, `HistoryTellsLast`, `expectNotActiveTwice`);
- `findings/F-0026.md`: to erase the history of a resource while its start waits for the metadata of the agent
  makes the start fail, and a controller that is not the DC's exit (`expectCheckedAfterErase`);
- `findings/F-0027.md`: after the history of a resource was erased while an operation is under way, a stop may
  count as done before that ends (`expectNotActiveTwice`);
- `findings/F-0028.md`: `crm_node --remove` reports success although the change of the CIB failed
  (`RemovedGone`, `expectRemovedStaysOut`);
- `findings/F-0029.md`: a DC that has not forgotten a removed node yet writes it into the CIB again
  (`expectRemovedStaysOut`);
- `findings/F-0030.md`: a DC that loses an election waits for good without a DC if the winner goes down before
  it makes an offer (`OneDc`, `expectOneDc`, `expectAllCounted`);
- `findings/F-0031.md`: a DC that gets the news of a fencing late forgets a node that is back, and may start its
  resources a second time without having it fenced (`expectLateNewsHarmless`);
- `findings/F-0032.md`: a new DC records a lost node as down if it does not know what to expect of it, and may start its
  resources without having it fenced;
- `findings/F-0033.md`: a DC whose controller was started after a node was lost leaves that node in the CIB as a member, and
  neither has it fenced nor recovers its resources.

### The attribute manager (`daemons/attrd/`)

Modeled (`PcmkVerif.Model.Attrd`): the attribute values of pacemaker-attrd on each node,
client updates with `--wait` (a client may also give up waiting), the peer messages
(updates, synchronization, confirmations), the reactions to membership changes (of the
attribute manager's process group, so a crashed attribute manager is lost to its peers and
joins again when it starts), the start of an attribute manager, the attributes' write
delays as far as they start elections (a changed delay, or the end of one after a changed
value), with the requests that set them, and the votes and no-votes of the election of the
writer, under the faults delay, partition, hang, crash and reboot, and crash of an
attribute manager (`coverage/attrd.json`). Not modeled: writing to the CIB (and so what a
write delay puts off), how long a write delay lasts, Pacemaker Remote nodes, and, of
`lib/cluster/election.c`, the comparison of the nodes' CPU time (either may win) and the
detection of election storms.

**Specified** (`PcmkVerif.Spec.Attrd`, from `attrd_updater --help` and *Pacemaker
Explained*): `Agreement` (once nothing is in flight and no fault is pending, every member
answers every query alike), `WaitLocal` and `WaitCluster` (what a successful `--wait=local`
or `--wait=cluster` promises, in the help's words), and `WaitClusterStable` (our reading of
`--wait=cluster` for the members that stay members with their attribute manager running).

**Proved** (`PcmkVerif.Proofs.Attrd`): the checks the explorer runs establish these
statements where they succeed (`agreementB_sound`, `waitB_local_sound`,
`waitB_cluster_sound`, `waitStableB_sound`); and two facts behind findings
(`broadcast_value_ignored` for F-0003, `election_sync_overwrites` for F-0007).

**Explored** (`python3 -I explore/run.py attrd`, commit `3690eb6`; every exploration
complete, none stopped by its limit of states). Agreement holds in every settled state
reachable within each of these bounds (1 attribute; a delay of messages is part of every
run; a client gives up waiting only where it is said):

- C-0041: 3 nodes, 2 client requests, depth 12, no fault: 2,831,851 states, agreement
  checked in 1,567 settled ones.
  <!-- inv {"C-0041": {"params.bounds.nodes": 3, "params.bounds.client_ops": 2, "params.bounds.depth": 12, "params.bounds.give_ups": 0, "result.states": 2831851, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 1567}} -->
- C-0057: 3 nodes, 2 client requests, depth 12, no fault, one client that gives up
  waiting: 4,833,739 states, agreement checked in 2,737 settled ones.
  <!-- inv {"C-0057": {"params.bounds.nodes": 3, "params.bounds.client_ops": 2, "params.bounds.depth": 12, "params.bounds.give_ups": 1, "result.states": 4833739, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 2737}} -->
- C-0059: 2 nodes, 2 client requests, depth 14, no fault, one client that gives up waiting:
  179,093 states, agreement checked in 1,181 settled ones.
  <!-- inv {"C-0059": {"params.bounds.nodes": 2, "params.bounds.client_ops": 2, "params.bounds.depth": 14, "params.bounds.give_ups": 1, "result.states": 179093, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 1181}} -->
- C-0043: 2 nodes, 1 client request, depth 16, one partition: 192,891 states, agreement
  checked in 57 settled ones.
  <!-- inv {"C-0043": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 16, "params.bounds.give_ups": 0, "result.states": 192891, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 57}} -->
- C-0045: 2 nodes, 1 client request, depth 16, one hang: 199,778 states, agreement
  checked in 73 settled ones.
  <!-- inv {"C-0045": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 16, "params.bounds.give_ups": 0, "result.states": 199778, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 73}} -->
- C-0047: 2 nodes, 1 client request, depth 16, one crash and reboot: 454,560 states,
  agreement checked in 148 settled ones.
  <!-- inv {"C-0047": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 16, "params.bounds.give_ups": 0, "result.states": 454560, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 148}} -->
- C-0049: 2 nodes, 1 client request, depth 16, one respawn of an attribute manager:
  454,560 states, agreement checked in 148 settled ones.
  <!-- inv {"C-0049": {"params.bounds.nodes": 2, "params.bounds.client_ops": 1, "params.bounds.depth": 16, "params.bounds.give_ups": 0, "result.states": 454560, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 148}} -->
- C-0053: 2 nodes, 2 client requests, depth 10, one partition: 2,483,375 states,
  agreement checked in 1,049 settled ones.
  <!-- inv {"C-0053": {"params.bounds.nodes": 2, "params.bounds.client_ops": 2, "params.bounds.depth": 10, "params.bounds.give_ups": 0, "result.states": 2483375, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 1049}} -->
- C-0055: 2 nodes, 2 client requests, depth 10, one respawn of an attribute manager:
  1,886,985 states, agreement checked in 2,650 settled ones.
  <!-- inv {"C-0055": {"params.bounds.nodes": 2, "params.bounds.client_ops": 2, "params.bounds.depth": 10, "params.bounds.give_ups": 0, "result.states": 1886985, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 2650}} -->
- C-0051: 3 nodes, 1 client request, depth 10, one crash and reboot: 634,091 states,
  agreement checked in 227 settled ones.
  <!-- inv {"C-0051": {"params.bounds.nodes": 3, "params.bounds.client_ops": 1, "params.bounds.depth": 10, "params.bounds.give_ups": 0, "result.states": 634091, "result.complete": true, "result.violations": 0, "result.applicable.agreement": 227}} -->

In the model, a crash of a node and one of its attribute manager alone are the same step, so
C-0047 and C-0049 visit the same states.

These bounds are small: with a fault and 1 client request, few settled states are reached
within them, and none of the runs of F-0007, which need 2 client requests, a fault and more
steps, is within them.

Each of the other properties is violated in some of these bounds (campaigns `C-0042`,
`C-0044`, `C-0046`, `C-0048`, `C-0050`, `C-0052`, `C-0054`, `C-0056`, `C-0058`,
`C-0060`). In `C-0052` (3 nodes) no `--wait=cluster` request succeeded within the bounds, so
it says nothing about `wait-cluster` and `wait-cluster-stable`. The shortest counterexample
of each violated property in each campaign was read and triaged to a finding:

- `wait-local` (F-0004): a `--wait=local` client is answered by another node's update with
  the same call ID, in 4 steps without faults;
- `no-undefined-behaviour` (F-0002): a peer leaves while a `--wait=cluster` request waits,
  in 3 steps under each fault;
- `wait-cluster` (F-0006): a node joins, or an attribute manager is respawned, during the
  wait, in 8 steps with a partition, 9 with a hang and 10 with a crash or a respawn;
- `wait-cluster-stable` (F-0005): a node does not wait for a member whose protocol version
  it has not received, in 10, 11 and 12 steps;
- `wait-cluster` and `wait-cluster-stable` (F-0008): corosync orders the update of an earlier
  request from another node after that of the waiting client, in 11 steps without faults
  (only within the bounds of `C-0060`).

Earlier explorations, at commits `acf1296` (campaigns `C-0011` to `C-0021`) and `ef9497d`
(`C-0022` to `C-0032`), were of earlier models, without the messages of the election among
other things. Those of `acf1296` found a violation of agreement that was an error of the
model's election (`explore/corpus/attrd-win-before-own-update.json`); the election was
changed, and the review of that change found F-0007.

**Tested** by trace validation (`testbed/validate.py`, commit `3690eb6`, image
`b4559eedd19a`): the model has the traces of these 20 runs among its behaviours.

- `attrd-basic` (commands from every node, no faults): 5 of 5 runs accepted.
  <!-- inv {"C-0033": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `attrd-wait-local` (`--wait=local` from every node, no faults): 5 of 5.
  <!-- inv {"C-0035": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `attrd-wait-cluster` (`--wait=cluster` from every node, a partition and a hang in each
  run): 5 of 5. <!-- inv {"C-0037": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `attrd-faults` (a partition, a hang, a crash-reboot, a delay and a daemon kill in each
  run): 5 of 5. <!-- inv {"C-0039": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->

They include what the findings describe: crashes by F-0002, clients answered early
(F-0004), and nodes that stayed apart (F-0003). The daemon killed was the CIB manager (2
runs), after which the attribute manager stops by itself, or the controller (3 runs), which
the attribute manager does not notice; no run of these campaigns killed the attribute
manager. The model and the reducer were corrected with other runs of the same scenarios
until they were accepted. The runs of these campaigns were made after that, with other
seeds, and were accepted without a further change.

**Tested** also, by trace validation at commit `b7266ab` (image `c3b9afde49ea`), on the
runs of the campaigns that reproduce F-0005 and F-0007 (`C-0062`, `C-0063`, below), without
a change to the model or the reducer for these runs:

- `attrd-wait-cluster-merge`: 10 of 10 runs accepted.
  <!-- inv {"C-0064": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->
- `attrd-election-sync`: 10 of 10.
  <!-- inv {"C-0065": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->

The pauses that open the windows are not observations: for the model they only delay
messages and clients' requests, as the reducer leaves out every delay. The observations
include node2's answer to the client before node1's line setting the value, and on node2 a
`v2 -> v1` set after its `v1 -> v2` set, followed by its processing of node1's
synchronization. So the model has runs with these orders of events. The settled values are
not part of the trace (it ends before the test bed's final queries), and the reducer does
not record from which node a set line says the value came.

**Tested** also at commit `4a1e178` (image `c3b9afde49ea`), with the messages in the traces,
on runs made at that commit with seeds not used before:

- `attrd-basic`: 5 of 5 runs accepted.
  <!-- inv {"C-0070": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `attrd-wait-local`: 5 of 5.
  <!-- inv {"C-0071": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `attrd-wait-cluster-merge`: 10 of 10.
  <!-- inv {"C-0072": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->
- `attrd-election-sync`: 10 of 10.
  <!-- inv {"C-0073": {"params.runs": 10, "result.accepted": 10, "result.rejected": 0}} -->

The trace validation of the `attrd-faults` runs made with them is not recorded, as a campaign
could not hold a run without a verdict at that time: the search for one of them reached its limit
without one, at 300,000 configurations and again at 1,000,000 (the
campaigns above allow 2,000,000). These runs served to find why, and the search was changed (commit
`291c437`, above); with that change (the same code as for the trial above), the five were accepted
within 5,463 configurations. Of five new runs at that commit (seeds 500 to 504, `C-0075` below),
four were accepted within 5,303 configurations, and the search for the fifth reached its limit of
300,000 without a verdict: there, an attribute manager was fenced after it logged that it was
sending its protocol version to itself and before it queued the message, while the model takes the
two as one step (the protocol note and the send together), so it was not expected to have a run that
matches. These trial validations are not campaigns: they judge the search and the model, not
Pacemaker. Runs made earlier
at commit `deed42f`, with other seeds, showed that the reducer could not tell which process of a
restarted attribute manager had sent a message; they were used to correct it (commit `4a1e178`) and
are not recorded either.

Two changes followed. A step with undefined behaviour (F-0002) no longer stops the attribute
manager at once: its process stays in the group until it exits in a later step (commit
`5b076e7`). A run of `attrd-wait-cluster` with the messages, made only to tune the model,
needed it: an attribute manager lived on for a few hundred milliseconds after F-0002, and a
node whose manager started meanwhile saw it join and leave. And the monitor lets a crash or
a kill cut off the step it interrupts (commit `77d2c73`; see the trusted base above), and
with it the search for that fifth run accepted it within 5,008 configurations. With both
changes, the trial of altered traces above, on the runs of `attrd-basic` and `attrd-faults`
(172 traces, with the limit of 200,000 configurations), gave each the same verdict as
before. Neither run is recorded.

**Tested** also at commit `77d2c73` (image `c3b9afde49ea`), with the messages in the traces,
on runs made at that commit with seeds not used before (505 to 509):

- `attrd-faults`: 5 of 5 runs accepted, within 5,418 configurations.
  <!-- inv {"C-0078": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->
- `attrd-wait-cluster`: 5 of 5, within 18,764.
  <!-- inv {"C-0079": {"params.runs": 5, "result.accepted": 5, "result.rejected": 0}} -->

Every run of `attrd-wait-cluster` had attribute managers that crashed by F-0002 and started
again; two also had a client answered before a peer rebooted after fencing had the value
(F-0005).

The saved runs of `C-0070` to `C-0073`, `C-0078` and `C-0079`, and five of `attrd-faults` with seeds
400 to 404, were validated again at commit `b838074`, which counts the transitions that a witness takes
(campaigns `C-0109` to `C-0115`). The model had been corrected since with some of them, so
this says nothing about runs it had not seen. All 45 were accepted. Together they took 15 of the
model's 19 kinds of transitions. None took `timeout` (a confirmation that does not come within 15
seconds), `election-timeout` (an election that ends after 120 seconds), `dampen` (a write delay that
ends on a node which knows no writer) or `resume` (a hung node that goes on without a restart): what
the model says of these four is not tested by any of these runs.
<!-- inv {"C-0109": {"result.accepted": 5}, "C-0110": {"result.accepted": 5}, "C-0111": {"result.accepted": 5}, "C-0112": {"result.accepted": 5, "result.transitions.resume.steps": 0, "result.transitions.timeout.steps": 0, "result.transitions.dampen.steps": 0, "result.transitions.election-timeout.steps": 0}, "C-0113": {"result.accepted": 5, "result.transitions.resume.steps": 0, "result.transitions.timeout.steps": 0, "result.transitions.dampen.steps": 0, "result.transitions.election-timeout.steps": 0}, "C-0114": {"result.accepted": 10}, "C-0115": {"result.accepted": 10}} -->

They were validated once more at commit `be8ba99`, where the model also has the line of a node
that checks its election because a voter left (campaigns `C-0119` to `C-0125`): all 45 were
accepted again, with the same 15 kinds of transitions.
<!-- inv {"C-0119": {"result.accepted": 5}, "C-0120": {"result.accepted": 5}, "C-0121": {"result.accepted": 5}, "C-0122": {"result.accepted": 5, "result.transitions.resume.steps": 0, "result.transitions.timeout.steps": 0, "result.transitions.dampen.steps": 0, "result.transitions.election-timeout.steps": 0}, "C-0123": {"result.accepted": 5, "result.transitions.resume.steps": 0, "result.transitions.timeout.steps": 0, "result.transitions.dampen.steps": 0, "result.transitions.election-timeout.steps": 0}, "C-0124": {"result.accepted": 10}, "C-0125": {"result.accepted": 10}} -->

The validation at commit `0a3e8fb` also compares the peer whose message brought a value and the
state of the sender's election, where the log shows it: 10,359 of the 28,602 messages sent. All 45
were accepted again (campaigns `C-0129` to `C-0135`), and their witnesses were judged by the model's
properties. We read the first violation of each property in each run. All have the form of a known
finding:

- `agreement`, in every run of `attrd-faults` (F-0003: a node that restarted, or whose part merged
  with another, broadcasts its own values, which its peers ignore) and of `attrd-election-sync`
  (F-0007);
- `wait-local`, in seeds 400 to 402 of `attrd-faults` and 401 and 402 of `attrd-wait-local` (F-0004);
- `wait-cluster`, in every run of `attrd-wait-cluster` and `attrd-wait-cluster-merge`, and
  `wait-cluster-stable`, in three and all of them (F-0005; but the first violation of `wait-cluster`
  in seeds 507 and 509 of `attrd-wait-cluster` has the form of F-0006, a node that joins during
  the wait);
- `no-undefined-behaviour`, in every run of `attrd-wait-cluster` (F-0002). The model goes on
  after that, so what it says of the rest of such a run is weaker.

So the runs of the model that explain these traces show the findings where they are expected.
By themselves they are no new evidence for them, and they say nothing of the violations that we
did not read. For F-0006 they led to the logs of seeds 507 and 509, which show its first case
(`findings/F-0006.md`).
<!-- inv {"C-0129": {"result.accepted": 5}, "C-0130": {"result.accepted": 5, "result.properties.wait-local.violated": [401, 402]}, "C-0131": {"result.accepted": 5, "result.properties.no-undefined-behaviour.violated": [505, 506, 507, 508, 509], "result.properties.wait-cluster.violated": [505, 506, 507, 508, 509], "result.properties.wait-cluster-stable.violated": [505, 506, 509]}, "C-0132": {"result.accepted": 5, "result.properties.agreement.violated": [400, 401, 402, 403, 404], "result.properties.wait-local.violated": [400, 401, 402]}, "C-0133": {"result.accepted": 5, "result.properties.agreement.violated": [505, 506, 507, 508, 509]}, "C-0134": {"result.accepted": 10, "result.properties.wait-cluster.violated": [400, 401, 402, 403, 404, 405, 406, 407, 408, 409], "result.properties.wait-cluster-stable.violated": [400, 401, 402, 403, 404, 405, 406, 407, 408, 409]}, "C-0135": {"result.accepted": 10, "result.properties.agreement.violated": [400, 401, 402, 403, 404, 405, 406, 407, 408, 409]}} -->

**Checked** on the test bed: see "The cluster on the test bed" below.

### The cluster on the test bed (`testbed/`)

**Checked** (campaigns `C-0002` to `C-0010`, `C-0034`, `C-0036`, `C-0038`, `C-0040`,
`C-0061` to `C-0063`, `C-0066` to `C-0069`, `C-0074` to `C-0077`, `C-0080`,
`C-0098` to `C-0101`, `C-0104`, `C-0140`, `C-0145`, `C-0157` to `C-0164`, `C-0170` to `C-0177`,
`C-0196` to `C-0200`, `C-0235` to `C-0239` and `C-0257` to `C-0261` in `coverage/campaigns/`). No model is involved: these runs are judged only
by the external checks, as they were at the campaigns' commits.

Up to `C-0140`, the check `sanitizer` saw the reports of AddressSanitizer only. In a program
built with both sanitizers UBSan wrote its reports to standard error, which Pacemaker's
subdaemons send to `/dev/null` (that of `pacemakerd` goes to the node's `init.log`, which no
check reads), so undefined behaviour that UBSan would report in a daemon went unnoticed; the
self-test of the check tried AddressSanitizer alone. That these runs passed `sanitizer` therefore
says nothing about the undefined behaviour that only UBSan reports. They have not been run
again. This is now corrected (`testbed/sanitizer/report-path.c`), and the self-test covers both.
At once UBSan reported an unaligned read in the daemons' IPC servers (`findings/F-0018.md`),
which the test bed leaves out since, as every run would fail on it.

The first campaigns, `C-0002` to `C-0005` (image `f62c6583f451`), were made with earlier
checks. The checks have changed since, and those campaigns have not been run again, so
their results could differ in either direction under the current checks (later campaigns ran
the same scenarios: `C-0006`, `C-0007`, `C-0034`, `C-0038` and `C-0040`):

- they failed two kinds of lines that are designed reactions of Pacemaker, and have been
  relaxed for them (`testbed/corpus/`);
- the window in which respawns and lost connections after a daemon kill are allowed now
  opens 1 s before the recorded kill and ends after at most 120 s, or sooner at the next
  fault, or end of a fault, that involves the node or changes the membership, at the end of
  all faults, or when any node is powered off or on (`testbed/README.md` has the details);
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
of that commit (`testbed/README.md`).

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

Campaign `C-0061` (commit `a557243`, image `c3b9afde49ea`) ran `attrd-rejoin-hang`, the
same steps with node1 only hung and thawed, fencing disabled, so that its attribute manager
keeps its state and may win the writer election after the merge: 10 runs, 4 failed.
<!-- inv {"C-0061": {"params.runs": 10, "result.passed": 6, "result.failed": 4}} -->
In each, node1 logged that its unset value took priority over `v1`. In the 4 failures it
lost the election, and each failed only `attrd-converge`, with the end state F-0003
describes. In the 6 runs that passed it won, and node2 and node3 unset `r-a1[node1]` on its
sync after the election. No run ended with a stale value once node1 had won the election.

Two campaigns, `C-0062` and `C-0063` (commit `e280b03`, image `c3b9afde49ea`), ran the
scenarios that reproduce F-0005 and F-0007 by fixed steps that pause attribute managers
(`testbed/README.md`). A pause is the fault model's `delay`: it holds a window open that
is otherwise a few milliseconds wide.

- `attrd-wait-cluster-merge`: node1 merges again while its attribute manager is paused,
  and node2 sets an attribute with `--wait=cluster`. 10 runs, all failed.
  <!-- inv {"C-0062": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
  Each failed only `wait-cluster-stable`: node2 answered its client before node1, a peer
  again, had applied the value, as F-0005 describes. The runs show that node2 did not wait
  for node1. They do not show a query that returns the old value: under the pause, a query
  to node1 would wait for its manager.
- `attrd-election-sync` (two nodes): node1 wins the election of the writer while node2's
  update of an attribute of node1 is ordered before node1's synchronization. 10 runs, all
  failed. <!-- inv {"C-0063": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
  Each failed only `attrd-converge`, with the end state F-0007 describes: node2 applied the
  synchronization's older value after the update (`v2 -> v1 | from node1`), and node1 kept
  the newer one.

Campaign `C-0010` (commit `acf1296`, image `b4559eedd19a`) ran `attrd-wait-local`, in which
every node sets attributes with `--wait=local`, judged also by the check `wait-local`: 10
runs, 5 failed. <!-- inv {"C-0010": {"params.runs": 10, "result.passed": 5, "result.failed": 5}} -->
Each failure failed only `wait-local`: a client was answered by a peer's update with the
same call ID before its own node had applied its update (F-0004).

Campaigns `C-0034`, `C-0036`, `C-0038` and `C-0040` (commit `3690eb6`, image
`b4559eedd19a`) are the external checks of the 20 runs that trace validation accepted
(above), 5 of each scenario:

- `attrd-basic`: all passed. <!-- inv {"C-0034": {"params.runs": 5, "result.passed": 5}} -->
- `attrd-wait-local`: 4 failed, each only `wait-local` (F-0004).
  <!-- inv {"C-0036": {"params.runs": 5, "result.passed": 1, "result.failed": 4}} -->
- `attrd-wait-cluster`: all failed on F-0002, with `crash` and `sanitizer`, and 3 also with
  `bad-news`, as the controller could not reach the crashed attribute manager.
  <!-- inv {"C-0038": {"params.runs": 5, "result.failed": 5}} -->
- `attrd-faults`: 4 failed, 2 only `attrd-converge` (F-0003) and 2 only `wait-local`
  (F-0004). <!-- inv {"C-0040": {"params.runs": 5, "result.passed": 1, "result.failed": 4}} -->

Campaigns `C-0066` to `C-0069` (commit `4a1e178`, image `c3b9afde49ea`) are the external
checks of the runs of the trace campaigns `C-0070`, `C-0071` and `C-0073` (above), and of
the `attrd-faults` runs made with them:

- `attrd-basic`: 1 failed, only `wait-local` (F-0004; the scenario's commands include
  `--wait=local`). <!-- inv {"C-0066": {"params.runs": 5, "result.passed": 4, "result.failed": 1}} -->
- `attrd-wait-local`: 2 failed, each only `wait-local` (F-0004).
  <!-- inv {"C-0067": {"params.runs": 5, "result.passed": 3, "result.failed": 2}} -->
- `attrd-faults`: 3 failed, each only `wait-local` (F-0004).
  <!-- inv {"C-0068": {"params.runs": 5, "result.passed": 2, "result.failed": 3}} -->
- `attrd-election-sync`: all failed, each only `attrd-converge` (F-0007).
  <!-- inv {"C-0069": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaign `C-0074` (same commit and image) is the external checks of the runs of `C-0072`:

- `attrd-wait-cluster-merge`: all failed `wait-cluster-stable` (F-0005), and 2 also
  `cib-agree` (F-0010): node1, the DC after the merge, applied a CIB sync that lacked updates
  ordered before it, and its peers rejected the CIB it sent back.
  <!-- inv {"C-0074": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaign `C-0075` (commit `291c437`, same image) is the external checks of the
`attrd-faults` runs of seeds 500 to 504 at that commit:

- `attrd-faults`: 3 failed `wait-local` (F-0004), and 1 also `attrd-converge` (F-0003): after
  a partition, node1 kept its own values over ones that the other part had set for it later,
  and the other nodes kept those (by F-0003, they ignore node1's broadcast of its own).
  <!-- inv {"C-0075": {"params.runs": 5, "result.passed": 2, "result.failed": 3}} -->

Campaigns `C-0076` and `C-0077` (commit `77d2c73`, same image) are the external checks of the
runs of `C-0078` and `C-0079`:

- `attrd-faults`: 2 failed, each only `attrd-converge` (F-0003): on node3, its own value of a
  reboot attribute stayed empty while the other nodes held one (`local value '(unset)' takes
  priority`).
  <!-- inv {"C-0076": {"params.runs": 5, "result.passed": 3, "result.failed": 2}} -->
- `attrd-wait-cluster`: all failed `crash` and `sanitizer` (F-0002), and 2 also
  `wait-cluster-stable` (F-0005): a node answered a client before it had the protocol version
  of a peer rebooted after fencing. 3 also failed `bad-news`: in each, a controller that had
  become the DC could not reach its crashed attribute manager and exited, and pacemakerd
  stopped its node, as F-0002 describes. In two of them the test bed fenced that node and it
  came back; in the third, the same happened to both nodes of the part that kept quorum,
  which failed also `attrd-converge`, `cib-agree`, `quiesce` and `single-dc`.
  <!-- inv {"C-0077": {"params.runs": 5, "result.passed": 0, "result.failed": 5}} -->

Campaign `C-0080` (commit `fcda6d9`, same image) is the external checks of 10 runs of
`cib-merge-sync-stop`, which opens the window of F-0010 by fixed steps with a stop at a
point of code:

- `cib-merge-sync-stop`: all failed, each only `cib-replace-split` (F-0010): node1, behind
  its peers, applied a CIB sync that lacked its own update, ordered between the sync request
  and the sync, while node2 and node3 rejected it. In every run another sync soon repaired
  node1, so `cib-agree` passed.
  <!-- inv {"C-0080": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaign `C-0100` (commit `5bad471`, same image) is the external checks of 10 runs of
`cib-transaction-invalid`, which reproduces `findings/F-0015.md` by committing a CIB
transaction whose intermediate result fails schema validation (a libcib client on node1
creates a schema-invalid resource inside the transaction):

- `cib-transaction-invalid`: all 10 failed, each at least `crash` and `bad-news` (F-0015).
  In every run the commit made `pacemaker-based` hit the fatal assertion at
  `based_callbacks.c:1539` and abort on all three nodes; pacemakerd respawned it on all
  three in 9 runs, but in seed 8 node2 lost its cluster connection and pacemakerd did not
  respawn node2's `pacemaker-based` (nor `pacemaker-attrd`) before the run ended. The other
  failures, as the cluster did not always recover: `quiesce` (seeds 0, 3, 4, 5, 8),
  `single-dc` (3, 8), `cib-agree` (8), and `exclusive` (8: with fencing disabled, `p1` was
  judged active on two nodes).
  <!-- inv {"C-0100": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaign `C-0101` (commit `2a95cf3`, same image) is the external checks of 10 runs of
`cib-failed-create`, which reproduces `findings/F-0017.md` without faults by creates of two
objects of which the second exists already:

- `cib-failed-create`: all 10 failed, each only the check `cib-failed-create` (F-0017). In
  every run the first object of both creates in the `status` section stayed on all three
  nodes although the create failed; nothing stayed of the create in the `constraints` section.
  That a failed change has no effect is this project's expectation, not a documented promise.
  <!-- inv {"C-0101": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaign `C-0145` (commit `c8e1e13`, same image) is the external checks of 10 runs of
`cib-version-overflow`, which reproduces `findings/F-0011.md` without faults by setting each
version field of the CIB to `INT_MAX` and incrementing it. It is the first campaign whose check
`sanitizer` sees the reports of UBSan:

- `cib-version-overflow`: all 10 failed, each only `sanitizer`, `crash` and `bad-news` (F-0011). In
  every run UBSan reported the overflows in the CIB manager and the fencer of all three nodes, and
  after that of `num_updates` the controllers of two or three nodes exited over and over until a
  change of the configuration. The overflows of `epoch` and `admin_epoch` were refused.
  <!-- inv {"C-0145": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaigns `C-0157` to `C-0159` (commit `5f27489`, same image) are the external checks of 10 runs each
of three scenarios that provoke what the explorations of the controllers found, with fencing
disabled. They show that Pacemaker 2.1.11 can behave so, not how likely that is:

- `controld-finalize-vote`: all 10 failed, each only `sanitizer` and `crash` (F-0019). In every run the
  DC lost an election while the end of a join waited for a transition, and its controller crashed
  in `do_dc_join_finalize`. It was started again and the cluster settled.
  <!-- inv {"C-0157": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-sync-timeout` (two nodes): all 10 failed `crash`, `bad-news`, `single-dc`, `cib-agree` and
  `quiesce` (F-0020). In every run the DC rejected itself after the copying of its CIB had timed
  out once, and Pacemaker stopped on its node for good. 6 runs (seeds 1, 2, 5, 6, 8 and 9) also failed
  `exclusive`: node2 started `p2`, which was left running on the DC's node.
  <!-- inv {"C-0158": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-sync-timeout-alone` (one node): all 10 failed, each only `quiesce` and `single-dc` (F-0020).
  In every run the node stayed the DC, but was shown as offline to the end of the run.
  <!-- inv {"C-0159": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->

Campaign `C-0098` (commit `8cd9ce9`, same image) is the external checks of the 10 runs of
`cib-faults` above:

- `cib-faults`: 8 failed.
  <!-- inv {"C-0098": {"params.runs": 10, "result.passed": 2, "result.failed": 8}} -->
  - 6 failed `cib-replace-split` (seeds 5902 to 5905, 5907 and 5909). In each, the DC offered
    the join to a node alone that had been fenced and had restarted while it was parted, and
    asked it for its CIB, which the DC and the third node refused as older (F-0012). In 5 of
    them the node applied its own copy, which fails the check; in seed 5904 it refused it too.
    In seeds 5904 and 5907 the next join's copy of the DC's CIB was refused by the DC itself
    and the third node, and only the node that had restarted applied it, which fails the check
    as well: in seed 5904 the copy lacked a change of the configuration ordered before it
    (F-0010), in seed 5907 the two nodes had raised `epoch` without a change of the
    configuration (F-0014). That node's CIB then had a lower `epoch` than the others for 26 and
    37 seconds, until the next full join.
  - 2 failed `attrd-converge` (seeds 5906 and 5907), as nodes dropped the broadcast by which a
    node restores its own attribute value (F-0003).
  - 2 failed `wait-local` (seeds 5900 and 5905; F-0004).

Campaign `C-0099` (commit `ba644c6`, same image) is the external checks of the ten more runs of
`cib-faults` (seeds 5910 to 5919):

- `cib-faults`: 9 failed.
  <!-- inv {"C-0099": {"params.runs": 10, "result.passed": 1, "result.failed": 9}} -->
  - 8 failed `cib-replace-split`: by F-0012 in seeds 5914, 5916, 5918 and 5919, and by F-0010 in
    seeds 5910, 5911, 5913, 5917 and, with a second copy, 5916.
  - 2 failed `attrd-converge` (seeds 5913 and 5919; F-0003).
  - 2 failed `wait-local` (seeds 5911 and 5915; F-0004).

Campaign `C-0104` (commit `5086748`, same image) is the external checks of ten more runs of
`cib-faults` (seeds 5920 to 5929):

- `cib-faults`: 8 failed.
  <!-- inv {"C-0104": {"params.runs": 10, "result.passed": 2, "result.failed": 8}} -->
  - 6 failed `cib-replace-split`: by F-0012 in seeds 5921, 5922, 5924 and 5925, and by F-0010 in
    seeds 5920, 5926 and, with a second copy, 5924.
  - 1 failed `attrd-converge` (seed 5922; F-0003).
  - 4 failed `wait-local` (seeds 5921, 5926, 5927 and 5928; F-0004).

Campaign `C-0140` (commit `a950043`, same image) is the external checks of ten later runs of
`cib-faults` (seeds 5930 to 5939):

- `cib-faults`: 10 failed.
  <!-- inv {"C-0140": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
  - 7 failed `cib-replace-split`: by F-0012 in seeds 5930, 5931, 5932, 5934 and 5937, and by F-0010
    in seeds 5935, 5939 and, with a second copy, 5937.
  - 4 failed `attrd-converge` (seeds 5931, 5933, 5935 and 5938; F-0003).
  - 2 failed `wait-local` (seeds 5930 and 5936; F-0004).

Campaigns `C-0160` to `C-0164` (commit `660584d`, same image) are the external checks of the first 45
runs on which the validator of the controllers' traces was tried:

- `controld-finalize-vote` (seeds 10 to 19): all 10 failed, each only `sanitizer` and `crash` (F-0019),
  with the crash in `do_dc_join_finalize`.
  <!-- inv {"C-0160": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-sync-timeout` (seeds 10 to 19): all 10 failed `crash`, `bad-news`, `single-dc`, `cib-agree`
  and `quiesce` (F-0020), and 3 of them (seeds 11, 12 and 19) also `exclusive`, as in `C-0158`.
  <!-- inv {"C-0161": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-sync-timeout-alone` (seeds 10 to 19): all 10 failed, each only `quiesce` and `single-dc`
  (F-0020).
  <!-- inv {"C-0162": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `cib-partitions` (seeds 5835 to 5839): 3 failed. Seed 5838 failed `cib-replace-split` (F-0010), and
  seeds 5837 to 5839 failed `exclusive`, as can happen without fencing.
  <!-- inv {"C-0163": {"params.runs": 5, "result.passed": 2, "result.failed": 3}} -->
- `cib-faults` (seeds 5945 to 5954): 8 failed.
  <!-- inv {"C-0164": {"params.runs": 10, "result.passed": 2, "result.failed": 8}} -->
  - 8 failed `cib-replace-split`: by F-0012 in seeds 5945, 5948, 5949, 5950, 5952 and 5954, and by
    F-0010 in seeds 5951 and 5953.
  - 3 failed `wait-local` (seeds 5950, 5952 and 5953; F-0004).

Campaigns `C-0170` to `C-0177` (commit `448bf96`, same image) are the external checks of the 75 runs with
which the validator of the controllers' traces was tested ("The DC of a cluster" above):

- `controld-voter-leaves`, `controld-integration-timeout` and `controld-vote-damped` (seeds 10 to 19 each):
  all 30 passed. In each the log has the line for which the scenario waits, so the situation came about.
  <!-- inv {"C-0170": {"params.runs": 10, "result.passed": 10, "result.failed": 0}, "C-0171": {"params.runs": 10, "result.passed": 10, "result.failed": 0}, "C-0172": {"params.runs": 10, "result.passed": 10, "result.failed": 0}} -->
- `controld-finalize-vote` (seeds 20 to 29): all 10 failed, each only `sanitizer` and `crash` (F-0019),
  with the crash in `do_dc_join_finalize`.
  <!-- inv {"C-0173": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-sync-timeout` (seeds 20 to 29): all 10 failed `crash`, `bad-news`, `single-dc`, `cib-agree`
  and `quiesce` (F-0020), and 4 of them (seeds 20, 23, 28 and 29) also `exclusive`, as in `C-0158`.
  <!-- inv {"C-0174": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-sync-timeout-alone` (seeds 20 to 29): all 10 failed, each only `quiesce` and `single-dc`
  (F-0020).
  <!-- inv {"C-0175": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `cib-partitions` (seeds 5840 to 5844): 4 failed.
  <!-- inv {"C-0176": {"params.runs": 5, "result.passed": 1, "result.failed": 4}} -->
  - 3 failed `wait-local` (seeds 5840, 5842 and 5843; F-0004).
  - 1 failed `attrd-converge` (seed 5842; F-0003).
  - 1 failed `exclusive` (seed 5841): during a partition node2 started `p2`, which ran on node3 in the
    other part, as can happen without fencing.
- `cib-faults` (seeds 5955 to 5964): 7 failed.
  <!-- inv {"C-0177": {"params.runs": 10, "result.passed": 3, "result.failed": 7}} -->
  - 7 failed `cib-replace-split`: by F-0012 in seeds 5956, 5958, 5959, 5962, 5963 and 5964, and by F-0010
    in seed 5961, in a variant that the finding describes.
  - 1 failed `wait-local` (seed 5964; F-0004).

Campaigns `C-0196` to `C-0200` (commit `cbfab0d`, same image) are the external checks of 10 runs each of
five scenarios about the operations that the DC orders, with three nodes and fencing enabled. The first four
provoke what the explorations of the transitions found, by a slow agent and, but for the first, a client that
bans the resource from its node and a DC that dies meanwhile. They show that Pacemaker 2.1.11 can behave so,
not how likely that is:

- `controld-start-overtaken`: all 10 failed, each only `exclusive` (F-0023). The start had a
  timeout of 5 s and `cluster-delay` was 5 s, far less than the defaults. In every run the DC gave up a
  start that waited for the agent's metadata, and had the resource stopped there and started on another
  node. Then the first node began the start that had been given up.
  <!-- inv {"C-0196": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-start-earlier-dc`: all 10 failed, each only `exclusive` (F-0023). In every run a node began a
  start that the DC before had ordered, after the new one had started the resource on another node.
  <!-- inv {"C-0197": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-start-unreported`: all 10 failed, each only `exclusive` (F-0024). In every run the new DC started
  the resource on another node while the start that the DC before had ordered was under way.
  <!-- inv {"C-0198": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-join-stale-history`: all 10 failed, each only `exclusive` (F-0025). The new DC's controller was
  stopped for some seconds as it began to process the confirmations of the join. In every run the result of
  a start was in the CIB and was replaced by the older history once that controller went on, and the
  resource was started on another node. It was active on both to the end of the run, when the CIB and
  `crm_mon` showed it on one. In the three scenarios above, the cluster noticed and recovered the resource.
  <!-- inv {"C-0199": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-node-lost`: all 10 passed. In every run a node crashed after its controller had begun to carry
  out a start, and the DC had it fenced and started the resource on another node after that.
  <!-- inv {"C-0200": {"params.runs": 10, "result.passed": 10, "result.failed": 0}} -->

Campaigns `C-0235` to `C-0239` (commit `0277ac9`, same image) are the external checks of 10 runs each of five
scenarios about what clients ask of the controllers (seeds 10 to 19), with three nodes and fencing enabled. The
first four provoke what the explorations with requests of clients found. They, too, show that Pacemaker 2.1.11 can
behave so, not how likely that is:

- `controld-erase-awaited`: all 10 failed (F-0026). In every run the start of a resource failed whose history was
  erased while the start waited for the agent's metadata, and the controller of its node exited. In 9 runs the
  check `crash` failed, and no other. In seed 17 the DC had the node fenced meanwhile. That run ended in an error, as
  the cluster did not settle: the test bed boots a node so fast that its controller was still told of its own
  fencing, upon which Pacemaker stays down by design.
  <!-- inv {"C-0235": {"params.runs": 10, "result.passed": 0, "result.failed": 10, "result.errors": 1}} -->
- `controld-erase-stop-waits`: all 10 failed, each only `exclusive` (F-0027). The start had a timeout of 10 s and
  `cluster-delay` was 5 s, far less than the defaults. In every run a stop that waited behind a start was dropped
  as the history was erased, the DC took it for done, and the resource was started on another node while the start
  on the first was under way. The cluster then noticed and recovered the resource.
  <!-- inv {"C-0236": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-remove-refused`: all 10 failed, each only `removed-gone` (F-0028). In every run the CIB managers refused
  the change of a user who may only read the CIB, `crm_node` reported success, and the node stayed in the CIB.
  <!-- inv {"C-0237": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-remove-returns`: all 10 failed `removed-gone` (F-0029). In every run a node that was removed during a
  partition was in the CIB of the client's node again once the parts had met. Seed 15 also failed `cib-agree` and
  `cib-replace-split` (F-0010).
  <!-- inv {"C-0238": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-client-ops`: all 10 passed. In every run clients had the history of a resource erased, also during a
  start, and put a node in standby and took it out again.
  <!-- inv {"C-0239": {"params.runs": 10, "result.passed": 10, "result.failed": 0}} -->

Campaigns `C-0257` to `C-0259` (commit `4420b90`, same image) are the external checks of 10 runs each of three scenarios
in which a fenced node comes back (seeds 10 to 19), with fencing enabled. They show that Pacemaker 2.1.11 can behave
so, not how likely that is:

- `controld-fence-news-late`: all 10 failed `exclusive` (F-0031). In every run the DC heard that a node was fenced only
  when the node was back and ran a resource. When the node then hung, the DC started the resource on another node and had
  nobody fenced. Both ran it once the node went on, for 0.9 to 1.9 s, until the cluster noticed. Seed 19 also failed
  `cib-replace-split` (F-0010).
  <!-- inv {"C-0257": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-fenced-back-parted`: all 10 failed `exclusive` (F-0032). In every run each of two nodes ran both resources,
  for about 30 s, until the partition was healed, and none was fenced during it. Seed 13 also failed
  `cib-replace-split` and `cib-agree` (F-0010).
  <!-- inv {"C-0258": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-fence-news-prompt`: all 10 passed. It is the first of these without the delay: in every run the node that hung was fenced
  before the resource was started on another node.
  <!-- inv {"C-0259": {"params.runs": 10, "result.passed": 10, "result.failed": 0}} -->

Campaigns `C-0260` and `C-0261` (commit `c99e400`, same image) are the external checks of 10 runs each of two scenarios with
two nodes in which a controller and a node are lost at about the same time (seeds 10 to 19), with fencing enabled.
They, too, show that Pacemaker 2.1.11 can behave so, not how likely that is:

- `controld-dc-restarts-blind`: all 10 failed, each only `lost-noticed` (F-0033). In every run the crashed node was still a
  member in the CIB after 83 s, and was neither fenced nor its resource recovered before it was back.
  <!-- inv {"C-0260": {"params.runs": 10, "result.passed": 0, "result.failed": 10}} -->
- `controld-winner-dies`: 7 failed, each only `dc-missing` (F-0030). The node that was left named no DC in its answers from
  25 s to 185 s after the other had crashed, and elected itself only some 20 s after that had been booted again. In the 3 that passed (seeds 11, 14 and
  15) it got its own vote only after it had given up the role, which started its timer, as the finding describes.
  <!-- inv {"C-0261": {"params.runs": 10, "result.passed": 3, "result.failed": 7}} -->

The failures were triaged, and every failure in these 63 campaigns is accounted for:

- **Test bed problems** (`testbed/corpus/`): checks that took designed reactions of
  Pacemaker for errors.
- **Suspected bugs of Pacemaker** (findings, not confirmed by its developers):
  - `findings/F-0002.md`: pacemaker-attrd reads the integer keys of a table as pointers
    when a peer leaves, on every node where an `attrd_updater --wait=cluster` request is
    pending, and crashes in every observed case (the call IDs were small).
  - `findings/F-0003.md`: the broadcast by which a rejoining node restores its own
    attribute value is built with an element name its peers ignore. A stale value
    therefore stays on the other nodes and in the CIB.
  - `findings/F-0004.md`: the call ID by which pacemaker-attrd matches an update to a
    waiting `--wait=local` client is a per-node counter, so a peer's update with the same
    number answers the client early.
  - `findings/F-0005.md`: a node waits for the `--wait=cluster` confirmations only of the
    peers whose protocol version it has received since they last joined, so it does not
    wait for a peer that has joined again but not yet sent it.
  - `findings/F-0007.md`: the writer's synchronization after it wins an election can
    overwrite, on the other nodes, a newer value whose update was ordered before it.
  - `findings/F-0010.md`: after a merge, the DC can apply a CIB sync that lacks updates
    ordered before it, as the sync is a snapshot taken before its place in corosync's
    order. Its peers then reject the CIB it sends back, as their version is greater, so
    the DC's CIB differs from theirs until a later join that is offered to them too, or a configuration
    change.
  - `findings/F-0011.md`: a version field of the CIB at its documented maximum overflows when it is
    incremented. After a client's change of the status left `num_updates` negative, controllers
    failed until the configuration was changed; at the largest `epoch` the configuration
    cannot be changed.
  - `findings/F-0012.md`: a DC that offers the join to one node alone, which restarted or was
    parted from it, compares that node's CIB with the best answer of an earlier join, not with
    the CIBs of the present, and can ask it for a CIB older than its own.
  - `findings/F-0014.md`: a CIB manager that refuses an older copy leaves marks on its CIB, so
    that its next transaction or replacement by a client can take elements for moved and raise
    `epoch` without a change of the configuration.
  - `findings/F-0015.md`: a CIB transaction one of whose intermediate results fails schema
    validation makes `pacemaker-based` hit a failing assertion and abort; the commit is
    broadcast, so every node's CIB manager aborts at once.
  - `findings/F-0017.md`: a create of several objects in the `status` section that fails
    because one of them exists already leaves the objects before it in the CIB of every node.
  - `findings/F-0019.md`: a DC that loses an election while the end of a join waits for a transition
    reads the transition graph through a null pointer, and its controller crashes.
  - `findings/F-0020.md`: a DC whose synchronization of the CIB from itself fails once rejects itself
    in the next round of the join. Pacemaker then stops on its node, or, when there is no other
    node, the DC stays and does not count itself as a member.
  - `findings/F-0023.md`: a start that waits for the metadata of the agent begins although a later stop or a
    new DC has overtaken it, so the resource can be active on two nodes.
  - `findings/F-0024.md`: an operation that is under way as a node joins is missing in the history that the
    DC gets, so the DC may have a resource started on a second node meanwhile.
  - `findings/F-0025.md`: the confirmation of a join replaces a newer result of an operation by an older
    history, so a resource can stay active on two nodes without the cluster noticing.
  - `findings/F-0026.md`: to erase the history of a resource while its start waits for the metadata of the
    agent makes the start fail and the controller of the node exit, and the node may be fenced for that.
  - `findings/F-0027.md`: a stop that waits behind another operation counts as done when the history of the
    resource is erased, so the resource can be active on two nodes.
  - `findings/F-0028.md`: `crm_node --remove` reports success although the CIB manager refused the change.
  - `findings/F-0029.md`: a node that was removed while the DC was parted from the client's node is written into
    the CIB again by the DC.
  - `findings/F-0030.md`: a DC that loses an election waits without a DC if the winner goes down before it makes an offer.
  - `findings/F-0031.md`: a DC that hears of a fencing when the node is back forgets that the node has joined and what it
    runs, so a resource can run on two nodes.
  - `findings/F-0032.md`: a new DC does not have a lost node fenced if it neither knows what to expect of it nor what it runs,
    so the resources can run on two nodes.
  - `findings/F-0033.md`: a DC whose controller was started after a node was lost leaves that node in the CIB as a member.

`cluster/attrd-workload` reached its goal of 20 runs without failures with 25 runs, 20 under
the earlier checks (`C-0003`) and 5 under the current ones (`C-0034`), and now fails on F-0004
(`C-0066`: its commands include `--wait=local`). `cluster/fencing` has reached its goal: its
only failures, in `C-0005`, were problems of the test bed. `cluster/faults` has more runs than
its goal of 20, but fails on F-0003 and F-0004 (also `C-0068`, `C-0075`, `C-0076`). With the scenario
`cib-faults` it fails on F-0004, F-0010 and F-0012 (`C-0098`, `C-0099`, `C-0104`, `C-0140`, `C-0164`,
`C-0177`), on F-0003 (the first four of these) and on F-0014 (`C-0098`), and with `cib-partitions` on
F-0010 (`C-0163`) and on F-0003 and F-0004 (`C-0176`).
`cluster/attrd-wait-cluster` fails on F-0002 (`C-0002`, `C-0038`, `C-0077`) and F-0005
(`C-0077`), and `cluster/attrd-wait-local` on F-0004 (`C-0010`, `C-0036`, `C-0067`).
`cluster/attrd-rejoin` fails on F-0003 (`C-0008`, `C-0009`). `cluster/attrd-rejoin-hang` fails
on F-0003 (`C-0061`). `cluster/attrd-wait-cluster-merge` fails on F-0005 (`C-0062`, `C-0074`)
and F-0010 (`C-0074`), and `cluster/attrd-election-sync` on F-0007 (`C-0063`, `C-0069`).
`cluster/cib-merge-sync-stop` fails on F-0010 (`C-0080`), `cluster/cib-transaction-invalid`
on F-0015 (`C-0100`), `cluster/cib-failed-create` on F-0017 (`C-0101`),
`cluster/cib-version-overflow` on F-0011 (`C-0145`), `cluster/controld-finalize-vote` on F-0019
(`C-0157`, `C-0160`, `C-0173`), `cluster/controld-sync-timeout` and
`cluster/controld-sync-timeout-alone` on F-0020 (`C-0158`, `C-0159`, `C-0161`, `C-0162`, `C-0174`,
`C-0175`), `cluster/controld-start-overtaken` and `cluster/controld-start-earlier-dc` on F-0023 (`C-0196`,
`C-0197`), `cluster/controld-start-unreported` on F-0024 (`C-0198`),
`cluster/controld-join-stale-history` on F-0025 (`C-0199`), `cluster/controld-erase-awaited` on F-0026 (`C-0235`),
`cluster/controld-erase-stop-waits` on F-0027 (`C-0236`), `cluster/controld-remove-refused` on F-0028 (`C-0237`),
`cluster/controld-remove-returns` on F-0029 and F-0010 (`C-0238`), `cluster/controld-fence-news-late` on F-0031 and F-0010
(`C-0257`), `cluster/controld-fenced-back-parted` on F-0032 and F-0010 (`C-0258`),
`cluster/controld-dc-restarts-blind` on F-0033 (`C-0260`), and `cluster/controld-winner-dies` on F-0030 (`C-0261`). `cluster/controld-voter-leaves`,
`cluster/controld-integration-timeout`, `cluster/controld-vote-damped`, `cluster/controld-node-lost`,
`cluster/controld-client-ops` and `cluster/controld-fence-news-prompt` have
reached their goals of 10 runs without failures (`C-0170` to `C-0172`, `C-0200`, `C-0239`, `C-0259`). Among the test bed's
campaigns, the faults `hang`, `fence-failure`, `agent-failure` (also `C-0239`), `delay` (`C-0170` to `C-0172`),
`partition` (`C-0172`), `daemon-crash` (`C-0170`) and `crash-reboot` (`C-0200`) have a campaign without
failures. For the last four these are only the scenarios just named: every other campaign that used them
failed on a finding.

## What is not covered

Anything outside the modeled subset; the parts of Pacemaker the model does not follow (the
cluster stack, I/O, timing, concurrency between daemons unless modeled explicitly); the
XML parsing of the oracle's input and output, which belongs to the test harness; and the
correctness of the C compiler and of the libraries Pacemaker links with.
