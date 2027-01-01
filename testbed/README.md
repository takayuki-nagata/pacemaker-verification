# The multi-node test bed

A Pacemaker 2.1.11 cluster of three nodes, run inside one container of the oracle image
(`oracle/Containerfile`), with faults injected from the fault vocabulary
(`coverage/faults.json`), concurrent client commands from every node, Pacemaker built with
AddressSanitizer and UBSan, a trace of every run, and checks made from outside that need no
model of Pacemaker. The runs are recorded as `testbed` campaigns (`coverage/README.md`).

What a passing run shows is limited: in that run, under that schedule of commands and
faults, none of the checks below found a problem. It is evidence, not proof, and it says
nothing about what a successful command guarantees; that is for trace validation against
a model.

## Running it

The container needs root with three capabilities and unmasked `/proc` and `/sys` (with
rootless podman, the capabilities hold only in the container's user namespace):

```
podman run --rm --cap-add SYS_ADMIN --cap-add NET_ADMIN --cap-add NET_RAW \
    --security-opt unmask=ALL --security-opt label=disable \
    -v "$PWD":/workspace -w /workspace <oracle image> \
    python3 -I testbed/run.py run attrd-basic --seed 0 --runs 5
```

- `testbed/run.py up [--hold S] [--selftest-sanitizer]` starts, configures, checks and stops
  a cluster.
- `testbed/run.py run SCENARIO --seed N --runs K` makes K runs with the seeds N, N+1, ...
  A run's files are kept in `.lake/testbed/runs/<scenario>-<seed>/` (`--out`):
  - `summary.json` holds the checks' results.
  - `plan.json` is the schedule.
  - `events.jsonl` is the trace.
  - `snapshot.json` is the final state.
  - `node<i>/` is the node's disk with its logs.
- A run that cannot be carried out (the cluster does not start or settle, a command of the
  test bed fails) is recorded as failed, with its `error` in `summary.json` and the trace
  of what it did, and the next seed runs. The exit status is then 2.
- `--resume` finishes an interrupted series. A run that has a `summary.json` is taken from
  it, a run that could not be carried out included (to try that seed again, remove its
  directory). A run directory without one, cut short, is made again. The summary records
  the commit and the image (where `--campaign` and `--image` give them), and a run recorded
  with others is an error, so that a campaign records one tree. Without `--resume`, an
  existing run directory is an error.
- `--campaign FILE --image TAG` also writes a campaign record of the runs, for
  `scripts/inventory add-campaign`. As for the differential tests, a campaign records a
  committed, clean tree. Runs that could not be carried out count as failed, and also in
  `errors`.
- A run keeps several megabytes of logs and trace: on a host whose disk is shared, remove
  the runs of a series once its campaign is recorded.

The faults that cannot be injected on a host are skipped and named in the run's summary
(`skipped_faults`). Only the faults actually injected are listed in the campaign. In
particular, `delay` needs the kernel's `sch_netem` module.

## How a node is built

- **Network.** Each node `node<i>` has its own network namespace, joined by a veth pair
  to a bridge in a separate namespace.
  - Addresses are `198.18.0.<i>`, from the benchmarking range, which is not used on real
    networks.
- **Processes.** Each node's processes are in a cgroup of its own. That is how a node is
  frozen (hang) or powered off (crash, fencing) at once.
- **Namespaces and mounts.** Each node has its own mount, UTS, IPC and PID namespaces.
  `testbed/node-init.sh` is the node's first process:
  1. It mounts the node's disk over `/etc/corosync`, `/var/lib/corosync`,
     `/var/lib/pacemaker` and `/var/log`.
  2. It mounts fresh tmpfs over `/run`, `/tmp` and `/dev/shm`.
  3. It starts corosync, then `pacemakerd` from `/opt/pacemaker-san`.
- **corosync.** corosync uses the `udpu` transport, not knet.
  - knet requires socket buffers that a rootless container may not set.
  - The membership and ordering protocol (totem) is the same, but nothing is encrypted.
  - corosync is kept in the node's cgroup (`move_to_root_cgroup: no`) so that freezing
    and killing the node reach it.
- **Crashes.** A crash loses what a real crash loses: processes, `/run` and shared memory.
  The disk is kept, wiped, or has its CIB replaced by an earlier copy.
- **Client commands.** They run in the node's namespaces and cgroup through `nsenter`, so
  they hang with the node.

The test agents talk to the driver through the directory `/testbed-ctl`, which every node
shares:

- `fence_testbed` asks the driver to fence a node. The driver really powers the node off
  before it answers success, unless the fault being injected says otherwise.
- The OCF agent `ocf:testbed:Probe` writes every start and stop to a shared ledger. The
  driver can make an action fail, hang or be late, `meta-data` among them, which the
  controller runs before every start.

The driver also copies the client helpers in `testbed/clients/` into `/testbed-ctl/clients`,
so that a scenario step can build and run one on a node, against the same Pacemaker prefix
the daemons use. The two C programs are each built and run by the script of the same name:

- `cib-txn-invalid.c` uses libcib's transaction API to reproduce finding F-0015 (CIB
  transactions have no `cibadmin` interface).
- `controld-busy.c` asks the node's controller for the list of nodes over and over until the
  controller has used a given number of seconds of processor time (user time), which is what
  controllers with the same feature set compare in an election (used by most of the scenarios
  `controld-*`).
- `node-stop.sh` stops Pacemaker and then corosync in good order. The node counts as running until a
  `crash-reboot` fault ends it, whose heal boots it again.
- `corosync-nodelist.sh` takes a node out of the node's `corosync.conf`, puts it back, or has corosync on
  all nodes that are up read their files again.
- `as-reader.sh` runs a command as a user who may connect to Pacemaker and is subject to its ACLs.

Pacemaker is configured with:

- fencing enabled, through one `fence_testbed` device;
- two primitives `p1` and `p2`;
- a clone `c1` of `Probe`.

A scenario may override the cluster properties the driver sets (`PROPERTIES` in
`testbed/run.py`, for example `stonith-enabled`) with its `properties`, and may have Corosync's
`two_node` set if it has two nodes (`"two_node": true`): one of them has quorum alone then, once
it has seen the other. `cib-partitions`
disables fencing that way: random commands that change the CIB's status and configuration, under
two partitions, a delay and a kill of the attribute manager, without a node that restarts,
as the validation of its runs against the model of the CIB managers (below) needs. Without
fencing, both sides of a partition go on by themselves, so the check `exclusive` can fail.
`cib-faults` runs the same commands with fencing, so that nodes restart from the CIB on their
disk: under a partition, a hang, a crash that keeps the disk, a delay and a kill of the
attribute manager. `cib-transaction-invalid` disables fencing too: a single client commits a
CIB transaction whose intermediate result fails schema validation, which aborts
`pacemaker-based` on every node (finding F-0015); its runs fail the `crash` and `bad-news`
checks.

## Faults

| Fault | Injected by | Healed by |
|---|---|---|
| `delay` | netem on the node's interface; with a `daemon`, a pause of that daemon of the node (SIGSTOP), in steps only, at once or, with a `point`, when the daemon reaches a function (see "Stops at a point of code") | removing the qdisc; SIGCONT |
| `partition` | nft rules dropping the other group's traffic (one direction only when `asymmetric`, which is stress) | removing the rules |
| `hang` | freezing the node's cgroup | thawing it |
| `crash-reboot` | killing the node's cgroup, then booting from its disk (`keep`, `wipe`, or `old`: the CIB of a snapshot taken before the activity) | the boot |
| `daemon-crash` | SIGKILL of one subdaemon | pacemakerd's respawn |
| `fence-failure` | the fence service answers `fail`, never (`hang`) or `late`, while one node is frozen so that it gets fenced | answering `pass` again, thawing the node |
| `agent-failure` | a rule making an action of `Probe` fail, hang or wait | removing the rules |

A pause stands for a slow process: what the kernel delivers to the daemon meanwhile (its
corosync messages, its clients' requests) waits, and the rest of the node goes on. It is a
delay in the fault model, not a hang: the node stays in the membership. pacemakerd checks
each subdaemon over IPC every few seconds and kills one that has failed to answer five
times, so a pause must stay well under half a minute.

Faults are placed in disjoint windows of a run. After the activity every fault is healed,
nodes that are off are booted, and the driver waits until the cluster settles.

## Steps

A scenario can give `steps` instead of `ops` and `faults`. The driver then carries out a
fixed sequence, one step after another, so that a reproduction depends on timing only where
the steps leave it to the cluster (for example, with fencing enabled, the fence service
boots a fenced node again 5 s after the fencing, whatever the steps do). That may be before Corosync on the
other nodes has formed a membership without the node. Its new controller can then still be told of its own
fencing, upon which Pacemaker stays down there by design, and the run ends in an error, as the cluster does not
settle (seed 17 of `C-0235`).
The forms are in `workload.py`:

- `command`: runs a command on a node. An exit status other than the step's `rc` (0 by
  default; a list allows several) is an error of the run. With `background`, the command is
  started and the next step follows at once; a later `wait` for it (`command`, with `of` the
  command's step) checks its exit status.
- `fault`: injects a fault, written as the planned faults are, with an optional `name`. A
  `delay` with a `daemon`, a `point` and candidate `nodes` (instead of a `node`) stops the
  daemon of whichever of those nodes first reaches the point (next section).
- `heal`: heals the fault with that name, or with that id when it has none (two faults of
  one kind in effect at once need names).
- `wait`, which may wait for:
  - `node-offline`: every other running node that is not frozen sees the node offline;
  - `node-online`: every node sees the node online;
  - `settled`: as after the activity;
  - `attribute`: a node's attribute manager gives a value of an attribute for a host;
  - `command`: a background command has ended;
  - `log`: a line of a daemon that contains a text (as it is, not a pattern) was written to
    a node's `pacemaker.log` since the step before began. A line that the step before
    causes at once is not missed.
  - `stopped`: the daemon of a stop at a point (`stop`, the fault's name) has stopped. A
    stop must be waited for before it is healed.

  A wait that does not hold within its `timeout` is an error of the run.

Commands, faults and heals are recorded as for the other scenarios, and each step is
recorded between `step-start` and `step-end` events. After the last step, the run goes on as
after the activity: every fault is healed, the cluster settles, and the snapshot and the
checks follow. As for the other scenarios, the snapshot and `attrd-converge` cover only
the scenario's `attributes` and their `r-` forms.

## Stops at a point of code

A pause begun by the driver comes late for a window that opens inside one daemon's handling
of a message: by the time a log line shows that the daemon got there, it has gone on. A
stop at a point stops the daemon in the kernel when it enters a function (or, with
`"return": true`, returns from it):

```json
{"fault": {"id": "delay", "name": "sync", "daemon": "pacemaker-based",
           "point": {"function": "cib_process_sync"}, "nodes": ["node2", "node3"]}},
...
{"wait": "stopped", "stop": "sync", "timeout": 60},
...
{"heal": "sync"}
```

`point` may also name a library of the build that has the function (`"object"`: `libcib`,
`libcrmcluster` or `libcrmcommon`). The daemon of the first of the `nodes` to reach the
point stops (with SIGSTOP from the probe), and only that one. Like a pause, the stop is a
`delay` of the fault model: the daemon's messages and requests wait, and nothing in it is
changed. It is recorded when it happens, as a `fault` event with the node that stopped and,
in `begun`, the time the helper saw the stop (the process had already stopped), and healed by
the driver's SIGCONT. The fault step itself only asks for the probe, recorded as a
`probe-armed` event.

The container cannot attach probes (a rootless container has no BPF), so a helper on the
host does it: `host-probe.sh DIR`, where DIR is the absolute path of `.lake/probe` in the work
tree the container mounts as `/workspace`, as the host sees it. Start it before the runs, as
the user that runs the container, and from a copy outside the mounted tree taken from a
commit (`git show HEAD:testbed/host-probe.sh > ~/host-probe.sh`), since the container can
write the tree; it serves requests until `DIR/quit` exists. The driver and the helper
exchange files in that directory (`testbed/probe.py`). It needs:

- root through `sudo` for `bpftrace` (the helper runs only `bpftrace` as root), with
  `--unsafe` for `signal()`, which stops the process; the program runs no commands;
- `bpftrace` on the host (0.26 was used; the campaign records the version in
  `params.bpftrace`, the run's summary in `bpftrace`), and a kernel with uprobes,
  `bpf_send_signal` (5.3 or later) and BTF, which tells the nodes apart by their UTS
  namespace (bpftrace itself supports 5.15 or later; it worked on CentOS Stream 9's 5.14).

The helper takes from a request only values it checks against fixed rules: a daemon of a
fixed list, an object of the list above, a C identifier, nodes `nodeN`, entry or return,
and the longest stop. It finds the file to probe in the container's tree, through
`/proc/<pid>/root` of a process of the daemon, and takes it only if its path has plain
characters and no link below that root. These go into a fixed program; nothing the
container writes runs as code on the host. The helper works inside DIR and replaces the
files it writes there, never writing through a link. What remains to the container is the
choice of the file probed, should it swap a directory of its tree between the helper's
check and bpftrace's attach; the probe still stops only a process named as the daemon in a
UTS namespace named `nodeN`.

If the driver has not healed a stop within 10 s (`MAX_STOP` in `testbed/probe.py`, under
pacemakerd's limit), or within the `max_stop` seconds that the `point` gives (at most 60, for
a stop that has to outlast a timeout of Pacemaker), the helper lets the daemon go on by
itself, and the run ends with an error (checked at the heal, or at the end of the steps when
`heal-all` ends the stop). `pacemakerd` kills a daemon that fails five checks in a row, about
30 s or more after it stopped; a longer stop ends that way first, without this error, and the
check `crash` reports the respawn. The helper also lets a stopped daemon go on when it quits
or the driver cancels the request. A probe that does not attach within a minute, or a stop
that does not happen within the wait's `timeout` (at most 600 s), is an error of the run too;
the helper counts its 600 s from the attach, so the steps between the fault and its wait take
from that time. A probe acts on every process that maps the file, the test bed's containers on
the same host included: run one test bed at a time on a host with the helper.

`cib-merge-sync-stop` (target `cluster/cib-merge-sync-stop`) uses such a stop to reproduce
`findings/F-0010.md`, with fencing disabled.
1. node1 is parted from node2 and node3. node2 sets `a1`, and the step waits until node3
   has it. node2 then updates its CIB 30 times (`cibadmin -M` of a transient attribute), so
   that node2's and node3's `num_updates` are well ahead of node1's when the partition
   heals. node1's controller, the DC of node1's own partition, also updates node1's CIB
   meanwhile; were node1's CIB the newer one, it would reject the sync like the others.
2. A stop is armed on the CIB managers of node2 and node3 at `cib_process_sync`, and the
   partition heals. After the merge, the DC asks the node with the best CIB, node2 or node3
   (or itself, when it is one of them), to sync it to all; that node's CIB manager stops as
   it begins processing the request, before it takes its CIB.
3. node1 updates its CIB (`cibadmin -M`). The CIB manager forwards the update to all and
   applies it when corosync delivers it, so it is ordered after the request (in time, when
   the DC syncs its own CIB and the request is local) and before the sync, which the
   stopped manager has not sent yet.
4. The stop is healed: the manager takes its CIB, without node1's update, as the sync and
   broadcasts it. node2 and node3 have counted node1's update and reject the sync; node1 is
   behind it and applies it, losing its own update.

The run is expected to fail `cib-replace-split`. It can also fail `cib-agree`, normally only
when node1 is the DC after the merge (F-0010: the DC's ping does not repair a DC that is
behind its peers) and no later sync repairs it; which node wins the election, the steps
cannot set. A node1 that is not the DC is repaired by the DC's next ping.

`controld-sync-timeout` (target `cluster/controld-sync-timeout`, two nodes) and
`controld-sync-timeout-alone` (one node) use a longer stop, for `findings/F-0020.md`, with
fencing disabled.
1. With two nodes, node1's controller is first kept busy (`controld-busy`) so that it wins the
   next election. A stop is armed on node1's CIB manager at `cib_process_sync`, and a change
   of the `status` section with `cibadmin` makes the DC start an election and a join.
2. At the end of the join the DC asks the CIB manager of the node with the best CIB, its own
   when no other is better, to copy it to all nodes; node1's CIB manager stops as it begins
   processing that. Should node2 have the better CIB, nothing stops, and the run ends with an
   error: the rejection of another node is not what the finding is about.
3. It goes on as soon as the controller's log says that it gave up on the request, which it
   does after 30 s (10 s for each active node and 10 s more, but at least 30 s, so three nodes
   would make it 40 s). `pacemakerd` checks one of six daemons every second and waits 2 s for
   one that does not answer, so the fifth failed check comes 30 s to 37 s after the stop, by our
   reading. In the runs where it comes first, `pacemakerd` kills the CIB manager, and the run
   shows nothing about the finding.

The finding expects the DC to reject itself in the next round. With another node, Pacemaker then
stops on the DC's node, and the run fails `crash`, `quiesce` and others. Alone, the DC stays and
does not count itself as a member, `crm_mon` shows it offline, and the run fails `quiesce` and
`single-dc`. A run that passes did not reproduce the finding.

`controld-finalize-vote` (target `cluster/controld-finalize-vote`) is for `findings/F-0019.md`:
three nodes, fencing disabled, and no stop at a point.
1. `p1` is stopped and tied to node1. node1's controller is kept busy until it has used 15 s
   of processor time (`controld-busy`), and a change of the `status` section with `cibadmin`
   makes the DC start an election, which node1 wins; a step checks that it is the DC.
2. node2's controller is kept busy until it has used 30 s. That changes nothing yet, since
   nothing starts an election.
3. `p1` is started with a delay of 15 s in its agent, and node3's controller is killed. The
   respawned one joins, and the end of the join waits for the transition. A second request
   to join may be left in the queue of node1's controller, whose state machine is stalled
   until something triggers it. It would take the DC back to making offers just when the
   election comes, and the vote would not meet the wait. So `crmadmin -S node1`, six times
   in about 3 s, first makes the controller process its queue (one trigger may only move the
   put-off end of the join behind the request).
4. Another change of the `status` section starts an election, which node1 loses.

The finding expects node1's controller to crash as it gives up the role of DC, so that the run
fails `sanitizer` and `crash`. A run that passes did not reproduce the finding.

Three scenarios bring about situations of the election and the join that the other runs did not show,
so that the validator of the controllers' traces meets them (`--model controld`, below). They were
written after `mutate.py` had shown which errors of the model no run revealed, reproduce no finding,
and are expected to pass. All have three nodes and fencing disabled, and use `controld-busy` to choose
who wins an election and a change of the `status` section with `cibadmin` to start one.

- `controld-voter-leaves` (target `cluster/controld-voter-leaves`): node2's controller is paused and
  node3, the DC, starts an election, in which it counts its own vote and node1's and waits for node2's.
  Node1's controller is then killed, which takes its vote back, and node2's goes on as soon as node1's
  has been started again. The new controller of node1 has not voted, so node3 goes on waiting (a step
  waits for its log to say so), until node2, which has had no DC for 20 s (`dc-deadtime`), starts the
  next election.
- `controld-integration-timeout` (target `cluster/controld-integration-timeout`): node2's CIB manager is
  paused and node3, the DC, starts an election. Node2's controller votes, but does not answer the offer
  to join, for which it asks its CIB manager for the CIB's version. The DC's timer for the offers
  (`join-integration-timeout`, set to 10 s) runs out, which a step waits for, and the CIB manager goes
  on, well before `pacemakerd` would kill it (see `controld-sync-timeout`). The DC does not finish the
  join without node2: it makes new offers as node2's answer comes, and finishes with all three.
- `controld-vote-damped` (target `cluster/controld-vote-damped`): `p1` and `p2` are stopped, since
  both parts may run one without fencing. The controllers are made to prefer node2 to node1 and node1
  to node3. Node3 is parted from the others and becomes the DC of its part. When the parts merge,
  node3's controller is stopped where it votes (`election_vote`). Node2 votes too, and once node1 has
  lost to that vote, node3 goes on. Its vote reaches node1 within 2 s of the loss, and node1 does not
  call for a new election, although it is preferred to node3; a step waits for its log to say so. The
  stop needs `host-probe.sh`.

- `controld-client-ops` (target `cluster/controld-client-ops`): no fault but a slow start. The history of
  `p1` is refreshed while nothing is under way, a clean-up finds no failure and erases nothing, node2 is put
  in standby and back, and the history is refreshed twice while the start of `p1` on node2 takes 10 s. It
  brings about most of the log lines on erasures that the checks of `design_controld_clients.py` read (see
  "Layout"), but no operation on a resource that is gone, and no node is removed.

Five scenarios are about the operations that the DC orders. All have three nodes, and fencing stays
enabled. `p1` prefers node2 and is started there while node1 is the DC, which `controld-busy` and a change
of the `status` section bring about. The agent of `p1` on node2 is slow. The first four
reproduce findings and are expected to fail `exclusive`, as `p1` is active on two nodes. A run that passes did
not reproduce the finding, and one that ends in an error shows nothing either way.

- `controld-start-overtaken` (target `cluster/controld-start-overtaken`, `findings/F-0023.md`): the action
  `meta-data` takes 20 s, and the controller waits for it before it begins the start. The start has a
  timeout of 5 s and `cluster-delay` is 5 s, so the DC gives it up after 10 s, has `p1` stopped on node2 and
  starts it elsewhere. Nothing else goes wrong: no daemon is killed, and no client moves `p1`.
- `controld-start-earlier-dc` (target `cluster/controld-start-earlier-dc`, `findings/F-0023.md`):
  `meta-data` takes 20 s, too. Meanwhile a client bans `p1` from node2 and node1's controller is killed, so
  that node3 becomes the DC, whose controller was made to win the next election. Were it node2, its controller
  would be idle when the metadata comes, and refuse the start.
- `controld-start-unreported` (target `cluster/controld-start-unreported`, `findings/F-0024.md`): the same,
  but it is the start itself that takes 15 s.
- `controld-join-stale-history` (target `cluster/controld-join-stale-history`, `findings/F-0025.md`): the
  start takes 14 s, a client bans `p1` from node2, and node1 crashes. Node3 becomes the DC in the same
  way, and its controller is stopped where it processes the first confirmation of the join
  (`do_dc_join_ack`), whosever it is. It goes on once node2, which has confirmed before, has finished the
  start and had a second to write the result to the CIB. Node1 crashes, rather than only its controller, so
  that no controller joins again at once, which might have the history sent anew. The stop needs
  `host-probe.sh`.
- `controld-node-lost` (target `cluster/controld-node-lost`): node2 crashes while `p1` starts there. The DC
  gives up the operation, has node2 fenced and starts `p1` elsewhere. It reproduces no finding and is expected
  to pass.

Without the ban, the new DC might choose node2 again, which `p1` prefers.

Four scenarios reproduce findings about what clients ask for. They have three nodes and fencing enabled,
and need no `host-probe.sh`. Again, a run that passes did not reproduce the finding.

- `controld-erase-awaited` (target `cluster/controld-erase-awaited`, `findings/F-0026.md`): node1 is the DC,
  and `p1` is started on node2, where the action `meta-data` takes 10 s. While the controller waits for it,
  the history of `p1` there is refreshed. The start fails once the metadata is there, and node2's controller
  exits: the run is expected to fail `crash`.
- `controld-erase-stop-waits` (target `cluster/controld-erase-stop-waits`, `findings/F-0027.md`): `meta-data`
  takes 12 s and the start 9 s, with a timeout of 10 s and a `cluster-delay` of 5 s. So the DC gives the start
  up after 15 s, 3 s after it has begun, and orders a stop, which waits in the executor. Then the history is
  refreshed. The run is expected to fail `exclusive`, as the stop counts as done and `p1` is started
  elsewhere. Two things are arranged for that: `p1` is banned from node2 during the start, and the two
  attributes that record the failure have a write delay of 10 s, since a change of them in the CIB ends
  the transition of the DC, which then starts nothing.
- `controld-remove-refused` (target `cluster/controld-remove-refused`, `findings/F-0028.md`): node3 is stopped,
  powered off and taken out of `corosync.conf` on the others. A user whom the ACLs let read only removes it
  with `crm_node --remove`, which exits with 0 although the CIB manager refuses the change: the run is
  expected to fail `removed-gone`. Then root removes it, for comparison.
- `controld-remove-returns` (target `cluster/controld-remove-returns`, `findings/F-0029.md`): node3 is taken out
  in the same way, node2 is the DC, and node1 and node2 are parted. Root removes node3 on node1. As the two
  meet again, node2's controller, which the request did not reach, still knows node3 and writes it into the
  CIB: the run is expected to fail `removed-gone`. What shows the finding is that node3 is "again among the
  nodes of the CIB on node1"; that node2 still knows it is only what the partition brings about. Neither part
  has quorum meanwhile, so no node is fenced.

In the last two of these, node3 is put back into `corosync.conf` and booted before the run is judged, since the
other checks expect all nodes. While it is away, no step can wait for the cluster to settle.

Three scenarios are about a node that was fenced and is back. Fencing is enabled, and none needs
`host-probe.sh`.

- `controld-fence-news-late` (target `cluster/controld-fence-news-late`, `findings/F-0031.md`): node1 is the DC, and the device runs on
  node3. Node2 is stopped in good order and then rebooted by `stonith_admin` on node3, so that the DC
  does not ask for a fencing itself. The fencer of node1 is paused meanwhile, for about 9 s, until node2 has
  joined and started `p1`. The news that node2 was fenced come to the DC then, which erases its records of node2
  and expects it to be down. Node2 hangs 4 s later, and the DC starts `p1` elsewhere without having it fenced:
  the run is expected to fail `exclusive`. As node2 goes on again, a run may also fail `cib-replace-split` (F-0010).
  A hang is used as a node that is only parted loses quorum and stops
  `p1` at about the time that the DC starts it.
- `controld-fence-news-prompt` (target `cluster/controld-fence-news-prompt`): the same without the pause, for
  comparison. Node2 is fenced before `p1` is started elsewhere, and the run is expected to pass.
- `controld-fenced-back-parted` (target `cluster/controld-fenced-back-parted`, `findings/F-0032.md`): two nodes with `two_node`. Node2 is
  rebooted by `stonith_admin` and parted from node1 when its controller has started but not joined; the
  controller of node1, the DC, is paused for that. Both parts have quorum. Neither has the other fenced, and both
  run `p1` and `p2`: the run is expected to fail `exclusive`.

`controld-winner-dies` (target `cluster/controld-winner-dies`, `findings/F-0030.md`): two nodes are parted until each
is a DC, and meet again. Node1's controller, which was made to win, is stopped where it counts the first vote
(`do_election_count_vote`), so that it has sent a vote but sends no second one and no offer to join, and node1
crashes 3 s later. Node2 has given up the role and waits. The run is expected to fail `dc-missing` if node2's own vote
reached it before node1's: one that comes after it gave up the role has it start an election 20 s later, and the
run passes, which the scenario does not prevent. A run that passes did not reproduce the finding. The stop needs `host-probe.sh`.

`controld-dc-restarts-blind` (target `cluster/controld-dc-restarts-blind`, `findings/F-0033.md`): two nodes with `two_node`, and fencing
enabled. Node1 is the DC and `p1` runs on node2. Node1's controller is paused, node2 crashes, and 8 s later the
controller is killed, so that the one started in its place never sees node2 as a member, nor leave. It knows node2
from Corosync's list of nodes, but without a state, and writes no `node_state` for such a node. So when it is the DC,
node2 stays in the CIB as the member that it was, is not fenced, and `p1` counts as running there: the run is
expected to fail `lost-noticed`. If Corosync notices the loss only after the kill, the run passes and did not
reproduce this. It needs no `host-probe.sh`.

`cib-failed-create` (target `cluster/cib-failed-create`) reproduces `findings/F-0017.md`
without faults: three creates of two objects each, which fail because the second object exists
already.
1. Two new objects of the `status` section have the same id.
2. The second object of the `status` section is node1's state, which the section has.
3. For comparison, two new constraints have the same id.

Every node is asked for the first object before each create and, once the cluster has
settled, after it. The run is expected to fail `cib-failed-create` on every node for the first
two and not for the third. The version of node1's CIB is queried around each create as well,
for the reader of the trace: no check judges it, since other updates may raise it.

`cib-version-overflow` (target `cluster/cib-version-overflow`) reproduces
`findings/F-0011.md` without faults: each version field of the CIB is set to 2,147,483,647
(`INT_MAX`), its documented maximum, and then incremented. Every node is asked for the version
after each step.
1. `num_updates` is set (to one less: the change itself adds one), and the `status` section
   changed. The schema is not checked for a request of that section, so the overflowed value
   stays, negative in this build. Other requests that modify the CIB are then refused, as it no
   longer conforms to the schema: among them the attribute manager's transactions and the
   controllers' updates of the node list, on whose failure a controller exits, to be respawned and
   fail again. It begins with the election that the DC starts when a client changes the
   status. The steps set `a1` and ask the CIB for it, for the reader of the trace: no check judges
   the answer. They wait 10 s twice here, as the cluster does not settle. A change of the
   configuration sets `num_updates` to 0, and the cluster recovers. The fencer, which applies
   each patchset to a copy of the CIB, overflows as well, in `xml_patch_version_check`.
2. `epoch` is set. A change of the configuration is refused by the schema (exit status 78), and
   `cibadmin --bump` as older than the CIB (103).
3. `admin_epoch` is set, with `epoch` 0. `cibadmin --erase` is refused as older (103), and the
   configuration can be changed again.

The run is expected to fail `sanitizer`, and `crash` and `bad-news` for the controllers in the first
part. UBSan reports a place once per process, so the overflow of `cibadmin --erase`, in the
same line as that of `--bump`, has no report of its own.

`attrd-rejoin-restart` and `attrd-rejoin-fenced` are such scenarios, written to reproduce
`findings/F-0003.md`. In each, the other nodes hold a reboot-lifetime value for node1 that
node1 does not have, and node1 rejoins after a restart:
- in the first, node1 is killed and booted again by the heal, with fencing disabled;
- in the second, node1 hangs; it is killed as soon as the fencing request arrives, the
  fencing is confirmed only 30 s later (`fence-failure` in mode `late`), and node1 boots
  again 5 s after the confirmation, so it stays down until the value is in place. The fault
  is healed only after node1 is back online, so that the request is surely answered late
  and node1 is not thawed before it is fenced.

Both count for `cluster/attrd-rejoin`. On Pacemaker 2.1.11 their runs are expected to fail
`attrd-converge`. They still depend on one thing the steps cannot set: node1's restarted
attribute manager must lose the writer election, which compares the daemons' CPU time.
If node1 logs "Recorded local node as attribute writer", the run did not take the path of
F-0003.

`attrd-rejoin-hang` (target `cluster/attrd-rejoin-hang`) has the same steps, but node1
only hangs and is thawed, with fencing disabled, so its attribute manager is not restarted
and keeps its state and its CPU time. Its outcome depends on the writer election after the
merge. node1 is expected to log "takes priority" for `r-a1[node1]` in either case: that is
how it learns the peers' value, from the sync the peers' writer sends it when it joins, and
the same call creates node1's own entry for `r-a1[node1]`, without a value. What tells the
runs apart is whether node1 logs "Recorded local node as attribute writer" after the merge
(it may also log it before, alone in its own membership after the thaw):
- if it does not, the run takes the path of F-0003 and is expected to fail
  `attrd-converge`;
- if it does, its sync after the election carries that entry without a value, and node2 and
  node3 are expected to log `Setting r-a1[node1] in instance_attributes: v1 -> (unset)`, so
  that the values agree. This holds only if node1 processed the writer's sync before it
  won. corosync delivers one sender's messages in order, and the writer sends its sync before
  it can vote, so that is the case when the peers have a writer at the merge. If they have
  none, or the election times out, node1 may win without an entry, and its peers keep `v1`
  with no "takes priority" line: a path to a stale value other than F-0003.

Two scenarios open a window of the attribute manager that is otherwise a few milliseconds
wide, by pausing attribute managers (a `delay` with a `daemon`) at chosen points. Both
disable fencing. The waits inside a pause have short timeouts, so that a slow run ends as an
error before pacemakerd would kill the paused manager.

- `attrd-wait-cluster-merge` (target `cluster/attrd-wait-cluster-merge`) is written for
  `findings/F-0005.md`.
  - node1 is parted from the others. Its attribute manager is paused, the partition heals,
    and node2's manager logs node1 as a peer again.
  - node2 then sets `a1` with `--wait=cluster`. node2 has dropped node1's protocol version
    when node1 left, and node1's paused manager has not sent it again, so node2 expects
    confirmations only from node2 and node3 (`Callid N now waiting on 2 confirmations`).
  - The run is expected to fail `wait-cluster-stable`: node1 applies the value only after
    its manager goes on, after the client was answered.
  - It shows the mechanism, not a query that returns the old value, and under a pause none
    can: a query sent to node1 meanwhile waits for its manager, which on going on handles its
    corosync messages first, the update among them, and answers with the new value.
  - node1's controller may also wait for its attribute manager while it joins, so the
    scenario relies on the pause being short.
- `attrd-election-sync` (target `cluster/attrd-election-sync`) is written for
  `findings/F-0007.md`. It has two nodes, as the model's run of that finding does.
  1. node1's manager is paused, and node2's is killed. When node2's respawned manager
     starts an election (`Started election-attrd round`), it is paused in turn.
  2. node1's manager goes on: it beats node2's vote and starts a round of its own. Then it is
     paused again.
  3. A client on node2 sets `a1` for node1, in the background.
  4. node2's manager goes on. Its corosync messages come before its clients' requests, so
     it answers node1's vote with a no-vote first, and only then broadcasts the client's
     update. The update is thus ordered after the no-vote.
  5. node1's manager goes on. It wins on that no-vote and synchronizes the values it holds
     then (the old `a1`), after which it applies the update.

  node2 applies the update and then the synchronization, which does not protect a value of
  node1. The run is expected to fail `attrd-converge`: node1 holds the new value, node2 the
  old one. This depends on the election, which compares the managers' CPU time. The sign
  that a run took the path of F-0007 is node2's line `Setting a1[node1] in
  instance_attributes: v2 -> v1 | from node1`: the synchronization overwriting the update.

## Checks

These checks are listed in `testbed/checks.py`; a run passes when all of them pass.

- **`sanitizer`:** no AddressSanitizer or UBSan report, from any daemon or command.
  - With both sanitizers in one program, UBSan does not follow its `log_path` and writes to
    standard error, which the subdaemons send to `/dev/null`. A small library,
    `testbed/sanitizer/report-path.c`, is built when the cluster is set up and preloaded into
    the nodes' processes to correct this. In the campaigns up to `C-0140` it did not exist, and
    the check saw no UBSan report of a daemon.
  - The library names the sanitizers' libraries by version and does nothing where they are not
    found: after a change of the image, run `up --selftest-sanitizer`.
  - UBSan reports each place once per process.
  - `testbed/sanitizer/ubsan.supp` lists what UBSan leaves out because every run would have it:
    the alignment of the IPC header in two functions (finding F-0018).
- **`crash`:** no subdaemon exited unexpectedly, and all daemons run at the end. A daemon
  killed on purpose opens a window on its node (below), in which one respawn of that daemon
  is expected, and one of each daemon that exits by design when it loses the killed one
  (after a kill of the CIB manager: the attribute manager, the controller and the fencer).
  A second respawn, or a respawn of another daemon, counts. Crashes are seen through these
  respawns and the sanitizer reports, not through core files. Where cores go is the
  kernel's `core_pattern`, which belongs to the host and which the test bed cannot set; a
  host that pipes cores to its own handler keeps them out of the container's sight. And
  AddressSanitizer by default turns off core dumps of the subdaemons (its
  `disable_coredump` option on 64-bit systems).
- **`bad-news`:** no log line saying `crit`, an election storm or loop, a failed assertion
  or `I_ERROR`. Some lines are counted in the summary instead of failing the check:
  - `error:` lines, because several are expected under faults;
  - CIB digest mismatches ("Local CIB ... differs"). The CIB manager repairs them by
    resending its CIB, unless its peers' version is greater (F-0010); `cib-agree` and
    `cib-replace-split` check the result.

  In the window after a daemon is killed, lines on that node that follow from the kill are
  allowed: `crit` lines about lost connections, and the controller's `I_ERROR` on losing
  the killed daemon, with its transition to `S_RECOVERY`. Election storms, loops and assertions are never allowed.

  The window opens 1 s before the recorded kill and lasts 120 s. It ends sooner, 1 s before
  the next of these: a fault, or the end of a fault, on that node or one that changes the
  membership (partition, hang, crash-reboot, fence-failure) on any node; the end of all
  faults; any node powered off or on. What follows them may be their doing, not the kill's.
  But the window always lasts until that event or until 1 s after the kill, whichever
  comes first: what follows the kill closely, before the event, is taken as the kill's
  doing. Any power event ends it, even of another node, because it changes the
  membership.
- **`single-dc`, `cib-agree`, `attrd-converge`:** after the cluster settles, every node:
  - sees every node online and the same DC;
  - has the same CIB;
  - gives the same values of the attributes the workload used.
- **`cib-replace-split`:** no CIB manager applied a replacement of the CIB that another
  rejected because its own CIB was newer (finding F-0010).
  - A replacement is a peer's whole CIB, sent when the DC asks the node with the best CIB to
    sync it after a join, or by the DC's ping to a peer whose digest differs. Each CIB
    manager logs whether it applied it (`Replaced A with B from N`) or kept its own CIB
    because its `admin_epoch`, `epoch` or `num_updates` is greater (`Replacement B from N not
    applied to C`).
  - The CIB managers process the replacement in corosync's order, after the same updates.
    One that rejects it has counted updates ordered before it that the replacement lacks,
    so one that applies it ends without them, whether it had applied them or not. The
    difference lasts until a later sync, and when the node that applied it is the DC, its
    ping does not repair it (F-0010); `cib-agree` sees only what is left at the end.
  - The same replacement is told by its sender and version, the k-th of that sender and
    version in one node's log being the k-th in another's. A failure names, for each node
    that applied it, the DC its controller knew of at that point of the node's log (none
    after the controller restarted, until it logs one).
  - It is judged only where some node applied the replacement and another rejected it for a
    newer version (not for a digest that does not match), and only where the sender logged
    it too, as it does a sync to all. The DC's ping sends its CIB to one peer at a time,
    which only that peer logs: separate messages, not judged. One that every node rejects
    (a DC syncing its own CIB after updates that came between the request and the sync)
    loses nothing.
  - Limits of the counting: a node that missed a sync (down, parted, or its CIB manager
    restarting) while the sender sends one of the same version again counts them apart from
    the others, and a ping's replacement of the same sender and version as a sync to all is
    counted with it.
- **`cib-failed-create`:** a `cibadmin --create` that failed left nothing behind (finding
  F-0017): a query by XPath (`cibadmin -Q -A`) gives the same after it as before it.
  - It is judged only where the driver made the same query on the same node before and after
    the create, with no command in between that is not a query of the CIB. So it says
    something only of scenarios written for it, such as `cib-failed-create`.
  - It cannot tell who changed the CIB: the queries must select only what the scenario's own
    commands write. They must match little, too: the trace keeps the last 2000 characters
    of an output.
  - A create that lost its connection or gave up waiting for the answer is not judged, since
    it may still be carried out.
  - That a failed change has no effect is this project's expectation, which the sections
    other than `status` meet. Pacemaker's documentation is not known to promise it.
- **`removed-gone`:** a node that `crm_node --remove` removed with success is gone (findings F-0028 and
  F-0029): until it is booted again or another command begins to remove it, no query for it among the nodes
  of the CIB (`cibadmin -Q -A "//nodes/node[@uname='NODE']"`) finds it, and no `crm_node -l`, which gives what
  the controller of its node knows, names it.
  - It is judged only by such commands of the driver, so it says something only of scenarios written for it
    (`controld-remove-*`). They have to leave the messages of the removal time to be handled, and to remove
    only a node that is stopped and out of Corosync's configuration, as the help of `crm_node` asks.
  - By that help, `--remove` removes the node "from Pacemaker's configuration and caches". That it also stays
    away is our expectation. The help of `--list` speaks of "all known members (past and present)", which we
    do not take to include a node that was removed.
- **`dc-missing`:** no node goes without a DC for 150 s in which the driver injects and heals nothing (finding
  F-0030).
  - It is judged only by the answers to the driver's commands that are exactly `crmadmin -D`, of which two that
    name no DC have to be that far apart, with none between them that names one. A command that stops or
    starts Pacemaker does not count as a fault. So it says something only of scenarios written for it
    (`controld-winner-dies`).
  - The time is longer than `dc-deadtime` and `election-timeout` by default (20 s and 2 min). That a cluster
    has a DC by then is our expectation.
- **`lost-noticed`:** a node that the driver turned off or crashed 60 s ago or earlier, and did not boot since, is no
  member of the cluster in the CIB.
  - It is judged only by the driver's queries `cibadmin -Q -A "//node_state[@uname='NODE']"` whose answer the trace
    has whole, which `-n` makes sure of (`controld-dc-restarts-blind` is written for it).
  - Corosync takes a few seconds to notice here. That the cluster knows after 60 s is our expectation.
- **`wait-local`:** a client of `attrd_updater --wait=local` is answered only while its node
  applies an update of its own. The attribute manager logs each value it applies with the
  node the update came from, then answers the waiting client, then `Processed <operation>
  request`; an answer after values that all came from other nodes fails (finding F-0004:
  upstream answers the waiting client whose key equals the call ID of the update being
  applied, without checking which node sent it). It needs the attribute manager's
  trace-level log only for values that did not change. What it cannot see: an answer after
  no applied value (a peer's update of the delay only) is not judged, and neither is one
  within a request that also carries the node's own value.
- **`wait-cluster-stable`:** a client of `attrd_updater --wait=cluster` that succeeds is answered
  only after every peer of its node's attribute manager has applied the value (finding
  F-0005: upstream waits only for the peers whose protocol version it has received since
  they last joined, so a peer that rejoined and has not yet sent it is not waited for).
  - The peers are those the manager logged as peers (`Node X[i] is now a peer`) when the
    request began, less those it logged as no longer peers or as no longer members (`Cluster
    node X[i] is now lost`). They are counted afresh for each process of the manager, which
    begins with its start line or a line of another pid (a pid may be used again after a
    reboot).
  - A peer applied the value when it logged setting it, or, at trace level, that it was
    unchanged, between the start and the end of the command. Both ends are taken to the
    millisecond of the log lines and included.
  - Not judged: a request during which the manager logged a change of its peers or a peer
    as no longer a member, or restarted, or one on a node where a wait for confirmations
    timed out meanwhile (the manager then answers the client anyway, after 15 s).
  - The commands are read as the test bed spells them: `-U` or `-B`, `-n`, `-N` and `-W`,
    short options with a separate value or long ones with a separate value or `=`.
  - It shows that the answer came before a peer applied the value, not that a query
    returned the old value: a query to a peer whose manager is paused waits.
- **`exclusive`:** no primitive was active on two nodes at the same time.
  - Activity comes from the ledger. It runs from the beginning of a start until a stop
    ends successfully or the node is powered off.
  - The check relies on the test bed's fencing really powering nodes off.
- **`quiesce`:** the cluster settled after the faults healed.

Self-tests are meant to show that the checks detect what they are meant to detect. They are
run by hand and not recorded as campaigns:

- **`selftest-lying-fence`:** the fence service answers success without powering off the
  node that runs `p1`. `exclusive` must fail.
- **`up --selftest-sanitizer`:** a program with a signed overflow and a heap overflow, built
  with both sanitizers as the daemons are, runs in a node's environment. `sanitizer` must find
  UBSan's report and AddressSanitizer's.

## The trace (`events.jsonl`)

There is one JSON object per line:

- **`t`:** nanoseconds since the epoch. All nodes share the kernel's clock.
- **`src`:** one of `driver`, `ledger` or `<node>/<program>`.
- **`seq`:** the position of the event in the file it comes from (`driver.jsonl`, the
  ledger, a node's `pacemaker.log` or `corosync.log`).
- **`type`:** the kind of event, from the list below.

The lines are sorted by `t`, then by the file they come from, then `seq`. What the order
means:

- Within one file, `seq` is the order in which things were written: a total order. Lines
  of one file in the same millisecond keep it. But a node's daemons all write to one
  `pacemaker.log`, and a line's `t` need not grow with `seq`: for the order of one file,
  use `seq`.
- Between files, the order is only as good as the clocks. Log lines carry milliseconds,
  the driver and the ledger nanoseconds. Events of different files within the same
  millisecond are not ordered by anything they did, and their order here means nothing.
- The logs leave out the year: it is the year the run started, or the next one for lines
  more than 30 days before the start.
- A line of `driver.jsonl` that is not JSON is kept as `{"type": "unparsed", "raw": ...}`,
  without `t` or `src`, at the start.

| `type` | From | Fields |
|---|---|---|
| `op-start`, `op-end` | driver | `op_id`, `node`, `op`, `argv`; at the end `rc` (null on `timeout` or `error`), `stdout`, `stderr` |
| `fault`, `heal`, `heal-all` | driver | the fault as planned (`id`, `node`, ...); for `fault` and `heal` also `begun`, the time the driver began to inject or heal it (a kill or a thaw takes effect before the event is recorded); for a stop at a point, `fault` comes when the daemon stopped, with `point`, `nodes`, the `node` that stopped and, in `begun`, the time the host's helper saw it |
| `probe-armed` | driver | `fault`: a stop at a point that the host's helper now waits for |
| `step-start`, `step-end` | driver | `step` (its index); at the start, the step's own keys. A command step is also recorded as `op-start` and `op-end`, with `op` `step` and `op_id` the step's index |
| `fault-error` | driver | an injection or heal that failed (`what`, `fault`, `error`), or a power-off or power-on of the fence service that failed (`id` `fence-power-off` or `fence-power-on`, `node`, `error`) |
| `fence-req`, `fence-resp` | driver | `id`, `action`, `target`, `requester`, `mode`; `rc` |
| `power` | driver | `node`, `state` (`on`/`off`), `reason` |
| `snapshot-cib`, `activity-start`, `activity-end`, `stopped` | driver | |
| `ledger` | Probe | `node`, `rsc`, `op` (`start`/`stop`), `phase` (`begin`/`end`), `rc` |
| `log` | Pacemaker's and corosync's logs | `host`, `pid`, `sev`, `msg`; from Pacemaker also `func` and `loc` (when tracing), from corosync `subsys`; or only `raw` for a continuation line, with the time and program of the line before |

Driver events also carry `mono`, the driver's monotonic clock. Turning log lines into
protocol events (attrd's messages, for example) is left to the consumers of the trace.

The attribute manager and the controller log at debug level (`PCMK_debug`): the controller
logs the offers the DC accepts in its join, and a finalization that syncs from the DC's own
CIB, only at that level. The attribute manager also logs at trace level for the source
files that `TRACE_FILES` in `testbed/lab.py` names: all of its files with trace call sites,
except the one for alerts and `attrd_utils.c` (its name would match the much busier
`utils.c` of the libraries). Its dampening timers, the waitlist of `--wait` and its timeout,
updates that change nothing, and the replies it sends appear only at trace level. Pacemaker
matches the file names as substrings, so a few library files trace too, in every process of
a node (`lib/common/cib.c`, `lib/common/messages.c`, `lib/cluster/corosync.c`). The list also
names `lib/cluster/cpg.c`, which logs every message a daemon queues for its process group,
with the sender's number for it and the start of its payload, and every message addressed to
a daemon (or to all) that it receives and that passes the library's checks, with the sender's
node, process and number; it traces in every daemon, about a
quarter of a run's lines. The main
loop's timer functions are not traced, because they serve every daemon. A timer's expiry
shows in `attrd_cib.c`.

## Validating a run against the model

`testbed/validate.py RUN_DIR...` checks that the model of the attribute manager
(`PcmkVerif.Model.Attrd`, the default `--model attrd`) has each run's trace among its
behaviours. `reduce_attrd.py` turns `events.jsonl` into the trace of what the attribute managers logged (`trace.json` in
the run's directory): per node, in log order, the values it set or kept, with the peer
whose message brought them, the messages it queued for its process group (with the state of its
election, where the start of the payload that the line has shows it: in confirmations and sync
responses, but hardly ever in updates of clients) and those it received (with their kind, which
the sender's line of each shows), the requests it processed, its peers and its writer, its
clients' updates and acknowledgements, the clients that gave up waiting, and its answers to queries; the driver's crashes, hangs and partitions,
each with the span of time in which it took effect; when a manager stopped by itself; and, from
corosync's log, when nodes merged again and when a loss was noticed. (A hang or a partition too
short to be noticed is left out: for the model it only delays messages. So is every `delay`,
a pause of a daemon included: it only delays messages and requests.) What a query asks for and
the write delay a request sets are not in those lines and come from the driver's commands. It
reads only lines of
fixed format strings of the C code (its module documentation lists them), and declares a
run unsupported, with the reason, when the run uses what the model leaves out (a
regular-expression update, a clear-failure request, an asymmetric partition) or when a line
it needs is missing. `pcmk-model validate --model attrd` then searches for a run of the
model with these observations, in log order on each node and in time order, 1 ms apart or
more, across nodes; it accepts only with a run of the model that a replay checked
(`PcmkVerif.Proofs.Validate`). The verdict is written as `validation.json`; with
`--campaign` the runs are recorded as a `trace` campaign (coverage/README.md), those without a
verdict (inconclusive or unsupported) with the reason. A rejected
run is either a finding or an error of the model or the reducer (`trace/corpus/`).

The reducers read only log calls that `logcat.py` lists. `unread.py` lists every other log
call of the source files that hold the modeled code, with the reason why it is not read (a test
compares the two lists with the upstream source), the kinds in `logcat.py` that no reducer
reads, and the further files that are not read at all. When a run logged a line of a call that
neither file accounts for, `validate.py` prints it and keeps it as `unlisted` in the verdict's
file, with the number of lines; the verdict itself does not change.

For an accepted run, the verdict's file has the model's properties too (`properties`), as judged on
the run of the model that was found, and `validate.py` prints those that it violates, with where it
does first. These are candidates to look at: the run found explains the trace, but another may
explain it as well. They change neither the verdict nor the exit status. With `--model cib`, the
verdict has also how often that run needs two digests to differ where the model's CIBs do not
(`reordered`, when it does), which `validate.py` prints: the model takes this for another order of
the elements, and cannot tell it from a difference that it or the reducer has lost.

With `--model cib` the run is validated against the model of the CIB managers and the
controllers' join (`PcmkVerif.Model.Cib`) instead: `reduce_cib.py`, whose module documentation
lists the lines it reads, turns the run into each node's sending and processing of every update
of the CIB with the version it reached, the copies that replaced a CIB or were refused, the DC
taking over, its acceptance of offers and its finalization, the end of a primary, a sync that
failed as the DC refused the copy, and the faults
(`cib-trace.json`, `cib-validation.json`). The CIBs are compared by their versions and
by what each node logged that an update or a copy changed in its CIB, without the order of
elements (not by what the clients asked for, which no log shows; only for an update that failed on
some nodes and changed nothing on the others does the reducer take it from the command that the
driver ran). A run is unsupported when a `daemon-crash` took a CIB manager or controller, or an
update failed, among others (one that failed on some nodes only, as an element it changes was
missing there, is supported, and so is one that failed for that reason on every node that
processed it, though nothing then checks that it had to fail). A run in which a write to disk failed, or a CIB
manager could not use the CIB on its disk, is unsupported too: what it wrote is observed, since a
node that restarts starts from it.

With `--model controld` the run is validated against the model of the controllers
(`PcmkVerif.Model.Controld`): `reduce_controld.py`, whose module documentation says how it reads the
log, turns the run into what each controller logged about the election of the DC and the join, and
the faults (`controld-trace.json`, `controld-validation.json`). It needs the controllers' trace
messages, which runs from before the test bed asked for them lack: these are unsupported. What its
campaigns show is in "The DC of a cluster" in `docs/METHODOLOGY.md`.

To triage a validated run,
`uv run --locked --group dev python scripts/spacetime.py RUN_DIR [--model cib|controld]` draws it as a
space-time diagram (`spacetime.html` or `MODEL-spacetime.html` in the run's directory, one file that
opens offline): a column per node, the observations of the trace, an arrow for every message from
the line that queued it to each line that received it (for the CIB managers, for every request,
to each node that processed it), and the faults as bands. For a rejected or inconclusive run it
marks where the validator stopped (from `validate.out.json` or
`MODEL-validate.out.json`) and sums up the model's state there.
For an accepted run it shows the transitions of the run found that no observation shows, and where
that run first violates each property of the model. It does so only if the saved trace equals the
one that the reducer makes now; otherwise it marks nothing and says why. It is a development tool (Plotly, from the
`dev` group) and does not run the validator.

### How sensitive the validation is

An acceptance is worth as much as the wrong traces that would not have been accepted.
`testbed/perturb.py RUN_DIR... --out FILE [--model cib|controld]` validates each run's trace intact, and then
again with one observation removed or altered, at a few places for each kind of observation, and
prints how many of the changed traces were rejected, reached the limit without a verdict, gave no
answer (out of time, or killed) or were accepted. Only the rejected ones were refuted. An accepted one is not always
a gap: without a query, say, a trace is as possible as with it. What the environment gave a controller
(its processor time, the version of its CIB, the order of its nodes, those that are to be fenced and
those that were) the validator takes from the trace, so
the changes of that are counted apart. The limit for the changed traces is a multiple of the
configurations that the intact one took (its module documentation has the details). FILE has a
line for each validation, and a trial that was stopped continues from it. The trial judges the
validator, not Pacemaker, so it is no campaign.

`testbed/mutate.py RUN_DIR... --work DIR --out FILE [--model cib|controld]` asks the same of a wrong model. It puts the
errors of `trace/mutants/MODEL.json` into the model one at a time, each a misreading of a C function or of what corosync does
(some are errors that the model once had), builds the changed model in a copy of the library in DIR,
and validates the same runs with it. An error is noticed only when some run is rejected: without a
verdict nothing was refuted, and an error with which every run is accepted would have stayed in the
model as far as these runs tell. For such an error, find out whether no run comes to the changed
code, whether what it changes shows in no observation, or whether it changes nothing that a run could show.
A rejected run may also stop for the search's sake: what the search leaves out as impossible
(its guide) was worked out for the unchanged model. The errors were chosen by hand, so the share that is noticed
estimates nothing about errors that nobody thought of.

## Layout

- `run.py`: the driver.
- `lab.py`: namespaces, network, cgroups, nodes.
- `node-init.sh`: a node's first process.
- `faults.py`: injection and the fence service.
- `probe.py` and `host-probe.sh`: stops at a point of code, the driver's side and the
  host's.
- `workload.py`: scenarios and plans.
- `trace.py`: the trace.
- `checks.py`: the checks.
- `reduce_attrd.py`, `reduce_cib.py`, `reduce_controld.py`, with what they share in
  `reduce_common.py`, and `validate.py`: validation against the models. `reduce_group.py` reads a
  process group for them: its messages (for the attribute managers and the controllers), and its
  changes with the faults that these show (for the CIB managers and the controllers).
- `perturb.py`, `mutate.py`: how sensitive that validation is to a wrong trace and to a wrong model.
- `design_cib.py`: checks the logs of finished runs against the design properties of the CIB
  ("Design properties" in `docs/METHODOLOGY.md`). It is run by hand on run directories and has no
  part in a run's verdict.
- `design_controld.py`, with `design_controld_join.py`, `design_controld_orders.py`,
  `design_controld_clients.py` and `design_controld_fencing.py`: the same for the design properties of the
  election of the DC, of the join, of the transitions, of what clients ask of the controllers and of what they
  make of the fencing of a node. It also lists
  situations that violate nothing and may lead to a problem, such as an operation that is under way as
  its node joins.
- `expect_cib.py`: the same for two of the expected properties of the CIB ("Expected properties"
  there).
- `agents/`: `fence_testbed` and `ocf/Probe`.
- `clients/`: client helpers a scenario step builds and runs on a node (see "How a node is
  built"): `cib-txn-invalid` for finding F-0015, the others for scenarios of the controllers.
- `scenarios/`: the scenarios.
- `corpus/`: records of failed runs that were triaged as problems of the test bed itself
  (the scenario, the seed, the commit and why), named by campaign triage. Each record has a
  fixture in `tests/fixtures/testbed/` (`corpus-<name>.json`, naming the record in its
  `corpus` field) with a small run the checks must now pass; adding a record without one
  fails the unit tests. A campaign whose failures are all triaged here, with no finding,
  does not make its target failing in the inventory's report (coverage/README.md).

The checks themselves are tested without a container: `tests/scripts/test_testbed.py` per
check, and `tests/scripts/test_testbed_fixtures.py` on whole runs in
`tests/fixtures/testbed/`, each with the verdict of every check. A change to `checks.py`
that changes a verdict changes a fixture in the same commit.
