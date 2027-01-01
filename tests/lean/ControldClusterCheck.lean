-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of the model of a cluster of controllers (PcmkVerif.Model.Controld.Cluster and Properties):
-- its functions, and runs replayed event by event, run by
-- tests/scripts/test_controld_model_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld

/-- Take the kinds of events in turn, each its first outcome; none if one is not enabled. -/
def play (s : Cluster) (ks : List Kind) : Option Cluster :=
  ks.foldlM (fun s k => if (kinds s).contains k then (gen s k).head?.map fun (e, t) => t.mark e else none) s

/-- The state that a fair run reaches. -/
def rest (s : Cluster) : Cluster := fairRun false (settleFuel s) s

/-- Every property holds of the state. -/
def fine (s : Cluster) : Bool := properties.all fun p => p.state s

/-! ## Functions -/

#guard cpuOrders 2 == [[1, 1], [2, 1], [1, 2]]
#guard (cpuOrders 3).length == 13
#guard (initial { nodes := 3 }).length == 39
#guard (initial { nodes := 3, cold := true }).length == 13
#guard droppable [1] [.msg 1 .announce false, .msg 0 .announce false, .msg 1 .announce false] == 2
#guard droppable [1] [.msg 1 .announce false, .group [] [0, 1]] == 0
#guard droppable [1] [.msg 1 .announce false, .msg 1 .announce true, .msg 1 .announce false] == 1
#guard dropLast (· matches .msg 1 _ _) 1 [.msg 1 .announce false, .msg 0 .announce false,
  .msg 1 (.noop false) false] == [.msg 1 .announce false, .msg 0 .announce false]

/-! ## The initial states -/

-- Every initial state of a settled cluster has settled, and without a budget nothing happens.
#guard [2, 3].all fun n => (initial { nodes := n }).all fun s =>
  s.parts.all s.settled && fine s && (kinds s).isEmpty
-- A cluster that starts cold settles, with a DC that all nodes name, record and count.
#guard [1, 2, 3].all fun n => [false, true].all fun joint =>
  (initial { nodes := n, cold := true, jointViews := joint }).all fun s =>
    !s.parts.any s.settled && settlesB s && (rest s).parts.all (expectOneDcB (rest s)) &&
      (rest s).parts.all (allCountedB (rest s)) && (rest s).parts.all (dcRecordedB (rest s))

-- What it comes to is an initial state of a settled cluster, but for the order in which the controllers
-- were started, as the DC is not always the first, and the number of the last vote of each.
def unranked (s : Cluster) : Cluster :=
  { s with members := s.members.map fun m =>
      { m with rank := 0, ctl := { m.ctl with election := { m.ctl.election with count := 0 } } } }
#guard (initial { nodes := 2, cold := true }).all fun s =>
  ((initial { nodes := 2 }).map unranked).contains (unranked (rest s))
#guard !(initial { nodes := 2, cold := true }).all fun s =>
  (rest s).parts.all (longestRunningB (rest s))

/-- The first initial state, in which the DC is node 0 and the processor times are equal. -/
def warm (b : Budget) (nodes : Nat := 2) (joint : Bool := true) : Cluster :=
  (initial { nodes, jointViews := joint, budget := b }).headD
    { members := [], parts := [], rings := [], budget := {} }

/-! ## Faults -/

-- Each side of a split has a DC of its own, and after a merge there is one again.
def split (nodes : Nat) (joint : Bool) : Option Cluster :=
  (play (warm { partition := 1 } nodes joint) [.partition (List.range nodes) [1]]).map rest
#guard [2, 3].all fun n => [false, true].all fun joint => (split n joint).any fun s =>
  s.parts.length == 2 && s.isDc 0 && s.isDc 1 && fine s && s.parts.all s.settled &&
    s.members.map (·.dcUuid) == (List.range n).map fun k => some (if k = 1 then 1 else 0)
#guard [2, 3].all fun n => [false, true].all fun joint =>
  ((split n joint).bind (play · [.merge ((List.range n).erase 1) [1]])).any fun s =>
    let t := rest s
    !s.parts.all s.settled && t.parts == [List.range n] && t.parts.all t.settled &&
      t.parts.all (expectOneDcB t) && t.parts.all (allCountedB t) && t.parts.all (dcRecordedB t)

-- A split may take a broadcast from the nodes of the other side, but not one to a node alone.
#guard (gen ((warm { partition := 1 }).enqueue [1] (.msg 0 (.noop true) false))
  (.partition [0, 1] [1])).map (·.1.dropped) == [[], [(1, 1)]]
#guard (gen ((warm { partition := 1 }).enqueue [1] (.msg 0 (.offer 1) true))
  (.partition [0, 1] [1])).map (·.1.dropped) == [[]]

-- The DC crashes: the other takes over, and the one that boots again is let in. It started later.
def crashed : Option Cluster := (play (warm { crashReboot := 1 }) [.crash 0]).map rest
#guard crashed.any fun s => s.isDc 1 && s.parts == [[1]] && fine s && (s.member 1).rank == 1
#guard (crashed.bind (play · [.boot 0 [1]])).any fun s =>
  let t := rest s
  !s.settled [0, 1] && t.isDc 1 && t.settled [0, 1] && fine t &&
    (t.members.map (·.rank)) == [2, 1]
-- So it is when only the controller dies, which leaves the process group and is started again.
#guard (play (warm { daemonCrash := 1 }) [.kill 0]).any fun s =>
  (s.member 0).joined && kinds s == [.leave 0] && (rest s).isDc 1 && fine (rest s)

-- What a DC sends goes to the nodes one after another, and it does nothing in between.
#guard (play (warm {}) []).any fun s =>
  let t := s.apply 0 { n := (s.member 0).ctl,
                       out := [.send none (.noop true), .send (some 1) (.offer 1), .writeDc] }
  (t.member 0).inbox == [.msg 0 (.noop true) false] &&
    (t.member 1).inbox == [.msg 0 (.noop true) false] && kinds t == [.order 0, .deliver 1] &&
    (t.order 0).members.map (·.inbox.length) == [1, 2]

-- A synchronization fails when the node asked is not there, and is refused when its CIB is older.
#guard (split 2 true).any fun s => s.syncEnd 0 1 == .failed && s.syncEnd 0 0 == .ok
#guard (play (warm { changes := 1 }) []).any fun s =>
  (s.modify 0 ({ · with version := ⟨0, 2, 0⟩ })).syncEnd 0 1 == .old &&
    (s.modify 1 ({ · with version := ⟨0, 2, 0⟩ })).syncEnd 0 1 == .ok

-- What one part sends does not reach the other, whether to all or to one node.
#guard (split 2 true).any fun s =>
  let from0 (to : Option Nat) := (s.modify 0 ({ · with outbox := [(to, .noop true)] })).order 0
  ((from0 none).member 0).inbox.length == 1 && ((from0 none).member 1).inbox.isEmpty &&
    ((from0 (some 1)).member 1).inbox.isEmpty

-- What a split and a merge tell: who left or is there, and a new membership, with quorum only for
-- more than half of the nodes.
#guard (play (warm { partition := 1 }) [.partition [0, 1] [1]]).any fun s =>
  s.members.map (·.inbox) ==
    [[.group [1] [0], .view ⟨2, [0], false⟩], [.group [0] [1], .view ⟨3, [1], false⟩]] &&
  s.rings == [2, 3]
#guard ((split 2 true).bind (play · [.merge [0] [1]])).any fun s =>
  s.members.all (·.inbox == [.group [] [0, 1], .view ⟨4, [0, 1], true⟩]) && s.rings == [4, 4]
#guard (play (warm { partition := 1 } 3 false) [.partition [0, 1, 2] [2]]).any fun s =>
  s.members.map (·.views) == [[⟨2, [0, 1], true⟩], [⟨2, [0, 1], true⟩], [⟨3, [2], false⟩]]

-- A controller that starts takes itself to be online before anything is delivered to it.
#guard (initial { nodes := 2, cold := true }).all fun s => (play s [.spawn 1]).any fun s =>
  ((s.member 1).ctl.peers.map (·.online)) == [false, true] && s.isDc 1 == false

-- A controller that is gone is not the DC, and a transition that runs keeps a part from settling.
#guard (play (warm { daemonCrash := 1 }) [.kill 0]).any fun s =>
  (s.member 0).ctl.dc && !s.isDc 0 && s.namesDc 0 == none
#guard !((warm {}).modify 0 fun m => { m with ctl := { m.ctl with graph := .running } }).settled [0, 1]

-- A synchronization brings the version and the DC that the CIB of the node asked names.
#guard
  let s := (warm {}).modify 1 ({ · with version := ⟨0, 7, 0⟩, dcUuid := some 1 })
  let s := s.modify 0 fun m => { m with ctl := { m.ctl with syncs := [1] } }
  (gen s (.sync 0 0 none)).any fun (_, t) =>
    t.members.map (fun m => (m.version, m.dcUuid)) == [(⟨0, 7, 0⟩, some 1), (⟨0, 7, 0⟩, some 1)]

-- But not to a node whose CIB is newer, which refuses it.
#guard
  let s := (warm {} 3).modify 2 ({ · with version := ⟨0, 7, 0⟩, dcUuid := some 2 })
  let s := s.modify 0 fun m => { m with ctl := { m.ctl with syncs := [0] } }
  (gen s (.sync 0 0 none)).any fun (e, t) => e.action == .sync 0 0 .ok &&
    t.members.map (fun m => (m.version.epoch, m.dcUuid)) == [(1, some 0), (1, some 0), (7, some 2)]

-- While messages are left to send, no budget has the controller do anything either.
#guard
  let s := warm { transitions := 1, cibFailures := 1, earlyTimers := 1 }
  let s := s.modify 0 fun m => { m with ctl := { m.ctl with syncs := [0], records := 1 } }
  let t := s.modify 0 ({ · with outbox := [(some 1, .noop true)] })
  (kinds s).contains (.recalculate 0) && (kinds s).contains (.sync 0 0 (some .failed)) &&
    (kinds s).contains (.record 0 false) && kinds t == [.order 0]

-- What a client and the processor time change.
#guard (play (warm { changes := 1, cpuTicks := 1 }) [.change [0, 1], .tick 1]).any fun s =>
  s.members.map (·.version) == [⟨0, 2, 0⟩, ⟨0, 2, 0⟩] && s.members.map (·.cpu) == [1, 2] &&
    s.budget == {}

/-! ## Runs that do not do what one would expect -/

-- The controller that was started later becomes the DC, as it used more processor time.
#guard (initial { nodes := 2, cold := true }).any fun s =>
  s.members.map (·.cpu) == [1, 2] && (rest s).isDc 1 && (rest s).settled [0, 1] &&
    (rest s).members.map (·.rank) == [1, 2] && !longestRunningB (rest s) [0, 1]

/-- A cold start in which node 1, which used more processor time, becomes the DC and asks its own CIB
manager to copy its CIB to all. (The explorer's shortest run to `settles` being violated.) -/
def first : Option Cluster :=
  ((initial { nodes := 2, cold := true, jointViews := true, budget := { cibFailures := 1 } }).find?
    fun s => (s.member 1).cpu == 2).bind (play ·
    [.spawn 0, .deliver 0, .deliver 0, .deliver 0, .start 0, .deliver 0, .spawn 1, .deliver 0,
     .deliver 1, .deliver 1, .deliver 0, .deliver 1, .start 1, .deliver 0, .deliver 1,
     .timer 1 .dc false, .deliver 0, .deliver 1, .deliver 1, .deliver 0, .query 0, .order 1,
     .deliver 1, .deliver 1, .query 1, .deliver 1])

-- Without a failure it settles.
#guard first.any settlesB
-- That fails once: the DC rejects itself in every round from then on. It never sees its rejection in
-- the state in which it would act on it, as the join ends before, and begins the next round.
def failed : Option Cluster := first.bind (play · [.sync 1 0 (some .failed)])
#guard failed.any fun s => (s.member 1).ctl.failedSyncs == [1] && !settlesB s
#guard failed.any fun s =>
  let t := fairRun true 400 s
  let u := fairRun true 800 s
  t.isDc 1 && u.isDc 1 && 10 < (t.member 1).ctl.joinId &&
    10 + (t.member 1).ctl.joinId < (u.member 1).ctl.joinId
-- Or it does, and its controller gives up for good.
#guard failed.any fun s => (rest s).settled [0, 1] && ((rest s).member 1).ctl.staysDown &&
  !expectOneDcB (rest s) [0, 1] && oneDcB (rest s) [0, 1]

/-- A run in which node 1 does nothing though its controller is in the process group, and the timers
of node 0 run out. -/
def silent : Nat → Cluster → Cluster
  | 0, s => s
  | fuel + 1, s =>
    let work := (s.member 0).work 0
    let ts := (s.member 0).timers.map (Kind.timer 0 · true)
    match (work ++ ts).findSome? fun k => (gen s k).head? with
    | some (_, t) => silent fuel t
    | none => s

-- The controller of node 1 is started again and does not answer: the DC offers it a join, waits for
-- it, calls for an election, and starts all over, with no node let in, itself included.
def alone : Option Cluster :=
  (play (warm { daemonCrash := 1, earlyTimers := 1000 }) [.kill 1, .leave 1, .deliver 0, .spawn 1])
#guard alone.any fun s =>
  let t := silent 300 s
  let u := silent 600 s
  t.isDc 0 && u.isDc 0 && 3 < (t.member 0).ctl.joinId &&
    3 + (t.member 0).ctl.joinId < (u.member 0).ctl.joinId && !u.counted [0, 1] 0 &&
    (u.member 0).ctl.phase 1 != .confirmed

/-! ## Loose runs -/

/-- The same cluster in loose runs. -/
def loose (s : Cluster) : Cluster :=
  { s with loose := true, members := s.members.map fun m =>
      { m with ctl := { m.ctl with deferred := true } } }
/-- `play` by the kinds of loose runs, with the events. -/
def playLoose (s : Cluster) (ks : List Kind) : Option (List Event × Cluster) :=
  ks.foldlM (fun (es, s) k => if (looseKinds s).contains k then
    (gen s k).head?.map fun (e, t) => (es ++ [e], t) else none) ([], s)

-- A client's change has the DC call for an election: the state machine runs in a step of its own, the
-- vote is ordered in another, and each step says what it logs, which no exploration does.
#guard (playLoose (loose (warm {})) [.edited 0]).any fun (es, s) =>
  es.map (·.notes) == [[{ kind := "cib-edited" }]] && (s.member 0).ctl.state == .idle &&
    (looseKinds s).contains (.resume 0) && !(looseKinds s).contains (.wake 0)
#guard (playLoose (loose (warm {})) [.edited 0, .resume 0]).any fun (es, s) =>
  (s.member 0).ctl.state == .election && (s.member 0).outbox.length == 1 &&
    (s.member 0).inbox.isEmpty && s.members.all (·.ctl.notes.isEmpty) &&
    ((es.map (·.notes)).getD 1 []).map (·.kind) ==
      ["fsa-input", "fsa-transition", "dc-unset", "sent", "vote-started"]
#guard (playLoose (loose (warm {})) [.edited 0, .resume 0, .order 0]).any fun (_, s) =>
  (s.member 0).outbox.isEmpty && s.members.all (·.inbox.length == 1)
#guard (warm { partition := 1 }).loose == false && ((gen (warm { partition := 1 }) (.partition [0, 1] [1])).head?.bind
  fun (_, s) => (gen s (.deliver 0)).head?).any fun (e, t) => e.notes.isEmpty &&
    t.members.all (·.ctl.notes.isEmpty)
-- Without budgets, faults of every kind are there.
#guard (kinds (warm {})).isEmpty && [.kill 0, .crash 1, .partition [0, 1] [1], .reform [0, 1]].all
  (looseKinds (loose (warm {}))).contains
-- A controller that starts: it joins the process group in a step of its own, and has to wait for the
-- membership before it is started; only the latest of two changes may be told.
def begun : Option (List Event × Cluster) :=
  (playLoose (loose (warm {} 2 false)) [.crash 1, .boot 1 [0]]).bind fun (_, s) => playLoose s [.spawn 1]
#guard begun.any fun (es, s) => es.map (·.notes) == [[{ kind := "start" }]] &&
  !(s.member 1).joined && (looseKinds s).contains (.join 1) && !(looseKinds s).contains (.start 1)
#guard (begun.bind fun (_, s) => playLoose s [.join 1, .view 1, .start 1]).any fun (es, s) =>
  (s.member 1).joined && (s.member 1).ctl.state == .pending &&
    (es.flatMap (·.notes)).any (·.kind == "controller-started")
-- One that waits for the membership has done with a message that it gets meanwhile: the start is still to
-- be done, without it.
#guard ((begun.bind fun (_, s) => playLoose
    (s.modify 1 fun m => { m with joined := true, inbox := [.msg 0 (.offer 2) true] })
    [.deliver 1, .resume 1]).any fun (es, s) =>
  (es.flatMap (·.notes)).any (·.kind == "fsa-input") &&
    (s.member 1).ctl.queue.isEmpty && (s.member 1).ctl.acts == [.start])
#guard (begun.bind fun (_, s) => playLoose s [.reform [0, 1]]).any fun (_, s) =>
  (looseKinds s).contains (.skipView 1) &&
    (gen s (.skipView 1)).all fun (_, t) => (t.member 1).views.length + 1 == (s.member 1).views.length
-- What the environment gives reaches the node; the order in which it goes through the nodes may name
-- only some.
#guard (gen (loose (warm {} 3)) (.given 0 (.table [2]))).all fun (_, s) => (s.member 0).ctl.ids == [2, 0, 1]

/-! ## A resource -/

/-- The first initial state with the resource, which runs on node `holder`. -/
def with_ (b : Budget) (holder : Nat := 0) (nodes : Nat := 2) : Cluster :=
  ((initial { nodes, jointViews := true, resource := true, budget := b }).getD holder (warm b))
/-- The nodes on which the resource is active. -/
def activeOn (s : Cluster) : List Nat :=
  (List.range s.members.length).filter fun n => (s.member n).exec.active
/-- What the CIB of the DC says of each node. -/
def statuses (s : Cluster) : List Status :=
  let d := ((List.range s.members.length).find? s.isDc).getD 0
  (List.range s.members.length).map fun n => (recordOf (s.member d).records n).status

-- It runs on any node at the start, and all is settled.
#guard ((initial { nodes := 2, resource := true }).map activeOn).eraseDups == [[0], [1]]
#guard [2, 3].all fun n => (initial { nodes := n, resource := true }).all fun s =>
  s.parts.all s.settled && fine s && (kinds s).isEmpty && s.tidy == s &&
    (statuses s).count .running == 1 && (statuses s).count .stopped == n - 1
-- A cluster that starts cold probes every node, and then starts the resource on one.
#guard [1, 2, 3].all fun n => (initial { nodes := n, cold := true, resource := true }).all fun s =>
  let t := rest s
  t.parts.all t.settled && (activeOn t).length == 1 && t.members.all (·.exec.probed) &&
    (statuses t).count .running == 1 && (statuses t).count .stopped == n - 1
-- After the controller of a node was started again, the DC knows nothing of the node but by probes, and
-- the resource runs on where it was, whichever node was the DC.
#guard [0, 1].all fun holder => [0, 1].all fun n =>
  (play (with_ { daemonCrash := 1 } holder) [.kill n]).any fun s =>
    let t := rest s
    t.parts.all t.settled && activeOn t == [holder] && statuses t == (if holder = 0 then
      [.running, .stopped] else [.stopped, .running])
-- A node that crashed comes back without it, and it is started again.
#guard (play (with_ { crashReboot := 1 } 1) [.crash 1, .boot 1 [0]]).any fun s => activeOn s == [] &&
  let t := rest s
  t.parts.all t.settled && (activeOn t).length == 1

/-- `play` with the number of the outcome of each kind, and the events. -/
def playNth (s : Cluster) (ks : List (Kind × Nat)) : Option (List Event × Cluster) :=
  ks.foldlM (fun (es, s) (k, i) => if (kinds s).contains k then
    ((gen s k)[i]?).map fun (e, t) => (es ++ [e], (t.mark e).tidied) else none) ([], s)

-- A client has the resource moved: it is stopped on node 0 and, only after that, started on node 1. The
-- DC has itself stop it without a message.
def moving : Option (List Event × Cluster) :=
  playNth (with_ { transitions := 1, moves := 1 }) [(.recalculate 0, 0), (.graphStarts 0, 1)]
#guard moving.any fun (es, s) => activeOn s == [0] && s.members.all (·.outbox.isEmpty) &&
  (es.flatMap (·.ordered)).map (·.task) == [.stop] && (es.flatMap (·.began)).map (·.task) == [.stop] &&
    (s.member 1).inbox.isEmpty
#guard moving.any fun (_, s) => (playNth s [(.operationEnds 0, 0)]).any fun (es, t) =>
  activeOn t == [] && (es.flatMap (·.counted)).length == 1 &&
    (es.flatMap (·.ordered)).map (fun o => (o.task, o.node)) == [(.start, 1)] &&
    (t.member 1).inbox.length == 1
#guard moving.any fun (_, s) => activeOn (rest s) == [1] && (rest s).parts.all (rest s).settled

-- An executor carries out one operation after another.
def exec2 : Exec :=
  let o (t : Design.Task) : Order := ⟨t, 0, ⟨1, 1, 0⟩, ⟨1, 1⟩⟩
  ((({} : Exec).push (o .start)).1.push (o .stop)).1
#guard exec2.active && exec2.queue.length == 2 && (exec2.queue.head?.any fun o => (exec2.push o).2.isEmpty)
#guard (exec2.pop).2.1.map (·.outcome) == some .running && (exec2.pop).2.2.map (·.task) == [.stop]
#guard ((exec2.pop).1.pop).2.1.map (·.outcome) == some .stopped && !((exec2.pop).1.pop).1.active

-- The controller of the node dies while the resource is stopped there. If the operation ends before another
-- one runs, nobody learns it; if it ends after, the new one does, though it did not ask for it.
def orphaned : Option Cluster := do
  let (_, s) ← playNth (with_ { transitions := 1, moves := 1, daemonCrash := 1 } 1)
    [(.recalculate 0, 0), (.graphStarts 0, 1), (.deliver 1, 0), (.kill 1, 0), (.leave 1, 0)]
  some s
def heldAfter (ks : List (Kind × Nat)) : Option (Option (Design.Task × Outcome)) := do
  let (_, s) ← playNth (← orphaned) ks
  some (((s.member 1).ctl.te.bind (·.held)).map fun d => (d.order.task, d.outcome))
#guard orphaned.any fun s => (s.member 1).exec.queue.map (·.task) == [.stop]
#guard heldAfter [(.operationEnds 1, 0), (.spawn 1, 0)] == some none
#guard heldAfter [(.spawn 1, 0), (.operationEnds 1, 0)] == some (some (.stop, .stopped))

/-! ## What goes wrong with a resource

Runs of the model that violate a property of the transitions. They follow the C code as we read it; whether
Pacemaker does the same is not tested here. -/

/-- The properties of steps that the last of the `ks` violates, each kind with its first outcome but for the
`moves`, those that have the resource moved or placed, and the state after it. -/
def wrong (s : Cluster) (ks : List Kind) (moves : List Nat := []) : Option (List String × Cluster) := do
  let (_, s) ← playNth s (ks.dropLast.zipIdx.map fun (k, i) => (k, if moves.contains i then 1 else 0))
  let k ← ks.getLast?
  guard ((kinds s).contains k)
  let (e, t) ← (gen s k)[if moves.contains (ks.length - 1) then 1 else 0]?
  let t := (t.mark e).tidied
  some ((properties.filter fun p => !p.step s e t).map (·.name), t)
/-- The controller of the DC, node 0, dies, and node 1 becomes the DC. -/
def nextDc : List Kind := [.kill 0, .leave 0, .deliver 1, .deliver 1, .deliver 1, .query 1, .deliver 1,
  .sync 1 0 none, .deliver 1, .deliver 1, .record 1 true]
def movable : Cluster := with_ { transitions := 1, moves := 1, daemonCrash := 1 }
/-- The DC has the resource moved to node 1, which has the order to start it. -/
def startOrdered : List Kind := [.recalculate 0, .graphStarts 0, .operationEnds 0, .deliver 1]

-- Node 1 waits for the agent's metadata as the DC dies, becomes the DC itself, and begins the start that the
-- earlier DC ordered.
#guard (wrong movable (startOrdered ++ nextDc ++ [.metadata 1 0]) [1]).any fun (l, s) =>
  l == ["expect-orders-current"] && activeOn s == [1]

/-- The controller of node 0 dies and starts again. Node 0 is offered to join twice, for what it asks and for
its appearing, so node 1, now the DC, begins another round after the first. -/
def twoRounds : List Kind := [.kill 0, .leave 0, .deliver 1, .deliver 1, .deliver 1, .query 1, .spawn 0,
  .deliver 0, .deliver 0, .deliver 0, .start 0, .deliver 0, .deliver 1, .deliver 1, .deliver 0, .query 0,
  .deliver 1, .deliver 1, .deliver 0, .order 1, .deliver 1, .deliver 1, .query 1, .deliver 1,
  .sync 1 0 none, .deliver 0, .order 1, .deliver 1, .deliver 1, .query 0, .deliver 1]
/-- Take steps that need no fault until `stop`, but end no operation on node 1. -/
def until_ (stop : Cluster → Bool) : Nat → Cluster → Option Cluster
  | 0, _ => none
  | fuel + 1, s => if stop s then some s else do
    let up := s.parts.flatten
    let work := (up.flatMap fun n => (s.member n).work n).filter (· != .operationEnds 1)
    let timers := up.flatMap fun n => ((s.member n).timers.filter (!· matches .action _)).map
      (Kind.timer n · (!s.quiet (s.partOf n)))
    let (e, t) ← (gen s (← (work ++ timers).head?)).head?
    until_ stop fuel (t.mark e).tidied
-- Node 1 has begun the start as the DC dies, becomes the DC itself, and does not report the start: the record
-- from which it has the resource started says that it is stopped there. It starts it on node 0 as well.
def missing : Option (List String × Cluster) := wrong movable (startOrdered ++ [.metadata 1 0] ++ twoRounds ++
  [.record 1 true, .record 1 true, .graphStarts 1]) [1]
#guard missing.any fun (l, s) =>
  l == ["expect-record-matches"] && activeOn s == [1] && (statuses s)[1]? == some .stopped
#guard (missing.bind fun (_, s) => until_ (fun s => activeOn s == [0, 1]) 60 s).any (!notActiveTwiceB ·)

/-- The second round, as far as the confirmation of node 0, which is on its way. -/
def secondRound : List Kind := [.deliver 0, .query 0, .order 1, .deliver 1, .deliver 1, .query 1, .deliver 1,
  .sync 1 0 none, .deliver 0]
-- An operation ends on node 0 after that sent its confirmation, and before the DC gets it. The DC then
-- replaces the newer record with the older one. After a stop, the DC takes the resource for running, and
-- leaves it stopped.
def lostStop : List Kind := twoRounds ++ [.record 1 true, .record 1 true, .graphStarts 1, .deliver 0,
  .metadata 0 0, .operationEnds 0, .graphStarts 1, .deliver 0, .deliver 1] ++ secondRound ++
  [.operationEnds 0, .deliver 1, .deliver 1, .deliver 1, .record 1 true, .record 1 true, .graphStarts 1]
#guard (wrong (with_ { moves := 1, daemonCrash := 1 }) lostStop [37]).any fun (l, s) =>
  l.isEmpty && s.parts.all s.settled && activeOn s == [] && statuses s == [.running, .stopped] &&
    ((properties.filter fun p => !p.state s).map (·.name)) ==
      ["expect-record-current", "history-tells-last"]
-- After a start, the DC takes the resource for stopped, and starts it on a second node.
def lostStart : List Kind := twoRounds ++ [.record 1 true, .graphStarts 1, .deliver 0, .metadata 0 0,
  .operationEnds 0, .operationEnds 1, .deliver 0, .metadata 0 0, .deliver 1] ++ secondRound ++
  [.operationEnds 0, .deliver 1, .deliver 1, .deliver 1, .record 1 true, .graphStarts 1, .metadata 1 0]
#guard (wrong (with_ { moves := 1, daemonCrash := 1 } 1) lostStart [32, 54]).any fun (l, s) =>
  l.isEmpty && activeOn s == [0, 1] && !notActiveTwiceB s && s.parts == [[0, 1]] && s.budget.moves == 0

def inState (n : Election.NodeId) (st : Design.State) (s : Cluster) : Bool := (s.member n).ctl.state = st
-- The scheduler of node 0 is started again while node 1 is the DC. Node 0 becomes the DC again, and its
-- second transition has the name of the one before: the late result of the start in that one, on node 1, ends
-- the start in this one, which has not been ordered yet.
def sameNames : Option (Cluster × List String × Cluster) := do
  let s := with_ { moves := 2, transitions := 2, partition := 2, cpuTicks := 3, schedulerRestarts := 1,
                   earlyTimers := 200 }
  let (_, s) ← playNth s [(.recalculate 0, 0), (.graphStarts 0, 1), (.operationEnds 0, 0), (.deliver 1, 0),
    (.metadata 1 0, 0), (.tick 1, 0), (.partition [0, 1] [1], 0)]
  let s ← until_ (fun s => s.isDc 0 && s.isDc 1 && s.quiet [0] && (s.member 1).ctl.state = .idle) 300 s
  let s ← until_ (fun s => inState 0 .notDc s && !(s.member 0).busy && inState 1 .idle s) 300
    (← play s [.merge [0] [1]])
  let s ← play s [.restartScheduler 0, .tick 0, .tick 0, .partition [0, 1] [1]]
  let s ← until_ (inState 0 .policyEngine) 300 s
  let s ← until_ (fun s => inState 0 .idle s && !(s.member 0).busy && !s.isDc 1) 400
    (← play s [.merge [0] [1]])
  let (_, s) ← playNth s [(.recalculate 0, 0), (.graphStarts 0, 1)]
  let (l, t) ← wrong s [.operationEnds 1]
  some (s, l, t)
#guard sameNames.any fun (s, l, t) => l == ["expect-result-own"] && activeOn s == [0, 1] &&
    ((t.member 0).ctl.te.map fun e => e.actions.map fun a => (a.order.task, a.ordered, a.confirmed)) ==
      some [(.stop, true, false), (.start, false, true)]

-- Nodes that were parted: the resource may be active on both, and stay so as they meet, until it stops on
-- one. If it starts on a node after they met, they are to blame again. Node 2 plays no part in it.
def onNodes (ns : List Nat) (s : Cluster) : Cluster :=
  s.modifyAll ns fun m => { m with exec := { m.exec with active := true } }
def partedThen (before after : List Nat) : Option Cluster := do
  let s ← play (onNodes before (with_ { partition := 1 } 0 3)) [.partition [0, 1, 2] [1]]
  let s ← play (onNodes after s) [.merge [0, 2] [1]]
  some s
#guard (partedThen [0] [1]).any fun s =>
  activeOn s == [0, 1] && notActiveTwiceB s && !notActiveTwiceB (onNodes [2] s)
#guard (partedThen [0] []).any fun s => notActiveTwiceB s && !notActiveTwiceB (onNodes [1] s)
#guard (play (onNodes [0] (with_ { partition := 1 } 0 3)) [.partition [0, 1, 2] [2]]).any fun s =>
  !notActiveTwiceB (onNodes [1] s) && notActiveTwiceB (onNodes [2] s)
-- After it stopped on node 1 and started there again, it is active twice.
#guard ((partedThen [0] [1]).bind fun s => play (s.modify 1 fun m => { m with exec := { m.exec with
    queue := [⟨.stop, 1, ⟨1, 1, 0⟩, ⟨1, 1⟩⟩] } }) [.operationEnds 1]).any fun s =>
  activeOn s == [0] && !notActiveTwiceB (onNodes [1] s)

-- What the model does not violate would be noticed too: each decision, on a state or a step made up for it.
def by1 (t : Design.Task) (n : Nat) (graph : Nat := 1) : Order := ⟨t, n, ⟨1, graph, 0⟩, ⟨1, 1⟩⟩
def still : Cluster := with_ {}
def changed (n : Nat) (f : Member → Member) : Cluster := still.modify n f
#guard probedFirstB still { action := .tick 0, began := [by1 .start 0] }
#guard !probedFirstB (changed 0 fun m => { m with exec := {} }) { action := .tick 0, began := [by1 .start 0] }
#guard probedFirstB (changed 0 fun m => { m with exec := {} })
  { action := .operationEnds 0 ⟨by1 .other 0, .stopped⟩, began := [by1 .start 0] }
-- Also if the probe was under way as the history was erased, and the start has waited for it.
#guard (gen (changed 0 fun m => { m with exec := { loose := [by1 .other 0], queue := [by1 .start 0] } })
  (.looseEnds 0)).any fun (e, _) => e.began == [by1 .start 0] && probedFirstB (changed 0 fun m =>
    { m with exec := { loose := [by1 .other 0], queue := [by1 .start 0] } }) e
def failedStop : Cluster := changed 1 fun m => { m with exec := { m.exec with stopFailed := true } }
#guard !failedStopHoldsB { action := .tick 0, ordered := [by1 .start 0] } failedStop
#guard failedStopHoldsB { action := .tick 0, ordered := [by1 .start 1, by1 .stop 0] } failedStop
def inGraph (failed : Bool) : Cluster := changed 0 fun m => { m with ctl := { m.ctl with
  graph := .running, state := .transitionEngine,
  te := some { uuid := 1, actions := [{ order := by1 .stop 1, ordered := true, failed }] } } }
#guard !silenceFailsB { action := .timer 0 (.action 0) false } (inGraph false)
#guard silenceFailsB { action := .timer 0 (.action 0) false } (inGraph true)
-- A transition that waits for an action whose time runs is over in the end; one that waits for nothing is not.
#guard (inGraph false).inTransition && transitionEndsB (inGraph false)
#guard !transitionEndsB (changed 0 fun m => { m with ctl := { m.ctl with
  graph := .running, te := some { uuid := 1, actions := [{ order := by1 .stop 1, inputs := [0] }] } } })
#guard !resultOwnB { action := .tick 0, counted := [(⟨by1 .stop 0, .stopped⟩, by1 .stop 0 2)] }

/-! ## The history of the resource is erased -/

/-- The properties of states that `s` violates. -/
def wrongIn (s : Cluster) : List String := (properties.filter fun p => !p.state s).map (·.name)

-- A client has the history of the running resource erased. The DC sees that and has the resource checked
-- there, which goes on running.
def erased : Option (List Event × Cluster) := playNth (with_ { erases := 1 } 1) [(.erase 1, 0)]
#guard erased.any fun (_, s) => activeOn s == [1] && statuses s == [.stopped, .unknown] &&
  (s.member 1).exec.calm && (s.member 1).exec.unchecked == [0, 1] && (s.member 0).ctl.state = .policyEngine
#guard erased.any fun (_, s) => let t := rest s
  activeOn t == [1] && statuses t == [.stopped, .running] && fine t && t.parts.all t.settled &&
    (t.member 1).exec.unchecked == [] && (t.member 1).exec.able
-- If the check never ended, that would be noticed, and so would a stop of the resource.
#guard erased.any fun (_, s) =>
  !erasedRecheckedB ((rest s).modify 1 fun m => { m with exec := { m.exec with unchecked := [1] } }) [0, 1]
#guard erased.any fun (_, s) => !eraseHarmlessB s { action := .graphStarts 0, began := [by1 .stop 1] } &&
  eraseHarmlessB s { action := .plan 0 [] true, began := [by1 .stop 1] }

-- The history is erased while a start waits for the agent's metadata. The executor has not got the resource any
-- more, so the start fails, and the controller, if it is not the DC's, exits. As the start is recorded as under
-- way all the same, the DC orders it again, and has not looked at the resource since the erasure.
def failsLate (n : Nat) (then_ : List Kind) : Option (List String × Cluster) :=
  wrong (with_ { transitions := 1, moves := 1, erases := 1 } (1 - n)) ([.recalculate 0, .graphStarts 0] ++
    (if n = 0 then [.deliver 1, .operationEnds 1] else [.operationEnds 0, .deliver 1]) ++
    [.erase n, .metadata n 0] ++ then_) [1]
#guard (failsLate 1 []).any fun (l, s) => l == [] && (s.member 1).ctl.exited && (kinds s).contains (.leave 1)
#guard (failsLate 1 [.deliver 0, .graphStarts 0]).any fun (l, _) => l == ["expect-checked-after-erase"]
-- The controller of the DC goes on, with a new connection to the executor.
#guard (failsLate 0 []).any fun (l, s) => l == [] && !(s.member 0).ctl.exited && s.isDc 0 &&
  (s.member 0).ctl.state = .policyEngine && ((s.member 0).ctl.te.bind (·.held)).isNone
#guard (failsLate 0 [.graphStarts 0]).any fun (l, _) => l == ["expect-checked-after-erase"]

/-- The DC has given up on a start that is under way on node 1, and wants the resource stopped there. -/
def stopWanted : List Kind := startOrdered ++ [.metadata 1 0, .timer 0 (.action 1) true, .graphStarts 0]
def erasable : Cluster := with_ { transitions := 1, moves := 1, erases := 1, earlyTimers := 1 }
/-- `wrong`, with the event number `i` in its second outcome too. -/
def wrongEarly (ks : List Kind) (i : Nat) : Option (List String × Cluster) := wrong erasable ks [1, i]
-- The stop waits behind the start as the history is erased, so the executor drops it. The DC takes it for done
-- as it gets that before it sees the erasure, and has the resource started on node 0, while the start on node 1
-- goes on.
#guard (wrongEarly (stopWanted ++ [.deliver 1, .erase 1, .metadata 0 0]) 8).any fun (l, s) =>
  l == [] && wrongIn s == ["expect-not-active-twice"] && activeOn s == [0, 1] &&
    (s.member 1).exec.queue == [] && (s.member 1).exec.loose.map (·.task) == [.start]
-- If the DC sees the erasure first, it starts nothing.
#guard (wrong erasable (stopWanted ++ [.deliver 1, .erase 1]) [1]).any fun (l, s) =>
  l == [] && (s.member 0).inbox.length == 1 && (s.member 0).ctl.te.any (·.aborted ≠ 0)
-- If the stop comes after the erasure, the resource is registered again, but the stop waits until the start has
-- ended. It does not end before that, and the resource is started on node 0 only after it.
def stopAfterErase : List Kind := stopWanted ++ [.erase 1, .deliver 1]
#guard (wrong erasable stopAfterErase [1]).any fun (_, s) =>
  (s.member 1).exec.loose.map (·.task) == [.start] && (s.member 1).exec.queue.map (·.task) == [.stop] &&
    (kinds s).contains (.looseEnds 1) && !(kinds s).contains (.operationEnds 1) &&
    (gen s (.operationEnds 1)).isEmpty
#guard (wrong erasable (stopAfterErase ++ [.looseEnds 1]) [1]).any fun (l, s) =>
  l == [] && wrongIn s == [] && activeOn s == [1] && (s.member 1).exec.loose == [] &&
    (s.member 1).exec.queue.map (·.task) == [.stop]
#guard (wrong erasable (stopAfterErase ++ [.looseEnds 1, .operationEnds 1]) [1]).any fun (l, s) =>
  l == [] && wrongIn s == [] && activeOn s == [] && (s.member 1).exec.held == [] &&
    activeOn (rest s) == [0] && fine (rest s)

-- A start is on its way to node 0 as the history of the resource, which runs on node 1, is erased there. So it
-- will be stopped as it runs twice, for which the erasure is not to blame.
#guard ((wrong { movable with budget := { movable.budget with erases := 1 } } (startOrdered ++ [.metadata 1 0] ++
    twoRounds ++ [.record 1 true, .record 1 true, .graphStarts 1]) [1]).bind fun (_, s) =>
  until_ (fun s => (s.member 0).ctl.te.any (·.asking.any (·.task = .start))) 60 s).any fun s =>
    (play s [.operationEnds 1, .erase 1]).any fun s => activeOn s == [1] && s.members.all (!·.exec.calm)

-- After a partition the resource is stopped for want of quorum, for which an erasure is not to blame.
#guard (playNth (with_ { erases := 1, partition := 1 }) [(.partition [0, 1] [1], 0), (.erase 0, 0)]).any fun (_, s) =>
  s.members.all (!·.exec.calm)
-- Nor if the nodes have met again, but the news that there was no quorum waits, or the DC has only that.
#guard [[], [(Kind.deliver 0, 0), (.deliver 0, 0)]].all fun ks =>
  (playNth (with_ { erases := 1, partition := 1 }) ([(.partition [0, 1] [1], 0)] ++ ks ++ [(.merge [0] [1], 0)])).any
    fun (_, s) => s.quorate [0, 1] && !s.runsWell 0
#guard (with_ {}).runsWell 0 &&
  !((with_ {}).modify 0 fun m => { m with ctl := { m.ctl with quorum := false } }).runsWell 0
-- What another part does not know does not matter.
#guard (playNth (with_ { partition := 1 } 0 3) [(.partition [0, 1, 2] [2], 0), (.deliver 0, 0), (.deliver 0, 0),
    (.deliver 1, 0), (.deliver 1, 0)]).any fun (_, s) => s.runsWell 0
#guard (playNth (with_ { erases := 1 }) [(.erase 0, 0)]).any fun (_, s) => (s.member 0).exec.calm

/-! ## Standby -/

-- A client puts the node in standby on which the resource runs: it is moved away. Taken out again, the node may
-- have the resource, which stays where it is.
def spared : Option (List Event × Cluster) := playNth (with_ { standbys := 2 }) [(.standby [0, 1] 0, 0)]
#guard spared.any fun (es, s) => es.map (·.action) == [.standby [0, 1] 0 true] && s.asked == [0] &&
  s.members.all (·.standby == [0]) && (s.member 0).ctl.state = .policyEngine
#guard spared.any fun (_, s) => let t := rest s
  activeOn t == [1] && fine t && t.parts.all t.settled
#guard (spared.bind fun (_, s) => playNth (rest s) [(.standby [0, 1] 0, 0)]).any fun (_, s) =>
  s.asked == [] && s.members.all (·.standby == []) && activeOn (rest s) == [1] && fine (rest s)
-- With both in standby, it runs nowhere.
#guard (spared.bind fun (_, s) => playNth (rest s) [(.standby [0, 1] 1, 0)]).any fun (_, s) =>
  activeOn (rest s) == [] && fine (rest s) && (rest s).parts.all (rest s).settled
-- With three nodes, of which one is down, the other two have quorum: it is stopped, and started nowhere.
#guard (play (with_ { standbys := 1, crashReboot := 1 } 0 3) [.crash 2, .standby [0, 1] 0]).any fun s =>
  let t := rest s
  t.parts.all t.settled && activeOn t == [] && t.parts.all (standbyEmptyB t)
-- A request in one part of a cluster that is parted does not count, though the CIBs of the part have it. After
-- the merge, all have the newer CIB.
#guard (play (with_ { standbys := 1, partition := 1 }) [.partition [0, 1] [1]]).any fun s =>
  (play (rest s) [.standby [0] 0, .merge [0] [1]]).any fun s => s.asked == [] &&
    (s.member 0).standby == [0] && (s.member 1).standby == [] && (rest s).members.all (·.standby == [0])
-- What the model does not violate would be noticed.
#guard spared.any fun (_, s) => let t := (rest s).modify 0 fun m => { m with exec := { m.exec with active := true } }
  !standbyAskedB t [0, 1]
#guard !standbyEmptyB (changed 0 fun m => { m with standby := [0] }) [0, 1] &&
  standbyEmptyB (changed 0 fun m => { m with standby := [1] }) [0, 1]
#guard !noStartInStandbyB { action := .tick 0, ordered := [by1 .start 1] }
    (changed 0 fun m => { m with ctl := { m.ctl with te := m.ctl.te.map ({ · with standby := [1] }) } }) &&
  noStartInStandbyB { action := .tick 0, ordered := [by1 .start 1, by1 .stop 0] } still

/-! ## The removal of a node -/

/-- Two nodes, of which node 0 is the DC, and node 2, which is down and out of Corosync's configuration. -/
def without (b : Budget) : Cluster :=
  (initial { nodes := 3, jointViews := true, removed := true, budget := b }).getD 0 (warm b)
/-- Whether each controller knows node 2, and whether each CIB has it. -/
def traces (s : Cluster) : List Bool × List Bool :=
  ([0, 1].map (s.knows · 2), [0, 1].map fun n => (s.member n).nodes.contains 2)
#guard traces (without {}) == ([true, true], [true, true]) && (without {}).quorate [0, 1] &&
  !(without {}).quorate [0] && (kinds (without {})).all (!· matches .boot .. | .remove _ | .purge _)
-- A client on node 1 removes it: the controllers forget it, and no CIB has it any more.
def removedWell : Option (List Event × Cluster) := playNth (without { removals := 1 }) [(.remove 1, 0), (.purge true, 0)]
#guard removedWell.any fun (_, s) => traces s == ([true, true], [false, false]) && s.forgetting &&
  s.removal.any (·.told) && traces (rest s) == ([false, false], [false, false]) && fine (rest s)
-- The change of the CIB fails, but the client is told that the removal succeeded.
#guard (wrong (without { removals := 1, cibFailures := 1 }) [.remove 1, .purge false]).any fun (l, s) =>
  l == ["removed-gone"] && traces (rest s) == ([false, false], [true, true]) &&
    wrongIn (rest s) == ["expect-removed-stays-out"]
/-- The nodes are parted, and a client on node `n` removes node 2. The other node does not learn of it. The parts
meet again. -/
def parted (n : Nat := 0) : Option Cluster := do
  let (_, s) ← playNth (without { removals := 1, partition := 1, daemonCrash := 1 }) [(.partition [0, 1] [1], 0)]
  let (_, s) ← playNth (rest s) [(.remove n, 0), (.purge true, 0)]
  let s := rest s
  guard (traces s == ([n != 0, n != 1], [n != 0, n != 1]) && fine s)
  pure (rest (← playNth s [(.merge [0] [1], 0)]).2)
-- Node 1 was the DC of its part, and writes the nodes that it knows into the CIB as the membership changes. So
-- node 2 is back in both CIBs, though the client had been told that it was removed.
#guard parted.any fun s => s.parts == [[0, 1]] && s.settled [0, 1] && traces s == ([false, true], [true, true]) &&
  s.removal.any (·.told) && wrongIn s == ["expect-removed-stays-out"]
-- The same the other way round. Later a CIB with node 2 is copied that never lacked it, which changes nothing.
#guard (parted 1).any fun s => s.parts == [[0, 1]] && s.settled [0, 1] && traces s == ([true, false], [true, true]) &&
  s.removal.any (·.told) && wrongIn s == ["expect-removed-stays-out"]
-- What was sent before the CIB was changed is not lost once that has come.
#guard (playNth (without { removals := 1, partition := 1 }) [(.remove 1, 0)]).any fun (_, s) =>
  (s.cuts [0] [1]).length == 2 && (playNth s [(.purge true, 0)]).any fun (_, s) => (s.cuts [0] [1]).length == 1

-- If the CIB in which it was deleted is replaced by one in which it was not, that is not counted.
#guard removedWell.any fun (_, s) =>
  let t := (rest s).modify 1 fun m => { m with nodes := [0, 1, 2], purged := false, version := ⟨9, 0, 0⟩ }
  let t := t.modify 0 fun m => { m with ctl := { m.ctl with syncs := [1] } }
  (playNth t [(.sync 0 0 none, 0)]).any fun (_, s) => traces s == ([false, false], [true, true]) &&
    s.removal.any (!·.told)

/-! ## Numbers -/

-- To keep the order, and whether one follows right on another.
#guard [3, 4, 9].map (squeeze [9, 3, 4]) == [1, 2, 4] && [0, 1, 7].map (squeeze [7, 0, 1]) == [0, 1, 3]
-- A state that is tidy stays so, along a run with a fault.
#guard (play (with_ { daemonCrash := 1, moves := 1 }) [.kill 0]).any fun s =>
  (List.range 60).all fun k =>
    let t := fairRun false k s
    t.tidy == t.tidy.tidy && (kinds t).length == (kinds t.tidy).length

/-! ## Fencing: the scheduler

What `fencingPlans` decides for node 0, the DC, which is a member, and node 1. The states and the answers are those
of a table that `crm_simulate` of Pacemaker 2.1.11 gave for two nodes, without what it says of the fence device
and of the operations that a fencing stands for. -/

def node (member online joined : Bool) (expected : Expected) : Option NodeState :=
  some { member, online, joined, expected }
/-- Node 1: one that is up; one that is lost, or whose controller is gone, where that is not expected; the same where
it is expected; and one that is up but was recorded as fenced. -/
def good := node true true true .member
def lost := node false false false .member
def noController := node true false false .member
def downAsExpected := node false false false .down
def backTooEarly := node true true false .down

/-- The nodes that are fenced, those on which the resource is probed and stopped, and where it is started, if its
records have the statuses `a` and `b`. -/
def decides (a : Status) (x : Option NodeState) (b : Status) (quorum : Bool := true) :
    List (List Nat × List Nat × List Nat × List Nat) :=
  (fencingPlans [0, 1] 0 (fun n => if n = 0 then good else x) quorum (fun n => if n = 0 then a else b)
    (fun _ => false) false).map fun (ps, _) =>
      let on (f : Planned → Bool) := (ps.filter f).map (·.node)
      (on (·.fence), on fun p => p.task = .other && !p.fence, on (·.task = .stop), on (·.task = .start))

#guard decides .stopped good .running == [([], [], [], [])]
-- A node that is lost, was never seen or has no controller, and one on which a stop failed, is fenced.
#guard [lost, noController, none].all fun x => decides .stopped x .running == [([1], [], [], [0])]
#guard [Status.unknown, .stopped].all fun b => decides .running lost b == [([1], [], [], [])]
#guard decides .stopped none .unknown == [([1], [], [], [0])]
#guard decides .unknown lost .stopped == [([1], [0], [], [0])]
#guard decides .running lost .running == [([1], [], [0], [0])]
#guard decides .failed lost .stopped == [([1], [], [0], [0])]
#guard decides .stopped good .stuck == [([1], [], [], [0])]
-- Without quorum only a member is, and nothing starts.
#guard decides .stopped lost .running false == [([], [], [], [])]
#guard decides .stopped noController .running false == [([1], [], [], [])]
#guard decides .stopped good .stuck false == [([1], [], [], [])]
-- A node that is expected to be down is only fenced if the resource may run there.
#guard [Status.running, .starting, .failed].all fun b => decides .stopped downAsExpected b == [([1], [], [], [0])]
#guard decides .stopped downAsExpected .unknown == [([], [], [], [0])]
#guard decides .stopped (node false false false .none) .unknown == [([], [], [], [0])]
-- One that is back but was recorded as fenced is not fenced. Unless it is known that the resource does not run
-- there, it is started nowhere.
#guard [Status.unknown, .running, .starting, .failed].all fun b =>
  decides .stopped backTooEarly b == [([], [], [], [])] && decides .unknown backTooEarly b == [([], [0], [], [])]
#guard decides .stopped backTooEarly .stopped == [([], [], [], [0])]
#guard decides .unknown backTooEarly .stopped == [([], [0], [], [0])]
#guard [Status.unknown, .stopped].all fun b => decides .running backTooEarly b == [([], [], [], [])]
#guard [Status.running, .starting, .failed].all fun b => decides .running backTooEarly b == [([], [], [0], [])]
#guard decides .stopped backTooEarly .stuck == [([1], [], [], [0])]
#guard decides .running backTooEarly .stuck == [([1], [], [0], [0])]
#guard decides .stopped (node true true false .member) .running == [([], [], [], [])]
#guard decides .stopped (node true false false .down) .unknown == [([], [], [], [])]
#guard decides .stopped (node true false false .down) .stopped == [([], [], [], [0])]

/-! ## Fencing: runs

As above, these follow the C code as we read it, and the scheduler's rules. -/

/-- A settled cluster whose nodes are fenced, with the resource on `holder`. Two nodes have `two_node` set. -/
def fencing (b : Budget) (holder : Nat := 0) (nodes : Nat := 2) (attempts : Nat := 10) : Cluster :=
  (initial { nodes, jointViews := true, resource := true, fencing := true, twoNode := nodes == 2,
             fenceAttempts := attempts, budget := b }).getD holder (warm b)
/-- Take steps that need no fault, but none that `hold` names, as long as there are any. -/
def untilStill (hold : Kind → Bool) : Nat → Cluster → Cluster
  | 0, s => s
  | fuel + 1, s =>
    let work := if !s.urgent.isEmpty then s.urgent else
      ((s.parts.flatten.flatMap fun n => (s.member n).work n) ++ s.fenceWork).filter (!hold ·)
    let timers := (s.parts.filter s.quiet).flatten.flatMap fun n => (s.member n).timers.map (Kind.timer n · false)
    match (work ++ timers).head?.bind fun k => (gen s k).head? with
    | some (e, t) => untilStill hold fuel (t.mark e).tidied
    | none => s
def noTell (k : Kind) : Bool := k matches .fenceTell ..
def noOff (k : Kind) : Bool := k matches .fenceOff ..
def nothing (_ : Kind) : Bool := false
/-- `playNth` of steps that have one outcome each, and then `untilStill`. -/
def go (ks : List (Kind × Nat)) (hold : Kind → Bool) (s : Cluster) : Option Cluster :=
  (playNth s ks).map fun (_, s) => untilStill hold 400 s
def joinedTo (s : Cluster) (d n : Nat) : Bool := (s.member d).ctl.phase n = .confirmed
def expects (s : Cluster) (d n : Nat) : Expected := (s.member d).ctl.expected n

-- In a settled cluster nothing is to be done, and every CIB has the states and the records.
#guard [2, 3].all fun n => (List.range n).all fun h =>
  let s := fencing {} h n
  (kinds s).isEmpty && fine s && s.members.all fun m => m.states.length == n && m.records.length == n
-- A node that crashed is fenced, and the resource starts on the other after that, and only then.
def crashing : Option Cluster := go [(.crash 1, 0)] noOff (fencing { crashReboot := 1 } 1)
#guard crashing.any fun s => activeOn s == [] &&
  (s.fencings.map fun f => (f.target, f.executor, f.off)) == [(1, 0, false)]
#guard (crashing.map (untilStill nothing 400)).any fun s =>
  activeOn s == [0] && s.fencings.isEmpty && expects s 0 1 == .down && s.parts == [[0]]
-- As the other boots, it has no quorum before it sees the first, and joins then.
#guard ((crashing.map (untilStill nothing 400)).bind (go [(.boot 1 [0], 0)] nothing)).any fun s =>
  activeOn s == [0] && joinedTo s 0 1 && fine s
#guard (play (fencing { crashReboot := 2 }) [.crash 0, .crash 1, .boot 1 []]).any fun s => !s.quorate [1]

-- If it boots alone, becomes a DC itself, and they meet, its CIB, which has no states, does not replace that of the
-- other in the model (`Member.version`), which would have both nodes fenced then as they were never seen.
#guard ((((crashing.map (untilStill nothing 400)).bind (go [(.boot 1 [], 0)] nothing)).map fun s =>
    { s with budget := { s.budget with partition := 1 } }).bind (go [(.merge [0] [1], 0)] nothing)).any fun s =>
  (s.member 1).version == (s.member 0).version && activeOn s == [0] && joinedTo s 0 1 && s.fencings.isEmpty && fine s
-- A node is fenced without delay though it is a member, if only its controller is gone.
#guard (go [(.kill 1, 0), (.leave 1, 0)] (fun k => noOff k || k matches .spawn _) (fencing { daemonCrash := 1 } 1)).any
  fun s => activeOn s == [1] && s.parts == [[0, 1]] && s.fencings.map (·.target) == [1]

-- After as many failures as are allowed, nothing is tried again. Before that, it is at once.
def failing (attempts : Nat) : Option Cluster := do
  let s ← go [(.crash 1, 0)] noOff (fencing { crashReboot := 1, fenceFailures := 1 } 1 2 attempts)
  go [(.fenceReport 0 false, 0)] noOff s
#guard (failing 1).any fun s => s.fencings.isEmpty && s.isDc 0 && (s.member 0).ctl.state = .idle && activeOn s == []
#guard (failing 2).any fun s => s.fencings.map (·.target) == [1] && activeOn (untilStill nothing 400 s) == [0]

-- The DC's request was merged with a client's. If that fails as its executor goes down, the DC's has failed too, and is
-- made again.
#guard ((go [(.fenceAsk 1 2, 0), (.crash 2, 0), (.crash 1, 0)] noOff
    (fencing { crashReboot := 2, fenceRequests := 1 } 2 3)).bind (go [(.boot 1 [0], 0)] noOff)).any fun s =>
  s.isDc 0 && !s.fencings.isEmpty && s.fencings.all (fun f => !f.merged && f.ended.isNone && f.asker == 0) &&
    s.parts.all fun part => (untilStill nothing 400 s).settled part
-- If it is parted from the executor, it does not get the result from there, but has to take it for failed.
#guard ((go [(.fenceAsk 1 2, 0), (.crash 2, 0)] noOff
    (fencing { crashReboot := 1, fenceRequests := 1, partition := 1 } 2 3)).bind
    (go [(.partition [0, 1] [1], 0)] noOff)).any fun s =>
  s.isDc 0 && s.fencings.map (fun f => (f.asker, f.executor, f.merged)) == [(1, 1, false)] &&
    ((s.member 0).ctl.te.bind (·.fencing)).any (·.failures == [0, 0, 1]) && s.parts.all fun part =>
      (untilStill nothing 400 s).settled part
-- Only the controller of the node that made the request hears of it as well as of the one with which it was merged.
#guard ((go [(.fenceAsk 0 1, 0), (.crash 1, 0)] noOff
    (fencing { crashReboot := 1, fenceRequests := 1, fenceFailures := 1 } 1 3)).bind
    (go [(.fenceReport 0 false, 0)] noOff)).any fun s =>
  [0, 2].all fun n => ((s.member n).ctl.te.bind (·.fencing)).any (·.failures == [0, 1, 0])

/-- A client has node 1 fenced, which boots at once. The DC, node 0, has the news of that, and the answer to a request
of its own, which was merged with the client's, but the news of this one are on their way to it. The fencer sends these
right after the answer, so its connection would have to be held up just there; that this happens is not shown. -/
def back (b : Budget) : Option Cluster := do
  let s ← go [(.fenceAsk 0 1, 0), (.fenceOff 0 true, 0)]
    (fun k => noTell k || k matches .fenceReport .. | .spawn _) (fencing { b with fenceRequests := 1, lateNews := 1 })
  go [(.boot 1 [0], 0), (.fenceReport 0 true, 0), (.fenceTell 0 0, 0), (.fenceAnswer 0, 0)] noTell s
-- It joins. Then the news come: the DC takes it for down, and nothing has it join again.
#guard (back {}).any fun s => joinedTo s 0 1 && statuses s == [.running, .stopped] && s.fencings.length == 1
#guard ((back {}).map (untilStill nothing 400)).any fun s =>
  !joinedTo s 0 1 && expects s 0 1 == .down && statuses s == [.running, .unknown] && s.parts == [[0, 1]] &&
    (kinds s).isEmpty && (wrongIn s).contains "all-counted"
-- If the resource was moved to it before the news came, its record is deleted while it runs. It is started nowhere
-- then, as the node is there.
def forgotten : Option Cluster := do
  let s ← back { moves := 1, transitions := 1, partition := 1 }
  let s ← go [(.recalculate 0, 0), (.graphStarts 0, 1)] noTell s
  guard (activeOn s == [1] && statuses s == [.stopped, .running])
  some (untilStill nothing 400 s)
#guard forgotten.any fun s => activeOn s == [1] && statuses s == [.stopped, .unknown] && s.fencings.isEmpty
-- But as the nodes are parted, the DC starts it without having the other fenced, where it still runs.
#guard (forgotten.bind (go [(.partition [0, 1] [1], 0)] noOff)).any fun s =>
  activeOn s == [0, 1] && (s.fencings.map (·.target)).all (· ≠ 1)

-- The same where the DC is the node that is fenced, and the other becomes the DC, with the news held up for as long.
def deposed : Option Cluster :=
  go [(.fenceAsk 1 0, 0), (.fenceOff 0 true, 0), (.boot 0 [1], 0), (.fenceReport 0 true, 0)] noTell
    (fencing { fenceRequests := 1, lateNews := 1 } 1)
#guard deposed.any fun s => s.isDc 1 && joinedTo s 1 0 && statuses s == [.stopped, .running]
#guard (deposed.map (untilStill nothing 400)).any fun s =>
  s.isDc 1 && !joinedTo s 1 0 && statuses s == [.unknown, .running]

/-- The DC, node 0, crashes, and a client has node 2 fenced. Node 1 gets the news while it still takes node 0 for the
DC, so it records nothing. Node 0 boots, and node 1 becomes the DC. -/
def unrecorded (holder : Nat) : Option Cluster := go [(.crash 0, 0), (.fenceAsk 1 2, 0), (.fenceOff 0 true, 0),
  (.fenceReport 0 true, 0), (.fenceTell 0 1, 0), (.boot 0 [1], 0)] noOff
  (fencing { crashReboot := 1, fenceRequests := 1, lateNews := 1 } holder 3)
-- It has node 2 fenced once more if the resource ran there, and otherwise not.
#guard (unrecorded 2).any fun s => s.isDc 1 && s.fencings.map (·.target) == [2] &&
  statuses s == [.stopped, .stopped, .running]
#guard (unrecorded 1).any fun s => s.isDc 1 && s.fencings.isEmpty && s.parts.all s.settled

-- The DC and another node crash at once. The next DC takes that node for one that is meant to be down, and has it
-- fenced only if the resource may run there.
def lostWithDc (holder : Nat) : Option Cluster :=
  go [(.crash 0, 0), (.crash 2, 0), (.boot 0 [1], 0)] noOff (fencing { crashReboot := 2 } holder 3)
#guard (lostWithDc 0).any fun s => s.isDc 1 && s.fencings.isEmpty && expects s 1 2 == .down && (activeOn s).length == 1
#guard (lostWithDc 2).any fun s => s.fencings.map (·.target) == [2] && activeOn s == []
-- If only the controller of the DC dies as the other node crashes, it does not see that node when it starts
-- again, and writes nothing of it: the CIB has it as a member, and the resource that ran there is not recovered.
#guard (go [(.kill 0, 0), (.crash 1, 0), (.leave 0, 0)] noOff
    (fencing { crashReboot := 1, daemonCrash := 1 } 1)).any fun s =>
  s.isDc 0 && s.fencings.isEmpty && s.parts.all s.settled && activeOn s == [] &&
    (s.member 0).states[1]? == some good && statuses s == [.stopped, .running]

-- Two parts meet, and the DC of one, node 1, loses the election and gives up the role. If the winner goes down before it
-- offers a join, node 1 waits for a DC without a timer, though it is alone and there is none. An
-- offer or a second vote of the winner would have spared it that. No fencing is needed for that (F-0030).
#guard (((initial { nodes := 2, jointViews := true, budget := { partition := 1, crashReboot := 1 } })[1]?).bind fun s =>
    play s [.partition [0, 1] [1], .deliver 1, .deliver 1, .deliver 1, .merge [0] [1], .deliver 0, .deliver 1, .deliver 1,
      .order 1, .deliver 1, .deliver 1, .crash 0]).any fun s => let t := rest s
  s.isDc 1 == false && t.parts == [[1]] && (t.member 1).ctl.state == .pending && (t.member 1).ctl.dcName == none &&
    t.settled [1] && wrongIn t == ["one-dc", "expect-one-dc", "all-counted"]

/-! ## Fencing: the properties -/

/-- `playNth`, and then steps as of `untilStill`; with the properties that the steps violate, each once. -/
def judged (ks : List (Kind × Nat)) (hold : Kind → Bool) (s : Cluster) : Option (List String × Cluster) := do
  let judge (w : List String) (s : Cluster) (et : Event × Cluster) : List String × Cluster :=
    let t := (et.2.mark et.1).tidied
    (w ++ ((properties.filter fun p => !p.step s et.1 t).map (·.name)).filter (!w.contains ·), t)
  let (w, s) ← ks.foldlM (init := ([], s)) fun (w, s) (k, i) => do
    guard ((kinds s).contains k)
    some (judge w s (← (gen s k)[i]?))
  let rec on : Nat → List String × Cluster → List String × Cluster
    | 0, r => r
    | fuel + 1, (w, s) =>
      let work := if !s.urgent.isEmpty then s.urgent else
        ((s.parts.flatten.flatMap fun n => (s.member n).work n) ++ s.fenceWork).filter (!hold ·)
      let timers := (s.parts.filter s.quiet).flatten.flatMap fun n =>
        (s.member n).timers.map (Kind.timer n · false)
      match (work ++ timers).head?.bind fun k => (gen s k).head? with
      | some et => on fuel (judge w s et)
      | none => (w, s)
  some (on 400 (w, s))
def verdict (ks : List (Kind × Nat)) (s : Cluster) (hold : Kind → Bool := nothing) : Option (List String) :=
  (judged ks hold s).map (·.1)

-- A node that crashed, was parted, lost only its controller or that a client wants fenced is fenced as we expect, and the
-- resource is started after that.
#guard [(0, [.crash 0]), (1, [.crash 1]), (1, [.partition [0, 1] [1]]), (1, [.fenceAsk 0 1])].all fun (holder, ks) =>
  verdict (ks.map (·, 0)) (fencing { crashReboot := 1, partition := 1, fenceRequests := 1 } holder) == some []
#guard verdict [(.kill 1, 0), (.leave 1, 0)] (fencing { daemonCrash := 1 } 1) (· matches .spawn _) == some []
-- Late news have a node forgotten that is back.
#guard [back {}, deposed].all fun s => s.bind (verdict []) == some ["expect-late-news-harmless"]
-- If that node is parted before they come, the DC takes it for fenced, and the resource runs twice.
def movedBack : Option Cluster := (back { moves := 1, transitions := 1, partition := 1 }).bind
  (go [(.recalculate 0, 0), (.graphStarts 0, 1)] noTell)
#guard [[], [Kind.deliver 0, .deliver 0, .deliver 0]].all fun heard => (movedBack.bind
    (judged ((Kind.partition [0, 1] [1] :: heard ++ [Kind.fenceTell 0 0]).map (·, 0)) noOff)).any fun (w, s) =>
  w == ["expect-fencing-real"] && activeOn s == [0, 1]
-- As that node is parted then, the resource is started without having it fenced.
#guard forgotten.bind (verdict [(.partition [0, 1] [1], 0)]) == some ["fenced-first", "expect-fenced-before-start"]
-- So it is where a node goes down together with the DC, though it did not run there.
#guard verdict [(.crash 0, 0), (.crash 2, 0), (.boot 0 [1], 0)] (fencing { crashReboot := 2 } 0 3) ==
  some ["fenced-first", "expect-fenced-before-start"]
#guard verdict [(.crash 0, 0), (.crash 2, 0), (.boot 0 [1], 0)] (fencing { crashReboot := 2 } 2 3) == some []
-- A DC records a node as fenced that it lost while it was up, and that was not off since.
def counts : Event := { action := .fenceTell 0 1 true, fenced := [(0, 1)] }
#guard (let s := fencing {}; fencingRealB s counts s) && (let s := (fencing {}).departs [0] [1]; !fencingRealB s counts s)
#guard let s := ((fencing {}).departs [0] [1]).turnsOff 1 true; fencingRealB s counts s
#guard let s := ((fencing {}).departs [0] [1]).enqueue [0] (.group [1] [0]); !fencingRealB s counts s && s.toFence 0 == []
-- A DC has a node fenced that is well, which a client may.
def turning (order : Option Order) (knew : Bool := false) : Cluster :=
  { fencing {} with fencings := [{ target := 1, asker := 0, executor := 0, order, knew }] }
def turned : Event := { action := .fenceOff 0 1 false }
#guard !fencedForCauseB (turning (some (by1 .other 1))) turned && fencedForCauseB (turning none) turned
#guard let s := (turning (some (by1 .other 1))).departs [0] [1]; fencedForCauseB s turned
#guard let s := (turning (some (by1 .other 1))).modify 1 fun m =>
  { m with ctl := { m.ctl with dc := true, peers := m.ctl.peers.map ({ · with join := .confirmed }) } }
  !fencedForCauseB s turned && !fencedForCauseB (s.departs [0] [1]) turned &&
    fencedForCauseB ((s.departs [0] [1]).departs [1] [0]) turned
-- A node that booted after it was fenced is fenced again, by one that knew, without a new reason.
def booted (knew : Bool) : Cluster :=
  ((turning (some (by1 .other 1)) knew).turnsOff 1 true).wakes 1 [0]
#guard !fencedOnceB (booted true) turned && fencedOnceB (booted false) turned
#guard fencedOnceB ((booted true).needsFencing [0] 1) turned
-- A node that was fenced, boots and hears of that goes again before it was let in, which is no new reason.
#guard ((judged [(.fenceAsk 0 1, 0), (.fenceOff 0 true, 0), (.boot 1 [0], 0), (.spawn 1, 0), (.fenceReport 0 true, 0),
    (.fenceTell 0 1, 0), (.leave 1, 0)] nothing (fencing { fenceRequests := 1, lateNews := 1 }))).any fun (w, s) =>
  w == [] && (s.member 0).watch.lost == []
-- If it is parted instead, it may start something, but it is no failed node in the words of the specification.
#guard (judged [(.fenceAsk 0 1, 0), (.fenceOff 0 true, 0), (.boot 1 [0], 0), (.fenceReport 0 true, 0),
    (.fenceTell 0 0, 0), (.partition [0, 1] [1], 0)] (· matches .spawn 1)
    (fencing { fenceRequests := 1, lateNews := 1, partition := 1 } 1)).any fun (w, s) =>
  w == ["expect-fenced-before-start"] && (s.member 0).watch.strange == [1]
-- The marks say what was lost, of whom it was told, and end as the node joins.
#guard (go [(.crash 1, 0)] noOff (fencing { crashReboot := 1 } 1)).any fun s =>
  (s.member 0).watch == { lost := [1] } && (untilStill nothing 400 s |>.member 0).watch == { told := [1] }
#guard (go [(.partition [0, 1] [1], 0)] noOff (fencing { partition := 1 } 1)).any fun s =>
  (s.member 0).watch == { lost := [1], alive := [1] } && (s.member 1).watch == { lost := [0], alive := [0] }
