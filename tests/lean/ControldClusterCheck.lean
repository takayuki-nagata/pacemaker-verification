-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of the model of a cluster of controllers (PcmkVerif.Model.Controld.Cluster and Properties):
-- its functions, and runs replayed event by event, run by
-- tests/scripts/test_controld_model_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld

/-- Take the kinds of events in turn, each its first outcome; none if one is not enabled. -/
def play (s : Cluster) (ks : List Kind) : Option Cluster :=
  ks.foldlM (fun s k => if (kinds s).contains k then (gen s k).head?.map (·.2) else none) s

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
    ((gen s k)[i]?).map fun (e, t) => (es ++ [e], t.tidied) else none) ([], s)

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

-- An executor carries out one operation after another, and its controller learns only what it asked for.
def exec2 : Exec :=
  let o (t : Design.Task) : Order := ⟨t, 0, ⟨1, 1, 0⟩, ⟨1, 1⟩⟩
  ((({} : Exec).push (o .start)).1.push (o .stop)).1
#guard exec2.active && exec2.queue.length == 2 && (exec2.queue.head?.any fun (o, _) => (exec2.push o).2.isEmpty)
#guard (exec2.pop).2.1.map (·.1.outcome) == some .running && (exec2.pop).2.2.map (·.task) == [.stop]
#guard ((exec2.pop).1.pop).2.1.map (·.1.outcome) == some .stopped && !((exec2.pop).1.pop).1.active

/-! ## Numbers -/

-- To keep the order, and whether one follows right on another.
#guard [3, 4, 9].map (squeeze [9, 3, 4]) == [1, 2, 4] && [0, 1, 7].map (squeeze [7, 0, 1]) == [0, 1, 3]
-- A state that is tidy stays so, along a run with a fault.
#guard (play (with_ { daemonCrash := 1, moves := 1 }) [.kill 0]).any fun s =>
  (List.range 60).all fun k =>
    let t := fairRun false k s
    t.tidy == t.tidy.tidy && (kinds t).length == (kinds t.tidy).length
