-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of trace validation of the controllers (PcmkVerif.Model.Validate with the monitor of
-- PcmkVerif.Model.Controld.Trace) on traces made from loose runs of the model and on altered copies,
-- run by tests/scripts/test_controld_trace_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Controld
import PcmkVerif.Cli.ControldTrace

open PcmkVerif.Model.Controld PcmkVerif.Model.Validate
open PcmkVerif.Model.Controld.Design (Phase)

/-! ## Loose runs -/

/-- What is left to do in a loose run without a fault or a client, and the timers of the nodes where
nothing else is; without the end of a transition if `ends` is false. -/
def left (s : Cluster) (ends : Bool := true) : Option Kind :=
  let quiet : Kind → Bool
    | .kill _ | .crash _ | .boot .. | .partition .. | .merge .. | .reform _ | .edited _ | .recalculate _
    | .wake _ | .skipView _ | .timer .. | .graphEnds _ true | .sync _ _ (some .old)
    | .sync _ _ (some .failed) => false
    | .graphEnds _ false => ends
    | _ => true
  let ks := looseKinds s
  (ks.find? quiet).or (ks.find? fun | .timer .. => true | _ => false)

/-- A part of a script: a kind of event, or the rest of what is left to do. -/
inductive Item where
  | one (k : Kind) | rest

/-- Play a script, collecting the state and the event of each step; none if a kind is not enabled. -/
def play (s : Cluster) : List Item → Nat → Option (List Event × Cluster)
  | _, 0 => none
  | [], _ => some ([], s)
  | .one k :: is, fuel + 1 =>
    if !(looseKinds s).contains k && !(k matches .given ..) then none else
      (gen s k).head?.bind fun (e, t) => (play t is fuel).map fun (es, u) => (e :: es, u)
  | .rest :: is, fuel + 1 => match left s with
    | none => play s is fuel
    | some k => (gen s k).head?.bind fun (e, t) =>
        (play t (.rest :: is) fuel).map fun (es, u) => (e :: es, u)

/-- The trace of a script from two nodes that are down, each step 10 ms after the one before. -/
def traceOf (script : List Item) : Trace :=
  let es := ((play (initialDown 2) script 2000).getD ([], initialDown 0)).1
  let notes := es.zipIdx.map fun (e, i) => (i, project 2 e)
  { nodes := 2, seqs := (List.range 3).map fun j => notes.flatMap fun (i, k, l) =>
      if k = j then l.map fun o => { t := 10 * i, obs := o } else [] }

def result (tr : Trace) : String :=
  match search (validator tr) tr.start.1 tr.start.2 100000 with
  | .accepted w _ => if checkWitness (validator tr) tr.start.1 tr.start.2 w then "accepted"
      else "replay-refused"
  | .rejected .. => "rejected"
  | .inconclusive .. => "inconclusive"

/-- The trace with sequence `j` changed by `f`. -/
def alter (tr : Trace) (j : Nat) (f : List Timed → List Timed) : Trace :=
  { tr with seqs := tr.seqs.modify j f }

/-- The observations of a kind on sequence `j`. -/
def lines (tr : Trace) (j : Nat) (kind : String) : List (List Arg) :=
  (tr.seqs.getD j []).filterMap fun o => if o.obs.kind == kind then some o.obs.args else none

/-- Without the observations of a kind on sequence `j`. -/
def without (tr : Trace) (j : Nat) (kind : String) : Trace :=
  alter tr j (·.filter (·.obs.kind != kind))

/-- With other arguments of the observations of a kind on sequence `j`. -/
def withArgs (tr : Trace) (j : Nat) (kind : String) (f : List Arg → List Arg) : Trace :=
  alter tr j (·.map fun o =>
    if o.obs.kind == kind then { o with obs := { o.obs with args := f o.obs.args } } else o)

/-! ## Two nodes that start one after the other -/

def start : List Item :=
  [.one (.boot 0 []), .one (.given 0 (.cpu 5000)), .rest, .one (.boot 1 [0]), .rest]
def tr : Trace := traceOf start

#guard (play (initialDown 2) start 2000).any fun (_, s) =>
  s.isDc 0 && !s.isDc 1 && s.members.all (·.dcUuid == some 0)
#guard lines tr 2 "boot" == [[.num 0], [.num 1]]
#guard lines tr 0 "dc-takeover" == [[]] && lines tr 1 "dc-takeover" == []
#guard (lines tr 1 "verdict-confirmed").length == 1
#guard result tr == "accepted"

-- A line that the model does not log, one that the trace lacks, one with another argument, a node that
-- did not start, and a fault that is not possible are each rejected.
#guard result (alter tr 1 (· ++ [{ t := 100000, obs := { kind := "dc-takeover" } }])) == "rejected"
#guard ["dc-takeover", "vote-won", "join-round", "offer-made", "join-accepted", "join-finalized",
  "verdict-sent", "join-answered", "fsa-transition", "sent", "got", "controller-node", "te-runs",
  "start"].all fun k => !(lines tr 0 k).isEmpty && result (without tr 0 k) == "rejected"
#guard ["join-round", "offers-all", "accepted-count", "confirm-taken"].all fun k =>
  !(lines tr 0 k).isEmpty && result (withArgs tr 0 k fun
    | .num n :: as => .num (n + 1) :: as
    | as => as) == "rejected"
#guard result (alter tr 2 (·.take 1)) == "rejected"
#guard result (alter tr 2 (· ++ [{ t := 100000, obs := { kind := "merge", args := [.nodes [0, 1]] } }]))
  == "rejected"
-- What the environment gives a node may come without a use of it, but it is not made up.
#guard result (alter tr 0 (· ++ [{ t := 100000, obs := (Given.version ⟨0, 7, 0⟩).note }])) == "accepted"

-- Where the CIB of a node changed between the offer and the answer, the trace names each version that it
-- had, and the validator takes any: here node 1 has the better CIB, and the DC logs that.
def versioned : Trace := traceOf [.one (.boot 0 []), .one (.given 0 (.cpu 5000)),
  .one (.given 0 (.version ⟨0, 5, 0⟩)), .rest, .one (.boot 1 [0]), .one (.given 1 (.version ⟨0, 7, 0⟩)), .rest]
def answeredWith (vs : List PcmkVerif.Model.Cib.Version) : Trace :=
  withArgs versioned 1 "version" fun _ => vs.flatMap fun v => (Given.version v).note.args
#guard result versioned == "accepted" && lines versioned 1 "version" == [[.num 0, .num 7, .num 0]]
#guard (lines versioned 0 "join-finalized").contains [.num 1, .num 2, .num 1]
#guard result (answeredWith [⟨0, 3, 0⟩]) == "rejected"
#guard result (answeredWith [⟨0, 3, 0⟩, ⟨0, 4, 9⟩]) == "rejected"
#guard result (answeredWith [⟨0, 7, 0⟩, ⟨0, 3, 0⟩]) == "accepted"
#guard result (answeredWith [⟨0, 3, 0⟩, ⟨0, 7, 0⟩]) == "accepted"
#guard result (answeredWith []) == "rejected"
-- A version that would be the best too, but is not the one that the DC logs.
#guard lines versioned 0 "join-generation" |>.contains [.num 0, .num 7, .num 0]
#guard result (answeredWith [⟨0, 6, 0⟩]) == "rejected"
#guard result (answeredWith [⟨0, 6, 0⟩, ⟨0, 7, 0⟩]) == "accepted"

-- The times order the steps across the nodes, but for a millisecond: node 1 cannot get the DC's verdict
-- before that is sent.
def verdictAt (tr : Trace) (t : Nat → Nat) : Trace :=
  alter tr 1 (·.map fun o =>
    if o.obs == ⟨"got", [.num 0, .word "join_ack_nack"]⟩ then { o with t := t o.t } else o)
def verdictSent : Nat :=
  ((tr.seqs.getD 0 []).filter (·.obs == ⟨"sent", [.num 1, .word "join_ack_nack"]⟩)).map (·.t) |>.headD 0
#guard 0 < verdictSent && (lines tr 1 "got").contains [.num 0, .word "join_ack_nack"]
#guard result (verdictAt tr fun _ => verdictSent - 1) == "accepted"
#guard result (verdictAt tr fun _ => verdictSent - 2) == "rejected"

/-! ## Processor times -/

-- The DC and the other node vote again after a change of the CIB, with the times of the trace: the one
-- that used more wins. A trace whose times say otherwise is rejected.
def voteAgain (a b : Nat) : Trace :=
  traceOf (start ++ [.one (.given 0 (.cpu a)), .one (.given 1 (.cpu b)), .one (.edited 0), .rest])
#guard lines (voteAgain 9000000 2000000) 0 "dc-takeover" == [[], []]
#guard lines (voteAgain 2000000 9000000) 1 "dc-takeover" == [[]]
#guard result (voteAgain 9000000 2000000) == "accepted"
#guard result (voteAgain 2000000 9000000) == "accepted"
#guard result (withArgs (voteAgain 2000000 9000000) 1 "cpu" fun _ => [.num 1000000]) == "rejected"
#guard result (without (voteAgain 2000000 9000000) 0 "cib-edited") == "rejected"

/-! ## Faults -/

/-- After the start, a fault, the rest, another, and the rest. -/
def faulty (a : List Kind) (b : List Kind := []) : Trace :=
  traceOf (start ++ a.map .one ++ .rest :: (b.map .one ++ if b.isEmpty then [] else [.rest]))
#guard [faulty [.crash 0] [.boot 0 [1]], faulty [.crash 1], faulty [.kill 0], faulty [.kill 1],
    faulty [.partition [0, 1] [1]] [.merge [0] [1]], faulty [.reform [0, 1]]].all fun t =>
  (t.seqs.getD 2 []).length > 2 && result t == "accepted"
-- Each fault is needed for what the nodes log after it, and none happens that the trace does not show.
-- (With the crash goes the second boot, and with the partition the merge: these alone are impossible.)
def without2 (t : Trace) (j : Nat) (k : String) (n : Nat) : Trace :=
  alter (without t j k) j (·.take n)
#guard result (without2 (faulty [.crash 0] [.boot 0 [1]]) 2 "crash" 2) == "rejected"
#guard result (without (faulty [.kill 0]) 2 "kill") == "rejected"
#guard result (without2 (faulty [.partition [0, 1] [1]] [.merge [0] [1]]) 2 "partition" 2) == "rejected"
#guard result (withArgs (faulty [.crash 1]) 2 "crash" fun _ => [.num 0]) == "rejected"
#guard result (without (faulty [.partition [0, 1] [1]] [.merge [0] [1]]) 2 "merge") == "rejected"
#guard result (without (faulty [.reform [0, 1]]) 2 "reform") == "rejected"
-- So a fault in the middle of what the nodes do in spite of it. (One at the end is accepted: the trace
-- ends before its consequences.)
def split (t : Nat) : Trace :=
  alter tr 2 (· ++ [{ t, obs := ⟨"partition", [.nodes [0], .nodes [1]]⟩ }])
#guard result (split ((((tr.seqs.getD 1 []).map (·.t)).headD 0) + 1)) == "rejected"
#guard result (split 100000) == "accepted"

/-! ## A step that a crash or the end of the trace cuts off -/

/-- The place of the last `start` of node `j`, or the end of its sequence if it started only once. -/
def lastStart (t : Trace) (j : Nat) : Nat :=
  let s := t.seqs.getD j []
  match (s.zipIdx.filter (·.1.obs.kind == "start")).drop 1 |>.getLast? with
  | some (_, i) => i
  | none => s.length
/-- A trace without the last `n` lines of node `j` before that. -/
def cutOff (t : Trace) (j n : Nat) : Trace :=
  alter t j fun s => s.take (lastStart t j - n) ++ s.drop (lastStart t j)
/-- How many lines of the last step of node `j` before that can be missing: all but its first. -/
def canMiss (t : Trace) (j : Nat) : Nat :=
  let before := (t.seqs.getD j []).take (lastStart t j)
  (before.filter (·.t == (before.getLast?.map (·.t)).getD 0)).length - 1
/-- The trace with all from the driver's observation `i` on later by `d`. -/
def later (t : Trace) (i d : Nat) : Trace :=
  let from_ := ((t.seqs.getD 2 [])[i]?.map (·.t)).getD 0
  { t with seqs := t.seqs.map (·.map fun o => if from_ ≤ o.t then { o with t := o.t + d } else o) }
def crashed : Trace := faulty [.crash 1] [.boot 1 [0]]
/-- A controller killed in the middle of things, which `pacemakerd` starts again. -/
def killed : Trace := faulty [.kill 1]
/-- The second crash comes when the first is over. -/
def crashedTwice : Trace :=
  traceOf (start ++ [.one (.crash 1), .rest, .one (.boot 1 [0]), .rest, .one (.crash 1), .rest,
    .one (.boot 1 [0]), .rest])
#guard [crashed, killed, crashedTwice].all fun t => 0 < canMiss t 1 &&
  (List.range (canMiss t 1 + 1)).all fun n => result (cutOff t 1 n) == "accepted"
-- The crash may have begun earlier than it took effect.
#guard result (alter (cutOff crashed 1 1) 2 (·.map fun o =>
  if o.obs.kind == "crash" then { o with t := o.t - 200, span := 200 } else o)) == "accepted"
-- The step was cut off only if the crash came soon after it,
#guard result (later (cutOff crashed 1 1) 2 1000) == "accepted"
#guard result (later (cutOff crashed 1 1) 2 3000) == "rejected"
#guard result (later crashed 2 3600000) == "accepted"
-- if what is missing is its end,
#guard result (alter crashed 1 (·.eraseIdx (lastStart crashed 1 - 2))) == "rejected"
#guard result (alter tr 1 fun s => s.eraseIdx (s.length - 2)) == "rejected"
-- and if the next fault of the node is one that ends the controller, or the trace ends.
-- (Without the kill the second start is impossible anyway, so this asks the monitor itself.)
def fits (t : Trace) : Nat :=
  let m := canMiss t 1 + 1
  let i := lastStart t 1 - m
  let mine := (((t.seqs.getD 1 []).drop i).take m).map (·.obs)
  ({ pos := [0, i, 2] } : Config).fitting (cutOff t 1 1).index 1 mine
#guard fits killed == canMiss killed 1 && fits (without killed 2 "kill") == 0
#guard result (cutOff tr 1 1) == "accepted"
#guard result (alter (cutOff tr 1 1) 0 (· ++
  [{ t := 100000, obs := (Given.version ⟨0, 7, 0⟩).note }])) == "rejected"

/-! ## What only loose runs have -/

/-- A state in the middle of a script, and what can happen there. -/
def there (script : List Item) (p : Cluster → Bool) : Bool :=
  (play (initialDown 2) script 2000).any (p ·.2)

-- A controller joins the process group some time after it was started, and the messages that it sends
-- are ordered later than it sends them.
#guard there [.one (.boot 0 []), .one (.spawn 0)] fun s =>
  !(s.member 0).joined && (looseKinds s).contains (.join 0)
#guard there (start ++ [.one (.edited 0)]) fun s =>
  (s.member 0).ctl.woken && (looseKinds s).contains (.resume 0) && !(looseKinds s).contains (.wake 0)
-- Of two changes of the membership that a node was not told yet, the first may be left out.
def twice : List Item := start ++ [.one (.reform [0, 1]), .one (.reform [0, 1])]
#guard there twice fun s => (s.member 0).views.length == 2 && (looseKinds s).contains (.skipView 0)
#guard result (traceOf (twice ++ [.one (.skipView 0), .rest])) == "accepted"
-- The order in which a node goes through the others, and the nodes that it is to take down.
#guard there (start ++ [.one (.given 0 (.table [1, 0]))]) fun s => (s.member 0).ctl.ids == [1, 0]
def lost (is : List Item) (p : Phase) : Bool :=
  there (start ++ is) fun s => (s.member 0).ctl.phase 1 == p
#guard lost [.one (.crash 1), .one (.deliver 0)] .none
#guard lost [.one (.given 0 (.downs [1])), .one (.crash 1), .one (.deliver 0)] .confirmed
#guard lost [.one (.given 0 (.downs [1])), .one (.crash 1), .one (.deliver 0),
  .one (.given 0 (.fenced 1))] .none
#guard lost [.one (.given 0 (.downs [1])), .one (.crash 1), .rest] .none
-- An exploration has none of this.
#guard (initial { nodes := 2, cold := true }).all fun s => !s.loose && (kinds s).all fun
  | .join _ | .resume _ | .wake _ | .edited _ | .given .. | .reform _ | .skipView _ => false
  | _ => true

/-! ## What the environment gives, and a synchronization that fails -/

/-- A script that goes on after `script`, without the end of a transition, until the state satisfies `p`. -/
def untilState (script : List Item) (p : Cluster → Bool) : Option (List Item) :=
  let rec go (s : Cluster) (done : List Item) : Nat → Option (List Item)
    | 0 => none
    | fuel + 1 => if p s then some done.reverse else (left s false).bind fun k =>
        (gen s k).head?.bind fun (_, t) => go t (.one k :: done) fuel
  ((play (initialDown 2) script 2000).bind fun (_, s) => go s [] 300).map (script ++ ·)

-- The order in which node 0 goes through the nodes shows in its offers.
def tabled : Trace := traceOf ([.one (.boot 0 []), .one (.given 0 (.table [1, 0])), .rest,
  .one (.boot 1 [0]), .rest, .one (.edited 0), .rest])
#guard (lines tabled 0 "offer-made").getLast? == some [.num ((lines tabled 0 "join-round").length), .num 0]
#guard result tabled == "accepted"
#guard result (withArgs tabled 0 "table" fun _ => [.nodes [0, 1]]) == "rejected"

/-- The DC starts an election, and so a join, once more. -/
def elected : List Item := start ++ [.one (.edited 0)]

/-- Node 1 leaves while the DC waits for its confirmation, after the DC was given `g`, and `h` as the
group has changed. -/
def leaves (g h : List Given) : Option Trace :=
  (untilState elected fun s => (s.member 0).ctl.state = .finalizeJoin &&
    (s.member 0).ctl.phase 1 == .finalized).map fun is =>
      traceOf (is ++ g.map (.one ∘ .given 0) ++ [.one (.crash 1), .one (.deliver 0)] ++
        h.map (.one ∘ .given 0) ++ [.rest])
def leavesOk (g h : List Given) (f : Trace → Trace) (want : String) : Bool :=
  (leaves g h).any fun t => result t == "accepted" && result (f t) == want
-- A node that the transition is to take down keeps its phase as it leaves, any other loses it.
#guard leavesOk [.downs [1]] [] (withArgs · 0 "downs" fun _ => [.nodes []]) "rejected"
#guard leavesOk [.downs [1]] [] (withArgs · 0 "downs" fun _ => [.nodes [0]]) "rejected"
#guard leavesOk [.downs []] [] (withArgs · 0 "downs" fun _ => [.nodes [1]]) "rejected"
-- The news of a fencing takes the phase of the node that it names: that of the DC itself, if the trace
-- says so, which then does not take its own confirmation.
#guard leavesOk [.downs [1]] [.fenced 1] (withArgs · 0 "fenced" fun _ => [.num 0]) "rejected"
-- (That the news of the fencing is missing is not noticed here: the change of the membership that
-- follows takes the phase in any case.)
#guard leavesOk [.downs [1]] [.fenced 1] (without · 0 "fenced") "accepted"

/-- A script that goes on after `script` until a kind of event can happen that logs something, which it
takes, and then the rest. No transition ends before that. -/
def upTo (script : List Item) (p : Kind → Bool) : Option (List Item) :=
  let rec go (s : Cluster) (done : List Item) : Nat → Option (List Item)
    | 0 => none
    | fuel + 1 => match (looseKinds s).find? fun k => p k &&
        (gen s k).any (!·.1.notes.isEmpty) with
      | some k => some (done.reverse ++ [.one k, .rest])
      | none => (left s false).bind fun k =>
          (gen s k).head?.bind fun (_, t) => go t (.one k :: done) fuel
  ((play (initialDown 2) script 2000).bind fun (_, s) => (go s [] 300)).map (script ++ ·)

/-- The synchronization that the DC asked its own node for ends otherwise than well. -/
def syncEnds (e : SyncEnd) : Option Trace := (upTo elected (· == .sync 0 0 (some e))).map traceOf
/-- With another end of the synchronization in the trace. -/
def syncSays (w : String) (t : Trace) : Trace := withArgs t 0 "sync-failed" fun as => as.dropLast ++ [.word w]
#guard [SyncEnd.old, .failed].all fun e => (syncEnds e).any fun t =>
  (lines t 0 "sync-failed").length == 1 && result t == "accepted"
-- After a failure, not after a copy that was too old, the DC rejects the node in the next join.
#guard (syncEnds .failed).any fun t => !(lines t 0 "request-rejected").isEmpty
#guard (syncEnds .failed).any fun t => result (syncSays "old" t) == "rejected"
#guard (syncEnds .old).any fun t => result (syncSays "failed" t) == "rejected"
#guard (syncEnds .old).any fun t => result (without t 0 "sync-failed") == "rejected"

/-! ## The search and the command line -/

-- The guide names every kind of event that the monitor allows (`Proofs.Controld.guide_complete`), and
-- the kinds of events are those of the model.
#guard [tr, faulty [.kill 0], voteAgain 2000000 9000000].all fun t =>
  match search (validator t) t.start.1 t.start.2 100000 with
  | .accepted w _ => ((validator t).guideGapsAlong 1 0 t.start.1 t.start.2 w).isEmpty
  | _ => false

/-- The DC has the scheduler run again; and node 1 joins again while the transition runs, so that the
state machine of the DC stops and waits for something to wake it. -/
def again : List Item := start ++ [.one (.recalculate 0)]
def woken : Option (List Item) :=
  (upTo again (· matches .graphStarts _)).bind fun is =>
    upTo (is.dropLast ++ [.one (.kill 1)]) (· matches .wake 0)
/-- `checkGuide` on a trace. -/
def guideOf (tr : Trace) : GuideCheck Cluster Kind Config :=
  checkGuide (validator tr) (·.ctorIdx) tr.start.1 tr.start.2 100000
def guideTraces : List Trace :=
  [tr, faulty [.kill 0], faulty [.crash 0] [.boot 0 [1]], faulty [.partition [0, 1] [1]] [.merge [0] [1]],
    traceOf (twice ++ [.one (.skipView 0), .rest]), voteAgain 2000000 9000000] ++
  traceOf (again ++ [.rest]) :: woken.toList.map traceOf
def guides : List (GuideCheck Cluster Kind Config) :=
  (guideTraces.map fun t => Task.spawn fun _ => guideOf t).map (·.get)
#guard woken.isSome && (lines (traceOf (again ++ [.rest])) 0 "te-runs").length > (lines tr 0 "te-runs").length
#guard guides.all fun g => g.complete && g.gaps.isEmpty
-- Each kind of a loose run is allowed somewhere in them (`tick`, `change` and those of a resource are of
-- explorations only).
#guard PcmkVerif.Cli.ControldTrace.everyKind.all fun k =>
  (k matches .tick _ | .change _ | .operationEnds _ | .metadata .. | .restartScheduler _ | .looseEnds .. |
    .erase _ | .standby .. | .remove _ | .purge _ | .fenceAsk .. | .fenceOff .. | .fenceReport .. | .fenceLate _ |
    .fenceAnswer _ | .fenceTell ..) ||
  guides.any (·.allowed.any (·.ctorIdx == k.ctorIdx))
-- What the environment gives is read as it is written.
#guard [Given.cpu 7, .version ⟨1, 2, 3⟩, .table [1, 0], .downs [2], .fenced 1].all fun g =>
  g.note.givens == [g]
#guard (⟨"version", [1, 2, 3, 1, 2, 4].map .num⟩ : Note).givens == [.version ⟨1, 2, 3⟩, .version ⟨1, 2, 4⟩]
-- The command line takes one version or several, and no part of one.
def taken (n : Nat) : Bool := (PcmkVerif.Cli.ControldTrace.checkObs 2 false
  { t := 0, obs := ⟨"version", List.replicate n (.num 1)⟩ }).toBool
#guard taken 3 && taken 6 && ![0, 1, 2, 4, 5, 7].any taken
-- The command line takes every line that these runs log.
#guard guideTraces.all fun t => t.seqs.zipIdx.all fun (s, i) => s.all fun o =>
  (PcmkVerif.Cli.ControldTrace.checkObs t.nodes (i == t.nodes) o).toBool
