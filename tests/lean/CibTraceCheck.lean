-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of trace validation of the CIB managers (PcmkVerif.Model.Validate with the monitor of
-- PcmkVerif.Model.Cib.Trace) on a trace made from a run of the model and on altered copies,
-- run by tests/scripts/test_cib_trace_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Cib
import PcmkVerif.Cli.CibTrace

open PcmkVerif.Model.Cib PcmkVerif.Model.Validate

def s0 : Key := ⟨true, 0, false⟩
def s1 : Key := ⟨true, 1, false⟩
def c0 : Key := ⟨false, 0, false⟩

/-- The requests of the traces: a daemon's request, a transaction whose second request changes
nothing, and a change of the configuration. -/
def reqs : List Request :=
  [.patch [(s0, some 1)], .transaction [[(s1, some 2)], [(s0, some 1)]], .patch [(c0, some 3)]]

def base : Trace := { nodes := 2, requests := reqs, pings := 0, seqs := [[], [], []] }

/-- Take the kinds of `ks` in turn, each its first transition, collecting the observations of
each step with its number (none once a kind is not enabled). -/
def run (b : Bounds) (s : State) : List Kind → Nat → Option (List (Nat × Nat × Obs Request))
  | [], _ => some []
  | k :: ks, i =>
    if (kinds b s).contains k then
      match (gen s k).head? with
      | some (e, t) =>
        (fun rest => ((project 2 s e t).map fun (j, o) => (i, j, o)) ++ rest) <$> run b t ks (i + 1)
      | none => none
    else none

/-- Two nodes start one after the other; the first is elected, both join, and the daemons
make the three requests, the last two from the first node. -/
def script : List Kind :=
  [.boot 0 [] true, .elect 0, .answer 0 0, .offer 0 0, .finalize 0, .order 0, .deliver 0,
   .boot 1 [0] true, .deliver 0, .answer 0 0, .offer 0 0, .answer 1 0, .offer 0 1, .finalize 0, .order 0, .deliver 0,
   .deliver 1, .daemon 1 0, .order 1, .deliver 0, .deliver 1, .daemon 0 1, .order 0,
   .deliver 1, .deliver 0, .daemon 0 2, .order 0, .deliver 0, .deliver 1]

/-- The trace's form of an observation: the request's number. -/
def conv : Obs Request → Obs Nat
  | .applied s r v => .applied s ((reqs.findIdx? (· == r)).getD 99) v
  | .failed s r v => .failed s ((reqs.findIdx? (· == r)).getD 99) v
  | .forwarded i => .forwarded i
  | .replaced s o n => .replaced s o n
  | .notApplied s n o => .notApplied s n o
  | .setDc d => .setDc d
  | .answered d => .answered d
  | .offered d m => .offered d m
  | .finalized d h => .finalized d h
  | .wrote v => .wrote v
  | .demoted => .demoted
  | .syncFailed h => .syncFailed h
  | .digested s v => .digested s v
  | .differs s o v => .differs s o v
  | .partition g => .partition g
  | .merge p => .merge p
  | .crash n => .crash n
  | .boot n => .boot n

/-- The trace of observations, each step 10 ms after the one before. -/
def traceOf (items : List (Nat × Nat × Obs Request)) : Trace :=
  { base with seqs := (List.range 3).map fun j =>
      (items.filter (·.2.1 == j)).map fun (i, _, o) => { t := 10 * i, obs := conv o } }

def items : List (Nat × Nat × Obs Request) := (run base.bounds (initialDown base.bounds) script 0).getD []
def tr : Trace := traceOf items

def result (tr : Trace) : String :=
  match search (validator tr) tr.start.1 tr.start.2 100000 with
  | .accepted w _ => if checkWitness (validator tr) tr.start.1 tr.start.2 w then "accepted"
      else "replay-refused"
  | .rejected .. => "rejected"
  | .inconclusive .. => "inconclusive"

-- The run is a run of the model, and its observations are what the nodes log: the first node
-- takes over as DC and takes its own copy, the second takes the DC's copy at the join, each
-- forwards its requests, and both apply them in the same order and reach the same versions
-- (the transaction counts its first request and the commit; the change of the configuration
-- counts `epoch`).
#guard (run base.bounds (initialDown base.bounds) script 0).isSome
#guard (tr.seqs.getD 2 []).map (·.obs) == [.boot 0, .boot 1]
#guard ((tr.seqs.getD 0 []).map (·.obs)).filter (fun | .applied .. => true | _ => false) ==
  [.applied 1 0 ⟨0, 0, 1⟩, .applied 0 1 ⟨0, 0, 3⟩, .applied 0 2 ⟨0, 1, 0⟩]
#guard ((tr.seqs.getD 1 []).map (·.obs)).filter (fun | .applied .. => true | _ => false) ==
  [.applied 1 0 ⟨0, 0, 1⟩, .applied 0 1 ⟨0, 0, 3⟩, .applied 0 2 ⟨0, 1, 0⟩]
#guard result tr == "accepted"
-- The DC logs each offer it accepts and each finalization, with the node it syncs from: its
-- own CIB at both joins (its offer is the first, then ties the second node's).
#guard ((tr.seqs.getD 0 []).map (·.obs)).filter (fun
    | .offered .. | .finalized .. => true | _ => false) ==
  [.offered 0 0, .finalized 0 0, .offered 0 0, .offered 0 1, .finalized 0 0]
#guard ((tr.seqs.getD 1 []).map (·.obs)).all (fun
    | .offered .. | .finalized .. => false | _ => true)

/-- The trace with sequence `j` changed by `f`. -/
def alter (tr : Trace) (j : Nat) (f : List Timed → List Timed) : Trace :=
  { tr with seqs := tr.seqs.modify j f }

/-- Change the version of the observation at `i` of a sequence, if it is `applied`. -/
def bump (i : Nat) (seq : List Timed) : List Timed :=
  seq.modify i fun o => match o.obs with
    | .applied s r v => { o with obs := .applied s r { v with numUpdates := v.numUpdates + 1 } }
    | _ => o

/-- The index of the first `applied` of a sequence. -/
def firstApplied (seq : List Timed) : Nat :=
  (seq.findIdx? fun o => match o.obs with | .applied .. => true | _ => false).getD 0

-- A version the model does not reach, requests applied in another order on one node, a
-- request the trace lists otherwise, a missing DC, a node that did not start, and a merge the
-- membership cannot make: each is rejected.
#guard result (alter tr 1 fun s => bump (firstApplied s) s) == "rejected"
#guard result (alter tr 1 fun s =>
  let i := firstApplied s
  match s[i]?, s[i + 1]? with
  | some a, some b => (s.set i { b with t := a.t }).set (i + 1) { a with t := b.t }
  | _, _ => s) == "rejected"
#guard result { tr with requests := [.patch [(s0, some 2)], reqs.getD 1 (.patch []),
  reqs.getD 2 (.patch [])] } == "rejected"
#guard result (alter tr 0 fun s => s.filter fun o => o.obs != .setDc 0) == "rejected"
-- An offer of the second node that the DC did not log is no
-- error in this trace, where that node has just started: its controller may start after the DC
-- finalizes (`Kind.boot` with `none`). It is one once a DC has accepted an offer of that node, as
-- before the merge of `tr₁₁` below. One of the DC's in its place needs a second answer of the DC.
#guard result (alter tr 0 fun s => s.filter fun o => o.obs != .offered 0 1) == "accepted"
#guard result (alter tr 0 fun s => s.map fun o =>
  if o.obs == .offered 0 1 then { o with obs := .offered 0 0 } else o) == "rejected"
-- A second finalization that syncs from the second node, whose offer only ties the DC's, is
-- rejected.
#guard result (alter tr 0 fun s =>
  let i := s.length - 1 - ((s.reverse.findIdx? fun o => o.obs == .finalized 0 0).getD 0)
  s.modify i fun o => { o with obs := .finalized 0 1 }) == "rejected"
#guard result (alter tr 2 fun s => s.take 1) == "rejected"
#guard result (alter tr 2 fun s => s ++ [{ t := 1000, obs := .merge [0, 1] }]) == "rejected"

/-! ## The contents of the CIBs -/

/-- The trace with the changes that each node makes to its CIB in the script, as the model has them. -/
def withChanges (tr : Trace) (f : List (Key × Option Val) → List (Key × Option Val)) : Trace :=
  { tr with seqs := tr.seqs.map (·.map fun o => match o.obs with
    | .applied _ 0 _ => { o with changes := some (f [(s0, some 1)]) }
    | .applied _ 1 _ => { o with changes := some (f [(s1, some 2)]) }
    | .applied _ 2 _ => { o with changes := some (f [(c0, some 3)]) }
    | .replaced .. => { o with changes := some [] }
    | _ => o) }
#guard result (withChanges tr id) == "accepted"
-- A change that the model does not make, one of another value, one that sets a value the CIB has
-- (accepted, as is the removal of what is not there), and one the node did not log: only the
-- contents tell, as the versions are those of the model.
#guard result (withChanges tr (· ++ [(⟨false, 7, false⟩, some 1)])) == "rejected"
#guard result (withChanges tr (·.map fun (k, _) => (k, some 9))) == "rejected"
#guard result (withChanges tr (· ++ [(s0, some 1), (⟨false, 7, false⟩, none)])) == "accepted"
#guard result (withChanges tr fun _ => []) == "rejected"
-- So for a copy: the second node's first copy brings nothing.
#guard result (alter tr 1 fun s => s.map fun o => match o.obs with
  | .replaced .. => { o with changes := some [(s1, some 1)] }
  | _ => o) == "rejected"

-- The times order the steps across nodes: a node cannot apply a request at a time before the
-- request was forwarded.
#guard result (alter tr 1 fun s => s.map fun o => match o.obs with
  | .applied 1 0 _ => { o with t := 0 } | _ => o) == "rejected"

/-! ## A DC that starts an election again -/

-- After the script, the DC starts an election again and the second node wins: the trace is
-- accepted with a re-election from its bounds (one for each node taking over), and rejected
-- without one: no other transition makes a DC give way to another node of its part.
def script₂ : List Kind := script ++ [.reelect 0, .elect 1]
def b₂ : Bounds := { base.bounds with reelections := 1 }
def tr₂ : Trace := traceOf ((run b₂ (initialDown b₂) script₂ 0).getD [])
#guard (run b₂ (initialDown b₂) script₂ 0).isSome
#guard tr₂.bounds.reelections == 2
#guard result tr₂ == "accepted"
def b₀ : Bounds := { tr₂.bounds with reelections := 0 }
#guard (match search (validatorWith b₀ tr₂) (initialDown b₀) tr₂.start.2 100000 with
  | .rejected .. => true
  | _ => false)

/-! ## A CIB manager that is no longer the primary -/

-- The first node's CIB manager stops being the primary when its controller has lost the election,
-- before or after the second node takes over; both are accepted, and so is a trace that ends
-- without it. It is rejected on a node that never was the primary, before the first node was one,
-- and twice. Explorations have only the later step.
def stepsDown (early : Bool) : Trace :=
  let script := script ++ .reelect 0 :: if early then [.demote 0, .elect 1] else [.elect 1, .demote 0]
  let b : Bounds := { b₂ with earlyDemotes := true }
  traceOf ((run b (initialDown b) script 0).getD [])
#guard ([true, false].map fun early => ((stepsDown early).seqs.getD 0 []).countP (·.obs == .demoted)) == [1, 1]
#guard result (stepsDown true) == "accepted" && result (stepsDown false) == "accepted"
#guard result (alter (stepsDown true) 0 fun s => s.filter (·.obs != .demoted)) == "accepted"
#guard result (alter (stepsDown true) 0 fun s => s ++ [{ t := 1000, obs := .demoted }]) == "rejected"
#guard result (alter tr 1 fun s => s ++ [{ t := 1000, obs := .demoted }]) == "rejected"
#guard result (alter tr 0 fun s => { t := 0, obs := .demoted } :: s) == "rejected"
#guard !(kinds { nodes := 2 } { initial { nodes := 2 } with unjoined := [0, 1] }).contains (.demote 0)

/-! ## A sync that fails -/

-- The second node, ahead by a request, joins the first, a DC that carries on and asks for its CIB;
-- a request of the first node goes before the copy, and brings the DC's CIB beyond it. The DC
-- refuses the copy and starts over. The trace is rejected with another node, and with a failure
-- where no copy was refused. Without the failure it is accepted only as the DC may have started an
-- election again before the copy came.
def scriptFailed : List Kind :=
  [.boot 0 [] true, .elect 0, .answer 0 0, .offer 0 0, .finalize 0, .order 0, .deliver 0,
   .boot 1 [] true, .daemon 1 0, .order 1, .deliver 1, .merge [0] [1] (some false),
   .answer 1 0, .offer 0 1, .finalize 0, .order 0, .deliver 1, .deliver 1, .daemon 0 1, .order 0,
   .order 1, .deliver 0, .deliver 0, .deliver 0, .deliver 0]
def bFailed : Bounds := { base.bounds with reelections := 2 }
def trFailed : Trace := traceOf ((run bFailed (initialDown bFailed) scriptFailed 0).getD [])
#guard (run bFailed (initialDown bFailed) scriptFailed 0).isSome
#guard ((trFailed.seqs.getD 0 []).map (·.obs)).drop 7 ==
  [.forwarded 1, .applied 0 1 ⟨0, 0, 3⟩, .notApplied 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩, .syncFailed 1]
#guard result trFailed == "accepted"
def trNotFailed : Trace := alter trFailed 0 fun s => s.filter (·.obs != .syncFailed 1)
def bNotFailed : Bounds := { trNotFailed.bounds with reelections := 0 }
#guard result trNotFailed == "accepted"
#guard (match search (validatorWith bNotFailed trNotFailed) (initialDown bNotFailed)
    trNotFailed.start.2 100000 with
  | .rejected .. => true
  | _ => false)
#guard result (alter trFailed 0 fun s => s.map fun o =>
  if o.obs == .syncFailed 1 then { o with obs := .syncFailed 0 } else o) == "rejected"
#guard result (alter tr 0 fun s => s ++ [{ t := 1000, obs := .syncFailed 1 }]) == "rejected"

-- A limit of the model: the DC asks the second node twice before the first copy comes, takes that and
-- refuses the second, and Pacemaker logs the failure. The model has forgotten the second by then.
def scriptTwo : List Kind :=
  scriptFailed.take 15 ++ [.reoffer 0 1, .answer 1 0, .answer 0 0, .offer 0 1, .offer 0 0,
   .finalize 0, .order 0, .order 0, .deliver 1, .deliver 1, .deliver 1, .order 1, .deliver 0,
   .deliver 0, .deliver 0, .deliver 0, .daemon 0 1, .order 0, .order 1, .deliver 0, .deliver 0]
def bTwo : Bounds := { base.bounds with reelections := 2, reoffers := 5 }
def trTwo : Trace := traceOf ((run bTwo (initialDown bTwo) scriptTwo 0).getD [])
#guard ((trTwo.seqs.getD 0 []).getLast?.map (·.obs)) == some (.notApplied 1 ⟨0, 0, 1⟩ ⟨0, 0, 3⟩)
#guard result trTwo == "accepted"
#guard result (alter trTwo 0 fun s => s ++ [{ t := 1000, obs := .syncFailed 1 }]) == "rejected"

/-! ## A DC that offers a join again -/

-- After the script, the second node asks to join again: the DC offers the join to it and to
-- itself, accepts both offers and finalizes once more, with its own CIB. The trace is accepted
-- with the offers made again from its bounds (one for each acceptance of an offer),
-- and rejected without one: no other transition makes the DC accept offers again after it
-- finalized, with no node starting.
def script₃ : List Kind :=
  script ++ [.reoffer 0 1, .answer 1 0, .offer 0 1, .answer 0 0, .offer 0 0, .finalize 0, .order 0, .deliver 0, .deliver 1]
def b₃ : Bounds := { base.bounds with reoffers := 1 }
def tr₃ : Trace := traceOf ((run b₃ (initialDown b₃) script₃ 0).getD [])
#guard (run b₃ (initialDown b₃) script₃ 0).isSome
#guard ((tr₃.seqs.getD 0 []).map (·.obs)).filter (fun
    | .offered .. | .finalized .. => true | _ => false) ==
  [.offered 0 0, .finalized 0 0, .offered 0 0, .offered 0 1, .finalized 0 0, .offered 0 1,
   .offered 0 0, .finalized 0 0]
#guard tr₃.bounds.reoffers == 5
#guard result tr₃ == "accepted"
def b₃₀ : Bounds := { tr₃.bounds with reoffers := 0 }
#guard (match search (validatorWith b₃₀ tr₃) (initialDown b₃₀) tr₃.start.2 100000 with
  | .rejected .. => true
  | _ => false)

/-! ## A DC whose CIB manager copies its own CIB late -/

/-- As `run`, with the index of the transition of each kind. -/
def runAt (b : Bounds) : State → List (Kind × Nat) → Nat → Option (List (Nat × Nat × Obs Request))
  | _, [], _ => some []
  | s, (k, x) :: ks, i =>
    if (kinds b s).contains k then
      match (gen s k)[x]? with
      | some (e, t) =>
        (fun rest => ((project 2 s e t).map fun (j, o) => (i, j, o)) ++ rest) <$>
          runAt b t ks (i + 1)
      | none => none
    else none

-- The first node, DC of itself, finalizes with its own CIB, and its CIB manager processes a
-- request before it takes the copy (`syncLate`): the copy has the version after the request, and
-- replaces it. The trace is accepted with the late copies from its bounds (one for each
-- finalization) and rejected without them: a copy taken when the DC finalizes is older, and
-- would be refused.
def script₄ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.elect 0, 0), (.answer 0 0, 0), (.offer 0 0, 0), (.finalize 0, 1), (.daemon 0 1, 0),
   (.order 0, 0), (.deliver 0, 0), (.syncLate 0, 0), (.order 0, 0), (.deliver 0, 0)]
def b₄ : Bounds := { base.bounds with lateSyncs := 1 }
def tr₄ : Trace := traceOf ((runAt b₄ (initialDown b₄) script₄ 0).getD [])
#guard ((tr₄.seqs.getD 0 []).map (·.obs)) ==
  [.setDc 0, .answered 0, .offered 0 0, .finalized 0 0, .forwarded 1, .applied 0 1 ⟨0, 0, 3⟩,
   .replaced 0 ⟨0, 0, 3⟩ ⟨0, 0, 3⟩]
#guard tr₄.bounds.lateSyncs == 1
#guard result tr₄ == "accepted"
def b₄₀ : Bounds := { tr₄.bounds with lateSyncs := 0 }
#guard (match search (validatorWith b₄₀ tr₄) (initialDown b₄₀) tr₄.start.2 100000 with
  | .rejected .. => true
  | _ => false)

-- So it is when the DC asks the second node, one request ahead, for its CIB: its CIB manager
-- forwards a request of its node before the request to sync, so the copy has the version after
-- that request.
def scriptLate : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0), (.elect 0, 0), (.daemon 0 0, 0),
   (.order 0, 0), (.deliver 1, 0), (.answer 1 0, 0), (.offer 0 1, 0), (.answer 0 0, 0), (.offer 0 0, 0), (.finalize 0, 1),
   (.daemon 0 1, 0), (.syncLate 0, 0), (.order 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 0, 0), (.deliver 1, 0), (.deliver 0, 0), (.deliver 1, 0), (.order 1, 0),
   (.deliver 0, 0), (.deliver 1, 0)]
def trLate : Trace := traceOf ((runAt b₄ (initialDown b₄) scriptLate 0).getD [])
#guard (runAt b₄ (initialDown b₄) scriptLate 0).isSome &&
  (trLate.seqs.getD 1 []).any (·.obs == .replaced 1 ⟨0, 0, 3⟩ ⟨0, 0, 3⟩)
#guard result trLate == "accepted"
def bLate₀ : Bounds := { trLate.bounds with lateSyncs := 0 }
#guard (match search (validatorWith bLate₀ trLate) (initialDown bLate₀) trLate.start.2 100000 with
  | .rejected .. => true
  | _ => false)
-- The request to sync is due once the request before it has been made; and the starts of the
-- nodes fit, while the other node has still to start, and when it has, only in its part.
def afterLate (n : Nat) : State × Config :=
  (scriptLate.take n).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator trLate).step c s e t).map (t, ·)).getD (s, c))
    trLate.start
#guard !(afterLate 12).2.syncDue trLate (afterLate 12).1 0 1
#guard (afterLate 13).2.syncDue trLate (afterLate 13).1 0 1
#guard !(afterLate 0).2.bootMisfit trLate (afterLate 0).1 0 []
#guard !(afterLate 1).2.bootMisfit trLate (afterLate 1).1 1 [0]
#guard (afterLate 1).2.bootMisfit trLate (afterLate 1).1 1 []
-- A start alone does not fit when the node's first message is a request of its own that a running
-- node processes too.
def trOwn : Trace := traceOf ((runAt b₄ (initialDown b₄)
  [(.boot 1 [] true, 0), (.boot 0 [1] true, 0), (.daemon 0 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 1, 0), (.deliver 1, 0)] 0).getD [])
def afterOwn : State :=
  (((gen trOwn.start.1 (.boot 1 [] true)).head?).map (·.2)).getD trOwn.start.1
#guard trOwn.seqs.all (!·.isEmpty) && trOwn.start.2.bootMisfit trOwn afterOwn 0 [] &&
  !trOwn.start.2.bootMisfit trOwn afterOwn 0 [1]
-- It fits when the driver merges the two next, before the node processes that request.
def mergesNext (t : Nat) (part : List NodeId) : Bool :=
  let tr := alter trOwn 2 fun _ => [{ t := 0, obs := .boot 0 }, { t, obs := .merge part }]
  trOwn.start.2.bootMisfit tr afterOwn 0 []
#guard !mergesNext 0 [0, 1] && mergesNext 9999 [0, 1] && mergesNext 0 [1, 2] && mergesNext 0 [0, 2]

-- A trace that goes on for more than `copyGrace` after the finalization without the copy is
-- rejected, though the model could leave the copy untaken (`Trace.copiesCame`), and so is one
-- that lacks the copy of one of two finalizations; it is accepted when it ends sooner,
-- or when the node crashes.
def slow (tr : Trace) (factor : Nat := 1000) : Trace :=
  { tr with seqs := tr.seqs.map (·.map fun o => { o with t := factor * o.t }) }
def noCopy (tr : Trace) : Trace :=
  alter tr 0 fun s => s.filter fun o => !(o.obs matches .replaced ..)
#guard result (slow tr₄) == "accepted"
#guard result (noCopy (slow tr₄)) == "rejected"
#guard result (noCopy tr₄) == "accepted"
#guard result (slow (alter tr 0 fun s => s.eraseP fun o => o.obs matches .replaced ..)) == "rejected"
def tr₅ : Trace := alter (noCopy (slow tr₄)) 2 fun s => s ++ [{ t := 200000, obs := .crash 0 }]
#guard tr₄.copiesCame (initialDown b₄)
#guard result tr₅ == "accepted"

-- A crash loses a copy that has not been taken.
def lateB : Bounds := { b₄ with crashReboot := 1 }
def lateS : State := (script₄.take 5).foldl
  (fun s (k, x) => ((gen s k)[x]?.map (·.2)).getD s) (initialDown lateB)
#guard (lateS.node 0).lateSyncs == [0]
#guard ((gen lateS (.crash 0)).map fun (_, t) => (t.node 0).lateSyncs) == [[]]

-- The copy of a node that another DC asked for is on its way when the trace ends: what counts is
-- that DC's finalization, 5 s before the end, not the node's own as DC, 16 s before.
def script₆ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0), (.elect 1, 0), (.answer 1 1, 0), (.offer 1 1, 0),
   (.answer 0 1, 0), (.offer 1 0, 0), (.finalize 1, 0), (.order 1, 0), (.deliver 0, 0), (.deliver 1, 0),
   (.daemon 1 0, 0), (.order 1, 0), (.deliver 1, 0), (.reelect 1, 0), (.elect 0, 0),
   (.answer 1 0, 0), (.offer 0 1, 0), (.answer 0 0, 0), (.offer 0 0, 0), (.finalize 0, 0), (.daemon 0 1, 0), (.order 0, 0),
   (.order 0, 0), (.deliver 1, 0), (.deliver 1, 0)]
def b₆ : Bounds := { base.bounds with reelections := 1 }
def tr₆ : Trace := traceOf ((runAt b₆ (initialDown b₆) script₆ 0).getD [])
#guard (runAt b₆ (initialDown b₆) script₆ 0).isSome
#guard ((tr₆.seqs.getD 0 []).any (·.obs == .finalized 0 1)) &&
  ((tr₆.seqs.getD 1 []).any (·.obs == .finalized 1 1))
#guard result (slow tr₆ 100) == "accepted"
#guard result (slow tr₆) == "rejected"

-- The node asked never processes the request, and shows nothing more, while the DC goes on.
def script₇ : List (Kind × Nat) :=
  script₆.take 25 ++ [(.deliver 0, 0), (.deliver 0, 0), (.deliver 0, 0), (.daemon 0 2, 0),
    (.order 0, 0), (.deliver 0, 0)]
def tr₇ : Trace := traceOf ((runAt b₆ (initialDown b₆) script₇ 0).getD [])
#guard (runAt b₆ (initialDown b₆) script₇ 0).isSome
#guard result (slow tr₇ 100) == "accepted"
#guard result (slow tr₇) == "rejected"

/-! ## A split that the trace shows comes too early -/

-- The first node's request reaches both nodes, and then the membership splits; the split's span
-- begins before the request. The search puts the split off until the request is ordered.
def script₈ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0), (.elect 0, 0), (.daemon 0 1, 0),
   (.order 0, 0), (.deliver 0, 0), (.deliver 1, 0), (.partition [0, 1] [1], 0)]
def b₈ : Bounds := { base.bounds with partition := 1 }
def tr₈ : Trace := alter (traceOf ((runAt b₈ (initialDown b₈) script₈ 0).getD [])) 2 fun s =>
  s.map fun o => match o.obs with
    | .partition _ => { o with t := 35, span := 60 }
    | _ => o
#guard (tr₈.seqs.getD 2 []).length == 3
/-- The state and the configuration after the first `n` steps of the script. -/
def after₈ (n : Nat) : State × Config :=
  (script₈.take n).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator tr₈).step c s e t).map (t, ·)).getD (s, c))
    tr₈.start
#guard (after₈ 5).2.splitEarly tr₈ (after₈ 5).1 [0, 1] [1]
#guard !(after₈ 6).2.splitEarly tr₈ (after₈ 6).1 [0, 1] [1]
#guard result tr₈ == "accepted"

/-! ## Writes to disk and nodes that start again -/

-- Both nodes apply a change of the configuration (0.1.0) and the first one writes it to disk;
-- it applies another change (0.2.0), which it does not write, crashes and starts again from
-- 0.1.0, and the change after that brings it to 0.2.0 where the second node reaches 0.3.0.
def reqs₉ : List Request :=
  [.patch [(c0, some 1)], .patch [(c0, some 2)], .patch [(c0, some 3)]]
def base₉ : Trace := { base with requests := reqs₉ }
def start₉ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0),
   (.daemon 1 0, 0), (.order 1, 0), (.deliver 0, 0), (.deliver 1, 0)]
def lost₉ : List (Kind × Nat) :=
  [(.daemon 1 1, 0), (.order 1, 0), (.deliver 0, 0), (.deliver 1, 0), (.crash 0, 0),
   (.deliver 1, 0), (.boot 0 [1] true, 0), (.deliver 1, 0), (.daemon 1 2, 0), (.order 1, 0),
   (.deliver 0, 0), (.deliver 1, 0)]
def b₉ : Bounds := { base₉.bounds with crashReboot := 1 }
def conv₉ : Obs Request → Obs Nat
  | .applied s r v => .applied s ((reqs₉.findIdx? (· == r)).getD 99) v
  | o => conv o
def trace₉ (script : List (Kind × Nat)) : Trace :=
  let items := (runAt b₉ (initialDown b₉) script 0).getD []
  { base₉ with seqs := (List.range 3).map fun j =>
      (items.filter (·.2.1 == j)).map fun (i, _, o) => { t := 10 * i, obs := conv₉ o } }
def tr₉ : Trace := trace₉ (start₉ ++ [(.write 0, 0)] ++ lost₉)
#guard (runAt b₉ (initialDown b₉) (start₉ ++ [(.write 0, 0)] ++ lost₉) 0).isSome
#guard (tr₉.seqs.getD 0 []).map (·.obs) ==
  [.applied 1 0 ⟨0, 1, 0⟩, .wrote ⟨0, 1, 0⟩, .applied 1 1 ⟨0, 2, 0⟩, .applied 1 2 ⟨0, 2, 0⟩]
#guard result tr₉ == "accepted"
-- The search puts off a start that comes too early (the second change is still to be ordered,
-- and the node does not show it) or in the wrong part (a node alone shows no message of
-- another), but not the one the trace shows.
def after₉ (n : Nat) : State × Config :=
  let script : List (Kind × Nat) := start₉ ++ [(.write 0, 0)] ++ lost₉
  (script.take n).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator tr₉).step c s e t).map (t, ·)).getD (s, c))
    tr₉.start
#guard (after₉ 14).2.bootMisfit tr₉ (after₉ 14).1 0 [1] == false
#guard (after₉ 14).2.bootMisfit tr₉ (after₉ 14).1 0 []
#guard { (after₉ 14).2 with pos := (after₉ 14).2.pos.modify 1 (· - 1) }.bootMisfit tr₉
  (after₉ 14).1 0 [1]
#guard Obs.sameMessage (.applied 1 2 ⟨0, 1, 0⟩) (.applied 1 2 ⟨0, 3, 0⟩) &&
  !Obs.sameMessage (.applied 1 2 ⟨0, 1, 0⟩) (.applied 1 1 ⟨0, 1, 0⟩) &&
  Obs.sameMessage (.replaced 1 ⟨0, 1, 0⟩ ⟨0, 3, 0⟩) (.notApplied 1 ⟨0, 3, 0⟩ ⟨0, 4, 0⟩) &&
  !Obs.sameMessage (.applied 1 2 ⟨0, 1, 0⟩) (.setDc 1) &&
  Obs.sameMessage (.applied 1 2 ⟨0, 1, 0⟩) (.failed 1 2 ⟨0, 3, 0⟩) &&
  !Obs.sameMessage (.failed 1 2 ⟨0, 1, 0⟩) (.failed 0 2 ⟨0, 1, 0⟩)
-- A write that the trace does not show, one with a version the node did not hold, one shown
-- before the change it writes, and one shown again though the disk holds that version already:
-- each is rejected. So is the trace that shows the second change written as well: the
-- node would start from 0.2.0.
#guard result (alter tr₉ 0 fun s => s.eraseIdx 1) == "rejected"
#guard result (alter tr₉ 0 fun s => s.modify 1 fun o => { o with obs := .wrote ⟨0, 2, 0⟩ }) ==
  "rejected"
#guard result (alter tr₉ 0 fun s => match s with
  | a :: w :: rest => { w with t := a.t } :: a :: rest
  | s => s) == "rejected"
#guard result (alter tr₉ 0 fun s => s.insertIdx 2 (s.getD 1 { t := 0, obs := .setDc 0 })) ==
  "rejected"
#guard result (alter tr₉ 0 fun s =>
  s.insertIdx 3 { t := (s.getD 2 { t := 0, obs := .setDc 0 }).t, obs := .wrote ⟨0, 2, 0⟩ }) ==
  "rejected"
-- A node that crashes before it wrote anything starts from the empty CIB: the same steps
-- without the write are accepted with the versions they reach.
def tr₁₀ : Trace := trace₉ (start₉ ++ lost₉)
#guard (tr₁₀.seqs.getD 0 []).map (·.obs) ==
  [.applied 1 0 ⟨0, 1, 0⟩, .applied 1 1 ⟨0, 2, 0⟩, .applied 1 2 ⟨0, 1, 0⟩]
#guard result tr₁₀ == "accepted"
-- A write of the version that the disk holds makes no observation.
#guard (tr.seqs.flatten.any fun o => o.obs matches .wrote ..) == false
def booted₉ : State := (((gen (initialDown b₉) (.boot 0 [] true)).head?).map (·.2)).getD (initialDown b₉)
#guard (kinds b₉ booted₉).contains (.write 0)
#guard ((gen booted₉ (.write 0)).map (·.1.notes)) == [[]]

/-! ## A node whose controller starts after its CIB manager -/

-- The DC finalizes its join without the node, whose CIB manager gets the copy all the same, and
-- offers it the join later.
def script₁₂ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.elect 0, 0), (.answer 0 0, 0), (.offer 0 0, 0), (.boot 1 [0] none, 0), (.finalize 0, 0),
   (.order 0, 0), (.deliver 0, 0), (.deliver 0, 0), (.deliver 1, 0), (.reoffer 0 1, 0),
   (.answer 0 0, 0), (.offer 0 0, 0), (.answer 1 0, 0), (.offer 0 1, 0), (.finalize 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 1, 0)]
def b₁₂ : Bounds := { base₉.bounds with reoffers := 3 }
def tr₁₂ : Trace :=
  let items := (runAt b₁₂ (initialDown b₁₂) script₁₂ 0).getD []
  { base₉ with seqs := (List.range 3).map fun j =>
      (items.filter (·.2.1 == j)).map fun (i, _, o) => { t := 10 * i, obs := conv₉ o } }
#guard (runAt b₁₂ (initialDown b₁₂) script₁₂ 0).isSome
#guard result tr₁₂ == "accepted"
def after₁₂ : State × Config :=
  (script₁₂.take 4).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator tr₁₂).step c s e t).map (t, ·)).getD (s, c))
    tr₁₂.start
-- The same when the node starts before the DC takes over, as after the DC before it crashed.
def script₁₃ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] none, 0), (.deliver 0, 0), (.elect 0, 0), (.answer 0 0, 0), (.offer 0 0, 0),
   (.finalize 0, 0), (.order 0, 0), (.deliver 0, 0), (.deliver 1, 0), (.reoffer 0 1, 0),
   (.answer 0 0, 0), (.offer 0 0, 0), (.answer 1 0, 0), (.offer 0 1, 0), (.finalize 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 1, 0)]
def tr₁₃ : Trace :=
  let items := (runAt b₁₂ (initialDown b₁₂) script₁₃ 0).getD []
  { base₉ with seqs := (List.range 3).map fun j =>
      (items.filter (·.2.1 == j)).map fun (i, _, o) => { t := 10 * i, obs := conv₉ o } }
#guard (runAt b₁₂ (initialDown b₁₂) script₁₃ 0).isSome
#guard result tr₁₃ == "accepted"
def first₁₃ : State × Config :=
  (((gen tr₁₃.start.1 (.boot 0 [] true))[0]?).bind fun (e, t) =>
    ((validator tr₁₃).step tr₁₃.start.2 tr₁₃.start.1 e t).map (t, ·)).getD tr₁₃.start
#guard first₁₃.1.parts == [[0]] &&
  [none, some true].map (first₁₃.2.bootOfferMisfit tr₁₃ first₁₃.1 1 [0]) == [false, true]
-- It fits the trace that the DC offers it nothing yet, and nothing else does; in the trace of
-- `script₁₁`, where the DC accepts an offer of the node, it is the reverse.
#guard [none, some true, some false].map (after₁₂.2.bootOfferMisfit tr₁₂ after₁₂.1 1 [0]) ==
  [false, true, true]

/-! ## An answer to an offer of a join, older than the CIB at its acceptance -/

-- The DC answers its own offer, a request counts the version on both nodes, and the second node
-- answers: the DC accepts both and asks the second node for its CIB, whose offer is better, though
-- both nodes have the same version by then. The second node may answer before the trace shows the
-- DC taking over. With the DC's answer after the request, or none, the trace is rejected.
def script₁₄ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0), (.elect 0, 0), (.answer 0 0, 0),
   (.daemon 0 1, 0), (.order 0, 0), (.deliver 0, 0), (.deliver 1, 0), (.answer 1 0, 0),
   (.offer 0 0, 0), (.offer 0 1, 0), (.finalize 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 1, 0), (.order 1, 0), (.deliver 0, 0), (.deliver 1, 0)]
def tr₁₄ : Trace := traceOf ((runAt base.bounds (initialDown base.bounds) script₁₄ 0).getD [])
#guard (tr₁₄.seqs.getD 0 []).any (·.obs == .finalized 0 1)
#guard result tr₁₄ == "accepted"
#guard result (alter tr₁₄ 0 fun s => match s with
  | dc :: a :: f :: x :: rest => dc :: { f with t := a.t } :: x :: { a with t := x.t } :: rest
  | s => s) == "rejected"
#guard result (alter tr₁₄ 0 fun s => s.filter (·.obs != .answered 0)) == "rejected"
#guard result (alter tr₁₄ 1 fun s => s.filter (·.obs != .answered 0)) == "rejected"
def script₁₅ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0), (.answer 1 0, 0), (.elect 0, 0),
   (.answer 0 0, 0), (.offer 0 1, 0), (.offer 0 0, 0), (.finalize 0, 0)]
#guard result (traceOf ((runAt base.bounds (initialDown base.bounds) script₁₅ 0).getD [])) ==
  "accepted"
-- A crash loses an answer that no DC has accepted.
def answered : State := ((script₁₅.take 4).foldl
  (fun s (k, x) => ((gen s k)[x]?.map (·.2)).getD s) (initialDown lateB))
#guard (answered.node 1).answers == [(0, ⟨0, 0, 0⟩)]
#guard ((gen answered (.crash 1)).map fun (_, t) => (t.node 1).answers) == [[]]

/-! ## A request that would overtake the copy of its node -/

-- The DC's CIB manager takes the copy late, and then forwards a request: until the copy is on its
-- way, the search puts the request off.
def script₁₆ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.elect 0, 0), (.answer 0 0, 0), (.offer 0 0, 0), (.finalize 0, 1),
   (.syncLate 0, 0), (.daemon 0 1, 0), (.order 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 0, 0)]
def tr₁₆ : Trace := traceOf ((runAt b₄ (initialDown b₄) script₁₆ 0).getD [])
def after₁₆ (n : Nat) : State × Config :=
  (script₁₆.take n).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator tr₁₆).step c s e t).map (t, ·)).getD (s, c))
    tr₁₆.start
/-- The turn of the DC's request after `n` steps of the script. -/
def turn₁₆ (tr : Trace) (n : Nat) : List Nat :=
  let (s, c) := after₁₆ n
  (gen s (.daemon 0 1)).map fun (e, t) => c.turn tr s e t
#guard turn₁₆ tr₁₆ 5 == [0] && turn₁₆ tr₁₆ 6 == [1]
-- Not so for a request processed before the copy (`tr₄`), or when no copy comes.
#guard turn₁₆ tr₄ 5 == [1] && turn₁₆ (noCopy tr₁₆) 5 == [1]
#guard result tr₁₆ == "accepted"

/-! ## A merge after which the DC carries on -/

-- The second node parts from the DC, misses a change, and comes back: the DC offers the join to
-- it and to itself again, without an election, and has its own CIB copied to it.
def script₁₁ : List (Kind × Nat) :=
  [(.boot 0 [] true, 0), (.boot 1 [0] true, 0), (.deliver 0, 0), (.elect 0, 0), (.answer 0 0, 0), (.offer 0 0, 0),
   (.answer 1 0, 0), (.offer 0 1, 0), (.finalize 0, 0), (.order 0, 0), (.deliver 0, 0), (.deliver 1, 0),
   (.partition [0, 1] [1], 0), (.daemon 0 0, 0), (.order 0, 0), (.deliver 0, 0),
   (.deliver 0, 0), (.merge [0] [1] (some true), 0), (.answer 0 0, 0), (.offer 0 0, 0), (.answer 1 0, 0), (.offer 0 1, 0),
   (.finalize 0, 0), (.order 0, 0), (.deliver 0, 0), (.deliver 0, 0), (.deliver 1, 0),
   (.deliver 1, 0), (.deliver 1, 0)]
def b₁₁ : Bounds := { base₉.bounds with partition := 1 }
def tr₁₁ : Trace :=
  let items := (runAt b₁₁ (initialDown b₁₁) script₁₁ 0).getD []
  { base₉ with seqs := (List.range 3).map fun j =>
      (items.filter (·.2.1 == j)).map fun (i, _, o) => { t := 10 * i, obs := conv₉ o } }
#guard (runAt b₁₁ (initialDown b₁₁) script₁₁ 0).isSome
#guard result tr₁₁ == "accepted"
-- The hints at the merge: it is early before the change that only the DC shows, and not after it;
-- no node elects itself; and the DC accepts an offer of its own.
def after₁₁ (n : Nat) : State × Config :=
  (script₁₁.take n).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator tr₁₁).step c s e t).map (t, ·)).getD (s, c))
    tr₁₁.start
#guard !(after₁₁ 17).2.mergeEarly tr₁₁ (after₁₁ 17).1 [0] [1]
#guard (after₁₁ 13).2.mergeEarly tr₁₁ (after₁₁ 13).1 [0] [1]
#guard (after₁₁ 17).2.electMisfit tr₁₁ [0, 1] && !(after₁₁ 3).2.electMisfit tr₁₁ [0, 1]
def merged₁₁ : State := ((gen (after₁₁ 17).1 (.merge [0] [1] (some true))).head?.map (·.2)).getD (after₁₁ 17).1
#guard !(after₁₁ 17).2.offerMisfit tr₁₁ merged₁₁ [0, 1] true &&
  (after₁₁ 17).2.offerMisfit tr₁₁ merged₁₁ [0, 1] false
#guard [none, some true, some false].map
  ((after₁₁ 17).2.bootOfferMisfit tr₁₁ (after₁₁ 17).1 1 [0]) == [true, false, true]
-- The DC may not finalize without the offer of the node that came back, nor with one of its own in
-- its place.
def lastOffered₁₁ : Nat :=
  let s := tr₁₁.seqs.getD 0 []
  s.length - 1 - ((s.reverse.findIdx? fun o => o.obs == .offered 0 1).getD 0)
#guard result (alter tr₁₁ 0 fun s => s.eraseIdx lastOffered₁₁) == "rejected"
#guard result (alter tr₁₁ 0 fun s =>
  s.modify lastOffered₁₁ fun o => { o with obs := .offered 0 0 }) == "rejected"
-- `tr₁₁` shows the first DC accepting an offer of the second node after it took over.
#guard [none, some true].map (first₁₃.2.bootOfferMisfit tr₁₁ first₁₃.1 1 [0]) == [true, false]

/-! ## Digests -/

-- After the script, the first node asks for digests, both answer, and it compares that of the second:
-- the CIBs are the same in the model, but the order of their elements may differ (`copy`, the second
-- transition of the delivery), and then it finds a difference and sends the second node a copy.
def scriptDigest (copy : Bool) : List (Kind × Nat) :=
  script.map (·, 0) ++ [(.ping 0, 0), (.order 0, 0), (.deliver 1, 0), (.order 1, 0), (.deliver 0, 0),
    (.deliver 0, if copy then 1 else 0)] ++ if copy then
      [(.order 0, 0), (.order 0, 0), (.deliver 1, 0), (.deliver 0, 0)] else []
def bDigest : Bounds := { base.bounds with pings := 1, reorders := 1 }
/-- The trace of the script, where the digest of node `n` has the number `digest n`. -/
def trDigest (copy : Bool) (digest : Nat → Nat) : Trace :=
  let tr := traceOf ((runAt bDigest (initialDown bDigest) (scriptDigest copy) 0).getD [])
  { tr with pings := 1, seqs := tr.seqs.zipIdx.map fun (seq, n) => seq.map fun o =>
      if o.obs matches .digested .. then { o with digest := some (digest n) } else o }
#guard (runAt bDigest (initialDown bDigest) (scriptDigest true) 0).isSome
#guard ((trDigest true id).seqs.getD 0 []).any (·.obs == .differs 1 ⟨0, 1, 0⟩ ⟨0, 1, 0⟩)
#guard ((trDigest true id).seqs.getD 1 []).getLast?.map (·.obs) == some (.replaced 0 ⟨0, 1, 0⟩ ⟨0, 1, 0⟩)
#guard (trDigest true id).bounds.reorders == 1 && (trDigest false id).bounds.reorders == 0
#guard result (trDigest true id) == "accepted"
#guard (match search (validator (trDigest true id)) (trDigest true id).start.1 (trDigest true id).start.2 100000 with
  | .accepted w _ => PcmkVerif.Cli.CibTrace.reordered (validator (trDigest true id)) (trDigest true id).start.1 w == 1
  | _ => false)
-- Digests that differ need no comparison, as the primary may ignore an answer; equal ones fit too.
#guard result (trDigest false id) == "accepted"
#guard result (trDigest false fun _ => 0) == "accepted"
-- The copy without the line of the primary that sends it, the line without a request for digests,
-- from another node, and of versions that the nodes have not.
#guard result (alter (trDigest true id) 0 (·.filter fun o => !(o.obs matches .differs ..))) == "rejected"
#guard result { trDigest true id with pings := 0 } == "rejected"
#guard result (alter (trDigest true id) 0 (·.map fun o =>
  if o.obs matches .differs .. then { o with obs := .differs 0 ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ } else o)) == "rejected"
#guard result (alter (trDigest true id) 0 (·.map fun o =>
  if o.obs matches .differs .. then { o with obs := .differs 1 ⟨0, 1, 0⟩ ⟨0, 1, 1⟩ } else o)) == "rejected"

-- Two answers with one digest are of CIBs that are alike: a request of the second node between two
-- rounds of digests changes the CIB, so the digest of the first round cannot be that of the second,
-- unless what changed is left out of digests. (The version changes too, so the test compares CIBs
-- of one version directly.)
def scriptTwice : List (Kind × Nat) :=
  (script.take 21).map (·, 0) ++ [(.ping 0, 0), (.order 0, 0), (.deliver 1, 0), (.deliver 0, 0),
    (.daemon 0 1, 0), (.order 0, 0), (.order 0, 0), (.order 1, 0), (.deliver 1, 0),
    (.ping 0, 0), (.order 0, 0), (.deliver 1, 0)]
def trTwice (second : Nat) : Trace :=
  let b := { bDigest with pings := 2 }
  let tr := traceOf ((runAt b (initialDown b) scriptTwice 0).getD [])
  let first := ((tr.seqs.getD 1 []).findIdx? (·.obs matches .digested ..)).getD 0
  { tr with pings := 2, seqs := tr.seqs.modify 1 fun seq => seq.zipIdx.map fun (o, i) =>
      if o.obs matches .digested .. then { o with digest := some (if i == first then 0 else second) } else o }
#guard ((trTwice 1).seqs.getD 1 []).countP (·.obs matches .digested ..) == 2
#guard result (trTwice 1) == "accepted"
#guard result (trTwice 0) == "rejected"

def one : Cib := { version := ⟨0, 1, 0⟩, content := [(c0, 1), (s0, 1)] }
def two : Cib := { one with content := [(c0, 1), (s0, 2)] }
#guard sameDigest [] one one && !sameDigest [] one two && sameDigest [s0] one two
#guard !sameDigest [c0] one two && !sameDigest [s0] one { two with version := ⟨0, 1, 1⟩ }
#guard ((base.start.2.learn base 5 one).bind (·.learn base 5 two)).isNone
#guard ((base.start.2.learn base 5 one).bind (·.learn base 5 one)).isSome
#guard ((base.start.2.learn base 5 one).bind (·.learn base 6 two)).map (·.digests.map (·.1)) == some [5, 6]
#guard ((base.start.2.learn base 6 one).bind (·.learn base 5 two)) ==
  ((base.start.2.learn base 5 two).bind (·.learn base 6 one))
#guard ((base.start.2.learn base 5 one).bind
  (·.learn ({ base with undigested := [s0] } : Trace) 5 two)).isSome

-- The primary's CIB must not change between its request for digests and the answers, so the search
-- orders an answer that the trace shows it comparing before the next request, though the second node
-- processes that request next.
#guard afterProcessed 1 [.digested 0 ⟨0, 0, 0⟩, .demoted, .applied 0 0 ⟨0, 0, 0⟩] == [.demoted]
#guard afterProcessed 0 [.demoted, .digested 0 ⟨0, 0, 0⟩, .demoted] == [.demoted]
def beforeAnswer : State × Config :=
  ((scriptDigest true).take (script.length + 3)).foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator (trDigest true id)).step c s e t).map (t, ·)).getD (s, c))
    (trDigest true id).start
#guard beforeAnswer.2.awaitsAnswer (trDigest true id) beforeAnswer.1 0
#guard !beforeAnswer.2.awaitsAnswer (trDigest true id) beforeAnswer.1 1
#guard !beforeAnswer.2.awaitsAnswer (trDigest false id) beforeAnswer.1 0

-- When a primary asks for digests: at once when the nodes show that next, else after all other steps,
-- but as other steps when the next request that it makes waits for the answers.
def pingTurn (n : Nat) (f : List Timed → List Timed := id) (g : State → State := id) : Option Nat :=
  let tr := alter (trDigest true id) 0 f
  let (s, c) := (scriptDigest true).take n |>.foldl (fun (s, c) (k, x) =>
    (((gen s k)[x]?).bind fun (e, t) => ((validator tr).step c s e t).map (t, ·)).getD (s, c)) tr.start
  (gen (g s) (.ping 0)).head?.map fun (e, t) => c.turn tr (g s) e t
#guard pingTurn script.length == some 2 && pingTurn (script.length - 2) == some 0
#guard pingTurn (script.length + 1) == some 0
#guard pingTurn script.length id (·.modifyNode 0 fun n => { n with outbox := [(none, .ping 1)] }) == some 0
-- The first node forwards a request that it processes after its next answer to its own request.
def forwardsNext (seq : List Timed) : List Timed :=
  let i := (seq.findIdx? (·.obs matches .digested ..)).getD 0
  let t := (seq[i]?.map (·.t)).getD 0
  seq.take i ++ { t, obs := .forwarded 1 } :: (seq.drop i).take 1 ++ [{ t, obs := .applied 0 1 ⟨0, 1, 0⟩ }] ++
    seq.drop (i + 1)
#guard pingTurn script.length forwardsNext (·.modifyNode 0 fun n => { n with outbox := [(none, .replace n.cib)] })
  == some 1
#guard Obs.answersPing 0 (.digested 0 ⟨0, 1, 0⟩ : Obs Nat) && !Obs.answersPing 1 (.digested 0 ⟨0, 1, 0⟩ : Obs Nat) &&
  !Obs.answersPing 0 (.differs 0 ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ : Obs Nat)

/-! ## A write to disk that leaves the version -/

-- A CIB manager that changes an attribute of the CIB itself after a write, and writes again before it
-- crashes, starts from what it wrote: the search tries that write at once when it changes the disk and
-- the trace has the time of one between the node's last observation and its next crash.
def q0 : Key := ⟨true, 9, true⟩
def written (k : Key) (rewrites : List Nat := [20]) : Option Nat :=
  let tr := { base with rewrites := [rewrites], seqs := [[{ t := 10, obs := .demoted }], [],
    [{ t := 15, obs := .crash 1 }, { t := 30, obs := .crash 0 }, { t := 50, obs := .crash 0 }]] }
  let c := { tr.start.2 with pos := [1, 0, 0] }
  let s := (initial { nodes := 2 }).modifyNode 0 fun n =>
    { n with dirty := true, cib := { n.cib with content := [(k, 1)] } }
  (gen s (.write 0)).head?.map fun (e, t) => c.turn tr s e t
#guard written q0 == some 2 && written s0 == some 1
#guard written q0 [] == some 1 && written q0 [9, 31] == some 1 && written q0 [10] == some 2

/-! ## The search's guide -/

/-- `checkGuide` on a trace. -/
def guideOf (tr : Trace) (v := validator tr) : GuideCheck State Kind Config :=
  checkGuide v (·.ctorIdx) tr.start.1 tr.start.2 100000
/-- The first node starts, takes over as DC and may start a round of digests. -/
def trPing : Trace :=
  { base with pings := 1, seqs := [(tr.seqs.getD 0 []).take 1, [], (tr.seqs.getD 2 []).take 1] }
#guard result trPing == "accepted"

/-- The checks of the guide, one thread for each trace. -/
def guideChecks : List (Task (GuideCheck State Kind Config)) :=
  [tr₆, trDigest true id, tr₃, tr₁₁, trLate, tr, tr₂, tr₄, slow tr₄, tr₅, tr₈, tr₉, tr₁₀, tr₁₂, tr₁₃, tr₁₄, tr₁₆,
    trPing, stepsDown true, stepsDown false, trFailed].map fun tr => Task.spawn fun _ => guideOf tr
-- At every configuration that the search can reach, whether it leads to an acceptance or not, the
-- guide names every kind of event that the monitor allows, and none that the replay refuses. And
-- the check says something about every kind of event: each has a transition that the monitor
-- allows in one of the traces, except a client's modification and replacement, which the bounds
-- of a trace never allow (`Trace.bounds`). (One command, as each evaluates the checks anew.)
#guard
  let checks := guideChecks.map Task.get
  checks.all (fun r => r.complete && r.gaps.isEmpty) &&
    ((List.range 19).filter fun i => !checks.any (·.allowed.any (·.ctorIdx == i))) ==
      [(Kind.modify 0 s0 0).ctorIdx, (Kind.replace 0 s0 0 false).ctorIdx]
example (k : Kind) : k.ctorIdx < 19 := by cases k <;> simp [Kind.ctorIdx]
-- It finds a guide that leaves out a kind.
def withoutLate : Validator State Kind Event Config :=
  { validator tr₄ with
    guide := fun c s => ((validator tr₄).guide c s).filter fun k => !(k matches .syncLate _) }
#guard ((guideOf tr₄ withoutLate).gaps.map (·.1)).eraseDups == [.syncLate 0]

/-! ## Properties judged on the run of a witness -/

/-- What `Validator.judge` says of the properties `ps` on the run found for a trace: for each its
name, how often it applied and was violated, and after how many moves first. -/
def judgedOf (tr : Trace) (ps : List (PcmkVerif.Model.Explore.Property State Event)) :
    List (String × Nat × Nat × Option Nat) :=
  match search (validator tr) tr.start.1 tr.start.2 100000 with
  | .accepted w _ => ((validator tr).judge ps tr.start.1 tr.start.2 w).map fun j =>
      (j.name, j.checked, j.violated, j.first.map (·.1))
  | _ => []
-- Leaving out the requests that are still to come changes no answer: only a join ahead does.
#guard judgedOf tr (PcmkVerif.Cli.CibTrace.judged tr) ==
  [("agreement", 6, 0, none), ("join-highest", 0, 0, none), ("not-rolled-back", 1, 0, none),
   ("converges", 6, 0, none)]
#guard [tr, tr₃, tr₆, tr₁₁, tr₁₂].all fun tr =>
  judgedOf tr (PcmkVerif.Cli.CibTrace.judged tr) == judgedOf tr ((properties tr.bounds).map fun p =>
    { p with applies := fun s => PcmkVerif.Cli.CibTrace.noJoinAhead s && p.applies s,
             state := fun s => !PcmkVerif.Cli.CibTrace.noJoinAhead s || p.state s })
-- Two nodes at rest that hold different CIBs, with no primary whose digests would repair them,
-- disagree, but not while a node's controller is still to
-- start, or a DC has an answer to take.
def apart : State :=
  let s := initial { nodes := 2 }
  { s with nodes := (s.nodes.modify 1 fun n =>
      { n with cib := { n.cib with version := ⟨0, 1, 1⟩ } }).map ({ · with primary := false }) }
def judgedAt (s : State) : List (Bool × Bool) :=
  ((PcmkVerif.Cli.CibTrace.judged base).filter fun p => p.name == "agreement" || p.name == "converges").map
    fun p => (p.applies s, p.state s)
#guard judgedAt apart == [(true, false), (true, false)]
#guard judgedAt { apart with starting := [1] } == [(false, true), (false, true)]
#guard judgedAt { apart with nodes := apart.nodes.modify 1 fun n =>
  { n with answers := [(0, ⟨0, 0, 1⟩)] } } == [(false, true), (false, true)]
