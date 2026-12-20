-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of trace validation of the CIB managers (PcmkVerif.Model.Validate with the monitor of
-- PcmkVerif.Model.Cib.Trace) on a trace made from a run of the model and on altered copies,
-- run by tests/scripts/test_cib_trace_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Cib

open PcmkVerif.Model.Cib PcmkVerif.Model.Validate

def s0 : Key := ⟨true, 0⟩
def s1 : Key := ⟨true, 1⟩
def c0 : Key := ⟨false, 0⟩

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
  [.boot 0 [] true, .elect 0, .offer 0 0, .finalize 0, .order 0, .deliver 0,
   .boot 1 [0] true, .deliver 0, .offer 0 0, .offer 0 1, .finalize 0, .order 0, .deliver 0,
   .deliver 1, .daemon 1 0, .order 1, .deliver 0, .deliver 1, .daemon 0 1, .order 0,
   .deliver 1, .deliver 0, .daemon 0 2, .order 0, .deliver 0, .deliver 1]

/-- The trace's form of an observation: the request's number. -/
def conv : Obs Request → Obs Nat
  | .applied s r v => .applied s ((reqs.findIdx? (· == r)).getD 99) v
  | .forwarded i => .forwarded i
  | .replaced s o n => .replaced s o n
  | .notApplied s n o => .notApplied s n o
  | .setDc d => .setDc d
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
#guard result (alter tr 2 fun s => s.take 1) == "rejected"
#guard result (alter tr 2 fun s => s ++ [{ t := 1000, obs := .merge [0, 1] }]) == "rejected"
-- The times order the steps across nodes: a node cannot apply a request at a time before the
-- request was forwarded.
#guard result (alter tr 1 fun s => s.map fun o => match o.obs with
  | .applied 1 0 _ => { o with t := 0 } | _ => o) == "rejected"
