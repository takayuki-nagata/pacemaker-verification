-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of trace validation (PcmkVerif.Model.Validate with the attrd monitor of
-- PcmkVerif.Model.Attrd.Trace) on traces made from runs of the model and on altered copies,
-- run by tests/scripts/test_validate_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Attrd

open PcmkVerif.Model.Attrd PcmkVerif.Model.Validate

/-- The string a value of the model stands for in the traces below. -/
def label (v : Val) : String := if v == protocolVersion then "5" else s!"v{v}"

/-- The trace's number of a request of the model (other than the model's, to test the
table the monitor learns). -/
def treq (m : Nat) : Nat := m + 100

/-- An observation of the model as a trace would show it. -/
def conv : Obs (Option Val) → Obs (Option String)
  | .set a h o n => .set a h (o.map label) (n.map label)
  | .same a h v => .same a h (v.map label)
  | .kept a h m t => .kept a h (m.map label) (t.map label)
  | .processed t p => .processed t p
  | .peer p j => .peer p j
  | .client r a h v w d wr => .client (treq r) a h (v.map label) w d wr
  | .alert r sp => .alert (treq r) sp
  | .timedOut r => .timedOut (treq r)
  | .won => .won
  | .newWriter p => .newWriter p
  | .otherWriter p => .otherWriter p
  | .lostWriter p => .lostWriter p
  | .electionStarted => .electionStarted
  | .syncTo p => .syncTo p
  | .protocolTo p => .protocolTo p
  | .delay a => .delay a
  | .crash n => .crash n
  | .daemonCrash n => .daemonCrash n
  | .hang n => .hang n
  | .resume n => .resume n
  | .partition g => .partition g
  | .merge => .merge
  | .query a h vs => .query a h (vs.map fun (h, v) => (h, v.map label))

/-- Let corosync order every message sent (the outbox of the least node first).

The order steps make no observation. -/
def flush (b : Bounds) : Nat → State → State
  | 0, s => s
  | k + 1, s => match (kinds b s).find? (· matches .order _) with
    | some k' => match (gen b s k').head? with
      | some (_, t) => flush b k t.keepStable
      | none => s
    | none => s

/-- Follow a run of the model within `b` from `s`: at each step, the first transition of the
first enabled kind that satisfies the predicate, after which corosync orders what was sent;
returns the observations of every step. -/
def follow (b : Bounds) : State → List (Kind → Bool) → List (List (Nat × Obs (Option Val)))
  | _, [] => []
  | s, p :: ps =>
    match (kinds b s).find? p with
    | some k => match (gen b s k).head? with
      | some (e, t) => project b.nodes s e :: follow b (flush b 8 t.keepStable) ps
      | none => []
    | none => []

/-- The trace of a run: step `i` is logged at `10 * i` ms. -/
def traceOf (b : Bounds) (steps : List (List (Nat × Obs (Option Val)))) : Trace :=
  let timed := steps.zipIdx.flatMap fun (os, i) => os.map fun (j, o) => (j, ({ t := 10 * i, obs := conv o } : Timed))
  { nodes := b.nodes, attrs := b.attrs, protocol := "5",
    seqs := (List.range (b.nodes + 1)).map fun j => (timed.filter (·.1 == j)).map (·.2) }

/-- Two nodes start one after the other, node 0 wins, and node 1's client sets attribute 1
on node 0. -/
def b2 : Bounds := { nodes := 2, clientOps := 1 }
def steps2 : List (Kind → Bool) :=
  [(· matches .boot 0 []), (· matches .connect 0), (· matches .start 0), (· matches .deliver 0),
   (· matches .deliver 0), (· matches .boot 1 [0]), (· matches .connect 1), (· matches .start 1),
   (· matches .deliver 0), (· matches .deliver 0), (· matches .deliver 1), (· matches .deliver 1),
   (· matches .deliver 1), (· matches .deliver 1), (· matches .win 0), (· matches .deliver 0),
   (· matches .deliver 1), (· matches .update 1 1 0 (some _) none), (· matches .deliver 0),
   (· matches .deliver 1)]
def run2 : List (List (Nat × Obs (Option Val))) := follow b2 (initialDown b2) steps2
def tr2 : Trace := traceOf b2 run2

#guard run2.length == 20
#guard tr2.bounds == { nodes := 2, attrs := 1, clientOps := 1, values := [1] }

/-- The result of validating a trace: the result's name, and for an acceptance whether the
replay accepts the witness. -/
def verdict (tr : Trace) (max : Nat := 100000) : String × Bool :=
  let (s, c) := tr.start
  match search (validator tr) s c max with
  | .accepted w _ => ("accepted", checkWitness (validator tr) s c w)
  | .rejected .. => ("rejected", false)
  | .inconclusive .. => ("inconclusive", false)

-- The trace of a run of the model is accepted, and the replay accepts its witness.
#guard verdict tr2 == ("accepted", true)

/-- Change the trace: replace the observations of sequence `j`. -/
def withSeq (tr : Trace) (j : Nat) (f : List Timed → List Timed) : Trace :=
  { tr with seqs := tr.seqs.modify j f }

-- A value nobody set: the last `set` on node 1 says `v2`.
#guard verdict (withSeq tr2 1 fun os => os.map fun o => match o.obs with
  | .set 1 0 none (some "v1") => { o with obs := .set 1 0 none (some "v2") }
  | _ => o) == ("rejected", false)
-- A delivery missing from the log: node 0 processed node 1's protocol update (step 9) but
-- the line is gone.
#guard verdict (withSeq tr2 0 fun os => os.filter fun o =>
  !(o.t == 90 && o.obs == .processed .update 1)) == ("rejected", false)
/-- Swap the first two neighbours `a`, `b` of a sequence that `p` picks (same time). -/
def swapFirst (p : Timed → Timed → Bool) : List Timed → List Timed
  | a :: b :: rest => if p a b && a.t == b.t then b :: a :: rest else a :: swapFirst p (b :: rest)
  | os => os
-- The order of a value and the request it came with: C logs "Processed" after "Setting".
#guard (tr2.seqs.getD 1 []).any (fun o => o.obs matches .set 1 0 none (some _))
#guard verdict (withSeq tr2 1 (swapFirst fun a b =>
  (a.obs matches .set ..) && (b.obs matches .processed ..))) == ("rejected", false)
-- Nor may a new writer be logged after the values of its sync response.
#guard verdict (withSeq tr2 1 (swapFirst fun a b =>
  (a.obs matches .newWriter _) && (b.obs matches .set .. | .same ..))) == ("rejected", false)
#guard (tr2.seqs.getD 1 []).zip ((tr2.seqs.getD 1 []).drop 1) |>.any fun (a, b) =>
  (a.obs matches .newWriter _) && (b.obs matches .set .. | .same ..) && a.t == b.t
-- The log may stop before the run does: the last observation is not needed.
#guard verdict (withSeq tr2 0 fun os => os.dropLast) == ("accepted", true)
-- An observation no run makes: node 1 also says it won.
#guard verdict (withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .won }]) == ("rejected", false)
-- Times out of order: node 1 learns of the writer (step 16) more than a millisecond before
-- node 0 won (step 14, at 140 ms).
#guard verdict (withSeq tr2 1 fun os => os.map fun o =>
  if o.t == 160 then { o with t := 135 } else o) == ("rejected", false)
-- Two milliseconds before is too early as well; within a millisecond, the order is open.
#guard verdict (withSeq tr2 1 fun os => os.map fun o =>
  if o.t == 160 then { o with t := 138 } else o) == ("rejected", false)
#guard verdict (withSeq tr2 1 fun os => os.map fun o =>
  if o.t == 160 then { o with t := 139 } else o) == ("accepted", true)
-- The client's request in the trace must be the model's: another attribute is refused.
#guard verdict (withSeq tr2 1 fun os => os.map fun o => match o.obs with
  | .client r _ h v w d wr => { o with obs := .client r 2 h v w d wr }
  | _ => o) == ("rejected", false)

-- A query is checked against the node's values, without a step.
#guard verdict (withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .query 1 none [(0, some "v1")] }])
  == ("accepted", true)
#guard verdict (withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .query 1 (some 0) [(0, some "v1")] }])
  == ("accepted", true)
#guard verdict (withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .query 1 none [(0, some "v2")] }])
  == ("rejected", false)
#guard verdict (withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .query 1 none [] }])
  == ("rejected", false)
-- Node 0 holds no value of attribute 1 before it processes the update.
#guard verdict (withSeq tr2 0 fun os => os.dropLast ++
  [{ t := 185, obs := .query 1 none [] }] ++ os.drop (os.length - 1)) == ("accepted", true)

-- The limit on configurations makes the result inconclusive.
#guard (verdict tr2 3).1 == "inconclusive"

/-- A crash of node 1's attribute manager after the client's request: the driver shows it,
node 0 sees the peer leave, removes its values, and node 1's manager starts again. -/
def b3 : Bounds := { nodes := 2, clientOps := 1, daemonCrash := 1 }
def run3 : List (List (Nat × Obs (Option Val))) := follow b3 (initialDown b3)
  [(· matches .boot 0 []), (· matches .connect 0), (· matches .start 0), (· matches .deliver 0),
   (· matches .deliver 0), (· matches .boot 1 [0]), (· matches .connect 1), (· matches .start 1),
   (· matches .deliver 0), (· matches .deliver 0), (· matches .deliver 1), (· matches .deliver 1),
   (· matches .deliver 1), (· matches .deliver 1), (· matches .win 0), (· matches .deliver 0),
   (· matches .deliver 1), (· matches .update 1 1 1 (some _) none), (· matches .deliver 0),
   (· matches .deliver 1), (· matches .daemonCrash 1), (· matches .deliver 0),
   (· matches .boot 1 [0]), (· matches .connect 1), (· matches .start 1), (· matches .deliver 0),
   (· matches .deliver 0), (· matches .deliver 1), (· matches .deliver 1), (· matches .deliver 1),
   (· matches .deliver 1)]
def tr3 : Trace := traceOf b3 run3

#guard run3.length == 31
#guard (tr3.seqs.getD 2 []).map (·.obs) == [.daemonCrash 1]
#guard (tr3.seqs.getD 0 []).any fun o => o.obs == .peer 1 false
#guard verdict tr3 == ("accepted", true)
-- Without the driver's record of the crash, no run explains the peer's leaving.
#guard verdict (withSeq tr3 2 fun _ => []) == ("rejected", false)
-- The crash may not be consumed long after node 0 saw the peer leave.
#guard verdict (withSeq tr3 2 fun os => os.map fun o => { o with t := 1000 }) == ("rejected", false)

/-- One node: two requests of its client, the first waiting for the local sync point (and
answered when the node processes it), the second deleting the value. -/
def b4 : Bounds := { nodes := 1, clientOps := 2 }
def run4 : List (List (Nat × Obs (Option Val))) := follow b4 (initialDown b4)
  [(· matches .boot 0 []), (· matches .connect 0), (· matches .start 0), (· matches .deliver 0),
   (· matches .deliver 0), (· matches .win 0), (· matches .deliver 0),
   (· matches .update 0 1 0 (some _) (some .local)), (· matches .deliver 0),
   (· matches .update 0 1 0 none none), (· matches .deliver 0)]
def tr4 : Trace := traceOf b4 run4

#guard run4.length == 11
#guard (tr4.seqs.getD 0 []).any fun o => o.obs == .alert 101 .local
#guard verdict tr4 == ("accepted", true)
-- The answer must be for the request that waited.
#guard verdict (withSeq tr4 0 fun os => os.map fun o => match o.obs with
  | .alert _ sp => { o with obs := .alert 102 sp }
  | _ => o) == ("rejected", false)
-- Both requests in the trace are the same request of the model: refused.
#guard verdict (withSeq tr4 0 fun os => os.map fun o => match o.obs with
  | .client 102 a h v w d wr => { o with obs := .client 101 a h v w d wr }
  | _ => o) == ("rejected", false)
-- A query for one node lists it, with no value after the deletion; an attribute the node
-- does not know yet has an empty reply.
#guard verdict (withSeq tr4 0 fun os => os ++ [{ t := 1000, obs := .query 1 (some 0) [(0, none)] }])
  == ("accepted", true)
#guard verdict (withSeq tr4 0 fun os => os ++ [{ t := 1000, obs := .query 1 none [(0, none)] }])
  == ("accepted", true)
#guard verdict (withSeq tr4 0 fun os => [{ t := 0, obs := .query 1 (some 0) [] }] ++ os)
  == ("accepted", true)
#guard verdict (withSeq tr4 0 fun os => [{ t := 0, obs := .query 1 (some 0) [(0, none)] }] ++ os)
  == ("rejected", false)
-- A reply lists the nodes in any order.
#guard verdict (withSeq tr2 1 fun os => os ++
  [{ t := 1000, obs := .query 0 none [(1, some "5"), (0, some "5")] }]) == ("accepted", true)

/-- Two requests set the same string: the second leaves the value unchanged, as Pacemaker
compares the strings (ignoring case). -/
def b5 : Bounds := { nodes := 1, clientOps := 2, values := [1] }
def run5 : List (List (Nat × Obs (Option Val))) := follow b5 (initialDown b5)
  [(· matches .boot 0 []), (· matches .connect 0), (· matches .start 0), (· matches .deliver 0),
   (· matches .deliver 0), (· matches .win 0), (· matches .deliver 0),
   (· matches .update 0 1 0 (some 1) none), (· matches .deliver 0),
   (· matches .update 0 1 0 (some 1) none), (· matches .deliver 0)]
def tr5 : Trace := traceOf b5 run5

#guard (tr5.seqs.getD 0 []).any fun o => o.obs == .same 1 0 (some "v1")
#guard verdict tr5 == ("accepted", true)
#guard verdict (withSeq tr5 0 fun os => os.map fun o => match o.obs with
  | .client 102 a h _ w d wr => { o with obs := .client 102 a h (some "V1") w d wr }
  | _ => o) == ("accepted", true)
-- Another string would have changed the value.
#guard verdict (withSeq tr5 0 fun os => os.map fun o => match o.obs with
  | .client 102 a h _ w d wr => { o with obs := .client 102 a h (some "v9") w d wr }
  | _ => o) == ("rejected", false)

-- The search misses no client request: in every configuration it sees on the way to an
-- acceptance, the client requests of `kinds` that the monitor allows are those of `guide`.
def guideComplete (tr : Trace) : Bool :=
  let v := validator tr
  let isClient : Kind → Bool := fun k => (k matches .update ..) || (k matches .updateDelay ..)
  let allowed (s : State) (c : Config) (k : Kind) := (v.gen s k).any fun (e, t) => (v.step c s e t).isSome
  let rec go : State → Config → List (Move Kind) → Bool
    | s, c, w =>
      (((v.kinds s).filter isClient).filter (allowed s c) ==
        ((v.guide c s).filter isClient).filter (allowed s c)) &&
      match w with
      | [] => true
      | .skip i :: w => ((v.skip c s)[i]?).any fun c' => go s c' w
      | .step k i :: w => ((v.gen s k)[i]?).any fun (e, t) => (v.step c s e t).any fun c' => go t c' w
  let (s, c) := tr.start
  match search v s c 100000 with
  | .accepted w _ => go s c w
  | _ => false
-- With a change of a write delay too, after the update.
def b6 : Bounds := { b2 with delayOps := 1 }
def tr6 : Trace := traceOf b6 (follow b6 (initialDown b6)
  (steps2 ++ [(· matches .updateDelay 0 1 0 none), (· matches .deliver 0), (· matches .deliver 1)]))
#guard (tr6.seqs.getD 0 []).any fun o => o.obs matches .client _ 1 0 _ _ true _
#guard verdict tr6 == ("accepted", true)
#guard [tr2, tr3, tr4, tr5, tr6].all guideComplete
