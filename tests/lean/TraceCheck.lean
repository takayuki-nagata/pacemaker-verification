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
  | .set a h o n p => .set a h (o.map label) (n.map label) p
  | .same a h v p => .same a h (v.map label) p
  | .kept a h m t p => .kept a h (m.map label) (t.map label) p
  | .processed t p => .processed t p
  | .peer p j => .peer p j
  | .client r a h v w d wr => .client (treq r) a h (v.map label) w d wr
  | .alert r sp => .alert (treq r) sp
  | .timedOut r => .timedOut (treq r)
  | .gaveUp k => .gaveUp k
  | .won => .won
  | .newWriter p => .newWriter p
  | .otherWriter p => .otherWriter p
  | .lostWriter p => .lostWriter p
  | .lostVoter p => .lostVoter p
  | .electionStarted => .electionStarted
  | .voteStarted r => .voteStarted r
  | .counted p r nv x => .counted p r nv x
  | .waiting k m => .waiting k m
  | .electionTimedOut => .electionTimedOut
  | .presumed p => .presumed p
  | .syncTo p => .syncTo p
  | .protocolTo p => .protocolTo p
  | .delay a d => .delay a d
  | .crash n => .crash n
  | .daemonCrash n => .daemonCrash n
  | .hang n => .hang n
  | .resume n => .resume n
  | .partition g => .partition g
  | .merge => .merge
  | .query a h vs => .query a h (vs.map fun (h, v) => (h, v.map label))
  | .sent d k e => .sent d k e
  | .delivered p k => .delivered p k

/-- Let corosync order every message sent (the outbox of the least node first).

The order steps make no observation. -/
def flush (b : Bounds) : Nat → State → State
  | 0, s => s
  | k + 1, s => match (kinds b s).find? (· matches .order _) with
    | some k' => match (gen b s k').head? with
      | some (_, t) => flush b k t.keepStable
      | none => s
    | none => s

/-- Follow a run of the model within `b` from `s`: at each step, the first enabled kind that
satisfies the predicate and, of its transitions, the one with the index given, after which
corosync orders what was sent; returns the observations of every step. -/
def followAt (b : Bounds) : State → List ((Kind → Bool) × Nat) →
    List (List (Nat × Obs (Option Val)))
  | _, [] => []
  | s, (p, i) :: ps =>
    match (kinds b s).find? p with
    | some k => match (gen b s k)[i]? with
      | some (e, t) => project b.nodes s e :: followAt b (flush b 8 t.keepStable) ps
      | none => []
    | none => []

/-- `followAt` with the first transition of every kind. -/
def follow (b : Bounds) (s : State) (ps : List (Kind → Bool)) :
    List (List (Nat × Obs (Option Val))) := followAt b s (ps.map (·, 0))

/-- The trace of a run: step `i` is logged at `10 * i` ms. -/
def traceOf (b : Bounds) (steps : List (List (Nat × Obs (Option Val)))) : Trace :=
  let timed := steps.zipIdx.flatMap fun (os, i) => os.map fun (j, o) => (j, ({ t := 10 * i, obs := conv o } : Timed))
  { nodes := b.nodes, attrs := b.attrs, protocol := "5",
    seqs := (List.range (b.nodes + 1)).map fun j => (timed.filter (·.1 == j)).map (·.2) }

/-- Node 0 starts alone and wins the election with its own vote. -/
def aloneSteps : List (Kind → Bool) :=
  [(· matches .boot 0 []), (· matches .connect 0), (· matches .start 0), (· matches .deliver 0),
   (· matches .deliver 0), (· matches .deliver 0), (· matches .deliver 0)]
/-- Node 1 joins node 0, which answers before node 1's own messages are ordered, and both
process everything. -/
def joinSteps : List (Kind → Bool) :=
  [(· matches .boot 1 [0]), (· matches .deliver 0), (· matches .connect 1), (· matches .start 1),
   (· matches .deliver 0), (· matches .deliver 1), (· matches .deliver 1), (· matches .deliver 1),
   (· matches .deliver 1), (· matches .deliver 0)]

/-- Two nodes start one after the other, node 0 the writer, and node 1's client sets
attribute 1 on node 0. -/
def b2 : Bounds := { nodes := 2, clientOps := 1 }
def steps2 : List (Kind → Bool) := aloneSteps ++ joinSteps ++
  [(· matches .update 1 1 0 (some _) none), (· matches .deliver 0), (· matches .deliver 1)]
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
  | .set 1 0 none (some "v1") p => { o with obs := .set 1 0 none (some "v2") p }
  | _ => o) == ("rejected", false)
-- A delivery missing from the log: node 0 processed node 1's protocol update (step 11) but
-- the line is gone.
#guard verdict (withSeq tr2 0 fun os => os.filter fun o =>
  !(o.t == 110 && o.obs == .processed .update 1)) == ("rejected", false)
/-- Swap the first two neighbours `a`, `b` of a sequence that `p` picks (same time). -/
def swapFirst (p : Timed → Timed → Bool) : List Timed → List Timed
  | a :: b :: rest => if p a b && a.t == b.t then b :: a :: rest else a :: swapFirst p (b :: rest)
  | os => os
-- The order of a value and the request it came with: C logs "Processed" after "Setting".
#guard (tr2.seqs.getD 1 []).any (fun o => o.obs matches .set 1 0 none (some _) _)
#guard verdict (withSeq tr2 1 (swapFirst fun a b =>
  (a.obs matches .set ..) && (b.obs matches .processed ..))) == ("rejected", false)
-- Nor may a new writer be logged after the values of its sync response.
#guard verdict (withSeq tr2 1 (swapFirst fun a b =>
  (a.obs matches .newWriter _) && (b.obs matches .set .. | .same ..))) == ("rejected", false)
#guard (tr2.seqs.getD 1 []).zip ((tr2.seqs.getD 1 []).drop 1) |>.any fun (a, b) =>
  (a.obs matches .newWriter _) && (b.obs matches .set .. | .same ..) && a.t == b.t
-- The log may stop before the run does, after a whole step: node 0's last one (three lines)
-- is not needed.
#guard verdict (withSeq tr2 0 fun os => os.take (os.length - 3)) == ("accepted", true)
#guard verdict (withSeq tr2 0 fun os => os.dropLast) == ("rejected", false)
-- An observation no run makes: node 1 also says it won.
#guard verdict (withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .won }]) == ("rejected", false)
-- Times out of order: node 0 applies the update (step 18) more than a millisecond before
-- node 1's client sent it (step 17, at 170 ms).
#guard verdict (withSeq tr2 0 fun os => os.map fun o =>
  if o.t == 180 then { o with t := 165 } else o) == ("rejected", false)
-- Two milliseconds before is too early as well; within a millisecond, the order is open.
#guard verdict (withSeq tr2 0 fun os => os.map fun o =>
  if o.t == 180 then { o with t := 168 } else o) == ("rejected", false)
#guard verdict (withSeq tr2 0 fun os => os.map fun o =>
  if o.t == 180 then { o with t := 169 } else o) == ("accepted", true)
-- Steps are ordered by when they began, however long they took: node 1 applies the update
-- from 180 to 200 ms, while node 0 applies it from 190 to 210 ms.
def slow (t₀ u₀ t₁ u₁ : Nat) : Trace :=
  let last (t u : Nat) (os : List Timed) : List Timed :=
    (os.take (os.length - 3)) ++ (os.drop (os.length - 3)).zipWith (fun o t => { o with t }) [t, u, u]
  withSeq (withSeq tr2 0 (last t₀ u₀)) 1 (last t₁ u₁)
#guard verdict (slow 190 210 180 200) == ("accepted", true)
#guard verdict (slow 180 210 190 200) == ("accepted", true)
-- But node 0 may not begin before the client sent the request (at 170 ms), whenever it ends.
#guard verdict (slow 160 210 180 200) == ("rejected", false)

-- The client's request in the trace must be the model's: another attribute is refused.
#guard verdict (withSeq tr2 1 fun os => os.map fun o => match o.obs with
  | .client r _ h v w d wr => { o with obs := .client r 2 h v w d wr }
  | _ => o) == ("rejected", false)

-- Every message's delivery shows its sender and kind, and every message sent its destination
-- and kind: each is compared, and none may be left out.
#guard (tr2.seqs.getD 0 []).any (·.obs == .delivered 1 .update)
#guard verdict (withSeq tr2 0 fun os => os.map fun o =>
  if o.obs == .delivered 1 .update then { o with obs := .delivered 0 .update } else o)
  == ("rejected", false)
#guard verdict (withSeq tr2 0 fun os => os.map fun o =>
  if o.obs == .delivered 1 .update then { o with obs := .delivered 1 .updateBoth } else o)
  == ("rejected", false)
#guard verdict (withSeq tr2 0 fun os => os.filter (·.obs != .delivered 1 .update))
  == ("rejected", false)
#guard (tr2.seqs.getD 1 []).any (·.obs matches .sent none .update _)
#guard verdict (withSeq tr2 1 fun os => os.map fun o => match o.obs with
  | .sent none .update e => { o with obs := .sent (some 0) .update e }
  | _ => o) == ("rejected", false)
#guard verdict (withSeq tr2 1 fun os => os.filter (!·.obs matches .sent none .update _))
  == ("rejected", false)

/-- Change every observation of `tr2` that `f` gives another for; whether it changed any, and the
verdict. -/
def altered (f : Obs (Option String) → Option (Obs (Option String))) : Bool × String × Bool :=
  let change (o : Timed) : Timed := { o with obs := (f o.obs).getD o.obs }
  let tr := { tr2 with seqs := tr2.seqs.map (·.map change) }
  (tr.seqs != tr2.seqs, verdict tr)
-- Whose message brought a value is compared, for one that changed and one that did not.
#guard altered (fun | .set 1 0 o n 1 => some (.set 1 0 o n 0) | _ => none) == (true, "rejected", false)
#guard altered (fun | .same a h v p => some (.same a h v (1 - p)) | _ => none)
  == (true, "rejected", false)
-- So is the state of the sender's election, if the trace shows it.
#guard [(MsgKind.update, Election.none), (.syncResponse, .won)].all fun (kind, e) =>
  altered (fun | .sent d k (some e') => if k == kind && e' == e then some (.sent d k (some .inProgress))
                                        else none | _ => none) == (true, "rejected", false)
#guard altered (fun | .sent d k (some _) => some (.sent d k none) | _ => none)
  == (true, "accepted", true)

-- A message that asks for a confirmation is processed, then confirmed: `Processed` comes
-- before the confirmation's queueing (attrd_peer_message), not after the handler's last note.
def confirming : State := (initial { nodes := 2 }).setNode 0
  { (initial { nodes := 2 }).node 0 with
    inbox := [.msg 1 (.update (.single { attr := 1, host := 1, value := some 7 }) (some 3)
      (some .cluster) true false) false] }
#guard ((gen { nodes := 2 } confirming (.deliver 0)).map fun (e, _) =>
    project 2 confirming e) ==
  [[(0, .delivered 1 .update), (0, .set 1 1 none (some 7) 1), (0, .processed .update 1),
    (0, .sent (some 1) .confirm (some .won))]]
-- A confirmation itself asks for none.
#guard ((gen { nodes := 2 } (confirming.setNode 0 { confirming.node 0 with
    inbox := [.msg 1 (.confirm 3 false) true] }) (.deliver 0)).map fun (e, _) =>
    (project 2 confirming e).getLast?) == [some (0, .processed .confirm 1)]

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
#guard verdict (withSeq tr2 0 fun os => os.take (os.length - 3) ++
  [{ t := 175, obs := .query 1 none [] }] ++ os.drop (os.length - 3)) == ("accepted", true)

-- The limit on configurations makes the result inconclusive.
#guard (verdict tr2 3).1 == "inconclusive"

/-- A crash of node 1's attribute manager after the client's request: the driver shows it,
node 0 sees the peer leave, removes its values, and node 1's manager starts again. -/
def b3 : Bounds := { nodes := 2, clientOps := 1, daemonCrash := 1 }
def run3 : List (List (Nat × Obs (Option Val))) := follow b3 (initialDown b3)
  (aloneSteps ++ joinSteps ++
   [(· matches .update 1 1 1 (some _) none), (· matches .deliver 0), (· matches .deliver 1),
    (· matches .daemonCrash 1), (· matches .deliver 0)] ++ joinSteps)
def tr3 : Trace := traceOf b3 run3

#guard run3.length == 32
#guard (tr3.seqs.getD 2 []).map (·.obs) == [.daemonCrash 1]
#guard (tr3.seqs.getD 0 []).any fun o => o.obs == .peer 1 false
#guard verdict tr3 == ("accepted", true)
-- Without the driver's record of the crash, no run explains the peer's leaving.
#guard verdict (withSeq tr3 2 fun _ => []) == ("rejected", false)
-- The crash may not be consumed long after node 0 saw the peer leave.
#guard verdict (withSeq tr3 2 fun os => os.map fun o => { o with t := 1000 }) == ("rejected", false)

-- The driver began the crash 10 ms before node 1's last step: it may have taken effect any time
-- within its span, and not after.
def crashFrom (t span : Nat) : Trace := withSeq tr3 2 fun _ => [{ t, span, obs := .daemonCrash 1 }]
#guard (tr3.seqs.getD 2 []).map (·.t) == [200]
#guard (tr3.seqs.getD 1 []).any (·.t == 190)
#guard verdict (crashFrom 180 20) == ("accepted", true)
#guard verdict (crashFrom 180 0) == ("rejected", false)
-- Node 0 sees the peer leave at 210 ms: the crash cannot have taken effect only later.
#guard verdict (crashFrom 230 20) == ("rejected", false)

-- Faults that change nothing are consumed without a transition: while node 1's manager is down
-- (it starts again at 240 ms), a kill of the node, a hang and its end; and a merge when the
-- managers are in one part.
def withFault (t : Nat) (o : Obs (Option String)) : Trace :=
  withSeq tr3 2 fun os => os ++ [{ t, obs := o }]
#guard (tr3.seqs.getD 1 []).all fun o => o.t ≤ 190 || 240 ≤ o.t
#guard verdict (withFault 215 (.crash 1)) == ("accepted", true)
#guard verdict (withFault 215 (.hang 1)) == ("accepted", true)
#guard verdict (withFault 215 (.resume 1)) == ("accepted", true)
#guard verdict (withFault 215 .merge) == ("accepted", true)
-- But not while it runs: the crash would be one more step, and nothing resumes.
#guard verdict (withFault 265 (.crash 1)) == ("rejected", false)
#guard verdict (withFault 265 (.resume 1)) == ("rejected", false)
#guard verdict (withFault 215 (.resume 0)) == ("rejected", false)

/-- One node: two requests of its client, the first waiting for the local sync point (and
answered when the node processes it), the second deleting the value. -/
def b4 : Bounds := { nodes := 1, clientOps := 2 }
def run4 : List (List (Nat × Obs (Option Val))) := follow b4 (initialDown b4)
  (aloneSteps ++ [(· matches .update 0 1 0 (some _) (some .local)), (· matches .deliver 0),
   (· matches .update 0 1 0 none none), (· matches .deliver 0)])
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
  (aloneSteps ++ [(· matches .update 0 1 0 (some 1) none), (· matches .deliver 0),
   (· matches .update 0 1 0 (some 1) none), (· matches .deliver 0)])
def tr5 : Trace := traceOf b5 run5

#guard (tr5.seqs.getD 0 []).any fun o => o.obs == .same 1 0 (some "v1") 0
#guard verdict tr5 == ("accepted", true)
#guard verdict (withSeq tr5 0 fun os => os.map fun o => match o.obs with
  | .client 102 a h _ w d wr => { o with obs := .client 102 a h (some "V1") w d wr }
  | _ => o) == ("accepted", true)
-- Another string would have changed the value.
#guard verdict (withSeq tr5 0 fun os => os.map fun o => match o.obs with
  | .client 102 a h _ w d wr => { o with obs := .client 102 a h (some "v9") w d wr }
  | _ => o) == ("rejected", false)

/-- One node, whose client gives up waiting for the local sync point before the node processes
its request: no one is answered then. -/
def b8 : Bounds := { nodes := 1, clientOps := 1, giveUps := 1 }
def run8 : List (List (Nat × Obs (Option Val))) := follow b8 (initialDown b8)
  (aloneSteps ++ [(· matches .update 0 1 0 (some _) (some .local)), (· matches .giveUp 0 _),
    (· matches .deliver 0)])
def tr8 : Trace := traceOf b8 run8

#guard run8.length == 10
#guard run8[8]? == some [(0, .gaveUp 0)]
#guard tr8.bounds == { b8 with values := [1] }
#guard (tr8.seqs.getD 0 []).all (!·.obs matches .alert ..)
#guard verdict tr8 == ("accepted", true)
-- Without the line, nothing explains that the client gets no answer; and the number of those
-- still waiting is compared.
#guard verdict (withSeq tr8 0 fun os => os.filter (!·.obs matches .gaveUp _)) == ("rejected", false)
#guard verdict (withSeq tr8 0 fun os => os.map fun o => match o.obs with
  | .gaveUp _ => { o with obs := .gaveUp 1 }
  | _ => o) == ("rejected", false)
-- Nobody gives up who does not wait.
#guard verdict (withSeq tr5 0 fun os => os ++ [{ t := 1000, obs := .gaveUp 0 }]) == ("rejected", false)

-- With write delays too, after the update: set with a value, then removed alone.
def b6 : Bounds := { b2 with clientOps := 2, delayOps := 1, delays := [0, 3] }
def tr6 : Trace := traceOf b6 (follow b6 (initialDown b6)
  (steps2 ++ [(· matches .updateBoth 1 1 0 (some _) 3 none), (· matches .deliver 0),
    (· matches .deliver 1), (· matches .updateDelay 0 1 0 0 none), (· matches .deliver 0),
    (· matches .deliver 1)]))
#guard (tr6.seqs.getD 0 []).any fun o => o.obs matches .client _ 1 0 none _ (.delay 0) _
#guard (tr6.seqs.getD 0 []).any fun o => o.obs == .delay 1 3
#guard tr6.bounds == { b6 with values := [1, 2] }
#guard verdict tr6 == ("accepted", true)
-- The delay must be the one the request set, and every node must change it.
#guard verdict (withSeq tr6 0 fun os => os.map fun o =>
  if o.obs == .delay 1 3 then { o with obs := .delay 1 4 } else o) == ("rejected", false)
#guard verdict (withSeq tr6 1 fun os => os.map fun o => match o.obs with
  | .client r a h v w (.both _) wr => { o with obs := .client r a h v w (.both 5) wr }
  | _ => o) == ("rejected", false)
#guard verdict (withSeq tr6 0 fun os => os.filter (·.obs != .delay 1 3)) == ("rejected", false)
#guard verdict (withSeq tr6 0 fun os => os.map fun o =>
  if o.obs == .processed .updateBoth 1 then { o with obs := .processed .update 1 } else o)
  == ("rejected", false)

/-- A contested election: node 1 starts before node 0 answers, so its own protocol message
makes it vote; node 0, the writer, beats that vote and votes itself; node 1 loses to node 0's
vote (the second transition of that delivery), and node 0 wins again with its own vote and
node 1's no-vote (after what node 1 sent before it). -/
def contest : List ((Kind → Bool) × Nat) :=
  aloneSteps.map (·, 0) ++
  ([(· matches .boot 1 [0]), (· matches .connect 1), (· matches .start 1), (· matches .deliver 1),
    (· matches .deliver 1), (· matches .deliver 1), (· matches .deliver 0), (· matches .deliver 0),
    (· matches .deliver 0), (· matches .deliver 0), (· matches .deliver 1), (· matches .deliver 1)] :
    List (Kind → Bool)).map (·, 0) ++
  [((· matches .deliver 1), 1), ((· matches .deliver 0), 0), ((· matches .deliver 0), 0),
   ((· matches .deliver 0), 0)]
def b7 : Bounds := { nodes := 2, clientOps := 0 }
def run7 : List (List (Nat × Obs (Option Val))) := followAt b7 (initialDown b7) contest
def tr7 : Trace := traceOf b7 run7

#guard run7.length == 23
#guard run7.getLast? == some [(0, .delivered 1 .noVote), (0, .counted 1 2 true .recorded),
  (0, .won), (0, .syncTo none), (0, .sent none .syncResponse (some .won))]
#guard verdict tr7 == ("accepted", true)
/-- Change every observation of sequence `j` that `f` gives another for. -/
def alter (j : Nat) (f : Obs (Option String) → Option (Obs (Option String))) : Trace :=
  withSeq tr7 j fun os => os.map fun o => { o with obs := (f o.obs).getD o.obs }
-- Every part of the election's lines is compared: the result, the round, the sender, whether
-- it is a no-vote, how many votes are missing of how many, and whom the loser presumes.
#guard verdict (alter 1 fun | .counted 0 2 false .lost => some (.counted 0 2 false .pass) | _ => none)
  == ("rejected", false)
#guard verdict (alter 0 fun | .counted 1 2 true x => some (.counted 1 1 true x) | _ => none)
  == ("rejected", false)
#guard verdict (alter 0 fun | .counted 1 2 true x => some (.counted 0 2 true x) | _ => none)
  == ("rejected", false)
#guard verdict (alter 0 fun | .counted 1 2 true x => some (.counted 1 2 false x) | _ => none)
  == ("rejected", false)
#guard verdict (alter 0 fun | .voteStarted 2 => some (.voteStarted 3) | _ => none)
  == ("rejected", false)
#guard verdict (alter 0 fun | .waiting 1 2 => some (.waiting 1 3) | _ => none) == ("rejected", false)
#guard verdict (alter 0 fun | .waiting 1 2 => some (.waiting 2 2) | _ => none) == ("rejected", false)
#guard verdict (alter 1 fun | .presumed 0 => some (.presumed 1) | _ => none) == ("rejected", false)
-- A win needs the loser's no-vote: without the line of its arrival, nothing explains it.
#guard verdict (withSeq tr7 0 fun os => os.filter (!·.obs matches .counted 1 2 true _))
  == ("rejected", false)
-- Nor does the election's timeout, while messages are still to be processed.
#guard verdict (alter 0 fun | .counted 1 2 true _ => some .electionTimedOut | _ => none)
  == ("rejected", false)

/-- Node 0 waits for a vote that stays away, and nothing is left to process. -/
def waitingState : State :=
  { nodes := [{ peers := [0, 1], election := .inProgress, round := 2, voted := some [0] },
      { peers := [0, 1], election := .lost, writer := some 0 }],
    parts := [[0, 1]], views := [[0, 1], [0, 1]], budget := b7 }
def timeoutTrace (os : List (Obs (Option String))) : Trace :=
  { nodes := 2, attrs := 1, protocol := "5", seqs := [os.map ({ t := 0, obs := · }), [], []] }
def timeoutVerdict (os : List (Obs (Option String))) (start : State := waitingState) :
    String × Bool :=
  let tr := timeoutTrace os
  match search (validator tr) start tr.start.2 1000 with
  | .accepted w _ => ("accepted", checkWitness (validator tr) start tr.start.2 w)
  | .rejected .. => ("rejected", false)
  | .inconclusive .. => ("inconclusive", false)
-- The election's timeout makes it the winner; it cannot win without saying so.
#guard timeoutVerdict [.electionTimedOut, .won, .syncTo none, .sent none .syncResponse (some .won)]
  == ("accepted", true)
#guard timeoutVerdict [.won, .syncTo none] == ("rejected", false)
#guard timeoutVerdict [.electionTimedOut, .syncTo none] == ("rejected", false)

-- A node whose election waits only for a peer that left says that it checks the election again, and
-- wins; it does not win without saying so.
def leaving : State := waitingState.setNode 0
  { peers := [0, 1], protocolPeers := [0, 1], election := .inProgress, round := 2, voted := some [0],
    inbox := [.lost 1] }
#guard timeoutVerdict [.peer 1 false, .lostVoter 1, .won, .syncTo none, .sent none .syncResponse (some .won)]
  leaving == ("accepted", true)
#guard timeoutVerdict [.peer 1 false, .won, .syncTo none, .sent none .syncResponse (some .won)] leaving
  == ("rejected", false)
#guard timeoutVerdict [.peer 1 false, .lostVoter 0, .won, .syncTo none, .sent none .syncResponse (some .won)]
  leaving == ("rejected", false)

-- The writer left: the node starts an election, and the second time that it hears of the peer it
-- checks that one.
def writerLeaving : State := waitingState.setNode 0
  { peers := [0, 1], protocolPeers := [0, 1], election := .lost, writer := some 1,
    inbox := [.lost 1] }
#guard timeoutVerdict [.peer 1 false, .lostWriter 1, .electionStarted, .sent none .vote none,
  .voteStarted 1, .lostVoter 1] writerLeaving == ("accepted", true)
#guard timeoutVerdict [.peer 1 false, .lostWriter 1, .electionStarted, .sent none .vote none,
  .voteStarted 1, .won] writerLeaving == ("rejected", false)
#guard timeoutVerdict [.peer 1 false, .lostVoter 1, .lostWriter 1, .electionStarted,
  .sent none .vote none, .voteStarted 1] writerLeaving == ("rejected", false)

-- Another peer has yet to vote: the node says after each check how many votes it waits for.
def oneOfTwoLeaving : State :=
  { waitingState with
    nodes := [{ peers := [0, 1, 2], protocolPeers := [0, 1, 2], election := .inProgress, round := 2,
                voted := some [0], inbox := [.lost 1] },
      { peers := [0, 1, 2], election := .lost, writer := some 0 },
      { peers := [0, 1, 2], election := .lost, writer := some 0 }],
    parts := [[0, 1, 2]], views := [[0, 1, 2], [0, 1, 2], [0, 1, 2]] }
def oneOfTwoVerdict (os : List (Obs (Option String))) : String × Bool :=
  let tr := { timeoutTrace os with nodes := 3, seqs := (timeoutTrace os).seqs ++ [[]] }
  match search (validator tr) oneOfTwoLeaving tr.start.2 1000 with
  | .accepted w _ => ("accepted", checkWitness (validator tr) oneOfTwoLeaving tr.start.2 w)
  | .rejected .. => ("rejected", false)
  | .inconclusive .. => ("inconclusive", false)
#guard oneOfTwoVerdict [.peer 1 false, .lostVoter 1, .waiting 1 2, .lostVoter 1, .waiting 1 2]
  == ("accepted", true)
#guard oneOfTwoVerdict [.peer 1 false, .waiting 1 2, .lostVoter 1, .waiting 1 2]
  == ("rejected", false)

-- The end of a write delay starts an election on a node that knows no writer.
def dampened : State := waitingState.setNode 0
  { peers := [0, 1], attrs := [1], delays := [(1, 2)], timers := [1] }
#guard timeoutVerdict [.electionStarted, .sent none .vote none, .voteStarted 1] dampened
  == ("accepted", true)
-- All it logs floats, so the monitor takes the lines in any order, and the search tries the step
-- whichever comes first.
#guard timeoutVerdict [.sent none .vote none, .electionStarted, .voteStarted 1] dampened
  == ("accepted", true)
#guard timeoutVerdict [.voteStarted 1, .sent none .vote none, .electionStarted] dampened
  == ("accepted", true)
#guard timeoutVerdict [.electionStarted, .sent none .vote none, .voteStarted 1] waitingState
  == ("rejected", false)

/-- Node 0 waits for node 1's confirmation, and node 1, the writer, has left (finding F-0002). -/
def abandoned : State :=
  { nodes := [{ status := .running, peers := [0, 1], protocolPeers := [0, 1], writer := some 1,
                waitlist := [{ key := 1, syncPoint := .cluster, request := 1 }],
                expected := [{ callid := 1, respondents := [1], request := 1 }],
                values := [⟨1, 1, { current := some 7, fromPeer := true }⟩], inbox := [.lost 1] },
      { status := .down }],
    parts := [[0]], views := [[0]], budget := b7 }
-- The step that crashes the manager shows what it logged before that, and nothing after: not
-- the removal of the peer's values, nor a second round of the same.
def lastLines : List (Obs (Option String)) :=
  [.peer 1 false, .lostWriter 1, .electionStarted, .sent none .vote none, .voteStarted 1]
#guard timeoutVerdict lastLines abandoned == ("accepted", true)
#guard timeoutVerdict (lastLines.take 1) abandoned == ("rejected", false)
#guard timeoutVerdict (lastLines ++ [.set 1 1 (some "v7") none 1]) abandoned == ("rejected", false)

/-- Node 0 waits for node 1's confirmation, which stays away. -/
def unconfirmed : State :=
  { abandoned with
    nodes := abandoned.nodes.modify 0 ({ · with inbox := [] }), budget := { b7 with giveUps := 1 } }
-- The client gives up waiting, or the confirmation timer answers it, and it then leaves the
-- waitlist as well.
def gone (o : List (Obs (Option String))) : String × Bool :=
  let tr := timeoutTrace o
  match search (validator tr) unconfirmed { tr.start.2 with reqs := [(1, 1)] } 1000 with
  | .accepted .. => ("accepted", true)
  | _ => ("rejected", false)
#guard gone [.gaveUp 0] == ("accepted", true)
#guard gone [.timedOut 1, .gaveUp 0] == ("accepted", true)
#guard gone [.timedOut 1, .gaveUp 1] == ("rejected", false)
-- A client that gave up got no answer; one whose timer expired got a failure.
#guard (gen b7 unconfirmed (.giveUp 0 1)).map (·.1.acks) == [[]]
#guard (gen b7 unconfirmed (.timeout 0 1)).map (·.1.acks) == [[(1, false)]]

-- The rank of the search: of two votes waiting to be ordered, the one that every node shows
-- arriving next ranks 2, the other 0; a transition that is not an ordering ranks 1.
def twoVotes : State :=
  let s := initial { nodes := 2 }
  (s.setNode 0 { s.node 0 with outbox := [(none, .vote 1)] }).setNode 1
    { s.node 1 with outbox := [(none, .vote 1)] }
def votesTrace : Trace :=
  { nodes := 2, attrs := 0, protocol := "5",
    seqs := [[{ t := 1, obs := .delivered 1 .vote }, { t := 2, obs := .delivered 0 .vote }],
             [{ t := 1, obs := .delivered 1 .vote }, { t := 2, obs := .delivered 0 .vote }], []] }
def rankOf (s : State) (k : Kind) : List Nat :=
  (gen { nodes := 2 } s k).map fun (e, t) => votesTrace.start.2.rank votesTrace s e t
#guard rankOf twoVotes (.order 1) == [2]
#guard rankOf twoVotes (.order 0) == [0]
-- Once node 1's vote is in the inboxes, node 0's comes next.
#guard rankOf (twoVotes.order 1) (.order 0) == [2]
#guard (rankOf (twoVotes.order 1) (.deliver 0)).all (· == 1)
#guard !(rankOf (twoVotes.order 1) (.deliver 0)).isEmpty
-- The validator ranks with it.
#guard (gen { nodes := 2 } twoVotes (.order 1) ++ gen { nodes := 2 } twoVotes (.order 0)).map
  (fun (e, t) => (validator votesTrace).rank votesTrace.start.2 twoVotes e t) == [2, 0]
-- A peer's change that comes first in a node's trace is not a message: ordering ranks 0.
def peerTrace : Trace :=
  withSeq votesTrace 1 fun os => { t := 0, obs := .peer 0 true } :: os
#guard (gen { nodes := 2 } twoVotes (.order 1)).map
  (fun (e, t) => peerTrace.start.2.rank peerTrace twoVotes e t) == [0]
-- A message to node 1 that node 1 does not show arriving next ranks 0, and one to a node
-- outside the part, which reaches no inbox, ranks 2.
def direct (dest : NodeId) : State :=
  twoVotes.setNode 0 { twoVotes.node 0 with outbox := [(some dest, .vote 1)] }
#guard (gen { nodes := 2 } (direct 1) (.order 0)).map
  (fun (e, t) => votesTrace.start.2.rank votesTrace (direct 1) e t) == [0]
#guard (gen { nodes := 2 } { direct 1 with parts := [[0], [1]] } (.order 0)).map
  (fun (e, t) => votesTrace.start.2.rank votesTrace { direct 1 with parts := [[0], [1]] } e t)
  == [2]
-- The rank orders the search only: the verdicts are those of a search that ranks every
-- transition alike.
def verdictUnranked (tr : Trace) : String :=
  let (s, c) := tr.start
  match search { validator tr with rank := fun _ _ _ _ => 0 } s c 100000 with
  | .accepted .. => "accepted"
  | .rejected .. => "rejected"
  | .inconclusive .. => "inconclusive"
def rankCases : List Trace :=
  [tr2, tr3, tr4, tr5, tr6, tr7, tr8,
   withSeq tr6 0 (fun os => os.filter (·.obs != .delay 1 3)),
   withSeq tr7 0 (fun os => os.reverse)]
#guard rankCases.all fun tr => (verdict tr).1 == verdictUnranked tr
#guard (rankCases.map fun tr => (verdict tr).1) ==
  ["accepted", "accepted", "accepted", "accepted", "accepted", "accepted", "accepted",
   "rejected", "rejected"]

/-- A step with undefined behaviour (F-0002): node 1's client waits for the cluster sync point,
node 0's manager is killed before it confirms, and node 1 fails as it processes the loss. Its
process stays in the group while node 0's manager starts again, which sees node 1 join, then
leave as the failed process exits. -/
def b9 : Bounds := { nodes := 2, clientOps := 1, daemonCrash := 1 }
def run9 : List (List (Nat × Obs (Option Val))) := follow b9 (initialDown b9)
  (aloneSteps ++ joinSteps ++
   [(· matches .update 1 1 1 (some _) (some .cluster)), (· matches .deliver 1),
    (· matches .daemonCrash 0), (· matches .deliver 1), (· matches .deliver 1),
    (· matches .boot 0 [1]), (· matches .exit 1), (· matches .connect 0), (· matches .start 0),
    (· matches .deliver 0), (· matches .deliver 0)])
def tr9 : Trace := traceOf b9 run9

#guard run9.length == 28
#guard (tr9.seqs.getD 1 []).getLast?.map (·.obs) == some (.voteStarted 1)
#guard (((tr9.seqs.getD 0 []).filter (·.obs matches .peer 1 _)).map (·.obs)).reverse.take 2 ==
  [.peer 1 false, .peer 1 true]
#guard (tr9.seqs.getD 0 []).any fun o => o.obs == .peer 1 true && o.t ≥ 200
#guard verdict tr9 == ("accepted", true)
-- The failed manager takes no further step: nothing it logs after it is explained.
#guard verdict (withSeq tr9 1 fun os => os ++ [{ t := 1000, obs := .peer 0 true }])
  == ("rejected", false)
-- Node 0's new manager, which starts with node 1 in the group, cannot see it leave without
-- seeing it join first.
#guard verdict (withSeq tr9 0 fun os => os.filter fun o => !(o.obs == .peer 1 true && o.t ≥ 200))
  == ("rejected", false)

/-- Node 1's manager is killed as it connects: the step logs that it sends its protocol version
to itself and queues the message (at 90 ms); the kill begins at 100 ms. -/
def b10 : Bounds := { nodes := 2, daemonCrash := 1 }
def run10 : List (List (Nat × Obs (Option Val))) := follow b10 (initialDown b10)
  (aloneSteps ++ [(· matches .boot 1 [0]), (· matches .deliver 0), (· matches .connect 1),
   (· matches .daemonCrash 1), (· matches .deliver 0)])
def tr10 : Trace := traceOf b10 run10
/-- Without the line of the queueing, as when the kill came between the two lines. -/
def tr10cut : Trace := withSeq tr10 1 fun os => os.filter fun o => !(o.obs matches .sent ..)

#guard (tr10.seqs.getD 1 []).map (fun o => (o.t, o.obs)) ==
  [(90, .protocolTo (some 1)), (90, .sent (some 1) .update (some .none))]
#guard (tr10.seqs.getD 2 []).map (fun o => (o.t, o.obs)) == [(100, .daemonCrash 1)]
#guard verdict tr10 == ("accepted", true)
-- The step is cut off by the kill.
#guard verdict tr10cut == ("accepted", true)
-- Not without the kill to come, nor when the node logs more before it.
#guard verdict (withSeq (withSeq tr10cut 2 fun _ => []) 0 fun os =>
  os.filter (·.obs != .peer 1 false)) == ("rejected", false)
#guard verdict (withSeq tr10cut 1 fun os => os ++ [{ t := 95, obs := .peer 0 true }])
  == ("rejected", false)
-- Nor when the kill had ended before the line it is to cut off.
#guard verdict (withSeq tr10cut 1 fun os => os.map fun o => { o with t := 102 })
  == ("rejected", false)
-- Nor by an attribute manager that stops by itself, from its main loop.
#guard verdict (withSeq tr10cut 2 fun os => os.map ({ · with stopped := true })) == ("rejected", false)
/-- `tr10cut` with the kill, and what node 0 logs from then on, `d` ms later. -/
def tr10late (d : Nat) : Trace :=
  withSeq (withSeq tr10cut 2 fun os => os.map fun o => { o with t := o.t + d }) 0 fun os =>
    os.map fun o => if o.t ≥ 100 then { o with t := o.t + d } else o
#guard verdict (tr10late 0) == ("accepted", true)
-- The kill may come up to a second (`cutWindow`) after the last line it cut off.
#guard verdict (tr10late 900) == ("accepted", true)
#guard verdict (tr10late 1000) == ("rejected", false)

/-! ## A step cut off within a run of values -/

/-- Node 0, whose client set attribute 3 for it, has the sync response of the writer, node 1, in its
inbox: two values it does not have, another one for its own value, and one it has already. -/
def syncing : State :=
  let value (a h v : Nat) : ValueXml := { attr := a, host := h, value := some v }
  { nodes := [{ peers := [0, 1], attrs := [3, 4], writer := some 1,
                values := [⟨3, 0, { current := some 1, fromPeer := false }⟩,
                  ⟨4, 1, { current := some 2, fromPeer := true }⟩],
                inbox := [.msg 1 (.syncResponse [value 1 1 1, value 2 1 2, value 3 0 2, value 4 1 2]
                  true) false] },
              { peers := [0, 1], election := .won, writer := some 1 }],
    parts := [[0, 1]], views := [[0, 1], [0, 1]],
    budget := { nodes := 2, attrs := 4, clientOps := 0, daemonCrash := 1 } }
/-- The trace of node 0 logging `os` at 0 ms, when its manager is killed at `t` ms. -/
def killedTrace (os : List (Obs (Option String))) (t : Nat := 5) (stopped := false) : Trace :=
  { nodes := 2, attrs := 4, protocol := "5",
    seqs := [os.map ({ t := 0, obs := · }), [], [{ t, obs := .daemonCrash 0, stopped }]] }
/-- The verdict on that trace from state `s`, the values 1 and 2 being `v1` and `v2`. -/
def killed (s : State) (tr : Trace) : String :=
  let c := { tr.start.2 with labels := [(protocolVersion, "5"), (1, "v1"), (2, "v2")] }
  match search (validator tr) s c 1000 with
  | .accepted w _ => if checkWitness (validator tr) s c w then "accepted" else "replay-refused"
  | .rejected .. => "rejected"
  | .inconclusive .. => "inconclusive"
def arrival : Obs (Option String) := .delivered 1 .syncResponse
def first : Obs (Option String) := .set 1 1 none (some "v1") 1
def second : Obs (Option String) := .set 2 1 none (some "v2") 1
def own : List (Obs (Option String)) := [.kept 3 0 (some "v1") (some "v2") 1,
  .sent none .update (some .none)]
def unchanged : Obs (Option String) := .same 4 1 (some "v2") 1
-- The whole step, its values in another order than the model's.
#guard killed syncing (killedTrace ([arrival, unchanged, second] ++ own ++
  [first, .processed .syncResponse 1])) == "accepted"
-- The kill cuts the step off after any of its values, whichever the hash table gave first.
#guard [[arrival, first], [arrival, second], [arrival, unchanged], [arrival, second, first],
  arrival :: own, arrival :: own.take 1, [arrival, unchanged] ++ own ++ [second]].all
    (fun os => killed syncing (killedTrace os) == "accepted")
-- Not after a value the step does not set, a line twice, another value than the message's, a
-- message without what makes the node send it, what comes after the values without all of them, or
-- other values when the broadcast of the node's own is missing.
#guard [[arrival, .set 2 0 none (some "v2") 1], [arrival, second, second],
  [arrival, .set 2 1 none (some "v1") 1], [arrival, .sent none .update none],
  [arrival, .electionStarted], [arrival, second, .processed .syncResponse 1],
  [arrival, own.head (by decide), first, second, unchanged]].all
    (fun os => killed syncing (killedTrace os) == "rejected")
-- Nor when the node logs more before the kill, when the kill comes more than `cutWindow` later, or
-- when the manager stops by itself.
#guard killed syncing (killedTrace [arrival, second, .won]) == "rejected"
#guard killed syncing (killedTrace [arrival, second] 1000) == "accepted"
#guard killed syncing (killedTrace [arrival, second] 1001) == "rejected"
#guard killed syncing (killedTrace [arrival, second] (stopped := true)) == "rejected"
-- Nor without the kill.
#guard killed syncing { killedTrace [arrival, second] with
  seqs := [[arrival, second].map ({ t := 0, obs := · }), [], []] } == "rejected"

/-- The same, but node 0 knows no writer, and node 1 does not say it is: the first value that
changes starts an election. -/
def electing : State := syncing.setNode 0
  { syncing.node 0 with
    writer := none,
    inbox := [.msg 1 (.syncResponse [{ attr := 1, host := 1, value := some 1 },
      { attr := 2, host := 1, value := some 2 }, { attr := 4, host := 1, value := some 2 }] false)
        false] }
def election : List (Obs (Option String)) := [.electionStarted, .sent none .vote none, .voteStarted 1]
#guard killed electing (killedTrace ([arrival, unchanged, second] ++ election ++
  [first, .processed .syncResponse 1])) == "accepted"
#guard ([1, 2, 3].map fun k => [arrival, second] ++ election.take k).all
  (fun os => killed electing (killedTrace os) == "accepted")
#guard killed electing (killedTrace ([arrival, second] ++ election ++ [unchanged])) == "accepted"
-- The election comes after a value that changed, with its start, its vote and its round together.
#guard [[arrival, .electionStarted], [arrival, unchanged, .electionStarted],
  [arrival, .electionStarted, second], [arrival, second, .sent none .vote none],
  [arrival, second, .voteStarted 1], [arrival, second, .electionStarted, .voteStarted 1],
  [arrival, second, .electionStarted, first, unchanged]].all (fun os => killed electing (killedTrace os) == "rejected")

/-- The same as `syncing`, but node 0 is a writer too: it votes again before it takes the values. -/
def won : State := syncing.setNode 0 { syncing.node 0 with election := .won, writer := some 0 }
def again : List (Obs (Option String)) := [.otherWriter 1, .sent none .vote none, .voteStarted 1]
#guard ([1, 2, 3].map (again.take ·) ++ [again ++ [second]]).all
  (fun os => killed won (killedTrace (arrival :: os)) == "accepted")
#guard [[.otherWriter 1, second], [.otherWriter 1, .voteStarted 1],
  [.otherWriter 1, first, second, unchanged], again.take 2 ++ [second]].all
    (fun os => killed won (killedTrace (arrival :: os)) == "rejected")

-- The peer is compared for a value of the node's own that it kept.
#guard killed syncing (killedTrace [arrival, .kept 3 0 (some "v1") (some "v2") 0]) == "rejected"
-- The broadcast of it carries the state of the election, also in a step cut off.
#guard ([none, some .none, some .inProgress].map fun e => killed syncing (killedTrace
  [arrival, .kept 3 0 (some "v1") (some "v2") 1, .sent none .update e])) ==
  ["accepted", "accepted", "rejected"]

/-- As `electing`, but node 0 also has a value of its own that differs: the broadcast of it carries
the state before the election or after its start, by the order of the hash table. -/
def electingOwn : State := electing.setNode 0
  { electing.node 0 with
    values := [⟨3, 0, { current := some 1, fromPeer := false }⟩],
    inbox := [.msg 1 (.syncResponse [{ attr := 1, host := 1, value := some 1 },
      { attr := 3, host := 0, value := some 2 }] false) false] }
def ownIn (e : Election) : List (Obs (Option String)) :=
  [.kept 3 0 (some "v1") (some "v2") 1, .sent none .update (some e)]
#guard killed electingOwn (killedTrace (arrival :: ownIn .none ++ first :: election ++
  [.processed .syncResponse 1])) == "accepted"
#guard killed electingOwn (killedTrace (arrival :: first :: election ++ ownIn .inProgress ++
  [.processed .syncResponse 1])) == "accepted"
-- Also when the step is cut off, before the election or after it.
#guard killed electingOwn (killedTrace (arrival :: ownIn .none)) == "accepted"
#guard killed electingOwn (killedTrace (arrival :: first :: election ++ ownIn .inProgress))
  == "accepted"

-- Where a run has messages of the same kind in several states, one that the trace shows in full is
-- not taken for another, whichever comes first.
def bag (mine : List Election) (theirs : List (Option Election)) : Bool :=
  (tr2.start.2.matchBag (mine.map (.sent none .update <| some ·))
    (theirs.map (.sent none .update ·))).isSome
#guard bag [.lost, .won] [none, some .lost] && bag [.lost, .won] [none, some .won] &&
  bag [.lost, .won] [some .won, none] && bag [.lost, .won] [none, none]
#guard !bag [.lost, .won] [none, some .inProgress] && !bag [.lost, .won] [some .won, some .won]

/-- Node 0 has two values of its own that differ from the writer's: it broadcasts each. -/
def owning : State := syncing.setNode 0
  { syncing.node 0 with
    values := [⟨3, 0, { current := some 1, fromPeer := false }⟩,
               ⟨4, 0, { current := some 1, fromPeer := false }⟩],
    inbox := [.msg 1 (.syncResponse [{ attr := 3, host := 0, value := some 2 },
      { attr := 4, host := 0, value := some 2 }] true) false] }
def own4sent : Obs (Option String) := .sent none .update (some .none)
def own4 : Obs (Option String) := .kept 4 0 (some "v1") (some "v2") 1
#guard killed owning (killedTrace (arrival :: own4 :: own4sent :: own)) == "accepted"
#guard [[arrival, own4, own4sent, own4sent],
  [arrival, own4] ++ own].all (fun os => killed owning (killedTrace os) == "rejected")

/-- The response changes the write delay of attribute 4 with its value. -/
def delaying : State := syncing.setNode 0
  { syncing.node 0 with
    inbox := [.msg 1 (.syncResponse [{ attr := 1, host := 1, value := some 1 },
      { attr := 4, host := 1, value := some 1, delay := 5 }] true) false] }
def changed4 : List (Obs (Option String)) := [.delay 4 5, .set 4 1 (some "v2") (some "v1") 1]
#guard [[arrival, .delay 4 5], arrival :: changed4, arrival :: changed4 ++ [first]].all
  (fun os => killed delaying (killedTrace os) == "accepted")
#guard [[arrival, changed4.getLast (by decide)], [arrival, changed4.getLast (by decide), first]].all
  (fun os => killed delaying (killedTrace os) == "rejected")

/-- Node 0 holds a value of its own that the writer's sync response does not have: it broadcasts it
after all the values of the message. -/
def unseen : State := electing.setNode 0
  { electing.node 0 with
    writer := some 1, values := [⟨3, 0, { current := some 1, fromPeer := false }⟩],
    inbox := [.msg 1 (.syncResponse [{ attr := 1, host := 1, value := some 1 },
      { attr := 2, host := 1, value := some 2 }] true) false] }
#guard killed unseen (killedTrace [arrival, second, first, .sent none .syncResponse (some .none)]) == "accepted"
#guard killed unseen (killedTrace [arrival, second, .sent none .syncResponse (some .none)]) == "rejected"

/-! ## The search's guide -/

/-- `checkGuide` on a trace, from its start or from `start`. -/
def guideOf (tr : Trace) (start : State := tr.start.1) (v := validator tr) :
    GuideCheck State Kind Config :=
  checkGuide v (·.ctorIdx) start tr.start.2 100000

/-- Two nodes in one part, then `steps`. -/
def then2 (b : Bounds) (steps : List (Kind → Bool)) : Trace :=
  traceOf b (follow b (initialDown b) (aloneSteps ++ joinSteps ++ steps))
/-- The membership splits, both nodes see the other leave, and the parts merge. -/
def trSplit : Trace := then2 { nodes := 2, partition := 1 }
  [(· matches .partition ..), (· matches .deliver 0), (· matches .deliver 1), (· matches .merge ..),
   (· matches .deliver 0), (· matches .deliver 1)]
/-- Node 1 hangs, node 0 sees it leave, and node 1 goes on alone. -/
def trHang : Trace := then2 { nodes := 2, hang := 1 }
  [(· matches .hang 1), (· matches .deliver 0), (· matches .resume 1), (· matches .deliver 1)]
/-- Node 1 crashes with its manager. -/
def trCrash : Trace := then2 { nodes := 2, crashReboot := 1 }
  [(· matches .crash 1), (· matches .deliver 0)]
/-- The confirmations that node 1's client waits for stay away until the timer expires. -/
def trTimeout : Trace := then2 b2
  [(· matches .update 1 1 1 (some _) (some .cluster)), (· matches .timeout 1 _)]
#guard [trSplit, trHang, trCrash, trTimeout].map (fun tr => (tr.seqs.map (·.length)).sum) ==
  [62, 54, 47, 49]
#guard [trSplit, trHang, trCrash, trTimeout].all (verdict · == ("accepted", true))

/-- Traces with a query at the end, and with a kill of a manager that is down. -/
def skipping : List Trace :=
  [withSeq tr2 1 fun os => os ++ [{ t := 1000, obs := .query 1 none [(0, some "v1")] }],
   withSeq tr10 2 fun os => os ++ [{ t := 1000, obs := .daemonCrash 1 }]]
-- The check follows the skips: it reaches more than without them.
#guard skipping.all fun tr =>
  (guideOf tr (v := { validator tr with skip := fun _ _ => [] })).configs < (guideOf tr).configs

/-- The checks of the guide: the traces above, and those that start from a state of their own. -/
def guideChecks : List (GuideCheck State Kind Config) :=
  (skipping ++ [tr2, tr3, tr4, tr5, tr6, tr7, tr8, tr9, tr10, tr10cut, trSplit, trHang, trCrash, trTimeout,
    withSeq tr7 0 List.reverse]).map (guideOf ·) ++
  [guideOf (timeoutTrace [.electionTimedOut, .won, .syncTo none, .sent none .syncResponse (some .won)])
      waitingState,
    guideOf (timeoutTrace [.electionStarted, .sent none .vote none, .voteStarted 1]) dampened,
    guideOf (timeoutTrace [.sent none .vote none, .electionStarted, .voteStarted 1]) dampened,
    guideOf (killedTrace [arrival, second]) syncing,
    guideOf (killedTrace ([arrival, second] ++ election.take 2)) electing,
    guideOf (killedTrace (arrival :: first :: election ++ ownIn .inProgress)) electingOwn]
-- At every configuration that the search can reach, whether it leads to an acceptance or not, the
-- guide names every kind of event that the monitor allows, and none that the replay refuses. And
-- the check says something about every kind of event: each has a transition that the monitor
-- allows in one of the traces. (One command, as each evaluates the checks anew.)
#guard
  let checks := guideChecks
  checks.all (fun r => r.complete && r.gaps.isEmpty) &&
    (List.range 19).all fun i => checks.any (·.allowed.any (·.ctorIdx == i))
example (k : Kind) : k.ctorIdx < 19 := by cases k <;> simp [Kind.ctorIdx]
-- It finds a guide that leaves out a kind, one that names a kind the replay refuses,
-- and does not call a check complete that reached its limit.
def withGuide (f : List Kind → List Kind) : Validator State Kind Event Config :=
  { validator tr2 with guide := fun c s => f ((validator tr2).guide c s) }
#guard ((guideOf tr2 (v := withGuide (·.filter (!· matches .deliver 1)))).gaps.map (·.1)).eraseDups ==
  [.deliver 1]
#guard ((guideOf tr2 (v := { validator tr2 with enabled := fun _ k => !(k matches .connect _) })).gaps.map
  (·.1)).eraseDups.length == 2
-- So does the check along a witness, at the configurations it looks at: the first deliveries of
-- node 1 come late in the run.
def alongGaps (every : Nat) (v : Validator State Kind Event Config) : List Kind :=
  match search (validator tr2) tr2.start.1 tr2.start.2 100000 with
  | .accepted w _ => v.guideGapsAlong every 0 tr2.start.1 tr2.start.2 w
  | _ => []
#guard (alongGaps 1 (withGuide (·.filter (!· matches .deliver 1)))).eraseDups == [.deliver 1]
#guard alongGaps 1000 (withGuide (·.filter (!· matches .deliver 1))) == []
-- With a guide that names nothing, there are gaps all along: a wider stride sees fewer.
#guard ([1, 2, 3, 1000].map fun n => (alongGaps n (withGuide fun _ => [])).length) == [60, 32, 19, 2]
#guard alongGaps 1000 (withGuide (·.filter (!· matches .boot ..))) == [.boot 0 [], .boot 1 []]
#guard alongGaps 1 (validator tr2) == []
#guard !(checkGuide (validator tr2) (·.ctorIdx) tr2.start.1 tr2.start.2 10).complete

/-! ## Properties judged on the run of a witness -/

/-- What `Validator.judge` says of the properties `ps` on the run found for a trace: for each its
name, how often it applied and was violated, and after how many moves first. -/
def judgedOf (tr : Trace) (ps : List (PcmkVerif.Model.Explore.Property State Event)) (start : State := tr.start.1) :
    List (String × Nat × Nat × Option Nat) :=
  match search (validator tr) start tr.start.2 100000 with
  | .accepted w _ => ((validator tr).judge ps start tr.start.2 w).map fun j =>
      (j.name, j.checked, j.violated, j.first.map (·.1))
  | _ => []
-- Every state counts, the first one too, and every step, but no skip; the first violation is
-- where it comes: node 1 boots at the 12th move and connects at the 15th.
def counting : List (PcmkVerif.Model.Explore.Property State Event) :=
  [{ name := "all" }, { name := "steps", applies := fun _ => false, stepApplies := fun _ _ _ => true },
   { name := "never", state := fun _ => false },
   { name := "apart", state := fun s => !(s.running 0 && s.running 1) },
   { name := "no-boot-1", step := fun _ e _ => !(e.action matches .boot 1 _),
     applies := fun _ => false, stepApplies := fun _ e _ => e.action matches .boot .. }]
#guard judgedOf tr2 counting ==
  [("all", 30, 0, none), ("steps", 29, 0, none), ("never", 30, 30, some 0), ("apart", 30, 15, some 15),
   ("no-boot-1", 2, 1, some 12)]
#guard judgedOf (skipping.getD 0 tr10) counting == judgedOf tr2 counting
#guard (judgedOf tr2 properties).all (·.2.2.1 == 0) && (judgedOf tr2 properties).head? ==
  some ("agreement", 4, 0, none)

/-- The run of `PcmkVerif.Proofs.Attrd.election_sync_overwrites` (F-0007), in which the writer's
synchronization after its election overwrites a newer value on the other node. -/
def bOver : Bounds := { nodes := 2, clientOps := 2, daemonCrash := 1 }
def stepsOver (last : Nat) : List ((Kind → Bool) × Nat) :=
  let first (p : Kind → Bool) : (Kind → Bool) × Nat := (p, 0)
  let d (n : Nat) (i : Nat := 0) : (Kind → Bool) × Nat := (fun k => match k with
    | .deliver m => m == n | _ => false, i)
  let update (v : Val) : (Kind → Bool) × Nat :=
    (fun k => match k with | .update 0 1 0 (some v') none => v' == v | _ => false, 0)
  ([update 1, d 0, d 1, first (· matches .daemonCrash 1), first (· matches .boot 1 [0]),
    first (· matches .connect 1), first (· matches .start 1), d 0, d 0, d 1, d 1, d 1, d 0, d 0, d 0, d 1, d 1,
    d 1 1, update 2, d 0, d 0, d 0, d 0, d 0, d 1, d 1, d 1]).take last
def trOver (last : Nat) : Trace := traceOf bOver (followAt bOver (initial bOver) (stepsOver last))
-- It ends in disagreement, at its last step.
#guard (trOver 27).seqs.map (·.length) == [37, 41, 1]
#guard (judgedOf (trOver 27) properties (initial bOver)).filter (·.2.2.1 != 0) ==
  [("agreement", 3, 1, some 38)]
#guard (judgedOf (trOver 26) properties (initial bOver)).map (·.2.2.1) == [0, 0, 0, 0, 0]
