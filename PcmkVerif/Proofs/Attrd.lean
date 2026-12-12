-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Attrd
import PcmkVerif.Model.Attrd

/-!
# The attribute manager: the explored properties state the specification

The explorations of `PcmkVerif.Model.Attrd` check Boolean properties of the model's states
and steps. The theorems here show that each check, where it succeeds, establishes the
statement of `PcmkVerif.Spec.Attrd` it stands for, so that an explored claim about a check is
a claim about the specification. (The converse, that a violation the explorer reports
violates the statement, is not proved; a counterexample is read by hand before it becomes a
finding.)

Two last theorems concern findings. One shows the mechanism of F-0003: an update whose only
child is named `attrd_add_value_xml`, as `attrd_broadcast_value` sends it, leaves the
receiving node as it was. The other shows a run of the model that ends with the nodes
disagreeing, F-0007.
-/

namespace PcmkVerif.Proofs.Attrd

open PcmkVerif.Model.Attrd
open PcmkVerif.Spec.Attrd (Agreement Reflects WaitLocal WaitCluster WaitClusterStable)

/-- A request as the specification sees it. -/
def spec (r : Request) : Spec.Attrd.Request NodeId AttrId Val :=
  { id := r.id, attr := r.attr, host := r.host, value := r.value }

/-- An attribute that a node holds no entry for has no value there. -/
theorem query_none_of_not_key (s : State) (n : NodeId) (a : AttrId) (h : NodeId)
    (hk : (a, h) ∉ s.keys n) : s.query n a h = none := by
  unfold State.query findEntry
  cases hf : (s.node n).values.find? (fun e => e.attr = a && e.host = h) with
  | none => rfl
  | some e =>
    exfalso; apply hk
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    unfold State.keys
    exact List.mem_map.mpr ⟨e, hmem, by rw [hp.1, hp.2]⟩

/-- A successful agreement check means `Spec.Attrd.Agreement` among the running nodes. -/
theorem agreementB_sound (s : State) (hb : agreementB s = true) :
    Agreement (s.observe s.members) := by
  intro hs n hn m hm a h
  simp only [State.observe] at hs hn hm ⊢
  unfold agreementB at hb
  simp only [hs, Bool.not_true, Bool.false_or, List.all_eq_true] at hb
  have hnm := hb n hn m hm
  by_cases hk : (a, h) ∈ s.keys n ++ s.keys m
  · exact beq_iff_eq.mp (hnm (a, h) hk)
  · simp only [List.mem_append, not_or] at hk
    rw [query_none_of_not_key s n a h hk.1, query_none_of_not_key s m a h hk.2]

/-- A successful `reflectsB` means `Spec.Attrd.Reflects`. -/
theorem reflectsB_sound (s : State) (r : Request) (answer : Option Val)
    (hb : reflectsB s r answer = true) : Reflects s.specRequests (spec r) answer := by
  unfold reflectsB at hb
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hb
  rcases hb with h | ⟨r', hr', ⟨⟨hid, ha⟩, hh⟩, hv⟩
  · exact Or.inl h
  · refine Or.inr ⟨spec r', ?_, hid, ?_, ?_, hv⟩
    · exact List.mem_map.mpr ⟨r', hr', rfl⟩
    · simpa [spec] using ha
    · simpa [spec] using hh

/-- A successful check of `--wait=local` at a step means `Spec.Attrd.WaitLocal` after the
step for every request that sets a value of a client that the step answered with success. -/
theorem waitB_local_sound (e : Event) (t : State) (hb : waitB .local e t = true)
    (id : Nat) (hack : (id, true) ∈ e.acks) (r : Request)
    (hr : t.requests.find? (·.id = id) = some r) (hd : r.delay = false)
    (hw : r.wait = some .local) :
    WaitLocal (t.observe t.members) t.specRequests (spec r) r.origin := by
  unfold waitB at hb
  have := (List.all_eq_true.mp hb) (id, true) hack
  have hne : ((some .local : Option SyncPoint) != some .local) = false := rfl
  simp only [hr, hw, hd, hne, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ite_false] at this
  exact reflectsB_sound t r _ this

/-- A successful check of `--wait=cluster` at a step means `Spec.Attrd.WaitCluster` after
the step, among the running nodes of the client's node's part, for every request that sets
a value of a client that the step answered with success. -/
theorem waitB_cluster_sound (e : Event) (t : State) (hb : waitB .cluster e t = true)
    (id : Nat) (hack : (id, true) ∈ e.acks) (r : Request)
    (hr : t.requests.find? (·.id = id) = some r) (hd : r.delay = false)
    (hw : r.wait = some .cluster) :
    WaitCluster (t.observe ((t.partOf r.origin).filter t.running)) t.specRequests (spec r) := by
  unfold waitB at hb
  have := (List.all_eq_true.mp hb) (id, true) hack
  have hne : (some SyncPoint.cluster != some SyncPoint.cluster) = false := rfl
  simp only [hr, hw, hd, Bool.not_true, Bool.false_or, hne, Bool.false_eq_true, ite_false,
    List.all_eq_true] at this
  intro n hn
  exact reflectsB_sound t r _ (this n hn)

/-- A successful check of the weaker guarantee of `--wait=cluster` at a step means
`Spec.Attrd.WaitClusterStable` after the step, among the running nodes of the client's
node's part, with the stable nodes the model keeps (`Request.stable`), for every request
that sets a value of a client that the step answered with success. -/
theorem waitStableB_sound (e : Event) (t : State) (hb : waitStableB e t = true)
    (id : Nat) (hack : (id, true) ∈ e.acks) (r : Request)
    (hr : t.requests.find? (·.id = id) = some r) (hd : r.delay = false)
    (hw : r.wait = some .cluster) :
    WaitClusterStable (t.observe ((t.partOf r.origin).filter t.running)) t.specRequests
      (spec r) (· ∈ r.stable) := by
  unfold waitStableB at hb
  have := (List.all_eq_true.mp hb) (id, true) hack
  intro hh n hn hs
  have hne : (some SyncPoint.cluster != some SyncPoint.cluster) = false := rfl
  have hhost : r.stable.contains r.host = true := List.elem_iff.mpr hh
  have hn' : r.stable.contains n = true := List.elem_iff.mpr hs
  simp only [hr, hw, hd, Bool.not_true, Bool.false_or, hne, hhost, Bool.false_eq_true, ite_false,
    List.all_eq_true] at this
  have := this n hn
  simp only [hn', Bool.not_true, Bool.false_or] at this
  exact reflectsB_sound t r _ this

/-- Finding F-0003: the update that `attrd_broadcast_value` sends, with its value in a child
named `attrd_add_value_xml`, changes nothing on the node that receives it, whatever its
state, and makes it send nothing and answer no client. -/
theorem broadcast_value_ignored (self peer : NodeId) (node : Node) (v : ValueXml)
    (writer : Bool) :
    runOn self node (peerMessage peer
      (.update (.children [("attrd_add_value_xml", v)]) none none false writer)) =
      (node, {}) := by
  rfl

/-- State `u` is reachable from state `s` by steps of the model within `b`. -/
inductive Reaches (b : Bounds) : State → State → Prop where
  | refl (s : State) : Reaches b s s
  | step {s t u : State} (e : Event) : (e, t) ∈ next b s → Reaches b t u → Reaches b s u

/-- Put the messages the nodes sent in corosync's total order, the outbox of the least node
first, in at most `fuel` steps. -/
def flush (b : Bounds) : Nat → State → State
  | 0, s => s
  | fuel + 1, s => match (next b s).find? (fun (e, _) => e.action matches .order _) with
    | some (_, t) => flush b fuel t
    | none => s

theorem Reaches.trans {b : Bounds} {s t u : State} (h₁ : Reaches b s t) (h₂ : Reaches b t u) :
    Reaches b s u := by
  induction h₁ with
  | refl => exact h₂
  | step e he _ ih => exact .step e he (ih h₂)

theorem flush_reaches (b : Bounds) : ∀ (fuel : Nat) (s : State), Reaches b s (flush b fuel s)
  | 0, s => .refl s
  | fuel + 1, s => by
    simp only [flush]
    split
    · rename_i e t hf
      exact .step e (List.mem_of_find?_eq_some hf) (flush_reaches b fuel t)
    · exact .refl s

/-- Follow a run from `s`: at each step, the first event of `next` that passes the step's
test, after which corosync orders what was sent (`flush`, as many messages as one
step sends in the runs below). -/
def follow (b : Bounds) (s : State) : List (Event → Bool) → Option State
  | [] => some s
  | p :: ps => match (next b s).find? (fun (e, _) => p e) with
    | some (_, t) => follow b (flush b 8 t) ps
    | none => none

theorem follow_reaches (b : Bounds) (ps : List (Event → Bool)) :
    ∀ (s u : State), follow b s ps = some u → Reaches b s u := by
  induction ps with
  | nil => intro s u h; cases h; exact .refl s
  | cons p ps ih =>
    intro s u h
    simp only [follow] at h
    split at h
    · rename_i e t hf
      exact .step e (List.mem_of_find?_eq_some hf)
        ((flush_reaches b 8 t).trans (ih _ u h))
    · cases h

/-- Whether `s` is settled, has nodes 0 and 1 as members, and node 0 answers 2 and node 1
answers 1 for attribute 1 of node 0. -/
def disagrees (s : Option State) : Bool :=
  match s with
  | some t => t.settled && t.members.contains 0 && t.members.contains 1 &&
      t.query 0 1 0 == some 2 && t.query 1 1 0 == some 1
  | none => false

/-- The steps of the run of F-0007, with 2 nodes, 2 client requests and one crash of an
attribute manager: node 0 sets attribute 1 for itself to 1 and both nodes apply it; node 1's
attribute manager crashes, joins node 0's part again, connects and starts; node 0 removes
node 1's values, learns that node 1 joined and sends it every value; node 1 learns of node 0
and applies its own protocol messages, which start an election; node 0 processes node 1's
protocol messages and its vote, which it beats, and votes itself; node 1 applies node 0's
values, counts its own vote, loses to node 0's and says so; a client of node `m` sets the
value to 2; node 0 processes its own vote, the values node 1 sent back and node 1's no-vote,
and wins; and both nodes process everything that is left. -/
def overwriteSteps (m : NodeId) : List (Event → Bool) :=
  let update (n v : NodeId) : Event → Bool := fun e => match e.action with
    | .update n' 1 0 (some v') none => n' == n && v' == v | _ => false
  let deliver (n : NodeId) (choice := false) : Event → Bool := fun e => match e.action with
    | .deliver n' _ => n' == n && e.choice == choice | _ => false
  [update 0 1, deliver 0, deliver 1, (·.action matches .daemonCrash 1),
   (·.action matches .boot 1 [0]), (·.action matches .connect 1), (·.action matches .start 1),
   deliver 0, deliver 0, deliver 1, deliver 1, deliver 1,
   deliver 0, deliver 0, deliver 0, deliver 1, deliver 1, deliver 1 true, update m 2,
   deliver 0, deliver 0, deliver 0, deliver 0, deliver 0, deliver 1, deliver 1, deliver 1]

/-- The bounds of the run of F-0007. -/
def overwriteBounds : Bounds := { nodes := 2, clientOps := 2, daemonCrash := 1 }

/-- Finding F-0007: the run `overwriteSteps m` exists within 2 nodes, 2 client requests and
one crash of an attribute manager, whether the second update comes from the winner
(`m = 0`) or from the other node (`m = 1`). It ends in a settled state where node 0, the
writer, answers the second update's value 2 and node 1 the first update's value 1, so the
agreement of the specification fails. In the run, node 1 has applied the second update
before node 0's synchronization, which node 0 built when it won, before it had applied that
update. -/
theorem election_sync_overwrites (m : NodeId) (hm : m = 0 ∨ m = 1) :
    ∃ t, follow overwriteBounds (initial overwriteBounds) (overwriteSteps m) = some t ∧
      Reaches overwriteBounds (initial overwriteBounds) t ∧ t.settled = true ∧
      t.query 0 1 0 = some 2 ∧ t.query 1 1 0 = some 1 ∧
      ¬ Agreement (t.observe t.members) := by
  have key : disagrees (follow overwriteBounds (initial overwriteBounds)
      (overwriteSteps m)) = true := by
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  revert key
  cases hf : follow overwriteBounds (initial overwriteBounds) (overwriteSteps m) with
  | none => intro k; cases k
  | some t =>
    intro k
    simp only [disagrees, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at k
    obtain ⟨⟨⟨⟨hset, h0⟩, h1⟩, q0⟩, q1⟩ := k
    refine ⟨t, rfl, follow_reaches _ _ _ _ hf, hset, q0, q1, ?_⟩
    intro hagr
    have := hagr hset 0 h0 1 h1 1 0
    simp only [State.observe] at this
    rw [q0, q1] at this
    cases this

end PcmkVerif.Proofs.Attrd
