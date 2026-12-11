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

A last theorem shows the mechanism of finding F-0003: an update whose only child is named
`attrd_add_value_xml`, as `attrd_broadcast_value` sends it, leaves the receiving node as it
was.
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
step for every request of a client that the step answered with success. -/
theorem waitB_local_sound (e : Event) (t : State) (hb : waitB .local e t = true)
    (id : Nat) (hack : (id, true) ∈ e.acks) (r : Request)
    (hr : t.requests.find? (·.id = id) = some r) (hw : r.wait = some .local) :
    WaitLocal (t.observe t.members) t.specRequests (spec r) r.origin := by
  unfold waitB at hb
  have := (List.all_eq_true.mp hb) (id, true) hack
  simp only [hr, hw, Bool.not_true, Bool.false_or] at this
  exact reflectsB_sound t r _ this

/-- A successful check of `--wait=cluster` at a step means `Spec.Attrd.WaitCluster` after
the step, among the running nodes of the client's node's part, for every request of a client
that the step answered with success. -/
theorem waitB_cluster_sound (e : Event) (t : State) (hb : waitB .cluster e t = true)
    (id : Nat) (hack : (id, true) ∈ e.acks) (r : Request)
    (hr : t.requests.find? (·.id = id) = some r) (hw : r.wait = some .cluster) :
    WaitCluster (t.observe ((t.partOf r.origin).filter t.running)) t.specRequests (spec r) := by
  unfold waitB at hb
  have := (List.all_eq_true.mp hb) (id, true) hack
  have hne : (some SyncPoint.cluster != some SyncPoint.cluster) = false := rfl
  simp only [hr, hw, Bool.not_true, Bool.false_or, hne, Bool.false_eq_true, ite_false,
    List.all_eq_true] at this
  intro n hn
  exact reflectsB_sound t r _ (this n hn)

/-- A successful check of the weaker guarantee of `--wait=cluster` at a step means
`Spec.Attrd.WaitClusterStable` after the step, among the running nodes of the client's
node's part, with the stable nodes the model keeps (`Request.stable`), for every request of a
client that the step answered with success. -/
theorem waitStableB_sound (e : Event) (t : State) (hb : waitStableB e t = true)
    (id : Nat) (hack : (id, true) ∈ e.acks) (r : Request)
    (hr : t.requests.find? (·.id = id) = some r) (hw : r.wait = some .cluster) :
    WaitClusterStable (t.observe ((t.partOf r.origin).filter t.running)) t.specRequests
      (spec r) (· ∈ r.stable) := by
  unfold waitStableB at hb
  have := (List.all_eq_true.mp hb) (id, true) hack
  intro hh n hn hs
  have hne : (some SyncPoint.cluster != some SyncPoint.cluster) = false := rfl
  have hhost : r.stable.contains r.host = true := List.elem_iff.mpr hh
  have hn' : r.stable.contains n = true := List.elem_iff.mpr hs
  simp only [hr, hw, Bool.not_true, Bool.false_or, hne, hhost, Bool.false_eq_true, ite_false,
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

end PcmkVerif.Proofs.Attrd
