-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.AttrdTrace

/-!
# The bounds of a trace of the attribute managers lose no run

A trace is searched for a run within bounds taken from it (`Trace.bounds`): as many client requests
and faults of each kind as it shows, and the values and write delays that its requests set.
`rejected_sound` says that when that search rejects, the model has no run that the monitor accepts
within any other bounds either, for the trace's nodes and attributes.

A run within other bounds that the monitor accepts is one within those of the trace, with other budgets in its states
(`accepted_within`). Budgets change which kinds of events are enabled, and nothing else
(`gen_blind`); an event that spends from one is seen in the trace (`shown_of_step`), so budgets that
cover what is left of the trace (`Covers`) never run out.

The theorem says nothing of runs that the monitor does not accept though they may be what happened:
the documentation of `PcmkVerif.Model.Attrd.Trace` lists the kinds we know of. Nor does it say
anything of those that only fewer observations of a step that a crash cut off would explain
(`validatorWith` takes a step whole if it can, and `Config.consumeCut` the most that match).
-/

namespace PcmkVerif.Proofs.Attrd

open PcmkVerif.Model.Validate PcmkVerif.Model.Attrd PcmkVerif.Proofs.Validate

/-! ## States that differ only in their budgets -/

/-- The state with other budgets. -/
def withBudget (B : Bounds) (s : State) : State := { s with budget := B }

/-- An operation on states that ignores the budgets. -/
def Blind (f : State → State) : Prop := ∀ B s, f (withBudget B s) = withBudget B (f s)

/-- Two operations that ignore the budgets, one after the other, ignore them. -/
theorem Blind.comp {f g : State → State} (hf : Blind f) (hg : Blind g) : Blind (fun s => f (g s)) :=
  fun B s => by show f (g _) = _; rw [hg, hf]

/-- Repeating an operation that ignores the budgets over a list ignores them. -/
theorem blind_foldl {X : Type} {f : State → X → State} (h : ∀ x, Blind (f · x)) (l : List X) :
    Blind (fun s => l.foldl f s) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih => exact ih.comp (h x)

/-- Queueing a delivery at some nodes ignores the budgets. -/
theorem blind_enqueue (ts : List NodeId) (d : Delivery) : Blind (·.enqueue ts d) :=
  blind_foldl (f := fun s t => s.setNode t { s.node t with inbox := (s.node t).inbox ++ [d] })
    (fun _ _ _ => rfl) ts

/-- Changing the views of some nodes ignores the budgets. -/
theorem blind_views (f : NodeId → List NodeId → List NodeId) (l : List NodeId) :
    Blind (fun s => l.foldl (fun s m => s.setView m (f m (s.views.getD m []))) s) :=
  blind_foldl (fun _ _ _ => rfl) l

/-- Queueing deliveries one after the other ignores the budgets. -/
theorem blind_enqueues (f : NodeId → List NodeId) (d : NodeId → Delivery) (l : List NodeId) :
    Blind (fun s => l.foldl (fun s m => s.enqueue (f m) (d m)) s) :=
  blind_foldl (fun m => blind_enqueue (f m) (d m)) l

/-- Giving a message its place in the total order ignores the budgets. -/
theorem blind_order (n : NodeId) : Blind (·.order n) := by
  intro B s
  dsimp only
  unfold State.order
  have h₁ : (withBudget B s).node n = s.node n := rfl
  have h₂ : (withBudget B s).partOf n = s.partOf n := rfl
  rw [h₁]
  split
  · rfl
  · dsimp only
    split
    · exact blind_enqueue _ _ B (s.setNode n _)
    · rw [h₂]
      split
      · exact blind_enqueue _ _ B (s.setNode n _)
      · rfl

/-- A node's leaving ignores the budgets. -/
theorem blind_leave (n : NodeId) : Blind (·.leave n) := by
  intro B s
  exact ((blind_enqueue ((s.partOf n).erase n) (.lost n)).comp
    (blind_views (fun _ v => v.erase n) ((s.partOf n).erase n))) B
    { s with parts := normParts (s.parts.map fun p =>
        if p == s.partOf n then (s.partOf n).erase n else p) }

/-- A node's stopping ignores the budgets. -/
theorem blind_stop (n : NodeId) : Blind (·.stop n) := by
  intro B s
  dsimp only
  unfold State.stop
  rw [show (withBudget B s).leave n = _ from blind_leave n B s]
  rfl

/-- The code of a daemon ignores the budgets. -/
theorem run_blind (n : NodeId) (h : M Unit) (c : Bool) (B : Bounds) (s : State) :
    (withBudget B s).run n h c = (withBudget B (s.run n h c).1, (s.run n h c).2) := by
  unfold State.run
  have : (withBudget B s).node n = s.node n := rfl
  simp only [this]
  split <;> rfl

/-- The ways to miss broadcasts are the same with other budgets. -/
theorem cuts_blind (g h : List NodeId) (B : Bounds) (s : State) :
    (withBudget B s).cuts g h = (s.cuts g h).map fun (t, d) => (withBudget B t, d) := by
  unfold State.cuts
  dsimp only
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  refine congrArg (·, _) ?_
  exact blind_foldl (f := fun s n => s.setNode n { s.node n with inbox := dropLast _ j (s.node n).inbox })
    (fun _ _ _ => rfl) g B s

/-- The ways of two groups to miss broadcasts are the same with other budgets. -/
theorem cuts2_blind (g h : List NodeId) (B : Bounds) (s : State) :
    (withBudget B s).cuts2 g h = (s.cuts2 g h).map fun (t, d) => (withBudget B t, d) := by
  unfold State.cuts2
  simp only [cuts_blind, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- The event and the state that a daemon's code gives, with other budgets. -/
theorem run_eq (mk : List (Nat × Bool) → List Note → Event) {s s' : State} {B : Bounds}
    {n : NodeId} {h : M Unit} {c : Bool} (hs : s' = withBudget B s) :
    (mk (s.run n h c).2.1 (s.run n h c).2.2, withBudget B (s.run n h c).1) =
      (mk (s'.run n h c).2.1 (s'.run n h c).2.2, (s'.run n h c).1) := by
  rw [hs, run_blind]

/-- The budgets left after an event of kind `k`. -/
def spend (B : Bounds) : Kind → Bounds
  | .update .. | .updateBoth .. => { B with clientOps := B.clientOps - 1 }
  | .updateDelay .. => { B with delayOps := B.delayOps - 1 }
  | .giveUp .. => { B with giveUps := B.giveUps - 1 }
  | .crash _ => { B with crashReboot := B.crashReboot - 1 }
  | .hang _ => { B with hang := B.hang - 1 }
  | .partition .. => { B with partition := B.partition - 1 }
  | .daemonCrash _ => { B with daemonCrash := B.daemonCrash - 1 }
  | _ => B

/-- With other budgets a kind of event has the same transitions, and spends from those budgets. -/
theorem gen_blind {b b' B : Bounds} {s t : State} {k : Kind} {e : Event} (h : (e, t) ∈ gen b s k) :
    (e, withBudget (spend B k) t) ∈ gen b' (withBudget B s) k := by
  have hn (n) : (withBudget B s).node n = s.node n := rfl
  have hp (n) : (withBudget B s).partOf n = s.partOf n := rfl
  have hv : (withBudget B s).views = s.views := rfl
  cases k with
  | deliver n =>
    simp only [gen, hn] at h ⊢
    split at h
    · rename_i d rest _
      obtain ⟨c, hc, he⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine List.mem_map.mpr ⟨c, hc, ?_⟩
      exact (run_eq (fun x l => { action := .deliver n d, acks := x, notes := l, choice := c }) (by rfl)).symm
    · simp at h
  | order n =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]; exact (blind_order n B s).symm⟩
  | update n a h' v w =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .update n a h' v w, acks := x, notes := l }) (by rfl)
  | updateBoth n a h' v d w =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .updateBoth n a h' v d w, acks := x, notes := l }) (by rfl)
  | updateDelay n a h' d w =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .updateDelay n a h' d w, acks := x, notes := l }) (by rfl)
  | giveUp n r =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .giveUp n r, acks := x, notes := l }) (h := clientGone r)
      (n := n) (c := false) (s := { s with budget := { s.budget with giveUps := s.budget.giveUps - 1 } })
      (B := { B with giveUps := B.giveUps - 1 }) rfl
  | timeout n c =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .timeout n c, acks := x, notes := l }) (by rfl)
  | electionTimeout n =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .electionTimeout n, acks := x, notes := l })
      (h := Model.Attrd.electionTimeout) (n := n) (c := false) (s := s) (B := B) rfl
  | dampen n a =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .dampen n a, acks := x, notes := l }) (by rfl)
  | connect n =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .connect n, acks := x, notes := l })
      (h := Model.Attrd.connect) (n := n) (c := false) (s := s.setNode n { s.node n with status := .connected }) (B := B) rfl
  | start n =>
    simp only [gen, List.mem_singleton] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact run_eq (fun x l => { action := .start n, acks := x, notes := l })
      (h := Model.Attrd.start) (n := n) (c := false) (s := s.setNode n { s.node n with status := .running }) (B := B) rfl
  | crash n | daemonCrash n =>
    simp only [gen, hp, cuts_blind, List.map_map] at h ⊢
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    simp only [Function.comp_apply, show (withBudget B x.1).stop n = _ from blind_stop n B x.1]
    rfl
  | hang n =>
    simp only [gen, hp, cuts2_blind, List.map_map] at h ⊢
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    simp only [Function.comp_apply, show (withBudget B x.1).leave n = _ from blind_leave n B x.1]
    rfl
  | exit n =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]; exact (blind_stop n B s).symm⟩
  | boot n part =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [h.2]
    exact (((((blind_enqueues (fun _ => [n]) .joined part).comp
      (g := fun s => s.setNode n { status := .joining }) fun _ _ => rfl).comp
      (blind_enqueue part (.joined n))).comp
      (g := fun s => s.setView n (insertSorted n part)) fun _ _ => rfl).comp
      (blind_views (fun _ v => insertSorted n v) part) B
      { s with parts := normParts (s.parts.erase part ++ [insertSorted n part]) }).symm
  | resume n =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have := blind_enqueues (fun _ => [n]) .lost ((s.views.getD n []).erase n) B s
    dsimp only at this
    rw [hv, this]
    rfl
  | merge a b =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [h.2]
    exact ((((blind_enqueues (fun _ => b) .joined a).comp (blind_enqueues (fun _ => a) .joined b)).comp
      (blind_views (fun _ v => sortNodes (v ++ a)) b)).comp
      (blind_views (fun _ v => sortNodes (v ++ b)) a) B
      { s with parts := normParts ((s.parts.erase a).erase b ++ [sortNodes (a ++ b)]) }).symm
  | partition part g =>
    simp only [gen, cuts2_blind, List.map_map] at h ⊢
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    refine congrArg (Prod.mk _) ?_
    exact (((blind_enqueues (fun _ => part.filter (!g.contains ·)) .lost g).comp
      (blind_enqueues (fun _ => g) .lost (part.filter (!g.contains ·)))).comp
      (blind_views (fun _ v => v.filter (!g.contains ·)) (part.filter (!g.contains ·)))).comp
      (blind_views (fun _ v => v.filter (!(part.filter (!g.contains ·)).contains ·)) g)
      (spend B (.partition part g))
      { x.1 with parts := normParts (x.1.parts.erase part ++ [g, part.filter (!g.contains ·)]),
                 budget := { x.1.budget with partition := x.1.budget.partition - 1 } }

/-! ## The budgets that what is left of a trace needs -/

/-- What is left of sequence `j`, without the index. -/
theorem rest_index (tr : Trace) (c : Config) (j : Nat) :
    c.rest tr.index j = (tr.seqs.getD j []).drop (c.pos.getD j 0) := rest_eq_drop _ _ _

/-- How many observations with `p` the monitor has not consumed yet. -/
def left (tr : Trace) (c : Config) (p : Obs (Option String) → Bool) : Nat :=
  ((List.range tr.seqs.length).map fun j => (c.rest tr.index j).countP (p ·.obs)).sum

/-- A sum of terms that are not larger is not larger. -/
theorem sum_le {f g : Nat → Nat} : ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have := sum_le (l := l) fun x hx => h x (by simp [hx])
    have := h a (by simp)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A sum of terms that are not larger is smaller if one of them is. -/
theorem sum_lt {f g : Nat → Nat} {j : Nat} (hj : f j < g j) : ∀ {l : List Nat}, j ∈ l →
    (∀ x ∈ l, f x ≤ g x) → (l.map f).sum < (l.map g).sum
  | a :: l, hm, h => by
    have h₁ := h a (by simp)
    have h₂ : ∀ x ∈ l, f x ≤ g x := fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · have := sum_le h₂; omega
    · have := sum_lt hj hm h₂; omega

/-- A move of the monitor on sequence `j` leaves less there and as much elsewhere. -/
theorem rest_modify {tr : Trace} {c c' : Config} {j k : Nat} (h : c'.pos = c.pos.modify j (· + k)) (i : Nat) :
    ∃ d, c'.rest tr.index i = (c.rest tr.index i).drop d ∧
      (i = j → j < c.pos.length → d = k) := by
  simp only [rest_index, List.drop_drop, h, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hi : j = i
  · subst hi
    by_cases hl : j < c.pos.length
    · exact ⟨k, by simp [hl], fun _ _ => rfl⟩
    · exact ⟨0, by simp [hl], fun _ h => absurd h hl⟩
  · exact ⟨0, by simp [hi], fun h => absurd h.symm hi⟩

/-- A move of the monitor leaves no more observations with `p`. -/
theorem left_le {tr : Trace} {c c' : Config} {j k : Nat} (h : c'.pos = c.pos.modify j (· + k)) (p) :
    left tr c' p ≤ left tr c p := by
  refine sum_le fun i _ => ?_
  obtain ⟨d, hd, _⟩ := rest_modify (tr := tr) h i
  rw [hd]
  exact (List.drop_sublist _ _).countP_le

/-- A move of the monitor leaves fewer observations with `p` if the first it consumes has `p`. -/
theorem left_lt {tr : Trace} {c c' : Config} {j k : Nat} (h : c'.pos = c.pos.modify j (· + k))
    (hk : 0 < k) (hl : c.pos.length = tr.seqs.length) {p} {o : Timed}
    (ho : c.head tr.index j = some o) (hp : p o.obs = true) : left tr c' p < left tr c p := by
  have hj : j < tr.seqs.length := by
    rcases Nat.lt_or_ge j tr.seqs.length with h | h
    · exact h
    · simp only [Config.head, rest_index, List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at ho
      simp at ho
  refine sum_lt (j := j) ?_ (List.mem_range.mpr hj) fun i _ => ?_
  · obtain ⟨d, hd, he⟩ := rest_modify (tr := tr) h j
    rw [hd, he rfl (hl ▸ hj)]
    unfold Config.head at ho
    cases hr : c.rest tr.index j with
    | nil => simp [hr] at ho
    | cons a l =>
      obtain rfl : a = o := by simpa [hr] using ho
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := (List.drop_sublist k l).countP_le (p := fun o => p o.obs)
      simp only [List.drop_succ_cons, List.countP_cons, hp, ite_true]
      omega
  · obtain ⟨d, hd, _⟩ := rest_modify (tr := tr) h i
    rw [hd]
    exact (List.drop_sublist _ _).countP_le

/-- What the monitor sees next is in the trace. -/
theorem head_mem {tr : Trace} {c : Config} {j : Nat} {o : Timed} (h : c.head tr.index j = some o) :
    o.obs ∈ tr.seqs.flatten.map (·.obs) := by
  have h := List.mem_of_head? h
  rw [rest_index] at h
  have h := List.mem_of_mem_drop h
  simp only [List.getD_eq_getElem?_getD] at h
  cases hs : tr.seqs[j]? with
  | none => simp [hs] at h
  | some l => exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hs, by simpa [hs] using h⟩)

/-- A client's request that sets a value. -/
def isRequest : Obs (Option String) → Bool
  | .client _ _ _ _ _ (.delay _) _ => false | .client .. => true | _ => false
/-- A client's request that sets only a write delay. -/
def isDelay : Obs (Option String) → Bool
  | .client _ _ _ _ _ (.delay _) _ => true | _ => false
/-- A crash of a node. -/
def isCrash : Obs (Option String) → Bool | .crash _ => true | _ => false
/-- A crash of a daemon. -/
def isDaemonCrash : Obs (Option String) → Bool | .daemonCrash _ => true | _ => false
/-- A client that gave up. -/
def isGaveUp : Obs (Option String) → Bool | .gaveUp _ => true | _ => false
/-- A node that hung. -/
def isHang : Obs (Option String) → Bool | .hang _ => true | _ => false
/-- A partition. -/
def isPartition : Obs (Option String) → Bool | .partition _ => true | _ => false

/-- The budgets cover what is left of the trace. -/
structure Covers (tr : Trace) (c : Config) (B : Bounds) : Prop where
  clientOps : left tr c isRequest ≤ B.clientOps
  delayOps : left tr c isDelay ≤ B.delayOps
  crashReboot : left tr c isCrash ≤ B.crashReboot
  daemonCrash : left tr c isDaemonCrash ≤ B.daemonCrash
  giveUps : left tr c isGaveUp ≤ B.giveUps
  hang : left tr c isHang ≤ B.hang
  partition : left tr c isPartition ≤ B.partition

/-- At the start everything is left. -/
theorem left_start (tr : Trace) (p) :
    left tr tr.start.2 p = ((tr.seqs.flatten.map (·.obs)).filter p).length := by
  have : ∀ j, tr.start.2.rest tr.index j = tr.seqs.getD j [] := by
    intro j
    rw [rest_index]
    have : tr.start.2.pos.getD j 0 = 0 := by
      simp only [Trace.start, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases tr.seqs[j]? <;> rfl
    rw [this]; rfl
  simp only [left, this]
  rw [← List.countP_eq_length_filter, List.countP_map, List.countP_flatten]
  congr 1
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getD_eq_getElem?_getD]
  by_cases h : i < tr.seqs.length
  · simp [h]; rfl
  · simp [h]

/-- At the start the trace's bounds cover it. -/
theorem covers_start (tr : Trace) : Covers tr tr.start.2 tr.bounds := by
  constructor <;> rw [left_start] <;> exact Nat.le_of_eq rfl

/-- The observations that show an event of kind `k`, if such an event spends from a budget. -/
def shown : Kind → Option (Obs (Option String) → Bool)
  | .update .. | .updateBoth .. => some isRequest
  | .updateDelay .. => some isDelay
  | .giveUp .. => some isGaveUp
  | .crash _ => some isCrash
  | .hang _ => some isHang
  | .partition .. => some isPartition
  | .daemonCrash _ => some isDaemonCrash
  | _ => none

/-- An event that spends from a budget is seen in the trace. -/
theorem shown_of_step {b : Bounds} {tr : Trace} {c c' : Config} {s t : State} {e : Event} {k : Kind}
    (hg : (e, t) ∈ gen b s k) {t'} (h : (validatorWith b tr.index).step c s e t' = some c') {p}
    (hp : shown k = some p) : ∃ j o m, 0 < m ∧ c'.pos = c.pos.modify j (· + m) ∧
      c.head tr.index j = some o ∧ p o.obs = true := by
  have h := (step_took h).2
  have key {j : Nat} {m : Obs (Option Val)} (h : Took tr.index c c' j m) (hf : m.floats = false)
      (hm : ∀ (c₁ c₂ : Config) (o : Obs (Option String)), c₁.unify m o = some c₂ → p o = true) :
      ∃ j o m, 0 < m ∧ c'.pos = c.pos.modify j (· + m) ∧ c.head tr.index j = some o ∧ p o.obs = true := by
    obtain ⟨_, ⟨i, hi, hc⟩, _⟩ := id h
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := h.head hf
    exact ⟨j, o, i, hi, hc, ho, hm _ _ _ hu⟩
  cases k <;> simp only [shown, reduceCtorEq, Option.some.injEq] at hp <;> subst hp
  case giveUp n r =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨l, hn⟩ := giveUp_notes { s with budget := { s.budget with giveUps := s.budget.giveUps - 1 } } n r
    refine key (h n (.gaveUp l) [] (by simp [project, hn, Note.obs]) (by simp)) rfl fun c₁ c₂ o hu => ?_
    cases o <;> simp [Config.unify, isGaveUp] at hu ⊢
  case crash n | hang n | daemonCrash n | partition a g =>
    simp only [gen, List.mem_map, Prod.mk.injEq] at hg
    obtain ⟨_, _, rfl, _⟩ := hg
    refine key (h tr.nodes _ [] rfl (by simp)) rfl fun c₁ c₂ o hu => ?_
    cases o <;> simp [Config.unify, isCrash, isHang, isDaemonCrash, isPartition] at hu ⊢
  case update n a h' v w | updateBoth n a h' v d w | updateDelay n a h' d w =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    refine key (h n _ _ rfl (notes_on n _)) rfl fun c₁ c₂ o hu => ?_
    obtain ⟨r, v', rfl, _⟩ := unify_client hu
    rfl

/-- A step leaves no more observations with `p`. -/
theorem left_step {b : Bounds} {tr : Trace} {c c' : Config} {s t : State} {e : Event}
    (h : (validatorWith b tr.index).step c s e t = some c') (p) : left tr c' p ≤ left tr c p := by
  rcases step_cases h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, ⟨_, _, h⟩, _⟩
  · exact Nat.le_refl _
  · exact left_le h p

/-- The budget of an event of kind `k` has not run out. -/
def Affords (B : Bounds) : Kind → Prop
  | .update .. | .updateBoth .. => B.clientOps ≠ 0
  | .updateDelay .. => B.delayOps ≠ 0
  | .giveUp .. => B.giveUps ≠ 0
  | .crash _ => B.crashReboot ≠ 0
  | .hang _ => B.hang ≠ 0
  | .partition .. => B.partition ≠ 0
  | .daemonCrash _ => B.daemonCrash ≠ 0
  | _ => True

/-- Budgets that cover what is left of the trace afford the event of a step that the monitor allows,
and cover afterwards what is left then. -/
theorem covers_step {b B : Bounds} {tr : Trace} {c c' : Config}
    (hn : c.pos.length = tr.seqs.length) (hB : Covers tr c B)
    {s t : State} {e : Event} {k : Kind} (hg : (e, t) ∈ gen b s k) {t'}
    (h : (validatorWith b tr.index).step c s e t' = some c') :
    Affords B k ∧ Covers tr c' (spend B k) := by
  have le := left_step h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hB
  have lt {p} (hp : shown k = some p) : left tr c' p < left tr c p := by
    obtain ⟨j, o, m, hm, hc, ho, hp⟩ := shown_of_step hg h hp
    exact left_lt hc hm hn ho hp
  have l₁ := le isRequest
  have l₂ := le isDelay
  have l₃ := le isCrash
  have l₄ := le isDaemonCrash
  have l₅ := le isGaveUp
  have l₆ := le isHang
  have l₇ := le isPartition
  cases k <;> first
    | (have := lt rfl
       refine ⟨by simp only [Affords]; omega, ?_⟩
       constructor <;> simp only [spend] <;> omega)
    | (refine ⟨trivial, ?_⟩
       constructor <;> simp only [spend] <;> omega)

/-- Kinds other than requests stay enabled with budgets that afford them. -/
theorem kindsWith_blind {b b' B : Bounds} (hb : b.nodes = b'.nodes) {s : State} {k : Kind}
    (hB : Affords B k) (hk : k ∈ kindsWith [] b s) : k ∈ kindsWith [] b' (withBudget B s) := by
  have h₁ (n) : (withBudget B s).node n = s.node n := rfl
  have h₂ : (withBudget B s).running = s.running := rfl
  have h₃ : (withBudget B s).parts = s.parts := rfl
  have h₄ : (withBudget B s).nodes = s.nodes := rfl
  have h₅ : (withBudget B s).budget = B := rfl
  cases k <;>
    simp only [kindsWith, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, mem_ite_nil,
      List.mem_filterMap, reduceCtorEq, List.not_mem_nil, and_false, exists_false, or_false, false_or,
      h₁, h₂, h₃, h₄, h₅, hb] at hk ⊢ <;>
    first
    | exact hk
    | exact ⟨hB, hk.2⟩
    | exact hk.imp (fun h => ⟨hB, h.2⟩) id
    | exact hk.imp id fun h => ⟨hB, h.2⟩

/-- A client's request that the monitor allows is one of the trace's bounds, too. -/
theorem clientKinds_bounds {b B : Bounds} {tr : Trace} (hb : b.nodes = tr.nodes)
    (ha : b.attrs = tr.attrs) {c c' : Config} (hl : c.labels = tr.labels) {s t : State} {e : Event}
    {k : Kind} (hB : Affords B k) (hk : k ∈ clientKinds b s) (hg : (e, t) ∈ gen b s k) {t'}
    (h : (validatorWith b tr.index).step c s e t' = some c') :
    k ∈ clientKinds tr.bounds (withBudget B s) := by
  have h := (step_took h).2
  have hr : (withBudget B s).running = s.running := rfl
  have hv (n a h r v v' w op wr) {o : Timed} {c₁ : Config} (hl₁ : c₁.labels = c.labels)
      (ho : c.head tr.index n = some o) (hx : o.obs = .client r a h v' w op wr)
      (hval : c₁.val v v' = true) : v ∈ clientValues tr.bounds (withBudget B s) := by
    unfold clientValues
    rcases client_value (hl₁.trans hl) hval with ⟨rfl, rfl⟩ | ⟨y, x, rfl, rfl, _⟩
    · simp
    · have hx' := head_mem ho
      have : x ∈ tr.bounds.values := by
        simp only [Trace.bounds, List.mem_map, List.mem_filter]
        refine ⟨(x, y.toLower), ⟨(label_of_val (hl₁.trans hl) hval).1, ?_⟩, rfl⟩
        simp only [List.contains_iff_mem, List.mem_filterMap]
        exact ⟨o.obs, by simpa using hx', by rw [hx]⟩
      have hne : tr.bounds.values.isEmpty = false := by
        cases h : tr.bounds.values <;> simp_all
      simp [hne, this]
  have hd (n a h r v' w op wr d) {o : Timed}
      (ho : c.head tr.index n = some o) (hx : o.obs = .client r a h v' w op wr)
      (hop : op = .delay d ∨ op = .both d) : d ∈ tr.bounds.delays := by
    have hx' := head_mem ho
    simp only [Trace.bounds, List.mem_eraseDups, List.mem_filterMap]
    exact ⟨o.obs, by simpa using hx', by rw [hx]; rcases hop with rfl | rfl <;> rfl⟩
  simp only [clientKinds, List.mem_append, mem_ite_nil, List.mem_flatMap, List.mem_filter,
    List.mem_map, hr] at hk ⊢
  rcases hk with (⟨_, n, hn, a, haa, h', hh, v, _, w, hw, rfl⟩ |
    ⟨_, n, hn, a, haa, h', hh, v, _, d, _, w, hw, rfl⟩) | ⟨_, n, hn, a, haa, h', hh, d, _, w, hw, rfl⟩ <;>
  · simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨o, ho, c₁, c₂, hl₁, hu⟩ := (h n _ _ rfl (notes_on n _)).head rfl
    obtain ⟨r, v', hx, hval⟩ := unify_client hu
    rw [hb] at hn hh
    rw [ha] at haa
    first
    | exact .inl (.inl ⟨hB, n, hn, a, haa, h', hh, _, hv _ _ _ _ _ _ _ _ _ hl₁ ho hx hval, w, hw, rfl⟩)
    | exact .inl (.inr ⟨hB, n, hn, a, haa, h', hh, _, hv _ _ _ _ _ _ _ _ _ hl₁ ho hx hval, d,
        hd _ _ _ _ _ _ _ _ _ ho hx (.inr rfl), w, hw, rfl⟩)
    | exact .inr ⟨hB, n, hn, a, haa, h', hh, d, hd _ _ _ _ _ _ _ _ _ ho hx (.inl rfl), w, hw, rfl⟩

/-- A run within any bounds that the monitor accepts is one within the trace's bounds, from budgets
that cover what is left of the trace. -/
theorem accepted_within {b : Bounds} {tr : Trace} (hb : b.nodes = tr.nodes) (ha : b.attrs = tr.attrs)
    {s : State} {c : Config} (h : Accepted (validatorWith b tr.index) s c) :
    ∀ B, c.labels = tr.labels → c.pos.length = tr.seqs.length → Covers tr c B →
      Accepted (validator tr) (withBudget B s) c := by
  induction h with
  | done h => exact fun B _ _ _ => .done h
  | @step s c e t c' hn hc _ ih =>
    intro B hl hp hB
    obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp hn
    simp only [validatorWith, List.mem_map, Prod.exists] at hk he
    obtain ⟨e, t, hg, he⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hA, hB'⟩ := covers_step hp hB hg hc
    have hl' : c'.labels = tr.labels := (labelled_kept b tr).step hl hn hc
    have hp' : c'.pos.length = tr.seqs.length := by
      rcases step_cases hc with ⟨_, rfl⟩ | ⟨_, _, _, _, _, ⟨_, _, h⟩, _⟩
      · exact hp
      · rw [h, List.length_modify]; exact hp
    refine .step (e := e) (t := withBudget (spend B k) t.keepStable) (List.mem_flatMap.mpr ⟨k, ?_, ?_⟩) hc
      (ih _ hl' hp' hB')
    · simp only [validator, validatorWith]
      rw [kinds, mem_kindsWith] at hk ⊢
      exact hk.imp (fun hk => clientKinds_bounds hb ha hl hA hk hg hc) (kindsWith_blind hb hA)
    · exact List.mem_map.mpr ⟨(e, withBudget (spend B k) t), gen_blind hg, rfl⟩
  | @skip s c c' hc _ ih =>
    intro B hl hp hB
    obtain ⟨hl', j, hj⟩ := skip_cases hc
    refine .skip (c' := c') hc (ih B (hl'.trans hl) (by rw [hj, List.length_modify]; exact hp) ?_)
    have le := left_le (tr := tr) hj
    exact ⟨Nat.le_trans (le _) hB.1, Nat.le_trans (le _) hB.2, Nat.le_trans (le _) hB.3,
      Nat.le_trans (le _) hB.4, Nat.le_trans (le _) hB.5, Nat.le_trans (le _) hB.6, Nat.le_trans (le _) hB.7⟩

/-- When the search rejects a trace of the attribute managers, the model has no run from every
node down that the monitor accepts, within any bounds with the trace's nodes and attributes.
`tests/lean/TraceCheck.lean` has traces that the search rejects. -/
theorem rejected_sound (tr : Trace) {max : Nat} {f : State × Config} {n : Nat}
    (h : search (validator tr) tr.start.1 tr.start.2 max = .rejected f n) {b : Bounds}
    (hb : b.nodes = tr.nodes) (ha : b.attrs = tr.attrs) :
    ¬Accepted (validatorWith b tr.index) (initialDown b) tr.start.2 := by
  intro hr
  have := accepted_within hb ha hr tr.bounds rfl (by simp [Trace.start]) (covers_start tr)
  have e : withBudget tr.bounds (initialDown b) = tr.start.1 := by
    simp only [withBudget, initialDown, Trace.start, hb]; rfl
  exact search_rejected tr h (e ▸ this)

end PcmkVerif.Proofs.Attrd
