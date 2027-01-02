-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.Placement

/-!
# Placement: the final score of a node

For a managed resource that is not to be stopped, the whole of the table as a formula for one node (`table_score`), and the choice in terms of it
(`choose_some`, `choose_none`).
-/

namespace PcmkVerif.Proofs.Placement

open PcmkVerif.Model PcmkVerif.Model.Placement

/-- What is meant here: a managed resource that is not to be stopped, nodes with different names and no scores of their own, and
constraints for every role, on these nodes, with scores in the range. -/
structure Plain (f : Facts) : Prop where
  names : (f.nodes.map (·.name)).Nodup
  managed : f.managed = true
  managedAtLast : f.managedAtLast = true
  stopped : f.stopped = false
  own : ∀ n ∈ f.nodes, n.own = 0
  health : ∀ n ∈ f.nodes, -scoreInfinity ≤ n.health ∧ n.health ≤ scoreInfinity
  roles : ∀ c ∈ f.configured, c.role = none
  once : ∀ c ∈ f.configured, (c.scores.map (·.1)).Nodup
  range : ∀ c ∈ f.configured, ∀ n s, c.scores.lookup n = some s → -scoreInfinity ≤ s ∧ s ≤ scoreInfinity
  known : ∀ c ∈ f.configured, ∀ n s, c.scores.lookup n = some s → (f.nodes.find? (·.name = n)).isSome
  current : ∀ n, f.current = some n → (f.nodes.find? (·.name = n)).isSome

/-- The health that counts for a node, if any. -/
def healthPart (f : Facts) (n : NodeFacts) : List Int :=
  if f.strategy = .none ∨ n.health = 0 ∨ (n.health < 0 ∧ f.allowUnhealthy = true) then [] else [n.health]

/-- The scores that are added for a node, in their order. -/
def added (f : Facts) (n : String) : List Int :=
  f.configured.reverse.filterMap (·.scores.lookup n) ++ ((f.nodes.find? (·.name = n)).map (healthPart f)).getD []

/-- The score once the constraints are applied. -/
def locatedAt (f : Facts) (n : String) : Option Int :=
  if f.symmetric = true ∧ (f.nodes.find? (·.name = n)).isSome then some ((added f n).foldl addScores 0)
  else if added f n = [] then none else some ((added f n).foldl addScores 0)

/-- The score with the stickiness. -/
def stuckAt (f : Facts) (n : String) : Option Int :=
  if f.current = some n ∧ 1 ≤ f.stickiness then (locatedAt f n).map (addScores · f.stickiness) else locatedAt f n

/-- A constraint with exclusive discovery applies to the node. -/
def exclusiveAt (f : Facts) (n : String) : Bool :=
  f.configured.any fun c => c.discovery = .exclusive && (c.scores.lookup n).isSome

/-- The failures on the node have reached the threshold. -/
def exhaustedAt (f : Facts) (n : String) : Bool := (f.nodes.find? (·.name = n)).any (exhausted f.threshold ·.failures)

/-- The final score. -/
def finalAt (f : Facts) (n : String) : Option Int :=
  if exhaustedAt f n then some (-scoreInfinity)
  else (stuckAt f n).map fun s =>
    if (f.configured.any (·.discovery = .exclusive)) = true ∧ exclusiveAt f n = false then -scoreInfinity else s

theorem filterMap_health (f : Facts) (n : String) :
    ∀ ns : List NodeFacts, (ns.map (·.name)).Nodup →
      (ns.flatMap fun m => healthConstraint f.strategy f.allowUnhealthy m.name m.health).filterMap (·.scores.lookup n) =
        ((ns.find? (·.name = n)).map (healthPart f)).getD []
  | [], _ => rfl
  | m :: ns, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, List.filterMap_append, filterMap_health f n ns h.2]
    by_cases hn : m.name = n
    · have hf : ns.find? (·.name = n) = none := by
        rw [List.find?_eq_none]; intro x hx e
        exact h.1 (by rw [hn, ← of_decide_eq_true e]; exact List.mem_map_of_mem hx)
      rw [hf, List.find?_cons_of_pos (by simpa using hn)]
      simp only [healthConstraint, healthPart, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil]
      split <;> simp [hn]
    · rw [List.find?_cons_of_neg (by simpa using hn)]
      have : (n == m.name) = false := beq_eq_false_iff_ne.mpr fun e => hn e.symm
      have h0 : (healthConstraint f.strategy f.allowUnhealthy m.name m.health).filterMap (·.scores.lookup n) = [] := by
        simp only [healthConstraint]; split <;> simp [List.lookup_cons, this]
      rw [h0, List.nil_append]

theorem reverse_healthPart (f : Facts) (o : Option NodeFacts) :
    ((o.map (healthPart f)).getD []).reverse = (o.map (healthPart f)).getD [] := by
  cases o with
  | none => rfl
  | some m => simp only [Option.map_some, Option.getD_some, healthPart]; split <;> rfl

theorem applied_scores (f : Facts) (h : Plain f) (n : String) : f.applied.filterMap (·.scores.lookup n) = added f n := by
  rw [Facts.applied, List.reverse_append, List.filterMap_append, added]
  congr 1
  rw [List.filterMap_reverse, filterMap_health f n _ h.names, reverse_healthPart]

theorem health_plain {f : Facts} {c : Constraint}
    (hc : c ∈ f.nodes.flatMap fun n => healthConstraint f.strategy f.allowUnhealthy n.name n.health) :
    ∃ n ∈ f.nodes, c = { scores := [(n.name, n.health)] } := by
  obtain ⟨m, hm, hc⟩ := List.mem_flatMap.mp hc
  simp only [healthConstraint] at hc
  split at hc
  · cases hc
  · exact ⟨m, hm, List.mem_singleton.mp hc⟩

theorem applied_cases {f : Facts} {c : Constraint} (hc : c ∈ f.applied) :
    c ∈ f.configured ∨ ∃ n ∈ f.nodes, c = { scores := [(n.name, n.health)] } := by
  rw [Facts.applied, List.mem_reverse, List.mem_append] at hc
  exact hc.symm.imp id health_plain

theorem applied_roles {f : Facts} (h : Plain f) : ∀ c ∈ f.applied, c.role = none := by
  intro c hc
  rcases applied_cases hc with hc | ⟨_, _, rfl⟩
  · exact h.roles c hc
  · rfl

theorem applied_once {f : Facts} (h : Plain f) : ∀ c ∈ f.applied, (c.scores.map (·.1)).Nodup := by
  intro c hc
  rcases applied_cases hc with hc | ⟨_, _, rfl⟩
  · exact h.once c hc
  · simp

theorem added_range {f : Facts} (h : Plain f) (n : String) : ∀ s ∈ added f n, -scoreInfinity ≤ s ∧ s ≤ scoreInfinity := by
  intro s hs
  rw [added, List.mem_append] at hs
  rcases hs with hs | hs
  · obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp hs
    exact h.range c (List.mem_reverse.mp hc) n s e
  · cases hf : f.nodes.find? (·.name = n) with
    | none => rw [hf] at hs; cases hs
    | some m =>
      rw [hf] at hs
      simp only [Option.map_some, Option.getD_some, healthPart] at hs
      split at hs
      · cases hs
      · rw [List.mem_singleton.mp hs]; exact h.health m (List.mem_of_find?_eq_some hf)

theorem lookup_initial (f : Facts) (h : Plain f) (n : String) :
    f.initial.lookup n = if f.symmetric = true ∧ (f.nodes.find? (·.name = n)).isSome then some { score := 0 } else none := by
  have key : ∀ ns : List NodeFacts, (∀ m ∈ ns, m.own = 0) →
      (ns.map fun m => (m.name, ({ score := addScores m.own 0 } : Entry))).lookup n =
        if (ns.find? (·.name = n)).isSome then some { score := 0 } else none := by
    intro ns
    induction ns with
    | nil => intro _; rfl
    | cons m ns ih =>
      intro ho
      rw [List.map_cons, List.lookup_cons]
      by_cases hn : m.name = n
      · rw [List.find?_cons_of_pos (by simpa using hn), ho m (by simp)]
        simp [hn]; rfl
      · rw [List.find?_cons_of_neg (by simpa using hn)]
        have : (n == m.name) = false := beq_eq_false_iff_ne.mpr fun e => hn e.symm
        rw [this]; exact ih fun x hx => ho x (by simp [hx])
  rw [Facts.initial]
  cases f.symmetric with
  | false => simp
  | true => simpa using key f.nodes h.own

theorem lookup_located (f : Facts) (h : Plain f) (n : String) :
    ((f.locate (f.pin f.initial)).lookup n).map (·.score) = locatedAt f n ∧
      ((f.locate (f.pin f.initial)).lookup n).any (·.discovery = .exclusive) = exclusiveAt f n := by
  have hp : f.pin f.initial = f.initial := by
    rw [Facts.pin]; cases f.current <;> simp [h.managed]
  rw [hp, Facts.locate, lookup_applyConstraints _ _ _ _ (applied_once h), steps_score _ _ _ _ (applied_roles h),
    steps_exclusive _ _ _ _ (applied_roles h), applied_scores f h, lookup_initial f h]
  constructor
  · rw [locatedAt]
    split
    · exact accumulate_some _ _
    · exact accumulate_none _ (added_range h n)
  · have h0 : (if f.symmetric = true ∧ (f.nodes.find? (·.name = n)).isSome then some ({ score := 0 } : Entry) else none).any
        (·.discovery = .exclusive) = false := by split <;> rfl
    rw [h0, Bool.false_or, exclusiveAt, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, e⟩
      rcases applied_cases hc with hc | ⟨_, _, rfl⟩
      · exact ⟨c, hc, e⟩
      · simp at e
    · rintro ⟨c, hc, e⟩
      exact ⟨c, by rw [Facts.applied, List.mem_reverse, List.mem_append]; exact .inr hc, e⟩

theorem located_known (f : Facts) (h : Plain f) (n : String) (hn : (f.nodes.find? (·.name = n)).isSome = false) :
    locatedAt f n = none := by
  have ha : added f n = [] := by
    have hf : f.nodes.find? (·.name = n) = none := by
      cases hf : f.nodes.find? (·.name = n) with
      | none => rfl
      | some m => rw [hf] at hn; cases hn
    rw [added, hf]
    simp only [Option.map_none, Option.getD_none, List.append_nil]
    rw [List.filterMap_eq_nil_iff]
    intro c hc
    cases hs : c.scores.lookup n with
    | none => rfl
    | some s => have := h.known c (List.mem_reverse.mp hc) n s hs; rw [hn] at this; cases this
  rw [locatedAt, hn, ha]; simp

theorem lookup_stuck (f : Facts) (h : Plain f) (n : String) :
    ((f.stick (f.locate (f.pin f.initial))).lookup n).map (·.score) = stuckAt f n ∧
      ((f.stick (f.locate (f.pin f.initial))).lookup n).any (·.discovery = .exclusive) = exclusiveAt f n := by
  have hl := lookup_located f h
  generalize f.locate (f.pin f.initial) = t at *
  cases hc : f.current with
  | none =>
    have : f.stickyNode t = none := by simp [Facts.stickyNode, hc]
    simp only [Facts.stick, this, stuckAt, hc, reduceCtorEq, false_and, ite_false]; exact hl n
  | some m =>
    have hk := h.current m hc
    by_cases hs : 1 ≤ f.stickiness
    · by_cases ht : (t.lookup m).isSome = true
      · have : f.stickyNode t = some m := by simp [Facts.stickyNode, hc, h.managed, hs, ht]
        simp only [Facts.stick, this, lookup_give, stuckAt, hc, Option.some.injEq, hs, and_true]
        by_cases hn : n = m
        · subst hn
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht
          have := hl n
          rw [he] at this
          simp only [ite_true, he, given, Option.getD_some, Option.map_some, Option.any_some, ← this.1]
          exact ⟨trivial, this.2⟩
        · rw [ite_eq_right hn, ite_eq_right (fun e => hn e.symm)]; exact hl n
      · have hsym : f.symmetric = false := by
          cases hsym : f.symmetric with
          | false => rfl
          | true =>
            have := (hl m).1
            rw [Option.not_isSome_iff_eq_none.mp ht, locatedAt, ite_eq_left ⟨hsym, hk⟩] at this
            cases this
        have : f.stickyNode t = none := by
          simp only [Facts.stickyNode, hc, hsym, Bool.not_eq_true _ ▸ ht, Option.filter_some, Bool.or_false,
            Bool.and_false, Bool.false_eq_true, ite_false]
        simp only [Facts.stick, this, stuckAt, hc, Option.some.injEq, hs, and_true]
        by_cases hn : m = n
        · subst hn
          have hm := hl m
          rw [Option.not_isSome_iff_eq_none.mp ht] at hm ⊢
          simp only [Option.map_none] at hm
          simp only [← hm.1, Option.map_none, ite_true]; exact ⟨trivial, hm.2⟩
        · rw [ite_eq_right hn]; exact hl n
    · have : f.stickyNode t = none := by simp [Facts.stickyNode, hc, hs]
      simp only [Facts.stick, this, stuckAt, hs, and_false, ite_false]; exact hl n

theorem exclusive_score (marked x : Bool) (o : Option Entry) (h : o.any (·.discovery = .exclusive) = x) :
    (o.map fun e => if marked = true ∧ e.discovery ≠ .exclusive then { e with score := -scoreInfinity } else e).map (·.score) =
      (o.map (·.score)).map fun s => if marked = true ∧ x = false then -scoreInfinity else s := by
  subst h
  cases o with
  | none => rfl
  | some e =>
    by_cases hd : e.discovery = .exclusive <;> cases marked <;> simp [hd]

/-- **The final score of a node.** -/
theorem table_score (f : Facts) (h : Plain f) (n : String) : (f.table.lookup n).map (·.score) = finalAt f n := by
  have hl := lookup_stuck f h n
  have hb : ∀ t, f.nodes.foldl f.checkThreshold t =
      f.nodes.foldl (fun t m => if exhausted f.threshold m.failures then t.give m.name m.weight (-scoreInfinity) else t) t :=
    fun _ => rfl
  simp only [Facts.table, Facts.stopEverywhere, h.stopped, Bool.false_eq_true, ite_false, lookup_applyExclusive, finalAt, hb]
  rw [lookup_bans (fun m => exhausted f.threshold m.failures) _ _ h.names, exhaustedAt, ← hl.1]
  cases f.nodes.find? (·.name = n) with
  | none => exact exclusive_score _ _ _ hl.2
  | some m =>
    simp only [Option.any_some]
    by_cases hx : exhausted f.threshold m.failures = true
    · simp only [hx, ite_true, Option.map_some, given, addScores_minus_right]
      split <;> rfl
    · simp only [hx, Bool.false_eq_true, ite_false]; exact exclusive_score _ _ _ hl.2

/-! ## The choice -/

theorem keys_put (t : Allowed) (m : String) (e : Entry) (h : (t.map (·.1)).Nodup) : ((t.put m e).map (·.1)).Nodup := by
  simp only [Allowed.put, List.map_cons, List.nodup_cons]
  refine ⟨?_, (List.filter_sublist.map _).nodup h⟩
  intro hm
  obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
  have := (List.mem_filter.mp hp).2
  simp only [e, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at this

theorem keys_fold {α : Type} (op : Allowed → α → Allowed)
    (h : ∀ t a, (t.map (·.1)).Nodup → ((op t a).map (·.1)).Nodup) :
    ∀ (l : List α) (t : Allowed), (t.map (·.1)).Nodup → ((l.foldl op t).map (·.1)).Nodup
  | [], _, ht => ht
  | a :: l, t, ht => keys_fold op h l _ (h t a ht)

theorem keys_table (f : Facts) (h : (f.nodes.map (·.name)).Nodup) : (f.table.map (·.1)).Nodup := by
  have h0 : (f.initial.map (·.1)).Nodup := by
    rw [Facts.initial]; split
    · rw [List.map_map]; exact h
    · exact List.nodup_nil
  have h1 : ((f.pin f.initial).map (·.1)).Nodup := by
    rw [Facts.pin]; split
    · split
      · exact h0
      · exact keys_put _ _ _ h0
    · exact h0
  have h2 : ((f.locate (f.pin f.initial)).map (·.1)).Nodup := by
    refine keys_fold _ (fun t c ht => ?_) _ _ h1
    rw [applyConstraint]; split
    · exact ht
    · exact keys_fold _ (fun t s ht => keys_put _ _ _ ht) _ _ ht
  have h3 : ((f.stick (f.locate (f.pin f.initial))).map (·.1)).Nodup := by
    rw [Facts.stick]; split
    · exact keys_put _ _ _ h2
    · exact h2
  have h4 := keys_fold f.checkThreshold (fun t m ht => by
    rw [Facts.checkThreshold]; split
    · exact keys_put _ _ _ ht
    · exact ht) f.nodes _ h3
  have h5 : ∀ b (t : Allowed), (t.map (·.1)).Nodup → ((applyExclusive b t).map (·.1)).Nodup := by
    intro b t ht
    rw [applyExclusive]; split
    · rw [List.map_map]; exact ht
    · exact ht
  rw [Facts.table, Facts.stopEverywhere]; split
  · exact keys_fold _ (fun t m ht => keys_put _ _ _ ht) _ _ (h5 _ _ h4)
  · exact h5 _ _ h4

theorem lookup_of_mem {t : Allowed} (h : (t.map (·.1)).Nodup) {n : String} {e : Entry} : (n, e) ∈ t ↔ t.lookup n = some e := by
  induction t with
  | nil => simp
  | cons p t ih =>
    obtain ⟨k, x⟩ := p
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.mem_cons, List.lookup_cons, ih h.2]
    by_cases hn : n = k
    · subst hn
      have : t.lookup n ≠ some e := fun hl => h.1 (List.mem_map_of_mem ((ih h.2).mpr hl))
      simp [this, eq_comm]
    · have hb : (n == k) = false := beq_eq_false_iff_ne.mpr hn
      simp [hb, hn]

/-- Whether the node of a name can run resources. -/
def canRunAt (f : Facts) (n : String) : Bool := f.nodes.any fun m => m.name = n && m.canRun

/-- The node of a name as a candidate with this score. -/
def candidate (f : Facts) (n : String) (s : Int) : Candidate := ⟨n, s, canRunAt f n⟩

theorem mem_candidates (f : Facts) (h : Plain f) (c : Candidate) :
    c ∈ f.candidates f.table ↔ finalAt f c.name = some c.score ∧ c = candidate f c.name c.score := by
  rw [Facts.candidates, List.mem_map]
  constructor
  · rintro ⟨⟨n, e⟩, hm, rfl⟩
    refine ⟨?_, rfl⟩
    rw [← table_score f h, (lookup_of_mem (keys_table f h.names)).mp hm]; rfl
  · rintro ⟨hs, hc⟩
    rw [← table_score f h] at hs
    obtain ⟨e, he, hs⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨(c.name, e), (lookup_of_mem (keys_table f h.names)).mpr he, ?_⟩
    rw [hc]; simp only [candidate, canRunAt, hs]; rfl

theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · rename_i h
    have h' : i < b.data.toList.length := by simpa using h
    rw [toList_loop b (i + 1), List.drop_eq_getElem_cons h', List.reverse_cons, List.append_assoc]
    have : b.get! i = b.data.toList[i] := by
      rw [ByteArray.get!, Array.getElem_toList]; exact getElem!_pos b.data i (by simpa using h)
    rw [this]; rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa using h), List.append_nil]
termination_by b.size - i

theorem toList_bytes (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, toList_loop]; simp

theorem nameLe_antisymm {a b : String} (h₁ : nameLe a b = true) (h₂ : nameLe b a = true) : a = b := by
  simp only [nameLe, Bool.not_eq_true', decide_eq_false_iff_not, List.not_lt] at *
  have := List.le_antisymm h₁ h₂
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (by simpa only [String.toUTF8, toList_bytes] using this)))

theorem notAfter_antisymm {current : Option String} {a b : Candidate} (h₁ : notAfter current a b = true)
    (h₂ : notAfter current b a = true) : a.name = b.name := by
  have he : a.compared = b.compared := Int.le_antisymm (compared_le h₂) (compared_le h₁)
  rcases (notAfter_of_eq he).mp h₁ with h₁ | ⟨hb, h₁⟩ <;> rcases (notAfter_of_eq he.symm).mp h₂ with h₂ | ⟨ha, h₂⟩
  · rw [h₁] at h₂; exact Option.some.inj h₂
  · exact absurd h₁ ha
  · exact absurd h₂ hb
  · exact nameLe_antisymm h₁ h₂

theorem choose_eq (f : Facts) (h : Plain f) (hs : f.stopAll = false) :
    f.choose = chooseNode f.current (f.candidates f.table) := by
  simp [Facts.choose, h.managedAtLast, hs]

/-- **The node that is chosen** can run resources, its score is not negative, and it is not after any other. -/
theorem choose_some (f : Facts) (h : Plain f) (hs : f.stopAll = false) (n : String) :
    f.choose = some n ↔ ∃ s, finalAt f n = some s ∧ canRunAt f n = true ∧ 0 ≤ s ∧
      ∀ d t, finalAt f d = some t → notAfter f.current (candidate f n s) (candidate f d t) = true := by
  rw [choose_eq f h hs, chooseNode]
  constructor
  · intro hc
    cases hb : best f.current (f.candidates f.table) with
    | none => rw [hb] at hc; cases hc
    | some c =>
      rw [hb] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      split at hc
      · rename_i hok
        cases hc
        obtain ⟨hf, hc⟩ := (mem_candidates f h c).mp (best_mem _ _ _ hb)
        refine ⟨c.score, hf, by rw [hc] at hok; exact hok.1, hok.2, fun d t hd => ?_⟩
        rw [← hc]
        exact best_first _ _ _ hb _ ((mem_candidates f h (candidate f d t)).mpr ⟨hd, rfl⟩)
      · cases hc
  · rintro ⟨s, hf, hr, h0, hfirst⟩
    have hm : candidate f n s ∈ f.candidates f.table := (mem_candidates f h (candidate f n s)).mpr ⟨hf, rfl⟩
    cases hb : best f.current (f.candidates f.table) with
    | none => rw [best_none _ _ hb] at hm; cases hm
    | some c =>
      obtain ⟨hc, he⟩ := (mem_candidates f h c).mp (best_mem _ _ _ hb)
      have hn : n = c.name := by
        have h₁ := hfirst _ _ hc
        rw [← he] at h₁
        exact notAfter_antisymm h₁ (best_first _ _ _ hb _ hm)
      subst hn
      rw [hf] at hc; cases hc
      rw [he]; simp [candidate, hr, h0]

/-- **A resource that is to be stopped gets no node.** -/
theorem choose_stopped (f : Facts) (h : (f.nodes.map (·.name)).Nodup) (hm : f.managedAtLast = true)
    (hs : f.stopped = true ∨ f.stopAll = true) : f.choose = none := by
  cases ha : f.stopAll with
  | true => simp [Facts.choose, hm, ha]
  | false =>
    have hs : f.stopped = true := by simpa [ha] using hs
    have hch : f.choose = chooseNode f.current (f.candidates f.table) := by simp [Facts.choose, hm, ha]
    rw [hch, chooseNode]
    cases hb : best f.current (f.candidates f.table) with
    | none => rfl
    | some c =>
      obtain ⟨⟨n, e⟩, hmem, rfl⟩ := List.mem_map.mp (best_mem _ _ _ hb)
      simp only
      split
      · rename_i hok
        obtain ⟨hr, h0⟩ := Bool.and_eq_true_iff.mp hok
        obtain ⟨m, hm, hn⟩ := List.any_eq_true.mp hr
        have hn : m.name = n := of_decide_eq_true (Bool.and_eq_true_iff.mp hn).1
        have hl := (lookup_of_mem (keys_table f h)).mp hmem
        have hb : ∀ t, f.nodes.foldl (fun t m => Allowed.give t m.name m.weight (-scoreInfinity)) t =
            f.nodes.foldl (fun t m => if (fun _ : NodeFacts => true) m then t.give m.name m.weight (-scoreInfinity) else t) t :=
          fun _ => rfl
        rw [Facts.table, Facts.stopEverywhere, ite_eq_left hs, hb, lookup_bans _ _ _ h] at hl
        have hf : (f.nodes.find? (·.name = n)).isSome := List.find?_isSome.mpr ⟨m, hm, by simpa using hn⟩
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hf
        rw [hx] at hl
        have he := Option.some.inj hl
        have h0 := of_decide_eq_true h0
        rw [← he] at h0
        simp only [given, addScores_minus_right] at h0
        have hi : scoreInfinity = 1000000 := rfl
        omega
      · rfl

/-- **If no node is chosen**, every node that can run resources has a negative score or none. -/
theorem choose_none (f : Facts) (h : Plain f) (hs : f.stopAll = false) (hc : f.choose = none) (n : String) (s : Int)
    (hf : finalAt f n = some s) (hr : canRunAt f n = true) : s < 0 := by
  have hm : candidate f n s ∈ f.candidates f.table := (mem_candidates f h (candidate f n s)).mpr ⟨hf, rfl⟩
  rw [choose_eq f h hs, chooseNode] at hc
  cases hb : best f.current (f.candidates f.table) with
  | none => rw [best_none _ _ hb] at hm; cases hm
  | some c =>
    rw [hb] at hc
    have hle := compared_le (best_first _ _ _ hb _ hm)
    simp only [Candidate.compared, candidate, hr, ite_true] at hle
    have hi : scoreInfinity = 1000000 := rfl
    cases hcr : c.canRun with
    | false => simp only [hcr, Bool.false_eq_true, ite_false] at hle; omega
    | true =>
      simp only [hcr, ite_true] at hle
      simp only [hcr, Bool.true_and, decide_eq_true_eq] at hc
      split at hc
      · cases hc
      · omega

end PcmkVerif.Proofs.Placement
