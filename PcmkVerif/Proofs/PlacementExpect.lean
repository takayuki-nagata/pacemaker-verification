-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement.Expect
import PcmkVerif.Proofs.PlacementSpec

/-!
# Placement: the model against the expected properties

`PcmkVerif.Model.Placement.Expect` says what the properties are: expectations of this project, not of the specification. Here they are asked
of `place`, the model's choice for the input of the specification.

* `expect_banned`: a resource is not placed where a constraint forbids it, also for inputs of which the specification
  says nothing. For a resource that is active on several nodes, which the model leaves out, `place` takes the first of them, so there
  the theorem says nothing about Pacemaker;
* `expect_stays`, `expect_loserIrrelevant` and `expect_preferenceKeeps`: a resource stays where it is, when it was placed there, when another node is
  lost, and when that node is preferred more; for the inputs of which the specification says something (`onValid`), ties and sums that reach
  `INFINITY` included;
* `expect_optIn`: in an opt-in cluster a resource is placed only where a constraint names the node, if the health of nodes is not
  used; with it that is not so (`expect_optIn_not`), as a positive health enables a node.
-/

namespace PcmkVerif.Proofs.Placement

open PcmkVerif.Model PcmkVerif.Model.Placement PcmkVerif.Model.Placement.Expect
open PcmkVerif.Spec (infinity)
open PcmkVerif.Spec.Placement (Valid)

/-! ## What is banned -/

/-- The table has the node, and with `-INFINITY` wherever it has it. -/
def Banned (n : String) (t : Allowed) : Prop := (∃ e, (n, e) ∈ t) ∧ ∀ e, (n, e) ∈ t → e.score = -scoreInfinity

theorem mem_of_lookup {t : Allowed} {n : String} {e : Entry} (h : t.lookup n = some e) : (n, e) ∈ t := by
  induction t with
  | nil => cases h
  | cons p t ih =>
    obtain ⟨k, x⟩ := p
    rw [List.lookup_cons] at h
    by_cases hn : n = k
    · subst hn; simp only [beq_self_eq_true, Option.some.injEq] at h; simp [h]
    · have hb : (n == k) = false := beq_eq_false_iff_ne.mpr hn
      rw [hb] at h; exact List.mem_cons_of_mem _ (ih h)

theorem lookup_isSome_of_mem {t : Allowed} {n : String} {e : Entry} (h : (n, e) ∈ t) : ∃ x, t.lookup n = some x := by
  induction t with
  | nil => cases h
  | cons p t ih =>
    obtain ⟨k, x⟩ := p
    rw [List.lookup_cons]
    by_cases hn : n = k
    · exact ⟨x, by simp [hn]⟩
    · have hb : (n == k) = false := beq_eq_false_iff_ne.mpr hn
      rw [hb]
      rcases List.mem_cons.mp h with he | h
      · exact absurd (Prod.mk.inj he).1 hn
      · exact ih h

theorem banned_lookup {n : String} {t : Allowed} (h : Banned n t) : ∃ e, t.lookup n = some e ∧ e.score = -scoreInfinity := by
  obtain ⟨⟨e, he⟩, hall⟩ := h
  obtain ⟨x, hx⟩ := lookup_isSome_of_mem he
  exact ⟨x, hx, hall x (mem_of_lookup hx)⟩

theorem banned_put_self (n : String) (t : Allowed) (e : Entry) (h : e.score = -scoreInfinity) : Banned n (t.put n e) := by
  refine ⟨⟨e, by simp [Allowed.put]⟩, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with he | hx
  · rw [(Prod.mk.inj he).2]; exact h
  · exact absurd rfl (of_decide_eq_true (List.mem_filter.mp hx).2)

theorem banned_put_other {n m : String} (hn : n ≠ m) {t : Allowed} (e : Entry) (h : Banned n t) : Banned n (t.put m e) := by
  obtain ⟨⟨x, hx⟩, hall⟩ := h
  refine ⟨⟨x, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simpa using hn⟩)⟩, fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with he | hy
  · exact absurd (Prod.mk.inj he).1 hn
  · exact hall y (List.mem_filter.mp hy).1

theorem banned_give {n : String} (m : String) (own s : Int) {t : Allowed} (h : Banned n t) : Banned n (t.give m own s) := by
  rw [Allowed.give]
  by_cases hn : n = m
  · subst hn
    obtain ⟨e, he, hs⟩ := banned_lookup h
    exact banned_put_self _ _ _ (by simp [he, hs, addScores_minus_left])
  · exact banned_put_other hn _ h

theorem banned_applyScore {n : String} (d : Discovery) (s : String × Int) {t : Allowed} (h : Banned n t) :
    Banned n (applyScore d t s) := by
  rw [applyScore]
  by_cases hn : n = s.1
  · subst hn
    obtain ⟨e, he, hs⟩ := banned_lookup h
    exact banned_put_self _ _ _ (by simp [he, hs, addScores_minus_left])
  · exact banned_put_other hn _ h

theorem banned_fold {α : Type} {n : String} (op : Allowed → α → Allowed) (h : ∀ t a, Banned n t → Banned n (op t a)) :
    ∀ (l : List α) (t : Allowed), Banned n t → Banned n (l.foldl op t)
  | [], _, ht => ht
  | a :: l, t, ht => banned_fold op h l _ (h t a ht)

/-- A step that bans makes the node banned at the end, if no step undoes it. -/
theorem banned_fold_mem {α : Type} {n : String} (op : Allowed → α → Allowed) (h : ∀ t a, Banned n t → Banned n (op t a)) {a : α}
    (ha : ∀ t, Banned n (op t a)) : ∀ (l : List α) (t : Allowed), a ∈ l → Banned n (l.foldl op t)
  | b :: l, t, hm => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact banned_fold op h l _ (ha t)
    · exact banned_fold_mem op h ha l _ hm

theorem banned_applyConstraint {n : String} (next : Option String) (c : Constraint) {t : Allowed} (h : Banned n t) :
    Banned n (applyConstraint next t c) := by
  rw [applyConstraint]; split
  · exact h
  · exact banned_fold _ (fun _ s => banned_applyScore _ s) _ _ h

theorem banned_table {f : Facts} {n : String} {c : Constraint} (hc : c ∈ f.configured) (hr : c.role = none)
    (hs : (n, -scoreInfinity) ∈ c.scores) : Banned n f.table := by
  have h1 : Banned n (f.locate (f.pin f.initial)) := by
    refine banned_fold_mem _ (fun _ x => banned_applyConstraint _ x) (a := c) (fun t => ?_) _ _ ?_
    · rw [applyConstraint, ite_eq_right (by simp [hr])]
      refine banned_fold_mem _ (fun _ s => banned_applyScore _ s) (fun t => ?_) _ _ hs
      rw [applyScore]
      exact banned_put_self _ _ _ (by cases t.lookup n <;> simp [addScores_minus_right])
    · rw [Facts.applied, List.mem_reverse, List.mem_append]; exact .inr hc
  have h2 : Banned n (f.stick (f.locate (f.pin f.initial))) := by
    rw [Facts.stick]; split
    · exact banned_give _ _ _ h1
    · exact h1
  have h3 := banned_fold f.checkThreshold (fun t m ht => by
    rw [Facts.checkThreshold]; split
    · exact banned_give _ _ _ ht
    · exact ht) f.nodes _ h2
  have h4 : ∀ b t, Banned n t → Banned n (applyExclusive b t) := by
    intro b t ht
    rw [applyExclusive]; split
    · obtain ⟨⟨e, he⟩, hall⟩ := ht
      refine ⟨⟨_, List.mem_map_of_mem he⟩, fun x hx => ?_⟩
      obtain ⟨⟨k, y⟩, hy, e⟩ := List.mem_map.mp hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      split
      · exact hall y hy
      · rfl
    · exact ht
  rw [Facts.table, Facts.stopEverywhere]; split
  · exact banned_fold _ (fun t m ht => banned_give _ _ _ ht) _ _ (h4 _ _ h3)
  · exact h4 _ _ h3

/-- **A resource is not placed where a constraint forbids it.** -/
theorem expect_banned (weight : Spec.Placement.Node → Int) : expectBanned (place weight) := by
  intro c nodes locations r hm l hl name hs hp
  have hch : place weight c nodes locations r =
      if c.stopAll = true then none else
        chooseNode r.active.head? ((factsOf weight c nodes locations r).candidates (factsOf weight c nodes locations r).table) := by
    simp [place, Facts.choose, factsOf, hm]
  rw [hch] at hp
  split at hp
  · cases hp
  · rw [chooseNode] at hp
    cases hb : best r.active.head? ((factsOf weight c nodes locations r).candidates (factsOf weight c nodes locations r).table) with
    | none => rw [hb] at hp; cases hp
    | some x =>
      rw [hb] at hp
      obtain ⟨⟨k, e⟩, hmem, rfl⟩ := List.mem_map.mp (best_mem _ _ _ hb)
      simp only at hp
      split at hp
      · rename_i hok
        obtain ⟨hr, h0⟩ := Bool.and_eq_true_iff.mp hok
        obtain rfl := Option.some.inj hp
        obtain ⟨_, hnode, hn⟩ := List.any_eq_true.mp hr
        obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hnode
        have hn : m.name = k := of_decide_eq_true (Bool.and_eq_true_iff.mp hn).1
        have hban : Banned k (factsOf weight c nodes locations r).table := by
          refine banned_table (c := constraintOf nodes l) (List.mem_map_of_mem hl) rfl ?_
          exact List.mem_filterMap.mpr ⟨m, hm', by rw [hn, hs]; rfl⟩
        have := hban.2 e hmem
        have h0 := of_decide_eq_true h0
        have hi : scoreInfinity = 1000000 := rfl
        omega
      · cases hp

/-! ## What stays -/

/-- The choice for the inputs of which the specification says something, none for others. -/
noncomputable def onValid (place : Placer) : Placer := fun c nodes locations r =>
  open Classical in if Valid c nodes locations r then place c nodes locations r else none

theorem onValid_some {p : Placer} {c : Spec.Placement.Cluster} {nodes : List Spec.Placement.Node}
    {locations : List Spec.Placement.Location} {r : Spec.Placement.Resource} {name : String} :
    onValid p c nodes locations r = some name ↔ Valid c nodes locations r ∧ p c nodes locations r = some name := by
  rw [onValid]; split <;> simp [*]

/-- The final score from the one with the stickiness: `-INFINITY` if the node is out of the question. -/
def shape (out barred : Bool) (o : Option Int) : Option Int :=
  if out then some (-scoreInfinity) else o.map fun s => if barred then -scoreInfinity else s

def barredAt (f : Facts) (n : String) : Bool := f.configured.any (·.discovery = .exclusive) && !exclusiveAt f n

theorem finalAt_shape (f : Facts) (n : String) : finalAt f n = shape (exhaustedAt f n) (barredAt f n) (stuckAt f n) := by
  simp only [finalAt, shape, barredAt, Bool.and_eq_true, Bool.not_eq_true']

theorem shape_nonneg {x b : Bool} {o : Option Int} {s : Int} (h : shape x b o = some s) (h0 : 0 ≤ s) :
    x = false ∧ b = false ∧ o = some s := by
  have hi : scoreInfinity = 1000000 := rfl
  rw [shape] at h
  cases x with
  | true => have := Option.some.inj h; omega
  | false =>
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp h
    cases b with
    | true => simp only [ite_true] at e; omega
    | false => exact ⟨rfl, rfl, by rw [hy]; exact congrArg some e⟩

theorem shape_mono {x b : Bool} {o o' : Option Int} (h : ∀ t', o' = some t' → ∃ t, o = some t ∧ t' ≤ t) :
    ∀ t', shape x b o' = some t' → ∃ t, shape x b o = some t ∧ t' ≤ t := by
  intro t' ht
  rw [shape] at ht ⊢
  cases x with
  | true => exact ⟨_, rfl, by have := Option.some.inj ht; omega⟩
  | false =>
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨t, rfl, hle⟩ := h y hy
    cases b with
    | true => exact ⟨_, rfl, by simp only [ite_true] at e ⊢; omega⟩
    | false => exact ⟨_, rfl, by simp only [Bool.false_eq_true, ite_false] at e ⊢; omega⟩

theorem foldl_range : ∀ (l : List Int) (x : Int), Spec.InRange x → Spec.InRange (l.foldl addScores x)
  | [], _, h => h
  | s :: l, x, _ => foldl_range l _ (addScores_inRange x s)

theorem foldl_mono : ∀ (l : List Int) {x y : Int}, x ≤ y → l.foldl addScores x ≤ l.foldl addScores y
  | [], _, _, h => h
  | s :: l, _, _, h => foldl_mono l (addScores_mono s h)

theorem locatedAt_range {f : Facts} {n : String} {s : Int} (h : locatedAt f n = some s) : Spec.InRange s := by
  have := foldl_range (added f n) 0 inRange_zero
  rw [locatedAt] at h
  split at h
  · rw [← Option.some.inj h]; exact this
  · split at h
    · cases h
    · rw [← Option.some.inj h]; exact this

theorem finalAt_range {f : Facts} {n : String} {s : Int} (h : finalAt f n = some s) : Spec.InRange s := by
  have h1 : Spec.InRange (-scoreInfinity) := by simp [Spec.InRange, infinity, scoreInfinity]
  rw [finalAt] at h
  split at h
  · rw [← Option.some.inj h]; exact h1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    split
    · exact h1
    · rw [stuckAt] at hx
      split at hx
      · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx; exact addScores_inRange _ _
      · exact locatedAt_range hx

/-- The order of a node is kept if it does not lose and the other does not gain, or if it is the current one now. -/
theorem notAfter_keep {current current' : Option String} {a a' b b' : Candidate} (h : notAfter current a b = true)
    (ha : a'.name = a.name) (hb : b'.name = b.name) (h1 : a.compared ≤ a'.compared) (h2 : b'.compared ≤ b.compared)
    (hc : current' = current ∨ current' = some a'.name) : notAfter current' a' b' = true := by
  have hle := compared_le h
  by_cases he : a'.compared = b'.compared
  · rw [notAfter_of_eq he]
    rcases hc with rfl | hc
    · rw [ha, hb]; exact (notAfter_of_eq (by omega)).mp h
    · exact .inl hc
  · rw [notAfter_of_ne he]; exact decide_eq_true (by omega)

section

variable {weight : Spec.Placement.Node → Int} {c : Spec.Placement.Cluster} {nodes : List Spec.Placement.Node}
  {locations : List Spec.Placement.Location} {r : Spec.Placement.Resource} {name : String}

/-- A resource that is placed is not managed and active there, or managed and not to be stopped. -/
theorem placed_cases (hv : Valid c nodes locations r) (h : place weight c nodes locations r = some name) :
    (r.managed = false ∧ r.active.head? = some name) ∨ (r.managed = true ∧ r.stopped = false ∧ c.stopAll = false) := by
  cases hm : r.managed with
  | false => left; refine ⟨rfl, ?_⟩; rw [← h]; simp [place, Facts.choose, factsOf, hm]
  | true =>
    right
    have hs : ¬ (r.stopped = true ∨ c.stopAll = true) := by
      intro hs
      have hn : ((factsOf weight c nodes locations r).nodes.map (·.name)).Nodup := by
        simpa [factsOf, nodeOf, Function.comp_def] using hv.distinctNames
      have := choose_stopped (factsOf weight c nodes locations r) hn hm hs
      rw [place, this] at h; cases h
    simpa using hs

theorem compared_of_canRun {f : Facts} {n : String} (h : canRunAt f n = true) (s : Int) : (candidate f n s).compared = s := by
  simp [Candidate.compared, candidate, h]

theorem compared_mono {f : Facts} {n : String} {s t : Int} (h : s ≤ t) :
    (candidate f n s).compared ≤ (candidate f n t).compared := by
  cases hr : canRunAt f n <;> simp [Candidate.compared, candidate, hr, h]

end

/-- **A resource stays where it was placed.** -/
theorem expect_stays (weight : Spec.Placement.Node → Int) : expectStays (onValid (place weight)) := by
  intro c nodes locations r name hst h
  obtain ⟨hv, h⟩ := onValid_some.mp h
  have hcases := placed_cases hv h
  have hname : name ∈ nodes.map Spec.Placement.Node.name := by
    rcases hcases with ⟨_, ha⟩ | ⟨hm, hs, ha⟩
    · exact hv.activeOnce.2 name (List.mem_of_mem_head? ha)
    · obtain ⟨_, _, hr, _⟩ := (choose_some _ (plain hv hm hs) ha name).mp h
      obtain ⟨_, hn, hr⟩ := List.any_eq_true.mp hr
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hn
      exact List.mem_map.mpr ⟨m, hm', of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1⟩
  have hv' : Valid c nodes locations { r with active := [name] } :=
    ⟨hv.distinctNames, hv.optionsInRange, hv.indicatorsInRange, hv.scoresInRange, hv.attributesPresent, hv.exclusiveApplies,
      hv.stickinessInRange, hv.thresholdInRange, hv.startsNotFatal, by simp, by simpa using hname⟩
  refine onValid_some.mpr ⟨hv', ?_⟩
  rcases hcases with ⟨hm, _⟩ | ⟨hm, hs, ha⟩
  · simp [place, Facts.choose, factsOf, hm]
  · obtain ⟨s, hf, hr, h0, hfirst⟩ := (choose_some _ (plain hv hm hs) ha name).mp h
    refine (choose_some _ (plain hv' hm hs) ha name).mpr ?_
    rw [finalAt_shape] at hf
    obtain ⟨hx, hb, hsome⟩ := shape_nonneg hf h0
    have hstuck : ∃ s', stuckAt (factsOf weight c nodes locations { r with active := [name] }) name = some s' ∧ s ≤ s' := by
      rw [stuckAt] at hsome ⊢
      have hl : locatedAt (factsOf weight c nodes locations { r with active := [name] }) name =
        locatedAt (factsOf weight c nodes locations r) name := rfl
      rw [hl]
      have hc : (factsOf weight c nodes locations { r with active := [name] }).current = some name := rfl
      have hk : (factsOf weight c nodes locations { r with active := [name] }).stickiness =
        (factsOf weight c nodes locations r).stickiness := rfl
      simp only [hc, hk, true_and]
      split at hsome
      · rename_i hcond
        exact ⟨s, by rw [ite_eq_left hcond.2, hsome], by omega⟩
      · split
        · refine ⟨_, by rw [hsome]; rfl, le_addScores (locatedAt_range hsome).2 hst⟩
        · exact ⟨s, hsome, by omega⟩
    obtain ⟨s', hs', hle⟩ := hstuck
    have hf' : finalAt (factsOf weight c nodes locations { r with active := [name] }) name = some s' := by
      rw [finalAt_shape, hs']
      show shape (exhaustedAt (factsOf weight c nodes locations r) name) (barredAt (factsOf weight c nodes locations r) name) _ = _
      rw [hx, hb]; rfl
    refine ⟨s', hf', hr, by omega, fun d t ht => ?_⟩
    by_cases hd : d = name
    · subst hd; rw [hf'] at ht; rw [Option.some.inj ht]; exact notAfter_refl _ _
    · have hmono : ∀ t', stuckAt (factsOf weight c nodes locations { r with active := [name] }) d = some t' →
          ∃ t, stuckAt (factsOf weight c nodes locations r) d = some t ∧ t' ≤ t := by
        intro t' h
        rw [stuckAt, ite_eq_right (fun h => hd (Option.some.inj h.1).symm)] at h
        have h : locatedAt (factsOf weight c nodes locations r) d = some t' := h
        rw [stuckAt, h]
        split
        · exact ⟨_, rfl, le_addScores (locatedAt_range h).2 hst⟩
        · exact ⟨_, rfl, by omega⟩
      rw [finalAt_shape] at ht
      obtain ⟨u, hu, hle'⟩ := shape_mono hmono t ht
      have hu : finalAt (factsOf weight c nodes locations r) d = some u := by rw [finalAt_shape]; exact hu
      refine notAfter_keep (hfirst d u hu) rfl rfl ?_ ?_ (.inr rfl)
      · rw [compared_of_canRun hr, compared_of_canRun (f := factsOf weight c nodes locations { r with active := [name] }) hr]; exact hle
      · exact compared_mono (f := factsOf weight c nodes locations r) hle'

/-- A node without what differs when it is lost: whether it can run resources, and its own score. -/
def strip (n : NodeFacts) : NodeFacts := { n with canRun := true, weight := 0 }

theorem find_strip (ns : List NodeFacts) (n : String) :
    (ns.map strip).find? (·.name = n) = (ns.find? (·.name = n)).map strip := by
  rw [List.find?_map]; rfl

/-- The final scores do not depend on it. -/
theorem finalAt_strip (f : Facts) (n : String) : finalAt { f with nodes := f.nodes.map strip } n = finalAt f n := by
  have ha : added { f with nodes := f.nodes.map strip } n = added f n := by
    simp only [added, find_strip, Option.map_map]; rfl
  have hl : locatedAt { f with nodes := f.nodes.map strip } n = locatedAt f n := by
    simp only [locatedAt, ha, find_strip, Option.isSome_map]
  have hx : exhaustedAt { f with nodes := f.nodes.map strip } n = exhaustedAt f n := by
    simp only [exhaustedAt, find_strip, Option.any_map]; rfl
  have hs : stuckAt { f with nodes := f.nodes.map strip } n = stuckAt f n := by
    simp only [stuckAt, hl]
  simp only [finalAt, hx, hs]; rfl

/-- **The loss of a node on which the resource is not placed does not move it.** -/
theorem expect_loserIrrelevant (weight : Spec.Placement.Node → Int) : expectLoserIrrelevant (onValid (place weight)) := by
  intro c before n after locations r name _ hne _ h
  obtain ⟨hv, h⟩ := onValid_some.mp h
  have hnames : (before ++ { n with canRun := false } :: after).map Spec.Placement.Node.name =
      (before ++ n :: after).map Spec.Placement.Node.name := by simp
  have hback : ∀ m ∈ before ++ { n with canRun := false } :: after, ∃ m' ∈ before ++ n :: after,
      m'.name = m.name ∧ m'.indicators = m.indicators := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨m, by simp [hm], rfl, rfl⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨n, by simp, rfl, rfl⟩
      · exact ⟨m, by simp [hm], rfl, rfl⟩
  have hv' : Valid c (before ++ { n with canRun := false } :: after) locations r := by
    refine ⟨by rw [hnames]; exact hv.distinctNames, hv.optionsInRange, ?_, ?_, ?_, ?_, hv.stickinessInRange,
      hv.thresholdInRange, ?_, by rw [hnames]; exact hv.activeOnce⟩
    · intro m hm s hs
      obtain ⟨m', hm', _, hi⟩ := hback m hm
      exact hv.indicatorsInRange m' hm' s (by rw [hi]; exact hs)
    · intro l hl m hm s hs
      obtain ⟨m', hm', hn, _⟩ := hback m hm
      exact hv.scoresInRange l hl m' hm' s (by rw [hn]; exact hs)
    · intro l hl sat value he m hm hs
      obtain ⟨m', hm', hn, _⟩ := hback m hm
      rw [← hn] at hs ⊢; exact hv.attributesPresent l hl sat value he m' hm' hs
    · intro l hl he
      obtain ⟨m, hm, hs⟩ := hv.exclusiveApplies l hl he
      rcases List.mem_append.mp hm with hm | hm
      · exact ⟨m, by simp [hm], hs⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨{ m with canRun := false }, by simp, hs⟩
        · exact ⟨m, by simp [hm], hs⟩
    · intro h0 m hm
      obtain ⟨m', hm', hn, _⟩ := hback m hm
      rw [← hn]; exact hv.startsNotFatal h0 m' hm'
  refine onValid_some.mpr ⟨hv', ?_⟩
  rcases placed_cases hv h with ⟨hm, ha⟩ | ⟨hm, hs, ha⟩
  · simpa [place, Facts.choose, factsOf, hm] using ha
  · obtain ⟨s, hf, hr, h0, hfirst⟩ := (choose_some _ (plain hv hm hs) ha name).mp h
    refine (choose_some _ (plain hv' hm hs) ha name).mpr ?_
    have hfacts : ({ factsOf weight c (before ++ { n with canRun := false } :: after) locations r with
          nodes := (factsOf weight c (before ++ { n with canRun := false } :: after) locations r).nodes.map strip } : Facts) =
        { factsOf weight c (before ++ n :: after) locations r with
          nodes := (factsOf weight c (before ++ n :: after) locations r).nodes.map strip } := by
      have h1 : (before ++ { n with canRun := false } :: after).map (strip ∘ nodeOf weight c r) =
          (before ++ n :: after).map (strip ∘ nodeOf weight c r) := by
        simp only [List.map_append, List.map_cons]; rfl
      have h2 : constraintOf (before ++ { n with canRun := false } :: after) = constraintOf (before ++ n :: after) := by
        funext l; simp only [constraintOf, List.filterMap_append, List.filterMap_cons]
      simp only [factsOf, List.map_map, h1, h2]
    have hfin : ∀ d, finalAt (factsOf weight c (before ++ { n with canRun := false } :: after) locations r) d =
        finalAt (factsOf weight c (before ++ n :: after) locations r) d := by
      intro d; rw [← finalAt_strip, hfacts, finalAt_strip]
    have hrun : ∀ d, canRunAt (factsOf weight c (before ++ { n with canRun := false } :: after) locations r) d =
        (canRunAt (factsOf weight c (before ++ n :: after) locations r) d && decide (n.name ≠ d)) := by
      intro d
      have hd : canRunAt (factsOf weight c (before ++ n :: after) locations r) d =
          (canRunAt (factsOf weight c before locations r) d ||
            ((decide (n.name = d) && n.canRun) || canRunAt (factsOf weight c after locations r) d)) := by
        simp only [canRunAt, factsOf, List.map_append, List.map_cons, List.any_append, List.any_cons]; rfl
      have hd' : canRunAt (factsOf weight c (before ++ { n with canRun := false } :: after) locations r) d =
          (canRunAt (factsOf weight c before locations r) d || canRunAt (factsOf weight c after locations r) d) := by
        simp only [canRunAt, factsOf, List.map_append, List.map_cons, List.any_append, List.any_cons, nodeOf, Bool.and_false,
          Bool.false_or]
      have hnot : ∀ l : List Spec.Placement.Node, (∀ m ∈ l, m.name ≠ n.name) →
          canRunAt (factsOf weight c l locations r) n.name = false := by
        intro l hl
        rw [canRunAt, List.any_eq_false]
        intro x hx
        obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hx
        have : (nodeOf weight c r m).name ≠ n.name := hl m hmem
        simp [this]
      rw [hd, hd']
      by_cases he : n.name = d
      · subst he
        have hnd := hv.distinctNames
        rw [List.map_append, List.map_cons, List.nodup_append] at hnd
        rw [hnot before fun m hm e => hnd.2.2 m.name (List.mem_map_of_mem hm) n.name (by simp) e,
          hnot after fun m hm e => (List.nodup_cons.mp hnd.2.1).1 (e ▸ List.mem_map_of_mem hm)]
        simp
      · simp [he]
    refine ⟨s, by rw [hfin]; exact hf, by rw [hrun, hr]; simpa using hne, h0, fun d t ht => ?_⟩
    rw [hfin] at ht
    refine notAfter_keep (hfirst d t ht) rfl rfl ?_ ?_ (.inl rfl)
    · rw [compared_of_canRun hr, compared_of_canRun (by rw [hrun, hr]; simpa using hne)]; omega
    · simp only [Candidate.compared, candidate, hrun]
      have h1 := (finalAt_range ht).1
      have hi : scoreInfinity = infinity := rfl
      have key : ∀ b p : Bool, (if (b && p) = true then t else -scoreInfinity) ≤ if b = true then t else -scoreInfinity := by
        intro b p; cases b <;> cases p <;> simp <;> omega
      exact key _ _

/-- **One more preference for the node where a resource is placed does not drive it away.** -/
theorem expect_preferenceKeeps (weight : Spec.Placement.Node → Int) : expectPreferenceKeeps (onValid (place weight)) := by
  intro c nodes before after r name score h0s h1s h
  obtain ⟨hv, h⟩ := onValid_some.mp h
  let new : Spec.Placement.Location := { preference := .node name score }
  have hmem : ∀ l ∈ before ++ new :: after, l = new ∨ l ∈ before ++ after := by
    intro l hl; simp only [List.mem_append, List.mem_cons] at hl ⊢
    rcases hl with hl | hl | hl
    · exact .inr (.inl hl)
    · exact .inl hl
    · exact .inr (.inr hl)
  have hnew : ∀ d, new.preference.scoreOn d = if d = name then some score else none := fun _ => rfl
  have hv' : Valid c nodes (before ++ new :: after) r := by
    refine ⟨hv.distinctNames, hv.optionsInRange, hv.indicatorsInRange, ?_, ?_, ?_, hv.stickinessInRange, hv.thresholdInRange,
      hv.startsNotFatal, hv.activeOnce⟩
    · intro l hl n hn s hs
      rcases hmem l hl with rfl | hl
      · rw [hnew] at hs
        split at hs
        · rw [← Option.some.inj hs]; exact ⟨by simp only [infinity] at *; omega, h1s⟩
        · cases hs
      · exact hv.scoresInRange l hl n hn s hs
    · intro l hl sat value he n hn hs
      rcases hmem l hl with rfl | hl
      · cases he
      · exact hv.attributesPresent l hl sat value he n hn hs
    · intro l hl he
      rcases hmem l hl with rfl | hl
      · cases he
      · exact hv.exclusiveApplies l hl he
  refine onValid_some.mpr ⟨hv', ?_⟩
  rcases placed_cases hv h with ⟨hm, ha⟩ | ⟨hm, hs, ha⟩
  · simpa [place, Facts.choose, factsOf, hm] using ha
  · obtain ⟨s, hf, hr, h0, hfirst⟩ := (choose_some _ (plain hv hm hs) ha name).mp h
    refine (choose_some _ (plain hv' hm hs) ha name).mpr ?_
    have hlook : ∀ d, (constraintOf nodes new).scores.lookup d =
        if (nodes.find? (·.name = d)).isSome ∧ d = name then some score else none := by
      intro d; rw [lookup_scores, hnew]; split <;> simp [*]
    have hmark : (factsOf weight c nodes (before ++ new :: after) r).configured.any (·.discovery = .exclusive) =
        (factsOf weight c nodes (before ++ after) r).configured.any (·.discovery = .exclusive) := by
      simp [factsOf, constraintOf, new]
    have hexcl : ∀ d, exclusiveAt (factsOf weight c nodes (before ++ new :: after) r) d =
        exclusiveAt (factsOf weight c nodes (before ++ after) r) d := by
      intro d; simp [exclusiveAt, factsOf, constraintOf, new]
    have hbar : ∀ d, barredAt (factsOf weight c nodes (before ++ new :: after) r) d =
        barredAt (factsOf weight c nodes (before ++ after) r) d := fun d => by rw [barredAt, hmark, hexcl, barredAt]
    -- the scores that are added for a node: for this one, there is one more
    have hadd : ∀ d, ∃ l₁ l₂, added (factsOf weight c nodes (before ++ after) r) d = l₁ ++ l₂ ∧
        added (factsOf weight c nodes (before ++ new :: after) r) d =
          l₁ ++ (((constraintOf nodes new).scores.lookup d).toList ++ l₂) := by
      intro d
      refine ⟨(after.map (constraintOf nodes)).reverse.filterMap (·.scores.lookup d),
        (before.map (constraintOf nodes)).reverse.filterMap (·.scores.lookup d) ++
          (((factsOf weight c nodes (before ++ after) r).nodes.find? (·.name = d)).map
            (healthPart (factsOf weight c nodes (before ++ after) r))).getD [], ?_, ?_⟩
      · simp only [added, factsOf, List.map_append, List.reverse_append, List.filterMap_append, List.append_assoc]
      · simp only [added, factsOf, List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.filterMap_append,
          List.append_assoc, List.filterMap_cons, List.filterMap_nil]
        cases (constraintOf nodes new).scores.lookup d <;> rfl
    have hother : ∀ d, d ≠ name → stuckAt (factsOf weight c nodes (before ++ new :: after) r) d =
        stuckAt (factsOf weight c nodes (before ++ after) r) d := by
      intro d hd
      obtain ⟨l₁, l₂, h1, h2⟩ := hadd d
      rw [hlook, ite_eq_right (fun h => hd h.2), Option.toList_none, List.nil_append, ← h1] at h2
      have hl : locatedAt (factsOf weight c nodes (before ++ new :: after) r) d =
          locatedAt (factsOf weight c nodes (before ++ after) r) d := by rw [locatedAt, h2]; rfl
      rw [stuckAt, hl]; rfl
    have hthis : ∀ x, locatedAt (factsOf weight c nodes (before ++ after) r) name = some x →
        ∃ y, locatedAt (factsOf weight c nodes (before ++ new :: after) r) name = some y ∧ x ≤ y := by
      intro x hx
      obtain ⟨l₁, l₂, h1, h2⟩ := hadd name
      have hxe : x = (l₁ ++ l₂).foldl addScores 0 := by
        rw [locatedAt, h1] at hx
        split at hx
        · exact (Option.some.inj hx).symm
        · split at hx
          · cases hx
          · exact (Option.some.inj hx).symm
      have hle : x ≤ (added (factsOf weight c nodes (before ++ new :: after) r) name).foldl addScores 0 := by
        rw [hxe, h2, hlook]
        split
        · simp only [Option.toList_some, List.singleton_append, List.foldl_append, List.foldl_cons]
          exact foldl_mono _ (le_addScores (foldl_range l₁ 0 inRange_zero).2 h0s)
        · simp
      have hne : added (factsOf weight c nodes (before ++ new :: after) r) name = [] →
          added (factsOf weight c nodes (before ++ after) r) name = [] := by
        intro h
        rw [h2] at h
        rw [h1, (List.append_eq_nil_iff.mp h).1, (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2]; rfl
      rw [locatedAt] at hx ⊢
      by_cases hc : (factsOf weight c nodes (before ++ after) r).symmetric = true ∧
          ((factsOf weight c nodes (before ++ after) r).nodes.find? (·.name = name)).isSome
      · exact ⟨_, ite_eq_left hc, hle⟩
      · rw [ite_eq_right hc] at hx
        refine ⟨_, ?_, hle⟩
        rw [ite_eq_right (show ¬ ((factsOf weight c nodes (before ++ new :: after) r).symmetric = true ∧
          ((factsOf weight c nodes (before ++ new :: after) r).nodes.find? (·.name = name)).isSome) from hc), ite_eq_right]
        intro h; rw [hne h, ite_eq_left rfl] at hx; cases hx
    rw [finalAt_shape] at hf
    obtain ⟨hx, hb, hsome⟩ := shape_nonneg hf h0
    have hstuck : ∃ s', stuckAt (factsOf weight c nodes (before ++ new :: after) r) name = some s' ∧ s ≤ s' := by
      rw [stuckAt] at hsome ⊢
      by_cases hk : (factsOf weight c nodes (before ++ after) r).current = some name ∧
          1 ≤ (factsOf weight c nodes (before ++ after) r).stickiness
      · rw [ite_eq_left hk] at hsome
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hsome
        obtain ⟨y, hy, hle⟩ := hthis x hx
        exact ⟨_, by rw [ite_eq_left (show (factsOf weight c nodes (before ++ new :: after) r).current = some name ∧
          1 ≤ (factsOf weight c nodes (before ++ new :: after) r).stickiness from hk), hy]; rfl, addScores_mono _ hle⟩
      · rw [ite_eq_right hk] at hsome
        obtain ⟨y, hy, hle⟩ := hthis s hsome
        exact ⟨y, by rw [ite_eq_right (show ¬ ((factsOf weight c nodes (before ++ new :: after) r).current = some name ∧
          1 ≤ (factsOf weight c nodes (before ++ new :: after) r).stickiness) from hk), hy], hle⟩
    obtain ⟨s', hs', hle⟩ := hstuck
    have hf' : finalAt (factsOf weight c nodes (before ++ new :: after) r) name = some s' := by
      rw [finalAt_shape, hs', hbar, hb]
      show shape (exhaustedAt (factsOf weight c nodes (before ++ after) r) name) _ _ = _
      rw [hx]; rfl
    refine ⟨s', hf', hr, by omega, fun d t ht => ?_⟩
    by_cases hd : d = name
    · subst hd; rw [hf'] at ht; rw [Option.some.inj ht]; exact notAfter_refl _ _
    · have ht : finalAt (factsOf weight c nodes (before ++ after) r) d = some t := by
        rw [finalAt_shape] at ht ⊢; rw [← ht, hother d hd, hbar]; rfl
      refine notAfter_keep (hfirst d t ht) rfl rfl ?_ (Int.le_refl _) (.inl rfl)
      rw [compared_of_canRun hr, compared_of_canRun (f := factsOf weight c nodes (before ++ new :: after) r) hr]; exact hle

/-! ## Opt-in clusters -/

/-- **Where the health of nodes is not used, a resource is placed in an opt-in cluster only where a constraint names the node.** -/
theorem expect_optIn (weight : Spec.Placement.Node → Int) :
    expectOptIn (onValid fun c nodes locations r => place weight { c with strategy := .none } nodes locations r) := by
  intro c nodes locations r name hsym hm h
  obtain ⟨hv, h⟩ := onValid_some.mp h
  have hv' : Valid { c with strategy := .none } nodes locations r :=
    ⟨hv.distinctNames, hv.optionsInRange, hv.indicatorsInRange, hv.scoresInRange, hv.attributesPresent, hv.exclusiveApplies,
      hv.stickinessInRange, hv.thresholdInRange, hv.startsNotFatal, hv.activeOnce⟩
  rcases placed_cases hv' h with ⟨hm', _⟩ | ⟨_, hs, ha⟩
  · rw [hm] at hm'; cases hm'
  · obtain ⟨_, _, hp⟩ := place_at weight hv' (by simp)
    obtain ⟨score, hmay, hp⟩ := hp hm hs ha
    rw [h] at hp
    obtain ⟨hmem, s, hscore, _⟩ := hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
    have := hmay n hn
    rw [hscore] at this
    rcases this.2.1 with h | h | h
    · rw [show c.symmetric = true from h] at hsym; cases hsym
    · exact h
    · exact absurd rfl h.1

/-- **With it, a positive health enables a node that no constraint names.** -/
theorem expect_optIn_not (weight : Spec.Placement.Node → Int) : ¬ expectOptIn (onValid (place weight)) := by
  intro h
  let c : Spec.Placement.Cluster := { symmetric := false, strategy := .progressive, healthBase := 100 }
  let n : Spec.Placement.Node := { name := "a" }
  have hv : Valid c [n] [] {} := by
    refine ⟨by simp, ?_, ?_, by simp, by simp, by simp, ?_, ?_, ?_, by simp⟩
    · simp [c, Spec.InRange, infinity]
    · simp [n]
    · simp [infinity]
    · simp [infinity]
    · simp [infinity]
  have hp : place weight c [n] [] {} = some "a" := rfl
  obtain ⟨l, hl, _⟩ := h c [n] [] {} "a" rfl rfl (onValid_some.mpr ⟨hv, hp⟩)
  cases hl

end PcmkVerif.Proofs.Placement
