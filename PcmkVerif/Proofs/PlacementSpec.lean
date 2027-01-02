-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Placement
import PcmkVerif.Proofs.PlacementTable

/-!
# Placement: the model against the specification

`place` has the model choose a node for the input of the specification, which has numbers where the configuration has texts, and says of a
rule only on which nodes it is satisfied. What the model reads from the texts of the configuration (`Situation.facts`) is therefore not
in these theorems; the differential tests have it.

* `place_spec`: the choice is as documented, for every strategy of the health of nodes but `custom`, which the model treats as Pacemaker does;
* `place_not_spec`: so it is not for `custom`, which is documented not to take the health into account.
-/

namespace PcmkVerif.Proofs.Placement

open PcmkVerif.Model PcmkVerif.Model.Placement
open PcmkVerif.Spec (infinity)

/-! ## From the specification's input to the model's -/

/-- The strategy, as the model has it. -/
def strategyOf : Spec.Placement.HealthStrategy → Strategy
  | .none => .none
  | .migrateOnRed => .noRed
  | .onlyGreen => .onlyGreen
  | .progressive => .progressive
  | .custom => .custom

/-- The health of a node, as the model computes it. -/
def healthOf (c : Spec.Placement.Cluster) (n : Spec.Placement.Node) : Int :=
  let h := colours (strategyOf c.strategy) (toHealthScores c.health)
  sumHealth (strategyOf c.strategy) c.healthBase (n.indicators.map (Spec.Placement.Indicator.worth ⟨h.red, h.yellow, h.green⟩))

/-- A location constraint, as the model keeps it. -/
def constraintOf (nodes : List Spec.Placement.Node) (l : Spec.Placement.Location) : Constraint where
  scores := nodes.filterMap fun n => (l.preference.scoreOn n.name).map (n.name, ·)
  discovery := if l.exclusive then .exclusive else .always

/-- A node, as the model has it. Its own score is 0, as the specification knows none. `weight` is that score once the state of the
node is known. -/
def nodeOf (weight : Spec.Placement.Node → Int) (c : Spec.Placement.Cluster) (r : Spec.Placement.Resource)
    (n : Spec.Placement.Node) : NodeFacts where
  name := n.name
  weight := weight n
  canRun := n.canRun
  health := healthOf c n
  failures := r.failures n.name

/-- The input of the specification as what counts for the model. -/
def factsOf (weight : Spec.Placement.Node → Int) (c : Spec.Placement.Cluster) (nodes : List Spec.Placement.Node)
    (locations : List Spec.Placement.Location) (r : Spec.Placement.Resource) : Facts where
  symmetric := c.symmetric
  stopAll := c.stopAll
  strategy := strategyOf c.strategy
  managed := r.managed
  managedAtLast := r.managed
  stopped := r.stopped
  stickiness := r.stickiness
  threshold := r.threshold
  allowUnhealthy := r.allowUnhealthy
  nodes := nodes.map (nodeOf weight c r)
  configured := locations.map (constraintOf nodes)
  current := r.active.head?

/-- The model's choice. `weight` is the score of each node of its own once its state is known: `-INFINITY` for one that is offline or
shutting down. The theorems hold for any. -/
def place (weight : Spec.Placement.Node → Int) (c : Spec.Placement.Cluster) (nodes : List Spec.Placement.Node)
    (locations : List Spec.Placement.Location) (r : Spec.Placement.Resource) : Option String :=
  (factsOf weight c nodes locations r).choose

/-! ## Sums -/

theorem addScores_plus {x y : Int} (hx : Spec.InRange x) (hy : Spec.InRange y) : addScores x y = Spec.Placement.plus x y := by
  simp only [Spec.InRange, Spec.Placement.plus, Spec.clamp, infinity, addScores, scoreInfinity] at *
  repeat' (first | split | omega)

theorem sum_plus : ∀ (l : List Int) (x : Int), Spec.InRange x → (∀ s ∈ l, Spec.InRange s) →
    l.foldl addScores x = l.foldl Spec.Placement.plus x ∧ Spec.InRange (l.foldl addScores x)
  | [], x, hx, _ => ⟨rfl, hx⟩
  | s :: l, x, hx, h => by
    rw [List.foldl_cons, List.foldl_cons, ← addScores_plus hx (h s (by simp))]
    exact sum_plus l _ (addScores_inRange _ _) fun t ht => h t (by simp [ht])

theorem inRange_zero : Spec.InRange 0 := by simp [Spec.InRange, infinity]

/-- Scores added by the model are added as documented, in some order. -/
theorem maySum {l ordered : List Int} (h : ∀ s ∈ l, Spec.InRange s) (hp : ordered.Perm l) :
    Spec.Placement.MaySum l (ordered.foldl addScores 0) :=
  ⟨ordered, hp, (sum_plus ordered 0 inRange_zero fun s hs => h s (hp.mem_iff.mp hs)).1⟩

theorem addScores_zero' {x : Int} (h : Spec.InRange x) : addScores x 0 = x := addScores_zero h.1 h.2

/-! ## Health -/

section Given

variable {weight : Spec.Placement.Node → Int} {c : Spec.Placement.Cluster} {nodes : List Spec.Placement.Node}
  {locations : List Spec.Placement.Location} {r : Spec.Placement.Resource}

theorem colours_spec (c : Spec.Placement.Cluster) :
    let h := colours (strategyOf c.strategy) (toHealthScores c.health)
    (⟨h.red, h.yellow, h.green⟩ : Spec.Health) = Spec.Placement.healthValues c := by
  simp only [Spec.Placement.healthValues]
  cases c.strategy <;> rfl

theorem worth_inRange (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    ∀ s ∈ n.indicators.map (Spec.Placement.Indicator.worth (Spec.Placement.healthValues c)), Spec.InRange s := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  have h0 := inRange_zero
  have h1 : Spec.InRange (-infinity) := by simp [Spec.InRange, infinity]
  obtain ⟨hr, hy, hg, _⟩ := hv.optionsInRange
  cases i with
  | score x => exact hv.indicatorsInRange n hn x hi
  | red => simp only [Spec.Placement.Indicator.worth, Spec.Placement.healthValues]; cases c.strategy <;> assumption
  | yellow => simp only [Spec.Placement.Indicator.worth, Spec.Placement.healthValues]; cases c.strategy <;> assumption
  | green => simp only [Spec.Placement.Indicator.worth, Spec.Placement.healthValues]; cases c.strategy <;> assumption

theorem healthBase_inRange (hv : Spec.Placement.Valid c nodes locations r) :
    Spec.InRange (healthBase (strategyOf c.strategy) c.healthBase) := by
  rw [healthBase]; split
  · exact hv.optionsInRange.2.2.2
  · exact inRange_zero

theorem healthOf_eq (c : Spec.Placement.Cluster) (n : Spec.Placement.Node) :
    healthOf c n = (n.indicators.map (Spec.Placement.Indicator.worth (Spec.Placement.healthValues c))).foldl addScores
      (healthBase (strategyOf c.strategy) c.healthBase) := by
  have hf : (fun sum score => addScores score sum) = addScores := funext fun x => funext fun y => addScores_comm y x
  simp only [healthOf, sumHealth, hf]
  rw [← colours_spec c]

theorem healthOf_inRange (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    Spec.InRange (healthOf c n) := by
  rw [healthOf_eq]; exact (sum_plus _ _ (healthBase_inRange hv) (worth_inRange hv hn)).2

/-- The health is the documented sum if the strategy takes it into account. -/
theorem healthOf_maySum (hv : Spec.Placement.Valid c nodes locations r) (ha : c.strategy.Applies) {n : Spec.Placement.Node}
    (hn : n ∈ nodes) : Spec.Placement.MaySum (Spec.Placement.healthScores c n) (healthOf c n) := by
  rw [healthOf_eq]
  have hw := worth_inRange hv hn
  have hb := hv.optionsInRange.2.2.2
  simp only [Spec.Placement.healthScores]
  generalize n.indicators.map (Spec.Placement.Indicator.worth (Spec.Placement.healthValues c)) = values at *
  obtain ⟨h1, h2⟩ := ha
  cases hs : c.strategy with
  | none => exact absurd hs h1
  | custom => exact absurd hs h2
  | migrateOnRed => exact maySum hw (.refl _)
  | onlyGreen => exact maySum hw (.refl _)
  | progressive =>
    have : c.healthBase = addScores 0 c.healthBase := by rw [addScores_comm, addScores_zero' hb]
    have h := maySum (l := c.healthBase :: values) (by simpa using ⟨hb, hw⟩) (.refl _)
    rw [List.foldl_cons, ← this] at h
    simpa [healthBase, strategyOf] using h

/-! ## The input is one that the formula for the scores is about -/

theorem find_nodeOf (n : String) :
    (nodes.map (nodeOf weight c r)).find? (·.name = n) = (nodes.find? (·.name = n)).map (nodeOf weight c r) := by
  rw [List.find?_map]; rfl

theorem find_node (h : (nodes.map (·.name)).Nodup) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    nodes.find? (·.name = n.name) = some n := by
  induction nodes with
  | nil => cases hn
  | cons m l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hn with rfl | hn
    · exact List.find?_cons_of_pos (by simp)
    · rw [List.find?_cons_of_neg]
      · exact ih h.2 hn
      · intro e; exact h.1 (by rw [of_decide_eq_true e]; exact List.mem_map_of_mem hn)

theorem lookup_scores (l : Spec.Placement.Location) (n : String) :
    (constraintOf nodes l).scores.lookup n =
      if (nodes.find? (·.name = n)).isSome then l.preference.scoreOn n else none := by
  simp only [constraintOf]
  induction nodes with
  | nil => rfl
  | cons m ns ih =>
    by_cases hn : m.name = n
    · rw [List.find?_cons_of_pos (by simpa using hn), List.filterMap_cons]
      subst hn
      cases hs : l.preference.scoreOn m.name with
      | none => simp only [Option.map_none, ih, hs]; split <;> rfl
      | some s => simp
    · rw [List.find?_cons_of_neg (by simpa using hn), List.filterMap_cons, ← ih]
      cases l.preference.scoreOn m.name with
      | none => rfl
      | some s =>
        have : (n == m.name) = false := beq_eq_false_iff_ne.mpr fun e => hn e.symm
        simp only [Option.map_some, List.lookup_cons, this]

theorem scores_once (h : (nodes.map (·.name)).Nodup) (l : Spec.Placement.Location) :
    ((constraintOf nodes l).scores.map (·.1)).Nodup := by
  refine List.Sublist.nodup ?_ h
  simp only [constraintOf]
  clear h
  induction nodes with
  | nil => exact .slnil
  | cons m ns ih =>
    rw [List.filterMap_cons]
    cases l.preference.scoreOn m.name with
    | none => exact ih.cons _
    | some s => exact ih.cons_cons _

theorem plain (hv : Spec.Placement.Valid c nodes locations r) (hm : r.managed = true) (hs : r.stopped = false) :
    Plain (factsOf weight c nodes locations r) where
  names := by simpa [factsOf, nodeOf, Function.comp_def] using hv.distinctNames
  managed := hm
  managedAtLast := hm
  stopped := hs
  own := by
    intro n hn
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hn; rfl
  health := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact healthOf_inRange hv hm
  roles := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; rfl
  once := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; exact scores_once hv.distinctNames l
  range := by
    intro x hx n s h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    rw [lookup_scores] at h
    split at h
    · rename_i hf
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hf
      have hn : m.name = n := by simpa using List.find?_some hm
      exact hv.scoresInRange l hl m (List.mem_of_find?_eq_some hm) s (by rw [hn]; exact h)
    · cases h
  known := by
    intro x hx n s h
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    rw [lookup_scores] at h
    split at h
    · simp only [factsOf, find_nodeOf, Option.isSome_map]; assumption
    · cases h
  current := by
    intro n hn
    obtain ⟨m, hm, e⟩ := List.mem_map.mp (hv.activeOnce.2 n (List.mem_of_mem_head? hn))
    simp only [factsOf, find_nodeOf, Option.isSome_map, ← e]
    rw [find_node hv.distinctNames hm]; rfl

/-! ## The score of a node -/

/-- The formula for the final score speaks of a node of the input. -/
theorem find_facts (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    (factsOf weight c nodes locations r).nodes.find? (·.name = n.name) = some (nodeOf weight c r n) := by
  simp only [factsOf, find_nodeOf, find_node hv.distinctNames hn, Option.map_some]

theorem lookup_node (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes)
    (l : Spec.Placement.Location) : (constraintOf nodes l).scores.lookup n.name = l.preference.scoreOn n.name := by
  rw [lookup_scores, find_node hv.distinctNames hn]; rfl

/-- The scores of the constraints for a node, in the order in which the model adds them. -/
def preferences (locations : List Spec.Placement.Location) (n : Spec.Placement.Node) : List Int :=
  locations.reverse.filterMap (·.preference.scoreOn n.name)

theorem added_eq (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    added (factsOf weight c nodes locations r) n.name =
      preferences locations n ++ healthPart (factsOf weight c nodes locations r) (nodeOf weight c r n) := by
  rw [added, find_facts hv hn]
  simp only [Option.map_some, Option.getD_some, preferences]
  congr 1
  simp only [factsOf, ← List.map_reverse, List.filterMap_map]
  congr 1
  funext l
  exact lookup_node hv hn l

theorem named_iff (ls : List Spec.Placement.Location) (n : Spec.Placement.Node) :
    Spec.Placement.Named ls n ↔ ls.reverse.filterMap (·.preference.scoreOn n.name) ≠ [] := by
  rw [Ne, List.filterMap_eq_nil_iff, Spec.Placement.Named]
  constructor
  · rintro ⟨l, hl, hs⟩ h
    rw [h l (by simpa using hl)] at hs; cases hs
  · intro h
    apply Classical.byContradiction
    intro hc
    exact h fun l hl => by
      cases hs : l.preference.scoreOn n.name with
      | none => rfl
      | some s => exact absurd ⟨l, by simpa using hl, by simp [hs]⟩ hc

theorem preferences_perm (n : Spec.Placement.Node) :
    (preferences locations n).Perm (locations.filterMap (·.preference.scoreOn n.name)) :=
  (List.reverse_perm _).filterMap _

theorem own_inRange (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    ∀ s ∈ Spec.Placement.ownScores locations r n, Spec.InRange s := by
  intro s hs
  simp only [Spec.Placement.ownScores, List.mem_append, List.mem_filterMap] at hs
  rcases hs with ⟨l, hl, hs⟩ | hs
  · exact hv.scoresInRange l hl n hn s hs
  · split at hs
    · rw [List.mem_singleton.mp hs]
      have := hv.stickinessInRange
      simp only [Spec.InRange, infinity] at *; omega
    · cases hs

theorem current_iff (hv : Spec.Placement.Valid c nodes locations r) (n : String) :
    r.active.head? = some n ↔ r.active = [n] := by
  have := hv.activeOnce.1
  match h : r.active with
  | [] => simp
  | [a] => simp
  | a :: b :: l => rw [h] at this; simp at this

/-- The stickiness as scores to add: none if it is 0 or the resource is not active on the node. -/
theorem stick_sum (hv : Spec.Placement.Valid c nodes locations r) (n : Spec.Placement.Node) (x : Int) (hx : Spec.InRange x) :
    (if r.active.head? = some n.name ∧ 1 ≤ r.stickiness then addScores x r.stickiness else x) =
      (if r.active = [n.name] then [r.stickiness] else []).foldl addScores x := by
  simp only [current_iff hv]
  by_cases ha : r.active = [n.name]
  · simp only [ha, true_and, ite_true, List.foldl_cons, List.foldl_nil]
    split
    · rfl
    · have := hv.stickinessInRange
      rw [show r.stickiness = 0 by omega, addScores_zero' hx]
  · simp [ha]

/-- **The score that the model gives to a node is one that the documentation allows**, for every strategy but `custom`. -/
theorem stuck_mayScore (hv : Spec.Placement.Valid c nodes locations r) (hc : c.strategy ≠ .custom)
    {n : Spec.Placement.Node} (hn : n ∈ nodes) {s : Int}
    (h : stuckAt (factsOf weight c nodes locations r) n.name = some s) : Spec.Placement.MayScore c locations r n s := by
  have hl : ∃ x, locatedAt (factsOf weight c nodes locations r) n.name = some x ∧
      s = (if r.active.head? = some n.name ∧ 1 ≤ r.stickiness then addScores x r.stickiness else x) := by
    rw [stuckAt] at h
    by_cases hk : r.active.head? = some n.name ∧ 1 ≤ r.stickiness
    · rw [ite_eq_left (show (factsOf weight c nodes locations r).current = some n.name ∧
        1 ≤ (factsOf weight c nodes locations r).stickiness from hk)] at h
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
      exact ⟨x, hx, by rw [ite_eq_left hk]; exact e.symm⟩
    · rw [ite_eq_right (show ¬((factsOf weight c nodes locations r).current = some n.name ∧
        1 ≤ (factsOf weight c nodes locations r).stickiness) from hk)] at h
      exact ⟨s, h, by rw [ite_eq_right hk]⟩
  obtain ⟨x, hx, rfl⟩ := hl
  have hx : x = (preferences locations n ++
      healthPart (factsOf weight c nodes locations r) (nodeOf weight c r n)).foldl addScores 0 := by
    rw [locatedAt, added_eq hv hn] at hx
    split at hx
    · exact (Option.some.inj hx).symm
    · split at hx
      · cases hx
      · exact (Option.some.inj hx).symm
  have ho := own_inRange hv hn
  have hp := preferences_perm (locations := locations) n
  have hpr : ∀ s ∈ preferences locations n, Spec.InRange s := fun s hs =>
    ho s (by rw [Spec.Placement.ownScores, List.mem_append]; exact .inl (hp.mem_iff.mp hs))
  have hh := healthOf_inRange hv hn
  have hsum : Spec.InRange ((preferences locations n).foldl addScores 0) := (sum_plus _ 0 inRange_zero hpr).2
  have hcase : healthPart (factsOf weight c nodes locations r) (nodeOf weight c r n) =
      if strategyOf c.strategy = .none ∨ healthOf c n = 0 ∨ (healthOf c n < 0 ∧ r.allowUnhealthy = true) then []
      else [healthOf c n] := rfl
  -- the health counts as `health`, and the model adds `part` for it
  have key : ∀ (health : Int) (part : List Int), Spec.InRange health →
      (part = [health] ∨ part = [] ∧ health = 0) →
      healthPart (factsOf weight c nodes locations r) (nodeOf weight c r n) = part →
      Spec.Placement.MaySum (health :: Spec.Placement.ownScores locations r n)
        (if r.active.head? = some n.name ∧ 1 ≤ r.stickiness then addScores x r.stickiness else x) := by
    intro health part hr hpart he
    have hx' : x = (preferences locations n ++ [health]).foldl addScores 0 := by
      rw [hx, he, List.foldl_append, List.foldl_append]
      rcases hpart with rfl | ⟨rfl, rfl⟩
      · rfl
      · simp [addScores_zero' hsum]
    have hxr : Spec.InRange x := by
      rw [hx', List.foldl_append]; exact addScores_inRange _ _
    rw [stick_sum hv n x hxr, hx', ← List.foldl_append]
    refine maySum ?_ ?_
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hr
      · exact ho s hs
    · rw [List.append_assoc, List.singleton_append]
      exact List.perm_middle.trans ((hp.append_right _).cons _)
  have hnone : Spec.Placement.MaySum (Spec.Placement.ownScores locations r n)
      ((preferences locations n ++ if r.active = [n.name] then [r.stickiness] else []).foldl addScores 0) :=
    maySum ho (hp.append_right _)
  by_cases hs : c.strategy = .none
  · have hz : Spec.Placement.healthScores c n = [] := by simp [Spec.Placement.healthScores, hs]
    refine ⟨0, ⟨[], by rw [hz], rfl⟩, .inl ⟨?_, fun _ h => by omega⟩⟩
    exact key 0 [] inRange_zero (.inr ⟨rfl, rfl⟩) (by rw [hcase, hs]; rfl)
  · refine ⟨healthOf c n, healthOf_maySum hv ⟨hs, hc⟩ hn, ?_⟩
    by_cases hneg : healthOf c n < 0 ∧ r.allowUnhealthy = true
    · right
      refine ⟨hneg.2, hneg.1, ?_⟩
      rw [hcase, ite_eq_left (.inr (.inr hneg)), List.append_nil] at hx
      rw [hx, stick_sum hv n _ hsum, ← List.foldl_append]
      exact hnone
    · left
      refine ⟨?_, fun ha hl => absurd ⟨hl, ha⟩ hneg⟩
      by_cases hz : healthOf c n = 0
      · exact key _ [] hh (.inr ⟨rfl, hz⟩) (by rw [hcase, ite_eq_left (.inr (.inl hz))])
      · exact key _ [healthOf c n] hh (.inl rfl)
          (by
            rw [hcase, ite_eq_right]
            rintro (h | h | h)
            · cases he : c.strategy <;> simp [strategyOf, he] at h hs
            · exact hz h
            · exact hneg h)

/-! ## Which nodes come into question -/

theorem exclusive_iff (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    exclusiveAt (factsOf weight c nodes locations r) n.name = true ↔
      Spec.Placement.Named (locations.filter (·.exclusive)) n := by
  simp only [exclusiveAt, factsOf, List.any_map, List.any_eq_true, Function.comp, lookup_node hv hn, Bool.and_eq_true,
    decide_eq_true_eq, Spec.Placement.Named, List.mem_filter]
  constructor
  · rintro ⟨l, hl, he, hs⟩
    refine ⟨l, ⟨hl, ?_⟩, hs⟩
    cases hx : l.exclusive with
    | true => rfl
    | false => simp [constraintOf, hx] at he
  · rintro ⟨l, ⟨hl, he⟩, hs⟩
    exact ⟨l, hl, by simp [constraintOf, he], hs⟩

theorem marked_iff (hv : Spec.Placement.Valid c nodes locations r) :
    (factsOf weight c nodes locations r).configured.any (·.discovery = .exclusive) = true ↔
      ∃ m ∈ nodes, Spec.Placement.Named (locations.filter (·.exclusive)) m := by
  simp only [factsOf, List.any_map, List.any_eq_true, Function.comp, decide_eq_true_eq, Spec.Placement.Named, List.mem_filter]
  constructor
  · rintro ⟨l, hl, he⟩
    have hx : l.exclusive = true := by
      cases hx : l.exclusive with
      | true => rfl
      | false => simp [constraintOf, hx] at he
    obtain ⟨m, hm, hs⟩ := hv.exclusiveApplies l hl hx
    exact ⟨m, hm, l, ⟨hl, hx⟩, hs⟩
  · rintro ⟨_, _, l, ⟨hl, he⟩, _⟩
    exact ⟨l, hl, by simp [constraintOf, he]⟩

theorem exhausted_iff (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    exhaustedAt (factsOf weight c nodes locations r) n.name = true ↔
      0 < r.threshold ∧ r.threshold ≤ r.failures n.name := by
  rw [exhaustedAt, find_facts hv hn]
  have := hv.thresholdInRange
  simp only [Option.any_some, exhausted, Bool.and_eq_true, decide_eq_true_eq]
  show (r.threshold ≠ 0 ∧ 0 < r.failures n.name) ∧ r.threshold - r.failures n.name ≤ 0 ↔ _
  omega

theorem canRun_iff (hv : Spec.Placement.Valid c nodes locations r) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    canRunAt (factsOf weight c nodes locations r) n.name = true ↔ n.canRun = true := by
  simp only [canRunAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hm, he, hr⟩
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hm
    have he : m.name = n.name := he
    have h := find_node hv.distinctNames hmem
    rw [he, find_node hv.distinctNames hn] at h
    rw [Option.some.inj h]; exact hr
  · intro h; exact ⟨_, List.mem_map_of_mem hn, rfl, h⟩

/-- The score with which a node comes into question. -/
def scoreFor (f : Facts) (n : String) : Option Int :=
  if canRunAt f n = true then (finalAt f n).filter (0 ≤ ·) else none

theorem scoreFor_some {f : Facts} {n : String} {s : Int} :
    scoreFor f n = some s ↔ canRunAt f n = true ∧ finalAt f n = some s ∧ 0 ≤ s := by
  rw [scoreFor]
  split
  · rename_i h; simp [h, Option.filter_eq_some_iff]
  · rename_i h; simp [h]

theorem mayHave (hv : Spec.Placement.Valid c nodes locations r) (hc : c.strategy ≠ .custom) {n : Spec.Placement.Node} (hn : n ∈ nodes) :
    Spec.Placement.MayHave c nodes locations r n (scoreFor (factsOf weight c nodes locations r) n.name) := by
  have hi : scoreInfinity = 1000000 := rfl
  have hopen : Spec.Placement.Open nodes locations r n ↔
      canRunAt (factsOf weight c nodes locations r) n.name = true ∧
      ¬ (((factsOf weight c nodes locations r).configured.any (·.discovery = .exclusive)) = true ∧
          exclusiveAt (factsOf weight c nodes locations r) n.name = false) ∧
      exhaustedAt (factsOf weight c nodes locations r) n.name = false := by
    rw [Spec.Placement.Open, canRun_iff hv hn, marked_iff hv, ← exclusive_iff (weight := weight) hv hn,
      ← exhausted_iff (weight := weight) hv hn, Bool.not_eq_true, not_and, Bool.not_eq_false]
  -- not in the table: no constraint names the node, and its health makes none
  have habsent : stuckAt (factsOf weight c nodes locations r) n.name = none →
      c.symmetric = false ∧ ¬ Spec.Placement.Named locations n := by
    intro h
    have hl : locatedAt (factsOf weight c nodes locations r) n.name = none := by
      rw [stuckAt] at h; split at h
      · exact Option.map_eq_none_iff.mp h
      · exact h
    rw [locatedAt, find_facts hv hn, added_eq hv hn] at hl
    split at hl
    · cases hl
    · rename_i hsym
      split at hl
      · rename_i hnil
        refine ⟨by simpa [factsOf] using hsym, fun hnamed => (named_iff locations n).mp hnamed ?_⟩
        exact (List.append_eq_nil_iff.mp hnil).1
      · cases hl
  have hpresent : ∀ s, stuckAt (factsOf weight c nodes locations r) n.name = some s →
      c.symmetric = true ∨ Spec.Placement.Named locations n ∨ c.strategy.Applies := by
    intro s h
    have hl : locatedAt (factsOf weight c nodes locations r) n.name ≠ none := by
      intro hl; rw [stuckAt, hl] at h; split at h <;> cases h
    rw [locatedAt, find_facts hv hn, added_eq hv hn] at hl
    cases hsym : c.symmetric with
    | true => exact .inl rfl
    | false =>
      right
      by_cases hnamed : Spec.Placement.Named locations n
      · exact .inl hnamed
      · right
        refine ⟨fun hs => hl ?_, hc⟩
        have hp : preferences locations n = [] := Classical.byContradiction fun h => hnamed ((named_iff locations n).mpr h)
        simp [factsOf, hsym, hp, healthPart, hs, strategyOf]
  generalize hf : factsOf weight c nodes locations r = f at *
  cases hs : scoreFor f n.name with
  | some s =>
    obtain ⟨hr, hfin, h0⟩ := scoreFor_some.mp hs
    rw [finalAt] at hfin
    split at hfin
    · have := Option.some.inj hfin; omega
    · rename_i hx
      obtain ⟨x, hx', e⟩ := Option.map_eq_some_iff.mp hfin
      split at e
      · omega
      · rename_i hm
        subst e
        refine ⟨hopen.mpr ⟨hr, hm, by simpa using hx⟩, hpresent _ hx', ?_, h0⟩
        subst hf; exact stuck_mayScore hv hc hn hx'
  | none =>
    show _ ∨ _ ∨ _
    by_cases ho : Spec.Placement.Open nodes locations r n
    · right
      obtain ⟨hr, hm, hx⟩ := hopen.mp ho
      cases hst : stuckAt f n.name with
      | none => exact .inl (habsent hst)
      | some s =>
        right
        refine ⟨s, by subst hf; exact stuck_mayScore hv hc hn hst, ?_⟩
        apply Classical.byContradiction
        intro h0
        have : scoreFor f n.name = some s := by
          rw [scoreFor_some]
          refine ⟨hr, ?_, by omega⟩
          rw [finalAt, hx, hst]; simp only [Bool.false_eq_true, ite_false, Option.map_some, ite_eq_right hm]
        rw [hs] at this; cases this
    · exact .inl ho

/-- **The model chooses as documented**, for every strategy but `custom`. -/
theorem place_at (weight : Spec.Placement.Node → Int) (hv : Spec.Placement.Valid c nodes locations r)
    (hc : c.strategy ≠ .custom) :
    (r.managed = false → place weight c nodes locations r = r.active.head?) ∧
    (r.managed = true → r.stopped = true ∨ c.stopAll = true → place weight c nodes locations r = none) ∧
    (r.managed = true → r.stopped = false → c.stopAll = false →
      ∃ score : String → Option Int, (∀ n ∈ nodes, Spec.Placement.MayHave c nodes locations r n (score n.name)) ∧
        match place weight c nodes locations r with
        | some chosen => chosen ∈ nodes.map Spec.Placement.Node.name ∧ ∃ s, score chosen = some s ∧
            ∀ n ∈ nodes, ∀ t, score n.name = some t → t ≤ s
        | none => ∀ n ∈ nodes, score n.name = none) := by
  refine ⟨fun hm => by simp [place, Facts.choose, factsOf, hm], ?_, ?_⟩
  · intro hm hs
    exact choose_stopped _ (by simpa [factsOf, nodeOf, Function.comp_def] using hv.distinctNames) hm hs
  · intro hm hs ha
    have hp : Plain (factsOf weight c nodes locations r) := plain hv hm hs
    refine ⟨scoreFor (factsOf weight c nodes locations r), fun n hn => mayHave hv hc hn, ?_⟩
    cases hch : place weight c nodes locations r with
    | some chosen =>
      obtain ⟨s, hfin, hr, h0, hfirst⟩ := (choose_some _ hp ha chosen).mp hch
      refine ⟨?_, s, scoreFor_some.mpr ⟨hr, hfin, h0⟩, ?_⟩
      · simp only [canRunAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨_, hm, e, _⟩ := hr
        obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨m, hmem, e⟩
      · intro n _ t ht
        obtain ⟨hr', hfin', _⟩ := scoreFor_some.mp ht
        have := compared_le (hfirst _ _ hfin')
        simpa [Candidate.compared, candidate, hr, hr'] using this
    | none =>
      intro n _
      cases hs : scoreFor (factsOf weight c nodes locations r) n.name with
      | none => rfl
      | some s =>
        obtain ⟨hr, hfin, h0⟩ := scoreFor_some.mp hs
        have := choose_none _ hp ha hch _ _ hfin hr
        omega

end Given

/-! ## The theorems -/

/-- The cluster with the strategy `custom` replaced by `none`: both are documented not to take the health into account. -/
def ignoringCustom (c : Spec.Placement.Cluster) : Spec.Placement.Cluster :=
  match c.strategy with
  | .custom => { c with strategy := .none }
  | _ => c

theorem ignoringCustom_cases (c : Spec.Placement.Cluster) :
    (c.strategy = .custom ∧ ignoringCustom c = { c with strategy := .none }) ∨ (c.strategy ≠ .custom ∧ ignoringCustom c = c) := by
  rw [ignoringCustom]
  cases h : c.strategy <;> simp

/-- **The model places a resource as documented, if the strategy `custom` is handled as `none` is.** -/
theorem place_spec (weight : Spec.Placement.Node → Int) :
    Spec.Placement.IsPlacer fun c nodes locations r => place weight (ignoringCustom c) nodes locations r := by
  intro c nodes locations r hv
  rcases ignoringCustom_cases c with ⟨hc, he⟩ | ⟨hc, he⟩
  · have hv' : Spec.Placement.Valid { c with strategy := .none } nodes locations r :=
      ⟨hv.distinctNames, hv.optionsInRange, hv.indicatorsInRange, hv.scoresInRange, hv.attributesPresent, hv.exclusiveApplies,
        hv.stickinessInRange, hv.thresholdInRange, hv.startsNotFatal, hv.activeOnce⟩
    obtain ⟨h1, h2, h3⟩ := place_at weight hv' (by simp)
    have hscores : ∀ n, Spec.Placement.healthScores { c with strategy := .none } n = Spec.Placement.healthScores c n := by
      intro n; simp [Spec.Placement.healthScores, hc]
    have hm : ∀ n s, Spec.Placement.MayScore { c with strategy := .none } locations r n s ↔
        Spec.Placement.MayScore c locations r n s := by
      intro n s; simp only [Spec.Placement.MayScore, hscores]
    have hh : ∀ n o, Spec.Placement.MayHave { c with strategy := .none } nodes locations r n o ↔
        Spec.Placement.MayHave c nodes locations r n o := by
      intro n o
      cases o <;> simp [Spec.Placement.MayHave, hm, Spec.Placement.HealthStrategy.Applies, hc]
    simp only [he]
    refine ⟨h1, h2, fun a b d => ?_⟩
    obtain ⟨score, hs, hrest⟩ := h3 a b d
    exact ⟨score, fun n hn => (hh n _).mp (hs n hn), hrest⟩
  · simp only [he]
    exact place_at weight hv hc

/-- **With `custom` it does not**: a node with a red health attribute is given `-INFINITY`, although no rule refers to
the attribute. -/
theorem place_not_spec (weight : Spec.Placement.Node → Int) : ¬ Spec.Placement.IsPlacer (place weight) := by
  intro h
  let c : Spec.Placement.Cluster := { strategy := .custom }
  let n : Spec.Placement.Node := { name := "a", indicators := [.red] }
  have hv : Spec.Placement.Valid c [n] [] {} := by
    refine ⟨by simp, ?_, ?_, by simp, by simp, by simp, ?_, ?_, ?_, by simp⟩
    · simp [c, Spec.InRange, infinity]
    · simp [n]
    · simp [infinity]
    · simp [infinity]
    · simp [infinity]
  obtain ⟨score, hs, hp⟩ := (h c [n] [] {} hv).2.2 rfl rfl rfl
  have hn : place weight c [n] [] {} = none := rfl
  rw [hn] at hp
  have h := hs n (by simp)
  rw [hp n (by simp)] at h
  have h0 : ∀ s, Spec.Placement.MaySum [] s → s = 0 := by
    rintro s ⟨l, hl, rfl⟩; rw [List.perm_nil.mp hl]; rfl
  rcases h with h | h | ⟨s, ⟨health, hh, hs⟩, hneg⟩
  · exact h ⟨rfl, fun ⟨m, _, hm⟩ => by simp [Spec.Placement.Named] at hm, by simp [infinity]⟩
  · exact absurd h.1 (by simp [c])
  · have hh : health = 0 := h0 _ hh
    subst hh
    rcases hs with ⟨⟨l, hl, rfl⟩, _⟩ | ⟨_, hlt, _⟩
    · have : l = [0] := List.perm_singleton.mp hl
      subst this
      exact absurd hneg (by decide)
    · omega

end PcmkVerif.Proofs.Placement
