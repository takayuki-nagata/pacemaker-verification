-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Placement
import PcmkVerif.Model.Placement
import PcmkVerif.Model.Placement.Design
import PcmkVerif.Proofs.PlacementSpec
import PcmkVerif.Proofs.RuleBlocksDesign

/-!
# Placement: the failures that count

Against the specification (`effectiveFailures_spec`, `failureSum_spec`, `failureSum_not_spec`) and the design properties
(`design_failureName`, `design_expiry`).
-/

namespace PcmkVerif.Proofs.Placement

open PcmkVerif.Model PcmkVerif.Model.Placement
open PcmkVerif.Spec (infinity)

/-! ## When they expire -/

/-- **Failures expire as documented.** -/
theorem effectiveFailures_spec : Spec.Placement.IsFailureCounter effectiveFailures := by
  intro total last timeout now h0 hl ht
  constructor
  · intro h; rw [effectiveFailures, ite_eq_right]; omega
  · intro h0' h; rw [effectiveFailures]; split <;> omega

theorem design_expiry (total last timeout now : Int) :
    Design.designExpiry total last timeout now (effectiveFailures total last timeout now) := by
  rw [Design.designExpiry, effectiveFailures]

/-! ## The names of the attributes -/

theorem dropMatch_iff (id : List Char) : ∀ (text rest : List Char), dropMatch id text = some rest ↔
    ∃ pre, text = pre ++ rest ∧ pre.length = id.length ∧ ∀ p ∈ id.zip pre, Design.CharMatches p.1 p.2 := by
  induction id with
  | nil =>
    intro text rest
    simp only [dropMatch, Option.some.injEq, List.length_nil, List.length_eq_zero_iff, List.zip_nil_left]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, by simp⟩
    · rintro ⟨_, rfl, rfl, _⟩; rfl
  | cons p id ih =>
    intro text rest
    cases text with
    | nil =>
      simp only [dropMatch, reduceCtorEq, false_iff]
      rintro ⟨pre, h, hl, _⟩
      rw [(List.append_eq_nil_iff.mp h.symm).1] at hl; cases hl
    | cons c text =>
      simp only [dropMatch]
      constructor
      · intro h
        split at h
        · rename_i hm
          obtain ⟨pre, rfl, hl, hz⟩ := (ih _ _).mp h
          refine ⟨c :: pre, rfl, by simp [hl], ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · simpa [Design.CharMatches] using hm
          · exact hz q hq
        · cases h
      · rintro ⟨pre, h, hl, hz⟩
        cases pre with
        | nil => cases hl
        | cons d pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hm : Design.CharMatches p c := hz (p, c) (by simp)
          rw [ite_eq_left (by simpa [Design.CharMatches] using hm)]
          exact (ih _ _).mpr ⟨pre, rfl, by simpa using hl, fun q hq => hz q (by simp [hq])⟩

theorem dropMatch_prefix (w : List Char) (h : '.' ∉ w) (text rest : List Char) :
    dropMatch w text = some rest ↔ text = w ++ rest := by
  rw [dropMatch_iff]
  constructor
  · rintro ⟨pre, rfl, hl, hz⟩
    have : pre = w := by
      induction w generalizing pre with
      | nil => exact List.length_eq_zero_iff.mp hl
      | cons p w ih =>
        cases pre with
        | nil => cases hl
        | cons c pre =>
          simp only [List.mem_cons, not_or] at h
          have hc : p = '.' ∨ p = c := hz (p, c) (by simp)
          rw [ih h.2 pre (by simpa using hl) fun q hq => hz q (by simp [hq]), hc.resolve_left fun e => h.1 e.symm]
    rw [this]
  · rintro rfl
    refine ⟨w, rfl, rfl, fun q hq => ?_⟩
    right
    clear h
    induction w with
    | nil => cases hq
    | cons p w ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact ih hq

theorem isDigit_iff (c : Char) : c.isDigit = true ↔ '0' ≤ c ∧ c ≤ '9' := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]; rfl

theorem isOperationPart_iff (rest : List Char) : isOperationPart rest = true ↔
    ∃ operation interval, rest = '#' :: operation ++ '_' :: interval ∧ operation ≠ [] ∧ interval ≠ [] ∧
      ∀ c ∈ interval, c.isDigit = true := by
  constructor
  · intro h
    unfold isOperationPart at h
    split at h
    · rename_i rest
      have htd := List.takeWhile_append_dropWhile (p := Char.isDigit) (l := rest.reverse)
      dsimp only at h
      split at h
      · rename_i x l hd
        rw [hd] at htd
        refine ⟨(x :: l).reverse, (rest.reverse.takeWhile Char.isDigit).reverse, ?_, by simp, by simpa using h, ?_⟩
        · have := congrArg List.reverse htd
          simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.append_assoc] at this
          generalize rest.reverse.takeWhile Char.isDigit = w at *
          rw [← this]; simp
        · intro c hc
          exact List.all_eq_true.mp List.all_takeWhile c (List.mem_reverse.mp hc)
      · cases h
    · cases h
  · rintro ⟨operation, interval, rfl, ho, hi, hd⟩
    have hr : (operation ++ '_' :: interval).reverse = interval.reverse ++ '_' :: operation.reverse := by simp
    have hall : ∀ c ∈ interval.reverse, c.isDigit = true := fun c hc => hd c (List.mem_reverse.mp hc)
    have h1 : (interval.reverse ++ '_' :: operation.reverse).takeWhile Char.isDigit = interval.reverse := by
      rw [List.takeWhile_append_of_pos hall]; simp
    have h2 : (interval.reverse ++ '_' :: operation.reverse).dropWhile Char.isDigit = '_' :: operation.reverse := by
      rw [List.dropWhile_append_of_pos hall]; simp
    rw [List.cons_append]
    simp only [isOperationPart, hr, h1, h2]
    cases h : operation.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) ho
    | cons x l => simpa using hi

theorem matchesFailure_iff (kind : String) (hk : '.' ∉ kind.toList) (id name : List Char) : matchesFailure kind id name = true ↔
    ∃ text rest, name = kind.toList ++ (text ++ rest) ∧ text.length = id.length ∧
      (∀ p ∈ id.zip text, Design.CharMatches p.1 p.2) ∧ isOperationPart rest = true := by
  rw [matchesFailure, Option.any_eq_true]
  constructor
  · rintro ⟨rest, h, ho⟩
    obtain ⟨more, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [dropMatch_prefix _ hk] at h1
    obtain ⟨text, rfl, hl, hz⟩ := (dropMatch_iff _ _ _).mp h2
    exact ⟨text, rest, h1, hl, hz, ho⟩
  · rintro ⟨text, rest, h, hl, hz, ho⟩
    exact ⟨rest, Option.bind_eq_some_iff.mpr ⟨_, (dropMatch_prefix _ hk _ _).mpr h, (dropMatch_iff _ _ _).mpr ⟨text, rfl, hl, hz⟩⟩, ho⟩

/-- **The names of the attributes that count.** -/
theorem design_failureName (id name : List Char) :
    Design.designFailureName id name (matchesFailure "fail-count-" id name) := by
  rw [Design.designFailureName, matchesFailure_iff _ (by decide)]
  constructor
  · rintro ⟨text, rest, rfl, hl, hz, ho⟩
    obtain ⟨operation, interval, rfl, h1, h2, h3⟩ := (isOperationPart_iff _).mp ho
    exact ⟨text, operation, interval, by simp, hl, hz, h1, h2, fun c hc => (isDigit_iff c).mp (h3 c hc)⟩
  · rintro ⟨text, operation, interval, rfl, hl, hz, h1, h2, h3⟩
    exact ⟨text, _, by simp, hl, hz, (isOperationPart_iff _).mpr
      ⟨operation, interval, rfl, h1, h2, fun c hc => (isDigit_iff c).mpr (h3 c hc)⟩⟩

/-! ## Their sum -/

/-- The digits of the interval of each operation, which is part of the name of the node attribute, and of which the specification says
nothing. -/
structure Intervals where
  of : Spec.Placement.FailCount → List Char
  nonempty : ∀ f, of f ≠ []
  digits : ∀ f, ∀ c ∈ of f, c.isDigit = true

/-- The node attribute with the fail count of an operation. -/
def attributeOf (i : Intervals) (f : Spec.Placement.FailCount) : List Char × List Char :=
  ("fail-count-".toList ++ (f.resource.toList ++ '#' :: f.operation.toList ++ '_' :: i.of f), (toString f.times).toList)

/-- The model's sum of the fail counts of a resource, from such attributes, if failures do not expire. -/
def sumFailures (i : Intervals) (counts : List Spec.Placement.FailCount) (r : String) : Int :=
  failcount {} r.toList 0 { year := 2024, day := 1, seconds := 0, offset := 0 } (counts.map (attributeOf i))

theorem split_at {a b x y : List Char} {c : Char} (ha : c ∉ a) (hb : c ∉ b) (h : a ++ c :: x = b ++ c :: y) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons d b => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd h.1 fun e => hb (by simp [e])
  | cons d a ih =>
    cases b with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd h.1 fun e => ha (by simp [e])
    | cons e b =>
      simp only [List.cons_append, List.cons.injEq, List.mem_cons, not_or] at *
      exact ⟨h.1, ih ha.2 hb.2 h.2⟩

theorem plain_no_hash {id : String} (h : Spec.Placement.PlainId id) : '#' ∉ id.toList := by
  intro hc
  rcases h.2 _ hc with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The attribute of an operation counts for the resource just if it is the resource's own, if no `.` is in the ID. -/
theorem matches_own (i : Intervals) {f : Spec.Placement.FailCount} {r : String} (hr : Spec.Placement.PlainId r) (hdot : '.' ∉ r.toList)
    (hf : Spec.Placement.PlainId f.resource) (ho : f.operation ≠ "") :
    matchesFailure "fail-count-" r.toList (attributeOf i f).1 = decide (f.resource = r) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, matchesFailure_iff _ (by decide)]
  constructor
  · rintro ⟨text, rest, h, hl, hz, hp⟩
    obtain ⟨operation, interval, rfl, _, _, _⟩ := (isOperationPart_iff _).mp hp
    have h := List.append_cancel_left h
    have ht : dropMatch r.toList (text ++ ('#' :: operation ++ '_' :: interval)) = some ('#' :: operation ++ '_' :: interval) :=
      (dropMatch_iff _ _ _).mpr ⟨text, rfl, hl, hz⟩
    rw [dropMatch_prefix _ hdot, ← h] at ht
    simp only [List.append_assoc, List.cons_append] at ht
    exact String.toList_inj.mp (split_at (plain_no_hash hf) (plain_no_hash hr) ht)
  · rintro rfl
    refine ⟨f.resource.toList, '#' :: f.operation.toList ++ '_' :: i.of f, by simp [attributeOf], rfl, ?_, ?_⟩
    · obtain ⟨pre, h1, h2, h3⟩ := (dropMatch_iff _ _ _).mp ((dropMatch_prefix _ hdot f.resource.toList []).mpr (by simp))
      rw [List.append_nil] at h1; rw [h1]; rw [h1] at h3; exact h3
    · exact (isOperationPart_iff _).mpr ⟨f.operation.toList, i.of f, rfl, by simpa using ho, i.nonempty f, i.digits f⟩

theorem parse_times {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ infinity) : parseScore {} (some (toString n)) 0 = (.ok, n) := by
  have hv : (parseScore {} (some (toString n)) 0).2 = n :=
    char2score_spec.integer ⟨0, 0, 0⟩ n ⟨by simp only [infinity] at *; omega, h1⟩
  cases hr : (parseScore {} (some (toString n)) 0).1 with
  | ok => exact Prod.ext hr hv
  | einval =>
    rw [Rule.parseScore_einval _ hr] at hv
    subst hv; cases hr

theorem foldl_bounded : ∀ (l : List Int) (x : Int), 0 ≤ x → x ≤ infinity → (∀ s ∈ l, 0 ≤ s ∧ s ≤ infinity) →
    l.foldl addScores x = min infinity (x + l.sum)
  | [], x, _, h, _ => by simp; omega
  | s :: l, x, h0, h1, h => by
    have hs := h s (by simp)
    have ha : addScores x s = min infinity (x + s) := by
      simp only [infinity, addScores, scoreInfinity] at *; repeat' (first | split | omega)
    have hl : 0 ≤ l.sum := by
      clear ha
      induction l with
      | nil => simp
      | cons t l ih =>
        have := ih fun u hu => h u (by rcases List.mem_cons.mp hu with rfl | hu <;> simp [*])
        have := h t (by simp)
        simp only [List.sum_cons]; omega
    rw [List.foldl_cons, foldl_bounded l _ (by omega) (by omega) fun t ht => h t (by simp [ht]), ha, List.sum_cons]
    omega

/-- **The failures of a resource are added together as documented, if there is no `.` in its ID**, whatever the intervals of the
operations are, and if no operation has an empty name. -/
theorem failureSum_spec (i : Intervals) (counts : List Spec.Placement.FailCount) (r : String) (hr : Spec.Placement.PlainId r)
    (hdot : '.' ∉ r.toList)
    (h : ∀ f ∈ counts, Spec.Placement.PlainId f.resource ∧ 0 ≤ f.times ∧ f.times ≤ infinity) (ho : ∀ f ∈ counts, f.operation ≠ "") :
    sumFailures i counts r = min infinity ((counts.filter (·.resource = r)).map Spec.Placement.FailCount.times).sum := by
  have hc : failCounts {} r.toList (counts.map (attributeOf i)) = (counts.filter (·.resource = r)).map (·.times) := by
    rw [failCounts]
    induction counts with
    | nil => rfl
    | cons f counts ih =>
      have hf := h f (by simp)
      rw [List.map_cons, List.filterMap_cons, ih (fun x hx => h x (by simp [hx])) fun x hx => ho x (by simp [hx]),
        List.filter_cons]
      simp only [matches_own i hr hdot hf.1 (ho f (by simp))]
      by_cases he : f.resource = r
      · have hp : parseScore {} (some (String.ofList (attributeOf i f).2)) 0 = (.ok, f.times) := by
          rw [attributeOf, String.ofList_toList]; exact parse_times hf.2.1 hf.2.2
        simp [he, hp]
      · simp [he]
  have hb : ∀ s ∈ (counts.filter (·.resource = r)).map Spec.Placement.FailCount.times, 0 ≤ s ∧ s ≤ infinity := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact (h f (List.mem_filter.mp hf).1).2
  rw [sumFailures, failcount, hc, effectiveFailures, ite_eq_right (by omega), foldl_bounded _ 0 (by omega) (by decide) hb, Int.zero_add]

/-- **With a `.` in the ID the failures of other resources may count as well**: those of `db-1` for `db.1`. -/
theorem failureSum_not_spec (i : Intervals) : ¬ Spec.Placement.IsFailureSum (sumFailures i) := by
  intro h
  have := h [⟨"db-1", "monitor", 5⟩] "db.1" (by constructor <;> decide) (by
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact ⟨by constructor <;> decide, by decide, by decide⟩)
  have hm : matchesFailure "fail-count-" "db.1".toList (attributeOf i ⟨"db-1", "monitor", 5⟩).1 = true := by
    obtain ⟨_, h1, h2, h3⟩ := (dropMatch_iff "db.1".toList "db-1".toList []).mp (by decide)
    rw [List.append_nil] at h1; subst h1
    exact (matchesFailure_iff _ (by decide) _ _).mpr ⟨"db-1".toList, '#' :: "monitor".toList ++ '_' :: i.of ⟨"db-1", "monitor", 5⟩,
      by simp [attributeOf], h2, h3, (isOperationPart_iff _).mpr ⟨_, _, rfl, by decide, i.nonempty _, i.digits _⟩⟩
  have hs : sumFailures i [⟨"db-1", "monitor", 5⟩] "db.1" = 5 := by
    have hc : failCounts {} "db.1".toList ([⟨"db-1", "monitor", 5⟩].map (attributeOf i)) = [5] := by
      rw [failCounts, List.map_singleton, List.filterMap_cons]
      have hp : parseScore {} (some (String.ofList (attributeOf i ⟨"db-1", "monitor", 5⟩).2)) 0 = (.ok, 5) := by
        rw [attributeOf, String.ofList_toList]; exact parse_times (by decide) (by decide)
      simp only [hm, ite_true, hp]; rfl
    rw [sumFailures, failcount, hc, effectiveFailures, ite_eq_right (by omega)]; rfl
  rw [hs] at this
  exact absurd this (by decide)

end PcmkVerif.Proofs.Placement
