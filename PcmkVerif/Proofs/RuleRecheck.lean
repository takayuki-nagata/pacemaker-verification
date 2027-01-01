-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.Rule
import PcmkVerif.Proofs.RuleConditions
import PcmkVerif.Proofs.RuleDesign

/-!
# Rules: the re-check of a whole rule

A rule whose answer changes with time alone has a re-check asked for by then (`expect_ruleRechecked`), if no time
comes to 24:00:00 in UTC or is outside the years 2 to 9999.
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Proofs.Date
open PcmkVerif.Spec.Rule (TimeExpression)

/-- The earlier of two times is not after either. -/
theorem compare_le (a b : Time) (ha : Ordinary a) (hb : Ordinary b) :
    (compareTimes a b < 0 → sinceEpoch a ≤ sinceEpoch b) ∧ (¬ compareTimes a b < 0 → sinceEpoch b ≤ sinceEpoch a) := by
  obtain ⟨ca, ya, da, da', sa, sa'⟩ := toUtc_spec a ha
  obtain ⟨cb, yb, db, db', sb, sb'⟩ := toUtc_spec b hb
  obtain ⟨_, _, hlt, heq, hc⟩ := design_compare a b
  simp only at hlt heq hc
  have hneg : compareTimes a b < 0 ↔ compareTimes a b = -1 := by omega
  rw [hneg, hlt, sinceEpoch_eq _ ha, sinceEpoch_eq _ hb, ← ca, ← cb, clock_eq, clock_eq]
  rcases Int.lt_trichotomy (toUtc a).year (toUtc b).year with h | h | h
  · have := dayNumber_lt _ _ _ _ ya h da' db; omega
  · have e : Spec.Date.daysBeforeYear (toUtc a).year.toNat = Spec.Date.daysBeforeYear (toUtc b).year.toNat := by rw [h]
    simp only [dayNumber, e]; omega
  · have := dayNumber_lt _ _ _ _ yb h db' da; omega

/-- What an evaluation offers is later than now, and not later than a time at which the answer is another one. -/
theorem offered (e : TimeExpression Time) (now : Time) (hv : e.Valid Ordinary sinceEpoch) (hn : Clear now)
    (hc : ClearTimes e) (hl : ∀ t ∈ (evaluate e now).2, Ordinary t) :
    (∀ t ∈ (evaluate e now).2, sinceEpoch now < sinceEpoch t) ∧
    ∀ later, Clear later → sinceEpoch now < sinceEpoch later → passes e now ≠ passes e later →
      ∃ t ∈ (evaluate e now).2, sinceEpoch t ≤ sinceEpoch later := by
  have hp := passes_iff e now hv hn hc
  cases e with
  | gt s =>
    have hs := compare_epoch now s hn hc
    by_cases hb : compareTimes now s > 0
    · have he : (evaluate (.gt s) now).2 = none := by simp [evaluate, evaluateGt, hb]
      refine ⟨by simp [he], fun later hlc hlt hne => absurd ?_ hne⟩
      have hp' := passes_iff _ later hv hlc hc
      simp only [TimeExpression.SatisfiedAt] at hp hp'
      rw [Bool.eq_iff_iff, hp, hp']; omega
    · have he : (evaluate (.gt s) now).2 = some (addSeconds s 1) := by simp [evaluate, evaluateGt, hb, setIfEarlier]
      have h1 := sinceEpoch_next s hc.1 (hl _ he)
      simp only [he, Option.mem_def, Option.some.injEq, forall_eq', exists_eq_left']
      refine ⟨by omega, fun later hlc hlt hne => ?_⟩
      have hp' := passes_iff _ later hv hlc hc
      simp only [TimeExpression.SatisfiedAt] at hp hp'
      rw [ne_eq, Bool.eq_iff_iff, hp, hp'] at hne; omega
  | lt s =>
    have hs := compare_epoch now s hn hc
    by_cases hb : compareTimes now s < 0
    · have he : (evaluate (.lt s) now).2 = some s := by simp [evaluate, evaluateLt, hb, setIfEarlier]
      simp only [he, Option.mem_def, Option.some.injEq, forall_eq', exists_eq_left']
      refine ⟨by omega, fun later hlc hlt hne => ?_⟩
      have hp' := passes_iff _ later hv hlc hc
      simp only [TimeExpression.SatisfiedAt] at hp hp'
      rw [ne_eq, Bool.eq_iff_iff, hp, hp'] at hne; omega
    · have he : (evaluate (.lt s) now).2 = none := by simp [evaluate, evaluateLt, hb]
      refine ⟨by simp [he], fun later hlc hlt hne => absurd ?_ hne⟩
      have hp' := passes_iff _ later hv hlc hc
      simp only [TimeExpression.SatisfiedAt] at hp hp'
      rw [Bool.eq_iff_iff, hp, hp']; omega
  | inRange start stop d =>
    have hv' := hv
    obtain ⟨hne, _, _, hd, _⟩ := hv
    obtain ⟨hlast, hlc⟩ := lastTime_spec start stop d hd hc
    have heq := evaluateInRange_eq start stop d now hne
    have hstart : ∀ s, start = some s → (compareTimes now s < 0 ↔ sinceEpoch now < sinceEpoch s) :=
      fun s h => (compare_epoch now s hn (hc.1 s h)).1
    have hend : ∀ l, lastTime start stop d = some l → (compareTimes now l > 0 ↔ sinceEpoch l < sinceEpoch now) :=
      fun l h => (compare_epoch now l hn (hlc l h)).2
    have hnext : ∀ l, lastTime start stop d = some l → Ordinary (addSeconds l 1) →
        sinceEpoch (addSeconds l 1) = sinceEpoch l + 1 := fun l h => sinceEpoch_next l (hlc l h).1
    have hp' := fun later hlc => passes_iff _ later hv' hlc hc
    simp only [TimeExpression.SatisfiedAt, hlast] at hp hp'
    simp only [evaluate] at hl ⊢
    rw [heq] at hl ⊢
    have hne' : ∀ later, passes (.inRange start stop d) now ≠ passes (.inRange start stop d) later ↔
        ¬ (passes (.inRange start stop d) now = true ↔ passes (.inRange start stop d) later = true) := by
      intro later; rw [ne_eq, Bool.eq_iff_iff]
    simp only [hne']
    generalize lastTime start stop d = l at *
    rcases start with _ | s <;> rcases l with _ | l <;>
      simp only [Option.map_none, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, true_and, and_true] at *
    · intro later hlc hlt hdiff
      rw [hp, hp' later hlc] at hdiff; simp at hdiff
    · by_cases hb : compareTimes now l > 0
      · simp only [hb, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, false_and, exists_false]
        intro later hlc hlt hdiff
        rw [hp, hp' later hlc] at hdiff; omega
      · simp only [hb, ↓reduceIte, Option.some.injEq, forall_eq', exists_eq_left'] at hl ⊢
        have h1 := hnext hl
        refine ⟨by omega, fun later hlc hlt hdiff => ?_⟩
        rw [hp, hp' later hlc] at hdiff; omega
    · by_cases hb : compareTimes now s < 0
      · simp only [hb, ↓reduceIte, Option.some.injEq, forall_eq', exists_eq_left']
        refine ⟨by omega, fun later hlc hlt hdiff => ?_⟩
        rw [hp, hp' later hlc] at hdiff; omega
      · simp only [hb, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, false_and, exists_false]
        intro later hlc hlt hdiff
        rw [hp, hp' later hlc] at hdiff; omega
    · by_cases hb : compareTimes now s < 0
      · simp only [hb, ↓reduceIte, Option.some.injEq, forall_eq', exists_eq_left']
        refine ⟨by omega, fun later hlc hlt hdiff => ?_⟩
        rw [hp, hp' later hlc] at hdiff; omega
      · by_cases hb' : compareTimes now l > 0
        · simp only [hb, hb', ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, false_and,
            exists_false]
          intro later hlc hlt hdiff
          rw [hp, hp' later hlc] at hdiff; omega
        · simp only [hb, hb', ↓reduceIte, Option.some.injEq, forall_eq', exists_eq_left'] at hl ⊢
          have h1 := hnext hl
          refine ⟨by omega, fun later hlc hlt hdiff => ?_⟩
          rw [hp, hp' later hlc] at hdiff; omega

/-! ## Whole rules -/

/-- A condition of which only `gt`, `lt` and `in_range` depend on the time, and in which every evaluation comes to an
end. These three have the start and the end that they need, and both can be read (`Valid`). No time in them is outside
the years 2 to 9999 or comes to 24:00:00 in UTC; one that they offer as that of the next change may come to
24:00:00. -/
inductive Window (clock : Int) (input : RuleInput) : Condition → Prop where
  | rule (op : Attr) (cs : List Condition) : (∀ c ∈ cs, Window clock input c) → Window clock input (.rule op cs)
  | date (e : DateExpression) (t : TimeExpression Time) : t.Valid Ordinary sinceEpoch → ClearTimes t →
      (∀ now, evaluateDateExpression clock e now none = evaluate t now) →
      (∀ now, ∀ u ∈ (evaluate t now).2, Ordinary u) → Window clock input (.date e)
  | nodeAttribute (e : AttributeExpression) : evaluateAttribute e input ≠ none →
      Window clock input (.nodeAttribute e)
  | resource (e : ResourceExpression) : Window clock input (.resource e)
  | operation (e : OperationExpression) : Window clock input (.operation e)
  | other : Window clock input .other

/-- Such conditions are written with each of the three operations: `t` is what the attributes of `e` are read as. -/
theorem window_written (clock : Int) (input : RuleInput) (e : DateExpression) (t : TimeExpression Time)
    (ht : match t with
      | .gt s => chosen e.operation = some .gt ∧ readTime clock e.start = some s
      | .lt s => chosen e.operation = some .lt ∧ readTime clock e.stop = some s
      | .inRange start stop d => chosen e.operation = some .inRange ∧ readTime clock e.start = start ∧
          readTime clock e.stop = stop ∧ e.duration = d.map durationElement)
    (hv : t.Valid Ordinary sinceEpoch) (hc : ClearTimes t) (ho : ∀ now, ∀ u ∈ (evaluate t now).2, Ordinary u) :
    Window clock input (.date e) := by
  refine .date e t hv hc (fun now => ?_) ho
  rw [evaluate_chosen]
  cases t with
  | gt s => simp only [ht.1, ht.2, evaluate]
  | lt s => simp only [ht.1, ht.2, evaluate]
  | inRange start stop d => simp only [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, evaluate]

/-- There are such rules: an `or` of something unknown and of a start that can be read. -/
example (input : RuleInput) : Window 0 input (.rule (some "or".toList)
    [.other, .date ⟨some "gt".toList, some "2024-03-01 09:00:00Z".toList, none, none, none⟩]) := by
  have hr : readTime 0 (some "2024-03-01 09:00:00Z".toList) = some ⟨2024, 61, 32400, 0⟩ := by decide +kernel
  refine .rule _ _ fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .other
  · refine window_written 0 input _ (.gt ⟨2024, 61, 32400, 0⟩) ⟨by decide, hr⟩ ?_ ?_ ?_
    · show Ordinary _; unfold Ordinary; decide
    · show Clear _; unfold Clear Ordinary; decide
    · intro now u hu
      simp only [evaluate, evaluateGt, setIfEarlier] at hu
      split at hu
      · cases hu
      · cases hu; unfold Ordinary; decide

/-- The input at another time. -/
def atTime (input : RuleInput) (now : Time) : RuleInput := { input with now := now }

/-- Times of a next change that are ordinary and later than now. -/
def Ahead (now : Time) (next : Option Time) : Prop := ∀ t ∈ next, Ordinary t ∧ sinceEpoch now < sinceEpoch t

/-- There is a time of a next change that is not after `limit`. -/
def By (limit : Int) (next : Option Time) : Prop := ∃ t ∈ next, sinceEpoch t ≤ limit

theorem offer_ahead (now : Time) (held new : Option Time) (h : Ahead now held) (hn : Ahead now new) :
    Ahead now (offer held new) ∧ (∀ limit, By limit held ∨ By limit new → By limit (offer held new)) := by
  rcases new with _ | t
  · exact ⟨h, fun limit hb => hb.elim id fun ⟨_, h, _⟩ => absurd h (by simp)⟩
  · rcases held with _ | u
    · exact ⟨hn, fun limit hb => hb.elim (fun ⟨_, h, _⟩ => absurd h (by simp)) id⟩
    · have hu := h u rfl
      have ht := hn t rfl
      have hle := compare_le t u ht.1 hu.1
      simp only [offer, setIfEarlier]
      by_cases hc : compareTimes t u < 0
      · simp only [hc, ↓reduceIte]
        refine ⟨hn, fun limit hb => hb.elim ?_ id⟩
        rintro ⟨x, hx, hl⟩
        cases hx
        exact ⟨t, rfl, Int.le_trans (hle.1 hc) hl⟩
      · simp only [hc, ↓reduceIte]
        refine ⟨h, fun limit hb => hb.elim id ?_⟩
        rintro ⟨x, hx, hl⟩
        cases hx
        exact ⟨u, rfl, Int.le_trans (hle.2 hc) hl⟩

/-- What an evaluation makes of the time of the next change: it stays ahead of now, is not later than before, and not
later than a time at which the answer is another one. -/
def Rechecked (now later : Time) (held : Option Time) (result : Option (Bool × Option Time)) (same : Prop) : Prop :=
  ∃ p next, result = some (p, next) ∧ Ahead now next ∧ (∀ limit, By limit held → By limit next) ∧
    (¬ same → By (sinceEpoch later) next)

theorem window_rechecked (clock : Int) (input : RuleInput) (now later : Time) (hn : Clear now) (hl : Clear later)
    (hlt : sinceEpoch now < sinceEpoch later) (c : Condition) (hw : Window clock input c) :
    ∀ held, Ahead now held → Rechecked now later held (evaluateCondition clock (atTime input now) c held)
      (conditionPasses clock (atTime input now) c = conditionPasses clock (atTime input later) c) := by
  induction hw with
  | rule op cs _ ih =>
    intro held hh
    simp only [evaluateCondition, conditionPasses_rule]
    generalize isNamed op "or" = any
    induction cs generalizing held with
    | nil => exact ⟨!any, held, rfl, hh, fun _ h => h, fun h => absurd rfl h⟩
    | cons c cs ihc =>
      obtain ⟨p, next, he, ha, hk, hd⟩ := ih c (by simp) held hh
      have hp : conditionPasses clock (atTime input now) c = some p := by
        rw [conditionPasses, ← evaluateCondition_offer clock _ c held, he]; rfl
      simp only [evaluateConditions, he, List.map_cons, hp]
      by_cases hany : p = any
      · subst hany
        refine ⟨p, next, by simp, ha, hk, fun hne => hd fun h => hne ?_⟩
        rw [← h, hp]; simp [together]
      · simp only [hany, ↓reduceIte]
        obtain ⟨q, next', he', ha', hk', hd'⟩ :=
          ihc (fun d hd => ‹∀ c' ∈ c :: cs, Window clock input c'› d (List.mem_cons_of_mem _ hd))
            (fun d hd => ih d (List.mem_cons_of_mem _ hd)) next ha
        refine ⟨q, next', he', ha', fun limit h => hk' limit (hk limit h), fun hne => ?_⟩
        by_cases hsame : conditionPasses clock (atTime input now) c = conditionPasses clock (atTime input later) c
        · refine hd' fun h => hne ?_
          rw [← hsame, hp]; simp only [together, hany, ↓reduceIte]; exact h
        · exact hk' _ (hd hsame)
  | date e t hv hc he ho =>
    intro held hh
    have h := offered t now hv hn hc (ho now)
    have hnew : Ahead now (evaluate t now).2 := fun u hu => ⟨ho now u hu, h.1 u hu⟩
    obtain ⟨ha, hk⟩ := offer_ahead now held _ hh hnew
    refine ⟨(evaluate t now).1.passes, offer held (evaluate t now).2, ?_, ha, fun limit hb => hk limit (.inl hb),
      fun hne => hk _ (.inr (h.2 later hl hlt fun hp => hne ?_))⟩
    · simp only [evaluateCondition, atTime]; rw [evaluate_offer, he]
    · simp only [conditionPasses, evaluateCondition, atTime, he, Option.map_some]
      exact congrArg some hp
  | nodeAttribute e he =>
    intro held hh
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 he
    exact ⟨b, held, by rw [evaluateCondition, show evaluateAttribute e (atTime input now) = some b from hb]; rfl, hh,
      fun _ h => h, fun h => absurd rfl h⟩
  | resource e => intro held hh; exact ⟨_, held, rfl, hh, fun _ h => h, fun h => absurd rfl h⟩
  | operation e => intro held hh; exact ⟨_, held, rfl, hh, fun _ h => h, fun h => absurd rfl h⟩
  | other => intro held hh; exact ⟨_, held, rfl, hh, fun _ h => h, fun h => absurd rfl h⟩

/-- The re-check that is asked for after the evaluation of a condition. -/
def scheduledFor (clock : Int) (input : RuleInput) (c : Condition) (now : Time) : Option Int :=
  (evaluateCondition clock (atTime input now) c none).bind fun result =>
    let by_ := recheckAfter now result.2 0
    if by_ = 0 then none else some by_

/-- **A rule whose answer changes with time alone is evaluated again by then**, from 1970 on, and unless a time comes
to 24:00:00 in UTC. -/
theorem expect_ruleRechecked (clock : Int) (input : RuleInput) :
    Expect.expectRuleRechecked (Window clock input) (fun t => Clear t ∧ 0 ≤ sinceEpoch t) sinceEpoch
      (fun c t => conditionPasses clock (atTime input t) c) (scheduledFor clock input) := by
  intro c now later hw hn hl hlt hne
  obtain ⟨p, next, he, ha, _, hd⟩ :=
    window_rechecked clock input now later hn.1 hl.1 hlt c hw none (fun _ h => absurd h (by simp))
  obtain ⟨t, rfl, hle⟩ := hd hne
  have h1 := ha t rfl
  obtain ⟨h2, h3⟩ := recheckAfter_later now t hn.2 h1.2
  exact ⟨sinceEpoch t, by simp [scheduledFor, he, h2, h3], h1.2, hle⟩

end PcmkVerif.Proofs.Rule
