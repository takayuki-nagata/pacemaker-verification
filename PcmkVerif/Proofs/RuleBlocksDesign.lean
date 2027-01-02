-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.RuleBlocks
import PcmkVerif.Proofs.RuleConditionsDesign

/-!
# Rules: the model of blocks has the design properties

The properties of `PcmkVerif.Model.Rule.Design` on blocks of names and values.
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule PcmkVerif.Model.Rule.Design
open PcmkVerif.Proofs.Date

/-- A block at its place, as the design properties see it. -/
def placed (b : Block × Nat) : Placed where
  position := b.2
  id := b.1.id
  score := match parseScore {} (b.1.score.map String.ofList) 0 with
    | (.ok, n) => if b.1.score = none then none else some n
    | (.einval, _) => none

theorem parseScore_einval (s : Option String) (h : (parseScore {} s 0).1 = .einval) : (parseScore {} s 0).2 = 0 := by
  rcases s with _ | s
  · cases h
  · have h0 : max (min 0 scoreInfinity) (-scoreInfinity) = 0 := by decide
    revert h
    simp only [parseScore, h0]
    repeat' split
    all_goals first
      | (intro h; cases h; done)
      | (intro _; rfl)

theorem placed_rank (b : Block × Nat) : (placed b).score.getD 0 = b.1.rank := by
  simp only [placed, Block.rank, char2score]
  rcases hs : b.1.score with _ | s
  · rfl
  · have h := parseScore_einval (some (String.ofList s))
    simp only [Option.map_some]
    rcases hp : parseScore {} (some (String.ofList s)) 0 with ⟨_ | _, n⟩
    · simp
    · rw [hp] at h; simpa using (h rfl).symm

/-- The blocks with their places, in the order in which they are evaluated. -/
def processed (first : Attr) (overwrite : Bool) (blocks : List Block) : List (Block × Nat) :=
  blocks.zipIdx.reverse.mergeSort fun a b => staysBefore first overwrite a.1 b.1

theorem processed_fst (first : Attr) (overwrite : Bool) (blocks : List Block) :
    (processed first overwrite blocks).map Prod.fst = orderBlocks first overwrite blocks := by
  rw [processed, orderBlocks, List.map_mergeSort (s := staysBefore first overwrite) fun _ _ _ _ => rfl,
    List.map_reverse, List.zipIdx_map_fst]

theorem design_blockOrder (first : Attr) (overwrite : Bool) (blocks : List Block) :
    designBlockOrder ⟨first, overwrite, blocks.zipIdx.map placed, (processed first overwrite blocks).map placed⟩ := by
  refine ⟨((List.mergeSort_perm _ _).trans (List.reverse_perm _)).map _, ?_⟩
  rw [List.pairwise_map]
  have hp : blocks.zipIdx.reverse.Pairwise fun a b => b.2 < a.2 := by
    rw [List.pairwise_reverse]
    have := List.pairwise_lt_range' (s := 0) (n := blocks.length) (step := 1)
    rw [← List.zipIdx_map_snd 0 blocks, List.pairwise_map] at this
    exact this
  refine (sort_stable (fun a b : Block × Nat => staysBefore first overwrite a.1 b.1)
    (fun a b c => staysBefore_trans _ _ _ _ _) (fun a b => staysBefore_total _ _ _ _) _ _ hp).imp ?_
  rintro a b ⟨h1, h2⟩
  simp only [placed_rank]
  simp only [placed]
  simp only [staysBefore] at h1 h2
  by_cases ha : a.1.id = first
  · exact .inl ⟨ha, fun hb => h2 (by simp [hb])⟩
  · by_cases hb : b.1.id = first
    · simp [ha, hb] at h1
    · refine .inr ⟨ha, hb, ?_⟩
      cases overwrite <;> simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at h1 h2 ⊢ <;>
        by_cases he : a.1.rank = b.1.rank
      · exact .inr ⟨he, h2 (by omega)⟩
      · exact .inl (by omega)
      · exact .inr ⟨he, h2 (by omega)⟩
      · exact .inl (by omega)

theorem design_blockElement (wanted : Attr) (children : List Block) (b : Block) (h : b ∈ children) (used : Bool)
    (hu : used = true ↔ b ∈ selectBlocks wanted children) : designBlockElement wanted b.element used := by
  simp [designBlockElement, hu, selectBlocks, h]

theorem design_stored (overwrite : Bool) (table : Table) (p : Attr × Attr) :
    designStored ⟨overwrite, p.1, p.2, (table.lookup ·), ((storePair overwrite table p).lookup ·)⟩ := by
  obtain ⟨name, value⟩ := p
  refine ⟨fun h => ?_, ?_⟩
  · funext n
    rcases name with _ | name <;> rcases value with _ | value <;> first | rfl | simp at h
  · rintro n v rfl rfl
    have hd : strEqCasei v "#default".toList = true ↔ Named (some v) "#default" := by
      have h2 : "#default".toList.map Char.toLower = "#default".toList := by decide
      simp only [strEqCasei, beq_iff_eq, h2, Named, Option.some.injEq, exists_eq_left']
    refine ⟨fun m hm => ?_, fun h => ?_, fun h => ⟨fun hc => ?_, fun ho hb => ?_⟩⟩
    · show (storePair _ _ _).lookup m = _
      rw [lookup_storePair, update, ite_eq_left (Ne.symm hm)]
    · show (storePair _ _ _).lookup n = _
      rw [lookup_storePair, update, ite_eq_right (by simp), ite_eq_left (hd.2 h)]
    · show (storePair _ _ _).lookup n = _
      rw [lookup_storePair, update, ite_eq_right (by simp), ite_eq_right (fun k => h (hd.1 k)), ite_eq_left]
      rcases hc with hc | hc
      · simp only at hc; simp [hc]
      · simp only at hc; simp [hc]
    · show (storePair _ _ _).lookup n = _
      simp only at ho hb
      rw [lookup_storePair, update, ite_eq_right (by simp), ite_eq_right (fun k => h (hd.1 k)), ite_eq_right]
      cases hl : table.lookup n <;> simp_all

/-- The evaluation of a block, from what is held before it. -/
def stepOf (clock : Int) (input : RuleInput) (overwrite : Bool) (b : Block × Nat) (held : Table × Option Time) :
    BlockStep :=
  let after := (evaluateBlock clock input overwrite held b.1).getD held
  { block := placed b, pairs := b.1.pairs,
    passes := b.1.rules.map fun r => (conditionPasses clock input r).getD false,
    table := (held.1.lookup ·), tableAfter := (after.1.lookup ·), held := held.2, heldAfter := after.2 }

/-- The evaluations of blocks, one after the other. -/
def stepsOf (clock : Int) (input : RuleInput) (overwrite : Bool) :
    List (Block × Nat) → Table × Option Time → List BlockStep
  | [], _ => []
  | b :: rest, held => stepOf clock input overwrite b held ::
      stepsOf clock input overwrite rest ((evaluateBlock clock input overwrite held b.1).getD held)

/-- The rules of a block whose evaluation ends. -/
theorem passes_ends (clock : Int) (input : RuleInput) (rules : List Condition)
    (h : ∀ r ∈ rules, conditionPasses clock input r ≠ none) :
    rules.map (conditionPasses clock input) =
      (rules.map fun r => (conditionPasses clock input r).getD false).map some := by
  rw [List.map_map]
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h r hr)
  simp [hb]

theorem design_block (clock : Int) (input : RuleInput) (overwrite : Bool) (b : Block × Nat) (held : Table × Option Time)
    (h : ∀ r ∈ b.1.rules, conditionPasses clock input r ≠ none) :
    designBlockSkipped (stepOf clock input overwrite b held) ∧
    ∃ tables, designBlockTaken overwrite (stepOf clock input overwrite b held) tables := by
  have hany := fun next after outcome =>
    design_anyRule clock input b.1.rules next after _ outcome (passes_ends clock input b.1.rules h)
  refine ⟨fun hne hp => ?_, ?_⟩
  · simp only [stepOf, evaluateBlock] at hne hp ⊢
    rcases he : evaluateRules clock input b.1.rules held.2 with _ | ⟨p, next⟩
    · rfl
    · have : p = false := Bool.eq_false_iff.2 fun hp' => ((hany _ _ _ he).1 hp').elim hne hp
      simp [this]
  · have chain : ∀ (pairs : List (Attr × Attr)) (table : Table), ∃ tables : List Table,
        tables.length = pairs.length + 1 ∧ tables.head? = some table ∧
        tables.getLast? = some (pairs.foldl (storePair overwrite) table) ∧
        ∀ i p t u, pairs[i]? = some p → tables[i]? = some t → tables[i + 1]? = some u → u = storePair overwrite t p := by
      intro pairs
      induction pairs with
      | nil => intro table; exact ⟨[table], rfl, rfl, rfl, by simp⟩
      | cons p pairs ih =>
        intro table
        obtain ⟨tables, h1, h2, h3, h4⟩ := ih (storePair overwrite table p)
        rcases tables with _ | ⟨t, tables⟩
        · simp at h1
        · refine ⟨table :: t :: tables, by simp at h1 ⊢; exact h1, rfl, by simpa using h3, ?_⟩
          rintro (_ | i) q x y hq hx hy
          · simp at hq hx hy h2; subst hq hx hy; exact h2
          · exact h4 i q x y (by simpa using hq) (by simpa using hx) (by simpa using hy)
    obtain ⟨tables, h1, h2, h3, h4⟩ := chain b.1.pairs held.1
    refine ⟨tables.map fun t => (t.lookup ·), fun hp => ?_⟩
    have hev : ∃ next, evaluateRules clock input b.1.rules held.2 = some (true, next) := by
      rcases he : evaluateRules clock input b.1.rules held.2 with _ | ⟨p, next⟩
      · exfalso
        have hr := evaluateRules_offer clock input b.1.rules held.2
        rw [he] at hr
        simp only [evaluateRules] at hr
        split at hr
        · simp at hr
        · have hc := conditionPasses_rule clock input (some "or".toList) b.1.rules
          rw [together_some _ _ (by
            intro hm
            obtain ⟨r, hr, hn⟩ := List.mem_map.1 hm
            exact h r hr hn)] at hc
          rw [conditionPasses, evaluateCondition, show isNamed (some "or".toList) "or" = true by decide, ← hr] at hc
          simp at hc
      · exact ⟨next, by rw [(hany _ _ _ he).2 hp]⟩
    obtain ⟨next, hev⟩ := hev
    simp only [stepOf, evaluateBlock, hev, Option.map_some, Option.getD_some, ↓reduceIte, List.length_map,
      List.head?_map, List.getLast?_map, h1, h2, h3, true_and]
    intro i name value before after hpi hbi hai
    rw [List.getElem?_map] at hbi hai
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hbi
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hai
    rw [h4 i _ t u hpi ht hu]
    exact design_stored overwrite t (name, value)

/-- **The blocks are evaluated one after the other, in the order of the design properties, each as they say**, if the
evaluation of every rule ends. -/
theorem design_everyBlock (clock : Int) (input : RuleInput) (wanted first : Attr) (overwrite : Bool)
    (children : List Block) (held after : Table × Option Time)
    (hr : ∀ b ∈ children, ∀ r ∈ b.rules, conditionPasses clock input r ≠ none)
    (h : evaluateBlocks clock input wanted first overwrite children held = some after) :
    let order := processed first overwrite (selectBlocks wanted children)
    let steps := stepsOf clock input overwrite order held
    designEveryBlock (order.map placed) steps (held.1.lookup ·) (after.1.lookup ·) held.2 after.2 ∧
      ∀ s ∈ steps, designBlockSkipped s ∧ ∃ tables, designBlockTaken overwrite s tables := by
  have hr' : ∀ b ∈ processed first overwrite (selectBlocks wanted children), ∀ r ∈ b.1.rules,
      conditionPasses clock input r ≠ none := by
    intro b hb
    have : b.1 ∈ (processed first overwrite (selectBlocks wanted children)).map Prod.fst := List.mem_map_of_mem hb
    rw [processed_fst] at this
    have : b.1 ∈ selectBlocks wanted children := by simpa [orderBlocks] using this
    exact hr b.1 (List.mem_filter.1 this).1
  rw [evaluateBlocks, ← processed_fst] at h
  revert h hr'
  generalize processed first overwrite (selectBlocks wanted children) = order
  intro h hr'
  show designEveryBlock _ (stepsOf clock input overwrite order held) _ _ _ _ ∧
    ∀ s ∈ stepsOf clock input overwrite order held, _
  induction order generalizing held with
  | nil =>
    simp only [List.map_nil, evaluateInOrder, Option.some.injEq] at h
    subst h
    exact ⟨⟨rfl, by simp [stepsOf], by simp [stepsOf], by simp [stepsOf], fun _ => ⟨rfl, rfl⟩⟩, by simp [stepsOf]⟩
  | cons b rest ih =>
    simp only [List.map_cons, evaluateInOrder] at h
    obtain ⟨mid, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ih mid h fun c hc => hr' c (by simp [hc])
    have hs : stepsOf clock input overwrite (b :: rest) held =
        stepOf clock input overwrite b held :: stepsOf clock input overwrite rest mid := by
      simp [stepsOf, hm]
    have ha : (stepOf clock input overwrite b held).tableAfter = (mid.1.lookup ·) ∧
        (stepOf clock input overwrite b held).heldAfter = mid.2 := by simp [stepOf, hm]
    rw [hs]
    refine ⟨⟨by simp only [List.map_cons, h1]; rfl, ?_, ?_, ?_, by simp⟩, ?_⟩
    · rintro (_ | i) s t hsi hti
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsi
        subst hsi
        rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?] at hti
        have := h3 t hti
        exact ⟨this.1.trans ha.1.symm, this.2.trans ha.2.symm⟩
      · exact h2 i s t (by simpa using hsi) (by simpa using hti)
    · intro s hs'; simp only [List.head?_cons, Option.some.injEq] at hs'; subst hs'; exact ⟨rfl, rfl⟩
    · intro s hs'
      rcases hrest : stepsOf clock input overwrite rest mid with _ | ⟨u, us⟩
      · rw [hrest] at hs'
        simp only [List.getLast?_singleton, Option.some.injEq] at hs'
        subst hs'
        have := h5 hrest
        exact ⟨ha.1.trans this.1.symm, ha.2.trans this.2.symm⟩
      · rw [hrest, List.getLast?_cons_cons, ← hrest] at hs'
        exact h4 s hs'
    · intro s hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact design_block clock input overwrite b held (hr' b (by simp))
      · exact h6 s hs'

end PcmkVerif.Proofs.Rule
