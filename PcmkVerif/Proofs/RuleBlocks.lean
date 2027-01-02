-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.RuleBlocks
import PcmkVerif.Model.Rule
import PcmkVerif.Model.Rule.Expect
import PcmkVerif.Proofs.RuleRecheck
import PcmkVerif.Proofs.Score

/-!
# Rules: which of several blocks gives a value

The model of `pe_eval_nvpairs` against the specification (`PcmkVerif.Spec.RuleBlocks`) and our expectations.

How a caller reads blocks is told by two things: the ID that it names as the first, and whether later values replace earlier
ones. As documented are the cluster options if the bootstrap set is named and values stay (`isOptionReader`), and the
attributes if values are replaced (`isAttributeReader_overwrite`) or if values stay and no two blocks have the same score
(`attributes_distinct`). Not so are attributes with equal scores if values stay (`not_isAttributeReader`), and cluster
options if values are replaced (`not_isOptionReader`).
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Proofs.Date
open PcmkVerif.Spec.Rule (ValidBlocks bootstrapId)

/-! ## Sorting -/

section Sorting
variable {α : Type} (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c)
  (total : ∀ a b, le a b || le b a)
include trans total

/-- A stable sort keeps what holds of each element and the ones after it where the order does not decide. -/
theorem sort_stable (R : α → α → Prop) (l : List α) (h : l.Pairwise R) :
    (l.mergeSort le).Pairwise fun a b => le a b = true ∧ (le b a = true → R a b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := List.mergeSort_cons trans total a l
    have hs := List.pairwise_mergeSort trans total (a :: l)
    have ih := ih h.of_cons
    rw [h₂] at ih
    rw [h₁] at hs ⊢
    rw [List.pairwise_append] at ih hs ⊢
    rw [List.pairwise_cons] at hs ⊢
    refine ⟨ih.1, ⟨fun b hb => ⟨hs.2.1.1 b hb, fun _ => ?_⟩, ih.2.1⟩, fun b hb c hc => ?_⟩
    · refine List.rel_of_pairwise_cons h ((List.mergeSort_perm l le).subset ?_)
      rw [h₂]; exact List.mem_append_right _ hb
    · rcases List.mem_cons.1 hc with rfl | hc
      · refine ⟨hs.2.2 b hb _ List.mem_cons_self, fun hle => ?_⟩
        have := h₃ b hb
        simp [hle] at this
      · exact ih.2.2 b hb c hc

omit trans total in
theorem split_unique (a : α) : ∀ (l₁ l₂ m₁ m₂ : List α), l₁ ++ l₂ = m₁ ++ m₂ →
    (∀ b ∈ l₁, le a b = false) → (∀ b ∈ m₁, le a b = false) → (∀ b ∈ l₂, le a b = true) →
    (∀ b ∈ m₂, le a b = true) → l₁ = m₁ ∧ l₂ = m₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ m₁ m₂ h _ hm hl _
    rcases m₁ with _ | ⟨x, m₁⟩
    · exact ⟨rfl, h⟩
    · simp only [List.nil_append] at h
      have h1 := hm x (by simp)
      have h2 := hl x (by rw [h]; simp)
      simp [h1] at h2
  | cons x l₁ ih =>
    intro l₂ m₁ m₂ h hl hm hl' hm'
    rcases m₁ with _ | ⟨y, m₁⟩
    · simp only [List.nil_append] at h
      have h1 := hl x (by simp)
      have h2 := hm' x (by rw [← h]; simp)
      simp [h1] at h2
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih l₂ m₁ m₂ h (fun b hb => hl b (by simp [hb])) (fun b hb => hm b (by simp [hb])) hl' hm'
      exact ⟨rfl, rfl⟩

/-- What is left out may be left out before or after sorting. -/
theorem filter_sort (p : α → Bool) (l : List α) : (l.mergeSort le).filter p = (l.filter p).mergeSort le := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := List.mergeSort_cons trans total a l
    have hs := List.pairwise_mergeSort trans total (a :: l)
    rw [h₁, List.pairwise_append, List.pairwise_cons] at hs
    rw [h₂, List.filter_append] at ih
    by_cases hp : p a
    · obtain ⟨m₁, m₂, k₁, k₂, k₃⟩ := List.mergeSort_cons trans total a (l.filter p)
      have ks := List.pairwise_mergeSort trans total (a :: l.filter p)
      rw [k₁, List.pairwise_append, List.pairwise_cons] at ks
      rw [List.filter_cons_of_pos hp, h₁, k₁, List.filter_append, List.filter_cons_of_pos hp]
      obtain ⟨e₁, e₂⟩ := split_unique le a _ _ _ _ (ih.trans k₂)
        (fun b hb => by simpa using h₃ b (List.mem_filter.1 hb).1) (fun b hb => by simpa using k₃ b hb)
        (fun b hb => hs.2.1.1 b (List.mem_filter.1 hb).1) ks.2.1.1
      rw [e₁, e₂]
    · rw [List.filter_cons_of_neg hp, h₁, List.filter_append, List.filter_cons_of_neg hp, ih]

end Sorting

theorem staysBefore_total (first : Attr) (overwrite : Bool) (a b : Block) :
    (staysBefore first overwrite a b || staysBefore first overwrite b a) = true := by
  simp only [staysBefore]
  by_cases ha : a.id = first <;> by_cases hb : b.id = first <;> cases overwrite <;> simp [ha, hb] <;> omega

theorem staysBefore_trans (first : Attr) (overwrite : Bool) (a b c : Block) :
    staysBefore first overwrite a b = true → staysBefore first overwrite b c = true →
      staysBefore first overwrite a c = true := by
  simp only [staysBefore]
  by_cases ha : a.id = first <;> by_cases hb : b.id = first <;> by_cases hc : c.id = first <;>
    cases overwrite <;> simp [ha, hb, hc] <;> omega

/-! ## What becomes of one name -/

/-- What an `nvpair` makes of the value of a name. -/
def update (overwrite : Bool) (name : List Char) (held : Option (List Char)) : Attr × Attr → Option (List Char)
  | (some n, some value) =>
    if n ≠ name then held
    else if strEqCasei value "#default".toList then none
    else if held.isNone || overwrite then some value
    else held
  | _ => held

theorem lookup_filter (table : Table) (n name : List Char) :
    (table.filter (·.1 ≠ n)).lookup name = if name = n then none else table.lookup name := by
  induction table with
  | nil => simp
  | cons p table ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = n
    · subst hk
      rw [List.filter_cons_of_neg (by simp), ih]
      by_cases h : name = k
      · simp [h]
      · simp [h, List.lookup_cons, beq_false_of_ne h]
    · rw [List.filter_cons_of_pos (by simpa using hk), List.lookup_cons, List.lookup_cons, ih]
      by_cases h : name = k
      · subst h; simp [hk]
      · simp [beq_false_of_ne h]

theorem lookup_storePair (overwrite : Bool) (table : Table) (p : Attr × Attr) (name : List Char) :
    (storePair overwrite table p).lookup name = update overwrite name (table.lookup name) p := by
  rcases p with ⟨_ | n, _ | v⟩ <;> try rfl
  simp only [storePair, update]
  by_cases hn : n = name
  · subst hn
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · exact (lookup_filter table n n).trans (by simp)
    · split
      · simp
      · rfl
  · have hn' : ¬ name = n := fun h => hn h.symm
    have hl := (lookup_filter table n name).trans (by simp [hn'] : _ = table.lookup name)
    simp only [ne_eq, hn, not_false_eq_true, ↓reduceIte]
    split
    · exact hl
    · split
      · rw [List.lookup_cons, beq_false_of_ne hn']; exact hl
      · rfl

theorem lookup_storePairs (overwrite : Bool) (pairs : List (Attr × Attr)) (name : List Char) :
    ∀ table : Table, (pairs.foldl (storePair overwrite) table).lookup name =
      pairs.foldl (update overwrite name) (table.lookup name) := by
  induction pairs with
  | nil => intro _; rfl
  | cons p pairs ih => intro table; rw [List.foldl_cons, List.foldl_cons, ih, lookup_storePair]

/-! ## Whether a block applies -/

/-- Whether the rules of a block pass, `none` if their evaluation never ends. -/
def blockPasses (clock : Int) (input : RuleInput) (b : Block) : Option Bool :=
  (evaluateRules clock input b.rules none).map Prod.fst

theorem evaluateRules_offer (clock : Int) (input : RuleInput) (rules : List Condition) (next : Option Time) :
    (evaluateRules clock input rules next).map Prod.fst = (evaluateRules clock input rules none).map Prod.fst := by
  simp only [evaluateRules]
  split
  · rfl
  · exact evaluateConditions_offer clock input true rules next

/-- The table after some blocks, in the order in which they are evaluated. -/
def tableAfter (clock : Int) (input : RuleInput) (overwrite : Bool) : List Block → Table → Option Table
  | [], table => some table
  | b :: rest, table => (blockPasses clock input b).bind fun passes =>
    tableAfter clock input overwrite rest (if passes then b.pairs.foldl (storePair overwrite) table else table)

theorem evaluateInOrder_table (clock : Int) (input : RuleInput) (overwrite : Bool) (blocks : List Block) :
    ∀ table next, (evaluateInOrder clock input overwrite blocks (table, next)).map Prod.fst =
      tableAfter clock input overwrite blocks table := by
  induction blocks with
  | nil => intro _ _; rfl
  | cons b rest ih =>
    intro table next
    have h := evaluateRules_offer clock input b.rules next
    simp only [evaluateInOrder, evaluateBlock, tableAfter, blockPasses, ← h]
    rcases evaluateRules clock input b.rules next with _ | ⟨p, t⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      rw [ih]

/-- Blocks that do not apply may be left out. -/
theorem tableAfter_filter (clock : Int) (input : RuleInput) (overwrite : Bool) (blocks : List Block)
    (drop : Block → Bool) (h : ∀ b ∈ blocks, drop b = true → blockPasses clock input b = some false) :
    ∀ table, tableAfter clock input overwrite blocks table =
      tableAfter clock input overwrite (blocks.filter (!drop ·)) table := by
  induction blocks with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro table
    have ih := ih fun c hc => h c (by simp [hc])
    by_cases hb : drop b
    · rw [List.filter_cons_of_neg (by simp [hb]), ← ih, tableAfter, h b (by simp) hb]; rfl
    · rw [List.filter_cons_of_pos (by simp [hb]), tableAfter, tableAfter]
      congr 1; funext p; exact ih _

/-! ## The blocks of the specification -/

/-- Rules for the blocks of the specification: none for one without, and else some that pass just if its rule is
satisfied. -/
def Faithful (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition) : Prop :=
  ∀ b, (b.rule = none → rulesOf b = []) ∧
    ∀ p, b.rule = some p → rulesOf b ≠ [] ∧ (evaluateRules clock input (rulesOf b) none).map Prod.fst = some p

/-- A name and a value, as the model takes them. -/
def pairOf (p : String × String) : Attr × Attr := (some p.1.toList, some p.2.toList)

/-- A block of the specification, as the model takes it. -/
def blockOf (rulesOf : Spec.Rule.Block → List Condition) (b : Spec.Rule.Block) : Block where
  element := "instance_attributes".toList
  id := some b.id.toList
  score := b.score.map fun s => (toString s).toList
  rules := rulesOf b
  pairs := b.values.map pairOf

/-- The value that the model gives to a name, for blocks of the specification and a table that is empty before. All of
the blocks are of one element and no element is asked for, which is the same as asking for theirs. -/
def readBlocks (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition) (first : Option String)
    (overwrite : Bool) (blocks : List Spec.Rule.Block) (name : String) : Option String :=
  ((evaluateBlocks clock input none (text first) overwrite (blocks.map (blockOf rulesOf)) ([], none)).bind
    fun result => result.1.lookup name.toList).map String.ofList

theorem rank_blockOf (rulesOf : Spec.Rule.Block → List Condition) (b : Spec.Rule.Block)
    (h : ∀ s ∈ b.score, Spec.InRange s) : (blockOf rulesOf b).rank = b.rank := by
  rcases hs : b.score with _ | s
  · simp only [blockOf, Block.rank, Spec.Rule.Block.rank, hs]; decide
  · have := char2score_spec.integer ⟨0, 0, 0⟩ s (h s hs)
    simpa [blockOf, Block.rank, Spec.Rule.Block.rank, hs, char2scoreSpec, toHealthScores] using this

theorem blockPasses_blockOf (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) (b : Spec.Rule.Block) :
    blockPasses clock input (blockOf rulesOf b) = some (decide (b.rule ≠ some false)) := by
  rcases h : b.rule with _ | p
  · simp [blockPasses, blockOf, (hr b).1 h, evaluateRules]
  · simp only [blockPasses, blockOf, ((hr b).2 p h).2]
    cases p <;> simp

/-! ## The value that one block gives -/

/-- The value that a block has for a name; of several the first. -/
def valueIn (b : Spec.Rule.Block) (name : String) : Option String := b.values.lookup name

theorem lookup_of_mem {l : List (String × String)} (h : (l.map Prod.fst).Nodup) {name value : String}
    (hm : (name, value) ∈ l) : l.lookup name = some value := by
  induction l with
  | nil => simp at hm
  | cons p l ih =>
    obtain ⟨n, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; simp
    · have : name ≠ n := fun he => h.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      rw [List.lookup_cons, beq_false_of_ne this]; exact ih h.2 hm

theorem mem_of_lookup {l : List (String × String)} {name value : String} (h : l.lookup name = some value) :
    (name, value) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨n, v⟩ := p
    rw [List.lookup_cons] at h
    by_cases hn : name = n
    · subst hn; simp at h; simp [h]
    · rw [beq_false_of_ne hn] at h; exact List.mem_cons_of_mem _ (ih h)

/-- No value is `#default`, and no name is there twice. -/
def Plain (values : List (String × String)) : Prop :=
  (values.map Prod.fst).Nodup ∧ ∀ p ∈ values, p.2.toLower ≠ "#default"

theorem not_default {value : String} (h : value.toLower ≠ "#default") :
    strEqCasei value.toList ['#', 'd', 'e', 'f', 'a', 'u', 'l', 't'] = false := by
  rw [Bool.eq_false_iff]
  intro he
  apply h
  have he : value.toList.map Char.toLower = "#default".toList.map Char.toLower := by
    exact beq_iff_eq.1 he
  have h2 : "#default".toList.map Char.toLower = "#default".toList := by decide
  rw [String.toLower, ← String.toList_inj, String.toList_map, he, h2]

theorem update_values (overwrite : Bool) (name : String) (values : List (String × String)) (h : Plain values) :
    ∀ held : Option (List Char), (values.map pairOf).foldl (update overwrite name.toList) held =
      if overwrite then ((values.lookup name).map String.toList).or held
      else held.or ((values.lookup name).map String.toList) := by
  induction values with
  | nil => intro held; cases overwrite <;> simp
  | cons p values ih =>
    intro held
    obtain ⟨n, v⟩ := p
    have hd := not_default (h.2 (n, v) (by simp))
    have hn := (List.nodup_cons.1 h.1).1
    have ih := ih ⟨(List.nodup_cons.1 h.1).2, fun q hq => h.2 q (by simp [hq])⟩
    rw [List.map_cons, List.foldl_cons, ih]
    simp only [pairOf, update]
    by_cases he : n = name
    · subst he
      have hl : values.lookup n = none := by
        rcases hl : values.lookup n with _ | w
        · rfl
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hl)) hn
      cases overwrite <;> cases held <;> simp [hl, hd]
    · have he' : ¬ name = n := fun h => he h.symm
      have : n.toList ≠ name.toList := fun h => he (String.toList_inj.1 h)
      simp [this, List.lookup_cons, beq_false_of_ne he']

/-! ## The value that several blocks give -/

/-- What a block offers for a name. -/
def offerOf (b : Spec.Rule.Block) (name : String) : Option String :=
  if b.rule = some false then none else b.values.lookup name

theorem offers_iff (b : Spec.Rule.Block) (name : String) : b.Offers name ↔ ∃ v, offerOf b name = some v := by
  simp only [Spec.Rule.Block.Offers, Spec.Rule.Block.Applies, offerOf]
  constructor
  · rintro ⟨h, v, hv⟩
    simp only [h, ↓reduceIte]
    rcases hl : b.values.lookup name with _ | w
    · have := List.lookup_eq_none_iff.1 hl (name, v) hv
      simp at this
    · exact ⟨w, rfl⟩
  · rintro ⟨v, hv⟩
    split at hv
    · cases hv
    · exact ⟨by assumption, v, mem_of_lookup hv⟩

/-- The value after blocks in the order in which they are evaluated: that of the first that offers one, or the last. -/
theorem lookup_tableAfter (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) (overwrite : Bool) (name : String) (blocks : List Spec.Rule.Block)
    (h : ∀ b ∈ blocks, Plain b.values) :
    ∀ table, ((tableAfter clock input overwrite (blocks.map (blockOf rulesOf)) table).bind
        fun t => t.lookup name.toList) =
      if overwrite then ((blocks.reverse.findSome? (offerOf · name)).map String.toList).or (table.lookup name.toList)
      else (table.lookup name.toList).or ((blocks.findSome? (offerOf · name)).map String.toList) := by
  induction blocks with
  | nil => intro table; cases overwrite <;> simp [tableAfter]
  | cons b blocks ih =>
    intro table
    have hb := h b (by simp)
    rw [List.map_cons, tableAfter, blockPasses_blockOf clock input rulesOf hr, Option.bind_some,
      ih fun c hc => h c (by simp [hc])]
    have hl : (if (b.rule ≠ some false : Bool) = true then
        (blockOf rulesOf b).pairs.foldl (storePair overwrite) table else table).lookup name.toList =
        if overwrite then ((offerOf b name).map String.toList).or (table.lookup name.toList)
        else (table.lookup name.toList).or ((offerOf b name).map String.toList) := by
      by_cases ha : b.rule = some false
      · cases overwrite <;> simp [ha, offerOf]
      · simp only [ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, offerOf]
        rw [lookup_storePairs]; exact update_values overwrite name b.values hb _
    rw [hl]
    cases overwrite
    · simp only [Bool.false_eq_true, ↓reduceIte, List.findSome?_cons]
      cases table.lookup name.toList <;> cases offerOf b name <;> simp
    · simp only [↓reduceIte, List.reverse_cons, List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
      cases blocks.reverse.findSome? (offerOf · name) <;> cases offerOf b name <;> simp

/-! ## The order of the blocks -/

/-- `staysBefore` for blocks of the specification. -/
def before (first : Option String) (overwrite : Bool) (a b : Spec.Rule.Block) : Bool :=
  staysBefore (text first) overwrite (blockOf (fun _ => []) a) (blockOf (fun _ => []) b)

/-- The blocks of the specification in the order in which they are evaluated. -/
def ordered (first : Option String) (overwrite : Bool) (blocks : List Spec.Rule.Block) : List Spec.Rule.Block :=
  blocks.reverse.mergeSort (before first overwrite)

theorem orderBlocks_map (rulesOf : Spec.Rule.Block → List Condition) (first : Option String) (overwrite : Bool)
    (blocks : List Spec.Rule.Block) :
    orderBlocks (text first) overwrite (blocks.map (blockOf rulesOf)) =
      (ordered first overwrite blocks).map (blockOf rulesOf) := by
  rw [orderBlocks, ordered, ← List.map_reverse]
  exact (List.map_mergeSort (f := blockOf rulesOf) (r := before first overwrite) fun _ _ _ _ => rfl).symm

theorem readBlocks_eq (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) (first : Option String) (overwrite : Bool) (blocks : List Spec.Rule.Block)
    (h : ∀ b ∈ blocks, Plain b.values) (name : String) :
    readBlocks clock input rulesOf first overwrite blocks name =
      (if overwrite then (ordered first overwrite blocks).reverse else ordered first overwrite blocks).findSome?
        (offerOf · name) := by
  have hs : selectBlocks none (blocks.map (blockOf rulesOf)) = blocks.map (blockOf rulesOf) := by
    simp [selectBlocks]
  have ht := evaluateInOrder_table clock input overwrite ((ordered first overwrite blocks).map (blockOf rulesOf)) [] none
  have hl := lookup_tableAfter clock input rulesOf hr overwrite name (ordered first overwrite blocks)
    (fun b hb => h b (by simpa [ordered] using hb)) []
  rw [← ht] at hl
  rw [readBlocks, evaluateBlocks, hs, orderBlocks_map]
  rw [Option.bind_map] at hl
  simp only [Function.comp_def] at hl
  rw [hl]
  cases overwrite <;> simp [Option.map_map, Function.comp_def]

/-- Of two blocks in the order in which they are evaluated, the first stays before the other, and is listed after it if
the other could stay before it too. -/
theorem ordered_pairwise (first : Option String) (overwrite : Bool) (blocks : List Spec.Rule.Block) :
    (ordered first overwrite blocks).Pairwise fun a b =>
      before first overwrite a b = true ∧ (before first overwrite b a = true → List.Sublist [b, a] blocks) := by
  refine sort_stable (before first overwrite) (fun a b c => staysBefore_trans _ _ _ _ _)
    (fun a b => staysBefore_total _ _ _ _) (fun a b => List.Sublist [b, a] blocks) _ ?_
  rw [List.pairwise_reverse]
  exact List.pairwise_iff_forall_sublist.2 fun h => h

/-- The first block that offers a name, and what is known of the others. -/
theorem winner (first : Option String) (blocks : List Spec.Rule.Block) (name value : String)
    (h : (ordered first false blocks).findSome? (offerOf · name) = some value) :
    ∃ b ∈ blocks, offerOf b name = some value ∧ ∀ c ∈ blocks, c.Offers name → c = b ∨
      (before first false b c = true ∧ (before first false c b = true → List.Sublist [c, b] blocks)) := by
  obtain ⟨p, b, q, he, hv, hp⟩ := List.findSome?_eq_some_iff.1 h
  have hm : ∀ c, c ∈ blocks ↔ c ∈ ordered first false blocks := fun c => by simp [ordered]
  refine ⟨b, (hm b).2 (by simp [he]), hv, fun c hc ho => ?_⟩
  have hw := ordered_pairwise first false blocks
  rw [he] at hw
  rw [hm, he] at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨v, hv⟩ := (offers_iff c name).1 ho
    rw [hp c hc] at hv; cases hv
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl rfl
    · exact .inr ((List.pairwise_cons.1 (List.pairwise_append.1 hw).2.1).1 c hc)

/-- The last block that offers a name, and what is known of the others. -/
theorem winner_last (first : Option String) (blocks : List Spec.Rule.Block) (name value : String)
    (h : (ordered first true blocks).reverse.findSome? (offerOf · name) = some value) :
    ∃ b ∈ blocks, offerOf b name = some value ∧ ∀ c ∈ blocks, c.Offers name → c = b ∨
      (before first true c b = true ∧ (before first true b c = true → List.Sublist [b, c] blocks)) := by
  obtain ⟨p, b, q, he, hv, hp⟩ := List.findSome?_eq_some_iff.1 h
  have hm : ∀ c, c ∈ blocks ↔ c ∈ (ordered first true blocks).reverse := fun c => by simp [ordered]
  refine ⟨b, (hm b).2 (by simp [he]), hv, fun c hc ho => ?_⟩
  have hw := List.pairwise_reverse.2 (ordered_pairwise first true blocks)
  rw [he] at hw
  rw [hm, he] at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨v, hv⟩ := (offers_iff c name).1 ho
    rw [hp c hc] at hv; cases hv
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl rfl
    · exact .inr ((List.pairwise_cons.1 (List.pairwise_append.1 hw).2.1).1 c hc)

/-! ## Against the specification -/

theorem plain_of_valid {blocks : List Spec.Rule.Block} (h : ValidBlocks blocks) : ∀ b ∈ blocks, Plain b.values :=
  fun b hb => (h.2 b hb).2

theorem id_toList (a b : Spec.Rule.Block) : ((some a.id.toList : Attr) = some b.id.toList) ↔ a.id = b.id := by
  rw [Option.some.injEq, String.toList_inj]

/-- `before` where no block is named as the first. -/
theorem before_none (overwrite : Bool) {a b : Spec.Rule.Block} (ha : ∀ s ∈ a.score, Spec.InRange s)
    (hb : ∀ s ∈ b.score, Spec.InRange s) :
    before none overwrite a b = true ↔ if overwrite then a.rank ≤ b.rank else b.rank ≤ a.rank := by
  simp only [before, staysBefore, rank_blockOf _ a ha, rank_blockOf _ b hb]
  cases overwrite <;> simp [blockOf, text]

/-- `before` where values are not overwritten and the bootstrap set is named. -/
theorem before_bootstrap {a b : Spec.Rule.Block} (ha : ∀ s ∈ a.score, Spec.InRange s)
    (hb : ∀ s ∈ b.score, Spec.InRange s) :
    before (some bootstrapId) false a b = true ↔
      a.id = bootstrapId ∨ (b.id ≠ bootstrapId ∧ b.rank ≤ a.rank) := by
  simp only [before, staysBefore, rank_blockOf _ a ha, rank_blockOf _ b hb]
  simp only [blockOf, text, Option.map_some, Option.some.injEq, String.toList_inj]
  by_cases h : a.id = bootstrapId <;> by_cases h' : b.id = bootstrapId <;> simp [h, h']

theorem offers_of {b : Spec.Rule.Block} {name value : String} (h : offerOf b name = some value) :
    b.Applies ∧ (name, value) ∈ b.values := by
  simp only [offerOf] at h
  split at h
  · cases h
  · exact ⟨by assumption, mem_of_lookup h⟩

theorem offerOf_of {b : Spec.Rule.Block} {name value : String} (hp : Plain b.values) (ha : b.Applies)
    (hv : (name, value) ∈ b.values) : offerOf b name = some value := by
  simp only [offerOf, show ¬ b.rule = some false from ha, ↓reduceIte]
  exact lookup_of_mem hp.1 hv

/-- Without a block that offers the name there is no value. -/
theorem findSome_none (blocks : List Spec.Rule.Block) (name : String) (h : ∀ b ∈ blocks, ¬ b.Offers name) :
    blocks.findSome? (offerOf · name) = none := by
  rw [List.findSome?_eq_none_iff]
  intro b hb
  rcases ho : offerOf b name with _ | v
  · rfl
  · exact absurd ((offers_iff b name).2 ⟨v, ho⟩) (h b hb)

theorem findSome_some (blocks : List Spec.Rule.Block) (name : String) (b : Spec.Rule.Block) (hb : b ∈ blocks)
    (h : b.Offers name) : ∃ v, blocks.findSome? (offerOf · name) = some v := by
  rcases hf : blocks.findSome? (offerOf · name) with _ | v
  · obtain ⟨v, hv⟩ := (offers_iff b name).1 h
    rw [List.findSome?_eq_none_iff.1 hf b hb] at hv; cases hv
  · exact ⟨v, rfl⟩

theorem mem_ordered (first : Option String) (overwrite : Bool) (blocks : List Spec.Rule.Block) (b : Spec.Rule.Block) :
    b ∈ ordered first overwrite blocks ↔ b ∈ blocks := by simp [ordered]

/-- Two blocks of a list with distinct IDs are not listed both ways round. -/
theorem sublist_asymm {blocks : List Spec.Rule.Block} (h : (blocks.map Spec.Rule.Block.id).Nodup)
    {a b : Spec.Rule.Block} (h1 : List.Sublist [a, b] blocks) : ¬ List.Sublist [b, a] blocks := by
  have hn : blocks.Nodup := (List.pairwise_map.1 h).imp fun h he => h (congrArg _ he)
  induction blocks with
  | nil => simp at h1
  | cons c blocks ih =>
    intro h2
    have hc := (List.nodup_cons.1 hn).1
    rcases h1 with _ | h1 | h1 <;> rcases h2 with _ | h2 | h2
    · exact ih (List.nodup_cons.1 h).2 ‹_› (List.nodup_cons.1 hn).2 ‹_›
    · exact hc ((‹List.Sublist [a, _] blocks›).subset (by simp))
    · exact hc ((‹List.Sublist [b, _] blocks›).subset (by simp))
    · exact hc ((‹List.Sublist [_] blocks›).subset (by simp))

/-- **If later values replace earlier ones, the value of an instance attribute is as documented.** Pacemaker does
not read the `instance_attributes` of a resource in this way, but the `meta_attributes` of operations and the transient
attributes of nodes. -/
theorem isAttributeReader_overwrite (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) :
    Spec.Rule.IsAttributeReader (readBlocks clock input rulesOf none true) := by
  intro blocks hv name
  rw [readBlocks_eq clock input rulesOf hr _ _ _ (plain_of_valid hv)]
  simp only [↓reduceIte]
  refine ⟨?_, fun h => findSome_none _ _ fun b hb => h b (by simpa [mem_ordered] using hb)⟩
  rintro value ⟨pre, b, post, he, ha, hm, hlt, hle⟩
  have hb : b ∈ blocks := by simp [he]
  obtain ⟨w, hw⟩ := findSome_some (ordered none true blocks).reverse name b (by simpa [mem_ordered] using hb)
    ⟨ha, value, hm⟩
  rw [hw]
  obtain ⟨c, hc, hoc, hall⟩ := winner_last none blocks name w hw
  rcases hall b hb ⟨ha, value, hm⟩ with rfl | ⟨h1, h2⟩
  · exact hoc.symm.trans (offerOf_of (plain_of_valid hv _ hb) ha hm)
  · exfalso
    have hsb := (hv.2 b hb).1
    have hsc := (hv.2 c hc).1
    rw [before_none true hsb hsc] at h1
    rw [before_none true hsc hsb] at h2
    simp only [↓reduceIte] at h1 h2
    have hco := (offers_iff c name).2 ⟨w, hoc⟩
    rw [he] at hc
    rcases List.mem_append.1 hc with hc | hc
    · have := hlt c hc hco; omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · have hs := h2 (Int.le_refl _)
        exact sublist_asymm hv.1 hs hs
      · refine sublist_asymm hv.1 (h2 (hle c hc hco)) ?_
        rw [he]
        exact List.Sublist.trans (by simpa using hc) (List.sublist_append_right pre (b :: post))

/-- **If earlier values stay, the value of an instance attribute is as documented where no two blocks have the same
score.** In this way Pacemaker reads the `instance_attributes` of resources. -/
theorem attributes_distinct (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) (blocks : List Spec.Rule.Block) (hv : ValidBlocks blocks)
    (hd : blocks.Pairwise fun a b => a.rank ≠ b.rank) (name : String) :
    (∀ value, Spec.Rule.GivesAttribute blocks name value →
      readBlocks clock input rulesOf none false blocks name = some value) ∧
    ((∀ b ∈ blocks, ¬ b.Offers name) → readBlocks clock input rulesOf none false blocks name = none) := by
  rw [readBlocks_eq clock input rulesOf hr _ _ _ (plain_of_valid hv)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, fun h => findSome_none _ _ fun b hb => h b ((mem_ordered _ _ _ _).1 hb)⟩
  rintro value ⟨pre, b, post, he, ha, hm, hlt, hle⟩
  have hb : b ∈ blocks := by simp [he]
  obtain ⟨w, hw⟩ := findSome_some (ordered none false blocks) name b ((mem_ordered _ _ _ _).2 hb) ⟨ha, value, hm⟩
  rw [hw]
  obtain ⟨c, hc, hoc, hall⟩ := winner none blocks name w hw
  rcases hall b hb ⟨ha, value, hm⟩ with rfl | ⟨h1, _⟩
  · exact hoc.symm.trans (offerOf_of (plain_of_valid hv _ hb) ha hm)
  · rw [before_none false (hv.2 c hc).1 (hv.2 b hb).1] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have hco := (offers_iff c name).2 ⟨w, hoc⟩
    rw [he] at hc hd
    rcases List.mem_append.1 hc with hc | hc
    · have := hlt c hc hco; omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hoc.symm.trans (offerOf_of (plain_of_valid hv _ hb) ha hm)
      · have := hle c hc hco
        have := (List.pairwise_cons.1 (List.pairwise_append.1 hd).2.1).1 c hc
        omega

/-- **If earlier values stay and the bootstrap set is named as the first, the value of a cluster option is as
documented.** In this way the scheduler and the controller read them. -/
theorem isOptionReader (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) :
    Spec.Rule.IsOptionReader (readBlocks clock input rulesOf (some bootstrapId) false) := by
  intro blocks hv name
  rw [readBlocks_eq clock input rulesOf hr _ _ _ (plain_of_valid hv)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, fun h => findSome_none _ _ fun b hb => h b ((mem_ordered _ _ _ _).1 hb)⟩
  rintro ⟨b, hb, ho⟩
  obtain ⟨w, hw⟩ := findSome_some (ordered (some bootstrapId) false blocks) name b ((mem_ordered _ _ _ _).2 hb) ho
  obtain ⟨c, hc, hoc, hall⟩ := winner (some bootstrapId) blocks name w hw
  refine ⟨w, ⟨c, hc, (offers_of hoc).1, (offers_of hoc).2, fun d hd hdo => ?_⟩, hw⟩
  rcases hall d hd hdo with rfl | ⟨h1, _⟩
  · by_cases h : d.id = bootstrapId
    · exact .inl h
    · exact .inr ⟨h, Int.le_refl _⟩
  · exact (before_bootstrap (hv.2 c hc).1 (hv.2 d hd).1).1 h1

/-! ## Where the model violates the specification -/

/-- The order of two blocks. -/
theorem ordered_two (first : Option String) (overwrite : Bool) (a b : Spec.Rule.Block) :
    ordered first overwrite [a, b] = if before first overwrite b a then [b, a] else [a, b] := by
  show List.mergeSort [b, a] _ = _
  by_cases h : before first overwrite b a
  · simp only [h, ↓reduceIte]; exact List.mergeSort_of_pairwise (by simp [h])
  · simp [h]

/-- Two blocks without a score and without a rule, with the values 1 and 2 for `port`. -/
def twoPorts : List Spec.Rule.Block := [{ id := "a", values := [("port", "1")] }, { id := "b", values := [("port", "2")] }]

/-- The bootstrap set switches `enable-acl` on, and another one switches it off. -/
def twoAcls : List Spec.Rule.Block :=
  [{ id := "cib-bootstrap-options", values := [("enable-acl", "true")] },
   { id := "other", values := [("enable-acl", "false")] }]

theorem twoPorts_valid : ValidBlocks twoPorts := by
  refine ⟨by decide, ?_⟩
  intro b hb
  simp only [twoPorts, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> exact ⟨by simp, by decide, by decide +kernel⟩

theorem twoAcls_valid : ValidBlocks twoAcls := by
  refine ⟨by decide, ?_⟩
  intro b hb
  simp only [twoAcls, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> exact ⟨by simp, by decide, by decide +kernel⟩

/-- **Of two blocks with the same score the one listed last gives the value.** -/
theorem equalScores_lastListed (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) : readBlocks clock input rulesOf none false twoPorts "port" = some "2" := by
  rw [readBlocks_eq clock input rulesOf hr _ _ _ (plain_of_valid twoPorts_valid), twoPorts, ordered_two]
  decide +kernel

theorem not_isAttributeReader (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) :
    ¬ Spec.Rule.IsAttributeReader (readBlocks clock input rulesOf none false) := by
  intro h
  have := (h twoPorts twoPorts_valid "port").1 "1"
    ⟨[], _, _, rfl, by simp [Spec.Rule.Block.Applies], by simp, by simp, fun c hc _ => by simp at hc; subst hc; decide⟩
  rw [equalScores_lastListed clock input rulesOf hr] at this
  exact absurd this (by decide)

/-- **If later values replace earlier ones, the bootstrap set gives way to any other.** In this way the CIB manager
reads the options of the cluster. -/
theorem bootstrap_overwritten (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) :
    readBlocks clock input rulesOf (some bootstrapId) true twoAcls "enable-acl" = some "false" := by
  rw [readBlocks_eq clock input rulesOf hr _ _ _ (plain_of_valid twoAcls_valid), twoAcls, ordered_two]
  decide +kernel

theorem not_isOptionReader (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) :
    ¬ Spec.Rule.IsOptionReader (readBlocks clock input rulesOf (some bootstrapId) true) := by
  intro h
  obtain ⟨v, ⟨b, hb, _, hm, hall⟩, hv⟩ := (h twoAcls twoAcls_valid "enable-acl").1
    ⟨_, List.mem_cons_self, by simp [Spec.Rule.Block.Applies], "true", by simp⟩
  rw [bootstrap_overwritten clock input rulesOf hr] at hv
  cases hv
  have := hall _ List.mem_cons_self ⟨by simp [Spec.Rule.Block.Applies], "true", by simp⟩
  simp only [twoAcls, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · simp at hm
  · exact absurd this (by decide)

/-- There are such rules: one without conditions, which passes with `and` and does not with `or`. -/
def simpleRules (b : Spec.Rule.Block) : List Condition :=
  match b.rule with
  | none => []
  | some true => [.rule none []]
  | some false => [.rule (some "or".toList) []]

theorem simpleRules_faithful (clock : Int) (input : RuleInput) : Faithful clock input simpleRules := by
  intro b
  simp only [simpleRules]
  rcases b.rule with _ | _ | _
  · exact ⟨fun _ => rfl, fun _ h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h (by simp), fun p h => by cases h; exact ⟨by simp, rfl⟩⟩
  · exact ⟨fun h => absurd h (by simp), fun p h => by cases h; exact ⟨by simp, rfl⟩⟩

/-! ## Against our expectations -/

/-- **The value `#default` in a block with a lower score removes what one with a higher score says.** -/
theorem expect_lowerYields_violated :
    ¬ Expect.expectLowerYields (readBlocks 0 ⟨⟨2024, 1, 0, 0⟩, none, none, none, none, 0, fun _ => none, fun _ => none,
      fun _ => none, none, []⟩ simpleRules none false) := by
  intro h
  have := h [{ id := "a", score := some 5, values := [("target-role", "Stopped")] }]
    { id := "b", values := [("target-role", "#default")] } [] "target-role" "Stopped" (by decide)
    (by
      intro b hb s hs
      simp at hb
      rcases hb with rfl | rfl <;> simp at hs
      subst hs; unfold Spec.InRange Spec.infinity; omega)
    (by intro b hb; simp at hb; subst hb; decide) (by decide +kernel)
  rw [readBlocks, evaluateBlocks, show ∀ l : List Block, selectBlocks none l = l by simp [selectBlocks], orderBlocks_map,
    List.singleton_append, ordered_two] at this
  exact absurd this (by decide +kernel)

/-- A block whose rule is not satisfied is as if it were not there, however the blocks are read. -/
theorem expect_unsatisfiedIgnored (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) (first : Option String) (overwrite : Bool) :
    Expect.expectUnsatisfiedIgnored (readBlocks clock input rulesOf first overwrite) := by
  have key : ∀ blocks name, readBlocks clock input rulesOf first overwrite blocks name =
      readBlocks clock input rulesOf first overwrite (blocks.filter (·.rule ≠ some false)) name := by
    intro blocks name
    let p : Block → Bool := fun b => blockPasses clock input b = some false
    have hs : ∀ l : List Spec.Rule.Block, selectBlocks none (l.map (blockOf rulesOf)) = l.map (blockOf rulesOf) :=
      fun l => by simp [selectBlocks]
    have hf : (blocks.filter (·.rule ≠ some false)).map (blockOf rulesOf) =
        (blocks.map (blockOf rulesOf)).filter (!p ·) := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun b _ => ?_
      simp only [p, Function.comp, blockPasses_blockOf clock input rulesOf hr b]
      by_cases h : b.rule = some false <;> simp [h]
    have ht : ∀ l : List Block, (evaluateInOrder clock input overwrite (orderBlocks (text first) overwrite l) ([], none)).map
        Prod.fst = (evaluateInOrder clock input overwrite (orderBlocks (text first) overwrite (l.filter (!p ·)))
          ([], none)).map Prod.fst := by
      intro l
      rw [evaluateInOrder_table, evaluateInOrder_table,
        tableAfter_filter clock input overwrite _ p fun b _ h => of_decide_eq_true h]
      rw [orderBlocks, orderBlocks, filter_sort _ (staysBefore_trans _ _) (staysBefore_total _ _), List.filter_reverse]
    have h := ht (blocks.map (blockOf rulesOf))
    rw [← hf] at h
    simp only [readBlocks, evaluateBlocks, hs]
    have hb : ∀ r : Option (Table × Option Time), (r.bind fun result => result.1.lookup name.toList) =
        (r.map Prod.fst).bind fun t => t.lookup name.toList := by rintro (_ | _) <;> rfl
    rw [hb, hb, h]
  intro pre b post name hb
  rw [key, key (pre ++ post)]
  simp [hb]

/-- **The CIB manager and the scheduler may have different values for one option.** -/
theorem expect_oneValue_violated (clock : Int) (input : RuleInput) (rulesOf : Spec.Rule.Block → List Condition)
    (hr : Faithful clock input rulesOf) :
    ¬ Expect.expectOneValue (readBlocks clock input rulesOf (some bootstrapId) false)
      (readBlocks clock input rulesOf (some bootstrapId) true) := by
  intro h
  have := h twoAcls twoAcls_valid "enable-acl"
  rw [bootstrap_overwritten clock input rulesOf hr,
    readBlocks_eq clock input rulesOf hr _ _ _ (plain_of_valid twoAcls_valid), twoAcls, ordered_two] at this
  exact absurd this (by decide +kernel)

/-! ## Values that time alone changes -/

/-- What of the blocks depends on the time are only conditions for which a re-check is scheduled. -/
def WindowBlocks (clock : Int) (input : RuleInput) (blocks : List Block) : Prop :=
  ∀ b ∈ blocks, ∀ r ∈ b.rules, Window clock input r

/-- Whether a block applies is another matter only once the time of the next change has come. -/
theorem rules_rechecked (clock : Int) (input : RuleInput) (now later : Time) (hn : Clear now) (hl : Clear later)
    (hlt : sinceEpoch now < sinceEpoch later) (b : Block) (hw : ∀ r ∈ b.rules, Window clock input r)
    (held : Option Time) (hh : Ahead now held) :
    Rechecked now later held (evaluateRules clock (atTime input now) b.rules held)
      (blockPasses clock (atTime input now) b = blockPasses clock (atTime input later) b) := by
  by_cases he : b.rules = []
  · simp only [blockPasses, evaluateRules, he, List.isEmpty_nil, ↓reduceIte]
    exact ⟨true, held, rfl, hh, fun _ h => h, fun h => absurd trivial h⟩
  · have hi : b.rules.isEmpty = false := by simpa using he
    have h := window_rechecked clock input now later hn hl hlt (.rule (some "or".toList) b.rules) (.rule _ _ hw) held hh
    have ho : isNamed (some "or".toList) "or" = true := by decide
    simpa only [blockPasses, evaluateRules, hi, Bool.false_eq_true, ↓reduceIte, conditionPasses, evaluateCondition, ho]
      using h

theorem blocks_rechecked (clock : Int) (input : RuleInput) (now later : Time) (hn : Clear now) (hl : Clear later)
    (hlt : sinceEpoch now < sinceEpoch later) (overwrite : Bool) (blocks : List Block)
    (hw : WindowBlocks clock input blocks) :
    ∀ table held, Ahead now held → ∃ after next,
      evaluateInOrder clock (atTime input now) overwrite blocks (table, held) = some (after, next) ∧ Ahead now next ∧
      (∀ limit, By limit held → By limit next) ∧
      (tableAfter clock (atTime input now) overwrite blocks table ≠
        tableAfter clock (atTime input later) overwrite blocks table → By (sinceEpoch later) next) := by
  induction blocks with
  | nil => intro table held hh; exact ⟨table, held, rfl, hh, fun _ h => h, fun h => absurd rfl h⟩
  | cons b rest ih =>
    intro table held hh
    obtain ⟨p, next, he, ha, hk, hd⟩ :=
      rules_rechecked clock input now later hn hl hlt b (hw b (by simp)) held hh
    obtain ⟨after, next', he', ha', hk', hd'⟩ := ih (fun c hc => hw c (by simp [hc]))
      (if p then b.pairs.foldl (storePair overwrite) table else table) next ha
    have hp : blockPasses clock (atTime input now) b = some p := by
      rw [blockPasses, ← evaluateRules_offer clock _ b.rules held, he]; rfl
    refine ⟨after, next', ?_, ha', fun limit h => hk' limit (hk limit h), fun hne => ?_⟩
    · simp only [evaluateInOrder, evaluateBlock, he, Option.map_some, Option.bind_some]; exact he'
    · by_cases hs : blockPasses clock (atTime input now) b = blockPasses clock (atTime input later) b
      · refine hd' fun h => hne ?_
        simp only [tableAfter, ← hs, hp, Option.bind_some]; exact h
      · exact hk' _ (hd hs)

/-- The value of a name at a time, with a table that has some values already. -/
def valueAt (clock : Int) (input : RuleInput) (wanted first : Attr) (overwrite : Bool) (table : Table)
    (blocks : List Block) (now : Time) (name : String) : Option String :=
  ((evaluateBlocks clock (atTime input now) wanted first overwrite blocks (table, none)).bind
    fun result => result.1.lookup name.toList).map String.ofList

/-- The re-check that is asked for after the evaluation of blocks. -/
def blocksScheduled (clock : Int) (input : RuleInput) (wanted first : Attr) (overwrite : Bool) (table : Table)
    (blocks : List Block) (now : Time) : Option Int :=
  (evaluateBlocks clock (atTime input now) wanted first overwrite blocks (table, none)).bind fun result =>
    let by_ := recheckAfter now result.2 0
    if by_ = 0 then none else some by_

/-- **Values that change with time alone are read again by then**, if the caller asks for the time of the next change,
from 1970 on, and unless a time comes to 24:00:00 in UTC. -/
theorem expect_valuesRechecked (clock : Int) (input : RuleInput) (wanted first : Attr) (overwrite : Bool)
    (table : Table) :
    Expect.expectValuesRechecked (WindowBlocks clock input) (fun t => Clear t ∧ 0 ≤ sinceEpoch t) sinceEpoch
      (valueAt clock input wanted first overwrite table)
      (blocksScheduled clock input wanted first overwrite table) := by
  intro blocks now later name hw hn hl hlt hne
  have hw' : WindowBlocks clock input (orderBlocks first overwrite (selectBlocks wanted blocks)) := by
    intro b hb
    refine hw b ?_
    have : b ∈ selectBlocks wanted blocks := by simpa [orderBlocks] using hb
    exact (List.mem_filter.1 this).1
  obtain ⟨after, next, he, ha, _, hd⟩ := blocks_rechecked clock input now later hn.1 hl.1 hlt overwrite _ hw' table none
    (fun _ h => absurd h (by simp))
  have hv : ∀ t, valueAt clock input wanted first overwrite table blocks t name =
      ((tableAfter clock (atTime input t) overwrite (orderBlocks first overwrite (selectBlocks wanted blocks)) table).bind
        fun t => t.lookup name.toList).map String.ofList := by
    intro t
    rw [← evaluateInOrder_table clock (atTime input t) overwrite _ table none, valueAt, evaluateBlocks, Option.bind_map]
    rfl
  obtain ⟨t, rfl, hle⟩ := hd fun h => hne (by rw [hv, hv, h])
  have h1 := ha t rfl
  obtain ⟨h2, h3⟩ := recheckAfter_later now t hn.2 h1.2
  exact ⟨sinceEpoch t, by simp [blocksScheduled, evaluateBlocks, he, h2, h3], h1.2, hle⟩

end PcmkVerif.Proofs.Rule
