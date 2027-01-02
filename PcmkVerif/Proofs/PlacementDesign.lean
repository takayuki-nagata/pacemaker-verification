-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement.Design
import PcmkVerif.Proofs.PlacementTable
import PcmkVerif.Proofs.RuleBlocks

/-!
# Placement: the model has the design properties

The properties of `PcmkVerif.Model.Placement.Design`; those on failures are in `PcmkVerif.Proofs.PlacementFailures`.
-/

namespace PcmkVerif.Proofs.Placement

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule PcmkVerif.Model.Placement PcmkVerif.Model.Placement.Design
open PcmkVerif.Proofs.Rule (tableAfter update blockPasses lookup_storePairs evaluateInOrder_table evaluateCondition_offer)

/-- The table as the design properties see it. -/
def seen (t : Placement.Allowed) : Design.Allowed := fun n => t.lookup n

/-- A constraint as they see it. -/
def seenConstraint (c : Placement.Constraint) : Design.Constraint := ⟨fun n => c.scores.lookup n, c.role, c.discovery⟩

/-! ## The table -/

theorem design_start (f : Facts) :
    designStart f.symmetric (fun n => (f.nodes.find? (·.name = n)).map (·.own)) (seen f.initial) := by
  intro n
  simp only [seen, Facts.initial]
  cases f.symmetric with
  | false => rfl
  | true =>
    simp only [ite_true]
    induction f.nodes with
    | nil => rfl
    | cons m ns ih =>
      rw [List.map_cons, List.lookup_cons]
      by_cases hn : m.name = n
      · rw [List.find?_cons_of_pos (by simpa using hn)]; simp [hn]
      · have hb : (n == m.name) = false := beq_eq_false_iff_ne.mpr fun e => hn e.symm
        rw [List.find?_cons_of_neg (by simpa using hn), hb]; exact ih

theorem design_given (t : Placement.Allowed) (n : String) (own s : Int) :
    designGiven ⟨n, own, s, seen t, seen (t.give n own s)⟩ := by
  refine ⟨fun m hm => ?_, ?_⟩
  · simp only [seen, lookup_give, ite_eq_right hm]
  · simp only [seen, lookup_give, ite_true, given]

theorem design_applied (c : Placement.Constraint) (h : (c.scores.map (·.1)).Nodup) (next : Option String) (t : Placement.Allowed) :
    designApplied (seenConstraint c) next (seen t) (seen (applyConstraint next t c)) := by
  have hl : ∀ n, seen (applyConstraint next t c) n = step next n (seen t n) c := fun n => lookup_applyConstraint next t c n h
  refine ⟨fun h1 h2 => funext fun n => ?_, fun hr n => ⟨fun hs => ?_, fun s hs => ?_⟩⟩
  · rw [hl, step, ite_eq_left ⟨h1, h2⟩]
  · have hr : ¬ (c.role ≠ none ∧ c.role ≠ next) := fun h => hr.elim h.1 h.2
    have hs : c.scores.lookup n = none := hs
    rw [hl, step, ite_eq_right hr, hs]
  · have hr : ¬ (c.role ≠ none ∧ c.role ≠ next) := fun h => hr.elim h.1 h.2
    have hs : c.scores.lookup n = some s := hs
    refine ⟨joined c.discovery s (seen t n), by rw [hl, step, ite_eq_right hr, hs], fun hb => ?_, fun b hb => ?_⟩
    · rw [hb]; exact ⟨rfl, rfl⟩
    · rw [hb]; exact ⟨rfl, rfl⟩

theorem design_applyOrder (f : Facts) :
    designApplyOrder (f.configured.map seenConstraint)
      ((f.nodes.flatMap fun n => healthConstraint f.strategy f.allowUnhealthy n.name n.health).map seenConstraint)
      (f.applied.map seenConstraint) := by
  simp only [designApplyOrder, Facts.applied, List.reverse_append, List.map_append, List.map_reverse]

/-! ## What constraints are made -/

theorem design_nodeConstraint (c : Context) (l : Placement.Location) (node score : List Char) (recheck : Int)
    (hs : (l.target.select c.id).isSome) (hn : l.node = some node) (hv : l.score = some score) :
    ∃ made, unpackLocation c l recheck = some (made, recheck) ∧
      designNodeConstraint (c.nodes.find? fun n => strEqCasei n.name.toList node).isSome
        ((c.nodes.find? fun n => strEqCasei n.name.toList node).elim "" (·.name))
        (char2score c.health (some (String.ofList score))) (made.map seenConstraint) := by
  obtain ⟨⟨id, submatches⟩, hs⟩ := Option.isSome_iff_exists.mp hs
  simp only [unpackLocation, hs, hn, hv]
  cases c.nodes.find? fun n => strEqCasei n.name.toList node with
  | none => exact ⟨[], rfl, fun _ => rfl, fun h => by cases h⟩
  | some n =>
    refine ⟨_, rfl, And.intro (fun h => by cases h) fun _ => ⟨_, rfl, fun m => ?_⟩⟩
    simp only [seenConstraint, Option.elim_some, List.lookup_cons, List.lookup_nil]
    by_cases hm : m = n.name
    · simp [hm]
    · simp [hm, beq_false_of_ne hm]

/-- Whether the condition is satisfied on a node, `none` if its evaluation never ends. -/
def satisfiedOn (c : Context) (r : LocationRule) (id : Attr) (submatches : List (Int × Int)) (n : Placement.Node) : Option Bool :=
  (evaluateCondition c.clock (c.input id submatches n) r.condition none).map (·.1)

/-- Where the score of a rule comes from, as the design properties have it. -/
def ruleScoreOf (health : HealthScores) (r : LocationRule) (id : Attr) (submatches : List (Int × Int)) (nodes : List Placement.Node) :
    RuleScore :=
  match r.score, r.scoreAttribute with
  | some text, _ => .score (char2score health (some (String.ofList text)))
  | none, some name => .attribute fun n => ((nodes.find? (·.name = n)).bind fun n =>
      n.allAttributes.lookup (replaceSubmatches name id submatches)).map fun text => char2score health (some (String.ofList text))
  | none, none => .missing

theorem lookup_ruleScores (c : Context) (r : LocationRule) (id : Attr) (submatches : List (Int × Int)) (m : String) :
    ∀ (nodes : List Placement.Node) (next : Option Time) (scores : List (String × Int)) (next' : Option Time),
      (nodes.map (·.name)).Nodup → ruleScores c r id submatches nodes next = some (scores, next') →
      scores.lookup m = (nodes.find? (·.name = m)).bind fun n =>
        if satisfiedOn c r id submatches n = some true then some (ruleScore c.health r id submatches n) else none
  | [], _, _, _, _, h => by cases h; rfl
  | n :: rest, next, scores, next', hd, h => by
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [ruleScores] at h
    have ho := evaluateCondition_offer c.clock (c.input id submatches n) r.condition next
    cases he : evaluateCondition c.clock (c.input id submatches n) r.condition next with
    | none => rw [he] at h; cases h
    | some p =>
      obtain ⟨passes, next₁⟩ := p
      rw [he] at h ho
      obtain ⟨⟨more, next₂⟩, hm, e⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have ih := lookup_ruleScores c r id submatches m rest next₁ more next₂ hd.2 hm
      have hp : satisfiedOn c r id submatches n = some passes := ho.symm
      by_cases hn : n.name = m
      · have hf : rest.find? (·.name = m) = none := by
          rw [List.find?_eq_none]; intro x hx e
          exact hd.1 (by rw [hn, ← of_decide_eq_true e]; exact List.mem_map_of_mem hx)
        rw [hf] at ih
        rw [List.find?_cons_of_pos (by simpa using hn), Option.bind_some, hp]
        cases passes with
        | true => simp [hn]
        | false => simpa using ih
      · have hb : (m == n.name) = false := beq_eq_false_iff_ne.mpr fun e => hn e.symm
        rw [List.find?_cons_of_neg (by simpa using hn), ← ih]
        cases passes with
        | true => simp only [ite_true, List.lookup_cons, hb]
        | false => rfl

theorem design_ruleConstraint (c : Context) (r : LocationRule) (id : Attr) (submatches : List (Int × Int)) (next next' : Option Time)
    (role : Option String) (discovery : Discovery) (scores : List (String × Int)) (hd : (c.nodes.map (·.name)).Nodup)
    (h : ruleScores c r id submatches c.nodes next = some (scores, next')) :
    designRuleConstraint (fun n => (c.nodes.find? (·.name = n)).bind (satisfiedOn c r id submatches))
      (ruleScoreOf c.health r id submatches c.nodes) (seenConstraint { scores, role, discovery }) := by
  intro m
  have hl := lookup_ruleScores c r id submatches m c.nodes next scores next' hd h
  simp only [seenConstraint]
  cases hf : c.nodes.find? (·.name = m) with
  | none => rw [hf] at hl; exact ⟨fun _ => hl, fun h => by cases h⟩
  | some n =>
    rw [hf, Option.bind_some] at hl
    simp only [Option.bind_some]
    refine ⟨fun h => by rw [hl, ite_eq_right h], fun h => ?_⟩
    rw [hl, ite_eq_left h, ruleScoreOf, ruleScore]
    cases r.score with
    | some text => rfl
    | none =>
      cases r.scoreAttribute with
      | none => rfl
      | some name =>
        simp only [hf, Option.bind_some]
        cases n.allAttributes.lookup (replaceSubmatches name id submatches) <;> rfl

/-- What a location constraint with one rule, or with a node and a score, makes of the text of its role, seen from the list of the
constraints that are made. -/
def roleChoice (a : Attr) (inRule : Bool) (made : List Placement.Constraint) : RoleChoice :=
  ⟨a.map String.ofList, readRole a, inRule, !made.isEmpty, made.head?.bind (·.role)⟩

theorem locationRole_eq (a : Attr) : locationRole a = match a, readRole a with
    | none, _ => (true, none)
    | some _, none => (false, none)
    | some _, some role => (true, if role = "Started" || role = "Unpromoted" then none else some role) := by
  cases a with
  | none => rfl
  | some text => rw [locationRole]; cases readRole (some text) <;> rfl

theorem design_role_rule (c : Context) (discovery : Discovery) (id : Attr) (submatches : List (Int × Int)) (r : LocationRule)
    (next next' : Option Time) (made : List Placement.Constraint)
    (h : ruleConstraints c discovery id submatches [r] next = some (made, next')) : designRole (roleChoice r.role true made) := by
  simp only [ruleConstraints, locationRole_eq] at h
  cases ha : r.role with
  | none =>
    rw [ha] at h
    cases hs : ruleScores c r id submatches c.nodes next with
    | none => rw [hs] at h; cases h
    | some p => rw [hs] at h; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); simp [designRole, roleChoice]
  | some text =>
    rw [ha] at h
    cases hr : readRole (some text) with
    | none => rw [hr] at h; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); simp [designRole, roleChoice, hr]
    | some role =>
      rw [hr] at h
      cases hs : ruleScores c r id submatches c.nodes next with
      | none => rw [hs] at h; cases h
      | some p => rw [hs] at h; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); simp [designRole, roleChoice, hr]

theorem design_role_node (c : Context) (l : Placement.Location) (node score : List Char) (recheck recheck' : Int)
    (made : List Placement.Constraint) (hs : (l.target.select c.id).isSome) (hn : l.node = some node) (hv : l.score = some score)
    (hf : (c.nodes.find? fun n => strEqCasei n.name.toList node).isSome)
    (h : unpackLocation c l recheck = some (made, recheck')) : designRole (roleChoice l.role false made) := by
  obtain ⟨⟨id, submatches⟩, hs⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨n, hf⟩ := Option.isSome_iff_exists.mp hf
  simp only [unpackLocation, hs, hn, hv, hf] at h
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
  simp only [roleChoice, locationRole_eq]
  cases l.role with
  | none => simp [designRole]
  | some text => cases hr : readRole (some text) <;> simp [designRole]

theorem design_exclusive (configured : List Placement.Constraint) (t : Placement.Allowed) :
    designExclusive (configured.map seenConstraint) (seen t) (seen (applyExclusive (configured.any (·.discovery = .exclusive)) t)) := by
  constructor
  · intro h
    have : configured.any (·.discovery = .exclusive) = false := by
      rw [List.any_eq_false]; intro c hc
      have : c.discovery ≠ .exclusive := h _ (List.mem_map_of_mem hc)
      simpa using this
    rw [this]; rfl
  · rintro ⟨_, hm, he⟩ n
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have he : c.discovery = .exclusive := he
    have : configured.any (·.discovery = .exclusive) = true := List.any_eq_true.mpr ⟨c, hc, by simpa using he⟩
    simp only [seen, lookup_applyExclusive, this, true_and]
    refine ⟨fun h => by rw [h]; rfl, fun e h => ?_⟩
    rw [h]
    by_cases hd : e.discovery = .exclusive <;> simp [hd]

/-! ## Health, stickiness and failures -/

theorem design_healthValues (s : Strategy) (options : HealthScores) : designHealthValues s options (colours s options) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro rfl; rfl
  · rintro rfl; rfl
  · rintro (rfl | rfl) <;> rfl

theorem design_healthSum (s : Strategy) (base : Int) (values : List Int) : designHealthSum s base values (sumHealth s base values) :=
  ⟨values, .refl _, rfl⟩

theorem design_healthConstraint (s : Strategy) (allowUnhealthy : Bool) (node : String) (health : Int) :
    designHealthConstraint s allowUnhealthy node health ((healthConstraint s allowUnhealthy node health).map seenConstraint) := by
  refine ⟨fun h => by rw [healthConstraint, ite_eq_left h]; rfl, fun h1 h2 h3 => ?_⟩
  refine ⟨seenConstraint { scores := [(node, health)] }, ?_, rfl, rfl, fun n => ?_⟩
  · rw [healthConstraint, ite_eq_right]; · rfl
    rintro (h | h | ⟨h, h'⟩)
    · exact h1 h
    · exact h2 h
    · rw [h3 h] at h'; cases h'
  · simp only [seenConstraint, List.lookup_cons, List.lookup_nil]
    by_cases hn : n = node
    · simp [hn]
    · simp [hn, beq_false_of_ne hn]

theorem design_stickiness (f : Facts) (t : Placement.Allowed) :
    designStickiness ⟨f.managed, f.symmetric, f.stickiness, f.current.toList, seen t⟩ (f.stickyNode t) := by
  intro n
  simp only [Facts.stickyNode, Option.filter_eq_some_iff, seen]
  cases f.current with
  | none => simp
  | some m =>
    simp only [Option.some.injEq, Option.toList_some, List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, Option.isSome_iff_ne_none]
    constructor
    · rintro ⟨rfl, ⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, rfl, h3⟩
    · rintro ⟨h1, h2, rfl, h3⟩; exact ⟨rfl, ⟨h1, h2⟩, h3⟩

theorem design_threshold (configured failures : Int) :
    designThreshold configured failures (exhausted (usedThreshold configured) failures) := by
  have h : ∀ t : Int, exhausted t failures = true ↔ t ≠ 0 ∧ 0 < failures ∧ t ≤ failures := by
    intro t
    simp only [exhausted, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3 := of_decide_eq_true h3
      exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true (by omega)⟩
  rw [designThreshold, h, usedThreshold]
  by_cases hn : configured < 0
  · rw [ite_eq_left hn]; omega
  · rw [ite_eq_right hn]

/-! ## The choice -/

/-- A candidate as the design properties see it. -/
def seenCandidate (c : Placement.Candidate) : Design.Candidate := ⟨c.name, c.score, c.canRun⟩

/-- The assignment as they see it. -/
def assignment (f : Facts) : Assignment where
  managed := f.managedAtLast
  stopAll := f.stopAll
  stopped := f.stopped
  current := f.current
  candidates := (f.candidates f.table).map seenCandidate
  chosen := f.choose

theorem comesFirst_iff (current : Option String) {a b : Placement.Candidate} (h : a.name ≠ b.name) :
    ComesFirst current (seenCandidate a) (seenCandidate b) ↔ notAfter current a b = true := by
  have hc : ∀ c : Placement.Candidate, (seenCandidate c).compared = c.compared := fun _ => rfl
  simp only [ComesFirst, hc]
  by_cases he : a.compared = b.compared
  · rw [notAfter_of_eq he]
    simp only [he, Int.lt_irrefl, true_and, false_or]
    have hn : a.name.toUTF8.toList < b.name.toUTF8.toList ↔ nameLe a.name b.name = true := by
      constructor
      · intro hlt
        simp only [nameLe, Bool.not_eq_true', decide_eq_false_iff_not, List.not_lt]
        exact List.le_of_lt hlt
      · intro hle
        apply Classical.byContradiction
        intro hlt
        exact h (nameLe_antisymm hle (by simpa [nameLe] using hlt))
    exact or_congr Iff.rfl (and_congr Iff.rfl hn)
  · rw [notAfter_of_ne he]; simp [he]

theorem design_chosen (f : Facts) (h : (f.nodes.map (·.name)).Nodup) : designChosen (assignment f) := by
  intro hm ha _ n
  have hch : (assignment f).chosen = chooseNode f.current (f.candidates f.table) := by
    have hm : f.managedAtLast = true := hm
    have ha : f.stopAll = false := ha
    simp [assignment, Facts.choose, hm, ha]
  have hkeys : ((f.candidates f.table).map (·.name)).Nodup := by
    simpa [Facts.candidates, Function.comp_def] using keys_table f h
  rw [hch]
  have hcs : (assignment f).candidates = (f.candidates f.table).map seenCandidate := rfl
  have hcur : (assignment f).current = f.current := rfl
  rw [hcs, hcur]
  generalize f.candidates f.table = l at *
  have hinj : ∀ c ∈ l, ∀ d ∈ l, c.name = d.name → c = d := by
    clear hch hcs
    induction l with
    | nil => intro c hc; cases hc
    | cons x l ih =>
      simp only [List.map_cons, List.nodup_cons] at hkeys
      intro c hc d hd e
      rcases List.mem_cons.mp hc with h1 | h1 <;> rcases List.mem_cons.mp hd with h2 | h2
      · rw [h1, h2]
      · exact absurd (by rw [← h1, e]; exact List.mem_map_of_mem h2) hkeys.1
      · exact absurd (by rw [← h2, ← e]; exact List.mem_map_of_mem h1) hkeys.1
      · exact ih hkeys.2 c h1 d h2 e
  rw [chooseNode]
  constructor
  · intro hn
    cases hb : best f.current l with
    | none => rw [hb] at hn; cases hn
    | some c =>
      rw [hb] at hn
      simp only at hn
      split at hn
      · rename_i hok
        obtain ⟨hr, h0⟩ := Bool.and_eq_true_iff.mp hok
        obtain rfl := Option.some.inj hn
        refine ⟨_, List.mem_map_of_mem (best_mem _ _ _ hb), rfl, hr, of_decide_eq_true h0, fun d hm hne => ?_⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        rw [comesFirst_iff]
        · exact best_first _ _ _ hb d hd
        · intro e; exact hne (by rw [hinj _ (best_mem _ _ _ hb) d hd e])
      · cases hn
  · rintro ⟨_, hm, rfl, hr, h0, hfirst⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have hall : ∀ d ∈ l, notAfter f.current c d = true := by
      intro d hd
      by_cases he : c.name = d.name
      · rw [hinj c hc d hd he]; exact notAfter_refl _ _
      · refine (comesFirst_iff _ he).mp (hfirst _ (List.mem_map_of_mem hd) fun e => he ?_)
        exact (congrArg Design.Candidate.name e).symm
    cases hb : best f.current l with
    | none => rw [best_none _ _ hb] at hc; cases hc
    | some b =>
      have hcb := hinj c hc b (best_mem _ _ _ hb) (notAfter_antisymm (hall b (best_mem _ _ _ hb)) (best_first _ _ _ hb c hc))
      subst hcb
      have hr : c.canRun = true := hr
      have h0 : 0 ≤ c.score := h0
      simp [hr, h0]; rfl

theorem design_unmanaged (f : Facts) : designUnmanaged (assignment f) := by
  intro h
  have h : f.managedAtLast = false := h
  show f.choose = f.current
  simp [Facts.choose, h]

theorem design_stopped (f : Facts) (h : (f.nodes.map (·.name)).Nodup) : designStopped (assignment f) :=
  fun hm hs => choose_stopped f h hm hs.symm

theorem design_managed (isManaged maintenance clusterMaintenance nodeMaintenance : Bool) :
    designManaged isManaged maintenance clusterMaintenance nodeMaintenance
      (managed isManaged maintenance clusterMaintenance nodeMaintenance) := by
  cases isManaged <;> cases maintenance <;> cases clusterMaintenance <;> cases nodeMaintenance <;> simp [designManaged, managed]

theorem design_managedAtLast (managed fencing device : Bool) :
    designManagedAtLast managed fencing device (managedAtLast managed fencing device) := by
  cases managed <;> cases fencing <;> cases device <;> simp [designManagedAtLast, managedAtLast]

theorem design_unmanagedGiven (f : Facts) (t : Placement.Allowed) :
    ∃ receives, designUnmanagedGiven f.managed f.current.toList receives ∧
      f.pin t = match receives with
        | some n => t.give n (f.weightOf n) scoreInfinity
        | none => t := by
  refine ⟨if f.managed then none else f.current, fun _ => by cases f.current <;> rfl, ?_⟩
  rw [Facts.pin]
  cases f.current <;> cases f.managed <;> rfl

/-! ## Meta-attributes -/

theorem update_or {pairs : List (Attr × Attr)} {name : List Char}
    (h : ∀ v, (some name, some v) ∈ pairs → strEqCasei v "#default".toList = false) :
    ∃ o, ∀ held, pairs.foldl (update false name) held = held.or o := by
  induction pairs with
  | nil => exact ⟨none, fun held => by simp⟩
  | cons p pairs ih =>
    obtain ⟨o, ho⟩ := ih fun v hv => h v (by simp [hv])
    rcases p with ⟨_ | n, _ | v⟩
    · exact ⟨o, ho⟩
    · exact ⟨o, ho⟩
    · exact ⟨o, ho⟩
    · by_cases hn : n = name
      · subst hn
        refine ⟨some v, fun held => ?_⟩
        rw [List.foldl_cons, ho]
        simp only [update, ne_eq, not_true_eq_false, ite_false, h v (by simp), Bool.false_eq_true]
        cases held <;> simp
      · refine ⟨o, fun held => ?_⟩
        rw [List.foldl_cons, ho]; simp [update, hn]

theorem tableAfter_or (clock : Int) (input : RuleInput) {blocks : List Block} {name : List Char}
    (h : ∀ b ∈ blocks, ∀ v, (some name, some v) ∈ b.pairs → strEqCasei v "#default".toList = false) :
    (∀ t, tableAfter clock input false blocks t = none) ∨
    ∃ o, ∀ t, ∃ t', tableAfter clock input false blocks t = some t' ∧ t'.lookup name = (t.lookup name).or o := by
  induction blocks with
  | nil => exact .inr ⟨none, fun t => ⟨t, rfl, by simp⟩⟩
  | cons b rest ih =>
    simp only [tableAfter]
    cases blockPasses clock input b with
    | none => exact .inl fun _ => rfl
    | some passes =>
      rcases ih fun c hc => h c (by simp [hc]) with hi | ⟨o, ho⟩
      · exact .inl fun t => hi _
      · right
        obtain ⟨u, hu⟩ := update_or (h b (by simp))
        cases passes with
        | false => exact ⟨o, ho⟩
        | true =>
          refine ⟨u.or o, fun t => ?_⟩
          obtain ⟨t', h1, h2⟩ := ho (b.pairs.foldl (storePair false) t)
          exact ⟨t', h1, by rw [h2, lookup_storePairs, hu, Option.or_assoc]⟩

/-- What the blocks of an element give to a table that is empty. -/
def blockTable (clock : Int) (input : RuleInput) (blocks : List Block) : Option Table :=
  (takeMetaBlocks clock input blocks ([], 0)).map (·.1)

theorem takeMetaBlocks_fst (clock : Int) (input : RuleInput) (blocks : List Block) (held : Table × Int) :
    (takeMetaBlocks clock input blocks held).map (·.1) =
      tableAfter clock input false (orderBlocks none false (selectBlocks (some "meta_attributes".toList) blocks)) held.1 := by
  rw [← evaluateInOrder_table clock input false _ held.1 none, takeMetaBlocks, evaluateBlocks, Option.map_map]; rfl

theorem mem_taken {blocks : List Block} {b : Block}
    (h : b ∈ orderBlocks none false (selectBlocks (some "meta_attributes".toList) blocks)) : b ∈ blocks := by
  have h := (List.mergeSort_perm _ _).mem_iff.mp h
  rw [List.mem_reverse] at h
  exact (List.mem_filter.mp h).1

theorem taken_or (clock : Int) (input : RuleInput) {blocks : List Block} {name : List Char}
    (h : ∀ b ∈ blocks, ∀ v, (some name, some v) ∈ b.pairs → strEqCasei v "#default".toList = false)
    {held taken : Table × Int} (ht : takeMetaBlocks clock input blocks held = some taken) :
    ∃ t, blockTable clock input blocks = some t ∧ taken.1.lookup name = (held.1.lookup name).or (t.lookup name) := by
  have h1 := takeMetaBlocks_fst clock input blocks held
  rw [ht, Option.map_some] at h1
  rcases tableAfter_or clock input (name := name) fun b hb => h b (mem_taken hb) with hi | ⟨o, ho⟩
  · rw [hi] at h1; cases h1
  · obtain ⟨t', h2, h3⟩ := ho held.1
    obtain ⟨t, h4, h5⟩ := ho []
    rw [h2] at h1
    refine ⟨t, by rw [blockTable, takeMetaBlocks_fst]; exact h4, ?_⟩
    rw [Option.some.inj h1, h3, h5]; rfl

theorem lookup_xml {name : List Char} : ∀ (xml : Table) (t : Table),
    (∀ v, (name, v) ∈ xml → strEqCasei v "#default".toList = false) →
      (xml.foldl takeXmlAttribute t).lookup name = (t.lookup name).or (xml.lookup name)
  | [], t, _ => by simp
  | (k, v) :: xml, t, h => by
    rw [List.foldl_cons, lookup_xml xml _ fun v hv => h v (by simp [hv]), List.lookup_cons, takeXmlAttribute]
    by_cases hn : name = k
    · subst hn
      simp only [h v (by simp), Bool.false_or, beq_self_eq_true]
      cases ht : t.lookup name <;> simp [ht]
    · simp only [beq_false_of_ne hn]
      split
      · rfl
      · rw [List.lookup_cons, beq_false_of_ne hn]

/-- What the rules of these blocks are evaluated with: the time, and what kind of resource it is. -/
def resourceInput (now : Time) (xml : Table) : RuleInput :=
  { now, standard := xml.lookup "class".toList, provider := xml.lookup "provider".toList, agent := xml.lookup "type".toList }

/-- **Where a meta-attribute comes from**, for a name for which no `#default` is given. -/
theorem design_meta (clock : Int) (now : Time) (xml : Table) (own defaults : List Block) (name : List Char) (table : Table)
    (recheck : Int) (hx : ∀ v, (name, v) ∈ xml → strEqCasei v "#default".toList = false)
    (hb : ∀ b ∈ own ++ defaults, ∀ v, (some name, some v) ∈ b.pairs → strEqCasei v "#default".toList = false)
    (h : metaAttributes clock now xml own defaults = some (table, recheck)) :
    ∃ ownTable defaultTable, blockTable clock (resourceInput now xml) own = some ownTable ∧
      blockTable clock (resourceInput now xml) defaults = some defaultTable ∧
      designMeta ((xml.lookup name).map String.ofList) ((ownTable.lookup name).map String.ofList)
        ((defaultTable.lookup name).map String.ofList) ((table.lookup name).map String.ofList) := by
  simp only [metaAttributes] at h
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h1⟩ := taken_or clock _ (fun b hm => hb b (by simp [hm])) h1
  obtain ⟨d, hd, h2⟩ := taken_or clock _ (fun b hm => hb b (by simp [hm])) h2
  refine ⟨a, d, ha, hd, ?_⟩
  simp only at h1 h2
  rw [designMeta, h2, h1, lookup_xml xml [] hx]
  cases xml.lookup name <;> cases a.lookup name <;> cases d.lookup name <;> rfl

end PcmkVerif.Proofs.Placement
