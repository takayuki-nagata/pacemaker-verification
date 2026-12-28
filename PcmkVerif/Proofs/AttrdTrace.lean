-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.Validate

/-!
# The search tries every kind of event that a trace of the attribute managers allows

The search for a run that explains a trace tries, in each configuration, only the kinds of events
that `Config.worth` and `Config.clients` find worth it by the next observations. `guide_complete`
says that no other kind has an event that the monitor (`validatorWith`) allows. So when the search rejects
a trace, the model has no run within the trace's bounds that the monitor accepts (`search_rejected`).

All observations of a step are on one sequence (`project_shape`). When the monitor allows a step, the
next observation there is one that the first of the step matches, or both may be logged out of
order (`Took`). What the handlers log first decides the kind, and for a client's request the
string of its value decides the value, as no two values have the same string (`labels_inj`).
-/

namespace PcmkVerif.Proofs.Attrd

open PcmkVerif.Model.Validate PcmkVerif.Model.Attrd PcmkVerif.Proofs.Validate

/-! ## What the monitor consumes -/

deriving instance ReflBEq, LawfulBEq for Model.Attrd.Task, ClientOp, Count, MsgKind, Obs

/-- Two configurations that differ at most in the requests they have learned. -/
def SameBut (c c' : Config) : Prop := c'.pos = c.pos ∧ c'.labels = c.labels ∧ c'.cut = c.cut

/-- `SameBut` is transitive. -/
theorem SameBut.trans {a b c : Config} (h : SameBut a b) (h' : SameBut b c) : SameBut a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- Matching two observations only learns a request, and matches those that float with each other. -/
theorem unify_same {c c' : Config} {m : Obs (Option Val)} {o : Obs (Option String)}
    (h : c.unify m o = some c') : SameBut c c' ∧ m.floats = o.floats := by
  unfold Config.unify at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (obtain rfl := Option.some.inj h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩)
    | exact absurd h (by simp)

/-- Matching the observations of a run in any order only learns requests. -/
theorem matchBag_same {c c' : Config} {mine theirs} (h : c.matchBag mine theirs = some c') :
    SameBut c c' := by
  unfold Config.matchBag at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c₁, rest, h, h'⟩ := h
  have : ∀ (ms : List (Obs (Option Val))) (a : Config × List (Obs (Option String))) b,
      ms.foldlM (fun (x : Config × List (Obs (Option String))) m => (do
        let fits o := (x.1.unify m o).isSome
        let i ← (x.2.findIdx? fun o => fits o && !o.vague).or (x.2.findIdx? fits)
        let c ← x.1.unify m (← x.2[i]?)
        pure (c, x.2.eraseIdx i) : Option _)) a = some b → SameBut a.1 b.1 := by
    intro ms
    induction ms with
    | nil => intro a b h; simp at h; subst h; exact ⟨rfl, rfl, rfl⟩
    | cons m ms ih =>
      intro a b h
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, ⟨i, _, o, _, c₂, hu, hx⟩, h⟩ := h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst hx
      exact (unify_same hu).1.trans (ih _ _ h)
  have := this mine (c, theirs) (c₁, rest) h
  split at h'
  · obtain rfl := Option.some.inj h'; exact this
  · simp at h'

/-- What a match of the observations of a step says of the first one: the trace's first one floats if
it does, and else is one that it matches. -/
theorem matchRuns_head : ∀ (fuel : Nat) {c c' : Config} {mine theirs},
    c.matchRuns fuel mine theirs = some c' → SameBut c c' ∧ ∀ m ms, mine = m :: ms →
      ∃ o os, theirs = o :: os ∧ (m.floats = true → o.floats = true) ∧
        (m.floats = false → ∃ c₁ c₂, SameBut c c₁ ∧ c₁.unify m o = some c₂)
  | 0, c, c', mine, theirs, h => by
    unfold Config.matchRuns at h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩
    · simp at h
    · simp_all
  | fuel + 1, c, c', mine, theirs, h => by
    by_cases he : mine = [] ∧ theirs = []
    · obtain ⟨rfl, rfl⟩ := he
      unfold Config.matchRuns at h
      obtain rfl := Option.some.inj h; exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩
    · rw [Config.matchRuns.eq_3 _ _ _ _ (fun a b => he ⟨a, b⟩)] at h
      dsimp only at h
      split at h
      · simp at h
      · rename_i hl
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨c₁, hm₁, h⟩ := h
        have hb := matchBag_same hm₁
        clear hm₁
        refine ⟨?_, ?_⟩
        · split at h
          · obtain rfl := Option.some.inj h; exact hb
          · simp only [Option.bind_eq_some_iff] at h
            obtain ⟨c₂, hu, h⟩ := h
            exact hb.trans ((unify_same hu).1.trans (matchRuns_head fuel h).1)
          · simp at h
        · rintro m ms rfl
          cases hm : m.floats with
          | true =>
            simp only [List.takeWhile_cons, hm, ite_true, List.length_cons] at hl
            obtain ⟨o, os, rfl⟩ : ∃ o os, theirs = o :: os := by
              cases theirs with
              | nil => simp at hl
              | cons o os => exact ⟨o, os, rfl⟩
            refine ⟨o, os, rfl, fun _ => ?_, by simp⟩
            cases ho : o.floats with
            | true => rfl
            | false => simp [ho] at hl
          | false =>
            simp only [List.takeWhile_cons, hm, Bool.false_eq_true, ite_false, List.length_nil] at hl h
            split at h
            · rename_i h₁ _; simp at h₁
            · rename_i m' ms' o os h₁ h₂
              simp only [List.drop_zero] at h₁
              have h₂ : theirs = o :: os := by simpa [← hl] using h₂
              obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
              simp only [Option.bind_eq_some_iff] at h
              obtain ⟨c₂, hu, h⟩ := h
              exact ⟨o, os, h₂, by simp, fun _ => ⟨c₁, c₂, hb, hu⟩⟩
            · simp at h

/-- A list of one number, repeated, has that number once without its repetitions. -/
theorem eraseDups_same {j : Nat} : ∀ {l : List Nat}, l ≠ [] → (∀ x ∈ l, x = j) → l.eraseDups = [j]
  | [], h, _ => absurd rfl h
  | a :: l, _, h => by
    obtain rfl := h a (by simp)
    rw [List.eraseDups_cons]
    have : l.filter (fun b => !b == a) = [] := by
      simp only [List.filter_eq_nil_iff]
      intro b hb; simp [h b (by simp [hb])]
    rw [this]; rfl

/-- What a step may have made of the monitor's configuration when all its observations are on sequence
`j`: it has consumed some there, the first of which `m` matches (if it does not float). -/
def Took (tr : Indexed) (c c' : Config) (j : Nat) (m : Obs (Option Val)) : Prop :=
  c'.labels = c.labels ∧ (∃ k, 0 < k ∧ c'.pos = c.pos.modify j (· + k)) ∧
    ∃ o, c.head tr.rests j = some o ∧ (m.floats = true → o.obs.floats = true) ∧
      (m.floats = false → ∃ c₁ c₂ : Config, c₁.labels = c.labels ∧ c₁.unify m o.obs = some c₂)

/-- Taking the nodes that crash from those cut off changes neither the positions nor the strings. -/
theorem erased_same (items : List (Nat × Obs (Option Val))) (c : Config) :
    (items.foldl (init := c) fun c (_, o) => match o with
      | .crash n | .daemonCrash n => { c with cut := c.cut.erase n }
      | _ => c).pos = c.pos ∧
    (items.foldl (init := c) fun c (_, o) => match o with
      | .crash n | .daemonCrash n => { c with cut := c.cut.erase n }
      | _ => c).labels = c.labels := by
  induction items generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons x items ih =>
    simp only [List.foldl_cons]
    refine ⟨(ih _).1.trans ?_, (ih _).2.trans ?_⟩ <;> split <;> rfl

/-- A step without observations leaves the monitor as it was. -/
theorem consume_nil {tr : Indexed} {c c' : Config} (h : c.consume tr [] = some c') : c' = c := by
  have : c.consume tr [] = some c := rfl
  exact (Option.some.inj (this.symm.trans h)).symm

/-- What `Config.consume` makes of a step whose observations are all on sequence `j`. -/
theorem consume_took {tr : Indexed} {c c' : Config} {j : Nat} {m} {ms : List (Obs (Option Val))}
    (h : c.consume tr ((m :: ms).map (j, ·)) = some c') : Took tr c c' j m := by
  unfold Config.consume at h
  have hd : (((m :: ms).map ((j, ·) : _ → Nat × Obs (Option Val))).map (·.1)).eraseDups = [j] :=
    eraseDups_same (by simp) (by simp)
  have hf : ((((m :: ms).map ((j, ·) : _ → Nat × Obs (Option Val))).filter (·.1 == j)).map (·.2))
      = m :: ms := by
    simp [List.filter_map, Function.comp_def]
  split at h
  · simp at h
  · obtain ⟨hp, hl⟩ := erased_same ((m :: ms).map (j, ·)) c
    generalize List.foldl _ c _ = c₀ at h hp hl
    rw [hd] at h
    simp only [Option.bind_eq_bind, List.foldlM_cons, List.foldlM_nil, hf, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c₁, ts⟩, ⟨x, h, hx⟩, h'⟩ := h
    split at h
    · simp at h
    · rename_i hn
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨c₂, hw, h⟩ := h
      simp only [Option.pure_def, Option.some.injEq] at h hx
      subst h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      split at h'
      · obtain rfl := Option.some.inj h'
        unfold Config.matchWindow at hw
        obtain ⟨hs, hh⟩ := matchRuns_head _ hw
        obtain ⟨o, os, ho, h₁, h₂⟩ := hh m ms rfl
        refine ⟨hs.2.1.trans hl, ⟨(m :: ms).length, by simp, ?_⟩, ?_⟩
        · simp only [hs.1, hp]
        · have hr : c₀.rest tr.rests j = c.rest tr.rests j := by simp [Positions.rest, hp]
          rw [hr] at ho
          cases hc : c.rest tr.rests j with
          | nil => simp [hc] at ho
          | cons t rest =>
            simp only [hc, List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at ho
            refine ⟨t, by simp [Positions.head, hc], by simpa [ho.1] using h₁, fun hm => ?_⟩
            obtain ⟨a, b, hs', hu⟩ := h₂ hm
            exact ⟨a, b, hs'.2.1.trans hl, by rw [ho.1]; exact hu⟩
      · simp at h'

/-- Hiding the state of an election in a run leaves it a run of observations that float. -/
theorem hide_floats {V : Type} {run : List (Obs V)} (h : ∀ m ∈ run, m.floats = true) :
    ∀ m ∈ hideElection run, m.floats = true := by
  unfold hideElection
  split
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have := h x hx
    split
    · rfl
    · exact this
  · exact h

/-- Of a run that was cut off, the trace shows as many observations as it has, all of the run. -/
theorem cutRun_shown {c : Config} {run : List (Obs (Option Val))} {theirs shown}
    (h : c.cutRun run theirs = some shown) (hf : ∀ m ∈ run, m.floats = true) :
    shown.length = theirs.length ∧ ∀ m ∈ shown, m.floats = true := by
  unfold Config.cutRun at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨rest, shown', h, rfl⟩ := h
  have hf := hide_floats hf
  generalize hideElection run = run at h hf
  have key : ∀ (ts : List (Obs (Option String))) (a b : List (Obs (Option Val) × Nat) × List (Obs (Option Val))),
      ts.foldlM (fun (x : List (Obs (Option Val) × Nat) × List (Obs (Option Val))) o =>
        (x.1.find? fun y => (c.unify y.1 o).isSome && y.1.mayFollow (run.take y.2) x.2).bind
          fun y => some (x.1.erase y, x.2 ++ [y.1])) a = some b →
      (∀ y ∈ a.1, y.1.floats = true) → (∀ m ∈ a.2, m.floats = true) →
      b.2.length = a.2.length + ts.length ∧ ∀ m ∈ b.2, m.floats = true := by
    intro ts
    induction ts with
    | nil => intro a b h _ h₂; simp at h; subst h; exact ⟨rfl, h₂⟩
    | cons o ts ih =>
      intro a b h h₁ h₂
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, ⟨y, hy, hx⟩, h⟩ := h
      obtain rfl := Option.some.inj hx
      have hm := List.mem_of_find?_eq_some hy
      obtain ⟨g₁, g₂⟩ := ih _ _ h (fun z hz => h₁ z (List.mem_of_mem_erase hz))
        (fun m hm' => by
          rcases List.mem_append.mp hm' with hm' | hm'
          · exact h₂ m hm'
          · simp only [List.mem_singleton] at hm'; subst hm'; exact h₁ y hm)
      exact ⟨by simp only [g₁, List.length_append, List.length_cons, List.length_nil]; omega, g₂⟩
  obtain ⟨g₁, g₂⟩ := key theirs (run.zipIdx, []) (rest, shown') h
    (fun y hy => hf _ (List.fst_mem_of_mem_zipIdx hy)) (by simp)
  exact ⟨by simpa using g₁, g₂⟩

/-- The first observation that the trace shows of a step that was cut off is the step's first, or
floats as that does. -/
theorem cutItems_head {c : Config} {m : Obs (Option Val)} {ms theirs shown}
    (h : c.cutItems (m :: ms) theirs = some shown) (ht : theirs ≠ []) :
    ∃ m' ms', shown = m' :: ms' ∧ (m' = m ∨ (m.floats = true ∧ m'.floats = true)) := by
  unfold Config.cutItems at h
  obtain ⟨k, hk⟩ : ∃ k, theirs.length = k + 1 :=
    ⟨theirs.length - 1, by have := List.length_pos_iff.mpr ht; omega⟩
  dsimp only at h
  split at h
  · rw [hk, List.take_succ_cons] at h
    exact ⟨m, _, (Option.some.inj h).symm, .inl rfl⟩
  · generalize hs : theirs.length - _ = start at h
    obtain ⟨run, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g₁, g₂⟩ := cutRun_shown hr (fun x hx => List.all_eq_true.mp List.all_takeWhile x hx)
    cases start with
    | succ n => exact ⟨m, List.take n ms ++ run, rfl, .inl rfl⟩
    | zero =>
      cases run with
      | nil => simp [hk] at g₁
      | cons m' ms' =>
        refine ⟨m', ms', rfl, ?_⟩
        cases hm : m.floats with
        | true => exact .inr ⟨rfl, g₂ m' (by simp)⟩
        | false =>
          exfalso
          have : ((List.take theirs.length (m :: ms)).reverse.takeWhile (·.floats)).length ≤ k := by
            rw [hk, List.take_succ_cons, List.reverse_cons, List.takeWhile_append]
            have hl : (List.take k ms).reverse.length ≤ k := by simp; omega
            have := (List.takeWhile_sublist (·.floats) (l := (List.take k ms).reverse)).length_le
            split
            · simp [hm]; omega
            · omega
          omega

/-- What `Config.consumeCut` makes of a step whose observations are all on sequence `j`. -/
theorem consumeCut_took {tr : Indexed} {c c' : Config} {j : Nat} {m} {ms : List (Obs (Option Val))}
    (h : c.consumeCut tr ((m :: ms).map (j, ·)) = some c') : j < tr.nodes ∧ Took tr c c' j m := by
  unfold Config.consumeCut at h
  have hd : (((m :: ms).map ((j, ·) : _ → Nat × Obs (Option Val))).map (·.1)).eraseDups = [j] :=
    eraseDups_same (by simp) (by simp)
  rw [hd] at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hj
    refine ⟨by omega, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨crash, _, h⟩ := h
    split at h
    · simp at h
    · obtain ⟨k, hk, h⟩ := List.exists_of_findSome?_eq_some h
      simp only [List.mem_filter, decide_eq_true_eq] at hk
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨last, hl, h⟩ := h
      split at h
      · simp at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨shown, hs, c₂, hc, rfl⟩ := h
        have hms : ((m :: ms).map ((j, ·) : _ → Nat × Obs (Option Val))).map (·.2) = m :: ms := by
          simp [Function.comp_def]
        rw [hms] at hs
        obtain ⟨m', ms', rfl, hm⟩ := cutItems_head hs (by
          intro he
          have := congrArg List.length he
          have hlt := (List.getElem?_eq_some_iff.mp hl).1
          simp only [List.length_map, List.length_take, List.length_nil] at this
          omega)
        obtain ⟨t₁, ⟨n, t₂, t₃⟩, o, t₄, t₅, t₆⟩ := consume_took hc
        refine ⟨t₁, ⟨n, t₂, t₃⟩, o, t₄, ?_, ?_⟩
        · rcases hm with rfl | ⟨_, hm⟩
          · exact t₅
          · exact fun _ => t₅ hm
        · rcases hm with rfl | ⟨hm, _⟩
          · exact t₆
          · simp [hm]

/-! ## What the timers' handlers log first -/

/-- What a step logs is what its handler does, whether or not its behaviour is defined. -/
theorem run_notes (s : State) (n : NodeId) (h : M Unit) (choice : Bool) :
    (s.run n h choice).2.2 = (h.run { self := n, node := s.node n, choice }).2.out.notes := by
  unfold State.run
  dsimp only
  cases h' : (runOn n (s.node n) h choice).2.ub <;> rfl

/-- A confirmation that times out is logged first, if it was expected. -/
theorem timeout_notes (s : State) (n c : Nat) (h : ∃ e ∈ (s.node n).expected, e.callid = c) :
    ∃ r l, (s.run n (confirmationTimeout c)).2.2 = [.timedOut r, .gaveUp l] := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (show ((s.node n).expected.find? (·.callid = c)).isSome by simpa using h)
  rw [run_notes]
  simp [confirmationTimeout, answerClient, closeClient, note, ha, bind, StateT.bind, StateT.run, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]

/-- A client that closes its connection is all that its step logs. -/
theorem giveUp_notes (s : State) (n r : Nat) : ∃ l, (s.run n (clientGone r)).2.2 = [.gaveUp l] :=
  ⟨_, run_notes ..⟩

/-- The end of an election's time is logged first. -/
theorem electionTimeout_notes (s : State) (n : Nat) :
    ∃ l, (s.run n electionTimeout).2.2 = .electionTimedOut :: l :=
  ⟨_, run_notes ..⟩

/-- A node that connects first sends its protocol version to itself. -/
theorem connect_notes (s : State) (n : Nat) : ∃ l, (s.run n connect).2.2 = .protocolTo (some n) :: l :=
  ⟨_, run_notes ..⟩

/-- A node that starts first sends its protocol version to all. -/
theorem start_notes (s : State) (n : Nat) : ∃ l, (s.run n start).2.2 = .protocolTo none :: l :=
  ⟨_, run_notes ..⟩

/-- What a vote adds to the log. -/
theorem electionVote_notes (c : Ctx) (h : c.out.ub = false) :
    (electionVote.run c).2.out.notes =
      c.out.notes ++ [.sent none .vote none, .voteStarted (c.node.round + 1)] := by
  simp [electionVote, send, note, h, Msg.kind, bind, StateT.bind, StateT.run, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]

/-- The end of a write delay that starts an election logs that first. -/
theorem dampen_notes (s : State) (n a : Nat) (h : a ∈ (s.node n).electingTimers) :
    ∃ l, (s.run n (dampenExpired a)).2.2 = .electionStarted :: l := by
  unfold Node.electingTimers at h
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at hh
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hh
    rw [run_notes]
    let c : Ctx := { self := n, node := { s.node n with timers := (s.node n).timers.erase a } }
    have hr : (dampenExpired a).run { self := n, node := s.node n } =
        writeOrElectAttribute.run c := rfl
    have hw : writeOrElectAttribute.run c = startElectionIfNeeded.run c := by
      simp [writeOrElectAttribute, electionWon, c, h₃, bind, StateT.bind, StateT.run, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.pure]
    have hs : startElectionIfNeeded.run c =
        electionVote.run { c with out.notes := [.electionStarted] } := by
      simp [startElectionIfNeeded, note, c, h₁, h₂, bind, StateT.bind, StateT.run, get, getThe,
        MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
    rw [hr, hw, hs, electionVote_notes _ rfl]
    exact ⟨_, rfl⟩
  · simp at h

/-! ## The kinds of events -/

/-- Membership in a list that is empty under a condition. -/
theorem mem_ite_nil {X : Type} {p : Prop} [Decidable p] {l : List X} {x : X} :
    (x ∈ if p then [] else l) ↔ ¬p ∧ x ∈ l := by
  split <;> simp [*]

/-- The kinds of events are those of the client requests and the others. -/
theorem mem_kindsWith (cs : List Kind) (b : Bounds) (s : State) (k : Kind) :
    k ∈ kindsWith cs b s ↔ k ∈ cs ∨ k ∈ kindsWith [] b s := by
  simp only [kindsWith, List.mem_append, List.not_mem_nil, or_false]
  generalize (k ∈ cs) = p
  constructor <;> intro h <;> simp only [or_assoc] at h ⊢ <;>
    simp only [or_left_comm (a := p)] at h ⊢ <;> exact h

/-- A step that the monitor allows either makes no observation, and changes nothing in the monitor, or
makes some on one sequence, and the monitor has consumed some there (`Took`). -/
theorem step_took {b : Bounds} {tr : Indexed} {c c' : Config} {s t : State} {e : Event}
    (h : (validatorWith b tr).step c s e t = some c') :
    (project tr.nodes s e = [] → c' = c) ∧ ∀ j m ms, project tr.nodes s e = (j, m) :: ms →
      (∀ x ∈ ms, x.1 = j) → Took tr c c' j m := by
  simp only [validatorWith] at h
  constructor
  · intro hp
    rw [hp] at h
    have : c.consume tr [] = some c := rfl
    rw [this] at h
    exact (Option.some.inj h).symm
  · intro j m ms hp hj
    have he : project tr.nodes s e = (m :: ms.map (·.2)).map (j, ·) := by
      rw [hp]
      simp only [List.map_cons, List.map_map, List.cons.injEq, true_and]
      conv => lhs; rw [← List.map_id ms]
      exact List.map_congr_left fun x hx => by simp [← hj x hx]
    rw [he] at h
    cases hc : c.consume tr ((m :: ms.map (·.2)).map (j, ·)) with
    | some c'' =>
      rw [hc] at h
      obtain rfl := Option.some.inj h
      exact consume_took hc
    | none =>
      rw [hc] at h
      exact (consumeCut_took h).2

/-- The notes of node `n`'s step, as observations. -/
theorem notes_on (n : NodeId) (l : List Note) :
    ∀ x ∈ l.filterMap (fun x => x.obs.map ((n, ·) : _ → Nat × Obs (Option Val))), x.1 = n := by
  intro x hx
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hx
  obtain ⟨o, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  rfl

/-- The first observation, when it does not float: what the trace shows next there. -/
theorem Took.head {tr : Indexed} {c c' : Config} {j : Nat} {m} (h : Took tr c c' j m)
    (hf : m.floats = false) : ∃ o, c.head tr.rests j = some o ∧
      ∃ c₁ c₂ : Config, c₁.labels = c.labels ∧ c₁.unify m o.obs = some c₂ := by
  obtain ⟨_, _, o, h₁, _, h₂⟩ := h
  exact ⟨o, h₁, h₂ hf⟩

/-! ## The values of a trace -/

/-- A list without its repetitions has none. -/
theorem nodup_eraseDups {X : Type} [BEq X] [LawfulBEq X] : ∀ (n : Nat) (l : List X), l.length ≤ n →
    l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_eraseDups n _ ?_⟩
    · have := List.mem_eraseDups.mp hm
      simp at this
    · have := List.length_filter_le (fun b => !(b == a)) l
      simp only [List.length_cons] at h
      omega

/-- No two values of a trace have the same string. -/
theorem labels_inj (tr : Trace) {x y : Val} {z : String} (hx : (x, z) ∈ tr.labels)
    (hy : (y, z) ∈ tr.labels) : x = y := by
  unfold Trace.labels at hx hy
  dsimp only at hx hy
  generalize hl : List.filter (· != tr.protocol.toLower) (List.eraseDups _) = strings at hx hy
  have hn : strings.Nodup := hl ▸ (nodup_eraseDups _ _ (Nat.le_refl _)).filter _
  have hp : tr.protocol.toLower ∉ strings := by rw [← hl]; simp
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?] at hx hy
  rcases hx with ⟨rfl, rfl⟩ | ⟨v, i, hi, rfl, rfl⟩ <;> rcases hy with ⟨rfl, hz⟩ | ⟨w, j, hj, rfl, hw⟩
  · rfl
  · subst hw; exact absurd (List.mem_of_getElem? hj) hp
  · subst hz; exact absurd (List.mem_of_getElem? hi) hp
  · subst hw
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hn).mp (hi.trans hj.symm)
    rw [this]

/-- The value of the trace that a value of the model matches is one that only this value matches. -/
theorem label_of_val {tr : Trace} {c : Config} (hl : c.labels = tr.labels) {x : Val} {y : String}
    (h : c.val (some x) (some y) = true) :
    (x, y.toLower) ∈ tr.labels ∧ (c.labels.find? (·.2 == y.toLower)).map (·.1) = some x := by
  simp only [Config.val, beq_iff_eq, hl] at h ⊢
  have hm : (x, y.toLower) ∈ tr.labels := by
    obtain ⟨l₁, l₂, h, _⟩ := List.lookup_eq_some_iff.mp h
    simp [h]
  refine ⟨hm, ?_⟩
  cases hf : tr.labels.find? (·.2 == y.toLower) with
  | none => have := List.find?_eq_none.mp hf _ hm; simp at this
  | some z =>
    have h₁ := List.mem_of_find?_eq_some hf
    have h₂ := List.find?_some hf
    simp only [beq_iff_eq] at h₂
    obtain ⟨z, w⟩ := z
    simp only at h₂; subst h₂
    simp [labels_inj tr h₁ hm]

/-- The step of a kind other than a client's request is one that the search tries. -/
theorem worth_of_step {b : Bounds} {tr : Indexed} {c c' : Config} {s t : State} {e : Event} {k : Kind}
    (hk : k ∈ kindsWith [] b s) (hg : (e, t) ∈ gen b s k)
    {t'} (h : (validatorWith b tr).step c s e t' = some c') : c.worth tr k = true := by
  have h := (step_took h).2
  cases k with
  | deliver | order | boot | exit | update | updateBoth | updateDelay => rfl
  | timeout n cid =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    have he : ∃ e ∈ (s.node n).expected, e.callid = cid := by
      simp only [kindsWith, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, mem_ite_nil,
        List.mem_filterMap, reduceCtorEq, List.not_mem_nil, and_false, exists_false, or_false, false_or,
        Kind.timeout.injEq] at hk
      rcases hk with ⟨_, _, e, he, rfl, rfl⟩ | ⟨_, _, _, _, hk⟩
      · exact ⟨e, he, rfl⟩
      · split at hk <;> simp at hk
    obtain ⟨r, l, hn⟩ := timeout_notes s n cid he
    have := (h n (.timedOut r) [(n, .gaveUp l)] (by simp [project, hn, Note.obs]) (by simp)).head rfl
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := this
    simp only [Config.worth, ho, Option.any_some]
    cases hx : o.obs <;> simp [hx, Config.unify] at hu ⊢
  | giveUp n r =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨l, hn⟩ := giveUp_notes { s with budget := { s.budget with giveUps := s.budget.giveUps - 1 } } n r
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := (h n (.gaveUp l) [] (by simp [project, hn, Note.obs]) (by simp)).head rfl
    simp only [Config.worth, ho, Option.any_some]
    cases hx : o.obs <;> simp [hx, Config.unify] at hu ⊢
  | electionTimeout n =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨l, hn⟩ := electionTimeout_notes s n
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := (h n .electionTimedOut _ (by simp only [project, hn]; rfl)
      (notes_on n l)).head rfl
    simp only [Config.worth, ho, Option.any_some]
    cases hx : o.obs <;> simp [hx, Config.unify] at hu ⊢
  | dampen n a =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    have he : a ∈ (s.node n).electingTimers := by
      simp only [kindsWith, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, mem_ite_nil,
        List.mem_filterMap, reduceCtorEq, List.not_mem_nil, and_false, exists_false, or_false, false_or,
        Kind.dampen.injEq] at hk
      rcases hk with ⟨_, _, _, he, rfl, rfl⟩ | ⟨_, _, _, _, hk⟩
      · exact he
      · split at hk <;> simp at hk
    obtain ⟨l, hn⟩ := dampen_notes s n a he
    obtain ⟨_, _, o, ho, hf, _⟩ := h n .electionStarted _ (by simp only [project, hn]; rfl) (notes_on n l)
    simp only [Config.worth, ho, Option.any_some]
    exact hf rfl
  | connect n =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨l, hn⟩ := connect_notes (s.setNode n { s.node n with status := .connected }) n
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := (h n (.protocolTo (some n)) _ (by simp only [project, hn]; rfl)
      (notes_on n l)).head rfl
    simp only [Config.worth, ho, Option.any_some]
    cases hx : o.obs <;> simp [hx, Config.unify] at hu ⊢
    simp [hu.1]
  | start n =>
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨l, hn⟩ := start_notes (s.setNode n { s.node n with status := .running }) n
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := (h n (.protocolTo none) _ (by simp only [project, hn]; rfl)
      (notes_on n l)).head rfl
    simp only [Config.worth, ho, Option.any_some]
    cases hx : o.obs <;> simp [hx, Config.unify] at hu ⊢
    simp [hu.1]
  | crash n | daemonCrash n | hang n | resume n | partition part g | merge a b' =>
    simp only [gen, List.mem_singleton, List.mem_map, Prod.mk.injEq] at hg
    first
    | obtain ⟨rfl, _⟩ := hg
    | obtain ⟨_, _, rfl, _⟩ := hg
    have h := h tr.nodes _ [] rfl (by simp)
    obtain ⟨o, ho, c₁, c₂, _, hu⟩ := h.head rfl
    simp only [Config.worth, ho, Option.any_some]
    cases hx : o.obs <;> simp [hx, Config.unify] at hu ⊢
    try simp [hu.1]

/-- What `Config.client` makes of a value of the trace is the value of the model that it matches. -/
theorem client_value {tr : Trace} {c : Config} (hl : c.labels = tr.labels) {v : Option Val}
    {v' : Option String} (h : c.val v v' = true) : (v' = none ∧ v = none) ∨ ∃ y x, v' = some y ∧
      v = some x ∧ (c.labels.find? (·.2 == y.toLower)).map (some ·.1) = some (some x) := by
  cases v <;> cases v' <;> simp only [Config.val, Bool.false_eq_true] at h
  · exact .inl ⟨rfl, rfl⟩
  · rename_i x y
    have := (label_of_val hl (x := x) (y := y) h).2
    simp only [Option.map_eq_some_iff] at this
    obtain ⟨a, ha, rfl⟩ := this
    exact .inr ⟨y, a.1, rfl, rfl, by rw [ha]; rfl⟩

/-- What the observation of a client's request matches. -/
theorem unify_client {c c' : Config} {i a h v w d wr} {o : Obs (Option String)}
    (hu : c.unify (.client i a h v w d wr) o = some c') :
    ∃ r v', o = .client r a h v' w d wr ∧ c.val v v' = true := by
  cases o <;> simp only [Config.unify, reduceCtorEq] at hu
  split at hu
  · rename_i h₁
    split at hu
    · rename_i h₂
      simp only [Bool.and_eq_true, beq_iff_eq] at h₁
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩ := h₁
      exact ⟨_, _, rfl, h₂⟩
    · simp at hu
  · simp at hu

/-- Whether two values match depends only on the strings. -/
theorem val_labels {c c' : Config} (h : c.labels = c'.labels) (v v') : c.val v v' = c'.val v v' := by
  unfold Config.val; split <;> simp [h]

/-- The request of a client that the monitor allows is one that the search tries. -/
theorem client_of_step {b : Bounds} {tr : Trace} (hb : b.nodes = tr.nodes) {c c' : Config}
    (hl : c.labels = tr.labels) {s t : State} {e : Event} {k : Kind} (hk : k ∈ clientKinds b s)
    (hg : (e, t) ∈ gen b s k) {t'} (h : (validatorWith b tr.index).step c s e t' = some c') :
    k ∈ c.clients b tr.index s := by
  have h := (step_took h).2
  have key {n : Nat} (hn : n < tr.nodes) {k : Kind} (hc : c.client b tr.index s n = some k) :
      k ∈ (List.range tr.index.nodes).filterMap (c.client b tr.index s) :=
    List.mem_filterMap.mpr ⟨n, List.mem_range.mpr hn, hc⟩
  simp only [clientKinds, List.mem_append, mem_ite_nil, List.mem_flatMap, List.mem_filter, nodeIds,
    List.mem_range, List.mem_map] at hk
  rcases hk with (⟨hB, n, ⟨hn, hr⟩, a, ha, h', hh, v, hv, w, _, rfl⟩ |
    ⟨hB, n, ⟨hn, hr⟩, a, ha, h', hh, v, hv, d, hd, w, _, rfl⟩) |
    ⟨hB, n, ⟨hn, hr⟩, a, ha, h', hh, d, hd, w, _, rfl⟩ <;>
  · simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, _⟩ := hg
    obtain ⟨o, ho, c₁, c₂, hl₁, hu⟩ := (h n _ _ rfl (notes_on n _)).head rfl
    obtain ⟨r, v', hx, hval⟩ := unify_client hu
    rw [val_labels hl₁] at hval
    have hv' := client_value hl hval
    have ha₁ : (a + 1 == 0) = false := by simp
    have ha₂ : ¬a + 1 > b.attrs := Nat.not_lt.mpr ha
    have hh₁ : ¬h' ≥ b.nodes := Nat.not_le.mpr hh
    simp only [Config.clients, List.mem_append, List.mem_filter]
    first
    | refine .inl (.inl ⟨key (hb ▸ hn) ?_, trivial⟩)
    | refine .inl (.inr ⟨key (hb ▸ hn) ?_, trivial⟩)
    | refine .inr ⟨key (hb ▸ hn) ?_, trivial⟩
    simp only [Config.client, ho, hx, hr, hB, ha₁, ha₂, hh₁, beq_iff_eq, Option.bind_eq_bind,
      Option.bind_some, Bool.not_true, Bool.false_or, decide_false, Bool.or_false,
      Bool.false_eq_true, ite_false]
    try
      rcases hv' with ⟨rfl, rfl⟩ | ⟨y, x, rfl, rfl, hv'⟩
      · rfl
      · simp only [hv']; rfl

/-- The strings of the values, which a search does not change. -/
def Labelled (tr : Trace) (_ : State) (c : Config) : Prop := c.labels = tr.labels

/-- The guide of the attribute managers' validator names every kind of event that the monitor allows,
in every configuration with the trace's strings (`Labelled`), within any bounds with the trace's
nodes. -/
theorem guide_complete {b : Bounds} {tr : Trace} (hb : b.nodes = tr.nodes) :
    GuideComplete (validatorWith b tr.index) (Labelled tr) := by
  intro s c k e t c' hl hk hg hc
  simp only [validatorWith, List.mem_map, Prod.exists] at hk hg
  obtain ⟨e, t, hg, he⟩ := hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  simp only [validatorWith, List.mem_filter]
  rw [kinds, mem_kindsWith] at hk
  rw [mem_kindsWith]
  rcases hk with hk | hk
  · refine ⟨.inl (client_of_step hb hl hk hg hc), ?_⟩
    simp only [clientKinds, List.mem_append, mem_ite_nil, List.mem_flatMap, List.mem_map] at hk
    rcases hk with (⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rfl
  · exact ⟨.inr hk, worth_of_step hk hg hc⟩

/-- All observations of a step are on one sequence. -/
theorem project_shape (d : Nat) (s : State) (e : Event) :
    ∃ j, ∀ x ∈ project d s e, x.1 = j := by
  have hd (n : Nat) (l : List Note) (x) : x ∈ l.filterMap (fun x => x.obs.map ((n, ·) : _ → Nat × Obs (Option Val))) →
      x.1 = n := notes_on n l x
  unfold project
  dsimp only
  split
  · rename_i n src m _ _
    refine ⟨n, fun x hx => ?_⟩
    have hp : ∀ x ∈ (m.task.map fun t => ((n, .processed t src) : Nat × Obs (Option Val))).toList, x.1 = n := by
      intro x hx; cases ht : m.task <;> simp [ht] at hx; simp [hx]
    have hl : ∀ y, y ∈ (e.notes.filterMap fun x => x.obs.map ((n, ·) : _ → Nat × Obs (Option Val))).getLast? → y.1 = n :=
      fun y hy => hd n _ y (List.mem_of_getLast? hy)
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · split at hx
      · split at hx
        · simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact hd n _ x (List.dropLast_subset _ hx)
          · exact hp x hx
          · exact hl x (Option.mem_toList.mp hx)
        · exact (List.mem_append.mp hx).elim (hd n _ x) (hp x)
      · exact (List.mem_append.mp hx).elim (hd n _ x) (hp x)
  all_goals first
    | (refine ⟨_, fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]) (hd _ _ x)⟩; done)
    | exact ⟨_, hd _ _⟩
    | exact ⟨d, by simp⟩

/-- A step makes no observation, or some on one sequence. -/
theorem step_cases {b : Bounds} {tr : Indexed} {c c' : Config} {s t : State} {e : Event}
    (h : (validatorWith b tr).step c s e t = some c') :
    (project tr.nodes s e = [] ∧ c' = c) ∨
      ∃ j m ms, project tr.nodes s e = (j, m) :: ms ∧ Took tr c c' j m := by
  cases hp : project tr.nodes s e with
  | nil => exact .inl ⟨rfl, (step_took h).1 hp⟩
  | cons x ms =>
    obtain ⟨j, hj⟩ := project_shape tr.nodes s e
    rw [hp] at hj
    obtain rfl := hj x (by simp)
    exact .inr ⟨x.1, x.2, ms, rfl, (step_took h).2 _ _ ms hp fun y hy => hj y (by simp [hy])⟩

/-- The element of a list of at most one. -/
theorem mem_ite_single {X : Type} {p : Prop} [Decidable p] {x y : X} (h : x ∈ if p then [y] else []) :
    x = y := by
  split at h
  · exact List.mem_singleton.mp h
  · simp at h

/-- A skip consumes one observation, and leaves the strings. -/
theorem skip_cases {b : Bounds} {tr : Indexed} {c c' : Config} {s : State}
    (h : c' ∈ (validatorWith b tr).skip c s) :
    c'.labels = c.labels ∧ ∃ j, c'.pos = c.pos.modify j (· + 1) := by
  simp only [validatorWith, List.mem_append] at h
  rcases h with h | h
  · unfold Config.queries at h
    obtain ⟨n, _, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · simp at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨o, _, h⟩ := h
      split at h
      · split at h
        · obtain rfl := Option.some.inj h
          exact ⟨rfl, n, rfl⟩
        · simp at h
      · simp at h
  · unfold Config.idleFaults at h
    split at h
    · have := mem_ite_single h
      exact ⟨by rw [this], _, by rw [this]⟩
    · simp at h

/-- The strings stay those of the trace. -/
theorem labelled_kept (b : Bounds) (tr : Trace) :
    Kept (validatorWith b tr.index) (Labelled tr) where
  step hl _ h := by
    rcases step_cases h with ⟨_, rfl⟩ | ⟨_, _, _, _, h, _⟩
    · exact hl
    · exact h.trans hl
  skip hl h := (skip_cases h).1.trans hl

/-- When the search for a run that explains a trace of the attribute managers rejects, the model has
none from every node down, within the trace's bounds, that the monitor accepts.
`tests/lean/TraceCheck.lean` has traces that the search rejects. -/
theorem search_rejected (tr : Trace) {max : Nat} {f : State × Config} {n : Nat}
    (h : search (validator tr) tr.start.1 tr.start.2 max = .rejected f n) :
    ¬Accepted (validator tr) tr.start.1 tr.start.2 :=
  Validate.search_rejected (validator tr) (guide_complete rfl) (labelled_kept _ _) rfl h

end PcmkVerif.Proofs.Attrd
