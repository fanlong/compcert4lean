import CompCert4Lean.Allocator.Complete.D1Call
import CompCert4Lean.Allocator.Complete.OArity
import CompCert4Lean.Allocator.Complete.D1Temps

/-!
# D1 for loads, stores, conditions and jump tables

The window of such an instruction `J` is a chain of reloads of spilled operands into fresh
temporaries, the rewritten core `J'`, and for a load of a spilled destination a spill of the fresh
result temporary (`load_shape`, `store_shape`, `cond_shape`, `jumptable_shape`). Every variable the
window creates is a variable of `J'`.

A competitor of a member local to the window (`lsc_cover`) is an unfixed visible equation
temporary (at most three), a variable of `J'`, or `AX` (reloads of incoming parameters clobber it):
register-fixed neighbours are never reload or spill operands (spilled variables are unfixed, fresh
ones too), and a register-fixed variable live after the window is a definition of `J`
(`fixed_live_core`). `J'` has at most four variables (`OArity.o_arity`), so the cover has at most
eight elements, below the nine registers of the smallest class.
-/

set_option autoImplicit false

namespace CompCert4Lean.Allocator.Complete.D1Lsc

open CompCert4Lean.Allocator.Complete D1Kinds D1Simple SegShapes LocalCompetitors InterferenceFootprint
open InterferenceSound LivenessSound XTLFixed SpillLiveness
open Common.AST Backend Backend.Locations X86.Machregs

/-! ## Counting -/

theorem trim_length : ∀ (n a : Nat) (E : List Equation), (trimEquations n a E).length ≤ n
  | 0, _, _ => by simp [trimEquations]
  | _ + 1, _, [] => by simp [trimEquations]
  | n + 1, a, e :: E => by
      simp only [trimEquations]
      split
      · simpa using trim_length n a E
      · simp

theorem temps_vis_length (age : Nat) (J : XInstruction) (E : List Equation) :
    (SpillExpansion.temps (SpillExpansion.vis age J E)).length ≤ 3 := by
  unfold SpillExpansion.temps SpillExpansion.vis
  rw [List.length_map]
  split
  · simp
  · exact trim_length 3 age E

theorem mid_unique {α : Type} {a c R A : List α} {x : α} (h : a ++ x :: c = R ++ x :: A)
    (hR : x ∉ R) (hA : x ∉ A) : c = A := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · cases a' with
    | nil => simp only [List.nil_append, List.cons.injEq] at h2; exact h2.2
    | cons y a'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact absurd (List.mem_append_right _ List.mem_cons_self) hR
  · cases c' with
    | nil => simp only [List.nil_append, List.cons.injEq] at h2; exact h2.2.symm
    | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h3⟩ := h2
        exact absurd (by rw [h3]; exact List.mem_append_right _ List.mem_cons_self) hA

/-! ## The cover -/

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

theorem reload_clob {v t : Nat} : (∀ m ∈ liveClobbers cfg F (.reload v t), m = .AX) ∧
    operandClobbers F (.reload v t) = [] := by
  refine ⟨fun m hm => ?_, rfl⟩
  simp only [liveClobbers] at hm
  split at hm <;> simp_all [temp_for_parent_frame]

theorem spill_clob {v t : Nat} : (∀ m ∈ liveClobbers cfg F (.spill v t), m = .AX) ∧
    operandClobbers F (.spill v t) = [] := by
  refine ⟨fun m hm => ?_, rfl⟩
  simp only [liveClobbers] at hm
  split at hm <;> simp_all [temp_for_parent_frame]

theorem move_clob {v t : Nat} : (∀ m ∈ liveClobbers cfg F (.move v t), m = .AX) ∧
    operandClobbers F (.move v t) = [] := by
  refine ⟨fun m hm => ?_, rfl⟩
  simp only [liveClobbers] at hm
  split at hm <;> simp_all [temp_for_parent_frame]

/-- **The cover for windows `P ++ J' :: A`**: `P` non-core instructions clobbering at most `AX`,
`J'` the core, `A` spills of temporaries `J'` spares. Register-fixed variables of the window,
created variables and unspilled definitions of `J` lie in `X`. -/
theorem cover_gen
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u)
    (hJ : ∀ ss ds it ft, J ≠ .parmove ss ds it ft) (hcore : FixedRanges.CoreI J = true)
    {P A : List XInstruction} {X : List Nat} {J' : XInstruction}
    (hcore' : FixedRanges.CoreI J' = true) (hseg : seg = P ++ J' :: A)
    (hP : ∀ k ∈ P, FixedRanges.CoreI k = false ∧ (∀ m ∈ liveClobbers cfg F k, m = .AX) ∧
      operandClobbers F k = [])
    (hA : ∀ k ∈ A, ∃ t d, k = .spill t d ∧ t ∈ spared J')
    (hfix : ∀ k ∈ seg, ∀ x ∈ instrVars k, ∀ r, (variableInfo F x).fixed = some (.R r) → x ∈ X)
    (hfresh : ∀ x, s.variables.size ≤ x → x < s'.variables.size → x ∈ X)
    (hend : ∀ x ∈ BudgetAnnotation.xtlDefs J, spilled.contains x = false → x ∈ X)
    (hop : operandClobbers F J' = []) (hlen : X.length ≤ 5) :
    D1Goal context F (buildInterference cfg F L) u := by
  have hx := h.win.exp
  have hsp : ∀ x r, spilled.contains x = true → (variableInfo F x).fixed ≠ some (.R r) := h.nofix
  have hJ'P : J' ∉ P := fun hm => by
    have := (hP J' hm).1; rw [hcore'] at this; cases this
  have hJ'A : J' ∉ A := fun hm => by
    obtain ⟨t, d, rfl, -⟩ := hA J' hm; simp [FixedRanges.CoreI] at hcore'
  have hRA : ∀ k ∈ seg, k ≠ J' → (∀ m ∈ liveClobbers cfg F k, m = .AX) ∧
      operandClobbers F k = [] := by
    intro k hk hne
    rw [hseg] at hk
    rcases List.mem_append.1 hk with hk | hk
    · exact (hP k hk).2
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd rfl hne
      · obtain ⟨t, d, rfl, -⟩ := hA k hk
        exact spill_clob
  have huX : u ∈ X := by
    rcases h.origin with ⟨h1, h2⟩ | ⟨ss, ds, it, ft, hp, -⟩
    · exact hfresh u h1 h2
    · exact absurd hp (hJ ss ds it ft)
  have hirr : ¬ Adj (buildInterference cfg F L) u u := h.irr u
  refine d1_of_cover (SpillExpansion.temps (SpillExpansion.vis (SpillTraversal.roundAge round) J
    s.equations) ++ X.erase u ++ [machineIndex .AX]) ?_ ?_
  · intro rank w hadj hc
    have hwu : w ≠ u := by rintro rfl; exact hirr hadj
    rcases competes_cases hc with ⟨r, hr, -, -⟩ | ⟨hf, -, -⟩
    · suffices hw : w ∈ X ∨ w = machineIndex .AX by
        rcases hw with hw | hw
        · exact List.mem_append_left _ (List.mem_append_right _
            ((List.mem_erase_of_ne hwu).2 hw))
        · exact List.mem_append_right _ (by simp [hw])
      obtain ⟨a, ins, c, hs, hcase⟩ := local_cases cfg h.live (D1Call.D1Ctx.post h) h.loc hadj
      have hins : ins ∈ seg := by rw [hs]; simp
      have hcs : ∀ k ∈ c, k ∈ seg := fun k hk => by rw [hs]; simp [hk]
      rcases hcase with ⟨hw, -⟩ | ⟨m, hm, rfl, ⟨k, hk, hu⟩, hus⟩ | ⟨m, hm, rfl, -⟩
      · rcases hw with hw | hw | ⟨k, hk, hw⟩
        · exact .inl (hfix ins hins w hw r hr)
        · obtain ⟨b0, hb0, hsplit⟩ := hx.orig
          have hd := FixedRanges.fixed_live_core h.types_ok h.init h.live0
            (.inr ⟨_, _, _, h.round_ok⟩) h.live hb0 hsplit hcore hx.segs hr
            (by rw [D1Call.D1Ctx.fixed_eq h hr]; exact MemberOrigin.machine_lt h.init L0 r) hw
          cases hsw : spilled.contains w
          · exact .inl (hend w hd hsw)
          · exact absurd hr (hsp _ _ hsw)
        · exact .inl (hfix k (hcs k hk) w (lUse_vars hw) r hr)
      · by_cases he : ins = J'
        · subst he
          rw [hseg] at hs
          have hcA := mid_unique hs.symm hJ'P hJ'A
          subst hcA
          obtain ⟨t, d, rfl, ht⟩ := hA k hk
          simp only [LUse, instructionUses, List.mem_singleton] at hu
          subst hu
          exact absurd ht hus
        · exact .inr (by rw [(hRA ins hins he).1 m hm])
      · by_cases he : ins = J'
        · subst he; rw [hop] at hm; cases hm
        · rw [(hRA ins hins he).2] at hm; cases hm
    · rcases D1Temps.temps_part h hJ hadj hc hf with hw | ⟨h1, h2⟩
      · exact List.mem_append_left _ (List.mem_append_left _ hw)
      · exact List.mem_append_left _ (List.mem_append_right _
          ((List.mem_erase_of_ne hwu).2 (hfresh w h1 h2)))
  · have := temps_vis_length (SpillTraversal.roundAge round) J s.equations
    have := h.cap9
    have := List.length_erase_of_mem huX
    simp only [List.length_append, List.length_singleton]
    omega

/-- **The cover for reload–core–spill windows.** -/
theorem lsc_cover
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u)
    (hJ : ∀ ss ds it ft, J ≠ .parmove ss ds it ft) (hcore : FixedRanges.CoreI J = true)
    {R A : List XInstruction} {J' : XInstruction} (hcore' : FixedRanges.CoreI J' = true)
    (hseg : seg = R ++ J' :: A) {s0 sE : SpillState} (hv0 : s0.variables = s.variables)
    (hvE : s'.variables = sE.variables)
    (hR : ∀ k ∈ R, ∃ v t, k = .reload v t ∧ spilled.contains v = true ∧ s0.variables.size ≤ t)
    (hA : ∀ k ∈ A, ∃ t d, k = .spill t d ∧ spilled.contains d = true ∧ s0.variables.size ≤ t ∧
      t ∈ spared J')
    (hfresh : ∀ x, s0.variables.size ≤ x → x < sE.variables.size → x ∈ instrVars J')
    (hend : ∀ x ∈ BudgetAnnotation.xtlDefs J, spilled.contains x = false → x ∈ instrVars J')
    (hop : operandClobbers F J' = []) (hlen : (instrVars J').length ≤ 5) :
    D1Goal context F (buildInterference cfg F L) u := by
  rw [hv0] at hR hA hfresh
  rw [← hvE] at hfresh
  have hx := h.win.exp
  have hV : (eliminateDeadCode initial L0).1.variables.size ≤ s.variables.size := hx.vars.1
  have hfr : ∀ x, s.variables.size ≤ x → (variableInfo F x).fixed = none :=
    fun x hx' => D1Temps.fresh_unfixed h (Nat.le_trans hV hx')
  have hsp : ∀ x r, spilled.contains x = true → (variableInfo F x).fixed ≠ some (.R r) := h.nofix
  refine cover_gen h hJ hcore hcore' hseg (fun k hk => ?_) (fun k hk => ?_) ?_ hfresh hend hop hlen
  · obtain ⟨v, t, rfl, -⟩ := hR k hk
    exact ⟨rfl, reload_clob⟩
  · obtain ⟨t, d, rfl, -, -, ht⟩ := hA k hk
    exact ⟨t, d, rfl, ht⟩
  intro k hk x hxk r hr
  rw [hseg] at hk
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨v, t, rfl, hv, ht⟩ := hR k hk
    simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hxk
    rcases hxk with rfl | rfl
    · exact absurd hr (hsp _ _ hv)
    · rw [hfr _ ht] at hr; cases hr
  · rcases List.mem_cons.1 hk with rfl | hk
    · exact hxk
    · obtain ⟨t, d, rfl, hd, ht, -⟩ := hA k hk
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hxk
      rcases hxk with rfl | rfl
      · rw [hfr _ ht] at hr; cases hr
      · exact absurd hr (hsp _ _ hd)

end

/-! ## Window shapes -/

section
variable {sp : IndexSet} {age : Nat} {s s' : SpillState}

theorem rl1_rls {s0 s1 : SpillState} {v v' : Nat} (h : (reloadValue sp v).run s0 = .ok (v', s1)) :
    RLsSum sp s0 [v] [v'] s1 :=
  rls_sum sp (.cons (reloadValue_rl1 sp h) (.nil _))

theorem trim_run {s1 : SpillState} {u : PUnit}
    (h : (modify (fun st : SpillState => { st with equations := trimEquations 3 age st.equations }) :
      SpillM PUnit).run s = .ok (u, s1)) :
    s1.variables = s.variables ∧ s1.code = s.code := by
  have := run_modify' h; subst this; exact ⟨rfl, rfl⟩

theorem load_shape {ch a args d}
    (h : (spillInstruction sp age (.load ch a args d)).run s = .ok ((), s')) :
    ∃ args' d' R A, s'.code.toList = s.code.toList ++ (R ++ .load ch a args' d' :: A) ∧
      args'.length = args.length ∧
      (∀ k ∈ R, ∃ v t, k = .reload v t ∧ sp.contains v = true ∧ s.variables.size ≤ t) ∧
      (∀ k ∈ A, ∃ t d0, k = .spill t d0 ∧ sp.contains d0 = true ∧ s.variables.size ≤ t ∧ t = d') ∧
      (∀ x, s.variables.size ≤ x → x < s'.variables.size → x ∈ instrVars (.load ch a args' d')) ∧
      (sp.contains d = false → d' = d) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  obtain ⟨e1v, e1c⟩ := trim_run h1
  simp only at h
  obtain ⟨args', s2, h2, h⟩ := SpillWindows.run_bind h
  have hrl := rls_sum sp (reloads_rls sp h2)
  obtain ⟨⟨d', after⟩, s3, h3, h⟩ := SpillWindows.run_bind h
  have hsv := saveValue_sv sp h3
  obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
  have e4 : s4 = { s3 with code := s3.code.push _ } := run_modify' h4
  obtain ⟨c, hc, hci⟩ := hrl.code
  have hfresh0 : ∀ x, s.variables.size ≤ x → x < s2.variables.size → x ∈ _ :=
    fun x a b => hrl.fresh x (by rw [e1v]; exact a) b
  have hsize0 : s.variables.size ≤ s2.variables.size := e1v ▸ hrl.size
  have hc2 : s2.code.toList = s.code.toList ++ c := by rw [hc, e1c]
  have hR : ∀ k ∈ c, ∃ v t, k = .reload v t ∧ sp.contains v = true ∧ s.variables.size ≤ t := by
    intro k hk
    obtain ⟨v, t, rfl, -, hv, ht, -⟩ := hci k hk
    exact ⟨v, t, rfl, hv, by rw [← e1v]; exact ht⟩
  rcases hsv with ⟨hd, he, rfl⟩ | ⟨hd, info, -, he, rfl⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.forM_nil] at h
    obtain ⟨-, rfl⟩ := run_pure' h
    subst e4
    refine ⟨args', d', c, [], by simp [hc2], hrl.length, hR, by simp, fun x h1' h2' => ?_,
      fun _ => rfl⟩
    exact List.mem_cons_of_mem _ (hfresh0 x h1' (by simpa using h2'))
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.forM_cons, List.forM_nil] at h
    obtain ⟨_, s5, h5, h⟩ := SpillWindows.run_bind h
    have e5 := run_modify' h5
    obtain ⟨-, rfl⟩ := run_pure' h
    subst e5
    refine ⟨args', s2.variables.size, c, [.spill s2.variables.size d], by simp [hc2], hrl.length,
      hR, ?_, fun x h1' h2' => ?_, fun h' => by rw [hd] at h'; cases h'⟩
    · intro k hk
      simp only [List.mem_singleton] at hk
      subst hk
      exact ⟨_, _, rfl, hd, hsize0, rfl⟩
    · simp only [Array.size_push] at h2'
      by_cases hx : x < s2.variables.size
      · exact List.mem_cons_of_mem _ (hfresh0 x h1' hx)
      · simp only [instrVars, List.mem_cons]; exact .inl (by omega)

theorem store_shape {ch a args src}
    (h : (spillInstruction sp age (.store ch a args src)).run s = .ok ((), s')) :
    ∃ args' src' R, s'.code.toList = s.code.toList ++ (R ++ [.store ch a args' src']) ∧
      args'.length = args.length ∧
      (∀ k ∈ R, ∃ v t, k = .reload v t ∧ sp.contains v = true ∧ s.variables.size ≤ t) ∧
      (∀ x, s.variables.size ≤ x → x < s'.variables.size →
        x ∈ instrVars (.store ch a args' src')) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  obtain ⟨e1v, e1c⟩ := trim_run h1
  simp only at h
  obtain ⟨args', s2, h2, h⟩ := SpillWindows.run_bind h
  have hrl := rls_sum sp (reloads_rls sp h2)
  obtain ⟨src', s3, h3, h⟩ := SpillWindows.run_bind h
  have hr1 := rl1_rls h3
  have e4 : s' = { s3 with code := s3.code.push _ } := run_modify' h
  subst e4
  obtain ⟨c, hc, hci⟩ := hrl.code
  obtain ⟨c', hc', hci'⟩ := hr1.code
  have hfresh0 : ∀ x, s.variables.size ≤ x → x < s2.variables.size → x ∈ _ :=
    fun x a b => hrl.fresh x (by rw [e1v]; exact a) b
  have hsize0 : s.variables.size ≤ s2.variables.size := e1v ▸ hrl.size
  refine ⟨args', src', c ++ c', by simp [hc', hc, e1c], hrl.length, fun k hk => ?_,
    fun x h1' h2' => ?_⟩
  · rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨v, t, rfl, -, hv, ht, -⟩ := hci k hk
      exact ⟨v, t, rfl, hv, by rw [← e1v]; exact ht⟩
    · obtain ⟨v, t, rfl, -, hv, ht, -⟩ := hci' k hk
      exact ⟨v, t, rfl, hv, Nat.le_trans hsize0 ht⟩
  · simp only [Array.size_push] at h2'
    simp only [instrVars, List.mem_cons]
    by_cases hx : x < s2.variables.size
    · exact .inr (hfresh0 x h1' hx)
    · have := hr1.fresh x (by omega) h2'
      simp only [List.mem_singleton] at this
      exact .inl this

theorem cond_shape {cd args t1 t2}
    (h : (spillInstruction sp age (.cond cd args t1 t2)).run s = .ok ((), s')) :
    ∃ args' R, s'.code.toList = s.code.toList ++ (R ++ [.cond cd args' t1 t2]) ∧
      args'.length = args.length ∧
      (∀ k ∈ R, ∃ v t, k = .reload v t ∧ sp.contains v = true ∧ s.variables.size ≤ t) ∧
      (∀ x, s.variables.size ≤ x → x < s'.variables.size →
        x ∈ instrVars (.cond cd args' t1 t2)) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  obtain ⟨e1v, e1c⟩ := trim_run h1
  simp only at h
  obtain ⟨args', s2, h2, h⟩ := SpillWindows.run_bind h
  have hrl := rls_sum sp (reloads_rls sp h2)
  have e4 : s' = { s2 with code := s2.code.push _ } := run_modify' h
  subst e4
  obtain ⟨c, hc, hci⟩ := hrl.code
  have hfresh0 : ∀ x, s.variables.size ≤ x → x < s2.variables.size → x ∈ _ :=
    fun x a b => hrl.fresh x (by rw [e1v]; exact a) b
  have hsize0 : s.variables.size ≤ s2.variables.size := e1v ▸ hrl.size
  refine ⟨args', c, by simp [hc, e1c], hrl.length, fun k hk => ?_, fun x h1' h2' => ?_⟩
  · obtain ⟨v, t, rfl, -, hv, ht, -⟩ := hci k hk
    exact ⟨v, t, rfl, hv, by rw [← e1v]; exact ht⟩
  · exact hfresh0 x h1' (by simpa using h2')

theorem jumptable_shape {arg tbl}
    (h : (spillInstruction sp age (.jumptable arg tbl)).run s = .ok ((), s')) :
    ∃ arg' R, s'.code.toList = s.code.toList ++ (R ++ [.jumptable arg' tbl]) ∧
      (∀ k ∈ R, ∃ v t, k = .reload v t ∧ sp.contains v = true ∧ s.variables.size ≤ t) ∧
      (∀ x, s.variables.size ≤ x → x < s'.variables.size → x ∈ instrVars (.jumptable arg' tbl)) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  obtain ⟨e1v, e1c⟩ := trim_run h1
  simp only at h
  obtain ⟨arg', s2, h2, h⟩ := SpillWindows.run_bind h
  have hrl := rl1_rls h2
  have e4 : s' = { s2 with code := s2.code.push _ } := run_modify' h
  subst e4
  obtain ⟨c, hc, hci⟩ := hrl.code
  have hfresh0 : ∀ x, s.variables.size ≤ x → x < s2.variables.size → x ∈ _ :=
    fun x a b => hrl.fresh x (by rw [e1v]; exact a) b
  have hsize0 : s.variables.size ≤ s2.variables.size := e1v ▸ hrl.size
  refine ⟨arg', c, by simp [hc, e1c], fun k hk => ?_, fun x h1' h2' => ?_⟩
  · obtain ⟨v, t, rfl, -, hv, ht, -⟩ := hci k hk
    exact ⟨v, t, rfl, hv, by rw [← e1v]; exact ht⟩
  · exact hfresh0 x h1' (by simpa using h2')

end

/-! ## D1 -/

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

theorem D1Ctx.seg_eq
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) {s0 sE : SpillState} (hc0 : s0.code = s.code) (hcE : s'.code = sE.code)
    {X : List XInstruction} (hX : sE.code.toList = s0.code.toList ++ X) :
    seg = X := by
  have h2 := h.win.exp.code.2
  rw [hcE, hX, hc0, h.win.exp.code.1] at h2
  exact (List.append_cancel_left h2).symm

theorem D1Ctx.arity
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) : OArity.LenLe 2 J := by
  obtain ⟨b0, hb0, hsplit⟩ := h.win.exp.orig
  exact OArity.o_arity h.types_ok h.init hb0 J (by rw [hsplit]; simp)

end

/-- **D1 for loads.** -/
theorem d1_load : D1For IsLoad := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨ch, a, args, d, rfl⟩ : ∃ ch a args d, J = .load ch a args d := by
    cases J <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (hJ : False).elim
  have har := D1Ctx.arity h
  simp only [OArity.LenLe] at har
  obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
  obtain ⟨args', d', R, A, hcode, hlen, hR, hA, hfr, hd⟩ := load_shape hr
  refine lsc_cover h (fun _ _ _ _ => nofun) rfl rfl (D1Ctx.seg_eq h hc0 hcE hcode) hv0 hvE hR
    (fun k hk => ?_) hfr (fun x hx hsx => ?_) rfl (by simp [instrVars]; omega)
  · obtain ⟨t, d0, rfl, h1, h2, rfl⟩ := hA k hk
    exact ⟨_, _, rfl, h1, h2, by simp [spared]⟩
  · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
    subst hx
    simp [instrVars, hd hsx]

/-- **D1 for stores.** -/
theorem d1_store : D1For IsStore := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨ch, a, args, src, rfl⟩ : ∃ ch a args src, J = .store ch a args src := by
    cases J <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (hJ : False).elim
  have har := D1Ctx.arity h
  simp only [OArity.LenLe] at har
  obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
  obtain ⟨args', src', R, hcode, hlen, hR, hfr⟩ := store_shape hr
  refine lsc_cover h (fun _ _ _ _ => nofun) rfl rfl (D1Ctx.seg_eq h hc0 hcE hcode) hv0 hvE hR
    (fun k hk => by simp at hk) hfr (fun x hx _ => by simp [BudgetAnnotation.xtlDefs] at hx) rfl
    (by simp [instrVars]; omega)

/-- **D1 for conditions and jump tables.** -/
theorem d1_cond : D1For IsCond := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  cases J with
  | cond cd args t1 t2 =>
      have har := D1Ctx.arity h
      simp only [OArity.LenLe] at har
      obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
      obtain ⟨args', R, hcode, hlen, hR, hfr⟩ := cond_shape hr
      exact lsc_cover h (fun _ _ _ _ => nofun) rfl rfl (D1Ctx.seg_eq h hc0 hcE hcode) hv0 hvE hR
        (fun k hk => by simp at hk) hfr (fun x hx _ => by simp [BudgetAnnotation.xtlDefs] at hx) rfl
        (by simp [instrVars]; omega)
  | jumptable arg tbl =>
      obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
      obtain ⟨arg', R, hcode, hR, hfr⟩ := jumptable_shape hr
      exact lsc_cover h (fun _ _ _ _ => nofun) rfl rfl (D1Ctx.seg_eq h hc0 hcE hcode) hv0 hvE hR
        (fun k hk => by simp at hk) hfr (fun x hx _ => by simp [BudgetAnnotation.xtlDefs] at hx) rfl
        (by simp [instrVars])
  | _ => exact (hJ : False).elim

end CompCert4Lean.Allocator.Complete.D1Lsc
