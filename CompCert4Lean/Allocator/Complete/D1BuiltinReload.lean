import CompCert4Lean.Allocator.Complete.D1BuiltinWindow
import CompCert4Lean.Allocator.Complete.D1BuiltinNbrs
import CompCert4Lean.Allocator.Complete.D1BuiltinLeaves
import CompCert4Lean.Allocator.Complete.D1BuiltinCount
import CompCert4Lean.Allocator.Complete.D1Lsc
import CompCert4Lean.Allocator.Complete.D1VarsPrefix

set_option autoImplicit false

/-!
# D1 for the reload temporaries of a builtin

A reload temporary `u` of a builtin's window competes only with the builtin's operands, the
registers inline assembly clobbers, and (for a builtin that keeps equations) visible equation
temporaries live after the window (`d1_builtin_reload`). Positionally, the operands are counted
by `operandDemand` (pinned positions by their register, the others by the class of their RTL
register, reloads being functional in the value), the clobbers by `strictClobbered`, so
`builtinFitsStrict` leaves `u` a register. When the window pushed at most two equations, the
competitors are instead among the pinned registers (at most four), the three visible equation
temporaries and the window's other fresh reloads (at most one).
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean.Allocator.Complete SegShapes
open Common.AST Backend X86.Machregs Backend.Locations

/-! ## Positions -/

theorem pinApply_length : ∀ (vs : List Nat) (cs : List (Option mreg)),
    (pinApply vs cs).length = vs.length
  | vs, [] => by simp [pinApply]
  | [], _ :: _ => by simp [pinApply]
  | v :: vs, c :: cs => by simp [pinApply, pinApply_length vs cs]

theorem pinApply_get : ∀ (vs : List Nat) (cs : List (Option mreg)) (i x : Nat),
    (pinApply vs cs)[i]? = some x →
      (∃ m, cs[i]? = some (some m) ∧ x = machineIndex m) ∨
        ((∀ m, cs[i]? ≠ some (some m)) ∧ vs[i]? = some x)
  | vs, [], i, x, h => .inr ⟨fun m => by simp, by simpa [pinApply] using h⟩
  | [], _ :: _, i, x, h => by simp [pinApply] at h
  | v :: vs, c :: cs, 0, x, h => by
      simp only [pinApply, List.getElem?_cons_zero, Option.some.injEq] at h
      cases c with
      | none => exact .inr ⟨fun m => by simp, by simpa using h⟩
      | some m => exact .inl ⟨m, rfl, by simpa using h.symm⟩
  | v :: vs, c :: cs, i + 1, x, h => by
      simp only [pinApply, List.getElem?_cons_succ] at h
      simpa using pinApply_get vs cs i x h

theorem mem_pinApply {vs : List Nat} {cs : List (Option mreg)} {x : Nat}
    (h : x ∈ pinApply vs cs) :
    (∃ m, some m ∈ cs ∧ x = machineIndex m) ∨ x ∈ vs := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  rcases pinApply_get vs cs i x hi with ⟨m, hm, rfl⟩ | ⟨-, hv⟩
  · exact .inl ⟨m, List.mem_of_getElem? hm, rfl⟩
  · exact .inr (List.mem_of_getElem? hv)

/-! ## The constraint lists -/

theorem constraints_fst_length (ext : external_function) :
    (builtinConstraints ext).1.length ≤ 4 := by
  unfold builtinConstraints
  split
  · split <;> simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split <;> simp
  · simp

theorem constraints_fst_noFP0 (ext : external_function) :
    ∀ m, some m ∈ (builtinConstraints ext).1 → m ≠ .FP0 := by
  intro m hm
  unfold builtinConstraints at hm
  split at hm
  · split at hm <;> simp at hm <;> rcases hm with rfl | rfl <;> decide
  · split at hm
    · simp at hm; rcases hm with rfl | rfl <;> decide
    · split at hm
      · simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide
      · split at hm
        · simp at hm; rcases hm with rfl | rfl <;> decide
        · split at hm
          · simp at hm; subst hm; decide
          · simp at hm
  · simp at hm

/-- The machine registers a builtin pins its arguments to. -/
def pinW (ext : external_function) : List Nat :=
  ((builtinConstraints ext).1.filterMap id).map machineIndex

theorem pinW_length (ext : external_function) : (pinW ext).length ≤ 4 := by
  unfold pinW
  rw [List.length_map]
  exact Nat.le_trans (List.length_filterMap_le _ _) (constraints_fst_length ext)

theorem mem_pinW {ext : external_function} {m : mreg} (h : some m ∈ (builtinConstraints ext).1) :
    machineIndex m ∈ pinW ext :=
  List.mem_map_of_mem (List.mem_filterMap.2 ⟨some m, h, rfl⟩)

/-! ## Reload chains, positionally -/

theorem rlsf_pre {spilled : IndexSet} : ∀ {s0 s1 : SpillState} {vs vs' : List Nat},
    RLsF spilled s0 vs vs' s1 → ∀ i < s0.variables.size, s1.variables[i]? = s0.variables[i]? :=
  fun h => (rls_sum spilled h.rls).pre

theorem rlsf_size {spilled : IndexSet} {s0 s1 : SpillState} {vs vs' : List Nat}
    (h : RLsF spilled s0 vs vs' s1) : s0.variables.size ≤ s1.variables.size :=
  (rls_sum spilled h.rls).size

theorem reuseClass_pre {V V' : Array Variable} {x : Nat} (h : V'[x]? = V[x]?) :
    reuseClass V' x = reuseClass V x := by
  simp only [reuseClass, h]

/-- Position `i` of a reload chain: the value itself if unspilled, otherwise an equation
temporary or a fresh variable of the value's reuse class. -/
theorem rlsf_pos {spilled : IndexSet} : ∀ {s0 s1 : SpillState} {vs vs' : List Nat},
    RLsF spilled s0 vs vs' s1 → TempsIn s0 → ValsOK spilled s0 vs →
    ∀ (i v w : Nat), vs[i]? = some v → vs'[i]? = some w →
      (spilled.contains v = false ∧ w = v) ∨
      (spilled.contains v = true ∧ reuseClass s1.variables w = reuseClass s1.variables v ∧
        (w ∈ s0.equations.map (·.temporary) ∨ s0.variables.size ≤ w))
  | _, _, _, _, .nil _, _, _, i, v, w, h, _ => by simp at h
  | s0, s2, v0 :: vs, w0 :: vs', .cons (s1 := s1) h1 hr, hinv, hvs, i, v, w, hv, hw => by
      have hv0 := hvs v0 List.mem_cons_self
      obtain ⟨hsz, hpre, hinv1, -, -, -, -⟩ := rl1f_step h1 hinv hv0.1 hv0.2
      have hpre2 := rlsf_pre hr
      have hsz2 := rlsf_size hr
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hw
          subst hv hw
          rcases h1 with ⟨hs, rfl, rfl⟩ | ⟨hs, ⟨e, hf, rfl⟩, rfl⟩ | ⟨hs, -, info, hi, rfl, rfl⟩
          · exact .inl ⟨hs, rfl⟩
          · have hp := List.find?_some hf
            have hm := List.mem_of_find?_eq_some hf
            simp only [pred, Bool.and_eq_true, beq_iff_eq] at hp
            have ht := hinv e hm
            refine .inr ⟨hs, ?_, .inl (List.mem_map_of_mem hm)⟩
            rw [reuseClass_pre (hpre2 _ ht), reuseClass_pre (hpre2 _ hv0.1)]
            exact hp.2
          · refine .inr ⟨hs, ?_, .inr (Nat.le_refl _)⟩
            obtain ⟨x, hx, hfx⟩ := hv0.2 hs
            have hlt : s0.variables.size < (s0.variables.push { type := info.type }).size := by simp
            rw [reuseClass_pre (hpre2 _ hlt), reuseClass_pre (hpre2 _ (by simp only [Array.size_push]; omega))]
            have hxi : x = info := by rw [hi] at hx; exact (Option.some.inj hx).symm
            subst hxi
            have e1 : reuseClass (s0.variables.push { type := x.type }) s0.variables.size =
                registerClass x.type := by
              simp [reuseClass]
            have e2 : reuseClass (s0.variables.push { type := x.type }) v0 = registerClass x.type := by
              have : (s0.variables.push { type := x.type })[v0]? = some x := by
                rw [Array.getElem?_push]; simp [show v0 ≠ s0.variables.size by omega, hi]
              exact reuseClass_unfixed this hfx
            rw [e1, e2]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hv hw
          have hvs1 : ValsOK spilled s1 vs := fun x hx => by
            have := hvs x (List.mem_cons_of_mem _ hx)
            refine ⟨by omega, fun hsx => ?_⟩
            obtain ⟨y, hy, hfy⟩ := this.2 hsx
            exact ⟨y, by rw [hpre _ this.1]; exact hy, hfy⟩
          rcases rlsf_pos hr hinv1 hvs1 i v w hv hw with h | ⟨hs, hc, hw'⟩
          · exact .inl h
          · refine .inr ⟨hs, hc, ?_⟩
            rcases hw' with hw' | hw'
            · rcases h1 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, info, -, hw0, rfl⟩
              · exact .inl hw'
              · exact .inl hw'
              · simp only [List.map_cons, List.mem_cons] at hw'
                rcases hw' with hw' | hw'
                · exact .inr (by omega)
                · exact .inl hw'
            · exact .inr (by omega)

/-! ## Saves -/

theorem sb_res {spilled : IndexSet} : ∀ {res : builtin_res Nat}
    {r : builtin_res Nat × List XInstruction} {s1 s2 : SpillState}, SB spilled s1 res r s2 →
    (∀ x ∈ params_of_builtin_res r.1,
      (x ∈ params_of_builtin_res res ∧ spilled.contains x = false) ∨ s1.variables.size ≤ x) ∧
    (∀ x ∈ params_of_builtin_res res, spilled.contains x = false →
      x ∈ params_of_builtin_res r.1) ∧
    ∀ i < s1.variables.size, s2.variables[i]? = s1.variables[i]?
  | .BR v, r, s1, s2, h => by
      obtain ⟨v', after, rfl, h⟩ := h
      rcases h with ⟨hc, hr, rfl⟩ | ⟨hc, info, hi, hr, rfl⟩
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨fun x hx => .inl ⟨hx, ?_⟩, fun x hx _ => hx, fun _ _ => rfl⟩
        simp only [params_of_builtin_res, List.mem_singleton] at hx
        subst hx; exact hc
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨fun x hx => .inr ?_, fun x hx hs => ?_, fun i hi => ?_⟩
        · simp only [params_of_builtin_res, List.mem_singleton] at hx
          omega
        · simp only [params_of_builtin_res, List.mem_singleton] at hx
          subst hx; rw [hc] at hs; cases hs
        · rw [Array.getElem?_push]; split
          · omega
          · rfl
  | .BR_none, r, s1, s2, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun x hx => by simp [params_of_builtin_res] at hx, fun x hx => by
        simp [params_of_builtin_res] at hx, fun _ _ => rfl⟩
  | .BR_splitlong hi lo, r, s0, s2, h => by
      obtain ⟨hi', lo', c1, c2, s1, rfl, h1, h2⟩ := h
      obtain ⟨a1, b1, p1⟩ := sb_res h1
      obtain ⟨a2, b2, p2⟩ := sb_res h2
      have hsz : s0.variables.size ≤ s1.variables.size := (sb_facts h1).2.1
      refine ⟨fun x hx => ?_, fun x hx hs => ?_, fun i hi => by rw [p2 i (by omega), p1 i hi]⟩
      · simp only [params_of_builtin_res, List.mem_append] at hx
        rcases hx with hx | hx
        · rcases a1 x hx with ⟨h3, h4⟩ | h3
          · exact .inl ⟨by simp [params_of_builtin_res, h3], h4⟩
          · exact .inr h3
        · rcases a2 x hx with ⟨h3, h4⟩ | h3
          · exact .inl ⟨by simp [params_of_builtin_res, h3], h4⟩
          · exact .inr (by omega)
      · simp only [params_of_builtin_res, List.mem_append] at hx ⊢
        rcases hx with hx | hx
        · exact .inl (b1 x hx hs)
        · exact .inr (b2 x hx hs)

/-! ## Strict fit at an RTL builtin -/

theorem fits_strict_at {context : AllocationContext} {types : RTLtyping.regenv}
    {source : RTL.function}
    (h : BuiltinFitsStrict.builtinFitsStrict context types source = true)
    {pc : Lib.Maps.PTree.elt} {ef : external_function} {ra : List (builtin_arg Registers.reg)}
    {rr : builtin_res Registers.reg} {s : RTL.node}
    (hget : Lib.Maps.PTree.get pc source.fn_code = some (.Ibuiltin ef ra rr s))
    (hn : builtinNeedsRegisters ef = true) {c : Nat} (hc : c = 0 ∨ c = 1) :
    BuiltinFitsStrict.strictDemand context types c ra rr (builtinConstraints ef)
      (destroyed_by_builtin ef) ≤ (registerPool context c).length := by
  unfold BuiltinFitsStrict.builtinFitsStrict at h
  have hmem := Lib.Maps.PTree.elements_correct_proof source.fn_code pc hget
  have h1 := List.all_eq_true.1 h _ hmem
  simp only [BuiltinFitsStrict.builtinFitsStrictAt, hn, Bool.not_true, Bool.false_or,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases hc with rfl | rfl
  · exact h1.1
  · exact h1.2

theorem strictClobbered_eq (context : AllocationContext) (c : Nat) (D : List mreg) :
    ((classRegisters c).filter fun r => D.any (regEqual r) && !context.reserved.any (regEqual r)).length =
      BuiltinFitsStrict.strictClobbered context c D := rfl

theorem reuseClass_unfixed' {F : XFunction} {w : Nat} (hf : (variableInfo F w).fixed = none) :
    reuseClass F.variables w = registerClass (variableInfo F w).type := by
  unfold reuseClass
  simp only [variableInfo] at hf ⊢
  rw [hf]

theorem nodeClass_unfixed {F : XFunction} {g : Interference} {w : Nat}
    (hf : (variableInfo F w).fixed = none) (h2 : nodeClass F g w ≠ 2) :
    nodeClass F g w = registerClass (variableInfo F w).type := by
  unfold nodeClass at h2 ⊢
  rw [hf] at h2 ⊢
  simp only at h2 ⊢
  split at h2
  · exact absurd rfl h2
  · rename_i hs; simp [hs]

/-! ## Scratch temporaries are only parallel-move operands -/

theorem scratch_unused {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) {spilled : IndexSet}
    {round n : Nat} {F : XFunction}
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    {w : Nat} (hw : MemberOrigin.Scratch (eliminateDeadCode initial L0).1 w) :
    ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions,
      w ∉ instructionUses y := by
  obtain ⟨k, b0, pre, ss, ds, it, ft, post, hb0, hsplit, hu⟩ := hw
  have hJt : w ∈ TempsDead.temps (.parmove ss ds it ft) := by
    rcases hu with rfl | rfl <;> simp [TempsDead.temps]
  obtain ⟨c0, hc0, y0, hy0, hv0⟩ :=
    MemberOrigin.o_temps L0 k b0 hb0 _ (by rw [hsplit]; simp) w hJt
  have hothers := MemberOrigin.f_others hinit L0 (MemberOrigin.predWF_O htypes hinit L0) hround
    ⟨k, c0, hc0, y0, hy0, hv0⟩
  exact fun k b hb y hy huse => hothers k b hb y hy (TempsDead.uses_others y w huse)

/-! ## D1 for a reload temporary -/

/-- A rank-independent weakening of `competes`. -/
def BComp (context : AllocationContext) (F : XFunction) (g : Interference) (c w : Nat) : Prop :=
  (∃ r, (variableInfo F w).fixed = some (.R r) ∧ machineClass r = c ∧
      context.reserved.any (regEqual r) = false) ∨
    ((variableInfo F w).fixed = none ∧ (g.costs[w]?.getD {}).unspillable = true ∧
      nodeClass F g w = c)

theorem bcomp_of_competes {context : AllocationContext} {F : XFunction} {g : Interference}
    {rank : Nat → Nat} {c u w : Nat} (h : Degenerate.competes context F g rank c u w = true) :
    BComp context F g c w :=
  D1Kinds.competes_cases h

theorem competes_zero {context : AllocationContext} {F : XFunction} {g : Interference}
    {c u w : Nat} (hf : (variableInfo F w).fixed = none)
    (hun : (g.costs[w]?.getD {}).unspillable = true) (hc : nodeClass F g w = c) :
    Degenerate.competes context F g (fun _ => 0) c u w = true := by
  unfold Degenerate.competes
  rw [hf]
  simp [hun, hc]

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {ext : external_function} {args : List (builtin_arg Nat)}
  {res : builtin_res Nat} {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState} {u : Nat}

open D1Kinds LocalCompetitors InterferenceSound in
/-- **D1 for a reload temporary of a builtin's window.** -/
theorem d1_builtin_reload
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre
      (.builtin ext args res) rest Fpre seg Fpost s s' u)
    (hu : ∃ v, XInstruction.reload v u ∈ seg) :
    D1Goal context F (buildInterference cfg F L) u := by
  have hx := h.win.exp
  have hOV : (eliminateDeadCode initial L0).1.variables.size ≤ s.variables.size := hx.vars.1
  have hpre := D1Ctx.vars_prefix h
  obtain ⟨sE, hr, hsE⟩ := SpillStep.spillStep_run hx.run
  have hc0 : (SpillStep.clearIf (SpillStep.blockTouches (eliminateDeadCode initial L0).1 j) s).code =
      s.code := by simp
  have hcE : s'.code = sE.code := by rw [hsE]; simp
  have hvE : s'.variables = sE.variables := by rw [hsE]; simp
  -- the builtin needs registers: an annotation's window has no reload
  have hn : builtinNeedsRegisters ext = true := by
    cases hn : builtinNeedsRegisters ext
    · exfalso
      obtain ⟨t0, s2, res', after, -, ht0c, hSB, -, -, -, hcodeE⟩ := annot_window hn hr
      have hseg := D1Lsc.D1Ctx.seg_eq h (ht0c.trans hc0) hcE hcodeE
      obtain ⟨v, hv⟩ := hu
      rw [hseg] at hv
      rcases List.mem_cons.1 hv with hv | hv
      · cases hv
      · obtain ⟨t, v', he, -⟩ := (sb_facts hSB).2.2.2 _ hv
        cases he
    · rfl
  obtain ⟨t0, s1, s2, args', res', after, ht0v, ht0c, ht0e, -, hRLs, hSB, -, hvE2, heqE,
    hcodeE, hRLsF⟩ := builtin_window hn hr
  have S := rls_sum spilled hRLs
  obtain ⟨Rc, hRcc, hRc⟩ := S.code
  have hseg : seg = Rc ++ .builtin ext args' res' :: after :=
    D1Lsc.D1Ctx.seg_eq h (ht0c.trans hc0) hcE (by rw [hcodeE, hRcc]; simp)
  have hV0 : t0.variables = s.variables := by rw [ht0v]; simp
  obtain ⟨-, hs12, -, hsba⟩ := sb_facts hSB
  obtain ⟨hsbr, hsbk, hsbp⟩ := sb_res hSB
  have hs'2 : s'.variables = s2.variables := hvE.trans hvE2
  -- `u` is a fresh reload temporary
  obtain ⟨hVu, hu1, hua⟩ : s.variables.size ≤ u ∧ u < s1.variables.size ∧
      u ∈ params_of_builtin_args args' := by
    obtain ⟨v, hv⟩ := hu
    rw [hseg] at hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨v0, t, he, -, -, h1, h2, h3⟩ := hRc _ hv
      cases he
      rw [hV0] at h1
      exact ⟨h1, h2, h3⟩
    · rcases List.mem_cons.1 hv with hv | hv
      · cases hv
      · obtain ⟨t, v', he, -⟩ := hsba _ hv; cases he
  -- the original builtin
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hdbg : BuiltinFacts.isDebug ext = false := by
    cases ext <;> simp_all [builtinNeedsRegisters, BuiltinFacts.isDebug]
  obtain ⟨ra, rr, sN, pc, use, dfn, hget, hpa, -, hBR, hBRn, hleafA, -⟩ :=
    orig_builtin h.init L0 hb0 hsplit hdbg
  have hO := MemberOrigin.origVars h.types_ok h.init L0
  have hJV : ∀ x ∈ instrVars (.builtin ext args res),
      x < (eliminateDeadCode initial L0).1.variables.size :=
    hO j b0 hb0 _ (by rw [hsplit]; simp)
  have hext := XTLFixed.insertSpills_ext h.round_ok
  rw [XTLFixed.eliminateDeadCode_vars] at hext
  have hFO : ∀ x < (eliminateDeadCode initial L0).1.variables.size,
      variableInfo F x = variableInfo (eliminateDeadCode initial L0).1 x := by
    intro x hxl
    simp only [variableInfo, XTLFixed.eliminateDeadCode_vars] at hxl ⊢
    rw [hext.2.1 x hxl]
  have hargL : ∀ x ∈ params_of_builtin_args args,
      (∃ m, some m ∈ (builtinConstraints ext).1 ∧ x = machineIndex m) ∨
      ((variableInfo F x).fixed = none ∧ x < (eliminateDeadCode initial L0).1.variables.size) := by
    intro x hxa
    rw [hpa] at hxa
    rcases mem_pinApply hxa with hm | hm
    · exact .inl hm
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨h1, h2, -⟩ := hleafA r hr
      exact .inr ⟨by rw [hFO _ h1]; exact h2, h1⟩
  have hspU : ∀ x ∈ params_of_builtin_args args, spilled.contains x = true →
      (variableInfo F x).fixed = none ∧ x < (eliminateDeadCode initial L0).1.variables.size := by
    intro x hxa hs
    rcases hargL x hxa with ⟨m, -, rfl⟩ | h'
    · exact absurd (D1Temps.machine_fixed h m) (h.nofix _ m hs)
    · exact h'
  -- equation temporaries
  have hEL := (h.win.facts hO h.eqs).1
  have hvis : SpillExpansion.temps (SpillExpansion.vis (SpillTraversal.roundAge round)
      (.builtin ext args res) s.equations) =
      (if clearsAroundBuiltin ext then [] else
        SpillExpansion.temps (trimEquations 3 (SpillTraversal.roundAge round) s.equations)) := by
    have : SpillExpansion.clearsFirst (.builtin ext args res) = clearsAroundBuiltin ext := by
      cases ext <;> rfl
    unfold SpillExpansion.vis
    rw [this]
    split <;> rfl
  have hE0 : ∀ x ∈ t0.equations.map (·.temporary), x ∈ SpillExpansion.temps
      (SpillExpansion.vis (SpillTraversal.roundAge round) (.builtin ext args res) s.equations) := by
    intro x hxe
    rw [hvis]
    rw [ht0e] at hxe
    split at hxe
    · simp at hxe
    · rename_i hcl
      simp only [hcl, Bool.false_eq_true, ite_false]
      have hsub : x ∈ SpillExpansion.temps (trimEquations 3 (SpillTraversal.roundAge round)
          (SpillStep.clearIf (SpillStep.blockTouches (eliminateDeadCode initial L0).1 j) s).equations) :=
        hxe
      cases hb : SpillStep.blockTouches (eliminateDeadCode initial L0).1 j
      · simpa [hb] using hsub
      · simp [hb, trimEquations, SpillExpansion.temps] at hsub
  have hEf : ∀ x ∈ SpillExpansion.temps (SpillExpansion.vis (SpillTraversal.roundAge round)
      (.builtin ext args res) s.equations),
      (eliminateDeadCode initial L0).1.variables.size ≤ x ∧ x < s.variables.size := by
    intro x hxe
    rw [hvis] at hxe
    split at hxe
    · simp at hxe
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (SpillExpansion.temps_trim 3 _ _ hxe)
      exact ⟨h.eqs_fresh e he, hEL e he (h.eqs_fresh e he)⟩
  -- the operands after reloading
  have hargs' : ∀ w ∈ params_of_builtin_args args',
      (w ∈ params_of_builtin_args args ∧ spilled.contains w = false) ∨
      ((eliminateDeadCode initial L0).1.variables.size ≤ w ∧ (variableInfo F w).fixed = none) := by
    intro w hw
    rcases S.res w hw with h1 | h1 | h1
    · exact .inl h1
    · have := (hEf w (hE0 w h1)).1
      exact .inr ⟨this, D1Temps.fresh_unfixed h this⟩
    · have : (eliminateDeadCode initial L0).1.variables.size ≤ w := by
        rw [hV0] at h1; omega
      exact .inr ⟨this, D1Temps.fresh_unfixed h this⟩
  have hargFix : ∀ w ∈ params_of_builtin_args args', ∀ r,
      (variableInfo F w).fixed = some (.R r) →
      some r ∈ (builtinConstraints ext).1 ∧ w = machineIndex r := by
    intro w hw r hr
    rcases hargs' w hw with ⟨h1, -⟩ | ⟨-, h2⟩
    · rcases hargL w h1 with ⟨m, hm, rfl⟩ | ⟨h3, -⟩
      · rw [D1Temps.machine_fixed h m] at hr; cases hr; exact ⟨hm, rfl⟩
      · rw [h3] at hr; cases hr
    · rw [h2] at hr; cases hr
  have hures : u ∉ params_of_builtin_res res' := by
    intro hm
    rcases hsbr u hm with ⟨h1, -⟩ | h1
    · have := hJV u (by simp [instrVars, h1]); omega
    · omega
  have huaft : ∀ ins ∈ after, u ∉ instrVars ins := by
    intro ins hins hm
    obtain ⟨t, v, rfl, ht, -, hv, -⟩ := hsba ins hins
    simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hures ht
    · have := hJV u (by simp [instrVars, hv]); omega
  have hRcH : ∀ ins ∈ Rc, ∃ v t, ins = .reload v t ∧ t ∈ params_of_builtin_args args' ∧
      incoming F v = false := by
    intro ins hins
    obtain ⟨v, t, rfl, hv, hs, -, -, ht⟩ := hRc ins hins
    refine ⟨v, t, rfl, ht, ?_⟩
    simp [incoming, (hspU v hv hs).1]
  have hafH : ∀ ins ∈ after, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res res' ∧
      incoming F t = false := by
    intro ins hins
    obtain ⟨t, v, rfl, ht, h1, -, -⟩ := hsba ins hins
    refine ⟨t, v, rfl, ht, ?_⟩
    have : (eliminateDeadCode initial L0).1.variables.size ≤ t := by
      have := S.size; rw [hV0] at this; omega
    simp [incoming, D1Temps.fresh_unfixed h this]
  have hloc : Local F L u j Fpre (Rc ++ .builtin ext args' res' :: after) Fpost := hseg ▸ h.loc
  have hnb : ∀ w, Adj (buildInterference cfg F L) u w →
      w ∈ params_of_builtin_args args' ∨
      (w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) ∧ w ∉ params_of_builtin_res res') ∨
      (∃ v t, XInstruction.reload v t ∈ Rc ∧ w = v) ∨ AsmClob ext w :=
    fun w hadj => (nbr_builtin h.live (D1Call.D1Ctx.post h) hloc hRcH hafH hadj).1 hua hures huaft
  -- the class
  obtain ⟨c, hcdef⟩ : ∃ c, nodeClass F (buildInterference cfg F L) u = c := ⟨_, rfl⟩
  have hc9 := h.cap9
  rw [hcdef] at hc9
  have hc2 : c ≠ 2 := by
    rintro rfl; simp [Colorability.selectPool] at hc9
  have hc01 : c = 0 ∨ c = 1 := by
    have := Colorability.nodeClass_lt F (buildInterference cfg F L) u; omega
  have hpoolEq : (Colorability.selectPool context c).length = (registerPool context c).length := by
    simp [Colorability.selectPool, hc2]
  have hirr : ¬ Adj (buildInterference cfg F L) u u := h.irr u
  -- unspillable original variables are not used in the window
  have hnoOrig : ∀ w, ((buildInterference cfg F L).costs[w]?.getD {}).unspillable = true →
      w < (eliminateDeadCode initial L0).1.variables.size →
      (∃ y ∈ seg, w ∈ instructionUses y) → False := by
    rintro w hun hlt ⟨y, hy, hw⟩
    rcases MemberOrigin.unsp_origin h.types_ok h.init L0 h.round_ok L w hun with hV | hS
    · omega
    · obtain ⟨b, hb, hbi⟩ := hx.block
      exact scratch_unused h.types_ok h.init L0 h.round_ok hS j b hb y (by rw [hbi]; simp [hy]) hw
  obtain ⟨-, -, hsbf, -⟩ := sb_facts hSB
  have hvars : ∀ w, w ∉ params_of_builtin_args args' → w ∉ params_of_builtin_res res' →
      (eliminateDeadCode initial L0).1.variables.size ≤ w → w ∉ SpillExpansion.varsL seg := by
    intro w ha hr' hO' hm
    rw [hseg] at hm
    simp only [SpillExpansion.varsL, List.flatMap_append, List.flatMap_cons, List.mem_append,
      List.mem_flatMap] at hm
    rcases hm with ⟨ins, hins, hw⟩ | hw | ⟨ins, hins, hw⟩
    · obtain ⟨v, t, rfl, hv, hs, -, -, ht⟩ := hRc ins hins
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := (hspU _ hv hs).2; omega
      · exact ha ht
    · simp only [instrVars, List.mem_append] at hw
      rcases hw with hw | hw
      · exact ha hw
      · exact hr' hw
    · obtain ⟨t, v, rfl, ht, -, hv, -⟩ := hsba ins hins
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hr' ht
      · have := hJV w (by simp [instrVars, hv]); omega
  have hcls : ∀ w, Adj (buildInterference cfg F L) u w →
      BComp context F (buildInterference cfg F L) c w →
      (∃ m, some m ∈ (builtinConstraints ext).1 ∧ w = machineIndex m) ∨
      (AsmClob ext w ∧ ∃ m, w = machineIndex m ∧ machineClass m = c ∧
        context.reserved.any (regEqual m) = false) ∨
      (w ∈ params_of_builtin_args args' ∧ (variableInfo F w).fixed = none ∧
        (eliminateDeadCode initial L0).1.variables.size ≤ w) ∨
      (w ∉ params_of_builtin_args args' ∧ clearsAroundBuiltin ext = false ∧
        w ∈ SpillExpansion.temps (SpillExpansion.vis (SpillTraversal.roundAge round)
          (.builtin ext args res) s.equations) ∧
        w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) ∧ w ∉ SpillExpansion.varsL seg) := by
    intro w hadj hb
    rcases hb with ⟨r, hr, hcl, hres⟩ | ⟨hf, hun, hcl⟩
    · have hwr := D1Call.D1Ctx.fixed_eq h hr
      rcases hnb w hadj with hw | ⟨hw, hnr⟩ | ⟨v, t, hvt, rfl⟩ | hac
      · obtain ⟨hm, -⟩ := hargFix w hw r hr
        exact .inl ⟨r, hm, hwr⟩
      · have hd := FixedRanges.fixed_live_core h.types_ok h.init h.live0
          (.inr ⟨_, _, _, h.round_ok⟩) h.live hb0 hsplit rfl hx.segs hr
          (by rw [hwr]; exact MemberOrigin.machine_lt h.init L0 r) hw
        cases hsw : spilled.contains w
        · exact absurd (hsbk w hd hsw) hnr
        · exact absurd hr (h.nofix _ _ hsw)
      · obtain ⟨v0, t', he, -, hs, -⟩ := hRc _ hvt
        cases he
        exact absurd hr (h.nofix _ _ hs)
      · exact .inr (.inl ⟨hac, r, hwr, hcl, hres⟩)
    · have hc' : Degenerate.competes context F (buildInterference cfg F L) (fun _ => 0)
          (nodeClass F (buildInterference cfg F L) u) u w = true := by
        rw [hcdef]; exact competes_zero hf hun hcl
      have hmach : ∀ m, w ≠ machineIndex m := fun m he => by
        rw [he, D1Temps.machine_fixed h m] at hf; cases hf
      rcases D1Temps.temps_part h (fun _ _ _ _ => nofun) hadj hc' hf with hv | ⟨h1, h2⟩
      · by_cases hwa : w ∈ params_of_builtin_args args'
        · exact .inr (.inr (.inl ⟨hwa, hf, (hEf w hv).1⟩))
        · rcases hnb w hadj with hw | ⟨hw, hnr⟩ | ⟨v, t, hvt, rfl⟩ | ⟨-, -, -, -, m, -, hm⟩
          · exact absurd hw hwa
          · have hcl' : clearsAroundBuiltin ext = false := by
              cases hcc : clearsAroundBuiltin ext
              · rfl
              · rw [hvis, hcc] at hv; simp at hv
            exact .inr (.inr (.inr ⟨hwa, hcl', hv, hw, hvars w hwa hnr (hEf w hv).1⟩))
          · obtain ⟨v0, t', he, hv0, hs, -⟩ := hRc _ hvt
            cases he
            have := (hspU _ hv0 hs).2
            have := (hEf _ hv).1
            omega
          · exact absurd hm (hmach m)
      · have hO' : (eliminateDeadCode initial L0).1.variables.size ≤ w := by omega
        have hfr : w ∈ params_of_builtin_args args' ∨ w ∈ params_of_builtin_res res' := by
          by_cases hw1 : w < s1.variables.size
          · exact .inl (S.fresh w (by rw [hV0]; exact h1) hw1)
          · exact .inr (hsbf w (by omega) (by rw [← hs'2]; exact h2))
        by_cases hwa : w ∈ params_of_builtin_args args'
        · exact .inr (.inr (.inl ⟨hwa, hf, hO'⟩))
        · have hwr : w ∈ params_of_builtin_res res' := hfr.resolve_left hwa
          exfalso
          rcases hnb w hadj with hw | ⟨-, hnr⟩ | ⟨v, t, hvt, rfl⟩ | ⟨-, -, -, -, m, -, hm⟩
          · exact hwa hw
          · exact hnr hwr
          · obtain ⟨v0, t', he, hv0, hs, -⟩ := hRc _ hvt
            cases he
            have := (hspU _ hv0 hs).2
            omega
          · exact hmach m hm
  -- prefix facts
  have hF1 : ∀ i < s1.variables.size, F.variables[i]? = s1.variables[i]? := by
    intro i hi
    rw [hpre i (by rw [hs'2]; omega), hs'2, hsbp i hi]
  have hF0 : ∀ i < t0.variables.size, F.variables[i]? = t0.variables[i]? := by
    intro i hi
    rw [hF1 i (by have := S.size; omega), rlsf_pre hRLsF i hi]
  have hinv : TempsIn t0 := by
    intro e he
    have := (hEf _ (hE0 _ (List.mem_map_of_mem he))).2
    rw [hV0]; exact this
  have hvals : ValsOK spilled t0 (params_of_builtin_args args) := by
    intro v hv
    have hlt : v < (eliminateDeadCode initial L0).1.variables.size :=
      hJV v (by simp [instrVars, hv])
    have hlt' : v < t0.variables.size := by rw [hV0]; omega
    refine ⟨hlt', fun hs => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, t0.variables[v]? = some x :=
      ⟨_, Array.getElem?_eq_getElem hlt'⟩
    refine ⟨x, hx, fun m hm => h.nofix v m hs ?_⟩
    simp only [variableInfo, hF0 v hlt', hx, Option.getD_some]
    exact hm
  have hlt1 : ∀ w ∈ params_of_builtin_args args', w < s1.variables.size := by
    intro w hw
    rcases S.res w hw with ⟨h1, -⟩ | h1 | h1
    · have := hJV w (by simp [instrVars, h1]); have := S.size; rw [hV0] at this; omega
    · have := (hEf w (hE0 w h1)).2; have := S.size; rw [hV0] at this; omega
    · exact h1.2
  have hufix : (variableInfo F u).fixed = none := D1Temps.fresh_unfixed h (by omega)
  have hmachu : ∀ m, u ≠ machineIndex m := hloc.not_machine
  by_cases hA : clearsAroundBuiltin ext = true ∨ s'.equations = [] ∨
      3 ≤ (SpillExpansion.pushed s'.equations).length
  · -- the operands and the clobbers
    have hnoExtra : ∀ w, clearsAroundBuiltin ext = false →
        w ∈ SpillExpansion.temps (SpillExpansion.vis (SpillTraversal.roundAge round)
          (.builtin ext args res) s.equations) →
        w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) → w ∉ SpillExpansion.varsL seg →
        False := by
      intro w hcl hv hlive hvs
      have hd := SpillExpansion.d3_end h.rec_ok (MemberOrigin.predWF_O h.types_ok h.init L0)
        (LivenessSound.sameCFG_insertSpills _ _ _ _ _ h.round_ok) hO hx h.win.run
        (L.after[j]?.getD {}) (fun x hx' _ => ((LiveLeast.analyzeLiveness_live h.live) j x).2 hx')
        w hlive (hEf w hv).1 (hEf w hv).2 hvs
      rcases hA with hA | hA | hA
      · rw [hA] at hcl; cases hcl
      · rw [hA] at hd; simp [SpillExpansion.temps] at hd
      · have : 3 - (SpillExpansion.pushed s'.equations).length = 0 := by omega
        rw [this] at hd; simp [SpillExpansion.temps] at hd
    let Comp : Nat → Prop := fun w => BComp context F (buildInterference cfg F L) c w ∧
      ∀ m, w = machineIndex m → m ≠ .FP0
    have hlen : (params_of_builtin_args args').length = (params_of_builtin_args ra).length := by
      rw [S.length, hpa, pinApply_length, List.length_map]
    have hposA : ∀ (i w : Nat), (params_of_builtin_args args')[i]? = some w →
        ∃ v, (params_of_builtin_args args)[i]? = some v := by
      intro i w hw
      have hi : i < (params_of_builtin_args args).length := by
        rw [← S.length]; exact (List.getElem?_eq_some_iff.1 hw).1
      exact ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨W, hWl, hWc⟩ := cover_operands context types c (params_of_builtin_args ra)
      (builtinConstraints ext).1 (params_of_builtin_args args') Comp hlen
      (by
        intro i w m hw hm
        obtain ⟨v, hv⟩ := hposA i w hw
        rw [hpa] at hv
        rcases pinApply_get _ _ i v hv with ⟨m', hm', rfl⟩ | ⟨hn', -⟩
        · rw [hm] at hm'
          cases hm'
          rw [← hpa] at hv
          rcases rlsf_pos hRLsF hinv hvals i _ w hv hw with ⟨-, rfl⟩ | ⟨hs, -⟩
          · rfl
          · exact absurd (D1Temps.machine_fixed h m) (h.nofix _ m hs)
        · exact absurd hm (hn' m))
      (by
        intro i w r hw hr hn' hcw
        obtain ⟨v, hv⟩ := hposA i w hw
        rw [hpa] at hv
        rcases pinApply_get _ _ i v hv with ⟨m', hm', -⟩ | ⟨-, hv'⟩
        · exact absurd hm' (hn' m')
        rw [List.getElem?_map, hr] at hv'
        simp only [Option.map_some, Option.some.injEq] at hv'
        subst hv'
        rw [← hpa] at hv
        obtain ⟨hl1, hl2, hl3⟩ := hleafA r (List.mem_of_getElem? hr)
        have hfu : (variableInfo F (use r)).fixed = none := by rw [hFO _ hl1]; exact hl2
        have hclu : registerClass (variableInfo F (use r)).type = registerClass (types r) := by
          rw [hFO _ hl1]; exact hl3
        have hwf : (variableInfo F w).fixed = none →
            nodeClass F (buildInterference cfg F L) w = c →
            registerClass (variableInfo F w).type = c := fun hf hcl => by
          rw [← nodeClass_unfixed hf (by rw [hcl]; exact hc2)]; exact hcl
        rcases rlsf_pos hRLsF hinv hvals i _ w hv hw with ⟨-, rfl⟩ | ⟨-, hcl, hw'⟩
        · rcases hcw.1 with ⟨r', hr', -⟩ | ⟨hf, -, hcl⟩
          · rw [hfu] at hr'; cases hr'
          · rw [← hclu]; exact hwf hf hcl
        · have hOw : (eliminateDeadCode initial L0).1.variables.size ≤ w := by
            rcases hw' with hw' | hw'
            · exact (hEf w (hE0 w hw')).1
            · rw [hV0] at hw'; omega
          have hfw := D1Temps.fresh_unfixed h hOw
          rcases hcw.1 with ⟨r', hr', -⟩ | ⟨-, -, hcl'⟩
          · rw [hfw] at hr'; cases hr'
          · rw [← hclu, ← reuseClass_unfixed' hfu, ← hwf hfw hcl', ← reuseClass_unfixed' hfw,
              reuseClass_pre (hF1 w (hlt1 w (List.mem_of_getElem? hw))),
              reuseClass_pre (hF1 (use r) (by have := S.size; rw [hV0] at this; omega)), hcl])
      (by
        intro i k w w' r hw hw' hr hr' hn1 hn2
        obtain ⟨v, hv⟩ := hposA i w hw
        obtain ⟨v', hv'⟩ := hposA k w' hw'
        have get : ∀ (l : Nat) (x : Nat), (params_of_builtin_args ra)[l]? = some r →
            (∀ m, (builtinConstraints ext).1[l]? ≠ some (some m)) →
            (params_of_builtin_args args)[l]? = some x → x = use r := by
          intro l x hl hnl hx'
          rw [hpa] at hx'
          rcases pinApply_get _ _ l x hx' with ⟨m', hm', -⟩ | ⟨-, hx''⟩
          · exact absurd hm' (hnl m')
          · rw [List.getElem?_map, hl] at hx''
            simp only [Option.map_some, Option.some.injEq] at hx''
            exact hx''.symm
        have e1 := get i v hr hn1 hv
        have e2 := get k v' hr' hn2 hv'
        subst e1 e2
        exact reload_functional hRLsF hinv hvals i k _ w w' hv hv' hw hw')
      (by
        intro m hm
        rcases hm.1 with ⟨r, hr, hcl, hres⟩ | ⟨hf, -⟩
        · rw [D1Temps.machine_fixed h m] at hr
          cases hr
          exact mem_registerPool hcl hres (hm.2 m rfl)
        · rw [D1Temps.machine_fixed h m] at hf; cases hf)
    obtain ⟨Wc, hWcl, hWcc⟩ := cover_clobbers_class context (destroyed_by_builtin ext) c
    have huW : u ∈ W := hWc u hua ⟨.inr ⟨hufix, h.mem.2.1, hcdef⟩,
      fun m he => absurd he (hmachu m)⟩
    have inWc : ∀ w, AsmClob ext w → BComp context F (buildInterference cfg F L) c w → w ∈ Wc := by
      rintro w ⟨text, sg, clob, rfl, m', hm', rfl⟩ hb
      rcases hb with ⟨r, hr, hcl, hres⟩ | ⟨hf, -⟩
      · rw [D1Temps.machine_fixed h m'] at hr
        cases hr
        exact hWcc m' hm' hcl hres
      · rw [D1Temps.machine_fixed h m'] at hf; cases hf
    refine d1_of_cover (W.erase u ++ Wc) ?_ ?_
    · intro rank w hadj hcomp
      rw [hcdef] at hcomp
      have hb := bcomp_of_competes hcomp
      have hwu : w ≠ u := by rintro rfl; exact hirr hadj
      rcases hcls w hadj hb with ⟨m, hm, rfl⟩ | ⟨⟨text, sg, clob, rfl, m', hm', hwm'⟩, m, rfl, hcl,
          hres⟩ | ⟨hw, hf, -⟩ | ⟨-, hcl, hv, hlive, hvs⟩
      · -- a pinned register is an operand or an inline-assembly clobber
        rcases hnb _ hadj with hw | ⟨hw, hnr⟩ | ⟨v, t, hvt, hv⟩ | hac
        · refine List.mem_append_left _ ((List.mem_erase_of_ne hwu).2 (hWc _ hw ⟨hb, ?_⟩))
          intro m' he
          rw [← machineIndex_inj he]
          exact constraints_fst_noFP0 ext m hm
        · exfalso
          have hd := FixedRanges.fixed_live_core h.types_ok h.init h.live0
            (.inr ⟨_, _, _, h.round_ok⟩) h.live hb0 hsplit rfl hx.segs (D1Temps.machine_fixed h m)
            (MemberOrigin.machine_lt h.init L0 m) hw
          cases hsw : spilled.contains (machineIndex m)
          · exact hnr (hsbk _ hd hsw)
          · exact h.nofix _ _ hsw (D1Temps.machine_fixed h m)
        · exfalso
          obtain ⟨v0, t', he, -, hs, -⟩ := hRc _ hvt
          cases he
          rw [← hv] at hs
          exact h.nofix _ _ hs (D1Temps.machine_fixed h m)
        · exact List.mem_append_right _ (inWc _ hac hb)
      · exact List.mem_append_right _ (inWc _ ⟨text, sg, clob, rfl, m', hm', hwm'⟩ hb)
      · refine List.mem_append_left _ ((List.mem_erase_of_ne hwu).2 (hWc _ hw ⟨hb, ?_⟩))
        intro m' he
        rw [he, D1Temps.machine_fixed h m'] at hf; cases hf
      · exact (hnoExtra w hcl hv hlive hvs).elim
    · have hfit := fits_strict_at h.fits hget hn hc01
      unfold BuiltinFitsStrict.strictDemand at hfit
      rw [← strictClobbered_eq] at hfit
      have hmax := Nat.le_max_left (operandDemand context types c (params_of_builtin_args ra)
        (builtinConstraints ext).1) (operandDemand context types c (params_of_builtin_res rr)
        (builtinConstraints ext).2)
      have hWpos := List.length_pos_of_mem huW
      rw [hcdef, List.length_append, List.length_erase_of_mem huW, hpoolEq]
      omega
  · -- few pushed equations: pinned registers, visible temporaries, the other fresh reloads
    simp only [not_or, Bool.not_eq_true] at hA
    obtain ⟨hcl, hne, hpl⟩ := hA
    have hb : SpillStep.blockTouches (eliminateDeadCode initial L0).1 j = false := by
      cases hbt : SpillStep.blockTouches (eliminateDeadCode initial L0).1 j
      · rfl
      · rw [hsE, hbt] at hne; simp at hne
    rw [hb] at ht0e ht0v hsE
    simp only [SpillStep.clearIf_false] at ht0e ht0v hsE
    subst hsE
    have hsimple := h.simple pc ext ra rr sN hget
    obtain ⟨P, hP, hPl⟩ := fresh_pushed (s := s) hcl ht0v ht0e hRLsF hSB heqE
      (by
        cases rr with
        | BR x =>
            obtain ⟨v, rfl⟩ := hBR x rfl
            exact .inr ⟨v, rfl, by have := hJV v (by simp [instrVars, params_of_builtin_res]); omega⟩
        | BR_none => exact .inl (hBRn rfl)
        | BR_splitlong _ _ => exact hsimple.elim)
      (fun e he => hEL e he (h.eqs_fresh e he))
      (by rw [← hV0]; exact hvals)
    have huP : u ∈ P := hP u hua (by rw [ht0v]; exact hVu)
    refine d1_of_cover (pinW ext ++ SpillExpansion.temps (SpillExpansion.vis
      (SpillTraversal.roundAge round) (.builtin ext args res) s.equations) ++ P.erase u) ?_ ?_
    · intro rank w hadj hcomp
      rw [hcdef] at hcomp
      have hb' := bcomp_of_competes hcomp
      have hwu : w ≠ u := by rintro rfl; exact hirr hadj
      rcases hcls w hadj hb' with ⟨m, hm, rfl⟩ | ⟨⟨text, sg, clob, rfl, -⟩, -⟩ | ⟨hw, -, hOw⟩ |
          ⟨-, -, hv, -⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_pinW hm))
      · simp [clearsAroundBuiltin] at hcl
      · rcases S.res w hw with ⟨h1, -⟩ | h1 | h1
        · have := hJV w (by simp [instrVars, h1]); omega
        · exact List.mem_append_left _ (List.mem_append_right _ (hE0 w h1))
        · exact List.mem_append_right _ ((List.mem_erase_of_ne hwu).2 (hP w hw h1.1))
      · exact List.mem_append_left _ (List.mem_append_right _ hv)
    · have := pinW_length ext
      have := D1Lsc.temps_vis_length (SpillTraversal.roundAge round) (.builtin ext args res)
        s.equations
      have hPpos := List.length_pos_of_mem huP
      rw [hcdef]
      simp only [List.length_append, List.length_erase_of_mem huP]
      omega

end

end CompCert4Lean.Allocator.Complete.D1Builtin
