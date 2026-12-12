import CompCert4Lean.Allocator.D1BuiltinWindow
import CompCert4Lean.Allocator.D1BuiltinNbrs
import CompCert4Lean.Allocator.D1BuiltinLeaves
import CompCert4Lean.Allocator.D1BuiltinCount
import CompCert4Lean.Allocator.D1Lsc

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

namespace CompCert4Lean.Allocator.D1Builtin

open CompCert4Lean.Allocator SegShapes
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

end CompCert4Lean.Allocator.D1Builtin
