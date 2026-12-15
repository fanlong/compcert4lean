import CompCert4Lean.X86.Asmgen
import CompCert4Lean.Allocator.Complete.AsmgenUnfold
import CompCert4Lean.Backend.Asmgenproof0

/-!
# Every `Pbuiltin` comes from an `Mbuiltin`

Asmgen emits a `Pbuiltin` only for a Mach `Mbuiltin`, with the same external
function and with arguments and result mapped through `preg_of`. All other
translations (`transl_op`, `transl_cond`, `transl_load`, ...) only prepend
non-builtin instructions to their continuation.

`SubB k c` says every builtin of `c` is already in `k`. The proofs follow the
`tail_nolabel` proofs of `X86/Asmgenproof.lean`.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenBuiltins

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.X86.Asm
open CompCert4Lean.X86.Asmgen

abbrev Code := List CompCert4Lean.X86.Asm.instruction

def isBuiltin : CompCert4Lean.X86.Asm.instruction → Bool
  | .Pbuiltin .. => true
  | _ => false

/-- Every builtin of `c` is in `k`. -/
def SubB (k c : Code) : Prop := ∀ i ∈ c, isBuiltin i = true → i ∈ k

theorem subB_refl (k : Code) : SubB k k := fun _ h _ => h

theorem subB_cons {k c : Code} {i : CompCert4Lean.X86.Asm.instruction}
    (hi : isBuiltin i = false) (h : SubB k c) : SubB k (i :: c) := by
  intro j hj hb
  rcases List.mem_cons.mp hj with rfl | hj
  · rw [hi] at hb; cases hb
  · exact h j hj hb

theorem subB_trans {k k' c : Code} (h1 : SubB k k') (h2 : SubB k' c) : SubB k c :=
  fun i hi hb => h1 i (h2 i hi hb) hb

theorem subB_if (p : Bool) {k c₁ c₂ : Code} (h₁ : SubB k c₁) (h₂ : SubB k c₂) :
    SubB k (if p then c₁ else c₂) := by
  cases p <;> simpa

theorem isBuiltin_floatcomp (c r1 r2) : isBuiltin (floatcomp c r1 r2) = false := by
  cases c <;> rfl

theorem isBuiltin_floatcomp32 (c r1 r2) : isBuiltin (floatcomp32 c r1 r2) = false := by
  cases c <;> rfl

private theorem op_bind {α : Type} {x : res α} {f : α → res Code} {k c : Code}
    (h : CompCert4Lean.Common.Errors.bind x f = .OK c)
    (hf : ∀ a, f a = .OK c → SubB k c) : SubB k c := by
  cases x with
  | Error msg => cases h
  | OK a => exact hf a h

private theorem op_assert {x y : CompCert4Lean.X86.Machregs.mreg} {r : res Code} {k c : Code}
    (h : (match CompCert4Lean.Backend.Mach.RegEq.eq x y with
      | .left _ => r
      | .right _ => assertion_failed) = .OK c)
    (hr : r = .OK c → SubB k c) : SubB k c := by
  cases heq : CompCert4Lean.Backend.Mach.RegEq.eq x y with
  | left _ =>
      rw [heq] at h
      exact hr h
  | right _ =>
      rw [heq] at h
      cases h

private theorem op_ok {k c c' : Code} (h : (res.OK c' : res Code) = .OK c)
    (hc : SubB k c') : SubB k c := by
  cases h
  exact hc

theorem mk_setcc_base_sub (xc : extcond) (rd) (k : Code) : SubB k (mk_setcc_base xc rd k) := by
  cases xc <;> simp only [mk_setcc_base]
  all_goals
    repeat first
      | exact subB_refl _
      | (refine subB_cons rfl ?_)
      | apply subB_if
      | split

theorem mk_setcc_sub (xc : extcond) (rd) (k : Code) : SubB k (mk_setcc xc rd k) := by
  unfold mk_setcc
  split
  · exact mk_setcc_base_sub _ _ _
  · exact subB_trans (subB_cons rfl (subB_refl k)) (mk_setcc_base_sub _ _ _)

theorem mk_jcc_sub (xc : extcond) (lbl) (k : Code) : SubB k (mk_jcc xc lbl k) := by
  cases xc <;> simp only [mk_jcc]
  all_goals
    repeat first
      | exact subB_refl _
      | (refine subB_cons rfl ?_)

theorem mk_sel_sub (xc : extcond) (rd r2) (k c : Code) (h : mk_sel xc rd r2 k = .OK c) :
    SubB k c := by
  cases xc <;> simp only [mk_sel] at h <;> cases h
  all_goals
    repeat first
      | exact subB_refl _
      | (refine subB_cons rfl ?_)

set_option hygiene false in
/-- The generic closer: peel binds, assertions and matches, then cons
non-builtin instructions onto the continuation. -/
macro "subb_tac" : tactic => `(tactic| (
  repeat first
    | exact subB_refl _
    | (simp only [bindRes_eq, pure_eq] at h)
    | (apply op_ok h; clear h)
    | (apply op_bind h; clear h; intro _ h)
    | (apply op_assert h; clear h; intro h)
    | (refine subB_cons rfl ?_)
    | (refine subB_cons (isBuiltin_floatcomp _ _ _) ?_)
    | (refine subB_cons (isBuiltin_floatcomp32 _ _ _) ?_)
    | apply subB_if
    | contradiction
    | split at h
    | split))

set_option maxHeartbeats 4000000 in
theorem transl_cond_sub (cond : CompCert4Lean.X86.Op.condition) (args) (k c : Code)
    (h : transl_cond cond args k = .OK c) : SubB k c := by
  cases cond
  all_goals rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
  all_goals delta transl_cond at h
  all_goals dsimp only at h
  all_goals subb_tac

private theorem op_cond {cond : CompCert4Lean.X86.Op.condition} {args} {k k' c : Code}
    (h : transl_cond cond args k' = .OK c) (hk : SubB k k') : SubB k c :=
  subB_trans hk (transl_cond_sub cond args k' c h)

theorem transl_sel_sub (cond : CompCert4Lean.X86.Op.condition) (args) (rd r2) (k c : Code)
    (h : transl_sel cond args rd r2 k = .OK c) : SubB k c := by
  unfold transl_sel at h
  split at h
  · apply op_ok h
    exact subB_cons rfl (subB_refl k)
  · change CompCert4Lean.Common.Errors.bind
      (mk_sel (testcond_for_condition cond) rd r2 k)
      (fun k' => transl_cond cond args k') = .OK c at h
    obtain ⟨k', hk', h'⟩ := bind_inversion _ _ _ _ _ h
    exact op_cond h' (mk_sel_sub _ rd r2 k k' hk')

set_option maxHeartbeats 8000000 in
theorem transl_op_sub (op : CompCert4Lean.X86.Op.operation) (args) (dst) (k c : Code)
    (h : transl_op op args dst k = .OK c) : SubB k c := by
  cases op
  all_goals rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
  all_goals delta transl_op at h
  all_goals dsimp only at h
  all_goals
    repeat first
      | exact subB_refl _
      | exact mk_setcc_sub _ _ _
      | (with_reducible exact transl_sel_sub _ _ _ _ _ _ h)
      | (with_reducible apply op_cond h; clear h)
      | (simp only [bindRes_eq, pure_eq] at h)
      | (apply op_ok h; clear h)
      | (apply op_bind h; clear h; intro _ h)
      | (apply op_assert h; clear h; intro h)
      | (refine subB_cons rfl ?_)
      | apply subB_if
      | contradiction
      | unfold mk_mov at h
      | unfold mk_shrximm at h
      | unfold mk_shrxlimm at h
      | unfold mk_intconv at h
      | split at h
      | split

theorem loadind_sub (base ofs ty dst) (k c : Code) (h : loadind base ofs ty dst k = .OK c) :
    SubB k c := by
  unfold loadind at h
  dsimp only at h
  generalize preg_of dst = p at h
  cases ty <;> cases p <;> subb_tac

theorem storeind_sub (src base ofs ty) (k c : Code) (h : storeind src base ofs ty k = .OK c) :
    SubB k c := by
  unfold storeind at h
  dsimp only at h
  generalize preg_of src = p at h
  cases ty <;> cases p <;> subb_tac

theorem transl_load_sub (chunk addr args dst) (k c : Code)
    (h : transl_load chunk addr args dst k = .OK c) : SubB k c := by
  unfold transl_load at h
  simp only [bindRes_eq] at h
  apply op_bind h; clear h; intro _ h
  cases chunk <;> subb_tac

theorem transl_store_sub (chunk addr args src) (k c : Code)
    (h : transl_store chunk addr args src k = .OK c) : SubB k c := by
  unfold transl_store at h
  simp only [bindRes_eq] at h
  apply op_bind h; clear h; intro _ h
  cases chunk
  all_goals repeat first
    | exact subB_refl _
    | (simp only [bindRes_eq, pure_eq] at h)
    | (simp only [bindRes_eq, pure_eq] at h)
    | (apply op_ok h; clear h)
    | (apply op_bind h; clear h; intro _ h)
    | (refine subB_cons rfl ?_)
    | contradiction
    | unfold mk_storebyte at h
    | split at h
    | split

/-- A Mach instruction other than `Mbuiltin` adds no builtin. -/
theorem transl_instr_sub (f) (i : CompCert4Lean.Backend.Mach.instruction) (ep) (k c : Code)
    (hi : ∀ ef args res, i ≠ .Mbuiltin ef args res)
    (h : transl_instr f i ep k = .OK c) : SubB k c := by
  cases i with
  | Mgetstack ofs ty dst => exact loadind_sub _ _ _ _ _ _ h
  | Msetstack src ofs ty => exact storeind_sub _ _ _ _ _ _ h
  | Mgetparam ofs ty dst =>
      cases ep with
      | false =>
          change CompCert4Lean.Common.Errors.bind (loadind .RAX ofs ty dst k)
            (fun k1 => loadind .RSP f.fn_link_ofs
              CompCert4Lean.Common.AST.Tptr .AX k1) = .OK c at h
          obtain ⟨k1, h1, h2⟩ := bind_inversion _ _ _ _ _ h
          exact subB_trans (loadind_sub _ _ _ _ _ _ h1) (loadind_sub _ _ _ _ _ _ h2)
      | true => exact loadind_sub _ _ _ _ _ _ h
  | Mop op args dst => exact transl_op_sub _ _ _ _ _ h
  | Mload chunk addr args dst => exact transl_load_sub _ _ _ _ _ _ h
  | Mstore chunk addr args src => exact transl_store_sub _ _ _ _ _ _ h
  | Mcond cond args lbl =>
      exact subB_trans (mk_jcc_sub _ _ _) (transl_cond_sub _ _ _ _ h)
  | Mbuiltin ef args res => exact absurd rfl (hi ef args res)
  | Mlabel _ | Mgoto _ | Mjumptable _ _ | Mreturn | Mcall _ _ | Mtailcall _ _ =>
      dsimp only [transl_instr] at h
      subb_tac

/-- Every builtin Asmgen emits for a Mach code comes from an `Mbuiltin` of it. -/
theorem transl_code_builtins (f) :
    ∀ (il : List CompCert4Lean.Backend.Mach.instruction) (ep : Bool) (c : Code), transl_code f il ep = .OK c →
      ∀ ef args res, CompCert4Lean.X86.Asm.instruction.Pbuiltin ef args res ∈ c →
        ∃ margs mres, CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈ il ∧
          args = margs.map (map_builtin_arg preg_of) ∧ res = map_builtin_res preg_of mres
  | [], ep, c, h, ef, args, res, hm => by
      simp only [transl_code] at h
      cases h
      cases hm
  | i :: il, ep, c, h, ef, args, res, hm => by
      simp only [transl_code, bindRes_eq] at h
      obtain ⟨k, hk, hi⟩ := bind_inversion _ _ _ _ _ h
      have ih := transl_code_builtins f il _ k hk
      by_cases hb : ∃ ef' args' res', i = .Mbuiltin ef' args' res'
      · obtain ⟨ef', args', res', rfl⟩ := hb
        simp only [transl_instr, pure_eq] at hi
        cases hi
        rcases List.mem_cons.mp hm with he | hm
        · cases he
          exact ⟨args', res', List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨margs, mres, hin, h1, h2⟩ := ih ef args res hm
          exact ⟨margs, mres, List.mem_cons_of_mem _ hin, h1, h2⟩
      · have hsub := transl_instr_sub f i ep k c
          (fun ef' args' res' he => hb ⟨ef', args', res', he⟩) hi
        obtain ⟨margs, mres, hin, h1, h2⟩ := ih ef args res (hsub _ hm rfl)
        exact ⟨margs, mres, List.mem_cons_of_mem _ hin, h1, h2⟩

/-- Every builtin of an Asm function comes from an `Mbuiltin` of the Mach
function it was generated from. -/
theorem transf_function_builtins (f : CompCert4Lean.Backend.Mach.function)
    (tf : CompCert4Lean.X86.Asm.function) (h : transf_function f = .OK tf) :
    tf.fn_sig = f.fn_sig ∧
    ∀ ef args res, CompCert4Lean.X86.Asm.instruction.Pbuiltin ef args res ∈
        (show List CompCert4Lean.X86.Asm.instruction from tf.fn_code) →
      ∃ margs mres, CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈
        (show List CompCert4Lean.Backend.Mach.instruction from f.fn_code) ∧
        args = margs.map (map_builtin_arg preg_of) ∧ res = map_builtin_res preg_of mres := by
  simp only [transf_function, bindRes_eq] at h
  obtain ⟨tf0, h0, h1⟩ := bind_inversion _ _ _ _ _ h
  have htf : tf = tf0 := by
    split at h1
    · cases h1
    · simp [pure_eq] at h1; exact h1.symm
  subst htf
  simp only [transl_function, bindRes_eq] at h0
  obtain ⟨c, hc, h2⟩ := bind_inversion _ _ _ _ _ h0
  simp [pure_eq] at h2
  subst h2
  rw [CompCert4Lean.Backend.Asmgenproof0.transl_code'_transl_code] at hc
  refine ⟨rfl, ?_⟩
  intro ef args res hm
  rcases List.mem_cons.mp hm with he | hm
  · cases he
  · exact transl_code_builtins f _ _ c hc ef args res hm

end CompCert4Lean.Allocator.Complete.AsmgenBuiltins
