import CompCert4Lean.Allocator.Complete.BridgeShapes
import CompCert4Lean.Allocator.Complete.AsmgenBuiltins
import CompCert4Lean.Backend.Stackingproof

/-!
# The bridge's builtin check, stated on Linear code

Stacking turns each `Lbuiltin ef args res` into
`Mbuiltin ef (args.map (transl_builtin_arg fe)) res` and adds no other builtin.
Asmgen turns each `Mbuiltin` into a `Pbuiltin` through `preg_of` and adds no
other builtin (`AsmgenBuiltins.transf_function_builtins`). Stacking changes
only stack offsets, which the bridge's check ignores (`builtinCompatible_eraseOfs`).
So the check on the Asm function follows from a check on the Linear
function's builtins, taken on their offset-free shapes `ltlShape`.
-/

namespace CompCert4Lean.Allocator.Complete.BridgeLinear

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Asm
open CompCert4Lean.Allocator.Complete.BridgeCompat

private abbrev Ptrofs0 := CompCert4Lean.Lib.Integers.Ptrofs.zero

/-- The operand Asm will see, with stack offsets erased. -/
def ltlShape : builtin_arg loc → Arg
  | .BA (.R r) => .BA (preg_of r)
  | .BA (.S .Local _ ty) => .BA_loadstack (chunk_of_type ty) Ptrofs0
  | .BA (.S _ _ _) => .BA_int CompCert4Lean.Lib.Integers.Int.zero
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk _ => .BA_loadstack chunk Ptrofs0
  | .BA_addrstack _ => .BA_addrstack Ptrofs0
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo => .BA_splitlong (ltlShape hi) (ltlShape lo)
  | .BA_addptr a1 a2 => .BA_addptr (ltlShape a1) (ltlShape a2)

theorem eraseOfs_transl (fe) : ∀ (a : builtin_arg loc),
    eraseOfs (map_builtin_arg preg_of (CompCert4Lean.Backend.Stacking.transl_builtin_arg fe a)) =
      ltlShape a
  | .BA (.R r) | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => rfl
  | .BA (.S sl _ _) => by cases sl <;> rfl
  | .BA_splitlong hi lo | .BA_addptr hi lo => by
      simp only [CompCert4Lean.Backend.Stacking.transl_builtin_arg, map_builtin_arg, eraseOfs,
        ltlShape, eraseOfs_transl fe hi, eraseOfs_transl fe lo]

/-! ## Stacking's builtins -/

abbrev MCode := List CompCert4Lean.Backend.Mach.instruction

theorem mem_save_callee_save_rec (ef margs mres) : ∀ (rl : List CompCert4Lean.X86.Machregs.mreg)
    ofs (k : MCode), CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈
      (show MCode from CompCert4Lean.Backend.Stacking.save_callee_save_rec rl ofs k) →
      CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈ k
  | [], _, _, h => h
  | r :: rl, ofs, k, h => by
      simp only [CompCert4Lean.Backend.Stacking.save_callee_save_rec] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact mem_save_callee_save_rec ef margs mres rl _ k h

theorem mem_restore_callee_save_rec (ef margs mres) :
    ∀ (rl : List CompCert4Lean.X86.Machregs.mreg) ofs (k : MCode),
      CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈
        (show MCode from CompCert4Lean.Backend.Stacking.restore_callee_save_rec rl ofs k) →
      CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈ k
  | [], _, _, h => h
  | r :: rl, ofs, k, h => by
      simp only [CompCert4Lean.Backend.Stacking.restore_callee_save_rec] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact mem_restore_callee_save_rec ef margs mres rl _ k h

/-- Every builtin of Stacking's code comes from a builtin of the Linear code. -/
theorem mem_transl_code (cfg fe ef margs mres) :
    ∀ (il : List CompCert4Lean.Backend.Linear.instruction),
      CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈
        (show MCode from CompCert4Lean.Backend.Stacking.transl_code cfg fe il) →
      ∃ args, CompCert4Lean.Backend.Linear.instruction.Lbuiltin ef args mres ∈ il ∧
        margs = args.map (CompCert4Lean.Backend.Stacking.transl_builtin_arg fe)
  | [], h => by
      simp only [CompCert4Lean.Backend.Stacking.transl_code,
        CompCert4Lean.Lib.Coqlib.list_fold_right, List.reverse_nil] at h
      cases h
  | i :: il, h => by
      rw [CompCert4Lean.Backend.Stackingproof.transl_code_eq] at h
      have tail : ∀ {k : MCode}, CompCert4Lean.Backend.Mach.instruction.Mbuiltin ef margs mres ∈ k →
          k = CompCert4Lean.Backend.Stacking.transl_code cfg fe il →
          ∃ args, CompCert4Lean.Backend.Linear.instruction.Lbuiltin ef args mres ∈ i :: il ∧
            margs = args.map (CompCert4Lean.Backend.Stacking.transl_builtin_arg fe) := by
        intro k hk e
        subst e
        obtain ⟨args, h1, h2⟩ := mem_transl_code cfg fe ef margs mres il hk
        exact ⟨args, List.mem_cons_of_mem _ h1, h2⟩
      cases i with
      | Lgetstack sl _ _ _ =>
          cases sl <;> simp only [CompCert4Lean.Backend.Stacking.transl_instr] at h <;>
            rcases List.mem_cons.mp h with h | h <;> first | cases h | exact tail h rfl
      | Lsetstack _ sl _ _ =>
          cases sl <;> simp only [CompCert4Lean.Backend.Stacking.transl_instr] at h
          all_goals first
            | exact tail h rfl
            | (rcases List.mem_cons.mp h with h | h <;> first | cases h | exact tail h rfl)
      | Ltailcall sig ros =>
          simp only [CompCert4Lean.Backend.Stacking.transl_instr,
            CompCert4Lean.Backend.Stacking.restore_callee_save] at h
          have h := mem_restore_callee_save_rec ef margs mres _ _ _ h
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact tail h rfl
      | Lreturn =>
          simp only [CompCert4Lean.Backend.Stacking.transl_instr,
            CompCert4Lean.Backend.Stacking.restore_callee_save] at h
          have h := mem_restore_callee_save_rec ef margs mres _ _ _ h
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact tail h rfl
      | Lbuiltin ef' args res =>
          simp only [CompCert4Lean.Backend.Stacking.transl_instr] at h
          rcases List.mem_cons.mp h with h | h
          · cases h
            exact ⟨args, List.mem_cons_self .., rfl⟩
          · exact tail h rfl
      | _ =>
          simp only [CompCert4Lean.Backend.Stacking.transl_instr] at h
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact tail h rfl

/-! ## The check on Linear -/

/-- The bridge's builtin check on a Linear function, on offset-free shapes. -/
def LinearBuiltinsOK (f : CompCert4Lean.Backend.Linear.function) : Prop :=
  ∀ ef args res, CompCert4Lean.Backend.Linear.instruction.Lbuiltin ef args res ∈
      (show List CompCert4Lean.Backend.Linear.instruction from f.fn_code) →
    builtinCompatible f.fn_sig.sig_cc.cc_vararg.isSome ef (args.map ltlShape)
      (map_builtin_res preg_of res) = true

theorem map_ltlShape (fe) (args : List (builtin_arg loc)) :
    ((args.map (CompCert4Lean.Backend.Stacking.transl_builtin_arg fe)).map
        (map_builtin_arg preg_of)).map eraseOfs = args.map ltlShape := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp only [List.map, eraseOfs_transl, ← ih]

/-- Stacking then Asmgen produce a function the bridge accepts when the
Linear function's builtins pass the check on their shapes. -/
theorem asmFunctionCompatible_of_linear (cfg) (f : CompCert4Lean.Backend.Linear.function)
    (mf : CompCert4Lean.Backend.Mach.function) (tf : CompCert4Lean.X86.Asm.function)
    (hs : CompCert4Lean.Backend.Stacking.transf_function cfg f = .OK mf)
    (ha : CompCert4Lean.X86.Asmgen.transf_function mf = .OK tf)
    (hf : LinearBuiltinsOK f) : asmFunctionCompatible tf = true := by
  obtain ⟨hsig, hb⟩ := AsmgenBuiltins.transf_function_builtins mf tf ha
  have hmf : mf.fn_sig = f.fn_sig ∧ ∃ fe, mf.fn_code =
      CompCert4Lean.Backend.Stacking.save_callee_save fe
        (CompCert4Lean.Backend.Stacking.transl_code cfg fe f.fn_code) := by
    unfold CompCert4Lean.Backend.Stacking.transf_function at hs
    dsimp only at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs
      · cases hs
        exact ⟨rfl, _, rfl⟩
  obtain ⟨hsig', fe, hcode⟩ := hmf
  unfold asmFunctionCompatible
  apply List.all_eq_true.mpr
  intro x hx
  split
  · rename_i ef args res
    obtain ⟨margs, mres, hin, rfl, rfl⟩ := hb ef args res hx
    rw [hcode] at hin
    have hin := mem_save_callee_save_rec ef margs mres _ _ _ hin
    obtain ⟨largs, hl, rfl⟩ := mem_transl_code cfg fe ef margs mres _ hin
    rw [hsig, hsig', ← builtinCompatible_eraseOfs, map_ltlShape]
    exact hf ef largs mres hl
  · rfl

end CompCert4Lean.Allocator.Complete.BridgeLinear
