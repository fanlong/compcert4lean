import CompCert4Lean.Allocator.Complete.BridgeCompat

/-!
# The bridge's builtin check ignores stack offsets

`builtinCompatible` looks at the registers and the shape of builtin
operands, never at the offset of a `BA_loadstack` or `BA_addrstack`.
`eraseOfs` sets those offsets to zero; the check gives the same answer on the
erased operands (`builtinCompatible_eraseOfs`). Stacking only changes such
offsets, so the check can be stated on LTL operands.
-/

namespace CompCert4Lean.Allocator.Complete.BridgeCompat

open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Asm

def eraseOfs : Arg → Arg
  | .BA_loadstack chunk _ => .BA_loadstack chunk CompCert4Lean.Lib.Integers.Ptrofs.zero
  | .BA_addrstack _ => .BA_addrstack CompCert4Lean.Lib.Integers.Ptrofs.zero
  | .BA_splitlong a b => .BA_splitlong (eraseOfs a) (eraseOfs b)
  | .BA_addptr a b => .BA_addptr (eraseOfs a) (eraseOfs b)
  | a => a

attribute [local simp] eraseOfs

theorem supportedAddressArg_eraseOfs (a : Arg) :
    supportedAddressArg (eraseOfs a) = supportedAddressArg a := by
  cases a with
  | BA_addptr x y =>
      cases x <;> simp [supportedAddressArg]
      all_goals first
        | (rename_i p; cases p <;> cases y <;> simp [supportedAddressArg])
        | skip
  | _ => simp [supportedAddressArg]

theorem addressMentions_eraseOfs (r) (a : Arg) :
    addressMentions r (eraseOfs a) = addressMentions r a := by
  cases a with
  | BA_addptr x y =>
      cases x <;> simp [addressMentions]
      all_goals first
        | (rename_i p; cases p <;> simp [addressMentions])
        | skip
  | _ => simp [addressMentions]

theorem addressIsExact_eraseOfs (r) (a : Arg) :
    addressIsExact r (eraseOfs a) = addressIsExact r a := by
  cases a <;> simp [addressIsExact]

theorem supportedAnnotationArg_eraseOfs : ∀ (a : Arg),
    supportedAnnotationArg (eraseOfs a) = supportedAnnotationArg a
  | .BA_splitlong a b | .BA_addptr a b => by
      simp [supportedAnnotationArg, supportedAnnotationArg_eraseOfs a,
        supportedAnnotationArg_eraseOfs b]
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      simp [supportedAnnotationArg]

theorem argumentRegisters_eraseOfs : ∀ (a : Arg),
    argumentRegisters (eraseOfs a) = argumentRegisters a
  | .BA_splitlong a b | .BA_addptr a b => by
      simp [argumentRegisters, argumentRegisters_eraseOfs a, argumentRegisters_eraseOfs b]
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      simp [argumentRegisters]

/-- No stack operand anywhere. -/
def stackFree : Arg → Bool
  | .BA_loadstack .. | .BA_addrstack _ => false
  | .BA_splitlong a b | .BA_addptr a b => stackFree a && stackFree b
  | _ => true

theorem eraseOfs_of_stackFree : ∀ (a : Arg), stackFree a = true → eraseOfs a = a
  | .BA_splitlong a b, h | .BA_addptr a b, h => by
      simp only [stackFree, Bool.and_eq_true] at h
      simp [eraseOfs_of_stackFree a h.1, eraseOfs_of_stackFree b h.2]
  | .BA_loadstack .., h | .BA_addrstack _, h => by simp [stackFree] at h
  | .BA _, _ | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _
  | .BA_loadglobal _ _ _, _ | .BA_addrglobal _ _, _ => rfl

theorem stackFree_eraseOfs : ∀ (a : Arg), stackFree (eraseOfs a) = stackFree a
  | .BA_splitlong a b | .BA_addptr a b => by
      simp [stackFree, stackFree_eraseOfs a, stackFree_eraseOfs b]
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => rfl

theorem map_eraseOfs_of_stackFree (args : List Arg) (h : args.all stackFree = true) :
    args.map eraseOfs = args := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [eraseOfs_of_stackFree a h.1, ih h.2]

set_option maxHeartbeats 2000000 in
/-- Every operand list the inline-builtin clause accepts is stack-free. -/
theorem stackFree_of_supportedInline (name) (args : List Arg) (res : Res)
    (h : supportedInline name args res = true) : args.all stackFree = true := by
  simp only [supportedInline, Bool.or_eq_true, Bool.and_eq_true] at h
  repeat rcases h with h | h
  all_goals
    obtain ⟨_, h⟩ := h
    first | (split at h <;> simp_all [stackFree]) | simp_all [stackFree] | (cases args <;> simp_all [stackFree])

/-- Lifting a check that only accepts stack-free operands. -/
theorem eraseOfs_invariant (g : List Arg → Bool)
    (hg : ∀ args, g args = true → args.all stackFree = true) (args : List Arg) :
    g (args.map eraseOfs) = g args := by
  by_cases hs : args.all stackFree = true
  · rw [map_eraseOfs_of_stackFree args hs]
  · have hs' : (args.map eraseOfs).all stackFree = false := by
      simpa [List.all_map, Function.comp_def, stackFree_eraseOfs] using hs
    cases h1 : g args
    · cases h2 : g (args.map eraseOfs)
      · rfl
      · have := hg _ h2; rw [hs'] at this; cases this
    · exact absurd (hg _ h1) hs

theorem supportedInline_eraseOfs (name) (args : List Arg) (res : Res) :
    supportedInline name (args.map eraseOfs) res = supportedInline name args res :=
  eraseOfs_invariant (fun a => supportedInline name a res)
    (fun a h => stackFree_of_supportedInline name a res h) args

theorem flatMap_argumentRegisters_eraseOfs (args : List Arg) :
    (args.map eraseOfs).flatMap argumentRegisters = args.flatMap argumentRegisters := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp [argumentRegisters_eraseOfs, ih]

theorem all_supportedAnnotationArg_eraseOfs (args : List Arg) :
    (args.map eraseOfs).all supportedAnnotationArg = args.all supportedAnnotationArg := by
  simp [List.all_map, Function.comp_def, supportedAnnotationArg_eraseOfs]

/-- A single register operand is its own erasure, and only it erases to one. -/
theorem eraseOfs_eq_BA {a : Arg} {r} : eraseOfs a = .BA r ↔ a = .BA r := by
  cases a <;> simp

set_option maxHeartbeats 4000000 in
/-- The bridge's builtin check does not look at stack offsets. -/
theorem builtinCompatible_eraseOfs (variadic : Bool) (ef : external_function) (args : List Arg)
    (res : Res) :
    builtinCompatible variadic ef (args.map eraseOfs) res =
      builtinCompatible variadic ef args res := by
  unfold builtinCompatible
  rw [flatMap_argumentRegisters_eraseOfs]
  cases ef
  case EF_builtin name sg =>
    dsimp only
    split
    · rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [List.map]
      all_goals first | rfl | (cases res <;> rfl) |
        (cases a <;> (try rename_i x; try cases x) <;> cases res <;> rfl)
    · rw [supportedInline_eraseOfs]
  case EF_annot => simp only [all_supportedAnnotationArg_eraseOfs]
  case EF_debug => simp only [all_supportedAnnotationArg_eraseOfs]
  case EF_inline_asm => simp only [all_supportedAnnotationArg_eraseOfs]
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try rfl
    all_goals cases res <;> try rfl
    all_goals try simp only [List.map, supportedAddressArg_eraseOfs, addressMentions_eraseOfs,
      addressIsExact_eraseOfs]
    all_goals first
      | done
      | rfl
      | (simp only [eraseOfs]; done)
      | (cases a <;> simp only [eraseOfs]; done)
      | (cases b <;> simp only [eraseOfs]; done)
      | (cases b <;> (try rename_i p q; cases p <;> cases q) <;> simp only [eraseOfs]; done)

end CompCert4Lean.Allocator.Complete.BridgeCompat
