import CompCert4Lean.Allocator.CallKeysProof
import CompCert4Lean.Allocator.KeyFinishProof
import CompCert4Lean.Allocator.SpillPreserve
import CompCert4Lean.Allocator.EntryBlockProof
import CompCert4Lean.Allocator.EntryLiveRoots

set_option autoImplicit false

/-!
# The call shapes of the final round (`KeyFinish.CallShapes`)

`callShapes`: the core of a call, tail-call or builtin block of the final round has its RTL
instruction's shape. `makeBlock` builds it so; dead-code elimination keeps calls and builtins
(debug annotations lose operands only); spilling renames variables only (`shape`).
-/

namespace CompCert4Lean.Allocator.CallShapesProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator KeyFinish CallPremises SpillPreserve XTLFixed
open CompCert4Lean.Config (CompilerConfig)

/-! ## Instructions without a call shape -/

/-- Calls, tail calls and builtins. -/
def IsCallX : XInstruction → Prop
  | .call .. | .tailcall .. | .builtin .. => True
  | _ => False

theorem callShape_of_not {ins : RTL.instruction} {y : XInstruction} (h : ¬ IsCallX y) :
    CallShape ins y := by
  cases y <;> simp only [IsCallX, not_true_eq_false] at h <;> cases ins <;> trivial

theorem callShape_nonCall {ins : RTL.instruction} (h : ¬ CallLike ins) (y : XInstruction) :
    CallShape ins y := by
  cases ins <;> simp only [CallLike, not_true_eq_false] at h <;> cases y <;> trivial

theorem helpers (ins : RTL.instruction) : Helpers (CallShape ins) :=
  fun _ _ => ⟨callShape_of_not id, callShape_of_not id, callShape_of_not id⟩

/-! ## Shapes up to renaming -/

def tgtZ : Sum Nat ident → Sum Nat ident
  | .inl _ => .inl 0
  | .inr id => .inr id

def argZ (a : builtin_arg Nat) : builtin_arg Nat := map_builtin_arg (fun _ => 0) a

def resZ (r : builtin_res Nat) : builtin_res Nat := map_builtin_res (fun _ => 0) r

/-- An instruction up to the variables spilling renames; finer than `SpillPreserve.erase` on
calls, tail calls and builtins. -/
def shape : XInstruction → XInstruction
  | .call sg tgt args res => .call sg (tgtZ tgt) args res
  | .tailcall sg tgt args => .tailcall sg (tgtZ tgt) args
  | .builtin e args res => .builtin e (args.map argZ) (resZ res)
  | x => erase x

theorem shape_of_erase {x y : XInstruction} (hx : ¬ IsCallX x) (h : erase y = erase x) :
    shape y = shape x := by
  cases x <;> simp only [IsCallX, not_true_eq_false] at hx <;> cases y <;>
    simp_all [erase, shape]

theorem map_map_arg {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ a : builtin_arg α, map_builtin_arg g (map_builtin_arg f a) = map_builtin_arg (g ∘ f) a := by
  intro a
  induction a <;> simp_all [map_builtin_arg]

theorem eraseArg_of_argZ {a b : builtin_arg Nat} (h : argZ a = argZ b) : eraseArg a = eraseArg b := by
  have ha : eraseArg a = map_builtin_arg (fun _ => ()) (argZ a) := by
    unfold eraseArg argZ; rw [map_map_arg]
  have hb : eraseArg b = map_builtin_arg (fun _ => ()) (argZ b) := by
    unfold eraseArg argZ; rw [map_map_arg]
  rw [ha, hb, h]

theorem eraseArgs_of_argZ {as bs : List (builtin_arg Nat)} (h : as.map argZ = bs.map argZ) :
    as.map eraseArg = bs.map eraseArg := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h ⊢
          exact ⟨eraseArg_of_argZ h.1, ih h.2⟩

theorem resShape_of_resZ {r : builtin_res reg} {a b : builtin_res Nat} (h : resZ a = resZ b)
    (hr : ResShape r b) : ResShape r a := by
  cases r <;> cases a <;> cases b <;> simp_all [ResShape, resZ, map_builtin_res]

theorem tgtShape_of_tgtZ {ros : Sum reg ident} {a b : Sum Nat ident} (h : tgtZ a = tgtZ b)
    (hr : TgtShape ros b) : TgtShape ros a := by
  cases ros <;> cases a <;> cases b <;> simp_all [TgtShape, tgtZ]

theorem callShape_of_shape {ins : RTL.instruction} {x y : XInstruction} (h : shape y = shape x)
    (hx : CallShape ins x) : CallShape ins y := by
  by_cases hy : IsCallX y
  · cases y <;> simp only [IsCallX] at hy <;> cases x <;>
      simp only [shape, erase, reduceCtorEq, XInstruction.call.injEq, XInstruction.tailcall.injEq,
        XInstruction.builtin.injEq] at h
    · obtain ⟨rfl, ht, rfl, rfl⟩ := h
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, hx.2.1, tgtShape_of_tgtZ ht hx.2.2⟩
    · obtain ⟨rfl, ht, rfl⟩ := h
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, tgtShape_of_tgtZ ht hx.2⟩
    · obtain ⟨rfl, ha, hr⟩ := h
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, resShape_of_resZ hr hx.2.1, fun hd => (eraseArgs_of_argZ ha).symm ▸ hx.2.2 hd⟩
  · exact callShape_of_not hy

end CompCert4Lean.Allocator.CallShapesProof
