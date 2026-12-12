import CompCert4Lean.Allocator.KeyTraceProof

set_option autoImplicit false

/-!
# The key trace type-fits (`TypeFit` of `KeyTraceProof.keys`)

`keys_types`: every key of a live variable of a non-entry block of the final round has a type its
location can hold. The keys of a variable come from the annotation's holds at the block start,
from the RTL result of the block's core instruction, or from a move source
(`KeyTraceProof.keyStep`). So it is enough to give every variable `z` a value type `vt z` that

* its location can hold (`KeyTypePremises.loc`);
* can hold the type of each key the block start gives it (`start`);
* can hold the value type of each move source of `z` (`flow`);
* can hold the RTL result's type if `z` receives it (`res`).

The premises are collected in `KeyTypePremises`.
-/

namespace CompCert4Lean.Allocator.KeyTypesProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator BudgetAnnotation ShapeKeys KeyTraceProof
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Config (CompilerConfig)

theorem subtype_trans {a b c : typ} (h1 : subtype a b = true) (h2 : subtype b c = true) :
    subtype a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [subtype]

theorem subtype_refl (a : typ) : subtype a a = true := by cases a <;> rfl

/-- The variable an XTL instruction gives the block's RTL result to (`keyStep`). -/
def keyDest : XInstruction → Option Nat
  | .op _ _ d | .load _ _ _ d => some d
  | .call _ _ _ [r] => some r
  | .builtin _ _ (.BR v) => some v
  | _ => none

/-- What `keys_types` needs, for the RTL environment `env`, of block `i` (instructions `xs`,
RTL instruction `ins`) of the trace `t`, with value types `vt`. -/
structure KeyTypePremises (env : RTLtyping.regenv) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (vt : Nat → typ) : Prop where
  /-- A variable's location holds its value type. -/
  loc : ∀ z l, t.coloring.locations[z]? = some l → subtype (vt z) (Loc.type l) = true
  /-- The keys the annotation's holds give a variable at the block start fit its value type. -/
  start : ∀ z, ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) z,
    subtype (env (PArith.BinPos.Pos.of_nat k)) (vt z) = true
  /-- A move's destination's value type holds its source's. -/
  flow : ∀ x ∈ xs, ∀ z, subtype (vt (flowSrc x z)) (vt z) = true
  /-- The variable receiving the block's RTL result holds its type. -/
  res : ∀ x ∈ xs, ∀ d r, keyDest x = some d → resKey ins = some r →
    subtype (env r) (vt d) = true

section
variable {cfg : CompilerConfig} {env : RTLtyping.regenv} {t : Trace} {ins : RTL.instruction}
  {vt : Nat → typ}

/-- Every key of every variable fits the variable's value type. -/
def Fit (env : RTLtyping.regenv) (vt : Nat → typ) (K : Nat → List Nat) : Prop :=
  ∀ z, ∀ k ∈ K z, subtype (env (PArith.BinPos.Pos.of_nat k)) (vt z) = true

theorem fit_define {K : Nat → List Nat} {key : Option reg} {d : Nat} (hK : Fit env vt K)
    (hd : ∀ r, key = some r → subtype (env r) (vt d) = true) : Fit env vt (defineKeys key d K) := by
  intro z k hk
  unfold defineKeys at hk
  split at hk
  · rename_i hz; subst hz
    cases hkey : key with
    | none => simp [hkey] at hk
    | some r =>
        simp only [hkey, Option.map_some, Option.toList_some, List.mem_singleton] at hk
        subst hk
        rw [of_nat_regKey]; exact hd r hkey
  · split at hk
    · exact hK z k (List.mem_filter.1 hk).1
    · exact hK z k hk

theorem fit_clear {K : Nat → List Nat} {cleared : Nat → Bool} {keep : Option Nat}
    (hK : Fit env vt K) : Fit env vt (clearKeys cleared keep K) := by
  intro z k hk
  unfold clearKeys at hk
  split at hk
  · cases hk
  · exact hK z k hk

theorem fit_step {K : Nat → List Nat} {x : XInstruction} (hK : Fit env vt K)
    (hflow : ∀ z, subtype (vt (flowSrc x z)) (vt z) = true)
    (hres : ∀ d r, keyDest x = some d → resKey ins = some r → subtype (env r) (vt d) = true) :
    Fit env vt (keyStep cfg t ins K x) := by
  have hdef : ∀ d, keyDest x = some d → Fit env vt (defineKeys (resKey ins) d K) :=
    fun d hd => fit_define hK fun r hr => hres d r hd hr
  cases x with
  | move s d | reload s d | spill s d | parmove ss ds t1 t2 =>
      intro z k hk
      exact subtype_trans (hK _ k hk) (hflow z)
  | op op as d => exact hdef d rfl
  | load ch a as d => exact hdef d rfl
  | call sg tg as rs =>
      match rs with
      | [r] => exact fit_clear (hdef r rfl)
      | [] => exact hK
      | _ :: _ :: _ => exact hK
  | builtin ef as res =>
      cases res with
      | BR v => exact fit_clear (hdef v rfl)
      | BR_none => exact fit_clear hK
      | BR_splitlong _ _ => exact fit_clear hK
  | _ => exact hK

theorem fit_rawKeys {K0 : Nat → List Nat} {xs : List XInstruction} (h0 : Fit env vt K0)
    (hflow : ∀ x ∈ xs, ∀ z, subtype (vt (flowSrc x z)) (vt z) = true)
    (hres : ∀ x ∈ xs, ∀ d r, keyDest x = some d → resKey ins = some r →
      subtype (env r) (vt d) = true) :
    ∀ p, Fit env vt (rawKeys cfg t ins K0 xs p) := by
  intro p
  unfold rawKeys
  have : ∀ (ys : List XInstruction) (K : Nat → List Nat), (∀ x ∈ ys, x ∈ xs) → Fit env vt K →
      Fit env vt (ys.foldl (keyStep cfg t ins) K) := by
    intro ys
    induction ys with
    | nil => intro K _ hK; exact hK
    | cons y ys ih =>
        intro K hsub hK
        exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (fit_step hK (hflow y (hsub y List.mem_cons_self)) (hres y (hsub y List.mem_cons_self)))
  exact this _ _ (fun x hx => List.mem_of_mem_take hx) h0

end

/-- **The key trace type-fits**, at every position of a block meeting `KeyTypePremises`. -/
theorem keys_types_block (cfg : CompilerConfig) (env : RTLtyping.regenv) (t : Trace)
    (origin : Array (List Nat)) (ins : RTL.instruction) (i : Nat) (xs : List XInstruction)
    (vt : Nat → typ) (P : KeyTypePremises env t origin ins i xs vt) :
    ∀ p ≤ xs.length, TypeFit env t (keys cfg t origin ins i xs p) (liveAt t i xs p) := by
  intro p _ z _ l hl k hk
  have hraw : Fit env vt (rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}))
      xs p) := fit_rawKeys P.start P.flow P.res p
  have hk' : k ∈ rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p z := by
    unfold keys at hk
    split at hk
    · exact closeKeys_sub _ _ _ _ k hk
    · exact hk
  exact subtype_trans (hraw z k hk') (P.loc z l hl)

/-- **`keys_types`**, in the form `CallPremises`/`ShapeKeys` take, given `KeyTypePremises` of
every non-entry block of the final round. -/
theorem keys_types (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) (vt : Trace → Nat → typ)
    (hP : ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
      RTLtyping.type_function cfg f = .OK env →
      ∀ i b, t.function.blocks[i]? = some b → i ≠ t.function.entry →
        ∀ ins, PTree.get b.source f.fn_code = some ins →
          KeyTypePremises env t origin ins i b.instructions (vt t)) :
    ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
      RTLtyping.type_function cfg f = .OK env →
      ∀ i b, t.function.blocks[i]? = some b → i ≠ t.function.entry →
        ∀ ins, PTree.get b.source f.fn_code = some ins →
          ∀ p ≤ b.instructions.length,
            TypeFit env t (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p) :=
  fun t origin ht ho henv i b hb hi ins hins =>
    keys_types_block cfg env t origin ins i b.instructions (vt t)
      (hP t origin ht ho henv i b hb hi ins hins)

end CompCert4Lean.Allocator.KeyTypesProof
