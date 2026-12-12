import CompCert4Lean.Allocator.KeyTraceProof

set_option autoImplicit false

/-!
# The key trace type-fits (`TypeFit` of `KeyTraceProof.keys`)

`keys_types`: every key of a live variable of a non-entry block of the final round has a type its
location can hold. The keys of a variable come from the annotation's holds at the block start,
from the RTL result of the block's core instruction, or from a move source
(`KeyTraceProof.keyStep`). So it is enough to give every variable `z` a value type `vt p z`
before each position `p` that

* its location can hold where `z` is live (`KeyTypePremises.loc`);
* can hold the type of each key the block start gives it (`start`);
* can hold the value type of `z`'s move source (or of `z` itself) before the step (`flow`);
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
RTL instruction `ins`) of the trace `t`, with value types `vt p z` of each variable `z` before
each position `p`. (Value types depend on the position: a variable fixed to a machine register
carries values of different types along a block.) -/
structure KeyTypePremises (env : RTLtyping.regenv) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (vt : Nat → Nat → typ) : Prop where
  /-- A live variable's location holds its value type. -/
  loc : ∀ p ≤ xs.length, ∀ z ∈ liveAt t i xs p, ∀ l, t.coloring.locations[z]? = some l →
    subtype (vt p z) (Loc.type l) = true
  /-- The keys the annotation's holds give a variable at the block start fit its value type. -/
  start : ∀ z, ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) z,
    subtype (env (PArith.BinPos.Pos.of_nat k)) (vt 0 z) = true
  /-- Value types flow along moves and are kept by other instructions (except at the variable
  receiving the RTL result). -/
  flow : ∀ p (hp : p < xs.length), ∀ z, keyDest xs[p] ≠ some z →
    subtype (vt p (flowSrc xs[p] z)) (vt (p + 1) z) = true
  /-- The variable receiving the block's RTL result holds its type. -/
  res : ∀ p (hp : p < xs.length), ∀ d r, keyDest xs[p] = some d → resKey ins = some r →
    subtype (env r) (vt (p + 1) d) = true

section
variable {cfg : CompilerConfig} {env : RTLtyping.regenv} {t : Trace} {ins : RTL.instruction}

/-- Every key of every variable fits the variable's value type. -/
def Fit (env : RTLtyping.regenv) (vt : Nat → typ) (K : Nat → List Nat) : Prop :=
  ∀ z, ∀ k ∈ K z, subtype (env (PArith.BinPos.Pos.of_nat k)) (vt z) = true

theorem fit_define {vt vt' : Nat → typ} {K : Nat → List Nat} {key : Option reg} {d : Nat}
    (hK : Fit env vt K) (hd : ∀ r, key = some r → subtype (env r) (vt' d) = true)
    (ho : ∀ z, z ≠ d → subtype (vt z) (vt' z) = true) : Fit env vt' (defineKeys key d K) := by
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
  · rename_i hz
    split at hk
    · exact subtype_trans (hK z k (List.mem_filter.1 hk).1) (ho z hz)
    · exact subtype_trans (hK z k hk) (ho z hz)

theorem fit_clear {vt : Nat → typ} {K : Nat → List Nat} {cleared : Nat → Bool} {keep : Option Nat}
    (hK : Fit env vt K) : Fit env vt (clearKeys cleared keep K) := by
  intro z k hk
  unfold clearKeys at hk
  split at hk
  · cases hk
  · exact hK z k hk

theorem fit_step {vt vt' : Nat → typ} {K : Nat → List Nat} {x : XInstruction} (hK : Fit env vt K)
    (hflow : ∀ z, keyDest x ≠ some z → subtype (vt (flowSrc x z)) (vt' z) = true)
    (hres : ∀ d r, keyDest x = some d → resKey ins = some r → subtype (env r) (vt' d) = true) :
    Fit env vt' (keyStep cfg t ins K x) := by
  -- instructions other than moves keep each variable's source
  have hself : (∀ z, flowSrc x z = z) → ∀ z, keyDest x ≠ some z → subtype (vt z) (vt' z) = true :=
    fun h z hz => by have := hflow z hz; rwa [h z] at this
  have hdef : (∀ z, flowSrc x z = z) → ∀ d, keyDest x = some d →
      Fit env vt' (defineKeys (resKey ins) d K) :=
    fun h d hd => fit_define hK (fun r hr => hres d r hd hr) fun z hz =>
      hself h z (by rw [hd]; exact fun e => hz (Option.some.inj e).symm)
  have hkeep : (∀ z, flowSrc x z = z) → keyDest x = none → Fit env vt' K := fun h hn z k hk =>
    subtype_trans (hK z k hk) (hself h z (by rw [hn]; exact fun e => by cases e))
  cases x with
  | move s d | reload s d | spill s d | parmove ss ds t1 t2 =>
      intro z k hk
      exact subtype_trans (hK _ k hk) (hflow z (by simp [keyDest]))
  | op op as d => exact hdef (fun _ => rfl) d rfl
  | load ch a as d => exact hdef (fun _ => rfl) d rfl
  | call sg tg as rs =>
      match rs with
      | [r] => exact fit_clear (hdef (fun _ => rfl) r rfl)
      | [] => exact hkeep (fun _ => rfl) rfl
      | _ :: _ :: _ => exact hkeep (fun _ => rfl) rfl
  | builtin ef as res =>
      cases res with
      | BR v => exact fit_clear (hdef (fun _ => rfl) v rfl)
      | BR_none => exact fit_clear (hkeep (fun _ => rfl) rfl)
      | BR_splitlong _ _ => exact fit_clear (hkeep (fun _ => rfl) rfl)
  | _ => exact hkeep (fun _ => rfl) rfl

theorem fit_rawKeys {K0 : Nat → List Nat} {xs : List XInstruction} {vt : Nat → Nat → typ}
    (h0 : Fit env (vt 0) K0)
    (hflow : ∀ p (hp : p < xs.length), ∀ z, keyDest xs[p] ≠ some z →
      subtype (vt p (flowSrc xs[p] z)) (vt (p + 1) z) = true)
    (hres : ∀ p (hp : p < xs.length), ∀ d r, keyDest xs[p] = some d → resKey ins = some r →
      subtype (env r) (vt (p + 1) d) = true) :
    ∀ p ≤ xs.length, Fit env (vt p) (rawKeys cfg t ins K0 xs p) := by
  intro p hp
  induction p with
  | zero => simpa [rawKeys] using h0
  | succ p ih =>
      have hp' : p < xs.length := by omega
      rw [rawKeys_succ _ _ _ _ _ _ hp']
      exact fit_step (ih (by omega)) (hflow p hp') (hres p hp')

end

/-- **The key trace type-fits**, at every position of a block meeting `KeyTypePremises`. -/
theorem keys_types_block (cfg : CompilerConfig) (env : RTLtyping.regenv) (t : Trace)
    (origin : Array (List Nat)) (ins : RTL.instruction) (i : Nat) (xs : List XInstruction)
    (vt : Nat → Nat → typ) (P : KeyTypePremises env t origin ins i xs vt) :
    ∀ p ≤ xs.length, TypeFit env t (keys cfg t origin ins i xs p) (liveAt t i xs p) := by
  intro p hp z hz l hl k hk
  have hraw := fit_rawKeys (cfg := cfg) (t := t) P.start P.flow P.res p hp
  have hk' : k ∈ rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p z := by
    unfold keys at hk
    have hC : ∀ k, k ∈ (if p = xs.length ∧ xs ≠ [] then
          closeKeys origin (lost origin ins xs)
            (rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p)
        else rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p) z →
        k ∈ rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p z := by
      intro k hk
      split at hk
      · exact closeKeys_sub _ _ _ _ k hk
      · exact hk
    split at hk
    · exact hC k (dropKey_sub _ _ _ k hk)
    · exact hC k hk
  exact subtype_trans (hraw z k hk') (P.loc p hp z hz l hl)

/-! ## The value types

A variable's value type starts as its own type, follows its move source along moves, and becomes
the RTL result's type where it receives that result. (Variables fixed to machine registers carry
values of different types along a block, and a two-address operation's destination first
receives its first argument, of the argument's type.) -/

/-- One step of the value types. -/
def vtStep (env : RTLtyping.regenv) (X : XFunction) (slotVar : Nat → Bool) (ins : RTL.instruction)
    (T : Nat → typ) (x : XInstruction) : Nat → typ := fun z =>
  if slotVar z then (variableInfo X z).type
  else if keyDest x = some z then
    match resKey ins with
    | some r => env r
    | none => (variableInfo X z).type
  else T (flowSrc x z)

/-- The value types before position `p` of the block `xs`. -/
def valueTypes (env : RTLtyping.regenv) (X : XFunction) (slotVar : Nat → Bool)
    (ins : RTL.instruction) (xs : List XInstruction) (p : Nat) : Nat → typ :=
  (xs.take p).foldl (vtStep env X slotVar ins) fun z => (variableInfo X z).type

theorem valueTypes_zero (env : RTLtyping.regenv) (X : XFunction) (slotVar : Nat → Bool)
    (ins : RTL.instruction) (xs : List XInstruction) :
    valueTypes env X slotVar ins xs 0 = fun z => (variableInfo X z).type := rfl

theorem valueTypes_succ (env : RTLtyping.regenv) (X : XFunction) (slotVar : Nat → Bool)
    (ins : RTL.instruction) (xs : List XInstruction) (p : Nat) (hp : p < xs.length) :
    valueTypes env X slotVar ins xs (p + 1) =
      vtStep env X slotVar ins (valueTypes env X slotVar ins xs p) xs[p] := by
  unfold valueTypes
  rw [List.take_add_one, List.getElem?_eq_getElem hp, List.foldl_append]
  rfl

/-- A variable is coloured with a stack slot. -/
def slotVar (t : Trace) (z : Nat) : Bool :=
  match t.coloring.locations[z]? with
  | some (.S ..) => true
  | _ => false

/-- What `KeyTypePremises` needs with `valueTypes`: facts about variables coloured with stack
slots only (a register holds a value of any type). -/
structure SlotTypePremises (env : RTLtyping.regenv) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) : Prop where
  /-- A live variable coloured with a slot has a type the slot holds. -/
  loc : ∀ p ≤ xs.length, ∀ z ∈ liveAt t i xs p, ∀ sl o ty,
    t.coloring.locations[z]? = some (.S sl o ty) →
    subtype (variableInfo t.function z).type ty = true
  /-- The keys the annotation's holds give a variable at the block start fit its type. -/
  start : ∀ z, ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) z,
    subtype (env (PArith.BinPos.Pos.of_nat k)) (variableInfo t.function z).type = true
  /-- A move into a slot-coloured variable carries a value its type holds. -/
  flow : ∀ p (hp : p < xs.length), ∀ z, slotVar t z = true → keyDest xs[p] ≠ some z →
    subtype (valueTypes env t.function (slotVar t) ins xs p (flowSrc xs[p] z))
      (variableInfo t.function z).type = true
  /-- A slot-coloured variable receiving the block's RTL result has its type. -/
  res : ∀ p (hp : p < xs.length), ∀ d r, slotVar t d = true → keyDest xs[p] = some d →
    resKey ins = some r → subtype (env r) (variableInfo t.function d).type = true

theorem type_reg (m : mreg) : Loc.type (.R m) = .Tany64 := by cases m <;> rfl

theorem subtype_any64 (a : typ) : subtype a .Tany64 = true := by cases a <;> rfl

theorem keyTypePremises_of {env : RTLtyping.regenv} {t : Trace} {origin : Array (List Nat)}
    {ins : RTL.instruction} {i : Nat} {xs : List XInstruction}
    (P : SlotTypePremises env t origin ins i xs) :
    KeyTypePremises env t origin ins i xs (valueTypes env t.function (slotVar t) ins xs) where
  loc := by
    intro p hp z hz l hl
    cases l with
    | R m => rw [type_reg]; exact subtype_any64 _
    | S sl o ty =>
        have hs : slotVar t z = true := by simp [slotVar, hl]
        cases p with
        | zero => exact P.loc 0 hp z hz sl o ty hl
        | succ p =>
            rw [valueTypes_succ _ _ _ _ _ _ (by omega)]
            simp only [vtStep, hs, ite_true]
            exact P.loc _ hp z hz sl o ty hl
  start := P.start
  flow := by
    intro p hp z hz
    rw [valueTypes_succ _ _ _ _ _ _ hp]
    simp only [vtStep]
    by_cases hs : slotVar t z = true
    · simp only [hs, ite_true]; exact P.flow p hp z hs hz
    · simp only [hs, Bool.false_eq_true, ite_false, hz]; exact subtype_refl _
  res := by
    intro p hp d r hd hr
    rw [valueTypes_succ _ _ _ _ _ _ hp]
    simp only [vtStep]
    by_cases hs : slotVar t d = true
    · simp only [hs, ite_true]; exact P.res p hp d r hs hd hr
    · simp only [hs, Bool.false_eq_true, ite_false, hd, hr, ite_true]; exact subtype_refl _

/-- **`keys_types`**, in the form `CallPremises`/`ShapeKeys` take, given `KeyTypePremises` of
every non-entry block of the final round. -/
theorem keys_types (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) (vt : Trace → Nat → Nat → Nat → typ)
    (hP : ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
      RTLtyping.type_function cfg f = .OK env →
      ∀ i b, t.function.blocks[i]? = some b → i ≠ t.function.entry →
        ∀ ins, PTree.get b.source f.fn_code = some ins →
          KeyTypePremises env t origin ins i b.instructions (vt t i)) :
    ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
      RTLtyping.type_function cfg f = .OK env →
      ∀ i b, t.function.blocks[i]? = some b → i ≠ t.function.entry →
        ∀ ins, PTree.get b.source f.fn_code = some ins →
          ∀ p ≤ b.instructions.length,
            TypeFit env t (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p) :=
  fun t origin ht ho henv i b hb hi ins hins =>
    keys_types_block cfg env t origin ins i b.instructions (vt t i)
      (hP t origin ht ho henv i b hb hi ins hins)

end CompCert4Lean.Allocator.KeyTypesProof
