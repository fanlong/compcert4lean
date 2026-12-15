import CompCert4Lean.Allocator.Complete.CallPremises
import CompCert4Lean.Allocator.Complete.ShapeWebs

set_option autoImplicit false

/-!
# The value-flow key trace (A'')

One construction for every non-entry block of the final round. It is used for `ShapeKeys`
(covered blocks), the key part of `CallPremises.CallKeys` (call, tail-call and builtin blocks)
and the `BSmove` field.

Starting from the annotation's holds at the start of the block (`K 0 = holdsOf start`), each XTL
instruction acts on keys as follows:

* Moves, reloads, spills and parallel moves copy keys from source to destination
  (`ShapeKeys.flowSrc`).
* The block's core operation or load removes the RTL result's key from every variable and gives
  its destination exactly that key.
* A call or builtin does the same for its register result. It also clears the machine registers
  it destroys and, for a call, the variables coloured with an outgoing slot, except the result.
* Every other instruction leaves the keys alone.

After the last instruction the annotation's own block-end filter is applied
(`BudgetAnnotation.holdsClose`): non-root variables lose the RTL definitions the block does not
realise (`lostDefs`).
-/

namespace CompCert4Lean.Allocator.Complete.KeyTraceProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Config (CompilerConfig)

/-- The RTL register a core instruction of the block of `ins` gives its destination. -/
def resKey (ins : RTL.instruction) : Option reg :=
  match ins with
  | .Iop _ _ res _ | .Iload _ _ _ res _ | .Icall _ _ _ res _ => some res
  | .Ibuiltin _ _ (.BR res) _ => some res
  | _ => none

/-- Define `d` to hold exactly the key of `key` (if any); remove it everywhere else. -/
def defineKeys (key : Option reg) (d : Nat) (K : Nat → List Nat) : Nat → List Nat :=
  fun z => if z = d then (key.map regKey).toList else
    match key with
    | some r => (K z).filter (fun k => regKey (PArith.BinPos.Pos.of_nat k) != regKey r)
    | none => K z

/-- Clear the variables `cleared` selects, other than `keep`. -/
def clearKeys (cleared : Nat → Bool) (keep : Option Nat) (K : Nat → List Nat) : Nat → List Nat :=
  fun z => if some z ≠ keep ∧ cleared z = true then [] else K z

/-- `z` is coloured with an outgoing slot. -/
def outgoingVar (t : Trace) (z : Nat) : Bool :=
  match t.coloring.locations[z]? with
  | some (.S .Outgoing _ _) => true
  | _ => false

/-- Variables a call clobbers: destroyed machine registers and outgoing-slot variables. -/
def callClobbered (cfg : CompilerConfig) (t : Trace) (z : Nat) : Bool :=
  (X86.Conventions1.destroyed_at_call cfg).any (machineIndex · == z) || outgoingVar t z

/-- Variables a builtin clobbers: its destroyed machine registers. -/
def builtinClobbered (ef : external_function) (z : Nat) : Bool :=
  (destroyed_by_builtin ef).any (machineIndex · == z)

/-- The key step of one XTL instruction `x` of the block of RTL instruction `ins`. -/
def keyStep (cfg : CompilerConfig) (t : Trace) (ins : RTL.instruction) (K : Nat → List Nat) :
    XInstruction → Nat → List Nat
  | x@(.move ..) | x@(.reload ..) | x@(.spill ..) | x@(.parmove ..) => fun z => K (flowSrc x z)
  | .op _ _ d | .load _ _ _ d => defineKeys (resKey ins) d K
  | .call _ _ _ [r] => clearKeys (callClobbered cfg t) (some r) (defineKeys (resKey ins) r K)
  | .builtin ef _ (.BR v) => clearKeys (builtinClobbered ef) (some v) (defineKeys (resKey ins) v K)
  | .builtin ef _ _ => clearKeys (builtinClobbered ef) none K
  | _ => K

/-- The annotation's block-end filter on a key map. -/
def closeKeys (origin : Array (List Nat)) (keys : List Nat) (K : Nat → List Nat) :
    Nat → List Nat :=
  fun z => if (origin[z]?.getD []).isEmpty then (K z).filter (!keys.contains ·) else K z

/-- The keys `holdsClose` removes at the end of block `xs` of RTL instruction `ins`. -/
def lost (origin : Array (List Nat)) (ins : RTL.instruction) (xs : List XInstruction) :
    List Nat :=
  lostDefs origin xs (closedDefs ins)

/-- Key maps before each position, without the block-end filter. -/
def rawKeys (cfg : CompilerConfig) (t : Trace) (ins : RTL.instruction) (K0 : Nat → List Nat)
    (xs : List XInstruction) (p : Nat) : Nat → List Nat :=
  (xs.take p).foldl (keyStep cfg t ins) K0

/-- The RTL result of a covered operation or load whose block lost its operation. -/
def deadKey (ins : RTL.instruction) (xs : List XInstruction) : Option reg :=
  match ins with
  | .Iop op args _ _ => if (X86.Op.is_move_operation op args).isNone then deadResult ins xs else none
  | _ => deadResult ins xs

/-- Remove the key of `key` (if any) from every variable. -/
def dropKey (key : Option reg) (K : Nat → List Nat) : Nat → List Nat :=
  fun z => match key with
    | some r => (K z).filter (fun k => regKey (PArith.BinPos.Pos.of_nat k) != regKey r)
    | none => K z

/-- **The key trace A''.** At the end of the block, the annotation's block-end filter applies
and a dead result's key is dropped. -/
def keys (cfg : CompilerConfig) (t : Trace) (origin : Array (List Nat)) (ins : RTL.instruction)
    (i : Nat) (xs : List XInstruction) (p : Nat) : Nat → List Nat :=
  let K0 := holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})
  let C := if p = xs.length ∧ xs ≠ [] then closeKeys origin (lost origin ins xs) (rawKeys cfg t ins K0 xs p)
    else rawKeys cfg t ins K0 xs p
  if p = xs.length then dropKey (deadKey ins xs) C else C

/-! ## Basic facts -/

theorem rawKeys_succ (cfg : CompilerConfig) (t : Trace) (ins : RTL.instruction)
    (K0 : Nat → List Nat) (xs : List XInstruction) (p : Nat) (hp : p < xs.length) :
    rawKeys cfg t ins K0 xs (p + 1) = keyStep cfg t ins (rawKeys cfg t ins K0 xs p) xs[p] := by
  unfold rawKeys
  rw [List.take_add_one, List.getElem?_eq_getElem hp, List.foldl_append]
  rfl

theorem closeKeys_sub (origin : Array (List Nat)) (keys : List Nat) (K : Nat → List Nat)
    (z : Nat) : ∀ k ∈ closeKeys origin keys K z, k ∈ K z := by
  intro k hk
  unfold closeKeys at hk
  split at hk
  · exact (List.mem_filter.1 hk).1
  · exact hk

theorem dropKey_sub (key : Option reg) (K : Nat → List Nat) (z : Nat) :
    ∀ k ∈ dropKey key K z, k ∈ K z := by
  intro k hk
  unfold dropKey at hk
  split at hk
  · exact (List.mem_filter.1 hk).1
  · exact hk

/-- The key map after position `p` is the step's, possibly filtered. -/
theorem keys_succ_sub (cfg : CompilerConfig) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (p : Nat) (hp : p < xs.length)
    (z : Nat) : ∀ k ∈ keys cfg t origin ins i xs (p + 1) z,
      k ∈ keyStep cfg t ins (keys cfg t origin ins i xs p) xs[p] z := by
  intro k hk
  have hp' : ¬ (p = xs.length ∧ xs ≠ []) := fun h => by omega
  have hp'' : p ≠ xs.length := by omega
  unfold keys at hk ⊢
  dsimp only at hk ⊢
  rw [if_neg hp', if_neg hp'']
  rw [rawKeys_succ _ _ _ _ _ _ hp] at hk
  have hC : ∀ k ∈ (if p + 1 = xs.length ∧ xs ≠ [] then
      closeKeys origin (lost origin ins xs)
        (keyStep cfg t ins (rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p) xs[p])
      else keyStep cfg t ins (rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p) xs[p]) z,
      k ∈ keyStep cfg t ins (rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p) xs[p] z := by
    intro k hk
    split at hk
    · exact closeKeys_sub _ _ _ _ k hk
    · exact hk
  split at hk
  · exact hC k (dropKey_sub _ _ _ k hk)
  · exact hC k hk

theorem keys_zero (cfg : CompilerConfig) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (hxs : xs ≠ []) :
    keys cfg t origin ins i xs 0 = holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) := by
  have : ¬ (0 = xs.length ∧ xs ≠ []) := fun h => hxs (List.length_eq_zero_iff.1 h.1.symm)
  have h0 : (0 : Nat) ≠ xs.length := fun h => hxs (List.length_eq_zero_iff.1 h.symm)
  unfold keys; dsimp only; rw [if_neg this, if_neg h0]; rfl

theorem of_nat_regKey (r : reg) : PArith.BinPos.Pos.of_nat (regKey r) = r :=
  posOfNat_posToNat r

/-! ## The by-construction parts of each step

`K'` below is any key map below the step's (the trace's next map is, `keys_succ_sub`). -/

section Step
variable {cfg : CompilerConfig} {t : Trace} {ins : RTL.instruction} {K K' : Nat → List Nat}
  {x : XInstruction}

theorem flow_of (hx : ShapeMatching.xtok x = .mv)
    (hK : ∀ z, ∀ k ∈ K' z, k ∈ keyStep cfg t ins K x z) (L' : IndexSet) : KeyFlow x K K' L' := by
  intro z _ k hk
  have := hK z k hk
  cases x <;> simp_all [ShapeMatching.xtok, keyStep]

theorem pass_of (hx : ∀ z, keyStep cfg t ins K x z = K z)
    (hK : ∀ z, ∀ k ∈ K' z, k ∈ keyStep cfg t ins K x z) (L' : IndexSet) : Pass K K' L' :=
  fun z _ k hk => hx z ▸ hK z k hk

theorem define_dest {key : Option reg} {d : Nat} {res : reg} (hkey : key = some res)
    (hK : ∀ z, ∀ k ∈ K' z, k ∈ defineKeys key d K z) : ∀ k ∈ K' d, PArith.BinPos.Pos.of_nat k = res := by
  intro k hk
  have := hK d k hk
  simp only [defineKeys, ite_true, hkey, Option.map_some, Option.toList_some,
    List.mem_singleton] at this
  subst this; exact of_nat_regKey res

theorem define_other {key : Option reg} {d : Nat} {res : reg} (hkey : key = some res)
    (hK : ∀ z, ∀ k ∈ K' z, k ∈ defineKeys key d K z) (L' : IndexSet) :
    ∀ z ∈ L', z ≠ d → ∀ k ∈ K' z, PArith.BinPos.Pos.of_nat k ≠ res ∧ k ∈ K z := by
  intro z _ hz k hk
  have := hK z k hk
  simp only [defineKeys, hz, ite_false, hkey, List.mem_filter, bne_iff_ne, ne_eq] at this
  exact ⟨fun he => this.2 (he ▸ rfl), this.1⟩

end Step

end CompCert4Lean.Allocator.Complete.KeyTraceProof
