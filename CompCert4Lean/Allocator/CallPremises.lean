import CompCert4Lean.Allocator.ShapeKeys

/-!
# Key traces through call, tail-call and builtin blocks

`ShapeKeys` covers the blocks whose instructions are moves, one operation, load, store,
condition, jump table or return, and a branch. Call, tail-call and builtin blocks have a
different core instruction, so their key traces are stated here, in two parts:

* `Trail`: the parts of a key trace that only concern the block's ends, its moves and its
  branch (the annotation at both ends, types, key flow through moves, keys passing a branch).
  Every `ShapeKeys.KeyTrace` is a `Trail` (`KeyTrace.trail`).
* `CallCore`: the key relation at the core instruction, together with the facts about its fixed
  operands that the validator's call checks read.

`CallKeys` (allocator statement) says that every non-entry call, tail-call or builtin block of
the final round has a trail whose core instruction satisfies `CallCore`.
-/

namespace CompCert4Lean.Allocator.CallPremises

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.BudgetAnnotation CompCert4Lean.Allocator.AnnotationEdges
open CompCert4Lean.Allocator.ShapeKeys
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-- The parts of a key trace about the ends, the moves and the branch of block `i`. -/
structure Trail (env : regenv) (t : Trace) (origin : Array (List Nat)) (i : Nat)
    (xs : List XInstruction) (K : Nat → Nat → List Nat) : Prop where
  finish : ∀ x ∈ t.liveness.after[i]?.getD {},
    ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) x, k ∈ K xs.length x
  start : ∀ x ∈ liveAt t i xs 0, ∀ k ∈ K 0 x,
    k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) x
  types : ∀ p ≤ xs.length, TypeFit env t (K p) (liveAt t i xs p)
  flow : ∀ p (hp : p < xs.length), ShapeMatching.xtok xs[p] = .mv →
    KeyFlow xs[p] (K p) (K (p + 1)) (liveAt t i xs (p + 1))
  pass : ∀ p (hp : p < xs.length) s, xs[p] = .branch s →
    Pass (K p) (K (p + 1)) (liveAt t i xs (p + 1))

theorem _root_.CompCert4Lean.Allocator.ShapeKeys.KeyTrace.trail {env : regenv} {t : Trace} {origin : Array (List Nat)} {sg : signature}
    {ins : RTL.instruction} {i : Nat} {xs : List XInstruction} {K : Nat → Nat → List Nat}
    (h : KeyTrace env t origin sg ins i xs K) : Trail env t origin i xs K where
  finish := h.finish
  start := h.start
  types := h.types
  flow p hp hmv := by
    have hs := h.step p hp
    generalize xs[p] = x at hs hmv ⊢
    cases x <;> simp_all [ShapeMatching.xtok, LocalKeys]
  pass p hp s hb := by
    have hs := h.step p hp
    rw [hb] at hs
    exact hs

/-- The fixed argument locations of a call or tail call with signature `sg`: XTL operand `j` is
colored with the `j`-th location of the calling convention. -/
def ArgLocs (cfg : CompilerConfig) (t : Trace) (sg : signature) (locs : List Nat) : Prop :=
  locs.length = (X86.Conventions1.loc_arguments cfg sg).length ∧
    (proj_sig_args sg).length = locs.length ∧
    ∀ j (h1 : j < locs.length) (h2 : j < (X86.Conventions1.loc_arguments cfg sg).length),
      ∃ l, (X86.Conventions1.loc_arguments cfg sg)[j] = .One l ∧
        t.coloring.locations[locs[j]]? = some l

/-- The call target: an XTL operand live before the call holding the RTL target register, or
the same symbol. -/
def TargetKeys (ros : Sum reg ident) (tgt : Sum Nat ident) (K : Nat → List Nat) (L : IndexSet) :
    Prop :=
  match ros, tgt with
  | .inl r, .inl v => v ∈ L ∧ regKey r ∈ K v
  | .inr id, .inr id' => id = id'
  | _, _ => False

/-- Variables live across a call other than its result, colored with an outgoing slot, hold no
keys after it (calls clobber outgoing slots). -/
def OutgoingDead (t : Trace) (K' : Nat → List Nat) (L' : IndexSet) (r : Nat) : Prop :=
  ∀ z ∈ L', z ≠ r → ∀ ofs ty, t.coloring.locations[z]? = some (.S .Outgoing ofs ty) → K' z = []

/-- The register target of a tail call is not a machine-register variable, and under the Windows
ABI it is not colored with a register that is callee-save there but not under ELF (`SI`, `DI`,
`X8`–`X15`). The allocator separates the target from `AX` and the ELF callee-save integer
registers (`requiredEdges` of `.tailcall`); this covers the rest of `ros_compatible_tailcall`. -/
def TailTarget (cfg : CompilerConfig) (t : Trace) (tgt : Sum Nat ident) : Prop :=
  ∀ v, tgt = .inl v → (∀ m, v ≠ machineIndex m) ∧
    (X86_64.Archi.win64 cfg = true → ∀ m, t.coloring.locations[v]? = some (.R m) →
      m ∉ [.SI, .DI, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15])

/-- The key relation and fixed-operand facts at the core instruction `x` of the block of RTL
instruction `ins` (`fsg` is the signature of the function being allocated); `True` for other
instructions. -/
def CallCore (cfg : CompilerConfig) (t : Trace) (fsg : signature) (ins : RTL.instruction)
    (x : XInstruction) (K K' : Nat → List Nat) (L' L : IndexSet) : Prop :=
  match x, ins with
  | .call sg tgt locs results, .Icall _ ros args res _ =>
      ∃ r m, results = [r] ∧ X86.Conventions1.loc_result sg = .One m ∧ r = machineIndex m ∧
        t.coloring.locations[r]? = some (.R m) ∧
        DefKeys args res locs r (X86.Conventions1.destroyed_at_call cfg) K K' L' L ∧
        OutgoingDead t K' L' r ∧ ArgLocs cfg t sg locs ∧ TargetKeys ros tgt K L
  | .tailcall sg tgt locs, .Itailcall _ ros args =>
      ArgKeys args locs K L ∧ ArgLocs cfg t sg locs ∧ TargetKeys ros tgt K L ∧
        Conventions.tailcall_is_possible cfg sg = true ∧ sg.sig_res = fsg.sig_res ∧
        TailTarget cfg t tgt
  | _, _ => True

/-- The RTL instructions whose blocks this file covers. -/
def CallLike : RTL.instruction → Prop
  | .Icall .. | .Itailcall .. => True
  | _ => False

/-- **Allocator statement.** Every non-entry call or tail-call block of the final round has a
trail whose instructions satisfy `CallCore`. -/
def CallKeys (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins → CallLike ins →
      ∃ K, Trail env t origin i b.instructions K ∧
        ∀ p (hp : p < b.instructions.length),
          CallCore cfg t f.fn_sig ins b.instructions[p] (K p) (K (p + 1))
            (liveAt t i b.instructions (p + 1)) (liveAt t i b.instructions p)

end CompCert4Lean.Allocator.CallPremises
