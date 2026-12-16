import CompCert4Lean.Allocator.Complete.ShapeKeys

/-!
# Key traces through call, tail-call and builtin blocks

`ShapeKeys` covers the blocks whose instructions are moves, one operation, load, store,
condition, jump table or return, and a branch. Call, tail-call and builtin blocks have a
different core instruction, so their key traces are stated here, in two parts:

* `Trail`: the parts of a key trace that only concern the block's ends, its moves and its
  branch (the annotation at both ends, types, key flow through moves, keys passing a branch).
  Every `ShapeKeys.KeyTrace` is a `Trail` (`KeyTrace.trail`).
* `CallCore`: the key relation at the core instruction.

Three allocator statements:

* `CallSites` (structural, no keys): calls and tail calls of the final round have their result
  and arguments fixed to the calling convention's locations. `CallSitesProof.callSites` proves
  it; `ShapeProof` derives the colouring facts (`ArgLocs`, the result register) from it with
  `FixedKept`/`FixedColored`.
* `TailTargets` (structural): a tail call's register target is not the machine variable of a
  callee-save integer register. `TailTargetsProof.tailTargets` proves it.
* `CallKeys` (keys): every non-entry call, tail-call or builtin block of the final round has a
  trail whose core instruction satisfies `CallCore`.
-/

namespace CompCert4Lean.Allocator.Complete.CallPremises

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete.BudgetAnnotation CompCert4Lean.Allocator.Complete.AnnotationEdges
open CompCert4Lean.Allocator.Complete.ShapeKeys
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

theorem _root_.CompCert4Lean.Allocator.Complete.ShapeKeys.KeyTrace.trail {env : regenv} {t : Trace} {origin : Array (List Nat)} {sg : signature}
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

/-- A builtin operand of the RTL instruction and its XTL counterpart: the same shape and
constants, with each register leaf held by a live XTL operand. -/
inductive ArgMatch (K : Nat → List Nat) (L : IndexSet) : builtin_arg reg → builtin_arg Nat → Prop
  | ba {r : reg} {v : Nat} : v ∈ L → regKey r ∈ K v → ArgMatch K L (.BA r) (.BA v)
  | int (n : Lib.Integers.int) : ArgMatch K L (.BA_int n) (.BA_int n)
  | long (n : Lib.Integers.int64) : ArgMatch K L (.BA_long n) (.BA_long n)
  | float (x : Lib.Floats.float) : ArgMatch K L (.BA_float x) (.BA_float x)
  | single (x : Lib.Floats.float32) : ArgMatch K L (.BA_single x) (.BA_single x)
  | loadstack (c : memory_chunk) (o : Lib.Integers.ptrofs) :
      ArgMatch K L (.BA_loadstack c o) (.BA_loadstack c o)
  | addrstack (o : Lib.Integers.ptrofs) : ArgMatch K L (.BA_addrstack o) (.BA_addrstack o)
  | loadglobal (c : memory_chunk) (id : ident) (o : Lib.Integers.ptrofs) :
      ArgMatch K L (.BA_loadglobal c id o) (.BA_loadglobal c id o)
  | addrglobal (id : ident) (o : Lib.Integers.ptrofs) :
      ArgMatch K L (.BA_addrglobal id o) (.BA_addrglobal id o)
  | splitlong {hi lo : builtin_arg reg} {hi' lo' : builtin_arg Nat} :
      ArgMatch K L hi hi' → ArgMatch K L lo lo' → ArgMatch K L (.BA_splitlong hi lo) (.BA_splitlong hi' lo')
  | addptr {a b : builtin_arg reg} {a' b' : builtin_arg Nat} :
      ArgMatch K L a a' → ArgMatch K L b b' → ArgMatch K L (.BA_addptr a b) (.BA_addptr a' b')

/-- A decision as a Boolean. -/
def sb {P Q : Prop} : Foundation.Logic.Support.Sumbool P Q → Bool
  | .left _ => true
  | .right _ => false

/-- Operand lists matched elementwise. -/
inductive ArgsMatch (K : Nat → List Nat) (L : IndexSet) :
    List (builtin_arg reg) → List (builtin_arg Nat) → Prop
  | nil : ArgsMatch K L [] []
  | cons {a x args xs} : ArgMatch K L a x → ArgsMatch K L args xs → ArgsMatch K L (a :: args) (x :: xs)

/-- Whether the validator's `add_equations_builtin_arg` can match RTL operand `a` against an
emitted operand of the shape of XTL operand `x` (it does not depend on the locations). -/
def shapeFits (env : regenv) : builtin_arg reg → builtin_arg Nat → Bool
  | .BA _, .BA _ => true
  | .BA r, .BA_splitlong (.BA _) (.BA _) => decide (env r = .Tlong) && X86_64.Archi.splitlong
  | .BA_int n, .BA_int n' => Lib.Integers.Int.eq n n'
  | .BA_long n, .BA_long n' => Lib.Integers.Int64.eq n n'
  | .BA_float x, .BA_float x' => sb (Lib.Floats.Float.eq_dec x x')
  | .BA_single x, .BA_single x' => sb (Lib.Floats.Float32.eq_dec x x')
  | .BA_loadstack c o, .BA_loadstack c' o' =>
      sb (chunk_eq c c') && Lib.Integers.Ptrofs.eq o o'
  | .BA_addrstack o, .BA_addrstack o' => Lib.Integers.Ptrofs.eq o o'
  | .BA_loadglobal c id o, .BA_loadglobal c' id' o' =>
      sb (chunk_eq c c') && sb (ident_eq id id') &&
        Lib.Integers.Ptrofs.eq o o'
  | .BA_addrglobal id o, .BA_addrglobal id' o' =>
      sb (ident_eq id id') && Lib.Integers.Ptrofs.eq o o'
  | .BA_splitlong hi lo, .BA_splitlong hi' lo' => shapeFits env hi hi' && shapeFits env lo lo'
  | .BA_addptr a b, .BA_addptr a' b' => shapeFits env a a' && shapeFits env b b'
  | _, _ => false

/-- The kept operands of a debug annotation against the RTL operands, as the validator's greedy
`add_equations_debug_args` pairs them: each kept XTL operand matches the first remaining RTL
operand it fits, and the RTL operands skipped on the way do not fit it. -/
inductive DebugMatch (env : regenv) (K : Nat → List Nat) (L : IndexSet) :
    List (builtin_arg reg) → List (builtin_arg Nat) → Prop
  | done (args : List (builtin_arg reg)) : DebugMatch env K L args []
  | keep {a : builtin_arg reg} {x : builtin_arg Nat} {args xs} :
      ArgMatch K L a x → DebugMatch env K L args xs → DebugMatch env K L (a :: args) (x :: xs)
  | skip {a : builtin_arg reg} {x : builtin_arg Nat} {args xs} :
      shapeFits env a x = false → DebugMatch env K L args (x :: xs) →
        DebugMatch env K L (a :: args) (x :: xs)

/-- The result of a builtin: a register result is held only by its XTL result after the builtin
and by nothing else live; other live variables pass. -/
def ResKeys (res : builtin_res reg) (xres : builtin_res Nat) (K K' : Nat → List Nat) (L' : IndexSet) :
    Prop :=
  match res, xres with
  | .BR r, .BR v => (∀ k ∈ K' v, PArith.BinPos.Pos.of_nat k = r) ∧
      ∀ z ∈ L', z ≠ v → ∀ k ∈ K' z, PArith.BinPos.Pos.of_nat k ≠ r ∧ k ∈ K z
  | .BR_none, .BR_none => Pass K K' L'
  | _, _ => False

/-- The XTL variable of a register result. -/
def resVar : builtin_res Nat → Option Nat
  | .BR v => some v
  | _ => none

/-- The key relation at the core instruction `x` of the block of RTL instruction `ins`; `True`
for other instructions. -/
def CallCore (cfg : CompilerConfig) (env : regenv) (t : Trace) (ins : RTL.instruction)
    (x : XInstruction) (K K' : Nat → List Nat) (L' L : IndexSet) : Prop :=
  match x, ins with
  | .call _ tgt locs results, .Icall _ ros args res _ =>
      ∃ r, results = [r] ∧
        DefKeys args res locs r (X86.Conventions1.destroyed_at_call cfg) K K' L' L ∧
        OutgoingDead t K' L' r ∧ TargetKeys ros tgt K L
  | .tailcall _ tgt locs, .Itailcall _ ros args =>
      ArgKeys args locs K L ∧ TargetKeys ros tgt K L
  | .builtin ef xargs xres, .Ibuiltin _ args res _ =>
      ResKeys res xres K K' L' ∧
        Killed (destroyed_by_builtin ef) (resVar xres) K' L' ∧
        match ef with
        | .EF_debug .. => DebugMatch env K L args xargs
        | _ => ArgsMatch K L args xargs
  | _, _ => True

/-- The fixed operands of a call or tail call with signature `sg`: XTL operand `j` is a variable
fixed to the `j`-th location of the calling convention. -/
def ArgsFixed (cfg : CompilerConfig) (f : XFunction) (sg : signature) (locs : List Nat) : Prop :=
  locs.length = (X86.Conventions1.loc_arguments cfg sg).length ∧
    (proj_sig_args sg).length = locs.length ∧
    ∀ j (h1 : j < locs.length) (h2 : j < (X86.Conventions1.loc_arguments cfg sg).length),
      locs[j] < f.variables.size ∧ ∃ l, (X86.Conventions1.loc_arguments cfg sg)[j] = .One l ∧
        (variableInfo f locs[j]).fixed = some l

/-- The structural facts about the fixed operands of a call or tail call (no keys involved): the
result is the machine variable of `loc_result` and the arguments are fixed to `loc_arguments`. -/
def CallFixed (cfg : CompilerConfig) (f : XFunction) : XInstruction → Prop
  | .call sg _ locs results => (∃ m, X86.Conventions1.loc_result sg = .One m ∧
      results = [machineIndex m]) ∧ ArgsFixed cfg f sg locs
  | .tailcall sg _ locs => ArgsFixed cfg f sg locs
  | _ => True

/-- **Allocator statement (structural).** The calls and tail calls of the final round have their
operands fixed as `buildXTL` placed them (dead-code elimination and spilling keep them). -/
def CallSites (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ b ∈ t.function.blocks.toList,
    ∀ x ∈ b.instructions, CallFixed cfg t.function x

/-- **Allocator statement (tail-call targets).** A register tail-call target of the final round is
not the machine variable of a callee-save integer register. -/
def TailTargets (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ b ∈ t.function.blocks.toList,
    ∀ sg v locs, .tailcall sg (.inl v) locs ∈ b.instructions →
      ∀ m ∈ integerRemaining, v ≠ machineIndex m

/-- The RTL instructions whose blocks this file covers. -/
def CallLike : RTL.instruction → Prop
  | .Icall .. | .Itailcall .. | .Ibuiltin .. => True
  | _ => False

/-- **Allocator statement (keys).** Every non-entry call, tail-call or builtin block of the final
round has a trail whose instructions satisfy `CallCore`. -/
def CallKeys (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins → CallLike ins →
      ∃ K, Trail env t origin i b.instructions K ∧
        ∀ p (hp : p < b.instructions.length),
          CallCore cfg env t ins b.instructions[p] (K p) (K (p + 1))
            (liveAt t i b.instructions (p + 1)) (liveAt t i b.instructions p)

end CompCert4Lean.Allocator.Complete.CallPremises
