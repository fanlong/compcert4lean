import CompCert4Lean.Allocator.Complete.ShapeObligations
import CompCert4Lean.Allocator.Complete.EntryMoves
import CompCert4Lean.Allocator.Complete.ShapeMatching

/-!
# Key traces through a block (completeness plan §5.6–§5.7)

The annotation (`BudgetAnnotation.annotation`) gives equation bounds at block boundaries only.
Inside a block the validator's equations are `key = location(z)` for variables `z` live at that
point, with keys that need not be the forward `holds` there: an operation's result temporary
holds nothing until it is spilled, yet the validator, tracking backwards, already relates it to
the result register. So inside a block the bound is given by a *key trace*: one key map per
position (`K p`), matching the annotation at the two ends, and related by each instruction
(`LocalKeys`).

* `Below t K L e`: every equation of `e` is `key = location(z)` for some `z ∈ L` and
  `key ∈ K z`.
* `MoveStepFacts` (emission track): tracking the moves emitted for one XTL move, reload, spill
  or parallel move maps a set below the key map after the instruction to one below the key map
  before it, when keys flow from destinations to sources (`KeyFlow`) and fit the locations'
  types (`TypeFit`).
* `ShapeKeys` (allocator invariant): each non-entry block whose RTL instruction is a nop,
  operation (other than a move), load, store, condition, jump table or return has a key trace.

Both are statements about XTL; the LTL-level proof of the per-shape fields from them is in
`ShapeProof.lean`.
-/

namespace CompCert4Lean.Allocator.Complete.ShapeKeys

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete.BudgetAnnotation CompCert4Lean.Allocator.Complete.AnnotationEdges
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-- Variables live just before position `p` of block `i` with instructions `xs`. -/
def liveAt (t : Trace) (i : Nat) (xs : List XInstruction) (p : Nat) : IndexSet :=
  (xs.drop p).foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})

/-- `q` is `key = location(z)` for some `z ∈ L` and `key ∈ K z`. -/
def InB (t : Trace) (K : Nat → List Nat) (L : IndexSet) (q : equation) : Prop :=
  ∃ z ∈ L, ∃ l, t.coloring.locations[z]? = some l ∧ ∃ key ∈ K z, q = eqOf key l

/-- Every equation of `e` is in the bound of `K` and `L`. -/
def Below (t : Trace) (K : Nat → List Nat) (L : IndexSet) (e : eqs) : Prop :=
  ∀ q, EqSet.In q e.eqs1 → InB t K L q

/-- The keys `K` gives a live variable fit its location's type. -/
def TypeFit (env : regenv) (t : Trace) (K : Nat → List Nat) (L : IndexSet) : Prop :=
  ∀ z ∈ L, ∀ l, t.coloring.locations[z]? = some l → ∀ key ∈ K z,
    subtype (env (PArith.BinPos.Pos.of_nat key)) (Loc.type l) = true

/-- Where a move-like instruction takes the value of `z` from. -/
def flowSrc : XInstruction → Nat → Nat
  | .move s d, z | .reload s d, z | .spill s d, z => if z = d then s else z
  | .parmove ss ds _ _, z =>
      match ds.findIdx? (· == z) with
      | some j => ss[j]?.getD z
      | none => z
  | _, z => z

/-- Keys after a move-like instruction come from its sources. -/
def KeyFlow (x : XInstruction) (K K' : Nat → List Nat) (L' : IndexSet) : Prop :=
  ∀ z ∈ L', ∀ k ∈ K' z, k ∈ K (flowSrc x z)

/-- `c` is a run of moves for `extract_moves` and `extract_moves_ext`, read as `mv`. -/
def ExtractsAs (c : List LTL.instruction) (mv : List move) : Prop :=
  ∀ (accu : List move) (rest : List LTL.instruction),
    extract_moves accu (c ++ rest) = extract_moves (mv.reverse ++ accu) rest ∧
      extract_moves_ext accu (c ++ rest) = extract_moves_ext (mv.reverse ++ accu) rest

/-- Coloring side conditions for the moves emitted for a move-like `x` with `L'` live after it and
save slots from `slot` on (discharged later from the interference graph, `NoFP0` and the spill
invariant). -/
def MoveSide (t : Trace) (x : XInstruction) (L' : IndexSet) (slot : Nat) : Prop :=
  match x with
  | .move s d | .reload s d | .spill s d =>
      ∀ z ∈ L', z ≠ d →
        (z = s ∧ ColoringSound.locOf t.coloring s = ColoringSound.locOf t.coloring d) ∨
        (Loc.diff (ColoringSound.locOf t.coloring z) (ColoringSound.locOf t.coloring d) ∧
          ∀ m ∈ destroyed_by_move (ColoringSound.locOf t.coloring s)
              (ColoringSound.locOf t.coloring d),
            Loc.diff (ColoringSound.locOf t.coloring z) (.R m))
  | .parmove ss ds it ft =>
      let srcs := ss.map (ColoringSound.locOf t.coloring)
      let dsts := ds.map (ColoringSound.locOf t.coloring)
      dsts.Pairwise Loc.diff ∧
      (∀ l ∈ srcs ++ dsts, Loc.diff l (.R FP0)) ∧ ColoringSound.locOf t.coloring ft ≠ .R FP0 ∧
      (∀ l ∈ srcs ++ dsts, ∀ ofs ty, (slot : Int) ≤ intOfZ ofs → Loc.diff l (.S .Local ofs ty)) ∧
      ((∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs) →
        (∀ s ∈ srcs, Loc.diff s (.R AX) ∧ ((∃ m, s = .R m) ∨ ∃ ofs ty, s = .S .Incoming ofs ty)) ∧
        (∀ d ∈ dsts, Loc.diff d (.R AX) ∧ ((∃ m, d = .R m) ∨ ∃ ofs ty, d = .S .Local ofs ty))) ∧
      ∀ z ∈ L', z ∉ ds →
        (∀ d ∈ dsts, Loc.diff (ColoringSound.locOf t.coloring z) d) ∧
        Loc.diff (ColoringSound.locOf t.coloring z) (ColoringSound.locOf t.coloring it) ∧
        Loc.diff (ColoringSound.locOf t.coloring z) (ColoringSound.locOf t.coloring ft) ∧
        Loc.diff (ColoringSound.locOf t.coloring z) (.R FP0) ∧
        (∀ ofs ty, (slot : Int) ≤ intOfZ ofs →
          Loc.diff (ColoringSound.locOf t.coloring z) (.S .Local ofs ty)) ∧
        ((∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs) →
          Loc.diff (ColoringSound.locOf t.coloring z) (.R AX))
  | _ => True

/-- The side conditions hold at every move-like instruction of a non-entry block, for every save
slot counter from the coloring's stack words on. -/
def MoveSideFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ (i : Nat) (b : XBlock),
    t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ pre x post, b.instructions = pre ++ x :: post → ShapeMatching.xtok x = .mv →
    ∀ slot, allocatedStackWords t.coloring ≤ slot →
      MoveSide t x (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) slot

/-- **Emission statement.** The moves emitted for a move-like instruction of a non-entry block
track a set below the key map after it to one below the key map before it. -/
def MoveStepFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ (env : regenv) (i : Nat) (b : XBlock),
    t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ pre x post, b.instructions = pre ++ x :: post → ShapeMatching.xtok x = .mv →
    ∀ slot c slot', allocatedStackWords t.coloring ≤ slot →
      emitInstruction t.coloring x slot = .ok (c, slot') →
      MoveSide t x (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) slot →
      ∃ mv, ExtractsAs c mv ∧ ∀ (K K' : Nat → List Nat) (e : eqs),
        KeyFlow x K K' (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) →
        TypeFit env t K' (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) →
        TypeFit env t K (liveBefore t.function x
          (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}))) →
        Below t K' (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) e →
        ∃ e', track_moves env mv e = some e' ∧ Below t K (liveBefore t.function x
          (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}))) e'

/-! ## Key conditions per instruction -/

/-- Keys pass through unchanged. -/
def Pass (K K' : Nat → List Nat) (L' : IndexSet) : Prop :=
  ∀ z ∈ L', ∀ k ∈ K' z, k ∈ K z

/-- Each XTL operand is live before the instruction and holds its RTL register. -/
def ArgKeys (args : List reg) (xargs : List Nat) (K : Nat → List Nat) (L : IndexSet) : Prop :=
  xargs.length = args.length ∧
    ∀ j (h1 : j < xargs.length) (h2 : j < args.length),
      xargs[j] ∈ L ∧ regKey args[j] ∈ K xargs[j]

/-- Machine registers the instruction destroys hold no keys after it (other than its result). -/
def Killed (ms : List mreg) (d : Option Nat) (K' : Nat → List Nat) (L' : IndexSet) : Prop :=
  ∀ m ∈ ms, machineIndex m ∈ L' → some (machineIndex m) ≠ d → K' (machineIndex m) = []

/-- An operation or load defining RTL `res` in XTL `d` from `args` in `xargs`: after it, `d`
holds only `res`, and no other live variable holds `res`. -/
def DefKeys (args : List reg) (res : reg) (xargs : List Nat) (d : Nat) (ms : List mreg)
    (K K' : Nat → List Nat) (L' L : IndexSet) : Prop :=
  (∀ k ∈ K' d, PArith.BinPos.Pos.of_nat k = res) ∧
    (∀ z ∈ L', z ≠ d → ∀ k ∈ K' z, PArith.BinPos.Pos.of_nat k ≠ res ∧ k ∈ K z) ∧
    ArgKeys args xargs K L ∧ Killed ms (some d) K' L'

/-- The key relation of one instruction `x` of the block of RTL instruction `ins`, from the
key map `K` before it to `K'` after it; `L'` and `L` are the live sets after and before. -/
def LocalKeys (t : Trace) (sg : signature) (ins : RTL.instruction) (x : XInstruction)
    (K K' : Nat → List Nat) (L' L : IndexSet) : Prop :=
  match x, ins with
  | .move .., _ | .reload .., _ | .spill .., _ | .parmove .., _ => KeyFlow x K K' L'
  | .op op xargs d, .Iop _ args res _ => DefKeys args res xargs d (destroyed_by_op op) K K' L' L
  | .load chunk addr xargs d, .Iload _ _ args res _ =>
      DefKeys args res xargs d (destroyed_by_load chunk addr) K K' L' L
  | .store chunk addr xargs xs, .Istore _ _ args src _ =>
      Pass K K' L' ∧ ArgKeys (src :: args) (xs :: xargs) K L ∧
        Killed (destroyed_by_store chunk addr) none K' L'
  | .cond cond xargs _ _, .Icond _ args _ _ =>
      Pass K K' L' ∧ ArgKeys args xargs K L ∧ Killed (destroyed_by_cond cond) none K' L'
  | .jumptable xa _, .Ijumptable arg _ =>
      Pass K K' L' ∧ ArgKeys [arg] [xa] K L ∧ Killed destroyed_by_jumptable none K' L'
  | .branch _, _ => Pass K K' L'
  | .ret _, .Ireturn none => True
  | .ret xs, .Ireturn (some arg) => ∃ r m, xs = [r] ∧ regKey arg ∈ K r ∧
      X86.Conventions1.loc_result sg = .One m ∧ t.coloring.locations[r]? = some (.R m)
  | _, _ => False

/-- The RTL instructions whose blocks this track covers. -/
def Covered : RTL.instruction → Prop
  | .Inop _ | .Iload .. | .Istore .. | .Icond .. | .Ijumptable .. | .Ireturn _ => True
  | .Iop op args _ _ => X86.Op.is_move_operation op args = none
  | _ => False

/-- XTL instructions that define a value computed from operands (operations and loads). -/
def isDefInstr : XInstruction → Bool
  | .op .. | .load .. => true
  | _ => false

/-- The RTL result of an operation or load whose block lost its operation (dead code). -/
def deadResult : RTL.instruction → List XInstruction → Option reg
  | .Iop _ _ res _, xs | .Iload _ _ _ res _, xs => if xs.any isDefInstr then none else some res
  | _, _ => none

/-- A key trace for block `i` (instructions `xs`, RTL instruction `ins`): it contains the
annotation's holds at the end, is contained in them at the start, fits the types, and every
instruction relates consecutive key maps. -/
structure KeyTrace (env : regenv) (t : Trace) (origin : Array (List Nat)) (sg : signature)
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (K : Nat → Nat → List Nat) :
    Prop where
  finish : ∀ x ∈ t.liveness.after[i]?.getD {},
    ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) x, k ∈ K xs.length x
  start : ∀ x ∈ liveAt t i xs 0, ∀ k ∈ K 0 x,
    k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) x
  types : ∀ p ≤ xs.length, TypeFit env t (K p) (liveAt t i xs p)
  step : ∀ p (hp : p < xs.length),
    LocalKeys t sg ins xs[p] (K p) (K (p + 1)) (liveAt t i xs (p + 1)) (liveAt t i xs p)
  /-- A dead operation's or load's result is held by nothing live at the end of its block. -/
  dead : ∀ res, deadResult ins xs = some res → ∀ z ∈ t.liveness.after[i]?.getD {},
    ∀ k ∈ K xs.length z, PArith.BinPos.Pos.of_nat k ≠ res

/-- **Allocator statement.** Every covered non-entry block of the final round has a key trace. -/
def ShapeKeys (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins → Covered ins →
      ∃ K, KeyTrace env t origin f.fn_sig ins i b.instructions K

end CompCert4Lean.Allocator.Complete.ShapeKeys
