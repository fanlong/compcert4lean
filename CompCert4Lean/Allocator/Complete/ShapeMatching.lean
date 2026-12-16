import CompCert4Lean.Backend.Allocation
import CompCert4Lean.Allocator.Complete.Allocator
import CompCert4Lean.Allocator.Complete.SpillStep

/-!
# Shape matching and entry pairing for allocator output (§5.5, §5.8)

The validator pairs every RTL instruction with the LTL block emitted at the
same node (`Allocation.pair_codes`), and `transfer` rejects a node whose pair
fails ("unmatched block"). `allocate_pairs` proves that this never happens for
the allocator's output, that the pairs carry the RTL successors, that
`pair_entrypoints` accepts the function-entry block, and that frame size and
signature are the source function's.

The proof follows a block grammar through the pipeline. `LShaped` is a grammar
on LTL blocks sufficient for `pair_instr_block` (`pair_instr_block_of_shaped`).
`Tok` abstracts an instruction to what the pairing compares, `TShaped` is the
grammar on tokens, and `Pieces` relates a block to its per-instruction
rewriting, each output `Faithful` to its input; `tshaped_of_pieces` shows
faithful rewriting keeps the grammar. `buildXTL` produces grammatical blocks
(`buildXTL_shaped`); dead-code elimination, spill insertion and the spill
rounds rewrite blocks in place faithfully (`eliminateDeadCode_rel`,
`spillInstruction_faithful`, `insertSpills_rel`, `allocationRounds_spec`);
`emitLTL` emits faithfully (`emitInstruction_faithful`, `emitLTL_spec`).
-/

namespace CompCert4Lean.Allocator.Complete.ShapeMatching

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Logic.Support
open CompCert4Lean.Common.AST
open CompCert4Lean.Backend
open CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op
open CompCert4Lean.Lib.Maps

/-! ## Moves as `extract_moves` sees them -/

/-- LTL instructions that `extract_moves` (and `extract_moves_ext`) absorb. -/
def isLMove : LTL.instruction → Bool
  | .Lgetstack .. | .Lsetstack .. => true
  | .Lop op args _ => (is_move_operation op args).isSome
  | _ => false

/-- A block suffix that `extract_moves` stops at: empty, or headed by an
instruction that is not a move of any kind (`extract_moves_ext` also absorbs
the long-integer pseudo-moves, so `Lop` is excluded outright). -/
def Stops : List LTL.instruction → Prop
  | [] => True
  | .Lop .. :: _ | .Lgetstack .. :: _ | .Lsetstack .. :: _ => False
  | _ :: _ => True

/-- A block suffix that `extract_moves` stops at, possibly headed by a
non-move operation. -/
def StopsOp : List LTL.instruction → Prop
  | .Lop op args _ :: _ => is_move_operation op args = none
  | b => Stops b

theorem stopsOp_of_stops {b : List LTL.instruction} (h : Stops b) : StopsOp b := by
  cases b with
  | nil => trivial
  | cons x _ => cases x <;> simp_all [Stops, StopsOp]

private theorem extract_moves_stop (acc : moves) (rest : List LTL.instruction) (h : StopsOp rest) :
    extract_moves acc rest = (acc.reverse, rest) := by
  cases rest with
  | nil => rfl
  | cons x _ =>
      cases x <;> simp_all [StopsOp, Stops, extract_moves] <;> rfl

theorem extract_moves_skip (ms rest : List LTL.instruction) (hms : ∀ x ∈ ms, isLMove x = true)
    (hrest : StopsOp rest) (acc : moves) :
    ∃ mv, extract_moves acc (ms ++ rest) = (mv, rest) := by
  induction ms generalizing acc with
  | nil => exact ⟨_, extract_moves_stop acc rest hrest⟩
  | cons x ms ih =>
      have hx := hms x (by simp)
      have hms' : ∀ y ∈ ms, isLMove y = true := fun y hy => hms y (by simp [hy])
      cases x with
      | Lgetstack sl ofs ty dst =>
          obtain ⟨mv, h⟩ := ih hms' (MV (S sl ofs ty) (R dst) :: acc)
          exact ⟨mv, by simpa [extract_moves] using h⟩
      | Lsetstack src sl ofs ty =>
          obtain ⟨mv, h⟩ := ih hms' (MV (R src) (S sl ofs ty) :: acc)
          exact ⟨mv, by simpa [extract_moves] using h⟩
      | Lop op args res =>
          simp only [isLMove, Option.isSome_iff_exists] at hx
          obtain ⟨arg, harg⟩ := hx
          obtain ⟨mv, h⟩ := ih hms' (MV (R arg) (R res) :: acc)
          exact ⟨mv, by simpa [extract_moves, harg] using h⟩
      | _ => simp [isLMove] at hx

private theorem extract_moves_ext_stop (acc : moves) (rest : List LTL.instruction) (h : Stops rest) :
    extract_moves_ext acc rest = (acc.reverse, rest) := by
  cases rest with
  | nil => rfl
  | cons x _ =>
      cases x <;> simp_all [Stops, extract_moves_ext] <;> rfl

theorem extract_moves_ext_skip (ms rest : List LTL.instruction) (hms : ∀ x ∈ ms, isLMove x = true)
    (hrest : Stops rest) (acc : moves) :
    ∃ mv, extract_moves_ext acc (ms ++ rest) = (mv, rest) := by
  induction ms generalizing acc with
  | nil => exact ⟨_, extract_moves_ext_stop acc rest hrest⟩
  | cons x ms ih =>
      have hx := hms x (by simp)
      have hms' : ∀ y ∈ ms, isLMove y = true := fun y hy => hms y (by simp [hy])
      cases x with
      | Lgetstack sl ofs ty dst =>
          obtain ⟨mv, h⟩ := ih hms' (MV (S sl ofs ty) (R dst) :: acc)
          exact ⟨mv, by simpa [extract_moves_ext] using h⟩
      | Lsetstack src sl ofs ty =>
          obtain ⟨mv, h⟩ := ih hms' (MV (R src) (S sl ofs ty) :: acc)
          exact ⟨mv, by simpa [extract_moves_ext] using h⟩
      | Lop op args res =>
          simp only [isLMove, Option.isSome_iff_exists] at hx
          obtain ⟨arg, harg⟩ := hx
          have hop : op = .Omove ∧ args = [arg] := by
            unfold is_move_operation at harg
            split at harg <;> simp_all
          obtain ⟨rfl, rfl⟩ := hop
          obtain ⟨mv, h⟩ := ih hms' (MV (R arg) (R res) :: acc)
          exact ⟨mv, by simpa [extract_moves_ext, classify_operation] using h⟩
      | _ => simp [isLMove] at hx

/-! ## Decidable-equality helpers -/

theorem check_succ_branch (s : RTL.node) (b : List LTL.instruction) :
    check_succ s (LTL.Lbranch s :: b) = true := by
  simp only [check_succ]
  cases h : CompCert4Lean.Lib.Coqlib.peq s s with
  | left _ => rfl
  | right h' => exact absurd rfl h'

theorem splitlong_false : CompCert4Lean.X86_64.Archi.splitlong = false := rfl

/-- `Sumbool`-valued decision procedures decide reflexive instances `left`. -/
theorem sumbool_refl {P : Prop} (x : Sumbool P (¬ P)) (hp : P) : ∃ h, x = .left h := by
  cases x with
  | left h => exact ⟨h, rfl⟩
  | right h => exact absurd hp h

/-! ## The block grammar -/

/-- Every instruction is a move `extract_moves` absorbs. -/
def AllMoves (ms : List LTL.instruction) : Prop := ∀ x ∈ ms, isLMove x = true

theorem allMoves_append {ms ms' : List LTL.instruction} (h : AllMoves ms) (h' : AllMoves ms') :
    AllMoves (ms ++ ms') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- Blocks `pair_instr_block` pairs with an RTL instruction: moves, the
instruction's LTL counterpart (absent for dead operations and loads), moves
where the checker extracts them, and the terminator. -/
def LShaped : RTL.instruction → List LTL.instruction → Prop
  | .Inop s, b => ∃ ms, AllMoves ms ∧ b = ms ++ [.Lbranch s]
  | .Iop op args _ s, b => ∃ ms ms', AllMoves ms ∧ AllMoves ms' ∧
      (b = ms ++ ms' ++ [.Lbranch s] ∨
        ∃ args' res', args'.length = args.length ∧
          b = ms ++ .Lop op args' res' :: ms' ++ [.Lbranch s])
  | .Iload chunk addr _ _ s, b => ∃ ms ms', AllMoves ms ∧ AllMoves ms' ∧
      (b = ms ++ ms' ++ [.Lbranch s] ∨
        ∃ args' dst', b = ms ++ .Lload chunk addr args' dst' :: ms' ++ [.Lbranch s])
  | .Istore chunk addr _ _ s, b => ∃ ms args' src', AllMoves ms ∧
      b = ms ++ [.Lstore chunk addr args' src', .Lbranch s]
  | .Icall sg _ _ _ s, b => ∃ ms ms' ros', AllMoves ms ∧ AllMoves ms' ∧
      b = ms ++ .Lcall sg ros' :: ms' ++ [.Lbranch s]
  | .Itailcall sg _ _, b => ∃ ms ros', AllMoves ms ∧ b = ms ++ [.Ltailcall sg ros']
  | .Ibuiltin ef _ _ s, b => ∃ ms ms' args' res', AllMoves ms ∧ AllMoves ms' ∧
      b = ms ++ .Lbuiltin ef args' res' :: ms' ++ [.Lbranch s]
  | .Icond cond _ s1 s2, b => ∃ ms args', AllMoves ms ∧ b = ms ++ [.Lcond cond args' s1 s2]
  | .Ijumptable _ tbl, b => ∃ ms arg', AllMoves ms ∧ b = ms ++ [.Ljumptable arg' tbl]
  | .Ireturn _, b => ∃ ms, AllMoves ms ∧ b = ms ++ [.Lreturn]

private theorem stopsOp_branch (s : RTL.node) : StopsOp [.Lbranch s] := trivial
private theorem stops_branch (s : RTL.node) : Stops [.Lbranch s] := trivial

theorem pair_Iop_block_dead (op : operation) (args : List reg) (res : reg) (s : RTL.node)
    (ms : List LTL.instruction) (hms : AllMoves ms) :
    ∃ sh, pair_Iop_block op args res s (ms ++ [.Lbranch s]) = some sh ∧
      successors_block_shape sh = [s] := by
  obtain ⟨mv, h⟩ := extract_moves_skip ms [.Lbranch s] hms (stopsOp_branch s) []
  refine ⟨BSopdead op args res mv s, ?_, rfl⟩
  unfold pair_Iop_block
  erw [h]
  simp only
  erw [check_succ_branch s []]
  rfl

theorem pair_Iop_block_some (op : operation) (args : List reg) (res : reg) (s : RTL.node)
    (ms ms' : List LTL.instruction) (hms : AllMoves ms) (hms' : AllMoves ms')
    (args' : List mreg) (res' : mreg) :
    ∃ sh, pair_Iop_block op args res s (ms ++ .Lop op args' res' :: ms' ++ [.Lbranch s]) = some sh ∧
      successors_block_shape sh = [s] := by
  cases hmove : is_move_operation op args' with
  | some a =>
      have hall : AllMoves (ms ++ .Lop op args' res' :: ms') := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hms x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · simp [isLMove, hmove]
          · exact hms' x hx
      have := pair_Iop_block_dead op args res s _ hall
      simpa [List.append_assoc] using this
  | none =>
      obtain ⟨mv1, h1⟩ := extract_moves_skip ms (.Lop op args' res' :: ms' ++ [.Lbranch s])
        hms (by simp [StopsOp, hmove]) []
      obtain ⟨mv2, h2⟩ := extract_moves_skip ms' [.Lbranch s] hms' (stopsOp_branch s) []
      obtain ⟨he, hop⟩ := sumbool_refl (eq_operation op op) rfl
      refine ⟨BSop op args res mv1 args' res' mv2 s, ?_, rfl⟩
      have h1' : extract_moves [] (ms ++ LTL.Lop op args' res' :: ms' ++ [LTL.Lbranch s]) =
          (mv1, LTL.Lop op args' res' :: ms' ++ [LTL.Lbranch s]) := by
        simpa [List.append_assoc] using h1
      unfold pair_Iop_block
      erw [h1']
      simp only [List.cons_append]
      erw [h2]
      simp only
      erw [check_succ_branch s [], hop]
      rfl

private theorem reassoc (ms : List LTL.instruction) (x : LTL.instruction) (l m : List LTL.instruction) :
    ms ++ x :: l ++ m = ms ++ x :: (l ++ m) := by simp

theorem pair_instr_block_of_shaped (i : RTL.instruction) (b : List LTL.instruction)
    (h : LShaped i b) :
    ∃ sh, pair_instr_block i b = some sh ∧ successors_block_shape sh = RTL.successors_instr i := by
  cases i with
  | Inop s =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨mv, h1⟩ := extract_moves_skip ms [.Lbranch s] hms (stopsOp_branch s) []
      refine ⟨BSnop mv s, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [h1]
      simp only
      erw [check_succ_branch s []]
      rfl
  | Iop op args res s =>
      obtain ⟨ms, ms', hms, hms', hb⟩ := h
      have hP : ∃ sh, pair_Iop_block op args res s b = some sh ∧ successors_block_shape sh = [s] := by
        rcases hb with rfl | ⟨args', res', _, rfl⟩
        · exact pair_Iop_block_dead op args res s (ms ++ ms') (allMoves_append hms hms')
        · exact pair_Iop_block_some op args res s ms ms' hms hms' args' res'
      have hM : ∀ arg, op = .Omove → args = [arg] →
          ∃ mv, extract_moves [] b = (mv, [.Lbranch s]) := by
        intro arg hop hargs
        subst hop hargs
        rcases hb with rfl | ⟨args', res', hlen, rfl⟩
        · exact extract_moves_skip (ms ++ ms') [.Lbranch s] (allMoves_append hms hms')
            (stopsOp_branch s) []
        · obtain ⟨a', rfl⟩ : ∃ a', args' = [a'] := by
            match args', hlen with
            | [a'], _ => exact ⟨a', rfl⟩
          have hall : AllMoves (ms ++ .Lop .Omove [a'] res' :: ms') := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hms x hx
            · rcases List.mem_cons.mp hx with rfl | hx
              · rfl
              · exact hms' x hx
          simpa [List.append_assoc] using
            extract_moves_skip _ [.Lbranch s] hall (stopsOp_branch s) []
      simp only [pair_instr_block]
      split
      next =>
        obtain ⟨mv, hm⟩ := hM _ rfl rfl
        erw [hm]
        simp only
        erw [check_succ_branch s []]
        exact ⟨_, rfl, rfl⟩
      all_goals first
        | exact hP
        | (simp only [splitlong_false, Bool.false_eq_true, ↓reduceIte]; exact hP)
  | Iload chunk addr args dst s =>
      obtain ⟨ms, ms', hms, hms', hb⟩ := h
      rcases hb with rfl | ⟨args', dst', rfl⟩
      · obtain ⟨mv, h1⟩ := extract_moves_skip (ms ++ ms') [.Lbranch s]
          (allMoves_append hms hms') (stopsOp_branch s) []
        refine ⟨BSloaddead chunk addr args dst mv s, ?_, rfl⟩
        simp only [pair_instr_block]
        erw [h1]
        simp only
        erw [check_succ_branch s []]
        rfl
      · obtain ⟨mv1, h1⟩ := extract_moves_skip ms (.Lload chunk addr args' dst' :: (ms' ++ [.Lbranch s]))
          hms trivial []
        obtain ⟨mv2, h2⟩ := extract_moves_skip ms' [.Lbranch s] hms' (stopsOp_branch s) []
        obtain ⟨_, hc⟩ := sumbool_refl (chunk_eq chunk chunk) rfl
        obtain ⟨_, ha⟩ := sumbool_refl (eq_addressing addr addr) rfl
        refine ⟨BSload chunk addr args dst mv1 args' dst' mv2 s, ?_, rfl⟩
        simp only [pair_instr_block]
        erw [reassoc, h1]
        simp only [splitlong_false, Bool.and_false]
        erw [h2]
        simp only
        erw [check_succ_branch s [], hc, ha]
        rfl
  | Istore chunk addr args src s =>
      obtain ⟨ms, args', src', hms, rfl⟩ := h
      obtain ⟨mv1, h1⟩ := extract_moves_skip ms [.Lstore chunk addr args' src', .Lbranch s]
        hms trivial []
      obtain ⟨_, hc⟩ := sumbool_refl (chunk_eq chunk chunk) rfl
      obtain ⟨_, ha⟩ := sumbool_refl (eq_addressing addr addr) rfl
      refine ⟨BSstore chunk addr args src mv1 args' src' s, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [h1]
      simp only [splitlong_false, Bool.and_false]
      erw [check_succ_branch s [], hc, ha]
      rfl
  | Icall sg ros args res s =>
      obtain ⟨ms, ms', ros', hms, hms', rfl⟩ := h
      obtain ⟨mv1, h1⟩ := extract_moves_ext_skip ms (.Lcall sg ros' :: (ms' ++ [.Lbranch s]))
        hms trivial []
      obtain ⟨mv2, h2⟩ := extract_moves_ext_skip ms' [.Lbranch s] hms' (stops_branch s) []
      obtain ⟨_, hsg⟩ := sumbool_refl (signature_eq sg sg) rfl
      refine ⟨BScall sg ros args res mv1 ros' mv2 s, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [reassoc, h1]
      simp only
      erw [h2]
      simp only
      erw [check_succ_branch s [], hsg]
      rfl
  | Itailcall sg ros args =>
      obtain ⟨ms, ros', hms, rfl⟩ := h
      obtain ⟨mv1, h1⟩ := extract_moves_ext_skip ms [.Ltailcall sg ros'] hms trivial []
      obtain ⟨_, hsg⟩ := sumbool_refl (signature_eq sg sg) rfl
      refine ⟨BStailcall sg ros args mv1 ros', ?_, rfl⟩
      simp only [pair_instr_block]
      erw [h1]
      simp only
      erw [hsg]
      rfl
  | Ibuiltin ef args res s =>
      obtain ⟨ms, ms', args', res', hms, hms', rfl⟩ := h
      obtain ⟨mv1, h1⟩ := extract_moves_skip ms (.Lbuiltin ef args' res' :: (ms' ++ [.Lbranch s]))
        hms trivial []
      obtain ⟨mv2, h2⟩ := extract_moves_skip ms' [.Lbranch s] hms' (stopsOp_branch s) []
      obtain ⟨_, hef⟩ := sumbool_refl (external_function_eq ef ef) rfl
      refine ⟨BSbuiltin ef args res mv1 args' res' mv2 s, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [reassoc, h1]
      simp only
      erw [h2]
      simp only
      erw [check_succ_branch s [], hef]
      rfl
  | Icond cond args s1 s2 =>
      obtain ⟨ms, args', hms, rfl⟩ := h
      obtain ⟨mv, h1⟩ := extract_moves_skip ms [.Lcond cond args' s1 s2] hms trivial []
      obtain ⟨_, hc⟩ := sumbool_refl (eq_condition cond cond) rfl
      obtain ⟨_, h1s⟩ := sumbool_refl (CompCert4Lean.Lib.Coqlib.peq s1 s1) rfl
      obtain ⟨_, h2s⟩ := sumbool_refl (CompCert4Lean.Lib.Coqlib.peq s2 s2) rfl
      refine ⟨BScond cond args mv args' s1 s2, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [h1]
      simp only
      erw [hc, h1s, h2s]
      rfl
  | Ijumptable arg tbl =>
      obtain ⟨ms, arg', hms, rfl⟩ := h
      obtain ⟨mv, h1⟩ := extract_moves_skip ms [.Ljumptable arg' tbl] hms trivial []
      obtain ⟨_, ht⟩ := sumbool_refl (CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.list_eq_dec
        CompCert4Lean.Lib.Coqlib.peq tbl tbl) rfl
      refine ⟨BSjumptable arg mv arg' tbl, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [h1]
      simp only
      erw [ht]
      rfl
  | Ireturn arg =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨mv, h1⟩ := extract_moves_ext_skip ms [.Lreturn] hms trivial []
      refine ⟨BSreturn arg mv, ?_, rfl⟩
      simp only [pair_instr_block]
      erw [h1]

/-! ## Tokens

Each allocator stage maps every instruction of a block to a list of
instructions. What the shape check sees of an instruction is its `Tok`: a move
of any kind, or the instruction's kind together with the parameters that
`pair_instr_block` compares with the RTL instruction. `TShaped` is the block
grammar on tokens; `Pieces` relates a token list to the concatenation of
per-instruction outputs, each `Faithful` to its input, and preserves
`TShaped` (`tshaped_of_pieces`). -/

inductive Tok where
  | mv
  | op (op : operation) (arity : Nat)
  | load (chunk : memory_chunk) (addr : addressing)
  | store (chunk : memory_chunk) (addr : addressing)
  | call (sg : signature)
  | tailcall (sg : signature)
  | builtin (ef : external_function)
  | branch (s : RTL.node)
  | cond (cond : condition) (s1 s2 : RTL.node)
  | jumptable (tbl : List RTL.node)
  | ret

def AllMv (ts : List Tok) : Prop := ∀ t ∈ ts, t = .mv

theorem allMv_nil : AllMv [] := fun _ h => nomatch h

theorem allMv_append {a b : List Tok} : AllMv (a ++ b) ↔ AllMv a ∧ AllMv b := by
  simp only [AllMv, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩,
    fun ⟨ha, hb⟩ t ht => ht.elim (ha t) (hb t)⟩

theorem allMv_cons {t : Tok} {ts : List Tok} : AllMv (t :: ts) ↔ t = .mv ∧ AllMv ts := by
  simp [AllMv]

/-- The block grammar on tokens, per RTL instruction. -/
def TShaped : RTL.instruction → List Tok → Prop
  | .Inop s, b => ∃ ms, AllMv ms ∧ b = ms ++ [.branch s]
  | .Iop op args _ s, b => ∃ ms ms', AllMv ms ∧ AllMv ms' ∧
      (b = ms ++ ms' ++ [.branch s] ∨ b = ms ++ .op op args.length :: ms' ++ [.branch s])
  | .Iload chunk addr _ _ s, b => ∃ ms ms', AllMv ms ∧ AllMv ms' ∧
      (b = ms ++ ms' ++ [.branch s] ∨ b = ms ++ .load chunk addr :: ms' ++ [.branch s])
  | .Istore chunk addr _ _ s, b => ∃ ms, AllMv ms ∧ b = ms ++ [.store chunk addr, .branch s]
  | .Icall sg _ _ _ s, b => ∃ ms ms', AllMv ms ∧ AllMv ms' ∧
      b = ms ++ .call sg :: ms' ++ [.branch s]
  | .Itailcall sg _ _, b => ∃ ms, AllMv ms ∧ b = ms ++ [.tailcall sg]
  | .Ibuiltin ef _ _ s, b => ∃ ms ms', AllMv ms ∧ AllMv ms' ∧
      b = ms ++ .builtin ef :: ms' ++ [.branch s]
  | .Icond cond _ s1 s2, b => ∃ ms, AllMv ms ∧ b = ms ++ [.cond cond s1 s2]
  | .Ijumptable _ tbl, b => ∃ ms, AllMv ms ∧ b = ms ++ [.jumptable tbl]
  | .Ireturn _, b => ∃ ms, AllMv ms ∧ b = ms ++ [.ret]

/-- What a stage may turn one instruction into: moves stay moves; operations
and loads may disappear (dead code) or gain moves on both sides; builtins gain
moves on both sides; branches are kept; other instructions gain moves before. -/
def Faithful : Tok → List Tok → Prop
  | .mv, o => AllMv o
  | t@(.op ..), o | t@(.load ..), o =>
      AllMv o ∨ ∃ pre post, AllMv pre ∧ AllMv post ∧ o = pre ++ t :: post
  | t@(.builtin _), o => ∃ pre post, AllMv pre ∧ AllMv post ∧ o = pre ++ t :: post
  | t@(.branch _), o => o = [t]
  | t, o => ∃ pre, AllMv pre ∧ o = pre ++ [t]

/-- `o` concatenates outputs faithful to the tokens of `ts`, in order. -/
inductive Pieces : List Tok → List Tok → Prop where
  | nil : Pieces [] []
  | cons {t ts o os} : Faithful t o → Pieces ts os → Pieces (t :: ts) (o ++ os)

theorem Pieces.append {a oa b ob : List Tok} (ha : Pieces a oa) (hb : Pieces b ob) :
    Pieces (a ++ b) (oa ++ ob) := by
  induction ha with
  | nil => simpa using hb
  | cons hf _ ih => simpa [List.append_assoc] using Pieces.cons hf ih

theorem Pieces.split {a b o : List Tok} (h : Pieces (a ++ b) o) :
    ∃ oa ob, o = oa ++ ob ∧ Pieces a oa ∧ Pieces b ob := by
  induction a generalizing o with
  | nil => exact ⟨[], o, rfl, .nil, h⟩
  | cons t a ih =>
      cases h with
      | cons hf hrest =>
          obtain ⟨oa, ob, rfl, ha, hb⟩ := ih hrest
          exact ⟨_ ++ oa, ob, by simp, .cons hf ha, hb⟩

theorem Pieces.single {t : Tok} {o : List Tok} (h : Pieces [t] o) : Faithful t o := by
  cases h with
  | cons hf hrest => cases hrest; simpa using hf

theorem Pieces.allMv {a o : List Tok} (h : Pieces a o) (ha : AllMv a) : AllMv o := by
  induction h with
  | nil => exact allMv_nil
  | cons hf _ ih =>
      obtain ⟨rfl, hts⟩ := allMv_cons.mp ha
      exact allMv_append.mpr ⟨hf, ih hts⟩

/-- Splits a `Pieces` over `ms ++ t :: ms' ++ tail` into its parts. -/
theorem Pieces.split3 {ms ms' tail o : List Tok} {t : Tok} (h : Pieces (ms ++ t :: ms' ++ tail) o) :
    ∃ o1 o2 o3 o4, o = o1 ++ o2 ++ o3 ++ o4 ∧ Pieces ms o1 ∧ Faithful t o2 ∧
      Pieces ms' o3 ∧ Pieces tail o4 := by
  obtain ⟨o1, r, rfl, h1, hr⟩ := Pieces.split (a := ms) (b := t :: ms' ++ tail)
    (by simpa [List.append_assoc] using h)
  obtain ⟨o2, r, rfl, h2, hr⟩ := Pieces.split (a := [t]) (b := ms' ++ tail) hr
  obtain ⟨o3, o4, rfl, h3, h4⟩ := Pieces.split hr
  exact ⟨o1, o2, o3, o4, by simp [List.append_assoc], h1, h2.single, h3, h4⟩

theorem Pieces.split2 {ms tail o : List Tok} {t : Tok} (h : Pieces (ms ++ t :: tail) o) :
    ∃ o1 o2 o4, o = o1 ++ o2 ++ o4 ∧ Pieces ms o1 ∧ Faithful t o2 ∧ Pieces tail o4 := by
  obtain ⟨o1, o2, o3, o4, rfl, h1, h2, h3, h4⟩ := Pieces.split3 (ms' := []) (by simpa using h)
  cases h3
  exact ⟨o1, o2, o4, by simp, h1, h2, h4⟩

private theorem branch_out {s : RTL.node} {o : List Tok} (h : Pieces [.branch s] o) :
    o = [.branch s] := h.single

/-- Faithful per-instruction outputs preserve the block grammar. -/
theorem tshaped_of_pieces (i : RTL.instruction) {ts o : List Tok} (hp : Pieces ts o)
    (h : TShaped i ts) : TShaped i o := by
  cases i with
  | Inop s =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨o1, o2, rfl, h1, h2⟩ := hp.split
      rw [branch_out h2]
      exact ⟨o1, h1.allMv hms, rfl⟩
  | Iop op args res s =>
      obtain ⟨ms, ms', hms, hms', hb | hb⟩ := h <;> subst hb
      · obtain ⟨o1, o2, rfl, h1, h2⟩ := hp.split
        obtain ⟨o3, o4, rfl, h3, h4⟩ := h1.split
        rw [branch_out h2]
        exact ⟨o3, o4, h3.allMv hms, h4.allMv hms', .inl rfl⟩
      · obtain ⟨o1, o2, o3, o4, rfl, h1, h2, h3, h4⟩ := hp.split3
        rw [branch_out h4]
        rcases h2 with h2 | ⟨pre, post, hpre, hpost, rfl⟩
        · exact ⟨o1, o2 ++ o3, h1.allMv hms, allMv_append.mpr ⟨h2, h3.allMv hms'⟩,
            .inl (by simp)⟩
        · exact ⟨o1 ++ pre, post ++ o3, allMv_append.mpr ⟨h1.allMv hms, hpre⟩,
            allMv_append.mpr ⟨hpost, h3.allMv hms'⟩, .inr (by simp)⟩
  | Iload chunk addr args dst s =>
      obtain ⟨ms, ms', hms, hms', hb | hb⟩ := h <;> subst hb
      · obtain ⟨o1, o2, rfl, h1, h2⟩ := hp.split
        obtain ⟨o3, o4, rfl, h3, h4⟩ := h1.split
        rw [branch_out h2]
        exact ⟨o3, o4, h3.allMv hms, h4.allMv hms', .inl rfl⟩
      · obtain ⟨o1, o2, o3, o4, rfl, h1, h2, h3, h4⟩ := hp.split3
        rw [branch_out h4]
        rcases h2 with h2 | ⟨pre, post, hpre, hpost, rfl⟩
        · exact ⟨o1, o2 ++ o3, h1.allMv hms, allMv_append.mpr ⟨h2, h3.allMv hms'⟩,
            .inl (by simp)⟩
        · exact ⟨o1 ++ pre, post ++ o3, allMv_append.mpr ⟨h1.allMv hms, hpre⟩,
            allMv_append.mpr ⟨hpost, h3.allMv hms'⟩, .inr (by simp)⟩
  | Istore chunk addr args src s =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨o1, o2, o4, rfl, h1, ⟨pre, hpre, rfl⟩, h4⟩ := hp.split2
      rw [branch_out h4]
      exact ⟨o1 ++ pre, allMv_append.mpr ⟨h1.allMv hms, hpre⟩, by simp⟩
  | Icall sg ros args res s =>
      obtain ⟨ms, ms', hms, hms', rfl⟩ := h
      obtain ⟨o1, o2, o3, o4, rfl, h1, ⟨pre, hpre, rfl⟩, h3, h4⟩ := hp.split3
      rw [branch_out h4]
      exact ⟨o1 ++ pre, o3, allMv_append.mpr ⟨h1.allMv hms, hpre⟩, h3.allMv hms', by simp⟩
  | Itailcall sg ros args =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨o1, o2, o4, rfl, h1, ⟨pre, hpre, rfl⟩, h4⟩ := hp.split2
      cases h4
      exact ⟨o1 ++ pre, allMv_append.mpr ⟨h1.allMv hms, hpre⟩, by simp⟩
  | Ibuiltin ef args res s =>
      obtain ⟨ms, ms', hms, hms', rfl⟩ := h
      obtain ⟨o1, o2, o3, o4, rfl, h1, ⟨pre, post, hpre, hpost, rfl⟩, h3, h4⟩ := hp.split3
      rw [branch_out h4]
      exact ⟨o1 ++ pre, post ++ o3, allMv_append.mpr ⟨h1.allMv hms, hpre⟩,
        allMv_append.mpr ⟨hpost, h3.allMv hms'⟩, by simp⟩
  | Icond cond args s1 s2 =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨o1, o2, o4, rfl, h1, ⟨pre, hpre, rfl⟩, h4⟩ := hp.split2
      cases h4
      exact ⟨o1 ++ pre, allMv_append.mpr ⟨h1.allMv hms, hpre⟩, by simp⟩
  | Ijumptable arg tbl =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨o1, o2, o4, rfl, h1, ⟨pre, hpre, rfl⟩, h4⟩ := hp.split2
      cases h4
      exact ⟨o1 ++ pre, allMv_append.mpr ⟨h1.allMv hms, hpre⟩, by simp⟩
  | Ireturn arg =>
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨o1, o2, o4, rfl, h1, ⟨pre, hpre, rfl⟩, h4⟩ := hp.split2
      cases h4
      exact ⟨o1 ++ pre, allMv_append.mpr ⟨h1.allMv hms, hpre⟩, by simp⟩

/-! ## LTL tokens -/

def ltok : LTL.instruction → Tok
  | .Lgetstack .. | .Lsetstack .. => .mv
  | .Lop op args _ => if (is_move_operation op args).isSome then .mv else .op op args.length
  | .Lload chunk addr _ _ => .load chunk addr
  | .Lstore chunk addr _ _ => .store chunk addr
  | .Lcall sg _ => .call sg
  | .Ltailcall sg _ => .tailcall sg
  | .Lbuiltin ef _ _ => .builtin ef
  | .Lbranch s => .branch s
  | .Lcond cond _ s1 s2 => .cond cond s1 s2
  | .Ljumptable _ tbl => .jumptable tbl
  | .Lreturn => .ret

theorem ltok_mv {x : LTL.instruction} (h : ltok x = .mv) : isLMove x = true := by
  cases x <;> simp_all [ltok, isLMove, Option.isSome_iff_ne_none]

theorem allMoves_of_map {b : List LTL.instruction} (h : AllMv (b.map ltok)) : AllMoves b :=
  fun _ hx => ltok_mv (h _ (List.mem_map_of_mem hx))

/-- Inverts `b.map ltok = ms ++ t :: ms' ++ tail`. -/
private theorem map_split3 {b : List LTL.instruction} {ms ms' tail : List Tok} {t : Tok}
    (h : b.map ltok = ms ++ t :: ms' ++ tail) :
    ∃ bm x bm' bt, b = bm ++ x :: bm' ++ bt ∧ bm.map ltok = ms ∧ ltok x = t ∧
      bm'.map ltok = ms' ∧ bt.map ltok = tail := by
  rw [List.append_assoc, List.map_eq_append_iff] at h
  obtain ⟨bm, r, rfl, h1, h2⟩ := h
  rw [List.cons_append, List.map_eq_cons_iff] at h2
  obtain ⟨x, r, rfl, hx, h2⟩ := h2
  rw [List.map_eq_append_iff] at h2
  obtain ⟨bm', bt, rfl, h3, h4⟩ := h2
  exact ⟨bm, x, bm', bt, by simp, h1, hx, h3, h4⟩

private theorem map_split2 {b : List LTL.instruction} {ms tail : List Tok} {t : Tok}
    (h : b.map ltok = ms ++ t :: tail) :
    ∃ bm x bt, b = bm ++ x :: bt ∧ bm.map ltok = ms ∧ ltok x = t ∧ bt.map ltok = tail := by
  obtain ⟨bm, x, bm', bt, rfl, h1, hx, h3, h4⟩ := map_split3 (ms' := []) (by simpa using h)
  cases bm' with
  | nil => exact ⟨bm, x, bt, by simp, h1, hx, h4⟩
  | cons _ _ => simp at h3

private theorem map_branch {bt : List LTL.instruction} {s : RTL.node}
    (h : bt.map ltok = [.branch s]) : bt = [.Lbranch s] := by
  rw [List.map_eq_singleton_iff] at h
  obtain ⟨y, rfl, hy⟩ := h
  cases y <;> simp only [ltok] at hy <;>
    first | (cases hy; rfl) | (split at hy <;> cases hy) | cases hy

private theorem map_single {bt : List LTL.instruction} {t : Tok}
    (h : bt.map ltok = [t]) : ∃ y, bt = [y] ∧ ltok y = t := by
  rw [List.map_eq_singleton_iff] at h
  exact h

private theorem map_nil {bt : List LTL.instruction} (h : bt.map ltok = []) : bt = [] :=
  List.map_eq_nil_iff.mp h

/-- The token grammar on emitted LTL gives the LTL block grammar. -/
theorem lshaped_of_tshaped (i : RTL.instruction) (b : List LTL.instruction)
    (h : TShaped i (b.map ltok)) : LShaped i b := by
  cases i with
  | Inop s =>
      obtain ⟨ms, hms, hb⟩ := h
      rw [List.map_eq_append_iff] at hb
      obtain ⟨bm, bt, rfl, h1, h2⟩ := hb
      subst h1
      exact ⟨bm, allMoves_of_map hms, by rw [map_branch h2]⟩
  | Iop op args res s =>
      obtain ⟨ms, ms', hms, hms', hb | hb⟩ := h
      · rw [List.map_eq_append_iff] at hb
        obtain ⟨bm, bt, rfl, h1, h2⟩ := hb
        rw [List.map_eq_append_iff] at h1
        obtain ⟨b1, b2, rfl, rfl, rfl⟩ := h1
        exact ⟨b1, b2, allMoves_of_map hms, allMoves_of_map hms', .inl (by rw [map_branch h2])⟩
      · obtain ⟨bm, x, bm', bt, rfl, rfl, hx, rfl, h4⟩ := map_split3 hb
        rw [map_branch h4]
        cases x <;> simp only [ltok] at hx
        all_goals try (cases hx; done)
        rename_i op' args' res'
        split at hx
        · cases hx
        · injection hx with h1 h2
          subst h1
          exact ⟨bm, bm', allMoves_of_map hms, allMoves_of_map hms', .inr ⟨args', res', h2, rfl⟩⟩
  | Iload chunk addr args dst s =>
      obtain ⟨ms, ms', hms, hms', hb | hb⟩ := h
      · rw [List.map_eq_append_iff] at hb
        obtain ⟨bm, bt, rfl, h1, h2⟩ := hb
        rw [List.map_eq_append_iff] at h1
        obtain ⟨b1, b2, rfl, rfl, rfl⟩ := h1
        exact ⟨b1, b2, allMoves_of_map hms, allMoves_of_map hms', .inl (by rw [map_branch h2])⟩
      · obtain ⟨bm, x, bm', bt, rfl, rfl, hx, rfl, h4⟩ := map_split3 hb
        rw [map_branch h4]
        cases x <;> simp only [ltok] at hx
        all_goals try (cases hx; done)
        all_goals try (split at hx <;> cases hx; done)
        cases hx
        exact ⟨bm, bm', allMoves_of_map hms, allMoves_of_map hms', .inr ⟨_, _, rfl⟩⟩
  | Istore chunk addr args src s =>
      obtain ⟨ms, hms, hb⟩ := h
      obtain ⟨bm, x, bt, rfl, rfl, hx, h4⟩ := map_split2 hb
      rw [map_branch h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      cases hx
      exact ⟨bm, _, _, allMoves_of_map hms, rfl⟩
  | Icall sg ros args res s =>
      obtain ⟨ms, ms', hms, hms', hb⟩ := h
      obtain ⟨bm, x, bm', bt, rfl, rfl, hx, rfl, h4⟩ := map_split3 hb
      rw [map_branch h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      cases hx
      exact ⟨bm, bm', _, allMoves_of_map hms, allMoves_of_map hms', rfl⟩
  | Itailcall sg ros args =>
      obtain ⟨ms, hms, hb⟩ := h
      obtain ⟨bm, x, bt, rfl, rfl, hx, h4⟩ := map_split2 hb
      rw [map_nil h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      cases hx
      exact ⟨bm, _, allMoves_of_map hms, rfl⟩
  | Ibuiltin ef args res s =>
      obtain ⟨ms, ms', hms, hms', hb⟩ := h
      obtain ⟨bm, x, bm', bt, rfl, rfl, hx, rfl, h4⟩ := map_split3 hb
      rw [map_branch h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      cases hx
      exact ⟨bm, bm', _, _, allMoves_of_map hms, allMoves_of_map hms', rfl⟩
  | Icond cond args s1 s2 =>
      obtain ⟨ms, hms, hb⟩ := h
      obtain ⟨bm, x, bt, rfl, rfl, hx, h4⟩ := map_split2 hb
      rw [map_nil h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      cases hx
      exact ⟨bm, _, allMoves_of_map hms, rfl⟩
  | Ijumptable arg tbl =>
      obtain ⟨ms, hms, hb⟩ := h
      obtain ⟨bm, x, bt, rfl, rfl, hx, h4⟩ := map_split2 hb
      rw [map_nil h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      cases hx
      exact ⟨bm, _, allMoves_of_map hms, rfl⟩
  | Ireturn arg =>
      obtain ⟨ms, hms, hb⟩ := h
      obtain ⟨bm, x, bt, rfl, rfl, hx, h4⟩ := map_split2 hb
      rw [map_nil h4]
      cases x <;> simp only [ltok] at hx
      all_goals try (cases hx; done)
      all_goals try (split at hx <;> cases hx; done)
      exact ⟨bm, allMoves_of_map hms, rfl⟩

/-- Emitted LTL in the token grammar pairs with its RTL instruction. -/
theorem pair_instr_block_of_tshaped (i : RTL.instruction) (b : List LTL.instruction)
    (h : TShaped i (b.map ltok)) :
    ∃ sh, pair_instr_block i b = some sh ∧ successors_block_shape sh = RTL.successors_instr i :=
  pair_instr_block_of_shaped i b (lshaped_of_tshaped i b h)

theorem emitMove_moves {a b : loc} {c : List LTL.instruction} (h : emitMove a b = .ok c) : AllMoves c := by
  unfold emitMove at h
  split at h
  · cases h; intro x hx; cases hx
  · split at h <;> cases h <;> intro x hx <;> simp at hx <;> subst hx <;> rfl

theorem emitParallelCopy_moves {a b : loc} {t1 t2 : mreg} {c : List LTL.instruction}
    (h : emitParallelCopy a b t1 t2 = .ok c) : AllMoves c := by
  unfold emitParallelCopy at h
  split at h
  · cases h; intro x hx; cases hx
  · split at h
    · cases h; intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl
    · exact emitMove_moves h

/-! ## Emission -/

theorem parallelMoves_moves (t1 t2 : mreg) (moves : List (loc × loc)) (n : Nat)
    (code : List LTL.instruction) (hs : MovesSafe t1 t2 moves) (r : List LTL.instruction × Nat)
    (hc : AllMoves code) : parallelMoves t1 t2 moves n code hs = .ok r → AllMoves r.1 := by
  fun_induction parallelMoves t1 t2 moves n code hs generalizing r
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (cases h; exact hc)
    | (rename_i ih
       refine ih r ?_ h
       repeat' apply allMoves_append
       all_goals first
         | exact hc
         | -- the pieces of `anySaveCode`
           (split <;> intro x hx <;> simp at hx <;>
             first | (subst hx; rfl) | (rcases hx with rfl | rfl <;> rfl))
         | exact emitMove_moves (by assumption)
         | exact emitParallelCopy_moves (by assumption))


theorem resolveParallelMoves_moves {ss ds : List loc} {t1 t2 : mreg} {n : Nat} {r}
    (h : resolveParallelMoves ss ds t1 t2 n = .ok r) : AllMoves r.1 := by
  unfold resolveParallelMoves at h
  by_cases hd : ((ss ++ ds).all fun location => locDisjoint location (R t1) && locDisjoint location (R t2)) = true
  · rw [dite_eq_left_of_eq_true (eq_true hd)] at h
    simp only at h
    split at h
    · split at h
      · exact parallelMoves_moves _ _ _ _ _ _ _ (fun x hx => by simp at hx) h
      · cases h
    · cases h
  · rw [dite_eq_right_of_eq_false (eq_false hd)] at h
    simp only at h
    split at h
    · split at h <;> cases h
    · cases h

def xtok : XInstruction → Tok
  | .move .. | .reload .. | .spill .. | .parmove .. => .mv
  | .op op args _ => .op op args.length
  | .load chunk addr _ _ => .load chunk addr
  | .store chunk addr _ _ => .store chunk addr
  | .call sg _ _ _ => .call sg
  | .tailcall sg _ _ => .tailcall sg
  | .builtin ef _ _ => .builtin ef
  | .branch s => .branch s
  | .cond cond _ s1 s2 => .cond cond s1 s2
  | .jumptable _ tbl => .jumptable tbl
  | .ret _ => .ret

theorem ltok_of_isLMove {x : LTL.instruction} (h : isLMove x = true) : ltok x = .mv := by
  cases x <;> simp_all [ltok, isLMove]

theorem allMv_map_of_allMoves {b : List LTL.instruction} (h : AllMoves b) : AllMv (b.map ltok) := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  exact ltok_of_isLMove (h x hx)

theorem mapM_length {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l'.length = l.length
  | [], l', h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | a :: l, l', h => by
      simp only [List.mapM_cons, bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i b _ l'' hl
          simp [pure, Except.pure] at h
          subst h
          simp [mapM_length hl]

theorem faithful_op_emit {op : operation} {pre : List LTL.instruction} {a : List mreg} {d : mreg}
    {k : Nat} (hpre : AllMoves pre) (ha : a.length = k) :
    Faithful (.op op k) ((pre ++ [LTL.Lop op a d]).map ltok) := by
  subst ha
  simp only [List.map_append, List.map_cons, List.map_nil, ltok]
  split
  · exact .inl (allMv_append.mpr ⟨allMv_map_of_allMoves hpre, by simp [AllMv]⟩)
  · exact .inr ⟨_, [], allMv_map_of_allMoves hpre, allMv_nil, rfl⟩

theorem faithful_pre {t : Tok} {y : LTL.instruction} (hy : ltok y = t)
    (ht : ∀ pre, Faithful t (pre ++ [t]) ↔ AllMv pre) : Faithful t ([y].map ltok) := by
  simpa [hy] using (ht []).mpr allMv_nil

theorem emitInstruction_faithful (coloring : Coloring) (x : XInstruction) (n : Nat) {code n'}
    (h : emitInstruction coloring x n = .ok (code, n')) : Faithful (xtok x) (code.map ltok) := by
  cases x with
  | op operation args res =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      rename_i v hv
      split at h
      · cases h
      split at h
      · split at h
        · split at h
          · split at h
            · cases h
            · cases h
              rename_i hmv
              have := mapM_length hv
              exact faithful_op_emit (emitMove_moves hmv) (by simp_all)
          · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · cases h
        exact faithful_op_emit (pre := []) (fun _ h => by simp at h) (mapM_length hv)
  | parmove ss ds t1 t2 =>
      simp only [emitInstruction, bind, Except.bind] at h
      repeat' (split at h)
      all_goals first
        | (cases h; done)
        | exact allMv_map_of_allMoves (by
            have := resolveParallelMoves_moves h
            simpa using this)
  | _ =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals first
        | (cases h; done)
        | (cases h
           first
             | rfl
             | exact allMv_map_of_allMoves (emitMove_moves (by assumption))
             | exact ⟨[], allMv_nil, rfl⟩
             | exact .inr ⟨[], [], allMv_nil, allMv_nil, rfl⟩
             | exact ⟨[], [], allMv_nil, allMv_nil, rfl⟩)

/-! ## The emission loop -/

/-- An invariant of a `for` loop in `Except` whose body only yields. -/
theorem forIn_list_inv {α σ ε : Type} (P : List α → σ → Prop) (f : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ pre x s r, P pre s → f x s = .ok r → ∃ s', r = .yield s' ∧ P (pre ++ [x]) s') :
    ∀ (xs pre : List α) (s s' : σ), P pre s → forIn xs s f = .ok s' → P (pre ++ xs) s'
  | [], pre, s, s', hp, h => by
      simp only [List.forIn_nil, pure, Except.pure] at h
      cases h; simpa using hp
  | x :: xs, pre, s, s', hp, h => by
      simp only [List.forIn_cons, bind, Except.bind] at h
      split at h
      · cases h
      rename_i r hr
      obtain ⟨s'', rfl, hp'⟩ := hstep pre x s r hp hr
      simpa using forIn_list_inv P f hstep xs (pre ++ [x]) s'' s' hp' h

theorem forIn_array_inv {α σ ε : Type} (P : List α → σ → Prop) (f : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ pre x s r, P pre s → f x s = .ok r → ∃ s', r = .yield s' ∧ P (pre ++ [x]) s')
    (xs : Array α) (s s' : σ) (hp : P [] s) (h : forIn xs s f = .ok s') : P xs.toList s' := by
  rw [← Array.forIn_toList] at h
  simpa using forIn_list_inv P f hstep xs.toList [] s s' hp h

/-- The emitted LTL code: every block is the concatenation of faithful
emissions of the instructions of some XTL block with the same source node,
and every XTL block's source node has a block. -/
structure EmitSpec (X : XFunction) (tf : LTL.function) : Prop where
  code : ∀ pc (L : List LTL.instruction), PTree.get pc tf.fn_code = some L → ∃ blk ∈ X.blocks.toList, blk.source = pc ∧
    Pieces (blk.instructions.map xtok) (L.map ltok)
  cover : ∀ blk ∈ X.blocks.toList, ∃ L : List LTL.instruction, PTree.get blk.source tf.fn_code = some L
  sig : tf.fn_sig = X.signature
  stacksize : tf.fn_stacksize = X.stacksize
  entry : ∃ e, X.blocks[X.entry]? = some e ∧ tf.fn_entrypoint = e.source

theorem emitLTL_spec (X : XFunction) (col : Coloring) {tf : LTL.function} {r : Nat × Nat}
    (h : emitLTL X col = .ok (tf, r)) : EmitSpec X tf := by
  unfold emitLTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i st hst
  have hinv := forIn_array_inv (fun pre (st : PTree.t (List LTL.instruction) × Nat × Nat) =>
      (∀ pc L, PTree.get pc st.1 = some L → ∃ blk ∈ pre, blk.source = pc ∧
        Pieces (blk.instructions.map xtok) (L.map ltok)) ∧
      ∀ blk ∈ pre, ∃ L, PTree.get blk.source st.1 = some L) _ ?_ _ _ _ ?_ hst
  · try simp only at h
    split at h
    · rename_i e he
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨hinv.1, hinv.2, rfl, rfl, ⟨e, he, rfl⟩⟩
    · cases h
  · intro pre blk st r hp hr
    try simp only [bind, Except.bind] at hr
    split at hr
    · cases hr
    rename_i st' hst'
    have hin := forIn_list_inv (fun pre (st : Nat × Nat × List LTL.instruction) =>
        Pieces (pre.map xtok) (st.2.2.map ltok)) _ ?_ blk.instructions [] (st.2.1, st.2.2, []) _ Pieces.nil hst'
    · simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      refine ⟨_, rfl, ?_, ?_⟩
      · intro pc L hL
        dsimp only at hL
        by_cases hpc : pc = blk.source
        · subst hpc
          erw [PTree.gss] at hL
          cases hL
          exact ⟨blk, by simp, rfl, by simpa using hin⟩
        · erw [PTree.gso _ _ hpc] at hL
          obtain ⟨b, hb, h1, h2⟩ := hp.1 pc L hL
          exact ⟨b, by simp [hb], h1, h2⟩
      · intro b hb
        dsimp only
        rcases List.mem_append.mp hb with hb | hb
        · by_cases hpc : b.source = blk.source
          · exact ⟨_, by rw [hpc]; erw [PTree.gss]⟩
          · erw [PTree.gso _ _ hpc]; exact hp.2 b hb
        · simp at hb; subst hb; exact ⟨_, PTree.gss _ _ _⟩
    · intro pre x st r hp hr
      try simp only [bind, Except.bind] at hr
      split at hr
      · cases hr
      rename_i em hem
      obtain ⟨emitted, after⟩ := em
      have hf := emitInstruction_faithful col x _ hem
      obtain ⟨rm, rfl⟩ : ∃ rm, r = .yield (after, rm, st.2.2 ++ emitted) := by
        try simp only at hr
        split at hr <;> (try split at hr) <;>
          simp only [pure, Except.pure, Except.ok.injEq] at hr <;> exact ⟨_, hr.symm⟩
      refine ⟨_, rfl, ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil]
      simpa using hp.append (Pieces.cons hf Pieces.nil)
  · refine ⟨fun pc L h => ?_, fun _ h => nomatch h⟩
    rw [show PTree.get pc (PTree.empty (List LTL.instruction)) = none from PTree.gempty _ pc] at h
    cases h

/-! ## Shape matching and entry pairing for emitted code -/

/-- The XTL-side invariant the allocator stages maintain: blocks at RTL
nodes follow the token grammar of their instruction, every RTL node has a
block, and the remaining blocks (the function-entry block) are moves followed
by a branch to the RTL entry point. -/
structure XShapedFn (f : RTL.function) (X : XFunction) : Prop where
  shape : ∀ blk ∈ X.blocks.toList, ∀ i, PTree.get blk.source f.fn_code = some i →
    TShaped i (blk.instructions.map xtok)
  cover : ∀ pc i, PTree.get pc f.fn_code = some i → ∃ blk ∈ X.blocks.toList, blk.source = pc
  entryShape : ∀ blk ∈ X.blocks.toList, PTree.get blk.source f.fn_code = none →
    ∃ ms, AllMv ms ∧ blk.instructions.map xtok = ms ++ [.branch f.fn_entrypoint]
  entry : ∃ e, X.blocks[X.entry]? = some e ∧ PTree.get e.source f.fn_code = none
  sig : X.signature = f.fn_sig
  stacksize : X.stacksize = f.fn_stacksize

/-- **Shape-matching totality.** Every RTL instruction pairs with the block
emitted at its node, with the instruction's successors. -/
theorem pair_codes_total {f : RTL.function} {X : XFunction} {tf : LTL.function}
    (hx : XShapedFn f X) (he : EmitSpec X tf) (pc : RTL.node) (i : RTL.instruction)
    (hi : PTree.get pc f.fn_code = some i) :
    ∃ sh, PTree.get pc (pair_codes f tf) = some sh ∧
      successors_block_shape sh = RTL.successors_instr i := by
  obtain ⟨blk, hblk, rfl⟩ := hx.cover pc i hi
  obtain ⟨L, hL⟩ := he.cover blk hblk
  obtain ⟨blk', hblk', hsrc, hp⟩ := he.code _ L hL
  have hi' : PTree.get blk'.source f.fn_code = some i := hsrc ▸ hi
  have ht := tshaped_of_pieces i hp (hx.shape blk' hblk' i hi')
  obtain ⟨sh, hsh, hsucc⟩ := pair_instr_block_of_tshaped i L ht
  refine ⟨sh, ?_, hsucc⟩
  unfold pair_codes
  erw [PTree.gcombine_proof _ rfl, hi, hL]
  exact hsh

theorem extract_moves_ext_branch (ms : List LTL.instruction) (hms : AllMoves ms) (s : RTL.node) :
    ∃ mv, extract_moves_ext [] (ms ++ [.Lbranch s]) = (mv, [.Lbranch s]) :=
  extract_moves_ext_skip ms [.Lbranch s] hms trivial []

/-- **Entry pairing.** The function-entry block is moves followed by a branch
to the RTL entry point; frame size and signature are the source function's. -/
theorem pair_entrypoints_total {f : RTL.function} {X : XFunction} {tf : LTL.function}
    (hx : XShapedFn f X) (he : EmitSpec X tf) :
    (∃ mv, pair_entrypoints f tf = some mv) ∧ f.fn_stacksize = tf.fn_stacksize ∧
      f.fn_sig = tf.fn_sig := by
  refine ⟨?_, by rw [he.stacksize, hx.stacksize], by rw [he.sig, hx.sig]⟩
  obtain ⟨e, hex, hnone⟩ := hx.entry
  obtain ⟨e', hex', hentry⟩ := he.entry
  rw [hex] at hex'
  cases hex'
  have hmem : e ∈ X.blocks.toList := by
    obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hex
    exact Array.mem_toList_iff.mpr (hget ▸ Array.getElem_mem hlt)
  obtain ⟨L, hL⟩ := he.cover e hmem
  obtain ⟨blk, hblk, hsrc, hp⟩ := he.code _ L hL
  obtain ⟨ms, hms, hshape⟩ := hx.entryShape blk hblk (hsrc ▸ hnone)
  rw [hshape] at hp
  obtain ⟨o1, o2, hsplit, h1, h2⟩ := hp.split
  have h2' : o2 = [.branch f.fn_entrypoint] := h2.single
  subst h2'
  rw [List.map_eq_append_iff] at hsplit
  obtain ⟨L1, L2, rfl, hL1, hL2⟩ := hsplit
  have hL2' : L2 = [.Lbranch f.fn_entrypoint] := by
    rw [List.map_eq_singleton_iff] at hL2
    obtain ⟨y, rfl, hy⟩ := hL2
    cases y <;> simp only [ltok] at hy <;>
      first | (cases hy; rfl) | (split at hy <;> cases hy) | cases hy
  subst hL2'
  have hm : AllMoves L1 := allMoves_of_map (hL1 ▸ h1.allMv hms)
  obtain ⟨mv, hmv⟩ := extract_moves_ext_branch L1 hm f.fn_entrypoint
  refine ⟨mv, ?_⟩
  unfold pair_entrypoints
  rw [hentry]
  erw [hL]
  simp only
  erw [hmv]
  simp only
  erw [check_succ_branch f.fn_entrypoint []]
  rfl

/-! ## Composing faithful rewrites -/

theorem faithful_refl (t : Tok) : Faithful t [t] := by
  cases t <;> first
    | exact allMv_cons.mpr ⟨rfl, allMv_nil⟩
    | exact .inr ⟨[], [], allMv_nil, allMv_nil, rfl⟩
    | exact ⟨[], [], allMv_nil, allMv_nil, rfl⟩
    | exact ⟨[], allMv_nil, rfl⟩
    | rfl

theorem Pieces.refl : ∀ ts : List Tok, Pieces ts ts
  | [] => .nil
  | t :: ts => by simpa using Pieces.cons (faithful_refl t) (Pieces.refl ts)

/-- Moves, then `t`, then moves, rewritten faithfully. -/
private theorem around {pre post o : List Tok} {t : Tok} (hpre : AllMv pre) (hpost : AllMv post)
    (h : Pieces (pre ++ t :: post) o) :
    ∃ cpre ct cpost, o = cpre ++ ct ++ cpost ∧ AllMv cpre ∧ Faithful t ct ∧ AllMv cpost := by
  obtain ⟨o1, o2, o3, o4, rfl, h1, h2, h3, h4⟩ := Pieces.split3 (tail := []) (by simpa using h)
  cases h4
  exact ⟨o1, o2, o3, by simp, h1.allMv hpre, h2, h3.allMv hpost⟩

theorem faithful_trans {t : Tok} {o c : List Tok} (hf : Faithful t o) (hp : Pieces o c) :
    Faithful t c := by
  cases t
  case mv => exact hp.allMv hf
  case op | load =>
    rcases hf with hf | ⟨pre, post, hpre, hpost, rfl⟩
    · exact .inl (hp.allMv hf)
    · obtain ⟨cpre, ct, cpost, rfl, h1, h2, h3⟩ := around hpre hpost hp
      rcases h2 with h2 | ⟨p2, q2, hp2, hq2, rfl⟩
      · exact .inl (allMv_append.mpr ⟨allMv_append.mpr ⟨h1, h2⟩, h3⟩)
      · exact .inr ⟨cpre ++ p2, q2 ++ cpost, allMv_append.mpr ⟨h1, hp2⟩,
          allMv_append.mpr ⟨hq2, h3⟩, by simp⟩
  case builtin =>
    obtain ⟨pre, post, hpre, hpost, rfl⟩ := hf
    obtain ⟨cpre, ct, cpost, rfl, h1, ⟨p2, q2, hp2, hq2, rfl⟩, h3⟩ := around hpre hpost hp
    exact ⟨cpre ++ p2, q2 ++ cpost, allMv_append.mpr ⟨h1, hp2⟩,
      allMv_append.mpr ⟨hq2, h3⟩, by simp⟩
  case branch =>
    have hf : o = _ := hf
    subst hf
    exact hp.single
  all_goals
    obtain ⟨pre, hpre, rfl⟩ := hf
    obtain ⟨o1, o2, o4, rfl, h1, ⟨p2, hp2, rfl⟩, h4⟩ := Pieces.split2 hp
    cases h4
    exact ⟨o1 ++ p2, allMv_append.mpr ⟨h1.allMv hpre, hp2⟩, by simp⟩

theorem Pieces.trans {a b c : List Tok} (hab : Pieces a b) (hbc : Pieces b c) : Pieces a c := by
  induction hab generalizing c with
  | nil => cases hbc; exact .nil
  | cons hf _ ih =>
      obtain ⟨c1, c2, rfl, h1, h2⟩ := hbc.split
      exact .cons (faithful_trans hf h1) (ih h2)

/-! ## Block-wise rewriting -/

/-- `X'` rewrites each block of `X` in place, faithfully, keeping its source
node, the entry index, the signature and the frame size. -/
structure BlockRel (X X' : XFunction) : Prop where
  size : X'.blocks.size = X.blocks.size
  block : ∀ (k : Nat) (b : XBlock), X.blocks[k]? = some b → ∃ b' : XBlock, X'.blocks[k]? = some b' ∧ b'.source = b.source ∧
    Pieces (b.instructions.map xtok) (b'.instructions.map xtok)
  entry : X'.entry = X.entry
  sig : X'.signature = X.signature
  stacksize : X'.stacksize = X.stacksize

theorem BlockRel.refl (X : XFunction) : BlockRel X X :=
  ⟨rfl, fun _ b h => ⟨b, h, rfl, Pieces.refl _⟩, rfl, rfl, rfl⟩

private theorem mem_blocks {X : XFunction} {b : XBlock} (h : b ∈ X.blocks.toList) :
    ∃ k : Nat, X.blocks[k]? = some b := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact ⟨k, by simp [Array.getElem?_eq_getElem (by simpa using hk)]⟩

private theorem blocks_mem {X : XFunction} {b : XBlock} {k : Nat} (h : X.blocks[k]? = some b) :
    b ∈ X.blocks.toList := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)

theorem BlockRel.trans {X Y Z : XFunction} (h1 : BlockRel X Y) (h2 : BlockRel Y Z) : BlockRel X Z where
  size := h2.size.trans h1.size
  block k b hb := by
    obtain ⟨b1, hb1, hs1, hp1⟩ := h1.block k b hb
    obtain ⟨b2, hb2, hs2, hp2⟩ := h2.block k b1 hb1
    exact ⟨b2, hb2, hs2.trans hs1, hp1.trans hp2⟩
  entry := h2.entry.trans h1.entry
  sig := h2.sig.trans h1.sig
  stacksize := h2.stacksize.trans h1.stacksize

theorem XShapedFn.of_rel {f : RTL.function} {X X' : XFunction} (hx : XShapedFn f X)
    (hr : BlockRel X X') : XShapedFn f X' where
  shape blk' hblk' i hi := by
    obtain ⟨k, hk⟩ := mem_blocks hblk'
    have hlt : k < X.blocks.size := hr.size ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨b, hb⟩ : ∃ b, X.blocks[k]? = some b := ⟨_, Array.getElem?_eq_getElem hlt⟩
    obtain ⟨b', hb', hs, hp⟩ := hr.block k b hb
    rw [hk] at hb'
    cases hb'
    exact tshaped_of_pieces i hp (hx.shape b (blocks_mem hb) i (hs ▸ hi))
  cover pc i hi := by
    obtain ⟨b, hb, rfl⟩ := hx.cover pc i hi
    obtain ⟨k, hk⟩ := mem_blocks hb
    obtain ⟨b', hb', hs, _⟩ := hr.block k b hk
    exact ⟨b', blocks_mem hb', hs⟩
  entryShape blk' hblk' hnone := by
    obtain ⟨k, hk⟩ := mem_blocks hblk'
    have hlt : k < X.blocks.size := hr.size ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨b, hb⟩ : ∃ b, X.blocks[k]? = some b := ⟨_, Array.getElem?_eq_getElem hlt⟩
    obtain ⟨b', hb', hs, hp⟩ := hr.block k b hb
    rw [hk] at hb'
    cases hb'
    have := hx.entryShape b (blocks_mem hb) (hs ▸ hnone)
    exact tshaped_of_pieces (.Inop f.fn_entrypoint) hp this
  entry := by
    obtain ⟨e, he, hnone⟩ := hx.entry
    obtain ⟨b', hb', hs, _⟩ := hr.block _ e he
    exact ⟨b', hr.entry ▸ hb', hs ▸ hnone⟩
  sig := hr.sig.trans hx.sig
  stacksize := hr.stacksize.trans hx.stacksize

/-! ## Dead-code elimination -/

theorem eliminateInstruction_faithful (F : XFunction) (x : XInstruction) (after : IndexSet) :
    Faithful (xtok x) ((eliminateInstruction F x after).map xtok) := by
  cases x
  case builtin ef args res =>
    cases ef <;> simp only [eliminateInstruction] <;> exact faithful_refl _
  all_goals simp only [eliminateInstruction]
  all_goals first
    | exact faithful_refl _
    | (split <;> first | exact faithful_refl _ | exact .inl allMv_nil | exact allMv_nil)

/-- An invariant of a `for` loop in `Id` whose body only yields. -/
theorem forIn_id_inv {α σ : Type} (P : List α → σ → Prop) (f : α → σ → Id (ForInStep σ))
    (hstep : ∀ pre x s, P pre s → ∃ s', f x s = .yield s' ∧ P (pre ++ [x]) s') :
    ∀ (xs pre : List α) (s : σ), P pre s → P (pre ++ xs) (Id.run (forIn xs s f))
  | [], pre, s, hp => by simpa using hp
  | x :: xs, pre, s, hp => by
      obtain ⟨s', hs', hp'⟩ := hstep pre x s hp
      have := forIn_id_inv P f hstep xs (pre ++ [x]) s' hp'
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [List.forIn_cons, bind, hs'] at this ⊢
      exact this

theorem eliminate_foldr_pieces (F : XFunction) (xs : List XInstruction) (init : IndexSet) :
    Pieces (xs.map xtok) ((xs.foldr (fun instruction (after, code) =>
        (liveBefore F instruction after, eliminateInstruction F instruction after ++ code))
      (init, [])).2.map xtok) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
      simp only [List.foldr_cons, List.map_cons, List.map_append]
      exact .cons (eliminateInstruction_faithful F x _) ih

theorem eliminateDeadCode_rel (F : XFunction) (l : Liveness) :
    BlockRel F (eliminateDeadCode F l).1 := by
  unfold eliminateDeadCode
  simp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (fun h => ⟨h.1, h.2, rfl, rfl, rfl⟩) (forIn_id_inv (α := Nat) (fun _ (st : Array XBlock × Nat) => st.1.size = F.blocks.size ∧
      ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∃ b' : XBlock, st.1[k]? = some b' ∧
        b'.source = b.source ∧ Pieces (b.instructions.map xtok) (b'.instructions.map xtok))
    _ ?_ _ [] (F.blocks, 0) ⟨rfl, fun k b h => ⟨b, h, rfl, Pieces.refl _⟩⟩)
  · intro pre index st ⟨hsize, hblocks⟩
    split
    · rename_i block hblock
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [hsize]
      · intro k b hb
        obtain ⟨b', hb', hs, hp⟩ := hblocks k b hb
        by_cases hk : k = index
        · subst hk
          rw [hblock] at hb'
          cases hb'
          exact ⟨_, Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hblock).1,
            hs, hp.trans (eliminate_foldr_pieces F _ _)⟩
        · refine ⟨b', ?_, hs, hp⟩
          simp [Ne.symm hk, hb']
    · exact ⟨_, rfl, hsize, hblocks⟩

/-! ## Spill insertion -/

/-- `m` appends to the spill code only instructions whose tokens satisfy `Q`
(given the result). -/
def Emits {α : Type} (m : SpillM α) (Q : α → List Tok → Prop) : Prop :=
  ∀ s a s', m.run s = .ok (a, s') → ∃ o, s'.code.toList = s.code.toList ++ o ∧ Q a (o.map xtok)

theorem Emits.pure {α : Type} (a : α) : Emits (pure a : SpillM α) (fun b o => b = a ∧ o = []) := by
  intro s b s' h
  simp only [StateT.run_pure] at h
  cases h
  exact ⟨[], by simp, rfl, rfl⟩

theorem Emits.mono {α : Type} {m : SpillM α} {Q Q' : α → List Tok → Prop} (h : Emits m Q)
    (hq : ∀ a o, Q a o → Q' a o) : Emits m Q' := by
  intro s a s' hm
  obtain ⟨o, ho, hq'⟩ := h s a s' hm
  exact ⟨o, ho, hq a _ hq'⟩

theorem Emits.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {Q : α → List Tok → Prop}
    {R : α → β → List Tok → Prop} (hm : Emits m Q) (hk : ∀ a, Emits (k a) (R a)) :
    Emits (m >>= k) (fun b o => ∃ a o1 o2, o = o1 ++ o2 ∧ Q a o1 ∧ R a b o2) := by
  intro s b s' h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  obtain ⟨a, s1⟩ := r
  obtain ⟨o1, h1, q1⟩ := hm s a s1 hr
  obtain ⟨o2, h2, q2⟩ := hk a s1 b s' h
  exact ⟨o1 ++ o2, by rw [h2, h1, List.append_assoc], a, _, _, by simp, q1, q2⟩

/-- Code unchanged. -/
def Silent {α : Type} (m : SpillM α) : Prop := Emits m (fun _ o => o = [])
/-- Only moves appended. -/
def MovesOnly {α : Type} (m : SpillM α) : Prop := Emits m (fun _ o => AllMv o)

theorem Silent.movesOnly {α : Type} {m : SpillM α} (h : Silent m) : MovesOnly m :=
  h.mono fun _ _ h => h ▸ allMv_nil

theorem MovesOnly.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} (hm : MovesOnly m)
    (hk : ∀ a, MovesOnly (k a)) : MovesOnly (m >>= k) :=
  (Emits.bind hm hk).mono fun _ _ ⟨_, _, _, h, h1, h2⟩ => h ▸ allMv_append.mpr ⟨h1, h2⟩

theorem silent_pure {α : Type} (a : α) : Silent (pure a : SpillM α) :=
  (Emits.pure a).mono fun _ _ h => h.2

theorem movesOnly_pure {α : Type} (a : α) : MovesOnly (pure a : SpillM α) := (silent_pure a).movesOnly

theorem silent_modify (f : SpillState → SpillState) (hf : ∀ s, (f s).code = s.code) :
    Silent (modify f : SpillM Unit) := by
  intro s a s' h
  simp only [StateT.run_modify] at h
  cases h
  exact ⟨[], by simp [hf], rfl⟩

theorem emits_emitSpill (x : XInstruction) :
    Emits (emitSpill x) (fun _ o => o = [xtok x]) := by
  intro s a s' h
  simp only [emitSpill, StateT.run_modify] at h
  cases h
  exact ⟨[x], by simp, rfl⟩

theorem silent_killValue (v : Nat) : Silent (killValue v) :=
  silent_modify _ fun _ => rfl

theorem silent_rememberValue (v t : Nat) : Silent (rememberValue v t) :=
  silent_modify _ fun _ => rfl

theorem silent_spillTemporary (v : Nat) : Silent (spillTemporary v) := by
  intro s a s' h
  simp only [spillTemporary, StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] at h
    cases h
    exact ⟨[], by simp, rfl⟩
  · cases h

theorem silent_get : Silent (get : SpillM SpillState) := by
  intro s a s' h
  simp only [StateT.run_get] at h
  cases h
  exact ⟨[], by simp, rfl⟩

theorem movesOnly_emitSpill {x : XInstruction} (hx : xtok x = .mv) : MovesOnly (emitSpill x) :=
  (emits_emitSpill x).mono fun _ _ h => h ▸ by simp [AllMv, hx]

theorem movesOnly_reloadValue (spilled : IndexSet) (v : Nat) : MovesOnly (reloadValue spilled v) := by
  unfold reloadValue
  split
  · exact movesOnly_pure _
  · refine MovesOnly.bind silent_get.movesOnly fun state => ?_
    split
    · exact MovesOnly.bind (silent_modify (fun state => { state with reloadsReused := state.reloadsReused + 1 }) fun _ => rfl).movesOnly fun _ => movesOnly_pure _
    · exact MovesOnly.bind (silent_spillTemporary v).movesOnly fun t =>
        MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
          MovesOnly.bind (silent_rememberValue v t).movesOnly fun _ => movesOnly_pure _

theorem Emits.bind' {α β : Type} {m : SpillM α} {k : α → SpillM β} {Q : α → List Tok → Prop}
    {R : α → β → List Tok → Prop} (hm : Emits m Q) (hk : ∀ a, (∃ o, Q a o) → Emits (k a) (R a)) :
    Emits (m >>= k) (fun b o => ∃ a o1 o2, o = o1 ++ o2 ∧ Q a o1 ∧ R a b o2) := by
  intro s b s' h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  obtain ⟨a, s1⟩ := r
  obtain ⟨o1, h1, q1⟩ := hm s a s1 hr
  obtain ⟨o2, h2, q2⟩ := hk a ⟨_, q1⟩ s1 b s' h
  exact ⟨o1 ++ o2, by rw [h2, h1, List.append_assoc], a, _, _, by simp, q1, q2⟩

theorem movesOnly_mapM {α β : Type} (f : α → SpillM β) (hf : ∀ a, MovesOnly (f a)) :
    ∀ l : List α, MovesOnly (l.mapM f)
  | [] => by simpa using movesOnly_pure _
  | a :: l => by
      simp only [List.mapM_cons]
      exact MovesOnly.bind (hf a) fun _ => MovesOnly.bind (movesOnly_mapM f hf l) fun _ =>
        movesOnly_pure _

theorem movesOnly_forM_emitSpill : ∀ l : List XInstruction, (∀ x ∈ l, xtok x = .mv) →
    MovesOnly (l.forM emitSpill)
  | [], _ => by simpa using movesOnly_pure _
  | x :: l, h => by
      unfold List.forM
      exact MovesOnly.bind (movesOnly_emitSpill (h x (by simp))) fun _ =>
        movesOnly_forM_emitSpill l fun y hy => h y (by simp [hy])

/-- Saving emits nothing and returns spill instructions only. -/
def SaveSpec {α : Type} (m : SpillM (α × List XInstruction)) : Prop :=
  Emits m (fun r o => o = [] ∧ ∀ x ∈ r.2, xtok x = .mv)

theorem Emits.silent_bind {α β : Type} {m : SpillM α} {k : α → SpillM β}
    {R : β → List Tok → Prop} (hm : Silent m) (hk : ∀ a, Emits (k a) R) : Emits (m >>= k) R :=
  (Emits.bind hm hk).mono fun _ _ ⟨_, _, _, h, h1, h2⟩ => by subst h h1; simpa using h2

theorem saveValue_spec (spilled : IndexSet) (v : Nat) : SaveSpec (saveValue spilled v) := by
  unfold saveValue
  refine Emits.silent_bind (silent_killValue v) fun _ => ?_
  split
  · exact (Emits.pure _).mono fun r o ⟨h1, h2⟩ => ⟨h2, by simp [h1]⟩
  · refine Emits.silent_bind (silent_spillTemporary v) fun t => ?_
    refine Emits.silent_bind (silent_rememberValue v t) fun _ => ?_
    exact (Emits.pure _).mono fun r o ⟨h1, h2⟩ => ⟨h2, by simp [h1, xtok]⟩

theorem movesOnly_reloadBuiltin (spilled : IndexSet) :
    ∀ a, MovesOnly (reloadBuiltin spilled a)
  | .BA v => by
      unfold reloadBuiltin
      exact MovesOnly.bind (movesOnly_reloadValue spilled v) fun _ => movesOnly_pure _
  | .BA_splitlong hi lo => by
      unfold reloadBuiltin
      exact MovesOnly.bind (movesOnly_reloadBuiltin spilled hi) fun _ =>
        MovesOnly.bind (movesOnly_reloadBuiltin spilled lo) fun _ => movesOnly_pure _
  | .BA_addptr l r => by
      unfold reloadBuiltin
      exact MovesOnly.bind (movesOnly_reloadBuiltin spilled l) fun _ =>
        MovesOnly.bind (movesOnly_reloadBuiltin spilled r) fun _ => movesOnly_pure _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack .. | .BA_addrstack _
  | .BA_loadglobal .. | .BA_addrglobal .. => by unfold reloadBuiltin; exact movesOnly_pure _

theorem Emits.save_bind {α β : Type} {m : SpillM (α × List XInstruction)}
    {k : α × List XInstruction → SpillM β} {R : β → List Tok → Prop} (hm : SaveSpec m)
    (hk : ∀ p, (∀ x ∈ p.2, xtok x = .mv) → Emits (k p) R) : Emits (m >>= k) R :=
  (Emits.bind' hm fun p ⟨_, _, h⟩ => hk p h).mono fun _ _ ⟨_, _, _, h, ⟨h1, _⟩, h2⟩ => by
    subst h h1; simpa using h2

theorem saveBuiltin_spec (spilled : IndexSet) : ∀ r, SaveSpec (saveBuiltin spilled r)
  | .BR v => by
      unfold saveBuiltin
      refine Emits.save_bind (saveValue_spec spilled v) fun ⟨t, c⟩ hc => ?_
      exact (Emits.pure _).mono fun r o ⟨h1, h2⟩ => ⟨h2, by simpa [h1] using hc⟩
  | .BR_none => by unfold saveBuiltin; exact (Emits.pure _).mono fun r o ⟨h1, h2⟩ => ⟨h2, by simp [h1]⟩
  | .BR_splitlong hi lo => by
      unfold saveBuiltin
      refine Emits.save_bind (saveBuiltin_spec spilled hi) fun ⟨t, c⟩ hc => ?_
      refine Emits.save_bind (saveBuiltin_spec spilled lo) fun ⟨t', c'⟩ hc' => ?_
      exact (Emits.pure _).mono fun r o ⟨h1, h2⟩ => ⟨h2, by
        subst h1; intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hc x hx
        · exact hc' x hx⟩

theorem faithful_moves_pre {t : Tok} (hnb : ∀ s, t ≠ .branch s) {pre o : List Tok} (hpre : AllMv pre)
    (h : Faithful t o) : Faithful t (pre ++ o) := by
  cases t
  case mv => exact allMv_append.mpr ⟨hpre, h⟩
  case op | load =>
    rcases h with h | ⟨p, q, hp, hq, rfl⟩
    · exact .inl (allMv_append.mpr ⟨hpre, h⟩)
    · exact .inr ⟨pre ++ p, q, allMv_append.mpr ⟨hpre, hp⟩, hq, by simp⟩
  case builtin =>
    obtain ⟨p, q, hp, hq, rfl⟩ := h
    exact ⟨pre ++ p, q, allMv_append.mpr ⟨hpre, hp⟩, hq, by simp⟩
  case branch s => exact absurd rfl (hnb s)
  all_goals
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨pre ++ p, allMv_append.mpr ⟨hpre, hp⟩, by simp⟩

def PostOk : Tok → Prop
  | .mv | .op .. | .load .. | .builtin _ => True
  | _ => False

theorem faithful_post {t : Tok} (hpo : PostOk t) {post o : List Tok} (hpost : AllMv post)
    (h : Faithful t o) : Faithful t (o ++ post) := by
  cases t <;> simp only [PostOk] at hpo
  case mv => exact allMv_append.mpr ⟨h, hpost⟩
  case op | load =>
    rcases h with h | ⟨p, q, hp, hq, rfl⟩
    · exact .inl (allMv_append.mpr ⟨h, hpost⟩)
    · exact .inr ⟨p, q ++ post, hp, allMv_append.mpr ⟨hq, hpost⟩, by simp⟩
  case builtin =>
    obtain ⟨p, q, hp, hq, rfl⟩ := h
    exact ⟨p, q ++ post, hp, allMv_append.mpr ⟨hq, hpost⟩, by simp⟩

/-- `m` appends output faithful to the token `t`. -/
def EmitsF {α : Type} (m : SpillM α) (t : Tok) : Prop := Emits m (fun _ o => Faithful t o)

theorem EmitsF.moves_bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {t : Tok}
    (hnb : ∀ s, t ≠ .branch s) (hm : MovesOnly m) (hk : ∀ a, EmitsF (k a) t) : EmitsF (m >>= k) t :=
  (Emits.bind hm hk).mono fun _ _ ⟨_, _, _, h, h1, h2⟩ => h ▸ faithful_moves_pre hnb h1 h2

theorem EmitsF.bind_moves {α β : Type} {m : SpillM α} {k : α → SpillM β} {t : Tok}
    (hpo : PostOk t) (hm : EmitsF m t) (hk : ∀ a, MovesOnly (k a)) : EmitsF (m >>= k) t :=
  (Emits.bind hm hk).mono fun _ _ ⟨_, _, _, h, h1, h2⟩ => h ▸ faithful_post hpo h2 h1

theorem EmitsF.bind_silent {α β : Type} {m : SpillM α} {k : α → SpillM β} {t : Tok}
    (hm : EmitsF m t) (hk : ∀ a, Silent (k a)) : EmitsF (m >>= k) t :=
  (Emits.bind hm hk).mono fun _ _ ⟨_, _, _, h, h1, h2⟩ => by subst h h2; simpa using h1

theorem EmitsF.emitSpill {x : XInstruction} {t : Tok} (hx : xtok x = t) : EmitsF (emitSpill x) t :=
  (emits_emitSpill x).mono fun _ _ h => by subst h hx; exact faithful_refl _

theorem EmitsF.of_moves {α : Type} {m : SpillM α} (hm : MovesOnly m) : EmitsF m .mv := hm

theorem emits_throw {α : Type} (msg : String) (Q : α → List Tok → Prop) :
    Emits (throw msg : SpillM α) Q := by
  intro s a s' h
  cases h

def MovesR {α : Type} (m : SpillM α) (P : α → Prop) : Prop := Emits m (fun a o => AllMv o ∧ P a)

theorem MovesR.mono {α : Type} {m : SpillM α} {P Q : α → Prop} (h : MovesR m P)
    (hpq : ∀ a, P a → Q a) : MovesR m Q :=
  Emits.mono h fun a _ ⟨h1, h2⟩ => ⟨h1, hpq a h2⟩

theorem MovesR.pure {α : Type} (a : α) : MovesR (pure a : SpillM α) (· = a) :=
  (Emits.pure a).mono fun _ _ ⟨h1, h2⟩ => ⟨h2 ▸ allMv_nil, h1⟩

theorem MovesR.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {P : α → Prop}
    {R : α → β → Prop} (hm : MovesR m P) (hk : ∀ a, P a → MovesR (k a) (R a)) :
    MovesR (m >>= k) (fun b => ∃ a, P a ∧ R a b) :=
  (Emits.bind' hm fun a ⟨_, _, h⟩ => hk a h).mono fun _ _ ⟨a, _, _, h, ⟨h1, p⟩, ⟨h2, r⟩⟩ =>
    ⟨h ▸ allMv_append.mpr ⟨h1, h2⟩, a, p, r⟩

theorem MovesOnly.movesR {α : Type} {m : SpillM α} (h : MovesOnly m) : MovesR m (fun _ => True) :=
  h.mono fun _ _ h => ⟨h, trivial⟩

theorem movesR_mapM {α β : Type} (f : α → SpillM β) (hf : ∀ a, MovesOnly (f a)) :
    ∀ l : List α, MovesR (l.mapM f) (fun r => r.length = l.length)
  | [] => by
      simp only [List.mapM_nil]
      exact (MovesR.pure _).mono fun _ h => by simp [h]
  | a :: l => by
      simp only [List.mapM_cons]
      exact (MovesR.bind (hf a).movesR fun b _ => MovesR.bind (movesR_mapM f hf l) fun bs _ =>
        MovesR.pure (b :: bs)).mono fun _ ⟨_, _, _, h, h2⟩ => by subst h2; simp [h]

theorem EmitsF.movesR_bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {t : Tok} {P : α → Prop}
    (hnb : ∀ s, t ≠ .branch s) (hm : MovesR m P) (hk : ∀ a, P a → EmitsF (k a) t) :
    EmitsF (m >>= k) t :=
  (Emits.bind' hm fun a ⟨_, _, h⟩ => hk a h).mono fun _ _ ⟨_, _, _, h, ⟨h1, _⟩, h2⟩ =>
    h ▸ faithful_moves_pre hnb h1 h2

theorem movesOnly_map {α β : Type} (f : α → β) {m : SpillM α} (hm : MovesOnly m) :
    MovesOnly (f <$> m) := by
  rw [← bind_pure_comp]
  exact MovesOnly.bind hm fun _ => movesOnly_pure _

theorem silent_forM_killValue : ∀ l : List Nat, Silent (l.forM killValue)
  | [] => by simpa using silent_pure _
  | v :: l => by
      unfold List.forM
      exact Emits.silent_bind (silent_killValue v) fun _ => silent_forM_killValue l

theorem spillInstruction_faithful (spilled : IndexSet) (maxAge : Nat) (x : XInstruction) :
    EmitsF (spillInstruction spilled maxAge x) (xtok x) := by
  unfold spillInstruction
  refine Emits.silent_bind (silent_modify _ fun _ => rfl) fun _ => ?_
  cases x
  all_goals simp only
  all_goals show EmitsF _ _
  case move src dst =>
    split
    · exact EmitsF.of_moves (MovesOnly.bind
        (silent_modify (fun state => { state with equations := [] }) fun _ => rfl).movesOnly fun _ =>
        MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
          (silent_modify (fun state => { state with equations := [] }) fun _ => rfl).movesOnly)
    split
    · exact EmitsF.of_moves (MovesOnly.bind (movesOnly_reloadValue spilled src) fun t =>
        MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
          MovesOnly.bind (silent_killValue dst).movesOnly fun _ => (silent_rememberValue dst t).movesOnly)
    · exact EmitsF.of_moves (MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
        (silent_killValue dst).movesOnly)
  case reload => exact emits_throw _ _
  case spill => exact emits_throw _ _
  case parmove =>
    exact EmitsF.of_moves (MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
      (silent_forM_killValue _).movesOnly)
  case load chunk addr args dst =>
    refine EmitsF.movesR_bind (by intro _ h; cases h)
      (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) args) fun args' _ => ?_
    refine Emits.save_bind (saveValue_spec spilled dst) fun ⟨d, after⟩ hafter => ?_
    exact EmitsF.bind_moves trivial (EmitsF.emitSpill rfl) fun _ =>
      movesOnly_forM_emitSpill after hafter
  case store chunk addr args src =>
    refine EmitsF.movesR_bind (by intro _ h; cases h)
      (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) args) fun args' _ => ?_
    refine EmitsF.moves_bind (by intro _ h; cases h) (movesOnly_reloadValue spilled src) fun _ => ?_
    exact EmitsF.emitSpill rfl
  case branch => exact EmitsF.emitSpill rfl
  case cond =>
    refine EmitsF.movesR_bind (by intro _ h; cases h)
      (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) _) fun _ _ => ?_
    exact EmitsF.emitSpill rfl
  case jumptable =>
    exact EmitsF.moves_bind (by intro _ h; cases h) (movesOnly_reloadValue spilled _) fun _ =>
      EmitsF.emitSpill rfl
  case ret =>
    exact EmitsF.bind_silent (EmitsF.emitSpill rfl) fun _ => silent_modify _ fun _ => rfl
  case call =>
    refine EmitsF.moves_bind (by intro _ h; cases h)
      (silent_modify (fun state => { state with equations := [] }) fun _ => rfl).movesOnly
      fun _ => ?_
    split
    · exact EmitsF.moves_bind (by intro _ h; cases h)
        (movesOnly_map _ (movesOnly_reloadValue spilled _)) fun _ =>
          EmitsF.bind_silent (EmitsF.emitSpill rfl) fun _ => silent_modify _ fun _ => rfl
    · exact EmitsF.moves_bind (by intro _ h; cases h) (movesOnly_pure _) fun _ =>
          EmitsF.bind_silent (EmitsF.emitSpill rfl) fun _ => silent_modify _ fun _ => rfl
  case tailcall =>
    refine EmitsF.moves_bind (by intro _ h; cases h)
      (silent_modify (fun state => { state with equations := [] }) fun _ => rfl).movesOnly
      fun _ => ?_
    split
    · exact EmitsF.moves_bind (by intro _ h; cases h)
        (movesOnly_map _ (movesOnly_reloadValue spilled _)) fun _ =>
          EmitsF.bind_silent (EmitsF.emitSpill rfl) fun _ => silent_modify _ fun _ => rfl
    · exact EmitsF.moves_bind (by intro _ h; cases h) (movesOnly_pure _) fun _ =>
          EmitsF.bind_silent (EmitsF.emitSpill rfl) fun _ => silent_modify _ fun _ => rfl
  case builtin ef args res =>
    split
    all_goals try (rename_i h; cases h; done)
    · rename_i heq
      cases heq
      try refine Emits.silent_bind (silent_forM_killValue _) fun _ => ?_
      refine Emits.save_bind (saveBuiltin_spec spilled _) fun ⟨r, after⟩ hafter => ?_
      exact EmitsF.bind_moves trivial (EmitsF.emitSpill rfl) fun _ =>
        movesOnly_forM_emitSpill after hafter
    · rename_i heq
      cases heq
      try refine Emits.silent_bind (silent_forM_killValue _) fun _ => ?_
      refine Emits.save_bind (saveBuiltin_spec spilled _) fun ⟨r, after⟩ hafter => ?_
      exact EmitsF.bind_moves trivial (EmitsF.emitSpill rfl) fun _ =>
        movesOnly_forM_emitSpill after hafter
    · rename_i heq
      cases heq
      -- Inline assembly first forgets the reload equations, silently.
      split
      all_goals try refine Emits.silent_bind (silent_modify _ fun _ => rfl) fun _ => ?_
      all_goals
        refine EmitsF.moves_bind (by intro _ h; cases h)
          (movesOnly_mapM _ (movesOnly_reloadBuiltin spilled) _) fun _ => ?_
        refine Emits.save_bind (saveBuiltin_spec spilled _) fun ⟨r, after⟩ hafter => ?_
        refine EmitsF.bind_moves trivial (EmitsF.emitSpill rfl) fun _ =>
          MovesOnly.bind (movesOnly_forM_emitSpill after hafter) fun _ => ?_
        first
          | exact (silent_modify (fun state => { state with equations := [] }) fun _ => rfl).movesOnly
          | exact movesOnly_pure _
          | split
            · exact (silent_modify (fun state => { state with equations := [] }) fun _ => rfl).movesOnly
            · exact movesOnly_pure _
  case op operation as res =>
    have nb : ∀ s, Tok.op operation as.length ≠ .branch s := by intro _ h; cases h
    split
    · rename_i first rest heq
      have nb' : ∀ s, Tok.op operation (rest.length + 1) ≠ .branch s := by intro _ h; cases h
      show EmitsF _ (.op operation (rest.length + 1))
      split
      · refine EmitsF.movesR_bind nb'
          (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) rest) fun rest' hl => ?_
        exact EmitsF.bind_silent (EmitsF.emitSpill (by simp [xtok, hl])) fun _ => silent_killValue _
      · refine Emits.silent_bind (silent_spillTemporary _) fun t => ?_
        refine EmitsF.movesR_bind nb'
          (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) rest) fun rest' hl => ?_
        refine EmitsF.moves_bind nb' (movesOnly_emitSpill rfl) fun _ => ?_
        exact EmitsF.bind_moves trivial (EmitsF.emitSpill (by simp [xtok, hl])) fun _ =>
          MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
            MovesOnly.bind (silent_killValue _).movesOnly fun _ => (silent_rememberValue _ _).movesOnly
      · refine Emits.silent_bind (silent_killValue _) fun _ => ?_
        refine Emits.silent_bind (silent_rememberValue _ _) fun _ => ?_
        refine EmitsF.moves_bind nb' (movesOnly_emitSpill rfl) fun _ => ?_
        refine EmitsF.movesR_bind nb'
          (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) rest) fun rest' hl => ?_
        exact EmitsF.bind_silent (EmitsF.emitSpill (by simp [xtok, hl])) fun _ => silent_killValue _
      · refine Emits.silent_bind (silent_spillTemporary _) fun t => ?_
        refine Emits.silent_bind (silent_rememberValue _ _) fun _ => ?_
        refine EmitsF.moves_bind nb' (movesOnly_emitSpill rfl) fun _ => ?_
        refine EmitsF.movesR_bind nb'
          (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) rest) fun rest' hl => ?_
        exact EmitsF.bind_moves trivial (EmitsF.emitSpill (by simp [xtok, hl])) fun _ =>
          MovesOnly.bind (movesOnly_emitSpill rfl) fun _ =>
            MovesOnly.bind (silent_killValue _).movesOnly fun _ =>
              MovesOnly.bind (silent_killValue _).movesOnly fun _ => (silent_rememberValue _ _).movesOnly
    · refine EmitsF.movesR_bind (by intro _ h; cases h)
        (movesR_mapM (reloadValue spilled) (movesOnly_reloadValue spilled) _) fun args' hl => ?_
      refine Emits.save_bind (saveValue_spec spilled res) fun ⟨d, after⟩ hafter => ?_
      exact EmitsF.bind_moves trivial (EmitsF.emitSpill (by simp [xtok, hl])) fun _ =>
        movesOnly_forM_emitSpill after hafter

theorem spillStep_faithful (spilled : IndexSet) (maxAge : Nat) (b : Bool) (x : XInstruction) :
    EmitsF (spillStep spilled maxAge b x) (xtok x) := by
  intro s a s' h
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  obtain ⟨o, ho, hq⟩ := spillInstruction_faithful spilled maxAge x _ () s1 h1
  exact ⟨o, by simpa using ho, hq⟩

theorem forM_spill_pieces (spilled : IndexSet) (maxAge : Nat) (b : Bool) :
    ∀ l : List XInstruction,
      Emits (l.forM (spillStep spilled maxAge b)) (fun _ o => Pieces (l.map xtok) o)
  | [] => by
      unfold List.forM
      exact (Emits.pure _).mono fun _ _ ⟨_, h⟩ => h ▸ Pieces.nil
  | x :: l => by
      unfold List.forM
      exact (Emits.bind (spillStep_faithful spilled maxAge b x) fun _ =>
        forM_spill_pieces spilled maxAge b l).mono fun _ _ ⟨_, _, _, h, h1, h2⟩ => h ▸ .cons h1 h2

/-- Blocks rewritten in place from `original`. -/
def BlocksFrom (original : XFunction) (blocks : Array XBlock) : Prop :=
  blocks.size = original.blocks.size ∧ ∀ (k : Nat) (b : XBlock), original.blocks[k]? = some b →
    ∃ b' : XBlock, blocks[k]? = some b' ∧ b'.source = b.source ∧
      Pieces (b.instructions.map xtok) (b'.instructions.map xtok)

theorem spillTraversal_blocks (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r) (hb : BlocksFrom original blocks) :
    spillTraversal original spilled maxAge pending visited blocks state = .ok r →
      BlocksFrom original r.1 := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  case case1 => intro h; cases h; exact hb
  case case2 ih => exact ih r hb
  case case3 => intro h; cases h
  case case4 index _ _ _ block hblock st ih =>
    intro h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i p hp
    obtain ⟨_, st'⟩ := p
    refine ih st' r ?_ ?_
    · obtain ⟨hsize, hblocks⟩ := hb
      have hlt := (Array.getElem?_eq_some_iff.mp hblock).1
      refine ⟨by simp [hsize], fun k b hk => ?_⟩
      by_cases hki : k = index
      · subst hki
        rw [hblock] at hk
        cases hk
        refine ⟨_, Array.getElem?_setIfInBounds_self_of_lt (by simpa [hsize] using hlt), rfl, ?_⟩
        obtain ⟨o, ho, hpieces⟩ := forM_spill_pieces spilled maxAge _ block.instructions st () st' hp
        simpa [st, ho] using hpieces
      · obtain ⟨b', hb', hs, hpc⟩ := hblocks k b hk
        exact ⟨b', by simp [Ne.symm hki, hb'], hs, hpc⟩
    · simpa using h

theorem insertSpills_rel (original : XFunction) (spilled : IndexSet) (round : Nat) {r}
    (h : insertSpills original spilled round = .ok r) : BlockRel original r.1 := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i p hp
  obtain ⟨blocks, state, _⟩ := p
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have := spillTraversal_blocks original spilled _ _ {} original.blocks _ _
    ⟨rfl, fun _ b h => ⟨b, h, rfl, Pieces.refl _⟩⟩ hp
  exact ⟨this.1, this.2, rfl, rfl, rfl⟩

/-- The XTL function `allocationRounds` hands to `emitLTL` is `original`
rewritten block-wise. -/
theorem allocationRounds_spec (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (original : XFunction) (dead : Nat) :
    ∀ round spilled {tf stats},
      allocationRounds cfg ctx original dead round spilled = .ok (tf, stats) →
      ∃ X col r, BlockRel original X ∧ emitLTL X col = .ok (tf, r)
  | round, spilled, tf, stats, h => by
      unfold allocationRounds at h
      by_cases hr : (round == 0) = true
      · simp only [hr, ↓reduceIte, pure_bind] at h
        have hX : BlockRel original original := BlockRel.refl _
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        split at h
        · cases h
        rename_i col _
        split at h
        · cases h
        split at h
        · split at h
          · cases h
          rename_i q hq
          obtain ⟨res, removed, words⟩ := q
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases h
          exact ⟨_, col, _, hX, hq⟩
        · split at h
          · cases h
          · split at h
            · exact allocationRounds_spec cfg ctx original dead _ _ h
            · cases h
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
        cases hins : insertSpills original spilled round with
        | error e => rw [hins] at h; cases h
        | ok p =>
        rw [hins] at h
        obtain ⟨X, reused⟩ := p
        have hX := insertSpills_rel original spilled round hins
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        split at h
        · cases h
        rename_i col _
        split at h
        · cases h
        split at h
        · split at h
          · cases h
          rename_i q hq
          obtain ⟨res, removed, words⟩ := q
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases h
          exact ⟨_, col, _, hX, hq⟩
        · split at h
          · cases h
          · split at h
            · exact allocationRounds_spec cfg ctx original dead _ _ h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

/-- What shape matching and entry pairing need of an allocation `tf` of `f`:
every RTL instruction pairs with its emitted block, with the instruction's
successors, the entry block pairs, and frame size and signature agree. -/
def PairsWith (f : RTL.function) (tf : LTL.function) : Prop :=
  (∀ pc i, PTree.get pc f.fn_code = some i → ∃ sh, PTree.get pc (pair_codes f tf) = some sh ∧
      successors_block_shape sh = RTL.successors_instr i) ∧
    (∃ mv, pair_entrypoints f tf = some mv) ∧ f.fn_stacksize = tf.fn_stacksize ∧
      f.fn_sig = tf.fn_sig

/-- **Shape matching and entry pairing for allocator output.** -/
theorem allocate_pairs_of_build (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (f : RTL.function) {tf : LTL.function} {stats : AllocationStats}
    (hbuild : ∀ types X, buildXTL cfg f types = .ok X → XShapedFn f X)
    (h : allocate cfg ctx f = .ok (tf, stats)) :
    PairsWith f tf := by
  have key : ∀ X0 types l, buildXTL cfg f types = .ok X0 →
      allocationRounds cfg ctx (eliminateDeadCode X0 l).1 (eliminateDeadCode X0 l).2 0 ∅ =
        .ok (tf, stats) → PairsWith f tf := fun X0 types l hb hr => by
    obtain ⟨X, col, r, hrel, hem⟩ := allocationRounds_spec cfg ctx _ _ 0 ∅ hr
    have hx := (hbuild types X0 hb).of_rel ((eliminateDeadCode_rel X0 l).trans hrel)
    have he := emitLTL_spec X col hem
    exact ⟨pair_codes_total hx he, pair_entrypoints_total hx he⟩
  unfold allocate at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | exact key _ _ _ (by assumption) h

/-! ## Building XTL -/

/-- Every successful run of `m` returns a value satisfying `P`. -/
def Ret {α : Type} (m : BuildM α) (P : α → Prop) : Prop :=
  ∀ s a s', m.run s = .ok (a, s') → P a

theorem ret_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Ret (pure a : BuildM α) P := by
  intro s b s' hr
  simp only [StateT.run_pure] at hr
  cases hr
  exact h

theorem Ret.bind {α β : Type} {m : BuildM α} {k : α → BuildM β} {P : α → Prop} {Q : β → Prop}
    (hm : Ret m P) (hk : ∀ a, P a → Ret (k a) Q) : Ret (m >>= k) Q := by
  intro s b s' h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  exact hk r.1 (hm s r.1 r.2 hr) r.2 b s' h

theorem Ret.mono {α : Type} {m : BuildM α} {P Q : α → Prop} (h : Ret m P) (hpq : ∀ a, P a → Q a) :
    Ret m Q := fun s a s' hr => hpq a (h s a s' hr)

theorem ret_any {α : Type} (m : BuildM α) : Ret m (fun _ => True) := fun _ _ _ _ => trivial

theorem ret_throw {α : Type} (msg : String) (P : α → Prop) : Ret (throw msg : BuildM α) P := by
  intro s a s' h
  cases h

theorem ret_liftM {α : Type} {e : Except String α} {P : α → Prop} (h : ∀ r, e = .ok r → P r) :
    Ret (liftM e : BuildM α) P := by
  intro s a s' hr
  cases he : e with
  | error _ => rw [he] at hr; cases hr
  | ok r =>
    rw [he] at hr
    cases hr
    exact h _ he

theorem moveList_moves {a b : List Nat} {r : List XInstruction} (h : moveList a b = .ok r) :
    AllMv (r.map xtok) := by
  unfold moveList at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
    intro t ht
    simp only [List.mem_map, List.mem_filterMap] at ht
    obtain ⟨x, ⟨p, _, hp⟩, rfl⟩ := ht
    split at hp
    · cases hp
    · cases hp; rfl
  · cases h

theorem ret_moveList (a b : List Nat) : Ret (liftM (moveList a b) : BuildM _)
    (fun r => AllMv (r.map xtok)) :=
  ret_liftM fun _ h => moveList_moves h

theorem ret_parallel (a b : List Nat) : Ret (parallel a b) (fun r => AllMv (r.map xtok)) := by
  unfold parallel
  simp only
  split
  · split
    · exact ret_pure allMv_nil
    · exact ret_moveList _ _
    · exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun _ _ =>
        ret_pure (by simp [AllMv, xtok])
  · exact Ret.bind (ret_throw _ (fun _ => False)) fun _ h => h.elim

theorem constrainRegisters_length : ∀ (vs : List Nat) (cs : List (Option mreg)),
    (constrainRegisters vs cs).length = vs.length
  | [], _ => by simp [constrainRegisters]
  | _ :: _, [] => by simp [constrainRegisters]
  | _ :: vs, _ :: cs => by simp [constrainRegisters, constrainRegisters_length vs cs]

theorem ret_makeBlock (cfg : Config.CompilerConfig) (sg : Common.AST.signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction) :
    Ret (makeBlock cfg sg types ranges info i) (fun xs => TShaped i (xs.map xtok)) := by
  unfold makeBlock
  simp only
  split
  · split
    next => exact ret_pure ⟨[], allMv_nil, rfl⟩
    next =>
      exact Ret.bind (ret_moveList _ _) fun r hr =>
        ret_pure ⟨r.map xtok, [], hr, allMv_nil, .inl (by simp [xtok])⟩
    next =>
      rename_i op args _ _ _ _
      split
      · rename_i hc
        have hne : (constrainRegisters (List.map (fun register => rangeRoot ranges.parents
            (info.before[regKey register]?.getD 0)) args) (operationConstraints op).fst).tail ≠ [] := by
          intro h0
          simp [h0] at hc
        refine Ret.bind (ret_any _) fun t _ => Ret.bind (ret_pure (P := fun p => p.1.length =
          args.length) ?_) fun p hp => Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _)
            fun r2 h2 => ret_pure ⟨r1.map xtok, r2.map xtok, h1, h2, .inr (by simp [xtok, hp])⟩
        simp only [List.length_cons]
        rw [List.length_tail, constrainRegisters_length, List.length_map]
        have := List.length_pos_iff.mpr hne
        rw [List.length_tail, constrainRegisters_length, List.length_map] at this
        omega
      · exact Ret.bind (ret_pure (P := fun p => p.1.length = args.length) (by
            simp only [constrainRegisters_length, List.length_map])) fun p hp =>
          Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _)
            fun r2 h2 => ret_pure ⟨r1.map xtok, r2.map xtok, h1, h2, .inr (by simp [xtok, hp])⟩
    next => exact ret_pure ⟨[], [], allMv_nil, allMv_nil, .inr (by simp [xtok])⟩
    next => exact ret_pure ⟨[], allMv_nil, by simp [xtok]⟩
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun _ _ =>
        Ret.bind (ret_parallel _ _) fun r1 h1 => Ret.bind (ret_parallel _ _) fun r2 h2 =>
          ret_pure ⟨r1.map xtok, r2.map xtok, h1, h2, by simp [xtok]⟩
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun r1 h1 =>
        ret_pure ⟨r1.map xtok, h1, by simp [xtok]⟩
    next =>
      exact Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
        ret_pure ⟨r1.map xtok, r2.map xtok, h1, h2, by simp [xtok]⟩
    next => exact ret_pure ⟨[], allMv_nil, by simp [xtok]⟩
    next => exact ret_pure ⟨[], allMv_nil, by simp [xtok]⟩
    next => exact ret_pure ⟨[], allMv_nil, by simp [xtok]⟩
    next =>
      exact Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun r1 h1 =>
        ret_pure ⟨r1.map xtok, h1, by simp [xtok]⟩
  · exact ret_throw _ _

theorem forIn'_ret {α σ : Type} (P : List α → σ → Prop) :
    ∀ (ys pre : List α) (f : (a : α) → a ∈ ys → σ → BuildM (ForInStep σ)) (s0 : σ),
      (∀ x (hx : x ∈ ys) s pre', P pre' s →
        Ret (f x hx s) (fun r => ∃ s', r = .yield s' ∧ P (pre' ++ [x]) s')) →
      P pre s0 → Ret (forIn' ys s0 f) (P (pre ++ ys))
  | [], pre, f, s0, _, hp => by simpa using ret_pure (P := P pre) hp
  | y :: ys, pre, f, s0, hstep, hp => by
      rw [List.forIn'_cons]
      refine Ret.bind (hstep y List.mem_cons_self s0 pre hp) fun r ⟨s', hr, hp'⟩ => ?_
      subst hr
      simpa using forIn'_ret P ys (pre ++ [y]) _ s' (fun x hx s pre' h =>
        hstep x (List.mem_cons_of_mem y hx) s pre' h) hp'

theorem foldl_max_ge {β : Type} (g : β → Nat) :
    ∀ (l : List β) (init : Nat), init ≤ l.foldl (fun m p => max m (g p)) init ∧
      ∀ p ∈ l, g p ≤ l.foldl (fun m p => max m (g p)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | x :: l, init => by
      obtain ⟨h1, h2⟩ := foldl_max_ge g l (max init (g x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 p hp

theorem regKey_of_nat {n : Nat} (h : 0 < n) :
    regKey (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat n) = n := by
  unfold regKey
  exact Foundation.Numbers.Rocq.Coq.posToNat_posOfNat h

/-- The node of the function-entry block is not an RTL node. -/
theorem entryNode_fresh {A : Type} (m : PTree.t A) :
    PTree.get (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
      (1 + (PTree.elements m).toArray.foldl (fun highest pair => max highest (regKey pair.1)) 0))
      m = none := by
  rw [List.foldl_toArray]
  cases hget : PTree.get _ m with
  | none => rfl
  | some v =>
    have hmem := PTree.elements_correct_proof _ _ hget
    have hle := (foldl_max_ge (fun pair : Foundation.Numbers.Rocq.Coq.positive × A => regKey pair.1)
      (PTree.elements m) 0).2 _ hmem
    simp only at hle
    rw [regKey_of_nat (by omega)] at hle
    omega

theorem splitLiveRanges_instructions {f : RTL.function} {types} {r}
    (h : splitLiveRanges f types = .ok r) : r.2.2 = (PTree.elements f.fn_code).toArray := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl)

/-- The blocks `buildXTL` produces, before allocation. -/
def BuildQ (f : RTL.function) (arr : Array XBlock) : Prop :=
  (∀ b ∈ arr.toList, (∃ i, PTree.get b.source f.fn_code = some i ∧
      TShaped i (b.instructions.map xtok)) ∨
    (PTree.get b.source f.fn_code = none ∧ ∃ ms, AllMv ms ∧
      b.instructions.map xtok = ms ++ [.branch f.fn_entrypoint])) ∧
  (∀ pc i, PTree.get pc f.fn_code = some i → ∃ b ∈ arr.toList, b.source = pc) ∧
  (∃ e, arr[arr.size - 1]? = some e ∧ PTree.get e.source f.fn_code = none)

theorem xshaped_of_buildQ {f : RTL.function} {arr : Array XBlock} (h : BuildQ f arr)
    (vars : Array Variable) :
    XShapedFn f (XFunction.mk f.fn_sig f.fn_stacksize vars arr (arr.size - 1)) where
  shape b hb i hi := by
    rcases h.1 b hb with ⟨i', hi', ht⟩ | ⟨hn, _⟩
    · rw [hi] at hi'; cases hi'; exact ht
    · rw [hi] at hn; cases hn
  cover := h.2.1
  entryShape b hb hn := by
    rcases h.1 b hb with ⟨i', hi', _⟩ | ⟨_, he⟩
    · rw [hn] at hi'; cases hi'
    · exact he
  entry := h.2.2
  sig := rfl
  stacksize := rfl

theorem mem_modify_same {arr : Array XBlock} {e : Nat} {g : XBlock → XBlock}
    (hg : ∀ b, (g b).source = b.source ∧ (g b).instructions = b.instructions) {b : XBlock}
    (hb : b ∈ arr.modify e g) : ∃ b0 ∈ arr, b.source = b0.source ∧ b.instructions = b0.instructions := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hb
  rw [Array.getElem_modify]
  have hk' : k < arr.size := by simpa using hk
  split
  · exact ⟨arr[k], Array.getElem_mem hk', (hg _).1, (hg _).2⟩
  · exact ⟨arr[k], Array.getElem_mem hk', rfl, rfl⟩

theorem mem_modify_cover {arr : Array XBlock} {e : Nat} {g : XBlock → XBlock}
    (hg : ∀ b, (g b).source = b.source) {b0 : XBlock}
    (hb : b0 ∈ arr) : ∃ b ∈ arr.modify e g, b.source = b0.source := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hb
  have hk' : k < (arr.modify e g).size := by simpa using hk
  refine ⟨(arr.modify e g)[k], Array.getElem_mem hk', ?_⟩
  rw [Array.getElem_modify]
  split
  · exact hg _
  · rfl

theorem push_last {α : Type} (a : Array α) (x : α) : (a.push x)[(a.push x).size - 1]? = some x := by
  simp

theorem buildXTL_shaped (cfg : Config.CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    {X : XFunction} (h : buildXTL cfg f types = .ok X) : XShapedFn f X := by
  unfold buildXTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hv
  have hins := splitLiveRanges_instructions hv
  obtain ⟨ranges, params, ins⟩ := v
  simp only at hins
  subst hins
  split at h
  · cases h
  rename_i w hw
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine xshaped_of_buildQ (Ret.bind (P := fun arr : Array XBlock =>
      (∀ b ∈ arr, ∃ i, PTree.get b.source f.fn_code = some i ∧ TShaped i (b.instructions.map xtok)) ∧
      ∀ pc i, PTree.get pc f.fn_code = some i → ∃ b ∈ arr, b.source = pc) ?_ ?_ _ _ _ hw) _
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine (forIn'_ret (fun pre (arr : Array XBlock) =>
      (∀ b ∈ arr, ∃ i, PTree.get b.source f.fn_code = some i ∧ TShaped i (b.instructions.map xtok)) ∧
      ∀ idx ∈ pre, ∀ h : idx < (PTree.elements f.fn_code).toArray.size,
        ∃ b ∈ arr, b.source = ((PTree.elements f.fn_code).toArray[idx]'h).1) _ [] _ _ ?_
      (by refine ⟨fun b hb => ?_, fun _ h => ?_⟩ <;> simp_all)).mono ?_
    · intro x hx arr pre ⟨hshape, hcover⟩
      simp only
      refine Ret.bind (ret_makeBlock _ _ _ _ _ _) fun code hc => ret_pure ⟨_, rfl, ?_, ?_⟩
      · intro b hb
        rcases Array.mem_push.mp hb with hb | rfl
        · exact hshape b hb
        · refine ⟨_, PTree.elements_complete_proof _ _ _ ?_, hc⟩
          exact List.getElem_mem _
      · intro idx hidx hlt
        rcases List.mem_append.mp hidx with hidx | hidx
        · obtain ⟨b, hb, hs⟩ := hcover idx hidx hlt
          exact ⟨b, Array.mem_push.mpr (.inl hb), hs⟩
        · simp only [List.mem_singleton] at hidx
          subst hidx
          exact ⟨_, Array.mem_push.mpr (.inr rfl), rfl⟩
    · intro arr ⟨hshape, hcover⟩
      refine ⟨hshape, fun pc i hi => ?_⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (PTree.elements_correct_proof _ _ hi)
      have hlt : idx < (PTree.elements f.fn_code).toArray.size := by simp; exact hidx
      obtain ⟨b, hb, hs⟩ := hcover idx (by simp [List.mem_range'_1]; exact hidx) hlt
      exact ⟨b, hb, by rw [hs]; simp only [List.getElem_toArray, heq]; rfl⟩
  · intro arr ⟨hshape, hcover⟩
    split
    · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun code hc =>
        ret_pure ⟨fun b hb => ?_, fun pc i hi => ?_, ?_⟩
      · rcases Array.mem_push.mp (Array.mem_toList_iff.mp hb) with hb | rfl
        · obtain ⟨b0, hb0, hs, hi⟩ := mem_modify_same (g := fun first =>
            { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
          obtain ⟨i, hget, ht⟩ := hshape b0 hb0
          exact .inl ⟨i, hs ▸ hget, hi ▸ ht⟩
        · exact .inr ⟨entryNode_fresh f.fn_code, _, hc, by simp [xtok]⟩
      · obtain ⟨b0, hb0, hs⟩ := hcover pc i hi
        obtain ⟨b, hb, hs'⟩ := mem_modify_cover (e := ‹Nat›) (g := fun first =>
          { first with predecessors := arr.size :: first.predecessors }) (fun _ => rfl) hb0
        exact ⟨b, Array.mem_toList_iff.mpr (Array.mem_push.mpr (.inl hb)), hs'.trans hs⟩
      · exact ⟨_, push_last _ _, entryNode_fresh f.fn_code⟩
    · exact ret_throw _ _

/-- **Shape matching and entry pairing for allocator output** (§5.5, §5.8):
whenever `allocate` succeeds, `pair_codes` pairs every RTL instruction with
its emitted block (with the instruction's successors), `pair_entrypoints`
succeeds, and frame size and signature agree. -/
theorem allocate_pairs (cfg : Config.CompilerConfig) (ctx : AllocationContext) (f : RTL.function)
    {tf : LTL.function} {stats : AllocationStats} (h : allocate cfg ctx f = .ok (tf, stats)) :
    PairsWith f tf :=
  allocate_pairs_of_build cfg ctx f (fun types _ hb => buildXTL_shaped cfg f types hb) h

end CompCert4Lean.Allocator.Complete.ShapeMatching
