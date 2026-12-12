import CompCert4Lean.Backend.Allocation
import CompCert4Lean.Allocator.Allocator

/-!
# Shape matching for allocator output (§5.5)

The validator pairs every RTL instruction with the LTL block emitted at the
same node (`Allocation.pair_codes`), and `transfer` rejects a node whose pair
fails ("unmatched block"). This module gives a block grammar, `LShaped`, that
is sufficient for `pair_instr_block` to succeed: a run of moves, optionally
the instruction's own LTL counterpart, more moves where the checker allows
them, and the terminator. `pair_instr_block_of_shaped` proves that every
`LShaped` block pairs, and that the resulting shape has the RTL instruction's
successors, so the live region of the validator's analysis stays inside the
RTL code.
-/

namespace CompCert4Lean.Allocator.ShapeMatching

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

end CompCert4Lean.Allocator.ShapeMatching
