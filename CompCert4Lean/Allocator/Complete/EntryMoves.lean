import CompCert4Lean.Allocator.Complete.BudgetObligations
import CompCert4Lean.Allocator.Complete.ConventionsFacts

set_option autoImplicit false

/-!
# Equations through emitted parallel moves (completeness plan §5.6, §5.8)

`ParmoveTrack` is the statement of the shared lemma about the moves the LTL emitter produces for
a parallel move (`resolveParallelMoves`) and for a single move (`emitMove`): tracking equations
backwards through them (`track_moves`) renames each equation at a destination to the matching
source and keeps every other equation, provided the other equations avoid everything the moves
write. The emission track proves it (per-shape `MovesWithin` of block moves); the entry
obligation uses it at the function entry.
-/

namespace CompCert4Lean.Allocator.Complete.EntryMoves

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- The location whose value a parallel move `dsts := srcs` stores into `l`. -/
def parPre (srcs dsts : List loc) (l : loc) : loc :=
  match dsts.findIdx? (fun d => locEqual d l) with
  | some i => srcs[i]?.getD l
  | none => l

/-- What the moves of `dsts := srcs` may write, besides the destinations: the two temporaries,
the frame-access and float scratch registers, and fresh local slots from offset `slot` on. -/
def AvoidsScratch (it ft : mreg) (slot : Nat) (l : loc) : Prop :=
  Loc.diff l (.R it) ∧ Loc.diff l (.R ft) ∧ Loc.diff l (.R AX) ∧ Loc.diff l (.R FP0) ∧
    ∀ ofs ty, (slot : Int) ≤ intOfZ ofs → Loc.diff l (.S .Local ofs ty)

/-- An equation set the moves of `dsts := srcs` can be tracked through: each equation sits
exactly at a destination, with a type both that destination and its source can hold, or avoids
every destination and every scratch location. -/
def ParSafe (env : RTLtyping.regenv) (srcs dsts : List loc) (it ft : mreg) (slot : Nat)
    (E : eqs) : Prop :=
  ∀ q, EqSet.In q E.eqs1 →
    (∃ i, ∃ (h : i < dsts.length) (hs : i < srcs.length), q.eloc = dsts[i] ∧
        subtype (sel_type q.ekind (env q.ereg)) (Loc.type dsts[i]) = true ∧
        subtype (sel_type q.ekind (env q.ereg)) (Loc.type srcs[i]) = true) ∨
      ((∀ d ∈ dsts, Loc.diff q.eloc d) ∧ AvoidsScratch it ft slot q.eloc)

/-- The moves `track_moves` sees for an emitted move sequence `code` ahead of the rest of a block,
in execution order (`extract_moves_ext` accumulates them reversed), and the equations they
produce: each is an equation of `E` with its location replaced by the parallel-move source
(`parPre`). -/
def TracksAs (env : RTLtyping.regenv) (srcs dsts : List loc) (it ft : mreg) (slot : Nat)
    (code : List LTL.instruction) : Prop :=
  ∃ mv : List move, (∀ (accu : List move) (rest : List LTL.instruction),
      extract_moves_ext accu (code ++ rest) = extract_moves_ext (mv.reverse ++ accu) rest) ∧
    ∀ E, ParSafe env srcs dsts it ft slot E → ∃ M, track_moves env mv E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = parPre srcs dsts q.eloc

/-- An equation set a single move `d := s` can be tracked through: each equation sits exactly at
`d`, with a type `d` and `s` can hold, or avoids `d` and every register the move destroys. -/
def MoveSafe (env : RTLtyping.regenv) (s d : loc) (E : eqs) : Prop :=
  ∀ q, EqSet.In q E.eqs1 →
    (q.eloc = d ∧ subtype (sel_type q.ekind (env q.ereg)) (Loc.type d) = true ∧
        subtype (sel_type q.ekind (env q.ereg)) (Loc.type s) = true) ∨
      (Loc.diff q.eloc d ∧ ∀ m ∈ destroyed_by_move s d, Loc.diff q.eloc (.R m))

/-- The moves `track_moves` sees for the code `emitMove s d` emits (at most one instruction), and
their effect: equations at `d` move to `s`, the others stay. -/
def MoveTracks (env : RTLtyping.regenv) (s d : loc) (code : List LTL.instruction) : Prop :=
  ∃ mv : List move, (∀ (accu : List move) (rest : List LTL.instruction),
      extract_moves_ext accu (code ++ rest) = extract_moves_ext (mv.reverse ++ accu) rest) ∧
    ∀ E, MoveSafe env s d E → ∃ M, track_moves env mv E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = if q.eloc = d then s else q.eloc

/-- **The shared emitted-move lemma (statement).** Destinations of a parallel move are pairwise
disjoint (`Loc.diff`); no source or destination is `FP0` (destroyed by a float `Lsetstack`, so
it cannot hold a pending value), nor is the float temporary; no source or destination is a
local slot at or above `slot` (where the save slots go); and when a source is an incoming
slot (whose `Lgetstack` destroys `AX`, `destroyed_by_getstack`) no source or destination is
`AX`, sources are registers or incoming slots and destinations are registers or local slots.
A single move (`emitMove`, at most one instruction) has its own precise form, `MoveTracks`. -/
def ParmoveTrack : Prop :=
  (∀ env srcs dsts it ft (slot : Nat) code slot',
    dsts.Pairwise Loc.diff →
    (∀ l ∈ srcs ++ dsts, Loc.diff l (.R FP0)) ∧ ft ≠ FP0 →
    (∀ l ∈ srcs ++ dsts, ∀ ofs ty, (slot : Int) ≤ intOfZ ofs → Loc.diff l (.S .Local ofs ty)) →
    ((∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs) →
      (∀ s ∈ srcs, Loc.diff s (.R AX) ∧ ((∃ m, s = .R m) ∨ ∃ ofs ty, s = .S .Incoming ofs ty)) ∧
      (∀ d ∈ dsts, Loc.diff d (.R AX) ∧ ((∃ m, d = .R m) ∨ ∃ ofs ty, d = .S .Local ofs ty))) →
    resolveParallelMoves srcs dsts it ft slot = .ok (code, slot') →
    TracksAs env srcs dsts it ft slot code) ∧
  (∀ env s d code, emitMove s d = .ok code → MoveTracks env s d code)

/-! ## Parameter locations -/

theorem diff_param_reg {r m : mreg}
    (hr : r ∈ X86.Conventions1.int_param_regs_elf64 ∨ r ∈ X86.Conventions1.float_param_regs_elf64)
    (hm : m ∈ destroyed_at_function_entry) : Loc.diff (.R r) (.R m) := by
  show r ≠ m
  intro h; subst h
  simp only [destroyed_at_function_entry, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp [X86.Conventions1.int_param_regs_elf64, X86.Conventions1.float_param_regs_elf64] at hr

/-- Under System V, every parameter location is a single register or incoming slot, away from
the registers destroyed at function entry. -/
theorem parameters_avoid_entry (cfg : Config.CompilerConfig) (sg : signature)
    (hwin : X86_64.Archi.win64 cfg = false) :
    ∀ p ∈ Conventions.loc_parameters cfg sg, ∃ l, p = .One l ∧
      ∀ m ∈ destroyed_at_function_entry, Loc.diff l (.R m) := by
  intro p hp
  simp only [Conventions.loc_parameters, List.mem_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  have ha' : a ∈ X86.Conventions1.loc_arguments_elf64 (proj_sig_args sg) .Z0 .Z0 .Z0 := by
    simpa [X86.Conventions1.loc_arguments, hwin, X86_64.Archi.ptr64] using ha
  obtain ⟨l, rfl, hl⟩ := ConventionsFacts.elf64_above _ _ _ _ a ha'
  refine ⟨_, rfl, fun m hm => ?_⟩
  cases l with
  | R r =>
      simp only [ConventionsFacts.Above] at hl
      have hr : r ∈ X86.Conventions1.int_param_regs_elf64 ∨
          r ∈ X86.Conventions1.float_param_regs_elf64 := by
        rcases hl with ⟨k, _, h⟩ | ⟨k, _, h⟩
        · exact .inl (List.mem_of_getElem? h)
        · exact .inr (List.mem_of_getElem? h)
      exact diff_param_reg hr hm
  | S sl ofs ty => cases sl <;> trivial

end CompCert4Lean.Allocator.Complete.EntryMoves
