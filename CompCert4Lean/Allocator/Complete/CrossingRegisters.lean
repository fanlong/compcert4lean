import CompCert4Lean.Allocator.Complete.MemberOrigin
import CompCert4Lean.Allocator.Complete.SpillDefs
import CompCert4Lean.Allocator.Complete.EntryLayoutProof

set_option autoImplicit false

/-!
# The fixed registers a crossing fresh variable meets (D2)

`d2`: a fresh variable `u` created by the window of an original instruction `J` of block `j`,
and live after that window, interferes with no variable fixed to a machine register other than
`AX`, `CX` and `DX`.

A block that `touchesOutside` (names such a register, or holds a call, tailcall, parallel move,
or a builtin that clears around itself) has its reload equations cleared around every step
(`spillStep`). So:

* block `j` does not touch outside: else `J`'s window ends with no equations and nothing fresh
  is live after it (`SpillExpansion.d3_after`);
* a touching block mentions only the fresh variables its own run creates (`touch_interval`) and
  ends with no equations, so nothing fresh is live out of it (`SpillExpansion.live_after`); as
  the runs of distinct blocks create disjoint intervals of variables, no instruction of a
  touching block mentions `u` or has `u` live after it;
* in a block that does not touch outside, the rewritten code mentions only the original
  block's variables and fresh ones (`nt_vars`), and clobbers only `AX`, `CX` and `DX`
  (`nt_clobbers`); machine registers are dead at block ends (`round_machine_dead`), so no
  register outside `AX`, `CX`, `DX` is mentioned, clobbered or live there.

An interference edge comes from a footprint at some instruction (`buildInterference_foot`), or
from the registers destroyed at function entry (`AX`, `FP0`) against the entry's live-in set,
which holds nothing fresh: the entry block has no predecessors, so it starts with no
equations (`SpillExpansion.live_fresh`).
-/

namespace CompCert4Lean.Allocator.Complete.CrossingRegisters

open CompCert4Lean.Allocator.Complete LivenessSound SpillExpansion
open CompCert4Lean.Allocator.Complete.InterferenceFootprint (buildInterference_foot FootEdge)
open CompCert4Lean.Allocator.Complete.LocalCompetitors (clobbers foot_sides lUse_vars not_live_of FX)
open CompCert4Lean.Allocator.Complete.BoundaryRegisters (foldr_upper)
open Common.AST X86.Machregs

/-! ## Machine registers -/

theorem machineIndex_inj {r m : mreg} (h : machineIndex r = machineIndex m) : r = m := by
  have h1 := XTLFixed.all_mregs_machineIndex r
  rw [h, XTLFixed.all_mregs_machineIndex m] at h1
  exact (Option.some.inj h1).symm

/-- A register whose index is not `fixedOutside` is `AX`, `CX` or `DX`. -/
theorem inside_of {r : mreg} (h : fixedOutside (machineIndex r) = false) :
    r = .AX ∨ r = .CX ∨ r = .DX := by
  cases r <;> first | (simp; done) | (revert h; decide)

/-! ## What a block that does not touch outside contains -/

/-- The variables `touchesOutside` inspects. -/
def touchedVars (x : XInstruction) : List Nat :=
  instructionUses x ++ (match x with
    | .move _ d | .op _ _ d | .load _ _ _ d | .reload _ d | .spill _ d => [d]
    | .parmove _ ds _ _ | .call _ _ _ ds => ds
    | .builtin _ _ r => Common.AST.params_of_builtin_res r
    | _ => [])

/-- The instruction kinds `touchesOutside` isolates. -/
def touchKind : XInstruction → Bool
  | .call .. | .tailcall .. | .parmove .. => true
  | .builtin external .. => clearsAroundBuiltin external
  | _ => false

theorem touchesOutside_eq (b : XBlock) :
    touchesOutside b = b.instructions.any fun x => (touchedVars x).any fixedOutside || touchKind x :=
  rfl

/-- `touchesOutside` inspects every variable but a parallel move's. -/
theorem vars_touched {x : XInstruction} (hp : touchKind x = false) {v : Nat}
    (hv : v ∈ instrVars x) : v ∈ touchedVars x := by
  cases x <;> simp only [touchKind, Bool.true_eq_false] at hp <;>
    simp only [touchedVars, instrVars, instructionUses, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hv ⊢ <;> grind

theorem untouched_inst {b0 : XBlock} (ht : touchesOutside b0 = false) {x : XInstruction}
    (hx : x ∈ b0.instructions) : (∀ v ∈ instrVars x, fixedOutside v = false) ∧ touchKind x = false := by
  rw [touchesOutside_eq] at ht
  have h := List.any_eq_false.1 ht x hx
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun v hv => ?_, h2⟩
  have := List.any_eq_false.1 h1 v (vars_touched h2 hv)
  simpa using this

theorem clobbers_erase (cfg : Config.CompilerConfig) (y : XInstruction) :
    clobbers cfg (SpillPreserve.erase y) = clobbers cfg y := by
  cases y <;> rfl

/-- The registers an instruction of a block that does not touch outside clobbers. -/
def Inside (cfg : Config.CompilerConfig) (y : XInstruction) : Prop :=
  ∀ m ∈ clobbers cfg y, m = .AX ∨ m = .CX ∨ m = .DX

theorem inside_untouched (cfg : Config.CompilerConfig) {b0 : XBlock} (ht : touchesOutside b0 = false)
    {x : XInstruction} (hx : x ∈ b0.instructions) : Inside cfg x := by
  have h2 := (untouched_inst ht hx).2
  intro m hm
  cases x with
  | move | reload | spill | parmove =>
      simp [clobbers, temp_for_parent_frame] at hm; exact .inl hm
  | op op _ _ =>
      simp only [clobbers] at hm
      unfold destroyed_by_op at hm
      split at hm <;> simp at hm <;> grind
  | load => simp [clobbers, destroyed_by_load] at hm
  | store chunk _ _ _ =>
      simp only [clobbers, destroyed_by_store] at hm
      split at hm <;> simp [CompCert4Lean.X86_64.Archi.ptr64] at hm
  | call | tailcall => simp [touchKind] at h2
  | builtin ext _ _ =>
      simp only [clobbers] at hm
      simp only [touchKind] at h2
      cases ext with
      | EF_memcpy | EF_inline_asm => simp [clearsAroundBuiltin] at h2
      | EF_builtin =>
          simp only [destroyed_by_builtin, List.append_nil] at hm
          split at hm
          · simp at hm; exact .inl hm
          · split at hm <;> simp at hm <;> grind
      | EF_vstore chunk =>
          simp only [destroyed_by_builtin, List.append_nil] at hm
          cases chunk <;> simp [CompCert4Lean.X86_64.Archi.ptr64] at hm
      | _ => simp [destroyed_by_builtin] at hm
  | cond => simp [clobbers, destroyed_by_cond] at hm
  | jumptable => simp [clobbers, destroyed_by_jumptable] at hm; grind
  | branch | ret => simp [clobbers] at hm

/-! ## A touching block mentions only what its run creates -/

theorem instrVars_cases (ins : XInstruction) {x : Nat} (h : x ∈ instrVars ins) :
    x ∈ instructionUses ins ∨ x ∈ BudgetAnnotation.xtlDefs ins ∨ x ∈ SpillDefs.scratchOf ins := by
  cases ins <;> simp only [instrVars, instructionUses, BudgetAnnotation.xtlDefs, SpillDefs.scratchOf,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> grind

theorem usesOK_mem {V0 : Nat} {vis : Nat → Prop} :
    ∀ (D : List Nat) (code : List XInstruction), UsesOK V0 vis D code →
      ∀ ins ∈ code, ∀ x ∈ instructionUses ins, V0 ≤ x → vis x ∨ x ∈ D ++ defsL code
  | _, [], _, ins, hi, _, _, _ => by simp at hi
  | D, i :: rest, ⟨h1, h2⟩, ins, hi, x, hx, hV => by
      rcases List.mem_cons.1 hi with rfl | hi
      · rcases h1 x hx hV with h | h
        · exact .inl h
        · exact .inr (List.mem_append_left _ h)
      · rcases usesOK_mem (D ++ BudgetAnnotation.xtlDefs i) rest h2 ins hi x hx hV with h | h
        · exact .inl h
        · refine .inr ?_
          simp only [defsL, List.flatMap_cons, List.mem_append] at h ⊢
          grind

/-- From a state without equations, an instruction's expansion mentions only original variables
and the fresh ones it creates. -/
theorem win_fresh (spilled : IndexSet) (maxAge V0 : Nat) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) {t t' : SpillState} (ht : t.equations = [])
    (h : (spillInstruction spilled maxAge J).run t = .ok ((), t')) :
    t.code.toList <+: t'.code.toList ∧ t.variables.size ≤ t'.variables.size ∧
    ∀ y ∈ t'.code.toList.drop t.code.toList.length, ∀ x ∈ instrVars y, V0 ≤ x →
      t.variables.size ≤ x ∧ x < t'.variables.size := by
  have hw := SpillDefs.spillInstruction_wb (V0 := V0) (W := t.variables.size) (C := t.code.toList)
    spilled maxAge J hJ t rfl rfl (by simp [ht]) t rfl () t' h
  have hf := spillInstruction_ft (V0 := V0) (W := t.variables.size)
    (E0 := trimEquations 3 maxAge t.equations) (vis := fun _ => False) (C := t.code.toList)
    spilled maxAge J hJ t rfl rfl rfl (fun x => by
      rw [ht]; unfold SpillExpansion.vis; split <;> simp [trimEquations]) t rfl () t' h
  refine ⟨hw.code, hw.size, fun y hy x hx hV => ?_⟩
  rcases instrVars_cases y hx with hu | hd | hs
  · rcases usesOK_mem [] _ hf.uses y hy x hu hV with h | h
    · exact h.elim
    · exact ⟨(hw.defs x (by simpa using h) hV).1, (hw.defs x (by simpa using h) hV).2⟩
  · exact hw.defs x (List.mem_flatMap.2 ⟨y, hy, hd⟩) hV
  · exact absurd (hw.scr y hy x hs) (by omega)

/-- A run of isolated steps mentions only original variables and the fresh ones it creates, and
a nonempty one ends with no equations. -/
theorem iso_run (spilled : IndexSet) (maxAge V0 : Nat) :
    ∀ (L : List XInstruction) (t0 t1 : SpillState), (∀ J ∈ L, ∀ x ∈ instrVars J, x < V0) →
      (L.forM (spillStep spilled maxAge true)).run t0 = .ok ((), t1) →
      t0.code.toList <+: t1.code.toList ∧ t0.variables.size ≤ t1.variables.size ∧
      (L ≠ [] → t1.equations = []) ∧
      ∀ y ∈ t1.code.toList.drop t0.code.toList.length, ∀ x ∈ instrVars y, V0 ≤ x →
        t0.variables.size ≤ x ∧ x < t1.variables.size
  | [], t0, t1, _, h => by
      have h' : (pure () : SpillM Unit).run t0 = .ok ((), t1) := h
      simp only [Pure.pure] at h'
      obtain ⟨-, rfl⟩ := h'
      refine ⟨List.prefix_refl _, Nat.le_refl _, fun h => absurd rfl h, fun y hy => ?_⟩
      rw [List.drop_length] at hy
      simp at hy
  | J :: L, t0, t1, hL, h => by
      obtain ⟨s', hJ, hrest⟩ := SpillWindows.run_forM_cons h
      obtain ⟨s1, hJ1, rfl⟩ := SpillStep.spillStep_run hJ
      obtain ⟨p1, z1, w1⟩ := win_fresh spilled maxAge V0 J (hL J (List.mem_cons_self ..))
        (t := SpillStep.clearIf true t0) rfl hJ1
      simp only [SpillStep.clearIf_code, SpillStep.clearIf_variables] at p1 z1 w1
      obtain ⟨p2, z2, e2, w2⟩ := iso_run spilled maxAge V0 L _ t1
        (fun J' h' => hL J' (List.mem_cons_of_mem _ h')) hrest
      simp only [SpillStep.clearIf_code, SpillStep.clearIf_variables] at p2 z2 w2
      refine ⟨p1.trans p2, Nat.le_trans z1 z2, fun _ => ?_, fun y hy x hx hV => ?_⟩
      · cases L with
        | nil =>
            have h' : (pure () : SpillM Unit).run (SpillStep.clearIf true s1) = .ok ((), t1) := hrest
            simp only [Pure.pure] at h'
            obtain ⟨-, rfl⟩ := h'
            rfl
        | cons => exact e2 (List.cons_ne_nil _ _)
      · rw [drop_prefix_append p1 p2, List.mem_append] at hy
        rcases hy with hy | hy
        · have := w1 y hy x hx hV; omega
        · have := w2 y hy x hx hV; omega

/-- **A touching block** mentions only original variables and those its run creates, and ends
with no equations. -/
theorem touch_interval {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hO : OrigVars O)
    {i : Nat} {b0 b : XBlock} (hb0 : O.blocks[i]? = some b0) (hb : F.blocks[i]? = some b)
    (ht : touchesOutside b0 = true) :
    (rec i).2.equations = [] ∧ ∀ y ∈ b.instructions, ∀ x ∈ instrVars y, O.variables.size ≤ x →
      (rec i).1.variables.size ≤ x ∧ x < (rec i).2.variables.size := by
  obtain ⟨⟨b0', b', hb0', hb', hc, hrun, hcode, -⟩, -⟩ := hrec i b hb
  rw [hb0] at hb0'; cases hb0'
  rw [hb] at hb'; cases hb'
  rw [ht] at hrun
  obtain ⟨-, -, he, hw⟩ := iso_run spilled maxAge O.variables.size _ _ _ (hO i b0 hb0) hrun
  refine ⟨he fun hnil => ?_, fun y hy x hx hV => hw y ?_ x hx hV⟩
  · rw [touchesOutside_eq, hnil] at ht; simp at ht
  · rw [hc]; simpa [← hcode] using hy

/-! ## What the rewriting of a block that does not touch outside contains -/

/-- The original variables a rewritten block mentions are the original block's. -/
theorem nt_vars {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) {i : Nat}
    (hfresh : ∀ e ∈ (rec i).1.equations, O.variables.size ≤ e.temporary)
    {b0 b : XBlock} (hb0 : O.blocks[i]? = some b0) (hb : F.blocks[i]? = some b) :
    ∀ y ∈ b.instructions, ∀ v ∈ instrVars y, v < O.variables.size →
      ∃ x ∈ b0.instructions, v ∈ instrVars x := by
  obtain ⟨⟨b0', b', hb0', hb', hc, hrun, hcode, hv1, -⟩, -⟩ := hrec i b hb
  rw [hb0] at hb0'; cases hb0'
  rw [hb] at hb'; cases hb'
  let G : Nat → Prop := fun v => O.variables.size ≤ v ∨ ∃ x ∈ b0.instructions, v ∈ instrVars x
  have hpr : IncomingProof.PR G O.variables.size (IncomingProof.VarsG G)
      (b0.instructions.forM (spillStep spilled maxAge (touchesOutside b0))) (fun _ => True) :=
    IncomingProof.pr_forM_mem _ fun x hx => IncomingProof.pr_spillStep _
      (IncomingProof.pr_spill_good (fun v h => .inl h) spilled maxAge x
        (fun v hv => .inr ⟨x, hx, hv⟩))
  have hks := (hpr _ ⟨hv1, fun e he => .inl (hfresh e he), fun y hy => by simp [hc] at hy⟩
    () _ hrun).1
  intro y hy v hv hlt
  rcases hks.2.2 y (by rw [← hcode]; exact hy) v hv with h | h
  · omega
  · exact h

/-- **A block that does not touch outside** clobbers only `AX`, `CX` and `DX`. -/
theorem nt_clobbers (cfg : Config.CompilerConfig) {O F : XFunction} {spilled : IndexSet}
    {maxAge : Nat} {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec)
    {i : Nat} {b0 b : XBlock} (hb0 : O.blocks[i]? = some b0) (hb : F.blocks[i]? = some b)
    (ht : touchesOutside b0 = false) : ∀ y ∈ b.instructions, Inside cfg y := by
  obtain ⟨⟨b0', b', hb0', hb', hc, hrun, hcode, -⟩, -⟩ := hrec i b hb
  rw [hb0] at hb0'; cases hb0'
  rw [hb] at hb'; cases hb'
  have hh : SpillPreserve.Helpers (Inside cfg) := fun a b =>
    ⟨by simp [Inside, clobbers, temp_for_parent_frame], by simp [Inside, clobbers, temp_for_parent_frame],
      by simp [Inside, clobbers, temp_for_parent_frame]⟩
  have hp : XTLFixed.Pres (SpillPreserve.CodeP (Inside cfg))
      (b0.instructions.forM (spillStep spilled maxAge (touchesOutside b0))) :=
    SpillPreserve.pres_forM_mem _ _ fun x hx => XTLFixed.pres_spillStep (fun _ h => h)
      (SpillPreserve.spillInstruction_codeP hh spilled maxAge x fun y hy m hm => by
        rw [← clobbers_erase, hy, clobbers_erase] at hm
        exact inside_untouched cfg ht hx m hm)
  intro y hy
  unfold XTLFixed.Pres at hp
  exact hp _ (fun y hy => by simp [hc] at hy) () _ hrun y (by rw [← hcode]; exact hy)

/-! ## D2 -/

/-- What is known about a fresh variable `u` created by the window of `J`, the original
instruction `pre ++ J :: rest` of block `j` of a spill round `F`, and live after that window. -/
structure D2Ctx (cfg : Config.CompilerConfig) (source : Backend.RTL.function)
    (types : Backend.RTLtyping.regenv) (initial : XFunction) (L0 : Liveness) (spilled : IndexSet)
    (round n : Nat) (F : XFunction) (L : Liveness) (rec : Nat → SpillState × SpillState) (j : Nat)
    (pre : List XInstruction) (J : XInstruction) (rest Fpre seg Fpost : List XInstruction)
    (s s' : SpillState) (u : Nat) : Prop where
  types_ok : Backend.RTLtyping.type_function cfg source = .OK types
  init : buildXTL cfg source types = .ok initial
  live0 : analyzeLiveness initial = .ok L0
  round_ok : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n)
  live : analyzeLiveness F = .ok L
  rec_ok : Rec (eliminateDeadCode initial L0).1 F spilled (SpillTraversal.roundAge round) rec
  /-- Blocks start with fresh equation temporaries. -/
  fresh_eqs : ∀ i, i < (eliminateDeadCode initial L0).1.blocks.size →
    ∀ e ∈ (rec i).1.equations, (eliminateDeadCode initial L0).1.variables.size ≤ e.temporary
  /-- The runs of distinct blocks create disjoint intervals of variables. -/
  sep : ∀ i, i < (eliminateDeadCode initial L0).1.blocks.size → i ≠ j →
    (rec i).2.variables.size ≤ (rec j).1.variables.size ∨
      (rec j).2.variables.size ≤ (rec i).1.variables.size
  exp : SpillWindows.Expansion (eliminateDeadCode initial L0).1 F spilled
    (SpillTraversal.roundAge round) j pre J rest Fpre seg Fpost s s'
  run : (pre.forM (spillStep spilled (SpillTraversal.roundAge round)
    (SpillStep.blockTouches (eliminateDeadCode initial L0).1 j))).run (rec j).1 = .ok ((), s)
  /-- `u` was created by `J`'s window. -/
  created : s.variables.size ≤ u ∧ u < s'.variables.size
  /-- `u` is live after `J`'s window. -/
  crosses : u ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {})

/-- **D2**, for the windows of a spill round: a fresh variable live after the window that created
it interferes with no variable fixed to a machine register other than `AX`, `CX` and `DX`. -/
def D2For : Prop :=
  ∀ {cfg source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost s s' u},
    D2Ctx cfg source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost s s' u →
    ∀ w ∈ (buildInterference cfg F L).adjacency[u]?.getD {}, ∀ r,
      (variableInfo F w).fixed = some (.R r) → w ∈ [mreg.AX, .CX, .DX].map machineIndex

theorem d2 : D2For := by
  intro cfg source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost s s' u h
    w hw r hr
  have hO := MemberOrigin.origVars h.types_ok h.init L0
  have hpred := MemberOrigin.predWF_O h.types_ok h.init L0
  have hcfg := sameCFG_insertSpills _ _ _ _ _ h.round_ok
  have hmach := MemberOrigin.machine_lt h.init L0
  have hBL := LiveLeast.analyzeLiveness_live h.live
  have hrec := h.rec_ok
  have hx := h.exp
  have hV : (eliminateDeadCode initial L0).1.variables.size ≤ u := Nat.le_trans hx.vars.1 h.created.1
  -- The window's run starts after block `j`'s start and ends before its end.
  have hz1 : (rec j).1.variables.size ≤ s.variables.size :=
    SpillIncoming.run_size_le _ _ _ _ _ _ h.run
  have hz2 : s'.variables.size ≤ (rec j).2.variables.size :=
    SpillIncoming.run_size_le _ _ _ _ _ _ (expansion_rest hrec hx h.run).2.1
  -- Block `j` does not touch outside: else nothing fresh is live after `J`'s window.
  have hnt : SpillStep.blockTouches (eliminateDeadCode initial L0).1 j = false := by
    cases ht : SpillStep.blockTouches (eliminateDeadCode initial L0).1 j
    · rfl
    · exfalso
      have hrun := hx.run
      rw [ht] at hrun
      obtain ⟨s1, -, hs'⟩ := SpillStep.spillStep_run hrun
      have := d3_after hrec hpred hcfg hO hx h.run (L.after[j]?.getD {})
        (fun x hx' _ => (hBL j x).2 hx') u h.crosses hV
      rw [hs'] at this
      simp [temps, trimEquations] at this
  -- `w` is machine register `r`.
  have hFV : XTLFixed.FixedV F.variables := by
    have h0 := XTLFixed.buildXTL_binv h.init
    have he := XTLFixed.insertSpills_ext h.round_ok
    rw [XTLFixed.eliminateDeadCode_vars] at he
    exact XTLFixed.FixedV.ext he h0
  have hwr : w = machineIndex r :=
    hFV.1 w (machineIndex r) (.R r) (XTLFixed.fixedAt_of_variableInfo hr) (hFV.2 r).2
  subst hwr
  suffices hin : r = .AX ∨ r = .CX ∨ r = .DX by
    rcases hin with rfl | rfl | rfl <;> simp
  refine Classical.byContradiction fun hout => ?_
  have hfo : fixedOutside (machineIndex r) = true := by
    cases hf : fixedOutside (machineIndex r)
    · exact absurd (inside_of hf) hout
    · rfl
  -- Where `u` is mentioned or live, the block does not touch outside.
  have uat : ∀ (i : Nat) (b : XBlock), F.blocks[i]? = some b → ∀ pre' ins post, b.instructions = pre' ++ ins :: post →
      (u ∈ instrVars ins ∨ u ∈ post.foldr (liveBefore F) (L.after[i]?.getD {})) →
      ∃ b0, (eliminateDeadCode initial L0).1.blocks[i]? = some b0 ∧ touchesOutside b0 = false := by
    intro i b hb pre' ins post hsplit hu
    obtain ⟨b0, hb0, -⟩ := EntryBlockProof.sameCFG_get' hcfg hb
    refine ⟨b0, hb0, ?_⟩
    cases ht : touchesOutside b0
    · rfl
    · exfalso
      obtain ⟨he, hint⟩ := touch_interval hrec hO hb0 hb ht
      have mention : ∀ y ∈ b.instructions, u ∉ instrVars y := fun y hy hu => by
        obtain ⟨h1, h2⟩ := hint y hy u hu hV
        by_cases hij : i = j
        · subst hij
          rw [SpillStep.blockTouches_eq hb0, ht] at hnt
          cases hnt
        · have hi : i < (eliminateDeadCode initial L0).1.blocks.size :=
            (Array.getElem?_eq_some_iff.1 hb0).1
          have := h.created
          rcases h.sep i hi hij with hs | hs <;> omega
      rcases hu with hu | hu
      · exact mention ins (by rw [hsplit]; simp) hu
      · rcases foldr_upper F post _ u hu with ⟨ha, -⟩ | ⟨k, hk, hku⟩
        · have := live_after hrec hpred hcfg hO ((hBL i u).2 ha) hV
          rw [he] at this
          simp [temps, trimEquations] at this
        · exact mention k (by rw [hsplit]; simp [hk]) (lUse_vars hku)
  -- Where a block does not touch outside, `r` is not mentioned, clobbered or live.
  have absent : ∀ (i : Nat) (b b0 : XBlock), F.blocks[i]? = some b →
      (eliminateDeadCode initial L0).1.blocks[i]? = some b0 → touchesOutside b0 = false →
      ∀ y ∈ b.instructions, machineIndex r ∉ FX cfg y := by
    intro i b b0 hb hb0 ht y hy hm
    rcases List.mem_append.1 hm with hm | hm
    · have hi : i < (eliminateDeadCode initial L0).1.blocks.size :=
        (Array.getElem?_eq_some_iff.1 hb0).1
      obtain ⟨x, hx0, hxv⟩ := nt_vars hrec (h.fresh_eqs i hi) hb0 hb y hy _ hm (hmach r)
      have := (untouched_inst ht hx0).1 _ hxv
      rw [hfo] at this
      cases this
    · obtain ⟨m, hm, hmr⟩ := List.mem_map.1 hm
      exact hout (by rw [← machineIndex_inj hmr]; exact nt_clobbers cfg hrec hb0 hb ht y hy m hm)
  have dead : ∀ (i : Nat) (b b0 : XBlock), F.blocks[i]? = some b →
      (eliminateDeadCode initial L0).1.blocks[i]? = some b0 → touchesOutside b0 = false →
      ∀ pre' ins post, b.instructions = pre' ++ ins :: post →
      machineIndex r ∉ post.foldr (liveBefore F) (L.after[i]?.getD {}) := by
    intro i b b0 hb hb0 ht pre' ins post hsplit
    refine not_live_of (BoundaryRegisters.round_machine_dead h.types_ok h.init h.live0
      (.inr ⟨spilled, round, n, h.round_ok⟩) h.live hr i).1 fun y hy hm => ?_
    exact absent i b b0 hb hb0 ht y (by rw [hsplit]; simp [hy]) (List.mem_append_left _ hm)
  -- Nothing fresh is live into the entry block, which has no predecessors.
  have entry : u ∉ L.before[F.entry]?.getD {} := by
    intro hu
    have hlive := (hBL _ u).1 hu
    have hmem := live_fresh hrec hpred hcfg hO hlive hV
    obtain ⟨bE, hbE⟩ : ∃ bE, F.blocks[F.entry]? = some bE := by
      cases hlive with
      | step _ c hc => exact ⟨c, hc⟩
    obtain ⟨bs, E, hbs, hEp, hent, -⟩ := BoundaryRegisters.buildXTL_closed h.init
    have hOE : (eliminateDeadCode initial L0).1.blocks[(eliminateDeadCode initial L0).1.entry]? =
        some (eliminatedBlock initial L0 initial.entry E) := by
      rw [eliminateDeadCode_blocks, show (eliminateDeadCode initial L0).1.entry = initial.entry by
        unfold eliminateDeadCode; rfl, hbs, hent]
      simp
    have hFE := (EntryBlockProof.insertSpills_entry hOE h.round_ok).1
    rcases (hrec _ bE hbE).2 with h0 | ⟨hs, -⟩
    · rw [h0] at hmem; simp [temps, trimEquations] at hmem
    · rw [hFE] at hs
      simp [SpillTraversal.Single, hOE, eliminatedBlock, hEp] at hs
  have hadj : InterferenceSound.Adj (buildInterference cfg F L) u (machineIndex r) := hw
  rcases buildInterference_foot cfg F L hadj with hE | hE
  · rcases hE with ⟨m, -, hum, -⟩ | ⟨i, b, pre', ins, post, hb, hs, hf⟩
    · have := hmach m; omega
    · obtain ⟨hx1, hy1⟩ := foot_sides cfg F ins _ hf
      have hu : u ∈ instrVars ins := by
        rcases List.mem_append.1 hx1 with h1 | h1
        · exact h1
        · obtain ⟨m, -, hm⟩ := List.mem_map.1 h1
          have := hmach m; omega
      obtain ⟨b0, hb0, ht⟩ := uat i b hb pre' ins post hs (.inl hu)
      rcases hy1 with hy1 | hy1
      · exact dead i b b0 hb hb0 ht pre' ins post hs hy1
      · exact absent i b b0 hb hb0 ht ins (by rw [hs]; simp) (List.mem_append_left _ hy1)
  · rcases hE with ⟨m, hm, hrm, hu⟩ | ⟨i, b, pre', ins, post, hb, hs, hf⟩
    · cases machineIndex_inj hrm
      simp only [destroyed_at_function_entry, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hout (.inl rfl)
      · exact entry hu
    · obtain ⟨hx1, hy1⟩ := foot_sides cfg F ins _ hf
      obtain ⟨b0, hb0, ht⟩ := uat i b hb pre' ins post hs hy1.symm
      exact absent i b b0 hb hb0 ht ins (by rw [hs]; simp) hx1

end CompCert4Lean.Allocator.Complete.CrossingRegisters
