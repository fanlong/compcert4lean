import CompCert4Lean.Allocator.Complete.DegenerateOfPeeling
import CompCert4Lean.Allocator.Complete.ColoringInvariants
import CompCert4Lean.Allocator.Complete.LocalCompetitors
import CompCert4Lean.Allocator.Complete.SpillDefs
import CompCert4Lean.Allocator.Complete.BudgetAnnotation

set_option autoImplicit false

/-!
# The crossing case of the peeling argument

`peel_count`: a member's `peelDegree` is at most the number of its candidate register
neighbours, plus the visible equation temporaries, plus the other trimmed end equation
temporaries. For the newest member of a set of crossing members these are at most `3`, `3` and
`2`, so the degree is below `9`.
-/

namespace CompCert4Lean.Allocator.Complete.CrossingCount

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability Degenerate DegenerateOfPeeling
open Backend.Locations X86.Machregs

variable {context : AllocationContext} {function : XFunction} {g0 : Interference}

/-- **The count.** If `u` is not its own neighbour, its register neighbours that count are in
`Fx`, and its unfixed class neighbours in `S` are in `Vis` or `T`, where `u ∈ T`, then
`peelDegree S u ≤ |Fx| + |Vis| + (|T| - 1)`. -/
theorem peel_count (S : List Nat) (u : Nat) (Fx Vis T : List Nat)
    (hirr : u ∉ g0.adjacency[u]?.getD {})
    (hfix : ∀ w ∈ g0.adjacency[u]?.getD {}, ∀ r, (variableInfo function w).fixed = some (.R r) →
      machineClass r = nodeClass function g0 u → context.reserved.any (regEqual r) = false →
      w ∈ Fx)
    (hunf : ∀ w ∈ g0.adjacency[u]?.getD {}, (variableInfo function w).fixed = none → w ∈ S →
      nodeClass function g0 w = nodeClass function g0 u → w ∈ Vis ∨ w ∈ T)
    (huT : u ∈ T) :
    peelDegree context function g0 S u ≤ Fx.length + Vis.length + (T.length - 1) := by
  unfold peelDegree
  have hnd := (ColoringInvariants.nodup_toList (g0.adjacency[u]?.getD {})).filter
    (fun w => match (variableInfo function w).fixed with
      | some (.R r) => machineClass r == nodeClass function g0 u && !context.reserved.any (regEqual r)
      | some (.S ..) => false
      | none => decide (w ∈ S) && nodeClass function g0 w == nodeClass function g0 u)
  have hsub := List.Nodup.length_le_of_subset (l₂ := Fx ++ Vis ++ T.erase u) hnd (by
    intro w hw
    obtain ⟨hwl, hp⟩ := List.mem_filter.1 hw
    have hwa : w ∈ g0.adjacency[u]?.getD {} := Std.TreeSet.mem_toList.1 hwl
    have hne : w ≠ u := by rintro rfl; exact hirr hwa
    split at hp
    · next r hr =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
        exact List.mem_append_left _ (List.mem_append_left _ (hfix w hwa r hr hp.1 hp.2))
    · simp at hp
    · next hr =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        rcases hunf w hwa hr hp.1 hp.2 with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ ((List.mem_erase_of_ne hne).2 h))
  simp only [List.length_append, List.length_erase_of_mem huT] at hsub
  omega

/-! ## Footprint edges start at definitions -/

open InterferenceFootprint LivenessSound BudgetAnnotation SpillDefs in
/-- The defining side of a footprint edge is a definition, a parallel move scratch or a machine
register. The other side is live after the instruction or mentioned by it. -/
theorem foot_defs (cfg : Config.CompilerConfig) (f : XFunction) (ins : XInstruction) (A : IndexSet)
    {x y : Nat} (h : Foot cfg f ins A x y) :
    (x ∈ xtlDefs ins ∨ x ∈ scratchOf ins ∨ ∃ m, x = machineIndex m) ∧
      (y ∈ A ∨ y ∈ instrVars ins) := by
  refine ⟨?_, (LocalCompetitors.foot_sides cfg f ins A h).2⟩
  cases ins <;> simp only [Foot] at h <;>
    simp only [xtlDefs, scratchOf, List.mem_cons, List.not_mem_nil,
      or_false] at h ⊢
  all_goals grind

/-! ## Windows -/

open SpillExpansion SpillDefs LivenessSound BudgetAnnotation

/-- A window of a spill round: the expansion of original instruction `J` of block `i`, reached
by the recorded run. -/
structure Win (O F : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (rec : Nat → SpillState × SpillState) (i : Nat) (pre : List XInstruction) (J : XInstruction)
    (rest Fpre seg Fpost : List XInstruction) (s s' : SpillState) : Prop where
  exp : SpillWindows.Expansion O F spilled maxAge i pre J rest Fpre seg Fpost s s'
  run : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O i))).run (rec i).1 = .ok ((), s)

/-- `x` was created by the window running from `s` to `s'`. -/
def In (s s' : SpillState) (x : Nat) : Prop := s.variables.size ≤ x ∧ x < s'.variables.size

theorem instrVars_cases (ins : XInstruction) {x : Nat} (h : x ∈ instrVars ins) :
    x ∈ instructionUses ins ∨ x ∈ xtlDefs ins ∨ x ∈ scratchOf ins := by
  cases ins <;> simp only [instrVars, instructionUses, xtlDefs, scratchOf, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> grind

theorem usesOK_mem {V0 : Nat} {vis : Nat → Prop} :
    ∀ (D : List Nat) (code : List XInstruction), UsesOK V0 vis D code →
      ∀ ins ∈ code, ∀ x ∈ instructionUses ins, V0 ≤ x → vis x ∨ x ∈ D ++ defsL code
  | _, [], _, ins, hi, _, _, _ => by simp at hi
  | D, i :: rest, ⟨h1, h2⟩, ins, hi, x, hx, hV => by
      rcases List.mem_cons.1 hi with rfl | hi
      · rcases h1 x hx hV with h | h
        · exact .inl h
        · exact .inr (List.mem_append_left _ h)
      · rcases usesOK_mem (D ++ xtlDefs i) rest h2 ins hi x hx hV with h | h
        · exact .inl h
        · refine .inr ?_
          simp only [defsL, List.flatMap_cons, List.mem_append] at h ⊢
          grind

section
variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
  {rec : Nat → SpillState × SpillState} {i : Nat} {pre : List XInstruction} {J : XInstruction}
  {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState}

/-- `spillInstruction_wb` for `spillStep`. -/
theorem spillStep_wb {V0 W : Nat} {C : List XInstruction} (spilled : IndexSet) (maxAge : Nat)
    (b : Bool) (J : XInstruction) (hJ : ∀ x ∈ instrVars J, x < V0) (s0 : SpillState)
    (hC : C = s0.code.toList) (hW : W = s0.variables.size)
    (hE : ∀ e ∈ s0.equations, V0 ≤ e.temporary → e.temporary < s0.variables.size) :
    Provenance.Hoare (· = s0) (spillStep spilled maxAge b J) (fun _ => WB V0 W C []) := by
  rintro s rfl u s' hr
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run hr
  have hc : (SpillStep.clearIf b s).code = s.code ∧
      (SpillStep.clearIf b s).variables = s.variables ∧
      ∀ e ∈ (SpillStep.clearIf b s).equations, e ∈ s.equations := by
    cases b <;> simp [SpillStep.clearIf]
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have := spillInstruction_wb spilled maxAge J hJ _ (by rw [hc1]) (by rw [hc2])
    (fun e he hV => by rw [hc2]; exact hE e (hc3 e he) hV) _ rfl () s1 h1
  subst hC hW
  cases b
  · exact this
  · exact this.clear

/-- The window facts: the run invariants `WB` and `FT` at its end. -/
theorem Win.facts (hw : Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s')
    (hO : OrigVars O) (hE : EqsLt O.variables.size (rec i).1) :
    EqsLt O.variables.size s ∧
    WB O.variables.size s.variables.size Fpre [] s' ∧
    FT O.variables.size s.variables.size
      (trimEquations 3 maxAge (SpillStep.clearIf (SpillStep.blockTouches O i) s).equations)
      (fun x => x ∈ temps (vis maxAge J (SpillStep.clearIf (SpillStep.blockTouches O i) s).equations))
      Fpre [] [] s' ∧
    segOf Fpre s' = seg := by
  obtain ⟨b0, hb0, hsplit⟩ := hw.exp.orig
  have hpreV : ∀ J' ∈ pre, ∀ x ∈ instrVars J', x < O.variables.size := fun J' h =>
    hO i b0 hb0 J' (by rw [hsplit]; exact List.mem_append_left _ h)
  have hJV : ∀ x ∈ instrVars J, x < O.variables.size :=
    hO i b0 hb0 J (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hEs := run_eqsLt spilled maxAge _ _ pre _ _ hpreV hw.run hE
  have hC : Fpre = s.code.toList := hw.exp.code.1.symm
  have hwb : WB O.variables.size s.variables.size Fpre [] s' := by
    rw [hC]
    exact spillStep_wb spilled maxAge _ J hJV s rfl rfl hEs s rfl () s' hw.exp.run
  refine ⟨hEs, hwb,
    spillStep_ft (V0 := O.variables.size) spilled maxAge _ J hJV s hC rfl rfl
      (fun _ => Iff.rfl) s rfl () s' hw.exp.run, ?_⟩
  simp only [segOf, hw.exp.code.2, List.drop_left]

/-- **Mentions in a window.** A fresh variable mentioned in a window's segment was created by
the window or is a visible equation temporary. -/
theorem Win.mention (hw : Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s')
    (hO : OrigVars O) (hE : EqsLt O.variables.size (rec i).1) {x : Nat} (hx : x ∈ varsL seg)
    (hV : O.variables.size ≤ x) :
    In s s' x ∨ x ∈ temps (vis maxAge J s.equations) := by
  obtain ⟨-, hwb, hft, hseg⟩ := hw.facts hO hE
  obtain ⟨ins, hins, hxi⟩ := List.mem_flatMap.1 hx
  have hdef : ∀ {y}, y ∈ xtlDefs ins → O.variables.size ≤ y → In s s' y := fun {y} hy hVy =>
    hwb.defs y (by rw [hseg]; exact List.mem_flatMap.2 ⟨ins, hins, hy⟩) hVy
  rcases instrVars_cases ins hxi with hu | hd | hs
  · have := usesOK_mem [] _ hft.uses ins (by rw [hseg]; exact hins) x hu hV
    rcases this with h | h
    · exact .inr (SpillExpansion.temps_vis_clearIf maxAge J _ s h)
    · rw [List.nil_append, hseg] at h
      obtain ⟨k, hk, hxk⟩ := List.mem_flatMap.1 h
      exact .inl (hwb.defs x (by rw [hseg]; exact List.mem_flatMap.2 ⟨k, hk, hxk⟩) hV)
  · exact .inl (hdef hd hV)
  · exact absurd (hwb.scr ins (by rw [hseg]; exact hins) x hs) (by omega)

theorem Win.vis_lt (hw : Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s')
    (hO : OrigVars O) (hE : EqsLt O.variables.size (rec i).1) {x : Nat}
    (hx : x ∈ temps (vis maxAge J s.equations)) (hV : O.variables.size ≤ x) :
    x < s.variables.size := by
  obtain ⟨hEs, -⟩ := hw.facts hO hE
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (temps_vis_trim maxAge J _ hx)
  obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist 3 maxAge _ e he
  rw [ht] at hV ⊢; exact hEs o ho hV

end

/-! ## Interference edges between fresh variables -/

/-- Every instruction of a spill round lies in a window (`W1`). -/
def Covers (O F : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (rec : Nat → SpillState × SpillState) : Prop :=
  ∀ (i : Nat) (b : XBlock) (A : List XInstruction) (ins : XInstruction) (B : List XInstruction),
    F.blocks[i]? = some b → b.instructions = A ++ ins :: B →
    ∃ pre J rest Fpre seg Fpost s s' a c, Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' ∧
      seg = a ++ ins :: c ∧ A = Fpre ++ a ∧ B = c ++ Fpost

/-- Windows whose created variables meet are the same window (`W2`). -/
def Disjoint (O F : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (rec : Nat → SpillState × SpillState) : Prop :=
  ∀ (i : Nat) pre J rest Fpre seg Fpost s s' (i' : Nat) pre' J' rest' Fpre' seg' Fpost' t t' (x : Nat),
    Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' →
    Win O F spilled maxAge rec i' pre' J' rest' Fpre' seg' Fpost' t t' → In s s' x → In t t' x →
    i = i' ∧ J = J' ∧ Fpre = Fpre' ∧ seg = seg' ∧ Fpost = Fpost' ∧ s = t ∧ s' = t'

section
variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
  {rec : Nat → SpillState × SpillState}

open InterferenceFootprint in
/-- **An edge at a fresh variable's definition.** A footprint edge from a fresh `x` lies in the
window that created `x`; its other end is live at the end of the segment or mentioned in it. -/
theorem edge_window (cfg : Config.CompilerConfig) {L : Liveness}
    (hcov : Covers O F spilled maxAge rec) (hO : OrigVars O)
    (hE : ∀ i, i < O.blocks.size → EqsLt O.variables.size (rec i).1)
    (hmach : ∀ m, machineIndex m < O.variables.size) {x y : Nat}
    (h : FootEdge cfg F L x y) (hV : O.variables.size ≤ x) :
    ∃ i pre J rest Fpre seg Fpost s s', Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' ∧
      In s s' x ∧ (y ∈ Fpost.foldr (liveBefore F) (L.after[i]?.getD {}) ∨ y ∈ varsL seg) := by
  rcases h with ⟨m, _, hx, _⟩ | ⟨i, b, A, ins, B, hb, hs, hf⟩
  · exact absurd (hmach m) (by omega)
  obtain ⟨pre, J, rest, Fpre, seg, Fpost, s, s', a, c, hw, hseg, hA, hB⟩ := hcov i b A ins B hb hs
  have hi : i < O.blocks.size := by
    obtain ⟨b0, hb0, -⟩ := hw.exp.orig; exact (Array.getElem?_eq_some_iff.1 hb0).1
  obtain ⟨-, hwb, -, hsegOf⟩ := hw.facts hO (hE i hi)
  have hins : ins ∈ seg := by rw [hseg]; simp
  obtain ⟨hxd, hy⟩ := foot_defs cfg F ins _ hf
  have hIn : In s s' x := by
    rcases hxd with hx | hx | ⟨m, rfl⟩
    · exact hwb.defs x (by rw [hsegOf]; exact List.mem_flatMap.2 ⟨ins, hins, hx⟩) hV
    · exact absurd (hwb.scr ins (by rw [hsegOf]; exact hins) x hx) (by omega)
    · exact absurd (hmach m) (by omega)
  refine ⟨i, pre, J, rest, Fpre, seg, Fpost, s, s', hw, hIn, ?_⟩
  rcases hy with hy | hy
  · rw [hB, List.foldr_append] at hy
    rcases BoundaryRegisters.foldr_upper F c _ y hy with ⟨hy, -⟩ | ⟨k, hk, hu⟩
    · exact .inl hy
    · exact .inr (List.mem_flatMap.2 ⟨k, by rw [hseg]; simp [hk], LocalCompetitors.lUse_vars hu⟩)
  · exact .inr (List.mem_flatMap.2 ⟨ins, hins, hy⟩)

end

section
variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
  {rec : Nat → SpillState × SpillState}

theorem trim_lt {V0 : Nat} {s : SpillState} {n m : Nat}
    (h : ∀ e ∈ s.equations, V0 ≤ e.temporary → e.temporary < s.variables.size) {x : Nat}
    (hx : x ∈ temps (trimEquations n m s.equations)) (hV : V0 ≤ x) : x < s.variables.size := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist n m _ e he
  rw [ht] at hV ⊢; exact h o ho hV

open InterferenceFootprint InterferenceSound in
/-- **Older neighbours of a fresh variable.** If `w < u` are fresh and adjacent, and `u` was
created by window `k0`, then `w` is live at the end of `k0`'s segment, was created by `k0`, or is
an equation temporary visible to `k0`'s instruction. -/
theorem older_neighbour (cfg : Config.CompilerConfig) {L : Liveness} (hr : analyzeLiveness F = .ok L)
    (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O) (hcfg : SameCFG F.blocks O.blocks)
    (hO : OrigVars O) (hE : ∀ i, i < O.blocks.size → EqsLt O.variables.size (rec i).1)
    (hcov : Covers O F spilled maxAge rec) (hdis : Disjoint O F spilled maxAge rec)
    (hmach : ∀ m, machineIndex m < O.variables.size)
    {i0 : Nat} {pre0 : List XInstruction} {J0 : XInstruction}
    {rest0 Fpre0 seg0 Fpost0 : List XInstruction} {s0 s0' : SpillState}
    (hw0 : Win O F spilled maxAge rec i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0')
    {u w : Nat} (hu : In s0 s0' u) (hVu : O.variables.size ≤ u) (hVw : O.variables.size ≤ w)
    (hwu : w < u) (hadj : Adj (buildInterference cfg F L) u w) :
    w ∈ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}) ∨ In s0 s0' w ∨
      w ∈ temps (vis maxAge J0 s0.equations) := by
  have hlive := LiveLeast.analyzeLiveness_live hr
  have hi0 : i0 < O.blocks.size := by
    obtain ⟨b0, hb0, -⟩ := hw0.exp.orig; exact (Array.getElem?_eq_some_iff.1 hb0).1
  rcases buildInterference_foot cfg F L hadj with h | h
  · obtain ⟨i, pre, J, rest, Fpre, seg, Fpost, s, s', hw, hIn, hy⟩ :=
      edge_window cfg hcov hO hE hmach h hVu
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      hdis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u hw hw0 hIn hu
    rcases hy with hy | hy
    · exact .inl hy
    · exact .inr (hw.mention hO (hE _ hi0) hy hVw)
  · obtain ⟨i, pre, J, rest, Fpre, seg, Fpost, s, s', hw, hIn, hy⟩ :=
      edge_window cfg hcov hO hE hmach h hVw
    have hi : i < O.blocks.size := by
      obtain ⟨b0, hb0, -⟩ := hw.exp.orig; exact (Array.getElem?_eq_some_iff.1 hb0).1
    obtain ⟨-, hwb, -, -⟩ := hw.facts hO (hE i hi)
    have huIn : In s s' u := by
      refine ⟨by have := hIn.1; omega, ?_⟩
      rcases hy with hy | hy
      · have := d3_after hrec hpred hcfg hO hw.exp hw.run (L.after[i]?.getD {})
          (fun x hx _ => ((hlive i x).2 hx)) u hy hVu
        exact trim_lt hwb.eqs this hVu
      · rcases hw.mention hO (hE i hi) hy hVu with h | h
        · exact h.2
        · have := hw.vis_lt hO (hE i hi) h hVu
          have := hIn.1
          omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      hdis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u hw hw0 huIn hu
    exact .inr (.inl hIn)

end

/-! ## The crossing case -/

section
variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
  {rec : Nat → SpillState × SpillState}

open InterferenceSound in
/-- **The newest of a set of crossing members peels.** Let `u` be the largest of `S`, all of
whose members are fresh; `u` was created by window `k0`, and every member of `S` that `k0`
created is live at the end of its segment (the members are not local, `W4`). If `u`'s counted
register neighbours are among at most three (`D2`), then `u`'s `peelDegree` in `S` is at most
`8`. -/
theorem crossing_peel (cfg : Config.CompilerConfig) {L : Liveness} (hr : analyzeLiveness F = .ok L)
    (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O) (hcfg : SameCFG F.blocks O.blocks)
    (hO : OrigVars O) (hE : ∀ i, i < O.blocks.size → EqsLt O.variables.size (rec i).1)
    (hcov : Covers O F spilled maxAge rec) (hdis : Disjoint O F spilled maxAge rec)
    (hmach : ∀ m, machineIndex m < O.variables.size)
    {i0 : Nat} {pre0 : List XInstruction} {J0 : XInstruction}
    {rest0 Fpre0 seg0 Fpost0 : List XInstruction} {s0 s0' : SpillState}
    (hw0 : Win O F spilled maxAge rec i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0')
    (S : List Nat) (u : Nat) (huS : u ∈ S) (hmax : ∀ w ∈ S, w ≤ u)
    (hfresh : ∀ w ∈ S, O.variables.size ≤ w) (hu : In s0 s0' u)
    (hcross : ∀ w ∈ S, In s0 s0' w → w ∈ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}))
    (hirr : u ∉ (buildInterference cfg F L).adjacency[u]?.getD {})
    (Fx : List Nat) (hFx : Fx.length ≤ 3)
    (hfix : ∀ w ∈ (buildInterference cfg F L).adjacency[u]?.getD {}, ∀ r,
      (variableInfo F w).fixed = some (.R r) →
      machineClass r = nodeClass F (buildInterference cfg F L) u →
      context.reserved.any (regEqual r) = false → w ∈ Fx) :
    peelDegree context F (buildInterference cfg F L) S u ≤ 8 := by
  have hlive := LiveLeast.analyzeLiveness_live hr
  have hend : ∀ x ∈ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}), O.variables.size ≤ x →
      x ∈ temps (trimEquations 3 maxAge s0'.equations) :=
    d3_after hrec hpred hcfg hO hw0.exp hw0.run (L.after[i0]?.getD {})
      (fun x hx _ => (hlive i0 x).2 hx)
  have hle := peel_count (context := context) (function := F) (g0 := buildInterference cfg F L)
    S u Fx (temps (vis maxAge J0 s0.equations)) (temps (trimEquations 3 maxAge s0'.equations)) hirr hfix
    (fun w hw _ hwS _ => by
      have hne : w ≠ u := by rintro rfl; exact hirr hw
      have hwu : w < u := Nat.lt_of_le_of_ne (hmax w hwS) hne
      have hVw := hfresh w hwS
      rcases older_neighbour cfg hr hrec hpred hcfg hO hE hcov hdis hmach hw0 hu (hfresh u huS) hVw
        hwu (show w ∈ _ from hw) with h | h | h
      · exact .inr (hend w h hVw)
      · exact .inr (hend w (hcross w hwS h) hVw)
      · exact .inl h)
    (hend u (hcross u huS hu) (hfresh u huS))
  have h1 : (temps (vis maxAge J0 s0.equations)).length ≤ 3 := by
    simp only [temps, List.length_map]; exact vis_length_le maxAge J0 _
  have h2 : (temps (trimEquations 3 maxAge s0'.equations)).length ≤ 3 := by
    simp only [temps, List.length_map]; exact DegenerateProof.trimEquations_length_le 3 maxAge _
  omega

end

end CompCert4Lean.Allocator.Complete.CrossingCount
