import CompCert4Lean.Allocator.Complete.CrossingCount
import CompCert4Lean.Allocator.Complete.SpillChains
import CompCert4Lean.Allocator.Complete.MemberOrigin

set_option autoImplicit false

/-!
# `Degenerate` from the window facts

`degenerate_of_windows` assembles the peeling argument. In a nonempty set `S` of members, a
member that is local to a window peels by (D1). Otherwise every member is fresh and crossing,
and the newest peels by `CrossingCount.crossing_peel`, with (D2) bounding its register
neighbours.
-/

namespace CompCert4Lean.Allocator.Complete.DegenerateGlue

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability Degenerate DegenerateOfPeeling
open CrossingCount SpillExpansion SpillDefs LivenessSound InterferenceSound
open Backend.Locations X86.Machregs
open CompCert4Lean.Backend

theorem exists_max : ∀ S : List Nat, S ≠ [] → ∃ u ∈ S, ∀ w ∈ S, w ≤ u
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: rest, _ => by
      obtain ⟨u, hu, hmax⟩ := exists_max (b :: rest) (by simp)
      by_cases hau : u ≤ a
      · exact ⟨a, by simp, fun w hw => by
          rcases List.mem_cons.1 hw with rfl | hw
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax w hw) hau⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, fun w hw => by
          rcases List.mem_cons.1 hw with rfl | hw
          · omega
          · exact hmax w hw⟩

section
variable {context : AllocationContext} {F : XFunction} {g : Interference}

/-- A member's `peelDegree` is at most the size of any list containing its competitors of rank
`0`. -/
theorem peel_le_of_competitors (S : List Nat) (u : Nat) (hS : ∀ w ∈ S, Members F g w)
    (W : List Nat)
    (hW : ∀ w ∈ g.adjacency[u]?.getD {}, competes context F g (fun _ => 0) (nodeClass F g u) u w = true →
      w ∈ W) :
    peelDegree context F g S u ≤ W.length := by
  unfold peelDegree
  refine List.Nodup.length_le_of_subset ((ColoringInvariants.nodup_toList _).filter _) fun w hw => ?_
  obtain ⟨hwl, hp⟩ := List.mem_filter.1 hw
  have hwa : w ∈ g.adjacency[u]?.getD {} := Std.TreeSet.mem_toList.1 hwl
  refine hW w hwa ?_
  unfold competes
  split at hp
  · next r hr => simp only [hr]; exact hp
  · simp at hp
  · next hr =>
      simp only [hr]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      exact ⟨⟨(hS w hp.1).2.1, hp.2⟩, Nat.le_refl _⟩

end

section
variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
  {rec : Nat → SpillState × SpillState}

/-- `u` is local to some window. -/
def LocalSomewhere (O F : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (rec : Nat → SpillState × SpillState) (L : Liveness) (u : Nat) : Prop :=
  ∃ i pre J rest Fpre seg Fpost s s', Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' ∧
    LocalCompetitors.Local F L u i Fpre seg Fpost

/-- **`Degenerate` from the window facts.** The hypotheses are: the members are bounded and the
graph has no loops; each member's class has at least `9` registers; (I4, I5) a member is fresh
or local; (D1) a local member has fewer competitors than registers; (W1, W2, W4, W5) the window
facts; and (D2) a fresh member live at the end of its creation segment meets only `AX`, `CX` and
`DX` among the registers it counts. -/
theorem degenerate_of_windows (context : AllocationContext) (cfg : Config.CompilerConfig)
    {L : Liveness} (hr : analyzeLiveness F = .ok L)
    (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O) (hcfg : SameCFG F.blocks O.blocks)
    (hO : OrigVars O) (hE : ∀ i, i < O.blocks.size → EqsLt O.variables.size (rec i).1)
    (hcov : Covers O F spilled maxAge rec) (hdis : Disjoint O F spilled maxAge rec)
    (hmach : ∀ m, machineIndex m < O.variables.size)
    (N : Nat) (hbound : ∀ u : Nat, Members F (buildInterference cfg F L) u → u < N)
    (hirr : ∀ u : Nat, u ∉ (buildInterference cfg F L).adjacency[u]?.getD {})
    (hK : ∀ u : Nat, Members F (buildInterference cfg F L) u →
      9 ≤ (selectPool context (nodeClass F (buildInterference cfg F L) u)).length)
    (hclass : ∀ u : Nat, Members F (buildInterference cfg F L) u →
      O.variables.size ≤ u ∨ LocalSomewhere O F spilled maxAge rec L u)
    (hD1 : ∀ u : Nat, Members F (buildInterference cfg F L) u → LocalSomewhere O F spilled maxAge rec L u →
      ∃ W : List Nat, W.Nodup ∧
        W.length < (selectPool context (nodeClass F (buildInterference cfg F L) u)).length ∧
        ∀ rank w, Adj (buildInterference cfg F L) u w →
          competes context F (buildInterference cfg F L) rank
            (nodeClass F (buildInterference cfg F L) u) u w = true → w ∈ W)
    (hW5 : ∀ u : Nat, Members F (buildInterference cfg F L) u → O.variables.size ≤ u →
      ∃ i pre J rest Fpre seg Fpost s s', Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' ∧
        In s s' u)
    (hW4 : ∀ (i : Nat) pre J rest Fpre seg Fpost s s' (u : Nat),
      Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' → In s s' u →
      O.variables.size ≤ u → u ∉ Fpost.foldr (liveBefore F) (L.after[i]?.getD {}) →
      LocalCompetitors.Local F L u i Fpre seg Fpost)
    (hD2 : ∀ u : Nat, Members F (buildInterference cfg F L) u → O.variables.size ≤ u →
      ∀ (i : Nat) pre J rest Fpre seg Fpost s s',
      Win O F spilled maxAge rec i pre J rest Fpre seg Fpost s s' → In s s' u →
      u ∈ Fpost.foldr (liveBefore F) (L.after[i]?.getD {}) →
      ∀ w ∈ (buildInterference cfg F L).adjacency[u]?.getD {}, ∀ r,
        (variableInfo F w).fixed = some (.R r) →
        machineClass r = nodeClass F (buildInterference cfg F L) u →
        context.reserved.any (regEqual r) = false → w ∈ [mreg.AX, .CX, .DX].map machineIndex) :
    Degenerate context F (buildInterference cfg F L) := by
  refine degenerate_of_peel N hbound fun S hne hS => ?_
  by_cases hloc : ∃ w ∈ S, LocalSomewhere O F spilled maxAge rec L w
  · obtain ⟨w, hwS, hl⟩ := hloc
    obtain ⟨W, -, hlen, hW⟩ := hD1 w (hS w hwS) hl
    exact ⟨w, hwS, Nat.lt_of_le_of_lt (peel_le_of_competitors S w hS W fun x hx hc =>
      hW _ x hx hc) hlen⟩
  · have hnl : ∀ w ∈ S, ¬ LocalSomewhere O F spilled maxAge rec L w := fun w hw h =>
      hloc ⟨w, hw, h⟩
    have hfresh : ∀ w ∈ S, O.variables.size ≤ w := fun w hw =>
      (hclass w (hS w hw)).resolve_right (hnl w hw)
    obtain ⟨u, huS, hmax⟩ := exists_max S hne
    obtain ⟨i0, pre0, J0, rest0, Fpre0, seg0, Fpost0, s0, s0', hw0, hu⟩ :=
      hW5 u (hS u huS) (hfresh u huS)
    have hcross : ∀ w ∈ S, In s0 s0' w →
        w ∈ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}) := fun w hw hIn =>
      Classical.byContradiction fun h =>
      hnl w hw ⟨_, _, _, _, _, _, _, _, _, hw0, hW4 _ _ _ _ _ _ _ _ _ w hw0 hIn (hfresh w hw) h⟩
    have h8 := crossing_peel (context := context) cfg hr hrec hpred hcfg hO hE hcov hdis hmach hw0
      S u huS hmax hfresh hu hcross (hirr u) _ (by simp)
      (hD2 u (hS u huS) (hfresh u huS) _ _ _ _ _ _ _ _ _ hw0 hu (hcross u huS hu))
    exact ⟨u, huS, by have := hK u (hS u huS); omega⟩

end

/-- **`Degenerate` on a spill frame.** `degenerate_of_windows` with the window facts (W1, W2, W4,
W5) discharged by `SpillChains`; W4 leaves `LiveReaders O F L`. -/
theorem degenerate_of_frame (context : AllocationContext) (cfg : Config.CompilerConfig)
    {O F : XFunction} {spilled : IndexSet} {maxAge : Nat} (fr : SpillChains.Frame O F spilled maxAge)
    {L : Liveness} (hr : analyzeLiveness F = .ok L)
    (hpred : PredWF O) (hcfg : SameCFG F.blocks O.blocks) (hO : OrigVars O)
    (hmach : ∀ m, machineIndex m < O.variables.size)
    (hLR : SpillChains.LiveReaders O F L)
    (N : Nat) (hbound : ∀ u : Nat, Members F (buildInterference cfg F L) u → u < N)
    (hirr : ∀ u : Nat, u ∉ (buildInterference cfg F L).adjacency[u]?.getD {})
    (hK : ∀ u : Nat, Members F (buildInterference cfg F L) u →
      9 ≤ (selectPool context (nodeClass F (buildInterference cfg F L) u)).length)
    (hclass : ∀ u : Nat, Members F (buildInterference cfg F L) u →
      O.variables.size ≤ u ∨ LocalSomewhere O F spilled maxAge fr.runs L u)
    (hD1 : ∀ u : Nat, Members F (buildInterference cfg F L) u →
      LocalSomewhere O F spilled maxAge fr.runs L u →
      ∃ W : List Nat, W.Nodup ∧
        W.length < (selectPool context (nodeClass F (buildInterference cfg F L) u)).length ∧
        ∀ rank w, Adj (buildInterference cfg F L) u w →
          competes context F (buildInterference cfg F L) rank
            (nodeClass F (buildInterference cfg F L) u) u w = true → w ∈ W)
    (hD2 : ∀ u : Nat, Members F (buildInterference cfg F L) u → O.variables.size ≤ u →
      ∀ (i : Nat) pre J rest Fpre seg Fpost s s',
      Win O F spilled maxAge fr.runs i pre J rest Fpre seg Fpost s s' → In s s' u →
      u ∈ Fpost.foldr (liveBefore F) (L.after[i]?.getD {}) →
      ∀ w ∈ (buildInterference cfg F L).adjacency[u]?.getD {}, ∀ r,
        (variableInfo F w).fixed = some (.R r) →
        machineClass r = nodeClass F (buildInterference cfg F L) u →
        context.reserved.any (regEqual r) = false → w ∈ [mreg.AX, .CX, .DX].map machineIndex) :
    Degenerate context F (buildInterference cfg F L) := by
  have hpost : PostFixpoint F L :=
    analyzeLiveness_post F (predWF_of_sameCFG hcfg hpred) L hr
  exact degenerate_of_windows context cfg hr fr.rec_ok hpred hcfg hO
    (fun i hi => (fr.eqsLt hO hi).1) fr.covers fr.disjoint hmach N hbound hirr hK hclass hD1
    (fun u hm hV => fr.window_created hO cfg L hm hV)
    (fun _ _ _ _ _ _ _ _ _ _ hw hin hV hdead =>
      fr.window_local hO hpred hcfg hr hpost hLR hmach hw hin hV hdead) hD2

/-- **(I4, I5) A member is fresh or local.** An unspillable node of a spill round is fresh or a
parallel-move scratch of `O`, and a scratch is local to its window. -/
theorem class_of {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness) {spilled : IndexSet}
    {round n : Nat} {F : XFunction}
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    {maxAge : Nat} (fr : SpillChains.Frame (eliminateDeadCode initial L0).1 F spilled maxAge)
    {L : Liveness} (hL : analyzeLiveness F = .ok L)
    (hpred : PredWF (eliminateDeadCode initial L0).1) :
    ∀ u : Nat, Members F (buildInterference cfg F L) u →
      (eliminateDeadCode initial L0).1.variables.size ≤ u ∨
        LocalSomewhere (eliminateDeadCode initial L0).1 F spilled maxAge fr.runs L u := by
  intro u hm
  rcases MemberOrigin.unsp_origin htypes hinit L0 hround L u hm.2.1 with h | h
  · exact .inl h
  · obtain ⟨j, b0, pre, ss, ds, it, ft, post, hb0, hsplit, hu⟩ := h
    have hj : j < (eliminateDeadCode initial L0).1.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
    obtain ⟨b0', b, hb0', hb, hc, hrun, -⟩ := fr.ran j hj
    rw [hb0] at hb0'; cases hb0'
    rw [← SpillStep.blockTouches_eq hb0, hsplit] at hrun
    obtain ⟨s1, hpre1, -⟩ := SpillWindows.run_forM_append pre _ hrun
    obtain ⟨Fpre, seg, Fpost, s', hw⟩ := fr.window_of hb0 hsplit hpre1
    exact .inr ⟨j, pre, _, post, Fpre, seg, Fpost, s1, s', hw,
      MemberOrigin.scratch_local hinit L0 hpred hround hL fr.rec_ok hw.exp hw.run hu⟩

end CompCert4Lean.Allocator.Complete.DegenerateGlue
