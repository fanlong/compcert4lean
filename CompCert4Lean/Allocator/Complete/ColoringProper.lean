import CompCert4Lean.Allocator.Complete.ColoringSound
import CompCert4Lean.Allocator.Complete.ProvenanceProof

/-!
# Coloring soundness proved (completeness plan §5.4)

`findColoring_proper`: a successful `findColoring` returns a coloring that is `Proper` for the
interference graph it builds (interfering variables get `Loc.diff`-disjoint locations, including
typed stack-slot overlap) and `FixedColored` (machine registers stay in place). Together with
`ColoringSound.conflicts_disjoint`, `killed_disjoint` and `entry_disjoint`, this discharges the
coloring premises of §5.4. The remaining premises are facts about the XTL function's fixed
variables: `FixedSeparated` (distinct register-fixed variables), `MachineFixed` (machine register
`m`'s variable is fixed to `m`) and `SlotEdgesSeparated` (interfering stack-fixed variables have
disjoint slots). `premiseProblems` checks them executably.

* `buildInterference_good` (in `InterferenceSound`): every edge starts at a present node, and
  in-bounds edges are symmetric.
* `EdgeInv`: during the worklist phase, every original edge joins two distinct representatives
  that are adjacent in the current graph. Merging `right` into `left` keeps this, because
  `combineGraph` moves `right`'s edges to `left` and `coalesceMove` never merges adjacent nodes
  (`combineGraph_spec`, `edgeInv_combine`).
* `assignColors_proper`: each stacked node gets a location disjoint from its colored neighbors'
  representatives (`lowestSlot_disjoint` for fresh slots), and precolored nodes are never stacked
  (`ColoringInvariants.Free`).
-/

namespace CompCert4Lean.Allocator.Complete.ColoringProper
open LivenessSound InterferenceSound ColoringSound
open Common.AST Backend.Locations X86.Machregs Foundation.Numbers.Rocq.Coq

/-! ## Stack slots chosen by `lowestSlot` -/

def SlotSep (c w : Nat) (p : Nat × Nat) : Prop := c + w ≤ p.1 ∨ p.1 + p.2 ≤ c

theorem roundUp_ge (x a : Nat) (ha : 1 ≤ a) : x ≤ (x + a - 1) / a * a := by
  have h := Nat.lt_div_mul_add (a := x + a - 1) (b := a) (by omega)
  omega

theorem lowest_loop (type : typ) (ha : 1 ≤ slotAlignment type) :
    ∀ (L : List (Nat × Nat)) (c : Nat) (D : List (Nat × Nat)),
      L.Pairwise (fun p q => p.1 ≤ q.1) → (∀ p ∈ D, p.1 + p.2 ≤ c) →
      let r := (forIn (m := Id) L ((none : Option loc), c) fun x s =>
        if s.snd + slotWords type ≤ x.fst then
          pure (ForInStep.done (some (loc.S .Local (ZArith.BinInt.Z.of_nat s.snd) type), s.snd))
        else
          pure (ForInStep.yield (none, max s.snd
            ((x.fst + x.snd + slotAlignment type - 1) / slotAlignment type * slotAlignment type)))).run
      ∃ cur, (match r.fst with
          | some l => l
          | none => loc.S .Local (ZArith.BinInt.Z.of_nat r.snd) type) =
          loc.S .Local (ZArith.BinInt.Z.of_nat cur) type ∧
        ∀ p ∈ D ++ L, SlotSep cur (slotWords type) p := by
  intro L
  induction L with
  | nil =>
      intro c D _ hD
      exact ⟨c, rfl, fun p hp => .inr (hD p (by simpa using hp))⟩
  | cons x L ih =>
      intro c D hs hD
      rw [List.pairwise_cons] at hs
      simp only [List.forIn_cons]
      by_cases hc : c + slotWords type ≤ x.fst
      · simp only [hc, ite_true]
        refine ⟨c, rfl, fun p hp => ?_⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact .inr (hD p hp)
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact .inl hc
          · exact .inl (Nat.le_trans hc (hs.1 p hp))
      · simp only [hc, ite_false]
        have := ih (max c ((x.fst + x.snd + slotAlignment type - 1) / slotAlignment type *
            slotAlignment type)) (x :: D) hs.2 (by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · have := roundUp_ge (p.fst + p.snd) _ ha; omega
          · have := hD p hp; omega)
        obtain ⟨cur, h1, h2⟩ := this
        refine ⟨cur, h1, fun p hp => h2 p ?_⟩
        simp only [List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with hp | rfl | hp
        · exact .inl (.inr hp)
        · exact .inl (.inl rfl)
        · exact .inr hp

theorem typesize_eq (t : typ) : intOfZ (Backend.Locations.typesize t) = (slotWords t : Int) ∧ 1 ≤ slotWords t := by
  cases t <;> simp [Backend.Locations.typesize, slotWords, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]

theorem slotAlignment_pos (t : typ) : 1 ≤ slotAlignment t := by
  cases t <;> simp [Backend.Locations.typealign, slotAlignment, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]

theorem locDisjoint_iff {l r : loc} : locDisjoint l r = true ↔ Loc.diff l r := by
  unfold locDisjoint
  cases Loc.diff_dec l r <;> simp_all

theorem locDisjoint_comm (l r : loc) : locDisjoint l r = locDisjoint r l := by
  have : Loc.diff l r ↔ Loc.diff r l := by
    cases l <;> cases r <;> simp only [Loc.diff] <;>
      first | exact ⟨Ne.symm, Ne.symm⟩ | exact Iff.rfl | skip
    exact ⟨fun h => by rcases h with h | h | h; exact .inl (Ne.symm h); exact .inr (.inr h); exact .inr (.inl h),
      fun h => by rcases h with h | h | h; exact .inl (Ne.symm h); exact .inr (.inr h); exact .inr (.inl h)⟩
  cases h1 : locDisjoint l r <;> cases h2 : locDisjoint r l <;> try rfl
  · exact absurd (this.2 (locDisjoint_iff.1 h2)) (by rw [← locDisjoint_iff, h1]; simp)
  · exact absurd (this.1 (locDisjoint_iff.1 h1)) (by rw [← locDisjoint_iff, h2]; simp)

/-- `lowestSlot` picks a local slot disjoint from every conflict. -/
theorem lowestSlot_disjoint (conflicts : List loc) (type : typ) :
    ∀ c ∈ conflicts, locDisjoint (lowestSlot conflicts type) c = true := by
  intro c hc
  unfold lowestSlot
  simp only [Id.run_bind]
  generalize hF : List.filterMap _ conflicts = FL
  have hmemF : ∀ d t, loc.S .Local d t ∈ conflicts → ((intOfZ d).toNat, slotWords t) ∈ FL := by
    intro d t h; rw [← hF]; exact List.mem_filterMap.2 ⟨_, h, rfl⟩
  have hsorted : (FL.mergeSort (fun left right => decide (left.1 ≤ right.1))).Pairwise
      (fun p q => p.1 ≤ q.1) := by
    have := List.pairwise_mergeSort (le := fun (left right : Nat × Nat) => decide (left.1 ≤ right.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) FL
    exact this.imp (fun h => by simpa using h)
  obtain ⟨cur, hcur, hsep⟩ := lowest_loop type (slotAlignment_pos type) _ 0 [] hsorted (by simp)
  have key : ∀ R, R = loc.S .Local (ZArith.BinInt.Z.of_nat cur) type → locDisjoint R c = true := by
    intro R hR
    rw [hR, locDisjoint_iff]
    cases c with
    | R r => trivial
    | S sl d t =>
        cases sl with
        | Incoming | Outgoing => exact .inl (by simp)
        | Local =>
            have hmem := (List.mergeSort_perm FL (fun left right => decide (left.1 ≤ right.1))).mem_iff.2
              (hmemF d t hc)
            have h := hsep _ (by simpa using hmem)
            obtain ⟨e1, w1⟩ := typesize_eq type
            obtain ⟨e2, w2⟩ := typesize_eq t
            right
            simp only [SlotSep] at h
            rcases h with h | h
            · left
              show intOfZ (ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat cur) (Backend.Locations.typesize type)) ≤ intOfZ d
              simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt, e1, Int.ofNat_eq_natCast]
              omega
            · right
              show intOfZ (ZArith.BinInt.Z.add d (Backend.Locations.typesize t)) ≤ intOfZ (ZArith.BinInt.Z.of_nat cur)
              simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt, e2, Int.ofNat_eq_natCast]
              omega
  split
  · next heq => exact key _ (by rw [heq] at hcur; exact hcur)
  · next heq => exact key _ (by rw [heq] at hcur; exact hcur)


/-! ## Merging keeps the edges of the merged ranges -/

/-- `G'` keeps the size, the present nodes, and every edge not ending at `right`. -/
def KeepBut (right : Nat) (G G' : Interference) : Prop :=
  G'.adjacency.size = G.adjacency.size ∧ (∀ x ∈ G.present, x ∈ G'.present) ∧
    ∀ a b, b ≠ right → Adj G a b → Adj G' a b

theorem KeepBut.refl (right : Nat) (G : Interference) : KeepBut right G G :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h⟩

theorem KeepBut.trans {right : Nat} {G1 G2 G3 : Interference} (h1 : KeepBut right G1 G2)
    (h2 : KeepBut right G2 G3) : KeepBut right G1 G3 :=
  ⟨h2.1.trans h1.1, fun x h => h2.2.1 x (h1.2.1 x h), fun a b hb h => h2.2.2 a b hb (h1.2.2 a b hb h)⟩

theorem KeepBut.of_grows {right : Nat} {G G' : Interference} (h : Grows G G')
    (hp : ∀ x ∈ G.present, x ∈ G'.present) : KeepBut right G G' :=
  ⟨h.1, hp, fun a b _ hab => h.2 a b hab⟩

theorem preference_adjacency (l r : Nat) (G : Interference) :
    (graphPreference l r G).adjacency = G.adjacency ∧
      ∀ x ∈ G.present, x ∈ (graphPreference l r G).present := by
  obtain ⟨adj, pref, costs, present⟩ := G
  simp only [graphPreference, graphTouch]
  split <;> exact ⟨rfl, fun x hx => by simp [hx]⟩

/-- The first loop of `combineGraph`. -/
def combineStep (left right neighbor : Nat) (g : Interference) : Interference :=
  if (neighbor != left) = true then
    graphEdge left neighbor { g with adjacency := g.adjacency.modify neighbor fun x => x.erase right }
  else { g with adjacency := g.adjacency.modify neighbor fun x => x.erase right }

/-- The second loop of `combineGraph`. -/
def combinePrefStep (left right neighbor : Nat) (g : Interference) : Interference :=
  if (neighbor != left) = true then
    graphPreference left neighbor { g with preferences := g.preferences.modify neighbor fun x => x.erase right }
  else { g with preferences := g.preferences.modify neighbor fun x => x.erase right }

theorem combineStep_spec (left right nb : Nat) (g : Interference) (_hne : left ≠ right) :
    KeepBut right g (combineStep left right nb g) ∧
      (nb ≠ left → nb < g.adjacency.size → left < g.adjacency.size →
        Adj (combineStep left right nb g) left nb ∧ Adj (combineStep left right nb g) nb left) := by
  let g1 : Interference := { g with adjacency := g.adjacency.modify nb fun x => x.erase right }
  have h1 : KeepBut right g g1 := by
    refine ⟨Array.size_modify .., fun _ h => h, fun a b hb hab => ?_⟩
    unfold Adj at hab ⊢
    show b ∈ (g.adjacency.modify nb fun x => x.erase right)[a]?.getD {}
    rw [getD_modify]
    split
    · exact mem_erase'.2 ⟨hb, hab⟩
    · exact hab
  unfold combineStep
  split
  · next hnl =>
    have hnl' : nb ≠ left := by simpa using hnl
    have he : graphEdge left nb g1 = graphEdgeFromTouched left nb (graphTouch left g1) := rfl
    have hk2 : KeepBut right g1 (graphEdge left nb g1) := by
      rw [he]
      refine KeepBut.of_grows ((touch_grows left g1).trans (edge_grows left nb _)) ?_
      intro x hx
      rw [edge_present, mem_insert']
      exact .inr (mem_insert'.2 (.inr hx))
    refine ⟨h1.trans hk2, fun _ hnb hl => ?_⟩
    rw [he]
    have hs : (graphTouch left g1).adjacency.size = g.adjacency.size := h1.1
    obtain ⟨_, a1, a2⟩ := edge_adjacency left nb (graphTouch left g1) (hs ▸ hl) (hs ▸ hnb) (Ne.symm hnl')
    exact ⟨a1, a2⟩
  · next hnl =>
    exact ⟨h1, fun h => absurd (by simpa using hnl) h⟩

theorem combineFold_spec (left right : Nat) (hne : left ≠ right) :
    ∀ (l : List Nat) (g : Interference),
      KeepBut right g (l.foldl (fun g nb => combineStep left right nb g) g) ∧
      ∀ nb ∈ l, nb ≠ left → nb ≠ right → nb < g.adjacency.size → left < g.adjacency.size →
        Adj (l.foldl (fun g nb => combineStep left right nb g) g) left nb ∧
        Adj (l.foldl (fun g nb => combineStep left right nb g) g) nb left := by
  intro l
  induction l with
  | nil => intro g; exact ⟨KeepBut.refl _ _, fun _ h => by cases h⟩
  | cons a l ih =>
      intro g
      obtain ⟨hk, ha⟩ := combineStep_spec left right a g hne
      obtain ⟨hk', hl⟩ := ih (combineStep left right a g)
      refine ⟨hk.trans hk', fun nb hnb h1 h2 h3 h4 => ?_⟩
      rcases List.mem_cons.1 hnb with rfl | hnb
      · obtain ⟨b1, b2⟩ := ha h1 h3 h4
        exact ⟨hk'.2.2 _ _ h2 b1, hk'.2.2 _ _ hne b2⟩
      · exact hl nb hnb h1 h2 (hk.1 ▸ h3) (hk.1 ▸ h4)

theorem combinePrefFold (left right : Nat) :
    ∀ (l : List Nat) (g : Interference),
      (l.foldl (fun g nb => combinePrefStep left right nb g) g).adjacency = g.adjacency ∧
      ∀ x ∈ g.present, x ∈ (l.foldl (fun g nb => combinePrefStep left right nb g) g).present := by
  intro l
  induction l with
  | nil => intro g; exact ⟨rfl, fun _ h => h⟩
  | cons a l ih =>
      intro g
      obtain ⟨h1, h2⟩ := ih (combinePrefStep left right a g)
      have hs : (combinePrefStep left right a g).adjacency = g.adjacency ∧
          ∀ x ∈ g.present, x ∈ (combinePrefStep left right a g).present := by
        unfold combinePrefStep
        split
        · obtain ⟨e, p⟩ := preference_adjacency left a
            { g with preferences := g.preferences.modify a fun x => x.erase right }
          exact ⟨e, fun x hx => p x hx⟩
        · exact ⟨rfl, fun _ h => h⟩
      exact ⟨h1.trans hs.1, fun x hx => h2 x (hs.2 x hx)⟩

theorem combineGraph_spec (left right : Nat) (G : Interference) (hne : left ≠ right) :
    KeepBut right G (combineGraph left right G) ∧
      ∀ nb, Adj G right nb → nb ≠ left → nb ≠ right → nb < G.adjacency.size → left < G.adjacency.size →
        Adj (combineGraph left right G) left nb ∧ Adj (combineGraph left right G) nb left := by
  have hc : combineGraph left right G =
      let g1 := (G.adjacency[right]?.getD {}).toList.foldl (fun g nb => combineStep left right nb g) G
      let g2 := (g1.preferences[right]?.getD {}).toList.foldl (fun g nb => combinePrefStep left right nb g) g1
      { g2 with costs := g2.costs.set! left {
        amount := (g2.costs[left]?.getD {}).amount + (g2.costs[right]?.getD {}).amount
        accesses := (g2.costs[left]?.getD {}).accesses + (g2.costs[right]?.getD {}).accesses
        unspillable := (g2.costs[left]?.getD {}).unspillable || (g2.costs[right]?.getD {}).unspillable
        stackOnly := (g2.costs[left]?.getD {}).stackOnly || (g2.costs[right]?.getD {}).stackOnly } } := by
    unfold combineGraph
    simp only [Id.run_bind]
    rw [forIn_eq_foldl_of _ _ _ (combinePrefStep left right) (fun i s => by
      unfold combinePrefStep; split <;> rfl)]
    rw [forIn_eq_foldl_of _ _ _ (combineStep left right) (fun i s => by
      unfold combineStep; split <;> rfl)]
    rfl
  rw [hc]
  dsimp only
  generalize hg1 : (G.adjacency[right]?.getD {}).toList.foldl (fun g nb => combineStep left right nb g) G = g1
  obtain ⟨hk, hadj⟩ := combineFold_spec left right hne (G.adjacency[right]?.getD {}).toList G
  rw [hg1] at hk hadj
  obtain ⟨e2, p2⟩ := combinePrefFold left right (g1.preferences[right]?.getD {}).toList g1
  generalize (g1.preferences[right]?.getD {}).toList.foldl (fun g nb => combinePrefStep left right nb g) g1 = g2 at e2 p2
  have hk2 : ∀ c, KeepBut right g1 { g2 with costs := c } := fun c =>
    ⟨by simp [e2], p2, fun a b _ h => by unfold Adj at h ⊢; simp only [e2]; exact h⟩
  refine ⟨hk.trans (hk2 _), fun nb hnb h1 h2 h3 h4 => ?_⟩
  obtain ⟨b1, b2⟩ := hadj nb (Std.TreeSet.mem_toList.2 hnb) h1 h2 h3 h4
  exact ⟨(hk2 _).2.2 _ _ h2 b1, (hk2 _).2.2 _ _ hne b2⟩


theorem forIn_except_ok_inv_mem {α σ ε : Type} (P : σ → Prop) (g : α → σ → Except ε (ForInStep σ))
    (hdone : ∀ x s s', g x s ≠ .ok (.done s')) :
    ∀ (l : List α), (∀ x ∈ l, ∀ s s', P s → g x s = .ok (.yield s') → P s') →
      ∀ (s s' : σ), P s → forIn l s g = .ok s' → P s'
  | [], _, s, s', hP, h => by simp at h; cases h; exact hP
  | x :: rest, hstep, s, s', hP, h => by
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e => rw [hg] at h; cases h
      | ok step =>
          rw [hg] at h
          cases step with
          | done s'' => exact (hdone x s s'' hg).elim
          | yield s'' =>
              exact forIn_except_ok_inv_mem P g hdone rest (fun y hy => hstep y (by simp [hy])) s'' s'
                (hstep x (by simp) s s'' hP hg) h

/-! ## Edges between representatives during the worklist phase -/

open ColoringInvariants Provenance

/-- Every edge of the original graph `G0` joins two distinct representatives that are adjacent in
the current graph, and the current graph keeps `G0`'s present nodes and size. -/
structure EdgeInv (f : XFunction) (G0 : Interference) (s : ColoringState) : Prop where
  size : s.graph.adjacency.size = f.variables.size
  present : ∀ x ∈ G0.present, x ∈ s.graph.present
  edge : ∀ x y, Adj G0 x y → x ≠ y → x < f.variables.size → y < f.variables.size →
    rangeRoot s.parents x ≠ rangeRoot s.parents y ∧
      Adj s.graph (rangeRoot s.parents x) (rangeRoot s.parents y)

theorem EdgeInv.frame {f : XFunction} {G0 : Interference} {s s' : ColoringState}
    (h : EdgeInv f G0 s) (hf : Frame s s') : EdgeInv f G0 s' := by
  obtain ⟨h1, h2, _, _⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact h.size
  · rw [h1]; exact h.present
  · rw [h1, h2]; exact h.edge

theorem edgeInv_combine {f : XFunction} {G0 : Interference} {s : ColoringState}
    (context : AllocationContext) (move : Nat)
    (hsym : ∀ x y, Adj G0 x y → x ≠ y → x < f.variables.size → y < f.variables.size → Adj G0 y x)
    (h : EdgeInv f G0 s) {count : Nat} (hF : ColoringInvariants.Forest f.variables.size s.parents count)
    {left right : Nat} (hl : ¬ Nonroot s.parents left) (hr : ¬ Nonroot s.parents right)
    (hne : left ≠ right) (hln : left < f.variables.size) (hadj : ¬ Adj s.graph left right) :
    EdgeInv f G0 (combineNodes context f left right { s with workMoves := s.workMoves.erase move }) := by
  obtain ⟨e1, e2, _, _⟩ := combineNodes_fields context f left right
    { s with workMoves := s.workMoves.erase move }
  dsimp only at e1 e2
  obtain ⟨hk, hcg⟩ := combineGraph_spec left right s.graph hne
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, hk.1]; exact h.size
  · rw [e1]; exact fun x hx => hk.2.1 x (h.present x hx)
  · intro x y hxy hxne hx hy
    rw [e1, e2, hF.rangeRoot_set hl hr hne hln, hF.rangeRoot_set hl hr hne hln, hF.size]
    obtain ⟨d1, a1⟩ := h.edge x y hxy hxne hx hy
    obtain ⟨_, a2⟩ := h.edge y x (hsym x y hxy hxne hx hy) (Ne.symm hxne) hy hx
    have hrx := rangeRoot_lt hF.bound hx
    have hry := rangeRoot_lt hF.bound hy
    have hsz := h.size
    generalize rangeRoot s.parents x = rx at d1 a1 a2 hrx
    generalize rangeRoot s.parents y = ry at d1 a1 a2 hry
    by_cases hxr : rx = right
    · have hyr : ry ≠ right := fun e => d1 (hxr.trans e.symm)
      have hyl : ry ≠ left := by rintro rfl; exact hadj (hxr ▸ a2)
      rw [ite_eq_left ⟨hxr, by omega⟩, ite_eq_right (fun e => hyr e.1)]
      exact ⟨Ne.symm hyl, (hcg ry (hxr ▸ a1) hyl hyr (by omega) (by omega)).1⟩
    · by_cases hyr : ry = right
      · have hxl : rx ≠ left := by rintro rfl; exact hadj (hyr ▸ a1)
        rw [ite_eq_right (fun e => hxr e.1), ite_eq_left ⟨hyr, by omega⟩]
        exact ⟨hxl, (hcg rx (hyr ▸ a2) hxl hxr (by omega) (by omega)).2⟩
      · rw [ite_eq_right (fun e => hxr e.1), ite_eq_right (fun e => hyr e.1)]
        exact ⟨d1, hk.2.2 _ _ hyr a1⟩

theorem coalesceMove_edgeInv {f : XFunction} {G0 : Interference} {s : ColoringState}
    (context : AllocationContext) (move : Nat)
    (hsym : ∀ x y, Adj G0 x y → x ≠ y → x < f.variables.size → y < f.variables.size → Adj G0 y x)
    (hw : WInv f G0 s) (h : EdgeInv f G0 s) : EdgeInv f G0 (coalesceMove context f move s) := by
  rcases coalesceMove_merge context f move s with hf | ⟨a, b, left, right, hm, hcase, hne, _, hadj, he⟩
  · exact h.frame hf
  · rw [he]
    have hF := hw.forest
    have ha := (hw.moves move a b hm).1
    have hroots : ¬ Nonroot s.parents left ∧ ¬ Nonroot s.parents right ∧ left < f.variables.size := by
      rcases hcase with ⟨rfl, rfl, hpre⟩ | ⟨rfl, rfl, _⟩
      · exact ⟨hF.root _, hF.root _, precolored_lt hpre⟩
      · exact ⟨hF.root _, hF.root _, rangeRoot_lt hF.bound ha⟩
    refine edgeInv_combine context move hsym h hF hroots.1 hroots.2.1 hne hroots.2.2 ?_
    intro hlr
    have : (s.graph.adjacency[left]?.getD {}).contains right = true := contains_iff.2 hlr
    rw [hadj] at this; cases this

/-- The worklist phase keeps `WInv` and `EdgeInv`. -/
theorem colorWorklists_edgeInv (context : AllocationContext) (f : XFunction) (G0 : Interference)
    (hsize : G0.costs.size = f.variables.size)
    (hsym : ∀ x y, Adj G0 x y → x ≠ y → x < f.variables.size → y < f.variables.size → Adj G0 y x) :
    ∀ (s : ColoringState) (hinv : WorkInv s), WInv f G0 s ∧ EdgeInv f G0 s →
      WInv f G0 (colorWorklists context f s hinv) ∧ EdgeInv f G0 (colorWorklists context f s hinv) := by
  apply colorWorklists_preserves
  · intro index s h
    exact ⟨h.1.frame (removeNode_frame _ _ _ _), h.2.frame (removeNode_frame _ _ _ _)⟩
  · intro move s h
    exact ⟨coalesceMove_inv context h.1 hsize move, coalesceMove_edgeInv context move hsym h.1 h.2⟩
  · intro index s h
    exact ⟨h.1.frame (freezeMoves_frame _ _ _ _), h.2.frame (freezeMoves_frame _ _ _ _)⟩

/-! ## The select phase -/

/-- Register-fixed variables are disjoint from every other fixed variable (distinct fixed
registers). -/
def FixedSeparated (f : XFunction) : Prop :=
  ∀ i j m l, i ≠ j → (variableInfo f i).fixed = some (.R m) → (variableInfo f j).fixed = some l →
    locDisjoint (.R m) l = true

/-- Interfering stack-fixed variables have disjoint slots. -/
def SlotEdgesSeparated (G : Interference) (f : XFunction) : Prop :=
  ∀ x y, Adj G x y → x ≠ y → registerNode f x = false → registerNode f y = false →
    ∀ a b, (variableInfo f x).fixed = some a → (variableInfo f y).fixed = some b →
      locDisjoint a b = true

/-- Every fixed variable, register- or slot-fixed, is colored to its fixed location. -/
def FixedKept (f : XFunction) (c : Coloring) : Prop :=
  ∀ x l, x < c.locations.size → (variableInfo f x).fixed = some l → locOf c x = l

/-- Each machine register's variable is fixed to that register. -/
def MachineFixed (f : XFunction) : Prop :=
  ∀ m, machineIndex m < f.variables.size → (variableInfo f (machineIndex m)).fixed = some (.R m)

theorem avail_find {conflicts : List loc} {pool : List mreg} {r : mreg}
    (h : pool.find? (fun register => conflicts.all (locDisjoint (.R register))) = some r) :
    ∀ cc ∈ conflicts, locDisjoint (.R r) cc = true := by
  have := List.find?_some h
  simpa [List.all_eq_true] using this

theorem avail_getD {conflicts : List loc} {o : Option loc} {d : loc}
    (ho : ∀ l, o = some l → ∀ cc ∈ conflicts, locDisjoint l cc = true)
    (hd : ∀ cc ∈ conflicts, locDisjoint d cc = true) :
    ∀ cc ∈ conflicts, locDisjoint (o.getD d) cc = true := by
  cases o with
  | none => exact hd
  | some l => exact ho l rfl

theorem avail_findSome {α : Type} {conflicts : List loc} {l : List α} {g : α → Option loc}
    (hg : ∀ a x, g a = some x → ∀ cc ∈ conflicts, locDisjoint x cc = true) :
    ∀ x, l.findSome? g = some x → ∀ cc ∈ conflicts, locDisjoint x cc = true := by
  intro x hx
  obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hx
  exact hg a x ha

theorem push_loop {Q : Nat → loc → Prop}
    (g : Nat → Array loc → Except String (ForInStep (Array loc)))
    (hg : ∀ i locs step, g i locs = .ok step → ∃ l, step = .yield (locs.push l) ∧ Q i l) :
    ∀ (n a : Nat) (locs result : Array loc), locs.size = a →
      (∀ j l, locs[j]? = some l → Q j l) →
      forIn (List.range' a n) locs g = .ok result →
      result.size = a + n ∧ ∀ j l, result[j]? = some l → Q j l
  | 0, a, locs, result, hsize, hlocs, h => by
      simp [List.range'] at h; cases h; exact ⟨hsize, hlocs⟩
  | n + 1, a, locs, result, hsize, hlocs, h => by
      rw [List.range'_succ, List.forIn_cons] at h
      cases hgi : g a locs with
      | error e => rw [hgi] at h; cases h
      | ok step =>
          rw [hgi] at h
          obtain ⟨l, hstep, hfin⟩ := hg a locs step hgi
          subst hstep
          have := push_loop g hg n (a + 1) (locs.push l) result (by simp [hsize]) ?_ h
          · exact ⟨by omega, this.2⟩
          intro j l' hj
          rw [Array.getElem?_push] at hj
          split at hj
          · next hja => cases hj; rw [hja, hsize]; exact hfin
          · exact hlocs j l' hj

theorem registerNode_false {f : XFunction} {x : Nat} (h : registerNode f x = false) :
    ∃ sl d t, (variableInfo f x).fixed = some (.S sl d t) := by
  unfold registerNode at h
  split at h
  · next sl d t hx => exact ⟨sl, d, t, hx⟩
  · cases h

/-- **The select phase.** From a final worklist state whose links form a forest, whose
representatives of `G0`'s edges are distinct and adjacent (`EdgeInv`), and whose precolored nodes
are never stacked (`Free`), a successful `assignColors` gives interfering variables disjoint
locations and keeps fixed registers in place. -/
theorem assignColors_proper (context : AllocationContext) (f : XFunction) (G0 : Interference)
    (s : ColoringState) (c : Coloring) (h : assignColors context f s = .ok c)
    (hgood : Good G0) (hG0 : G0.adjacency.size = f.variables.size)
    (hw : WInv f G0 s) (he : EdgeInv f G0 s) (hfree : Free f s)
    (hfixR : FixedSeparated f) (hslot : SlotEdgesSeparated G0 f) :
    c.locations.size = f.variables.size ∧ Proper G0 c ∧ (MachineFixed f → FixedColored c) ∧
      FixedKept f c := by
  have hF := hw.forest
  let n := f.variables.size
  have hsym : ∀ x y, Adj G0 x y → x ≠ y → x < n → y < n → Adj G0 y x :=
    fun x y hxy _ _ hy => hgood.2 x y hxy (by rw [hG0]; exact hy)
  have hroot_self : ∀ x, precolored f x = true → rangeRoot s.parents x = x :=
    fun x hx => hF.rangeRoot_eq (hfree.root x hx) (k := 0) rfl
  let root := rangeRoot s.parents
  let Disj : Array (Option loc) → Prop := fun colors =>
    ∀ x y, Adj G0 x y → x ≠ y → x < n → y < n → ∀ a b,
      colors[root x]? = some (some a) → colors[root y]? = some (some b) → locDisjoint a b = true
  let Inv : Array (Option loc) → Prop := fun colors =>
    colors.size = n ∧ (∀ x < n, precolored f x = true → colors[x]? = some (variableInfo f x).fixed) ∧
      Disj colors
  let conf : Array (Option loc) → Nat → List loc := fun colors x =>
    (s.graph.adjacency[x]?.getD {}).toList.filterMap fun nb => colors[rangeRoot s.parents nb]?.join
  -- Choosing an available location for a stacked node keeps the invariant.
  have hset : ∀ colors x L, x ∈ s.stack → Inv colors → (∀ cc ∈ conf colors x, locDisjoint L cc = true) →
      Inv (colors.setIfInBounds x (some L)) := by
    intro colors x L hx hI hL
    have hxp := hfree.stack x hx
    refine ⟨by simp [hI.1], fun z hz hzp => ?_, ?_⟩
    · rw [Array.getElem?_setIfInBounds]
      have : x ≠ z := by rintro rfl; rw [hxp] at hzp; cases hzp
      rw [ite_eq_right this]
      exact hI.2.1 z hz hzp
    · intro u v huv hne hu hv a b ha hb
      obtain ⟨d1, a1⟩ := he.edge u v huv hne hu hv
      obtain ⟨_, a2⟩ := he.edge v u (hsym u v huv hne hu hv) (Ne.symm hne) hv hu
      have hmem : ∀ p q bq, Adj s.graph p (root q) → colors[root q]? = some (some bq) →
          bq ∈ conf colors p := by
        intro p q bq hpq hq
        refine List.mem_filterMap.2 ⟨root q, Std.TreeSet.mem_toList.2 hpq, ?_⟩
        show colors[rangeRoot s.parents (rangeRoot s.parents q)]?.join = some bq
        rw [hF.rangeRoot_idem]
        simp only [root] at hq
        simp [hq]
      rw [Array.getElem?_setIfInBounds] at ha hb
      by_cases cu : x = root u
      · rw [ite_eq_left cu] at ha
        split at ha
        · cases ha
          have cv : x ≠ root v := fun e => d1 (cu.symm.trans e)
          rw [ite_eq_right cv] at hb
          exact hL b (cu ▸ hmem (root u) v b a1 hb)
        · cases ha
      · rw [ite_eq_right cu] at ha
        by_cases cv : x = root v
        · rw [ite_eq_left cv] at hb
          split at hb
          · cases hb
            rw [locDisjoint_comm]
            exact hL a (cv ▸ hmem (root v) u a a2 ha)
          · cases hb
        · rw [ite_eq_right cv] at hb
          exact hI.2.2 u v huv hne hu hv a b ha hb
  -- The initial colors are the fixed locations.
  have hinit : Inv (f.variables.map Variable.fixed) := by
    have hfix : ∀ x a, (f.variables.map Variable.fixed)[x]? = some (some a) →
        (variableInfo f x).fixed = some a := by
      intro x a hx
      rw [Array.getElem?_map] at hx
      unfold variableInfo
      cases hv : f.variables[x]? with
      | none => rw [hv] at hx; cases hx
      | some var => rw [hv] at hx; simp at hx; simp [hx]
    refine ⟨by simp [n], fun x hx _ => ?_, ?_⟩
    · simp [Array.getElem?_map, variableInfo, Array.getElem?_eq_getElem hx]
    · intro u v huv hne hu hv a b ha hb
      have fa := hfix _ _ ha
      have fb := hfix _ _ hb
      obtain ⟨d1, _⟩ := he.edge u v huv hne hu hv
      cases a with
      | R m => exact hfixR _ _ m b d1 fa fb
      | S sa da ta =>
          cases b with
          | R m => rw [locDisjoint_comm]; exact hfixR _ _ m _ (Ne.symm d1) fb fa
          | S sb db tb =>
              -- Both representatives are stack-fixed, so neither range was merged.
              have hnr : ∀ w, (variableInfo f (root w)).fixed = some (.S sa da ta) ∨
                  (variableInfo f (root w)).fixed = some (.S sb db tb) →
                  registerNode f w = false ∧ root w = w := by
                intro w hw'
                have hrn : registerNode f (root w) = false := by
                  unfold registerNode; rcases hw' with e | e <;> rw [e]
                have hw2 : registerNode f w = false := by
                  cases hreg : registerNode f w
                  · rfl
                  · have := rangeRoot_closed (fun z => registerNode f z = true) s.parents hw.reg w hreg
                    exact absurd this (by simp [root] at hrn; simp [hrn])
                obtain ⟨_, _, _, hwf⟩ := registerNode_false hw2
                exact ⟨hw2, hroot_self w (by simp [precolored, hwf])⟩
              obtain ⟨ru, eu⟩ := hnr u (.inl fa)
              obtain ⟨rv, ev⟩ := hnr v (.inr fb)
              rw [eu] at fa
              rw [ev] at fb
              exact hslot u v huv hne ru rv _ _ fa fb
  unfold assignColors at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : Inv s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => Inv st.1) _ ?_ s.stack ?_ _ s1 hinit h1
    · intro x st st' hstep
      revert hstep
      dsimp only
      repeat' split
      all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · intro x hx st st' hst hstep
      obtain ⟨colors, starts⟩ := st
      revert hstep
      dsimp only
      repeat' split
      all_goals
        simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      all_goals
        intro hs'
        subst hs'
      all_goals first
        | exact hset colors x _ hx hst (avail_find (by assumption))
        | (refine hset colors x _ hx hst (avail_getD (avail_findSome ?_) (lowestSlot_disjoint _ _))
           intro a l hl
           split at hl
           · split at hl
             · next hc =>
               cases hl
               simp only [Bool.and_eq_true, List.all_eq_true] at hc
               exact hc.2
             · cases hl
           · cases hl)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  let Q : Nat → loc → Prop := fun j l => s1.1[root j]?.join = some l ∨
    (s1.1[root j]?.join = none ∧ s.graph.present.contains j = false)
  have hfin := push_loop (Q := Q) _ ?_ _ 0 #[] locs rfl (by simp) h3
  · simp only [Std.Legacy.Range.size, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.div_one] at hfin
    have hsize : locs.size = n := by simpa using hfin.1
    have hloc : ∀ x, x < n → x ∈ s.graph.present → ∃ l, locOf ⟨locs, s.coalesced⟩ x = l ∧
        s1.1[root x]? = some (some l) := by
      intro x hx hp
      obtain ⟨l, hl⟩ : ∃ l, locs[x]? = some l := ⟨locs[x], Array.getElem?_eq_getElem (by omega)⟩
      refine ⟨l, by simp [locOf, hl], ?_⟩
      rcases hfin.2 x l hl with hq | ⟨_, hq⟩
      · exact Option.join_eq_some_iff.1 hq
      · rw [contains_iff.2 hp] at hq; cases hq
    refine ⟨hsize, ?_, ?_, ?_⟩
    · intro x y hxy hne hx hy
      rw [hsize] at hx hy
      obtain ⟨lx, ex, cx⟩ := hloc x hx (he.present x (hgood.1 x y hxy))
      obtain ⟨ly, ey, cy⟩ := hloc y hy (he.present y (hgood.1 y x (hsym x y hxy hne hx hy)))
      rw [ex, ey]
      exact hinv.2.2 x y hxy hne hx hy lx ly cx cy
    · intro hmach m hm
      rw [hsize] at hm
      have hfx := hmach m hm
      have hpre : precolored f (machineIndex m) = true := by simp [precolored, hfx]
      have hc := hinv.2.1 _ hm hpre
      rw [hfx] at hc
      obtain ⟨l, hl⟩ : ∃ l, locs[machineIndex m]? = some l :=
        ⟨locs[machineIndex m], Array.getElem?_eq_getElem (by omega)⟩
      have hr : root (machineIndex m) = machineIndex m := hroot_self _ hpre
      simp only [locOf, hl, Option.getD_some]
      rcases hfin.2 _ l hl with hq | ⟨hq, _⟩
      · rw [hr, hc] at hq; simp at hq; exact hq.symm
      · rw [hr, hc] at hq; cases hq
    · intro x l hx hfx
      rw [hsize] at hx
      have hpre : precolored f x = true := by simp [precolored, hfx]
      have hc := hinv.2.1 _ hx hpre
      rw [hfx] at hc
      obtain ⟨l', hl⟩ : ∃ l', locs[x]? = some l' := ⟨locs[x], Array.getElem?_eq_getElem (by omega)⟩
      have hr : root x = x := hroot_self _ hpre
      simp only [locOf, hl, Option.getD_some]
      rcases hfin.2 _ l' hl with hq | ⟨hq, _⟩
      · rw [hr, hc] at hq; simp at hq; exact hq.symm
      · rw [hr, hc] at hq; cases hq
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
      first
      | exact ⟨_, rfl, .inl (by assumption)⟩
      | exact ⟨_, rfl, .inr ⟨by assumption, Bool.eq_false_iff.mpr (by assumption)⟩⟩

/-- **Coloring soundness.** A successful `findColoring` gives interfering variables of the
interference graph disjoint locations (`Proper`, in the validator's `Loc.diff` sense, including
typed stack-slot overlap), keeps every machine register's variable in that register and colors
every fixed variable to its fixed location (`FixedKept`). The
premises are facts about the XTL function's fixed variables. -/
theorem findColoring_proper (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : XFunction) (L : Liveness) (c : Coloring) (h : findColoring cfg context f L = .ok c)
    (hfixR : FixedSeparated f) (hslot : SlotEdgesSeparated (buildInterference cfg f L) f) :
    c.locations.size = f.variables.size ∧ Proper (buildInterference cfg f L) c ∧
      (MachineFixed f → FixedColored c) ∧ FixedKept f c := by
  unfold findColoring at h
  dsimp only at h
  obtain ⟨hgood, hsz⟩ := buildInterference_good cfg f L
  have hsym : ∀ x y, Adj (buildInterference cfg f L) x y → x ≠ y → x < f.variables.size →
      y < f.variables.size → Adj (buildInterference cfg f L) y x :=
    fun x y hxy _ _ hy => hgood.2 x y hxy (by rw [hsz]; exact hy)
  have hpref := buildInterference_prefs cfg f L
  have hw0 := initialColoring_inv context f (buildInterference cfg f L) hpref
  have he0 : EdgeInv f (buildInterference cfg f L)
      (initialColoring context f (buildInterference cfg f L)) := by
    obtain ⟨h1, h2, _, _⟩ := initialMoves_shape context f (buildInterference cfg f L) hpref
    obtain ⟨g1, g2, _, _⟩ := refreshNodes_frame context f
      (initialMoves context f (buildInterference cfg f L)).active
      { initialMoves context f (buildInterference cfg f L) with simplify := {}, freeze := {}, spill := {} }
    have eg : (initialColoring context f (buildInterference cfg f L)).graph =
        buildInterference cfg f L := g1.trans h1
    have ep : (initialColoring context f (buildInterference cfg f L)).parents =
        (List.range f.variables.size).toArray := g2.trans h2
    have hid : ∀ x, rangeRoot (initialColoring context f (buildInterference cfg f L)).parents x = x :=
      fun x => hw0.forest.rangeRoot_eq (by rw [ep, step_range]) (k := 0) rfl
    refine ⟨by rw [eg, hsz], fun x hx => by rw [eg]; exact hx, fun x y hxy hne _ _ => ?_⟩
    rw [hid, hid, eg]
    exact ⟨hne, hxy⟩
  have hfin := colorWorklists_edgeInv context f (buildInterference cfg f L)
    (buildInterference_costs_size cfg f L) hsym _
    (initialColoring_work context f (buildInterference cfg f L)) ⟨hw0, he0⟩
  have hfree := colorWorklists_free context f _
    (initialColoring_work context f (buildInterference cfg f L))
    (initialColoring_free context f (buildInterference cfg f L))
  exact assignColors_proper context f _ _ c h hgood hsz hfin.1 hfin.2 hfree hfixR hslot

/-- Executable check of `FixedSeparated`, `MachineFixed` and `SlotEdgesSeparated`. -/
def premiseProblems (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) : List String := Id.run do
  let G := buildInterference cfg f L
  let mut problems : List String := []
  let fixedVars := (List.range f.variables.size).filterMap fun i =>
    (variableInfo f i).fixed.map fun l => (i, l)
  for (i, li) in fixedVars do
    if let .R _ := li then
      for (j, lj) in fixedVars do
        if i != j && !locDisjoint li lj then
          problems := s!"coloring premise: fixed {i} and {j} overlap" :: problems
  for m in X86.Machregs.all_mregs do
    if machineIndex m < f.variables.size &&
        !((variableInfo f (machineIndex m)).fixed.any fun l => locEqual l (.R m)) then
      problems := s!"coloring premise: machine variable {machineIndex m} not fixed" :: problems
  for x in [:G.adjacency.size] do
    if registerNode f x then continue
    for y in (G.adjacency[x]?.getD {}).toList do
      if x != y && !registerNode f y then
        match (variableInfo f x).fixed, (variableInfo f y).fixed with
        | some a, some b =>
            if !locDisjoint a b then
              problems := s!"coloring premise: interfering slots {x} and {y} overlap" :: problems
        | _, _ => pure ()
  return problems.reverse

end CompCert4Lean.Allocator.Complete.ColoringProper
