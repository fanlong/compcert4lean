import CompCert4Lean.Allocator.InterferenceSound
import CompCert4Lean.Allocator.Coloring

/-!
# Coloring soundness (completeness plan §5.4)

* `rangeRoot_root`: `rangeRoot` returns a root whenever every index reaches a
  root within `parents.size` parent steps (`Forest`). Parent links may point to
  larger indices (`combineNodes` sets `parents.set! right left`), so `Forest`
  is stated as reachability rather than index order.
* `conflicts_disjoint`, `killed_disjoint`, `entry_disjoint`: under a proper
  coloring (`Proper`: interfering variables get `Loc.diff` locations, which
  includes typed stack-slot overlap) that keeps machine registers in place
  (`FixedColored`), §5.2's edges become the register-conflict conditions the
  validator checks. Each defined variable avoids everything live across it,
  and nothing live across an instruction, or at entry, sits in a register the
  validator kills there.

`ColoringProper.findColoring_proper` proves that `findColoring` yields a
`Proper`, `FixedColored` coloring. `coloringProblems` also checks both
executably, together with the three allocator-weaker cases of the §1.4 audit.
-/

namespace CompCert4Lean.Allocator.ColoringSound
open LivenessSound InterferenceSound
open Common.AST Backend.Locations X86.Machregs

/-! ## Union-find roots -/

/-- One parent step; out-of-range indices are their own parent. -/
def up (parents : Array Nat) (c : Nat) : Nat := parents[c]?.getD c

def IsRoot (parents : Array Nat) (r : Nat) : Prop := up parents r = r

def iterUp (parents : Array Nat) : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => iterUp parents k (up parents c)

/-- Every index reaches a root in at most `parents.size` steps. Parent links
may point to larger indices (`combineNodes` sets `parents.set! right left`),
so this is stated as reachability, not as index order. -/
def Forest (parents : Array Nat) : Prop :=
  ∀ i, ∃ k, k ≤ parents.size ∧ IsRoot parents (iterUp parents k i)

theorem search_root (parents : Array Nat) :
    ∀ fuel c k, k ≤ fuel → IsRoot parents (iterUp parents k c) →
      IsRoot parents (rangeRoot.search parents fuel c)
  | 0, c, k, hk, h => by
      have : k = 0 := by omega
      subst this; simpa [rangeRoot.search, iterUp] using h
  | fuel + 1, c, k, hk, h => by
      unfold rangeRoot.search
      dsimp only
      by_cases hc : (parents[c]?.getD c == c) = true
      · rw [if_pos hc]; exact beq_iff_eq.1 hc
      · rw [if_neg hc]
        cases k with
        | zero =>
            exfalso; apply hc; simp only [iterUp, IsRoot, up] at h; simp [h]
        | succ k => exact search_root parents fuel _ k (by omega) h

/-- `rangeRoot` returns a root of a forest. -/
theorem rangeRoot_root (parents : Array Nat) (hf : Forest parents) (i : Nat) :
    IsRoot parents (rangeRoot parents i) := by
  obtain ⟨k, hk, h⟩ := hf i
  exact search_root parents _ i k hk h

/-- A root is its own representative. -/
theorem rangeRoot_of_root (parents : Array Nat) (r : Nat) (h : IsRoot parents r) :
    rangeRoot parents r = r := by
  unfold rangeRoot
  cases parents.size with
  | zero => rfl
  | succ n =>
      unfold rangeRoot.search
      simp only [IsRoot, up] at h
      simp [h]

/-! ## Proper colorings -/

def locOf (c : Coloring) (x : Nat) : loc := c.locations[x]?.getD (.R .AX)

/-- Interfering variables get disjoint locations, in the validator's sense
(`Loc.diff`, which accounts for typed stack-slot overlap). -/
def Proper (G : Interference) (c : Coloring) : Prop :=
  ∀ x y, Adj G x y → x ≠ y → x < c.locations.size → y < c.locations.size →
    locDisjoint (locOf c x) (locOf c y) = true

/-- Machine-register variables keep their register. -/
def FixedColored (c : Coloring) : Prop :=
  ∀ m : mreg, machineIndex m < c.locations.size → locOf c (machineIndex m) = .R m

theorem diff_of_locDisjoint {l r : loc} (h : locDisjoint l r = true) : Loc.diff l r := by
  unfold locDisjoint at h
  cases hd : Loc.diff_dec l r with
  | left hl => exact hl
  | right _ => rw [hd] at h; cases h

/-- **Register conflicts.** Under a proper coloring of the built graph, at
every instruction each defined variable's location is disjoint from the
location of everything live across it, and so is each register the validator
kills there. -/
theorem conflicts_disjoint (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) (c : Coloring)
    (hp : Proper (buildInterference cfg f L) c)
    (hsize : c.locations.size = (buildInterference cfg f L).adjacency.size)
    (i : Nat) (b : XBlock) (hb : f.blocks[i]? = some b) (pre : List XInstruction) (ins : XInstruction)
    (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post) :
    ∀ p ∈ requiredEdges cfg ins (post.foldr (liveBefore f) (L.after[i]?.getD {})), ∀ y ∈ p.2,
      p.1 ≠ y → p.1 < c.locations.size → y < c.locations.size → Loc.diff (locOf c p.1) (locOf c y) := by
  intro p hp' y hy hne h1 h2
  have hc := (interference_sound cfg f L).1 i b hb pre ins post hsplit p hp' y hy hne
    (hsize ▸ h1) (hsize ▸ h2)
  exact diff_of_locDisjoint (hp _ _ hc.1 hne h1 h2)

/-- The kill case of `conflicts_disjoint`: nothing live across an instruction
sits in a register the validator kills there. -/
theorem killed_disjoint (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) (c : Coloring)
    (hp : Proper (buildInterference cfg f L) c) (hfix : FixedColored c)
    (hsize : c.locations.size = (buildInterference cfg f L).adjacency.size)
    (i : Nat) (b : XBlock) (hb : f.blocks[i]? = some b) (pre : List XInstruction) (ins : XInstruction)
    (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post)
    (m : mreg) (S : IndexSet)
    (hm : (machineIndex m, S) ∈ requiredEdges cfg ins (post.foldr (liveBefore f) (L.after[i]?.getD {})))
    (x : Nat) (hx : x ∈ S) (hne : machineIndex m ≠ x) (hm' : machineIndex m < c.locations.size)
    (hx' : x < c.locations.size) : Loc.diff (.R m) (locOf c x) := by
  have := conflicts_disjoint cfg f L c hp hsize i b hb pre ins post hsplit _ hm x hx hne hm' hx'
  rwa [hfix m hm'] at this

/-- Entry-live values avoid `destroyed_at_function_entry`. -/
theorem entry_disjoint (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) (c : Coloring)
    (hp : Proper (buildInterference cfg f L) c) (hfix : FixedColored c)
    (hsize : c.locations.size = (buildInterference cfg f L).adjacency.size)
    (m : mreg) (hm : m ∈ destroyed_at_function_entry) (x : Nat)
    (hx : x ∈ L.before[f.entry]?.getD {}) (hne : machineIndex m ≠ x)
    (hm' : machineIndex m < c.locations.size) (hx' : x < c.locations.size) :
    Loc.diff (.R m) (locOf c x) := by
  have hc := (interference_sound cfg f L).2 (machineIndex m, _) (List.mem_map.2 ⟨m, hm, rfl⟩) x hx hne
    (hsize ▸ hm') (hsize ▸ hx')
  have := diff_of_locDisjoint (hp _ _ hc.1 hne hm' hx')
  rwa [hfix m hm'] at this

/-! ## Executable checks -/

/-- Checks `Proper`, `FixedColored` and the size premise, plus the three
allocator-weaker cases of the §1.4 clobber audit: no non-fixed variable is
colored `R FP0`; no variable fixed to an Outgoing slot is live after a call;
and a parallel move with an Incoming source has no source in `AX`. -/
def coloringProblems (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) (c : Coloring) :
    List String := Id.run do
  let G := buildInterference cfg f L
  let mut problems : List String := []
  if c.locations.size != G.adjacency.size then
    problems := "coloring: location count differs from the interference graph" :: problems
  for m in X86.Machregs.all_mregs do
    if machineIndex m < c.locations.size && !(locEqual (locOf c (machineIndex m)) (.R m)) then
      problems := s!"coloring: machine register {machineIndex m} moved" :: problems
  for x in [:G.adjacency.size] do
    for y in (G.adjacency[x]?.getD {}).toList do
      if x != y && x < c.locations.size && y < c.locations.size &&
          !locDisjoint (locOf c x) (locOf c y) then
        problems := s!"coloring: interfering {x} and {y} overlap" :: problems
  for x in [:c.locations.size] do
    if (variableInfo f x).fixed.isNone && locEqual (locOf c x) (.R .FP0) then
      problems := s!"coloring: variable {x} is in FP0" :: problems
  for index in [:f.blocks.size] do
    let some block := f.blocks[index]? | continue
    let mut live := L.after[index]?.getD {}
    for instruction in block.instructions.reverse do
      match instruction with
      | .call .. =>
          for x in live.toList do
            if let some (.S .Outgoing ..) := (variableInfo f x).fixed then
              problems := s!"coloring: Outgoing variable {x} live after a call" :: problems
      | .parmove sources _ _ _ =>
          if sources.any (incoming f) && sources.any (fun s => locEqual (locOf c s) (.R .AX)) then
            problems := "coloring: parallel move with an Incoming source reads AX" :: problems
      | _ => pure ()
      live := liveBefore f instruction live
  return problems.reverse

end CompCert4Lean.Allocator.ColoringSound
