import CompCert4Lean.Allocator.Complete.EntryLiveRoots
import CompCert4Lean.Allocator.Complete.IncomingProof
import CompCert4Lean.Allocator.Complete.SlotBuild
import CompCert4Lean.Allocator.Complete.LiveLeast

/-!
# Parallel-move temporaries are dead (I-c, `MoveSideProof.TempsDeadFacts`)

The temporaries of a parallel move are made by `fresh` inside `parallel`. No other position of
any instruction ever names them:

* in `buildXTL`, every non-temporary variable of a block is a range root, a fixed variable, or
  (only in blocks without parallel moves) an operation temporary made by the same block; blocks
  are built one after another, so their fresh variables are disjoint (`buildXTL_fresh`);
* dead-code elimination keeps a parallel move's temporaries and a subset of its other variables;
* spill rounds copy parallel moves unchanged and add only new variables (`insertSpills_tq`).

So the temporaries are in no instruction's uses, hence in no live set (`tempsDeadFacts`).
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.TempsDead

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryPremises EntryBlockProof EntryLiveRoots

/-! ## Temporaries and the other variables of an instruction -/

/-- The temporaries of a parallel move. -/
def temps : XInstruction → List Nat
  | .parmove _ _ it ft => [it, ft]
  | _ => []

/-- Every variable of an instruction except parallel-move temporaries. -/
def others : XInstruction → List Nat
  | .parmove ss ds _ _ => ss ++ ds
  | y => instrVars y

theorem uses_others (y : XInstruction) : ∀ v ∈ instructionUses y, v ∈ others y := by
  intro v hv
  cases y <;> simp only [instructionUses, others, instrVars, List.mem_append, List.mem_cons] at hv ⊢ <;>
    grind

theorem vars_split (y : XInstruction) : ∀ v ∈ instrVars y, v ∈ others y ∨ v ∈ temps y := by
  intro v hv
  cases y <;> simp only [others, temps, instrVars, List.mem_append, List.mem_cons] at hv ⊢ <;> grind

theorem others_vars (y : XInstruction) : ∀ v ∈ others y, v ∈ instrVars y := by
  intro v hv
  cases y <;> simp only [others, temps, instrVars, List.mem_append, List.mem_cons] at hv ⊢ <;> grind

theorem temps_vars (y : XInstruction) : ∀ v ∈ temps y, v ∈ instrVars y := by
  intro v hv
  cases y <;> simp_all [temps, instrVars]

theorem others_of_temps {y : XInstruction} (h : temps y = []) : others y = instrVars y := by
  cases y <;> simp_all [temps, others]

/-! ## One block of `buildXTL` -/

/-- A range root (below `N`) or a fixed variable. -/
def W (N : Nat) (V : Array Variable) (w : Nat) : Prop := w < N ∨ ∃ l, fixedAt V w = some l

/-- A variable made in `[lo, hi)` and unfixed. -/
def TOK (lo hi : Nat) (V : Array Variable) (v : Nat) : Prop :=
  lo ≤ v ∧ v < hi ∧ fixedAt V v = none

/-- Strong block facts: fresh temporaries, every other variable `W`. -/
def SF (N lo hi : Nat) (V : Array Variable) (code : List XInstruction) : Prop :=
  ∀ y ∈ code, (∀ v ∈ temps y, TOK lo hi V v) ∧ ∀ w ∈ others y, W N V w

def NoPar (code : List XInstruction) : Prop := ∀ y ∈ code, temps y = []

/-- Block facts: fresh temporaries; every other variable is `W`, or made by the block when the
block has no parallel move. -/
def BF (N lo hi : Nat) (V : Array Variable) (code : List XInstruction) : Prop :=
  ∀ y ∈ code, (∀ v ∈ temps y, TOK lo hi V v) ∧
    ∀ w ∈ others y, W N V w ∨ (lo ≤ w ∧ w < hi ∧ NoPar code)

section
variable {N lo hi : Nat} {V V' : Array Variable}

theorem SF.bf {code : List XInstruction} (h : SF N lo hi V code) : BF N lo hi V code :=
  fun y hy => ⟨(h y hy).1, fun w hw => .inl ((h y hy).2 w hw)⟩

theorem SF.append {c1 c2 : List XInstruction} (h1 : SF N lo hi V c1) (h2 : SF N lo hi V c2) :
    SF N lo hi V (c1 ++ c2) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h1 y hy
  · exact h2 y hy

theorem fixedAt_none_prefix (h : Prefix V V') {v : Nat} (hv : v < V.size)
    (hn : fixedAt V v = none) : fixedAt V' v = none := by
  unfold fixedAt at hn ⊢
  rw [h.2 v hv]; exact hn

theorem W.mono {w : Nat} (h : Prefix V V') (hw : W N V w) : W N V' w :=
  hw.imp id fun ⟨l, hl⟩ => ⟨l, h.fixedAt hl⟩

theorem TOK.mono {v : Nat} (h : Prefix V V') (hhi : hi ≤ V.size) (hv : TOK lo hi V v) :
    TOK lo hi V' v :=
  ⟨hv.1, hv.2.1, fixedAt_none_prefix h (by have := hv.2.1; omega) hv.2.2⟩

theorem TOK.widen {lo' hi' v : Nat} (h : TOK lo hi V v) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    TOK lo' hi' V v :=
  ⟨Nat.le_trans hl h.1, Nat.lt_of_lt_of_le h.2.1 hh, h.2.2⟩

theorem SF.mono {code : List XInstruction} (h : SF N lo hi V code) (hp : Prefix V V')
    (hhi : hi ≤ V.size) : SF N lo hi V' code :=
  fun y hy => ⟨fun v hv => ((h y hy).1 v hv).mono hp hhi, fun w hw => ((h y hy).2 w hw).mono hp⟩

theorem SF.widen {lo' hi' : Nat} {code : List XInstruction} (h : SF N lo hi V code) (hl : lo' ≤ lo)
    (hh : hi ≤ hi') : SF N lo' hi' V code :=
  fun y hy => ⟨fun v hv => ((h y hy).1 v hv).widen hl hh, (h y hy).2⟩

theorem sf_single {y : XInstruction} (ht : temps y = []) (hw : ∀ w ∈ instrVars y, W N V w) :
    SF N lo hi V [y] := by
  intro y' hy'
  simp only [List.mem_singleton] at hy'
  subst hy'
  refine ⟨fun v hv => by simp [ht] at hv, fun w hw' => hw w ?_⟩
  rwa [others_of_temps ht] at hw'

theorem sf_moves {a b : List Nat} {c : List XInstruction} (h : moveList a b = .ok c)
    (ha : ∀ w ∈ a, W N V w) (hb : ∀ w ∈ b, W N V w) : SF N lo hi V c := by
  obtain ⟨-, m, -⟩ := moveList_mem h
  intro y hy
  obtain ⟨x, z, hxz, -, rfl⟩ := m y hy
  refine ⟨fun v hv => by simp [temps] at hv, fun w hw => ?_⟩
  simp only [others, instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ha _ (List.of_mem_zip hxz).1
  · exact hb _ (List.of_mem_zip hxz).2

theorem nopar_moves {a b : List Nat} {c : List XInstruction} (h : moveList a b = .ok c) :
    NoPar c := by
  obtain ⟨-, m, -⟩ := moveList_mem h
  intro y hy
  obtain ⟨x, z, -, -, rfl⟩ := m y hy
  rfl

theorem sf_parallel {a b : List Nat} {s s' : BuildState} {c : List XInstruction}
    (h : (parallel a b).run s = .ok (c, s')) (ha : ∀ w ∈ a, W N s'.variables w)
    (hb : ∀ w ∈ b, W N s'.variables w) (hlo : lo ≤ s.variables.size)
    (hhi : s'.variables.size ≤ hi) : SF N lo hi s'.variables c := by
  obtain ⟨-, -, hshape⟩ := run_parallel a b h
  rcases hshape with ⟨-, rfl⟩ | ⟨x, z, rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · intro y hy; cases hy
  · split
    · intro y hy; cases hy
    · exact sf_single rfl fun w hw => by
        simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ha _ (List.mem_singleton_self _)
        · exact hb _ (List.mem_singleton_self _)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := run_parallel_temps a b h it ft rfl
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · simp only [temps, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by omega, by omega, h5⟩
      · exact ⟨by omega, by omega, h6⟩
    · simp only [others, List.mem_append] at hw
      rcases hw with hw | hw
      · exact ha w hw
      · exact hb w hw

theorem bf_of_nopar {code : List XInstruction} (hnp : NoPar code)
    (hv : ∀ y ∈ code, ∀ w ∈ instrVars y, W N V w ∨ (lo ≤ w ∧ w < hi)) : BF N lo hi V code := by
  intro y hy
  refine ⟨fun v hv' => by simp [hnp y hy] at hv', fun w hw => ?_⟩
  rw [others_of_temps (hnp y hy)] at hw
  rcases hv y hy w hw with h | h
  · exact .inl h
  · exact .inr ⟨h.1, h.2, hnp⟩

end


theorem sf_plain {N lo hi : Nat} {V : Array Variable} {code : List XInstruction}
    (h : ∀ y ∈ code, temps y = [] ∧ ∀ w ∈ instrVars y, W N V w) : SF N lo hi V code := by
  intro y hy
  obtain ⟨ht, hw⟩ := h y hy
  refine ⟨fun v hv => by simp [ht] at hv, fun w hw' => hw w ?_⟩
  rwa [others_of_temps ht] at hw'

/-- **One block.** -/
theorem makeBlock_fresh {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} {N : Nat} (hs : BInv s)
    (hu : ∀ r, useV R info r < N) (hd : ∀ r, defV R info r < N) (hm : ∀ m, machineIndex m < N)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    BF N s.variables.size s'.variables.size s'.variables code := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  have wu : ∀ {V : Array Variable} r, W N V (useV R info r) := fun r => .inl (hu r)
  have wd : ∀ {V : Array Variable} r, W N V (defV R info r) := fun r => .inl (hd r)
  have wm : ∀ {V : Array Variable} m, W N V (machineIndex m) := fun m => .inl (hm m)
  have wus : ∀ {V : Array Variable} (rs : List reg), ∀ w ∈ rs.map (useV R info), W N V w := by
    intro V rs w hw; obtain ⟨r, -, rfl⟩ := List.mem_map.mp hw; exact wu r
  have wbr : ∀ {V : Array Variable} (x : RTL.node), temps (XInstruction.branch x) = [] ∧
      ∀ w ∈ instrVars (XInstruction.branch x), W N V w :=
    fun x => ⟨rfl, fun w hw => by simp [instrVars] at hw⟩
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  clear hchk
  cases ins
  all_goals try dsimp only at h
  case Inop =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact (sf_plain fun y hy => by simp at hy; subst hy; exact wbr _).bf
  case Iload chunk addr args dst succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine (sf_plain fun y hy => ?_).bf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨rfl, fun w hw => ?_⟩
      simp only [instrVars, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact wd dst
      · exact wus args w hw
    · exact wbr _
  case Istore chunk addr args src succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine (sf_plain fun y hy => ?_).bf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨rfl, fun w hw => ?_⟩
      simp only [instrVars, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact wu src
      · exact wus args w hw
    · exact wbr _
  case Icond cond args s1 s2 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine (sf_plain fun y hy => ?_).bf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact ⟨rfl, fun w hw => wus args w hw⟩
  case Ijumptable arg tbl =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine (sf_plain fun y hy => ?_).bf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact ⟨rfl, fun w hw => by simp [instrVars] at hw; subst hw; exact wu arg⟩
  case Ireturn res =>
    cases res with
    | none =>
        obtain ⟨rfl, rfl⟩ := run_pure h
        refine (sf_plain fun y hy => ?_).bf
        simp at hy; subst hy
        exact ⟨rfl, fun w hw => by simp [instrVars] at hw⟩
    | some arg =>
        dsimp only at h
        obtain ⟨m, hm'⟩ := resultLocation_eq sg
        rw [hm', pure_bind] at h
        obtain ⟨c1, s1, h1, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        refine ((sf_parallel h1 (fun w hw => ?_) (fun w hw => ?_) (Nat.le_refl _) (Nat.le_refl _)).append
          (sf_plain fun y hy => ?_)).bf
        · simp at hw; subst hw; exact wu arg
        · simp at hw; subst hw; exact wm m
        · simp at hy; subst hy
          exact ⟨rfl, fun w hw => by simp [instrVars] at hw; subst hw; exact wm m⟩
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm'⟩ := resultLocation_eq csg
    rw [hm', pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, p1, -, -⟩ := run_fixedPairs _ hs h1
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨-, p2, -⟩ := run_parallel _ _ h2
    obtain ⟨-, p3, -⟩ := run_parallel _ _ h3
    have wl : ∀ w ∈ locs, W N s2.variables w := fun w hw =>
      let ⟨l, hl⟩ := hf1 w hw; .inr ⟨l, p2.fixedAt hl⟩
    have sf1 := ((sf_parallel (lo := s.variables.size) (hi := s2.variables.size) h2 (wus args) wl p1.1
      (Nat.le_refl _)).mono p3 (Nat.le_refl _)).widen (Nat.le_refl _) p3.1
    have sf2 := sf_parallel (N := N) (lo := s.variables.size) (hi := s'.variables.size) h3
      (fun w hw => by simp at hw; subst hw; exact wm m) (fun w hw => by simp at hw; subst hw; exact wd dst)
      (Nat.le_trans p1.1 p2.1) (Nat.le_refl _)
    refine (((sf1.append (sf_plain fun y hy => ?_)).append sf2).append (sf_plain fun y hy => ?_)).bf
    · simp only [List.mem_singleton] at hy; subst hy
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [instrVars, List.mem_append, List.mem_singleton] at hw
      rcases hw with (hw | hw) | hw
      · cases callee with
        | inl r => simp [targetUses] at hw; subst hw; exact wu r
        | inr _ => simp [targetUses] at hw
      · exact (wl w hw).mono p3
      · subst hw; exact wm m
    · simp only [List.mem_singleton] at hy; subst hy; exact wbr _
  case Itailcall csg callee args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, p1, -, -⟩ := run_fixedPairs _ hs h1
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨-, p2, -⟩ := run_parallel _ _ h2
    have wl : ∀ w ∈ locs, W N s'.variables w := fun w hw =>
      let ⟨l, hl⟩ := hf1 w hw; .inr ⟨l, p2.fixedAt hl⟩
    have sf1 := sf_parallel (lo := s.variables.size) (hi := s'.variables.size) h2 (wus args) wl p1.1
      (Nat.le_refl _)
    refine (sf1.append (sf_plain fun y hy => ?_)).bf
    simp only [List.mem_singleton] at hy; subst hy
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [instrVars, List.mem_append] at hw
    rcases hw with hw | hw
    · cases callee with
      | inl r => simp [targetUses] at hw; subst hw; exact wu r
      | inr _ => simp [targetUses] at hw
    · exact wl w hw
  case Ibuiltin ef ra rr succ =>
    obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    have hAm := (BuiltinFacts.argsMatch_map (useV R info) ra).params
    have hCA := (BuiltinFacts.constrainBuiltinArgs_pin (ra.map (map_builtin_arg (useV R info)))
      (builtinConstraints ef).1).1.params
    have hRm := (BuiltinFacts.resMatch_map (defV R info) rr).params
    have hCR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (defV R info) rr)
      (builtinConstraints ef).2).1.params
    have wa : ∀ {V : Array Variable}, ∀ w ∈ params_of_builtin_args (ra.map (map_builtin_arg (useV R info))),
        W N V w := by
      intro V w hw
      obtain ⟨r, -, rfl⟩ := hAm.mem w hw
      exact wu r
    have wca : ∀ {V : Array Variable}, ∀ w ∈ params_of_builtin_args (constrainBuiltinArgs
        (ra.map (map_builtin_arg (useV R info))) (builtinConstraints ef).1).1, W N V w := by
      intro V w hw
      obtain ⟨y, hy, hp⟩ := hCA.mem w hw
      rcases hp with rfl | ⟨m, -, rfl⟩
      · exact wa w hy
      · exact wm m
    have wr : ∀ {V : Array Variable}, ∀ w ∈ params_of_builtin_res (map_builtin_res (defV R info) rr),
        W N V w := by
      intro V w hw
      obtain ⟨r, -, rfl⟩ := hRm.mem w hw
      exact wd r
    have wcr : ∀ {V : Array Variable}, ∀ w ∈ params_of_builtin_res (constrainBuiltinResult
        (map_builtin_res (defV R info) rr) (builtinConstraints ef).2).1, W N V w := by
      intro V w hw
      obtain ⟨y, hy, hp⟩ := hCR.mem w hw
      rcases hp with rfl | ⟨m, -, rfl⟩
      · exact wr w hy
      · exact wm m
    refine ((((sf_moves hm1 wa wca).append (sf_plain fun y hy => ?_)).append
      (sf_moves hm2 wcr wr)).append (sf_plain fun y hy => ?_)).bf
    · simp only [List.mem_singleton] at hy; subst hy
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [instrVars, List.mem_append] at hw
      rcases hw with hw | hw
      · exact wca w hw
      · exact wcr w hw
    · simp only [List.mem_singleton] at hy; subst hy; exact wbr _
  case Iop op args dst succ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      refine ((sf_moves hm1 (fun w hw => ?_) (fun w hw => ?_)).append (sf_plain fun y hy => ?_)).bf
      · simp at hw; subst hw; exact wu a
      · simp at hw; subst hw; exact wd dst
      · simp only [List.mem_singleton] at hy; subst hy; exact wbr _
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have hcr : ∀ {V : Array Variable},
          ∀ z ∈ constrainRegisters (args.map (useV R info)) (operationConstraints op).1, W N V z := by
        intro V z hz
        rcases constrainRegisters_mem _ _ z hz with hz | ⟨m, rfl⟩
        · exact wus args z hz
        · exact wm m
      have hfin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          (∀ z ∈ aa, W N s'.variables z ∨ (s.variables.size ≤ z ∧ z < s'.variables.size)) →
          (W N s'.variables ar ∨ (s.variables.size ≤ ar ∧ ar < s'.variables.size)) →
          BF N s.variables.size s'.variables.size s'.variables
            (c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ]) := by
        intro aa ar c1 c2 hm1 hm2 haa har
        obtain ⟨-, m1, -⟩ := moveList_mem hm1
        obtain ⟨-, m2, -⟩ := moveList_mem hm2
        refine bf_of_nopar (fun y hy => ?_) (fun y hy w hw => ?_)
        · simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with ((hy | rfl) | hy) | rfl
          · obtain ⟨_, _, _, _, rfl⟩ := m1 y hy; rfl
          · rfl
          · obtain ⟨_, _, _, _, rfl⟩ := m2 y hy; rfl
          · rfl
        · simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with ((hy | rfl) | hy) | rfl
          · obtain ⟨x, z, hxz, -, rfl⟩ := m1 y hy
            simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact .inl (wus args _ (List.of_mem_zip hxz).1)
            · exact haa _ (List.of_mem_zip hxz).2
          · simp only [instrVars, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact har
            · exact haa w hw
          · obtain ⟨x, z, hxz, -, rfl⟩ := m2 y hy
            simp at hxz
            obtain ⟨rfl, rfl⟩ := hxz
            simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact har
            · exact .inl (wd dst)
          · simp [instrVars] at hw
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨ht, hv1⟩ := run_fresh_eq _ h1
        have hts : s.variables.size ≤ t ∧ t < s1.variables.size := by
          rw [hv1, ht]; simp
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact hfin _ _ c1 c2 hm1 hm2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact .inr hts
          · exact .inl (hcr z (List.mem_of_mem_tail hz))) (.inr hts)
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine hfin _ _ c1 c2 hm1 hm2 (fun z hz => .inl (hcr z hz)) (.inl ?_)
        cases (operationConstraints op).2 with
        | none => exact wd dst
        | some m => exact wm m
    all_goals (rename_i heq; cases heq)

theorem BF.mono {N lo hi : Nat} {V V' : Array Variable} {code : List XInstruction}
    (h : BF N lo hi V code) (hp : Prefix V V') (hhi : hi ≤ V.size) : BF N lo hi V' code :=
  fun y hy => ⟨fun v hv => ((h y hy).1 v hv).mono hp hhi,
    fun w hw => ((h y hy).2 w hw).imp (fun h => h.mono hp) id⟩

/-! ## The block loop of `buildXTL` -/

/-- The block loop, with each block's run between sizes `lo k` and `hi k`, in order. -/
theorem run_pushLoopT {β γ : Type} :
    ∀ (L : List Nat) (g : (a : Nat) → a ∈ L → BuildM γ) (mk : (a : Nat) → a ∈ L → γ → β)
      (init r : Array β) (s s' : BuildState),
      (∀ a h w, Pres (GrowInv w) (g a h)) → BInv s →
      (forIn' L init fun a h acc => do
          let c ← g a h
          pure (ForInStep.yield (acc.push (mk a h c)))).run s = .ok (r, s') →
      Prefix s.variables s'.variables ∧ ∃ lo hi : Nat → Nat,
      ∀ k (hk : k < L.length), s.variables.size ≤ lo k ∧ hi k ≤ s'.variables.size ∧
        (∀ j < k, hi j ≤ lo k) ∧ ∃ t c t', BInv t ∧ t.variables.size = lo k ∧
          t'.variables.size = hi k ∧
          (g L[k] (List.getElem_mem hk)).run t = .ok (c, t') ∧ Prefix t'.variables s'.variables ∧
          r[init.size + k]? = some (mk L[k] (List.getElem_mem hk) c)
  | [], g, mk, init, r, s, s', _, _, h => by
      simp only [List.forIn'_nil] at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨Prefix.refl _, fun _ => 0, fun _ => 0, fun k hk => by simp at hk⟩
  | a :: L, g, mk, init, r, s, s', hg, hs, h => by
      rw [List.forIn'_cons] at h
      obtain ⟨step, s1, h1, h⟩ := run_bind h
      obtain ⟨c, s0, h0, h1⟩ := run_bind h1
      obtain ⟨rfl, rfl⟩ := run_pure h1
      dsimp only at h
      have hG := hg a (List.mem_cons_self ..) s.variables
      unfold Pres at hG
      obtain ⟨hb0, hp0⟩ := hG s ⟨hs, Prefix.refl _⟩ c s1 h0
      obtain ⟨-, hkeep, -⟩ := run_pushLoop L _ _ _ r s1 s' h
      obtain ⟨hP, lo, hi, hnew⟩ := run_pushLoopT L (fun a h => g a (List.mem_cons_of_mem _ h))
        (fun a h => mk a (List.mem_cons_of_mem _ h)) _ r s1 s' (fun a h w => hg a _ w) hb0 h
      refine ⟨hp0.trans hP, fun k => if k = 0 then s.variables.size else lo (k - 1),
        fun k => if k = 0 then s1.variables.size else hi (k - 1), fun k hk => ?_⟩
      cases k with
      | zero =>
          refine ⟨by simp, by simpa using hP.1, fun j hj => by omega, s, c, s1, hs, by simp, by simp, h0, hP,
            ?_⟩
          rw [Nat.add_zero, hkeep _ (by simp), Array.getElem?_push]; simp
      | succ k =>
          have hk' : k < L.length := by simpa using hk
          obtain ⟨a0, a1, a2, t, c', t', b1, b2, b3, b4, b5, b6⟩ := hnew k hk'
          refine ⟨by simp; have := hp0.1; omega, by simpa using a1, fun j hj => ?_, t, c', t', b1,
            by simpa using b2, by simpa using b3, b4, b5, ?_⟩
          · cases j with
            | zero => simp; exact a0
            | succ j => simp; exact a2 j (by omega)
          · rw [Array.size_push] at b6
            rw [show init.size + (k + 1) = init.size + 1 + k by omega]
            exact b6

/-- **Fresh temporaries in `buildXTL`.** Block `k` is built between sizes `lo k` and `hi k`, in
block order, and has the block facts relative to the range count `N`. -/
theorem buildXTL_fresh {cfg : Config.CompilerConfig} {src : RTL.function} {types : RTLtyping.regenv}
    {X : XFunction} (h : buildXTL cfg src types = .ok X) :
    ∃ (N : Nat) (lo hi : Nat → Nat),
      (∀ k b, X.blocks[k]? = some b →
        N ≤ lo k ∧ hi k ≤ X.variables.size ∧ BF N (lo k) (hi k) X.variables b.instructions) ∧
      ∀ j k, j < k → k < X.blocks.size → hi j ≤ lo k := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨indices, hfacts⟩ := SlotBuild.splitLiveRanges_facts hr
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h hfacts
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hx
  obtain ⟨loopBlocks, s1, h1, hx⟩ := run_bind hx
  obtain ⟨hP1, lo, hi, hnew⟩ := run_pushLoopT _ _ _ _ _ _ _ (fun _ _ w => g_makeBlock ..)
    (binv_init hV) h1
  have hloop := run_pushLoop _ _ _ _ _ _ _ h1
  obtain ⟨hlsize, -, -⟩ := hloop
  simp only [List.length_range', Std.Legacy.Range.size, Array.size_empty, Nat.zero_add, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.getElem_range', Nat.one_mul] at hlsize hnew
  have hb1 := (inv_pushLoop _ _ _ _ _ _ _ (fun _ _ => g_makeBlock ..) h1 ⟨binv_init hV, Prefix.refl _⟩).1
  split at hx
  · rename_i entry hentry
    obtain ⟨locations, s2, h2, hx⟩ := run_bind hx
    obtain ⟨code, s3, h3, hx⟩ := run_bind hx
    obtain ⟨rfl, rfl⟩ := run_pure hx
    obtain ⟨-, hp2, -, hl2⟩ := run_fixedPairs _ hb1 h2
    have hf2 := mem_fixed_of_fixedPairs hb1 h2
    obtain ⟨-, hp3, -⟩ := run_parallel _ _ h3
    let N := R.variables.size
    have hu : ∀ k r, useV R (entryOf R k) r < N := fun k r =>
      (hfacts.ok.root_good (hfacts.ok.entryOf k).1 _).1
    have hd : ∀ k r, defV R (entryOf R k) r < N := fun k r =>
      (hfacts.ok.root_good (hfacts.ok.entryOf k).2.2.2 _).1
    have hm : ∀ m, machineIndex m < N := fun m => (hfacts.ok.machine_good m).1
    refine ⟨N, fun k => if k < I.size then lo k else s1.variables.size,
      fun k => if k < I.size then hi k else st.variables.size, fun k b hb => ?_, fun j k hjk hk => ?_⟩
    · by_cases hk : k < I.size
      · obtain ⟨a0, a1, -, t, c, t', b1, b2, b3, b4, b5, b6⟩ := hnew k hk
        have hks : k < loopBlocks.size := by omega
        simp only [Array.getElem?_push, Array.size_modify, Nat.ne_of_lt hks, ↓reduceIte,
          Array.getElem?_modify, Nat.zero_add, b6] at hb
        have hbi : b.instructions = c := by
          split at hb <;> (simp only [Option.map_some, Option.some.injEq] at hb; subst hb; rfl)
        simp only [hk, ↓reduceIte]
        have hbf := makeBlock_fresh b1 (hu k) (hd k) hm b4
        rw [b2, b3] at hbf
        have hX : Prefix t'.variables st.variables := b5.trans (hp2.trans hp3)
        refine ⟨by simpa using a0, by rw [← b3]; exact hX.1, ?_⟩
        rw [hbi]
        exact hbf.mono hX (by rw [b3]; exact Nat.le_refl _)
      · have hk' : k = loopBlocks.size := by
          have hlt : k < (((loopBlocks.modify entry fun first =>
              { first with predecessors := loopBlocks.size :: first.predecessors }).push _)).size :=
            (Array.getElem?_eq_some_iff.mp hb).1
          simp only [Array.size_push, Array.size_modify] at hlt
          omega
        subst hk'
        rw [Array.getElem?_push] at hb
        simp only [Array.size_modify, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        simp only [hk, ↓reduceIte]
        refine ⟨Nat.le_trans hP1.1 (by simp), Nat.le_refl _, ?_⟩
        refine (SF.append (sf_parallel h3 (fun w hw => ?_) (fun w hw => ?_) hp2.1 (Nat.le_refl _))
          (sf_plain fun y hy => ?_)).bf
        · obtain ⟨l, hl⟩ := hf2 w hw
          exact .inr ⟨l, hp3.fixedAt hl⟩
        · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hw
          exact .inl (hfacts.ok.root_good hfacts.params_bound _).1
        · simp only [List.mem_singleton] at hy; subst hy
          exact ⟨rfl, fun w hw => by simp [instrVars] at hw⟩
    · simp only [Array.size_push, Array.size_modify] at hk
      have hj : j < I.size := by omega
      obtain ⟨-, a1, -, -⟩ := hnew j hj
      by_cases hk' : k < I.size
      · simp only [hj, hk', ↓reduceIte]
        exact (hnew k hk').2.2.1 j hjk
      · simp only [hj, hk', ↓reduceIte]
        exact a1
  · exact (run_throw hx).elim

/-! ## Dead-code elimination and spill rounds -/

open IncomingProof in
/-- `G` on the other variables of an instruction, `Tm` on its temporaries. -/
def TQ (G Tm : Nat → Prop) : XInstruction → Prop
  | .parmove ss ds it ft => (∀ v ∈ ss ++ ds, G v) ∧ Tm it ∧ Tm ft
  | y => VarsG G y

theorem tq_iff {G Tm : Nat → Prop} {y : XInstruction} :
    TQ G Tm y ↔ (∀ v ∈ others y, G v) ∧ ∀ v ∈ temps y, Tm v := by
  cases y
  case parmove ss ds it ft => simp [TQ, others, temps]
  all_goals simp only [TQ, others, temps, IncomingProof.VarsG, List.not_mem_nil, false_imp_iff,
    imp_true_iff, and_true]

section
open IncomingProof
variable {G Tm : Nat → Prop} {N : Nat}

theorem tq_of {y : XInstruction} (ht : temps y = []) (h : VarsG G y) : TQ G Tm y := by
  cases y <;> first | exact h | simp [temps] at ht

theorem pr_spill_tq (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (age : Nat) (x : XInstruction)
    (hx : TQ G Tm x) : PR G N (TQ G Tm) (spillInstruction sp age x) (fun _ => True) := by
  unfold spillInstruction
  refine PR.seq (pr_trim 3 age) ?_
  have hq : ∀ v, G v → ∀ t, G t → TQ G Tm (.reload v t) := fun v hv t ht => tq_of rfl (reload_varsG hv ht)
  cases x with
  | move a d =>
      replace hx : VarsG G (XInstruction.move a d) := hx
      have ha : G a := hx a (by simp [instrVars])
      have hd : G d := hx d (by simp [instrVars])
      dsimp only
      split
      · exact PR.seq pr_clear (PR.seq (pr_emitSpill hx) pr_clear)
      split
      · exact (pr_reloadValue hG sp a (hq a ha)).bind fun t ht =>
          PR.seq (pr_emitSpill (by intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
                                   · exact ht.1 ha
                                   · exact hd))
            (PR.seq (pr_killValue d) (pr_rememberValue (ht.1 ha)))
      · exact PR.seq (pr_emitSpill hx) (pr_killValue d)
  | reload _ _ => exact PR.throw _ _
  | spill _ _ => exact PR.throw _ _
  | parmove ss ds it ft => exact PR.seq (pr_emitSpill hx) (pr_forM_kill ds)
  | op o args r =>
      replace hx : VarsG G (XInstruction.op o args r) := hx
      have hr : G r := hx r List.mem_cons_self
      have hargs : ∀ v ∈ args, G v := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      dsimp only
      split
      · rename_i first rest _
        have hf : G first := hargs first List.mem_cons_self
        have hrest : ∀ v ∈ rest, G v := fun v hv => hargs v (List.mem_cons_of_mem _ hv)
        have hqr : ∀ v ∈ rest, ∀ t, G t → TQ G Tm (.reload v t) := fun v hv => hq v (hrest v hv)
        have hop : ∀ a b rs, G a → G b → (∀ v ∈ rs, G v) → TQ G Tm (.op o (a :: rs) b) := by
          intro a b rs ha hb hrs
          refine tq_of rfl fun w hw => ?_
          simp only [instrVars, List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · exact hb
          · exact ha
          · exact hrs w hw
        have hmv : ∀ a b, G a → G b → TQ G Tm (.move a b) := by
          intro a b ha hb; refine tq_of rfl fun w hw => ?_; simp [instrVars] at hw; rcases hw with rfl | rfl <;> assumption
        have hsp : ∀ a b, G a → G b → TQ G Tm (.spill a b) := by
          intro a b ha hb; refine tq_of rfl fun w hw => ?_; simp [instrVars] at hw; rcases hw with rfl | rfl <;> assumption
        split
        · exact (pr_reloads hG sp rest hqr).bind fun rs hrs =>
            PR.seq (pr_emitSpill (hop _ _ _ hf hr (hrs hrest))) (pr_killValue r)
        · exact (pr_spillTemporary hG r).bind fun t ht => (pr_reloads hG sp rest hqr).bind fun rs hrs =>
            PR.seq (pr_emitSpill (hmv _ _ hf ht)) (PR.seq (pr_emitSpill (hop _ _ _ ht ht (hrs hrest)))
              (PR.seq (pr_emitSpill (hsp _ _ ht hr)) (PR.seq (pr_killValue r) (pr_rememberValue ht))))
        · exact PR.seq (pr_killValue r) (PR.seq (pr_rememberValue hr) (PR.seq (pr_emitSpill (hmv _ _ hf hr))
            ((pr_reloads hG sp rest hqr).bind fun rs hrs =>
              PR.seq (pr_emitSpill (hop _ _ _ hr hr (hrs hrest))) (pr_killValue r))))
        · exact (pr_spillTemporary hG r).bind fun t ht => PR.seq (pr_rememberValue ht)
            (PR.seq (pr_emitSpill (hq _ hf _ ht)) ((pr_reloads hG sp rest hqr).bind fun rs hrs =>
              PR.seq (pr_emitSpill (hop _ _ _ ht ht (hrs hrest))) (PR.seq (pr_emitSpill (hsp _ _ ht hr))
                (PR.seq (pr_killValue r) (PR.seq (pr_killValue t) (pr_rememberValue ht))))))
      · exact (pr_reloads hG sp _ fun v hv => hq v (hargs v hv)).bind fun rs hrs =>
          (pr_saveValue hG sp r).bind fun p hp => by
            obtain ⟨r', after⟩ := p
            exact PR.seq (pr_emitSpill (by
                refine tq_of rfl ?_; unfold VarsG; intro w hw; simp only [instrVars, List.mem_cons] at hw
                rcases hw with rfl | hw
                · exact hp.1 hr
                · exact hrs hargs w hw))
              (pr_forM_emit _ fun y hy => by
                obtain ⟨t, ht, rfl⟩ := hp.2 y hy
                refine tq_of rfl ?_; unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
                · exact ht
                · exact hr)
  | load c a args d =>
      replace hx : VarsG G (XInstruction.load c a args d) := hx
      have hd : G d := hx d List.mem_cons_self
      have hargs : ∀ v ∈ args, G v := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      exact (pr_reloads hG sp _ fun v hv => hq v (hargs v hv)).bind fun rs hrs =>
        (pr_saveValue hG sp d).bind fun p hp => by
          obtain ⟨d', after⟩ := p
          exact PR.seq (pr_emitSpill (by
              refine tq_of rfl ?_; unfold VarsG; intro w hw; simp only [instrVars, List.mem_cons] at hw
              rcases hw with rfl | hw
              · exact hp.1 hd
              · exact hrs hargs w hw))
            (pr_forM_emit _ fun y hy => by
              obtain ⟨t, ht, rfl⟩ := hp.2 y hy
              refine tq_of rfl ?_; unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
              · exact ht
              · exact hd)
  | store c a args src =>
      replace hx : VarsG G (XInstruction.store c a args src) := hx
      have hs : G src := hx src List.mem_cons_self
      have hargs : ∀ v ∈ args, G v := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      exact (pr_reloads hG sp _ fun v hv => hq v (hargs v hv)).bind fun rs hrs =>
        (pr_reloadValue hG sp src (hq src hs)).bind fun s' hs' => pr_emitSpill (by
          refine tq_of rfl ?_; unfold VarsG; intro w hw; simp only [instrVars, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hs'.1 hs
          · exact hrs hargs w hw)
  | call sg tgt args res =>
      replace hx : VarsG G (XInstruction.call sg tgt args res) := hx
      have hx' := hx
      simp only [VarsG, instrVars, List.mem_append] at hx'
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        have hv : G v := hx' v (.inl (.inl (by simp [targetUses])))
        refine (PR.map Sum.inl (pr_reloadValue hG sp v (hq v hv))).bind fun t ht => ?_
        obtain ⟨r, hr, rfl⟩ := ht
        refine PR.seq (pr_emitSpill ?_) pr_clear
        refine tq_of rfl ?_; unfold VarsG; intro w hw
        simp only [instrVars, List.mem_append, targetUses, List.mem_singleton] at hw
        rcases hw with (rfl | hw) | hw
        · exact hr.1 hv
        · exact hx' w (.inl (.inr hw))
        · exact hx' w (.inr hw)
      · refine (PR.pure (R := fun t => t = Sum.inr _) rfl).bind fun t ht => ?_
        subst ht
        exact PR.seq (pr_emitSpill hx) pr_clear
  | tailcall sg tgt args =>
      replace hx : VarsG G (XInstruction.tailcall sg tgt args) := hx
      have hx' := hx
      simp only [VarsG, instrVars, List.mem_append] at hx'
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        have hv : G v := hx' v (.inl (by simp [targetUses]))
        refine (PR.map Sum.inl (pr_reloadValue hG sp v (hq v hv))).bind fun t ht => ?_
        obtain ⟨r, hr, rfl⟩ := ht
        refine PR.seq (pr_emitSpill ?_) pr_clear
        refine tq_of rfl ?_; unfold VarsG; intro w hw
        simp only [instrVars, List.mem_append, targetUses, List.mem_singleton] at hw
        rcases hw with rfl | hw
        · exact hr.1 hv
        · exact hx' w (.inr hw)
      · refine (PR.pure (R := fun t => t = Sum.inr _) rfl).bind fun t ht => ?_
        subst ht
        exact PR.seq (pr_emitSpill hx) pr_clear
  | builtin e args res =>
      replace hx : VarsG G (XInstruction.builtin e args res) := hx
      have hx' := hx
      simp only [VarsG, instrVars, List.mem_append] at hx'
      have hres : ∀ v ∈ params_of_builtin_res res, G v := fun v hv => hx' v (.inr hv)
      have hargs : ∀ v ∈ params_of_builtin_args args, G v := fun v hv => hx' v (.inl hv)
      have hsave : ∀ (args' : List (builtin_arg Nat)), (∀ v ∈ params_of_builtin_args args', G v) →
          ∀ (k : SpillM Unit), PR G N (TQ G Tm) k (fun _ => True) →
          PR G N (TQ G Tm) (saveBuiltin sp res >>= fun p =>
            emitSpill (.builtin e args' p.1) >>= fun _ =>
                p.2.forM emitSpill >>= fun _ => k) (fun _ => True) := by
        intro args' hargs' k hk
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        refine PR.seq (pr_emitSpill ?_) (PR.seq (pr_forM_emit _ fun y hy => ?_) hk)
        · refine tq_of rfl ?_; unfold VarsG; intro w hw; simp only [instrVars, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hargs' w hw
          · exact hp.1 hres w hw
        · obtain ⟨t, u, ht, hu, rfl⟩ := hp.2 y hy
          refine tq_of rfl ?_; unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
          · exact ht
          · exact hres _ hu
      have hsave2 : ∀ (args' : List (builtin_arg Nat)), (∀ v ∈ params_of_builtin_args args', G v) →
          PR G N (TQ G Tm) (saveBuiltin sp res >>= fun p =>
            emitSpill (.builtin e args' p.1) >>= fun _ => p.2.forM emitSpill) (fun _ => True) := by
        intro args' hargs'
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        refine PR.seq (pr_emitSpill ?_) (pr_forM_emit _ fun y hy => ?_)
        · refine tq_of rfl ?_; unfold VarsG; intro w hw; simp only [instrVars, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hargs' w hw
          · exact hp.1 hres w hw
        · obtain ⟨t, u, ht, hu, rfl⟩ := hp.2 y hy
          refine tq_of rfl ?_; unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
          · exact ht
          · exact hres _ hu
      cases e
      all_goals dsimp only
      all_goals first
        | exact hsave2 args hargs
        | exact hsave args hargs _ (PR.pure trivial)
        | exact (pr_reloadBuiltins hG sp args (fun v hv => hq v (hargs v hv))).bind fun a' ha =>
            hsave a' (ha hargs) _ (PR.pure trivial)
        | exact (pr_reloadBuiltins hG sp args (fun v hv => hq v (hargs v hv))).bind fun a' ha =>
            hsave a' (ha hargs) _ pr_clear
        | exact PR.seq (pr_forM_kill _) (hsave2 args hargs)
        | exact PR.seq pr_clear ((pr_reloadBuiltins hG sp args (fun v hv => hq v (hargs v hv))).bind
            fun a' ha => hsave a' (ha hargs) _ pr_clear)
  | branch _ => exact pr_emitSpill hx
  | cond c args a b =>
      replace hx : VarsG G (XInstruction.cond c args a b) := hx
      exact (pr_reloads hG sp _ fun v hv => hq v (hx v hv)).bind fun rs hrs =>
        pr_emitSpill (fun w hw => hrs hx w hw)
  | jumptable v tbl =>
      replace hx : VarsG G (XInstruction.jumptable v tbl) := hx
      have hv : G v := hx v (by simp [instrVars])
      exact (pr_reloadValue hG sp v (hq v hv)).bind fun r hr =>
        pr_emitSpill (fun w hw => by simp [instrVars] at hw; subst hw; exact hr.1 hv)
  | ret args => exact PR.seq (pr_emitSpill hx) pr_clear

open SpillPreserve in
/-- Dead-code elimination keeps `TQ`. -/
theorem tq_eliminate {G Tm : Nat → Prop} (F : XFunction) (x : XInstruction) (A : IndexSet)
    (hx : TQ G Tm x) : ∀ y ∈ eliminateInstruction F x A, TQ G Tm y := by
  intro y hy
  have hvars := IncomingProof.eliminateInstruction_vars F x A y hy
  rcases eliminateInstruction_cases F x A y hy with rfl | he | ⟨ss, ds, it, ft, rfl, hc⟩
  · exact hx
  · cases y
    case parmove ss ds it ft =>
      cases x <;> simp [erase] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact hx
    all_goals
      cases x
      case parmove => simp [erase] at he
      all_goals exact tq_of rfl fun w hw => hx w (hvars w hw)
  · rcases hc with ⟨a, d, had, rfl⟩ | ⟨pairs, hsub, rfl⟩
    · refine tq_of rfl fun w hw => ?_
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hx.1 _ (List.mem_append_left _ (List.of_mem_zip had).1)
      · exact hx.1 _ (List.mem_append_right _ (List.of_mem_zip had).2)
    · refine ⟨fun v hv => ?_, hx.2⟩
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        exact hx.1 _ (List.mem_append_left _ (List.of_mem_zip (hsub.subset hp)).1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        exact hx.1 _ (List.mem_append_right _ (List.of_mem_zip (hsub.subset hp)).2)

end

open IncomingProof SpillTraversal LivenessSound in
/-- **Spill rounds keep `TQ`**, for `G` closed under new variables. -/
theorem insertSpills_tq {original : XFunction} {spilled : IndexSet} {round : Nat}
    {g : XFunction} {n : Nat} (G Tm : Nat → Prop) (hG : ∀ v, original.variables.size ≤ v → G v)
    (hpred : PredWF original)
    (hgood : ∀ (k : Nat) (b : XBlock), original.blocks[k]? = some b → ∀ x ∈ b.instructions, TQ G Tm x)
    (h : insertSpills original spilled round = .ok (g, n)) :
    ∀ (k : Nat) (b : XBlock), g.blocks[k]? = some b → ∀ y ∈ b.instructions, TQ G Tm y := by
  let N := original.variables.size
  let S : SpillState → Prop := fun s => N ≤ s.variables.size
  let I : List Equation → BudgetAnnotation.Holds → Array Variable → Prop :=
    fun E _ _ => ∀ e ∈ E, G e.temporary
  have hblock : ∀ (k : Nat) (b : XBlock), original.blocks[k]? = some b → ∀ (s0 s1 : SpillState), S s0 →
      s0.code = #[] → (∀ e ∈ s0.equations, G e.temporary) →
      (b.instructions.forM (spillStep spilled (roundAge round) (touchesOutside b))).run s0 =
        .ok ((), s1) →
      S s1 ∧ (∀ e ∈ s1.equations, G e.temporary) ∧ ∀ y ∈ s1.code.toList, TQ G Tm y := by
    intro k b hb s0 s1 hS0 hc0 hE0 hrun
    have := pr_forM_mem (G := G) (N := N) (Q := TQ G Tm) b.instructions
      (fun x hx => pr_spillStep _ (pr_spill_tq hG spilled _ x (hgood k b hb x hx)))
      s0 ⟨hS0, hE0, fun y hy => by simp [hc0] at hy⟩ () s1 hrun
    exact ⟨this.1.1, this.1.2.1, this.1.2.2⟩
  obtain ⟨_, -, -, hruns⟩ := insertSpills_runs (step := fun H _ => H) (close := fun _ H => H) (I := I)
    (S := S) (R := fun _ _ => True) round hpred
    (fun H _ => by simp [I]) (fun s E hs => hs) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ h => h)
    (fun index block hb s0 s1 H hS0 hc0 hI0 hrun => by
      obtain ⟨h1, h2, -⟩ := hblock index block hb s0 s1 hS0 hc0 hI0 hrun
      exact ⟨h1, trivial, h2⟩)
    (Nat.le_refl _) h
  intro k b hk y hy
  obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc0, hE, hrun, hins, hinc, -⟩ := hruns k b hk
  rw [hk] at hb'; cases hb'
  have hE0 : ∀ e ∈ s0.equations, G e.temporary := by
    rw [hE]
    rcases hinc with rfl | ⟨hI, -⟩
    · intro e he; cases he
    · exact hI
  exact (hblock k b0 hb0 s0 s1 hS0 hc0 hE0 hrun).2.2 y (hins ▸ hy)

/-! ## The trace -/

theorem foldr_uses (f : XFunction) : ∀ (is : List XInstruction) (T0 : IndexSet) (v : Nat),
    v ∈ is.foldr (liveBefore f) T0 → (∃ y ∈ is, v ∈ instructionUses y) ∨ v ∈ T0
  | [], _, _, h => .inr h
  | x :: is, T0, v, h => by
      simp only [List.foldr_cons] at h
      rcases SlotSeparation.live_split f x _ v h with ⟨h1, -, -⟩ | h
      · rcases foldr_uses f is T0 v h1 with ⟨y, hy, hu⟩ | h
        · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hu⟩
        · exact .inr h
      · exact .inl ⟨x, List.mem_cons_self, h⟩

theorem liveB_used {f : XFunction} {i v : Nat} (h : LiveLeast.LiveB f i v) :
    ∃ (k : Nat) (b : XBlock), f.blocks[k]? = some b ∧ ∃ y ∈ b.instructions, v ∈ instructionUses y := by
  induction h with
  | step i b hb T0 succ _ _ v hv ih =>
      rcases foldr_uses f _ T0 v hv with ⟨y, hy, hu⟩ | hvS
      · exact ⟨i, b, hb, y, hy, hu⟩
      · exact ih v hvS

/-- **I-c: a parallel move's temporaries are dead after it.** -/
theorem tempsDeadFacts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : MoveSideProof.TempsDeadFacts cfg context f := by
  intro t ht i pre ss ds it ft post hat
  obtain ⟨b, hb, -, hsplit, -⟩ := hat
  obtain ⟨types, htypes, hinit, -, -⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  have hpred0 := (Outcome.of_ok (buildXTL_spec cfg f types hwt) hinit).2.2.1
  obtain ⟨N, lo, hi, hblk, hord⟩ := buildXTL_fresh hinit
  let X0 := t.initial
  let X1 := (eliminateDeadCode X0 t.initialLiveness).1
  let Tm : Nat → Prop := fun v =>
    ∃ (k : Nat) (b : XBlock), X0.blocks[k]? = some b ∧ ∃ y ∈ b.instructions, v ∈ temps y
  let G : Nat → Prop := fun v => ¬ Tm v
  have h0 : ∀ (k : Nat) (b : XBlock), X0.blocks[k]? = some b → ∀ x ∈ b.instructions, TQ G Tm x := by
    intro k b hb x hx
    refine tq_iff.mpr ⟨fun w hw ⟨k', b', hb', y', hy', hv'⟩ => ?_, fun v hv => ⟨k, b, hb, x, hx, hv⟩⟩
    obtain ⟨hN, -, hbf⟩ := hblk k b hb
    obtain ⟨hN', -, hbf'⟩ := hblk k' b' hb'
    obtain ⟨t1, t2, t3⟩ := (hbf' y' hy').1 w hv'
    have hk : k < X0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    have hk' : k' < X0.blocks.size := (Array.getElem?_eq_some_iff.mp hb').1
    rcases (hbf x hx).2 w hw with (hw | ⟨l, hl⟩) | ⟨w1, w2, hnp⟩
    · omega
    · rw [t3] at hl; cases hl
    · rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
      · have := hord k k' hlt hk'; omega
      · rw [hb] at hb'; cases hb'
        rw [hnp y' hy'] at hv'; cases hv'
      · have := hord k' k hlt hk; omega
  have hG : ∀ w, X1.variables.size ≤ w → G w := by
    intro w hw ⟨k, b, hb, y, hy, hv⟩
    obtain ⟨-, hhi, hbf⟩ := hblk k b hb
    have := ((hbf y hy).1 w hv).2.1
    change t.initial.variables.size ≤ w at hw
    omega
  have h1 : ∀ (k : Nat) (b : XBlock), X1.blocks[k]? = some b → ∀ x ∈ b.instructions, TQ G Tm x :=
    SpillPreserve.eliminateDeadCode_preserves X0 t.initialLiveness (fun _ y => TQ G Tm y)
      (fun k b hb x hx A y hy => tq_eliminate _ x A (h0 k b hb x hx) y hy)
  have hg : ∀ (k : Nat) (b : XBlock), t.function.blocks[k]? = some b → ∀ x ∈ b.instructions,
      TQ G Tm x := by
    rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
    · rw [he]; exact h1
    · have hpred1 : LivenessSound.PredWF X1 :=
        LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
      exact insertSpills_tq G Tm hG hpred1 h1 hs
  have hused : ∀ v, Tm v → ∀ (k : Nat) (b : XBlock), t.function.blocks[k]? = some b →
      ∀ y ∈ b.instructions, v ∉ instructionUses y := by
    intro v hv k b hb y hy hu
    exact (tq_iff.mp (hg k b hb y hy)).1 v (uses_others y v hu) hv
  have hpm : TQ G Tm (.parmove ss ds it ft) := hg i b hb _ (by rw [hsplit]; simp)
  have hdead : ∀ v, Tm v → v ∉ MoveSideProof.liveAfter t i post := by
    intro v hv hl
    rcases foldr_uses _ post _ v hl with ⟨y, hy, hu⟩ | ha
    · exact hused v hv i b hb y (by rw [hsplit]; simp [hy]) hu
    · have hA := ((LiveLeast.analyzeLiveness_live (TraceConflicts.trace_final ht).2.1) i v).2 ha
      obtain ⟨_, _, _, _, hB⟩ := hA
      
      obtain ⟨k, b', hb', y, hy, hu⟩ := liveB_used hB
      exact hused v hv k b' hb' y hy hu
  exact ⟨hdead it hpm.2.1, hdead ft hpm.2.2⟩

end CompCert4Lean.Allocator.Complete.TempsDead
