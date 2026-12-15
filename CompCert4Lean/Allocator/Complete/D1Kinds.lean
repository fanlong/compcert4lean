import CompCert4Lean.Allocator.Complete.FixedRanges
import CompCert4Lean.Allocator.Complete.CrossingCount
import CompCert4Lean.Allocator.Complete.MemberOrigin
import CompCert4Lean.Allocator.Complete.KeyFinish
import CompCert4Lean.Allocator.Complete.BuiltinFitsStrict

/-!
# D1 split by instruction kind

`D1Ctx` bundles everything known about an unspillable member `u` local to the window of one
original instruction `J` in a spill round. `D1Goal` is D1's conclusion: `u` has fewer competitors
than its class has registers, for every rank. `d1_of_kinds` assembles D1 from one lemma per kind of
`J` (`D1For`); `d1_of_cover` reduces each to exhibiting a short list covering the competitors.
-/

namespace CompCert4Lean.Allocator.Complete.D1Kinds

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability Degenerate DegenerateOfPeeling
open InterferenceSound LocalCompetitors
open Common.AST Backend Backend.Locations X86.Machregs

/-- D1's conclusion for `u` in `F` with graph `g`. -/
def D1Goal (context : AllocationContext) (F : XFunction) (g : Interference) (u : Nat) : Prop :=
  ∃ W : List Nat, W.Nodup ∧ W.length < (selectPool context (nodeClass F g u)).length ∧
    ∀ rank w, Adj g u w → competes context F g rank (nodeClass F g u) u w = true → w ∈ W

/-- What is known about a member `u` local to the window of `J`, the original instruction
`pre ++ J :: rest` of block `j`. -/
structure D1Ctx (cfg : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) (types : RTLtyping.regenv) (initial : XFunction) (L0 : Liveness)
    (spilled : IndexSet) (round n : Nat) (F : XFunction) (L : Liveness)
    (rec : Nat → SpillState × SpillState) (j : Nat) (pre : List XInstruction) (J : XInstruction)
    (rest Fpre seg Fpost : List XInstruction) (s s' : SpillState) (u : Nat) : Prop where
  types_ok : RTLtyping.type_function cfg source = .OK types
  init : buildXTL cfg source types = .ok initial
  live0 : analyzeLiveness initial = .ok L0
  round_ok : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n)
  live : analyzeLiveness F = .ok L
  fits : BuiltinFitsStrict.builtinFitsStrict context types source = true
  adm : reservedAdmissible context
  rec_ok : SpillExpansion.Rec (eliminateDeadCode initial L0).1 F spilled
    (SpillTraversal.roundAge round) rec
  win : CrossingCount.Win (eliminateDeadCode initial L0).1 F spilled
    (SpillTraversal.roundAge round) rec j pre J rest Fpre seg Fpost s s'
  /-- Fresh equation temporaries of the block's incoming state exist. -/
  eqs : SpillDefs.EqsLt (eliminateDeadCode initial L0).1.variables.size (rec j).1
  /-- Equation temporaries at the window's start are fresh. -/
  eqs_fresh : ∀ e ∈ s.equations, (eliminateDeadCode initial L0).1.variables.size ≤ e.temporary
  /-- Builtin results are simple and debug builtins have no arguments to spare. -/
  simple : KeyFinish.SimpleBuiltins source
  loc : Local F L u j Fpre seg Fpost
  mem : Members F (buildInterference cfg F L) u
  cap9 : 9 ≤ (selectPool context (nodeClass F (buildInterference cfg F L) u)).length
  irr : ∀ v : Nat, v ∉ (buildInterference cfg F L).adjacency[v]?.getD ({} : IndexSet)
  /-- No spilled variable is fixed to a machine register. -/
  nofix : ∀ x r, spilled.contains x = true → (variableInfo F x).fixed ≠ some (.R r)
  /-- `u` was created by the window, or is the scratch of the parallel move `J`. -/
  origin : (s.variables.size ≤ u ∧ u < s'.variables.size) ∨
    ∃ ss ds it ft, J = .parmove ss ds it ft ∧ (u = it ∨ u = ft)

/-- D1 for the windows of instructions satisfying `P`. -/
def D1For (P : XInstruction → Prop) : Prop :=
  ∀ {cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost s s' u},
    D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
      s s' u → P J → D1Goal context F (buildInterference cfg F L) u

/-- The window's run is a `spillInstruction` run between states with the window's variables
and code (`spillStep` only clears equations around it). -/
theorem D1Ctx.step {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness}
    {spilled : IndexSet} {round n : Nat} {F : XFunction} {L : Liveness}
    {rec : Nat → SpillState × SpillState} {j : Nat} {pre : List XInstruction} {J : XInstruction}
    {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState} {u : Nat}
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) :
    ∃ s0 s1, (spillInstruction spilled (SpillTraversal.roundAge round) J).run s0 = .ok ((), s1) ∧
      s0.variables = s.variables ∧ s0.code = s.code ∧ s'.variables = s1.variables ∧
      s'.code = s1.code ∧ (s'.equations = s1.equations ∨ s'.equations = []) := by
  obtain ⟨s1, hr, he⟩ := SpillStep.spillStep_run h.win.exp.run
  refine ⟨_, s1, hr, by simp, by simp, by rw [he]; simp, by rw [he]; simp, ?_⟩
  rw [he]
  cases SpillStep.blockTouches (eliminateDeadCode initial L0).1 j <;> simp

/-! ## The kinds -/

def IsMove : XInstruction → Prop | .move .. => True | _ => False
def IsParmove : XInstruction → Prop | .parmove .. => True | _ => False
def IsOp : XInstruction → Prop | .op .. => True | _ => False
def IsLoad : XInstruction → Prop | .load .. => True | _ => False
def IsStore : XInstruction → Prop | .store .. => True | _ => False
def IsCall : XInstruction → Prop | .call .. => True | _ => False
def IsTailcall : XInstruction → Prop | .tailcall .. => True | _ => False
def IsBuiltin : XInstruction → Prop | .builtin .. => True | _ => False
def IsCond : XInstruction → Prop | .cond .. => True | .jumptable .. => True | _ => False
/-- Reloads and spills (absent from original code), returns and branches. -/
def IsOther : XInstruction → Prop
  | .reload .. | .spill .. | .ret .. | .branch .. => True
  | _ => False

/-- **D1 from its kinds.** -/
theorem d1_of_kinds (hmove : D1For IsMove) (hpar : D1For IsParmove) (hop : D1For IsOp)
    (hload : D1For IsLoad) (hstore : D1For IsStore) (hcall : D1For IsCall)
    (htail : D1For IsTailcall) (hbuiltin : D1For IsBuiltin) (hcond : D1For IsCond)
    (hother : D1For IsOther) : D1For fun _ => True := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h _
  cases J with
  | move => exact hmove h trivial
  | parmove => exact hpar h trivial
  | op => exact hop h trivial
  | load => exact hload h trivial
  | store => exact hstore h trivial
  | call => exact hcall h trivial
  | tailcall => exact htail h trivial
  | builtin => exact hbuiltin h trivial
  | cond => exact hcond h trivial
  | jumptable => exact hcond h trivial
  | reload => exact hother h trivial
  | spill => exact hother h trivial
  | ret => exact hother h trivial
  | branch => exact hother h trivial

/-! ## Counting -/

/-- `l` without repetitions. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: l => if x ∈ dedup l then dedup l else x :: dedup l

theorem mem_dedup : ∀ {l : List Nat} {x : Nat}, x ∈ dedup l ↔ x ∈ l
  | [], _ => by simp [dedup]
  | y :: l, x => by
      unfold dedup
      split
      · rename_i h
        rw [mem_dedup]
        constructor
        · exact List.mem_cons_of_mem _
        · intro hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact mem_dedup.1 h
          · exact hx
      · simp [mem_dedup]

theorem nodup_dedup : ∀ l : List Nat, (dedup l).Nodup
  | [] => List.nodup_nil
  | y :: l => by
      unfold dedup
      split
      · exact nodup_dedup l
      · rename_i h
        exact List.nodup_cons.2 ⟨h, nodup_dedup l⟩

theorem length_dedup_le : ∀ l : List Nat, (dedup l).length ≤ l.length
  | [] => Nat.le_refl _
  | y :: l => by
      unfold dedup
      split
      · exact Nat.le_succ_of_le (length_dedup_le l)
      · exact Nat.succ_le_succ (length_dedup_le l)

/-- **Counting.** A list shorter than the pool that covers the competitors gives D1. -/
theorem d1_of_cover {context : AllocationContext} {F : XFunction} {g : Interference} {u : Nat}
    (C : List Nat)
    (hcov : ∀ rank w, Adj g u w → competes context F g rank (nodeClass F g u) u w = true → w ∈ C)
    (hlt : C.length < (selectPool context (nodeClass F g u)).length) : D1Goal context F g u :=
  ⟨dedup C, nodup_dedup C, Nat.lt_of_le_of_lt (length_dedup_le C) hlt,
    fun rank w ha hc => mem_dedup.2 (hcov rank w ha hc)⟩

/-- A competitor is an unreserved register of `u`'s class, or an unspillable unfixed node of
`u`'s class. -/
theorem competes_cases {context : AllocationContext} {F : XFunction} {g : Interference}
    {rank : Nat → Nat} {c u w : Nat} (h : competes context F g rank c u w = true) :
    (∃ r, (variableInfo F w).fixed = some (.R r) ∧ machineClass r = c ∧
        context.reserved.any (regEqual r) = false) ∨
      ((variableInfo F w).fixed = none ∧ (g.costs[w]?.getD {}).unspillable = true ∧
        nodeClass F g w = c) := by
  unfold competes at h
  split at h
  · next r hr =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact .inl ⟨r, hr, h.1, h.2⟩
  · simp at h
  · next hr =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      refine .inr ⟨?_, h.1.1, h.1.2⟩
      cases hf : (variableInfo F w).fixed with
      | none => rfl
      | some l => cases l <;> simp_all

end CompCert4Lean.Allocator.Complete.D1Kinds
