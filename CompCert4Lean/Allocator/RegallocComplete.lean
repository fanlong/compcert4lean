import CompCert4Lean.Allocator.RoundObligations
import CompCert4Lean.Allocator.BuiltinFitsStrict
import CompCert4Lean.Allocator.EmitReady
import CompCert4Lean.Allocator.SpillPickProof
import CompCert4Lean.Allocator.ErrorsOnly
import CompCert4Lean.Prototype.Services
import CompCert4Lean.Allocator.BudgetAnnotation
import CompCert4Lean.Allocator.BudgetObligations
import CompCert4Lean.Allocator.BudgetAssembly
import CompCert4Lean.Allocator.KeyFinishPremises
import CompCert4Lean.Allocator.EntryShapes
import CompCert4Lean.Allocator.EntryLayoutProof
import CompCert4Lean.Allocator.EntryLiveRoots
import CompCert4Lean.Allocator.SlotBuild
import CompCert4Lean.Allocator.AsmgenProgram
import CompCert4Lean.Allocator.AsmgenSupport
import CompCert4Lean.Backend.RTLtypingComplete
import CompCert4Lean.Driver.CompilerTyping

set_option autoImplicit false

/-!
# Completeness of the register allocator (plan §5.10)

`regalloc_complete`: on a well-typed RTL function, under the System V profile, an admissible
reservation context, builtins that fit the register file (`builtinFitsStrict`, which implies
`builtinFits`) and builtin results that are registers or none (`KeyFinish.SimpleBuiltins`), the allocator returns an
LTL function and `Allocation.check_function` accepts it.

The proof composes the results proved so far: XTL construction, liveness, dead-code
elimination and spill insertion are total on well-typed input (`buildXTL_spec`,
`analyzeLiveness_ok`, `eliminateDeadCode_wf`, `insertSpills_spec`), `neededSpills` cannot fail
(`Provenance.round_spills`) and every retry of the spill loop makes progress
(`SpillLoop.allocationRounds_retry`). Colouring succeeds in every round given the
`Degenerate` premise (`colorability_of_degenerate`, from `SpillPickProof`), and emission cannot
fail (`EmitReady.emissionObligation`). The per-shape emission obligations
(`BudgetObligations.BudgetObligation`) are proved (`BudgetAssembly.budget_obligation`), and
`BudgetObligations.budget_of_obligations` builds the checker's `AllocationBudget` from them. The
fact not proved yet is the field of `Obligations`, whose docstring names its owner:

* `degenerate`: every round's uncoalesced interference graph is `Degenerate`.

The entry condition (`BudgetObligations.EntryCondition`) is proved: `EntryShapes.entry_obligation`
derives it from E1 `EntryBlockProof.entryBlockFacts`, E4 `EntryLiveRoots.entryLiveRootsFacts`,
E7 `EntryLayoutProof.entryLayoutFacts` and `SlotSeparation.trace_slotBlocks`.

These match `allocate_errors_only` (`ErrorsOnly.lean`): the colouring and LTL-emitter messages
are the only failures left. `regalloc_complete_driver` instantiates the theorem at the
configurations and default reservation context the driver uses, and `allocate_requires_builtinFits`
shows `builtinFits` is the check `allocate` runs.

`pipeline_complete` is the program-level statement (§3.2 and §5.11): for a well-typed RTL
program whose runtime calls agree with their declarations, every function reaching register
allocation in `Compiler.transf_rtl_program` is allocated and accepted, and the passes from
Tunneling to Asmgen and the bridge check accept the result. Its further obligation is
`AsmgenObligation`.
-/

namespace CompCert4Lean.Allocator.RegallocComplete

open CompCert4Lean.Allocator CompCert4Lean.Allocator.SpillLoop CompCert4Lean.Allocator.Provenance
open CompCert4Lean.Allocator.Colorability
open Backend Common.AST Common.Errors
open CompCert4Lean.Backend.RTLtyping (regenv wt_function wt_program)
open CompCert4Lean.Config (CompilerConfig)

/-! ## Colorability from the `Degenerate` premise -/

theorem insIndices_sub_instrVars (ins : XInstruction) :
    ∀ x ∈ ColoringInvariants.insIndices ins, x ∈ instrVars ins := by
  intro x hx
  cases ins <;> simp_all [ColoringInvariants.insIndices, instrVars] <;> grind

/-- A well-formed function with the machine variables, and its liveness, have every index
`findColoring` reads in range. -/
theorem indexBounds_of {function : XFunction} {l : Liveness} (hwf : XWellFormed function)
    (hm : XTLFixed.MachineV function.variables) (hl : analyzeLiveness function = .ok l) :
    ColoringInvariants.IndexBounds function l where
  machine m := (hm m).1
  operands _ b hb ins hins x hx := by
    have hmem : b ∈ function.blocks.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
    exact ((hwf.2 b hmem).2 ins hins).1 x (insIndices_sub_instrVars ins x hx)
  after i x hx := TraceConflicts.universe_lt hwf
    ((TraceConflicts.analyzeLiveness_bound hl).2 i x (Std.TreeSet.mem_iff_contains.mpr hx))
  entry x hx := TraceConflicts.universe_lt hwf
    ((TraceConflicts.analyzeLiveness_bound hl).1.2 _ x hx)

/-- Every round's function is well formed and keeps the machine variables. -/
theorem round_bounds {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {original : XFunction} {dead round : Nat} {spilled : IndexSet} {function : XFunction}
    {reused : Nat} {l : Liveness} (htype : RTLtyping.type_function cfg f = .OK env)
    (horig : IsOriginal cfg f env original dead)
    (hreach : RoundReaches original round spilled function reused)
    (hl : analyzeLiveness function = .ok l) : ColoringInvariants.IndexBounds function l := by
  obtain ⟨initial, liveness, hb, -, hd⟩ := horig
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have hinitial := Outcome.of_ok (buildXTL_spec cfg f env hwt) hb
  obtain ⟨hwf0, hno0, -⟩ := eliminateDeadCode_wf initial liveness hinitial.1 hinitial.2.1
  have hfixed0 : XTLFixed.FixedV (eliminateDeadCode initial liveness).1.variables := by
    rw [XTLFixed.eliminateDeadCode_vars]; exact XTLFixed.buildXTL_binv hb
  rw [hd] at hwf0 hno0 hfixed0
  have h1 := hreach.2
  by_cases hr : (round == 0) = true
  · simp only [hr, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    exact indexBounds_of hwf0 hfixed0.2 hl
  · simp only [hr, Bool.false_eq_true, ite_false] at h1
    have hs := Outcome.of_ok (Allocator.insertSpills_spec original spilled round hwf0 hno0) h1
    exact indexBounds_of hs.1 (hfixed0.ext (XTLFixed.insertSpills_ext h1)).2 hl

/-- **Colorability** from the per-round `Degenerate` premise (`SpillPickProof`). -/
theorem colorability_of_degenerate {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {env : regenv} {original : XFunction} {dead : Nat}
    (hres : reservedAdmissible context) (htype : RTLtyping.type_function cfg f = .OK env)
    (horig : IsOriginal cfg f env original dead)
    (hdg : ∀ round spilled function reused l, RoundReaches original round spilled function reused →
      analyzeLiveness function = .ok l →
      Degenerate.Degenerate context function (buildInterference cfg function l)) :
    ColorabilityObligation cfg context original := by
  refine ⟨fun round spilled function reused l hreach hl m _ herr => ?_⟩
  obtain ⟨c, hc⟩ := SpillPickProof.findColoring_ok_of_degenerate cfg context function l hres
    (round_bounds htype horig hreach hl) (hdg round spilled function reused l hreach hl)
  rw [hc] at herr; cases herr

/-! ## Obligations not yet proved -/

/-- All open allocator obligations for one function, at the type assignment `type_function`
returns. Colorability is `colorability_of_degenerate` and emission is
`EmitReady.emissionObligation`; what remains is the `Degenerate` premise. -/
structure Obligations (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop where
  /-- Every spill round's uncoalesced interference graph is `Degenerate` (its unspillable
  K-core is empty). Owner: a241bcc (track (B)). -/
  degenerate : ∀ env original dead, RTLtyping.type_function cfg f = .OK env →
    IsOriginal cfg f env original dead →
    ∀ round spilled function reused l, RoundReaches original round spilled function reused →
      analyzeLiveness function = .ok l →
      Degenerate.Degenerate context function (buildInterference cfg function l)

/-! ## The spill loop terminates successfully -/

theorem outcome_ok {α : Type} {allowed : List String} {Q : α → Prop} {x : Except String α}
    (hx : Outcome allowed Q x) (hno : ∀ m ∈ allowed, x ≠ .error m) : ∃ a, x = .ok a ∧ Q a := by
  cases x with
  | ok a => exact ⟨a, rfl, hx⟩
  | error m => exact absurd rfl (hno m hx)

/-- Every round's function is well formed, and spill insertion succeeds. -/
theorem round_function_ok (original : XFunction) (hwf : XWellFormed original)
    (hno : NoSpillCode original) (round : Nat) (spilled : IndexSet) :
    ∃ p, (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok p : Except String (XFunction × Nat)) ∧ XWellFormed p.1 := by
  by_cases hr : (round == 0) = true
  · exact ⟨(original, 0), by simp only [hr, ite_true]; rfl, hwf⟩
  · obtain ⟨p, hp, hq⟩ := outcome_ok (Allocator.insertSpills_spec original spilled round hwf hno)
      (fun m hm => by simp at hm)
    exact ⟨p, by simp only [hr, Bool.false_eq_true, ite_false]; exact hp, hq.1⟩

/-- A retry keeps `SpillFix`: a requested spill is colored to a stack slot, and a variable fixed
to a machine register is colored to it. -/
theorem spillFix_union {original function : XFunction} {round reused : Nat}
    {spilled needed : IndexSet} {c : Coloring} (hsf : SpillFix original spilled)
    (h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat)))
    (hlt : ∀ v ∈ needed, v < original.variables.size) (hstack : StackSet c needed)
    (hfix : ∀ x l, (variableInfo function x).fixed = some l → c.locations[x]? = some l) :
    SpillFix original (setUnion spilled needed) := by
  intro x hx m hm
  change (spilled ∪ needed).contains x = true at hx
  rw [Std.TreeSet.contains_union, Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · exact hsf x hx m hm
  · have hmem : x ∈ needed := Std.TreeSet.mem_iff_contains.mpr hx
    have hvi : variableInfo function x = variableInfo original x := by
      by_cases hr : (round == 0) = true
      · simp only [hr, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        rw [h1.1]
      · simp only [hr, Bool.false_eq_true, ite_false] at h1
        unfold variableInfo; rw [(XTLFixed.insertSpills_ext h1).2.1 x (hlt x hmem)]
    obtain ⟨sl, pos, ty, hs⟩ := hstack x hmem
    rw [hfix x _ (hvi ▸ hm)] at hs
    cases hs

/-- Under the colouring and emission obligations, the spill loop returns a result from every
state satisfying its invariant. The recursion follows `allocationRounds`' measure; each retry
is `SpillLoop.allocationRounds_retry`. -/
theorem rounds_ok (cfg : CompilerConfig) (context : AllocationContext) (original : XFunction)
    (dead : Nat) (hwf : XWellFormed original) (hno : NoSpillCode original)
    (hready : SpillReady original) (hC : ColorabilityObligation cfg context original)
    (hE : EmissionObligation cfg context original) :
    ∀ m round spilled, original.variables.size - spilled.size = m →
      RoundInv original round spilled → SpillFix original spilled →
      ∃ r, allocationRounds cfg context original dead round spilled = .ok r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro round spilled hm hinv hsf
    obtain ⟨⟨function, reused⟩, h1, hwf1⟩ := round_function_ok original hwf hno round spilled
    have hreach : RoundReaches original round spilled function reused := ⟨⟨hinv, hsf⟩, h1⟩
    obtain ⟨l, h2⟩ := analyzeLiveness_ok function fun b hb q hq => (hwf1.2 b hb).1 q hq
    obtain ⟨coloring, h3, hsize⟩ := outcome_ok (findColoring_outcome cfg context function l)
      (hC.color round spilled function reused l hreach h2)
    obtain ⟨needed, h4, -⟩ := outcome_ok (neededSpills_outcome function coloring hwf1
      (Nat.le_of_eq hsize.symm)) (fun m hm he => by
        have := (round_spills cfg context original dead round spilled function reused l coloring
          hready h1 h2 h3).1 m he
        simp at hm; exact this (hm.trans rfl))
    cases hne : needed.isEmpty
    · obtain ⟨⟨v, hv, hvs⟩, hneedlt, hinv', heq⟩ := allocationRounds_retry cfg context original dead
        round spilled function reused l coloring needed hready hinv h1 h2 h3 h4 hne
      rw [heq]
      have hlt := size_lt_union hv hvs
      have hle := size_le_of_lt (A := setUnion spilled needed) (n := original.variables.size)
        fun x hx => hinv'.1 x (Std.TreeSet.mem_iff_contains.mp hx)
      exact ih _ (by omega) (round + 1) _ rfl hinv'
        (spillFix_union hsf h1 hneedlt (Provenance.neededSpills_stack _ _ _ h4)
          (BuiltinFacts.findColoring_fixed cfg context _ _ _ h3))
    · obtain ⟨⟨result, removed, words⟩, h5, -⟩ := outcome_ok
        (emitLTL_outcome function coloring hwf1 (Nat.le_of_eq hsize.symm))
        (hE.emit round spilled function reused l coloring needed hreach h2 h3 h4 hne)
      refine ⟨(result, allocationStatistics function result coloring (round + 1) reused removed
        words dead), ?_⟩
      rw [allocationRounds]
      by_cases hr : (round == 0) = true
      · simp only [hr, ite_true] at h1 ⊢
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp [Bind.bind, Except.bind, pure, Except.pure, h2, h3, h4, hne, h5]
      · simp only [hr, ite_false, Bool.false_eq_true] at h1 ⊢
        simp [Bind.bind, Except.bind, pure, Except.pure, h1, h2, h3, h4, hne, h5]

/-! ## The allocator succeeds -/

theorem allocate_ok (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) (hwin : X86_64.Archi.win64 cfg = false) (hres : reservedAdmissible context)
    (htype : RTLtyping.type_function cfg f = .OK env) (hasm : builtinFits context env f = true)
    (O : Obligations cfg context f) : ∃ r, allocate cfg context f = .ok r := by
  have hwt := RTLtyping.type_function_correct cfg f env htype
  obtain ⟨initial, hb, hinitial⟩ := outcome_ok (buildXTL_spec cfg f env hwt)
    (fun m hm => by simp at hm)
  obtain ⟨liveness, hl⟩ := analyzeLiveness_ok initial fun b hb q hq =>
    (hinitial.1.2 b hb).1 q hq
  obtain ⟨hwf, hno, -⟩ := eliminateDeadCode_wf initial liveness hinitial.1 hinitial.2.1
  have hready := eliminateDeadCode_spillReady initial liveness hinitial.2.2.2.1
  cases hd : eliminateDeadCode initial liveness with
  | mk original dead =>
    rw [hd] at hwf hno hready
    have horig : IsOriginal cfg f env original dead := ⟨initial, liveness, hb, hl, hd⟩
    obtain ⟨r, hr⟩ := rounds_ok cfg context original dead hwf hno hready
      (colorability_of_degenerate hres htype horig (O.degenerate env original dead htype horig))
      (EmitReady.emissionObligation cfg context f env original dead htype horig)
      _ 0 {} rfl (roundInv_start original) (fun x hx => by simp at hx)
    have hnone : builtinOverflow context env f = none := by
      simpa [builtinFits, Option.isNone_iff_eq_none] using hasm
    have hwf' : reservedWellFormed context = true := hres
    refine ⟨r, ?_⟩
    unfold allocate
    simp [hwin, hwf', htype, hnone, hb, hl, hd, hr, Bind.bind, Except.bind, pure, Except.pure]

/-- `builtinFits` is the inline-assembly check `allocate` runs: when it fails, so does `allocate`. -/
theorem allocate_requires_builtinFits (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (env : regenv) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (htype : RTLtyping.type_function cfg f = .OK env)
    (h : builtinFits context env f = false) : ∃ m, allocate cfg context f = .error m := by
  obtain ⟨⟨node, classId, needed, available⟩, hsome⟩ : ∃ x, builtinOverflow context env f = some x := by
    cases hx : builtinOverflow context env f with
    | none => simp [builtinFits, hx] at h
    | some x => exact ⟨x, rfl⟩
  have hwf' : reservedWellFormed context = true := hres
  unfold allocate
  simp [hwin, hwf', htype, hsome, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-! ## The final theorem -/

/-- **Completeness of register allocation (§5.10).** On a well-typed RTL function, under the
System V profile, an admissible reservation context, builtins that fit the register file
(`builtinFitsStrict`: `builtinFits`, the check `allocate` runs, also counting unreserved clobbered
registers outside the pool, i.e. `FP0` for inline assembly clobbering `"ST0"`) and builtin results that are registers or none (`KeyFinish.SimpleBuiltins`: the
checker has no case for `BR_splitlong`, as upstream), the allocator returns an LTL function and the
unchanged `Allocation` checker accepts it. The open obligations are the fields of `Obligations`. -/
theorem regalloc_complete (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (hwin : X86_64.Archi.win64 cfg = false) (hres : reservedAdmissible context)
    (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) (O : Obligations cfg context f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧ regalloc cfg context f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK () := by
  obtain ⟨env0, hw⟩ := hwt
  obtain ⟨env, htype⟩ := RTLtyping.type_function_complete cfg f env0 hw
  obtain ⟨⟨tf, stats⟩, ha⟩ := allocate_ok cfg context f env hwin hres htype
    (BuiltinFitsStrict.builtinFits_of_strict (hasm env htype)) O
  have hreg : regalloc cfg context f = .OK tf := by simp [regalloc, ha]
  have hentry : BudgetObligations.EntryCondition cfg context f env :=
    EntryShapes.entry_obligation hwin (RTLtyping.type_function_correct cfg f env htype)
      (EntryBlockProof.entryBlockFacts cfg context f) (EntryLiveRoots.entryLiveRootsFacts cfg context f)
      (EntryLayoutProof.entryLayoutFacts cfg context f env htype)
      fun _ ht => SlotSeparation.trace_slotBlocks ht
  obtain ⟨B⟩ := BudgetObligations.budget_of_obligations
    (BudgetAssembly.budget_obligation hwin htype hsimple) hentry htype hreg
  exact ⟨env, tf, htype, hreg, AllocationComplete.check_function_of_budget B⟩

/-- `Allocation.transf_function` with the allocator as oracle succeeds. -/
theorem transf_function_complete (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) (O : Obligations cfg context f) :
    ∃ tf, regalloc cfg context f = .OK tf ∧
      Allocation.transf_function cfg (regalloc cfg context) f = .OK tf := by
  obtain ⟨env, tf, htype, hreg, hcheck⟩ := regalloc_complete cfg context f hwin hres hwt hasm hsimple O
  refine ⟨tf, hreg, ?_⟩
  simp [Allocation.transf_function, Allocation.regalloc, htype, hreg, hcheck]

theorem regalloc_of_transf_function {cfg : CompilerConfig} {oracle : Allocation.RegallocOracle}
    {f : RTL.function} {tf : LTL.function}
    (h : Allocation.transf_function cfg oracle f = .OK tf) : oracle f = .OK tf := by
  unfold Allocation.transf_function at h
  split at h
  · cases h
  · simp only [Allocation.regalloc] at h
    split at h
    · cases h
    · next tf' heq =>
      split at h
      · cases h
      · cases h; exact heq

/-! ## The driver's configurations -/

theorem reservedAdmissible_empty : reservedAdmissible AllocationContext.empty := by
  unfold reservedAdmissible; decide

theorem win64_cfg : X86_64.Archi.win64 Prototype.cfg = false := rfl

theorem win64_optimizedCfg : X86_64.Archi.win64 Prototype.optimizedCfg = false := rfl

/-- **Non-vacuity.** `regalloc_complete` at the configurations the driver uses
(`Prototype.cfg` at `-O0`, `Prototype.optimizedCfg` at `-O2`) and its default reservation
context (`AllocationContext.empty`, used when the input names no reserved registers): the
profile and reservation premises hold, leaving typing, `builtinFitsStrict` (which implies
`builtinFits`, the check `allocate` runs, `allocate_requires_builtinFits`) and the open
obligations. -/
theorem regalloc_complete_driver (cfg : CompilerConfig)
    (hcfg : cfg = Prototype.cfg ∨ cfg = Prototype.optimizedCfg) (f : RTL.function)
    (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict AllocationContext.empty env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) (O : Obligations cfg AllocationContext.empty f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧
      regalloc cfg AllocationContext.empty f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK () := by
  have hwin : X86_64.Archi.win64 cfg = false := by
    rcases hcfg with rfl | rfl
    · exact win64_cfg
    · exact win64_optimizedCfg
  exact regalloc_complete cfg _ f hwin reservedAdmissible_empty hwt hasm hsimple O

/-! ## The pipeline (§3.2, §5.11) -/

section Pipeline

open CompCert4Lean.Driver.Compiler CompCert4Lean.Driver.CompilerTyping
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Allocator.AsmgenReady (InternalIn FunctionHyps BridgeAccepts downstreamProgram)

variable [binary64_certificate : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

/-- The Asmgen-side facts for the allocator's output (plan §5.11). -/
structure AsmgenObligation (cfg : CompilerConfig) (context : AllocationContext)
    (service : Linearize.EnumerationService) (q : RTL.program) : Prop where
  /-- Every allocated function meets `AsmgenReady.FunctionHyps`: the allocator's output is
  `AsmgenReady` (alloc-asmgen track: from `RTLSupported`, derived from
  `RTLSupportedOps.NoUnsupportedOps` and `NoCondOrSel` through the pipeline, plus the
  allocator's register choices, `allocate_asmgenReady`), CFG enumeration succeeds, Debugvar
  keeps code ready (`AsmgenDebugvar`), and the frame and code fit (`FrameFits`, `CodeFits`). -/
  functionHyps : ∀ f tf, InternalIn q f → regalloc cfg context f = .OK tf →
    FunctionHyps cfg service tf
  /-- The bridge's builtin check accepts the Asm program (`BridgeCompat`, §5.11). -/
  bridge : ∀ p', Allocation.transf_program cfg (regalloc cfg context) q = .OK p' →
    BridgeAccepts cfg service p'

omit binary64_certificate binary32_certificate in
theorem wt_of_internal {cfg : CompilerConfig} {q : RTL.program} (hq : wt_program cfg q)
    {f : RTL.function} (hf : InternalIn q f) : ∃ env, wt_function cfg f env := by
  obtain ⟨id, hm⟩ := hf
  cases hq id _ hm with
  | wt_function_internal _ env hwt => exact ⟨env, hwt⟩

/-- **Pipeline completeness (§3.2, §5.11).** For a well-typed RTL program whose runtime calls
agree with their declarations, every
function reaching register allocation is allocated and accepted by the checker, and every pass
from Tunneling to Asmgen and the bridge check accept the result: `transf_rtl_program` succeeds
once the prefix before allocation does. -/
theorem pipeline_complete (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (context : AllocationContext) (service : Linearize.EnumerationService)
    (src q : RTL.program) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : wt_program cfg src)
    (hagree : RuntimeCalls.RuntimeCallsAgree src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env →
        BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : ∀ f, InternalIn q f → KeyFinish.SimpleBuiltins f)
    (O : ∀ f, InternalIn q f → Obligations cfg context f)
    (A : AsmgenObligation cfg context service q) :
    ∃ asm, transf_rtl_program cfg inlineCfg (regalloc cfg context) service src = .OK asm ∧
      BridgeCompat.asmProgramCompatible asm = true := by
  have hwq := rtlPrefix_wt_of_agree_discharged cfg inlineCfg src q hwt hagree hq
  obtain ⟨p', hp', hmem⟩ := AsmgenReady.transform_partial_ok
    (Allocation.transf_function cfg (regalloc cfg context)) (InternalIn q)
    (fun f hf => by
      obtain ⟨tf, _, h⟩ := transf_function_complete cfg context f hwin hres (wt_of_internal hwq hf)
        (hasm f hf) (hsimple f hf) (O f hf)
      exact ⟨tf, h⟩)
    q (fun _ h => h)
  have hp'' : Allocation.transf_program cfg (regalloc cfg context) q = .OK p' := hp'
  obtain ⟨asm, hasm', hbridge⟩ := AsmgenReady.pipeline_accepts_program cfg service p'
    (fun g hg => by
      obtain ⟨f, hf, ht⟩ := hmem g hg
      exact A.functionHyps f g hf (regalloc_of_transf_function ht))
    (A.bridge p' hp'')
  refine ⟨asm, ?_, hbridge⟩
  rw [transf_rtl_program_prefix, hq]
  unfold afterPrefix
  rw [AsmgenReady.compiler_tail]
  simp only [apply_partial, time, hp'', hasm']

end Pipeline

end CompCert4Lean.Allocator.RegallocComplete
