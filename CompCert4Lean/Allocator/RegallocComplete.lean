import CompCert4Lean.Allocator.SpillLoop
import CompCert4Lean.Allocator.BudgetAnnotation
import CompCert4Lean.Allocator.AsmgenProgram
import CompCert4Lean.Allocator.AsmgenSupport
import CompCert4Lean.Backend.RTLtypingComplete
import CompCert4Lean.Driver.CompilerTyping

/-!
# Completeness of the register allocator (plan §5.10)

`regalloc_complete`: on a well-typed RTL function, under the System V profile, an admissible
reservation context and inline assembly that fits the register file, the allocator returns an
LTL function and `Allocation.check_function` accepts it.

The proof composes the results proved so far. What is not proved yet is passed as hypotheses,
bundled into named `Prop` structures (`XFunctionWF`, `SpillObligation`,
`ColorabilityObligation`, `EmissionObligation`, `BudgetObligation`). Each field's docstring
names the track and lemma expected to discharge it. Replacing a field with a proof shrinks the
gap list; the theorem statement stays the same.

`pipeline_complete` is the program-level skeleton (§3.2 and §5.11): every function that reaches
register allocation in `Compiler.transf_rtl_program` is allocated and accepted, and the passes
from Tunneling to Asmgen accept the result. Its further obligations are `PrefixObligation`
(typing preservation before allocation) and `AsmgenObligation` (the Asmgen-side facts of
`AsmgenReady.FunctionHyps` and the bridge check).
-/

namespace CompCert4Lean.Allocator.RegallocComplete

open CompCert4Lean.Allocator CompCert4Lean.Allocator.SpillLoop CompCert4Lean.Allocator.Provenance
open CompCert4Lean.Allocator.Colorability
open Backend Common.AST Common.Errors
open CompCert4Lean.Backend.RTLtyping (regenv wt_function wt_program)
open CompCert4Lean.Config (CompilerConfig)

/-! ## The functions the spill loop works on -/

/-- `original` is the XTL function `allocate` hands to the spill loop: `buildXTL` of the source
under `env`, after dead-code elimination (`dead` instructions removed). -/
def IsOriginal (cfg : CompilerConfig) (f : RTL.function) (env : regenv) (original : XFunction)
    (dead : Nat) : Prop :=
  ∃ initial liveness, buildXTL cfg f env = .ok initial ∧ analyzeLiveness initial = .ok liveness ∧
    eliminateDeadCode initial liveness = (original, dead)

/-- Round `round` of the spill loop, with spill set `spilled`, works on `function`. -/
def RoundReaches (original : XFunction) (round : Nat) (spilled : IndexSet) (function : XFunction)
    (reused : Nat) : Prop :=
  RoundInv original round spilled ∧
    (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat))

/-! ## Obligations not yet proved -/

/-- Well-formedness of the XTL the allocator builds (plan §4.5). -/
structure XFunctionWF (cfg : CompilerConfig) (f : RTL.function) (env : regenv) : Prop where
  /-- `buildXTL` succeeds on well-typed RTL: live-range splitting, parameter and call lowering
  (`XTL.lean`, `SplitRanges.lean`). Expected from the §4.5 track (`buildXTL_ok`), using the
  64-bit, non-Win64 profile for the split-long and calling-convention checks. -/
  build : ∃ initial, buildXTL cfg f env = .ok initial
  /-- Liveness succeeds on the built XTL: every block index it visits is in range. Expected from
  §4.5 (`analyzeLiveness_ok` from block-index well-formedness). -/
  liveness : ∀ initial, buildXTL cfg f env = .ok initial → ∃ l, analyzeLiveness initial = .ok l
  /-- The spill loop's input is spill-ready (`SpillProvenance.SpillReady`): its register
  temporaries and two-address results are in range and not stack-fixed. Expected from §4.5
  (`spillReady_original`). -/
  spillReady : ∀ original dead, IsOriginal cfg f env original dead → SpillReady original

/-- Spill rounds stay inside the variable and block tables (plan §4.5). -/
structure SpillObligation (cfg : CompilerConfig) (context : AllocationContext)
    (original : XFunction) : Prop where
  /-- `insertSpills` succeeds: every block index and spilled variable is in range, and the
  original XTL has no `reload`/`spill` instructions. Expected from §4.5 (`insertSpills_ok`). -/
  insert : ∀ round spilled, RoundInv original round spilled →
    ∃ p, (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok p : Except String (XFunction × Nat))
  /-- Liveness succeeds in every round (block indices stay in range; `insertSpills` keeps the
  block structure). Expected from §4.5 (`analyzeLiveness_ok`). -/
  liveness : ∀ round spilled function reused, RoundReaches original round spilled function reused →
    ∃ l, analyzeLiveness function = .ok l
  /-- `neededSpills` succeeds. Its "machine register required" error is already unreachable
  (`Provenance.round_spills`); what remains is "invalid variable index", ruled out by every
  operand being below `function.variables.size` (§4.5, with `findColoring_size`). -/
  needed : ∀ round spilled function reused l coloring,
    RoundReaches original round spilled function reused → analyzeLiveness function = .ok l →
    findColoring cfg context function l = .ok coloring →
    ∃ needed, neededSpills function coloring = .ok needed

/-- Colorability (plan §2.1): coloring succeeds in every round. -/
structure ColorabilityObligation (cfg : CompilerConfig) (context : AllocationContext)
    (original : XFunction) : Prop where
  /-- `findColoring` succeeds. "Unspillable temporary has no available machine register" is
  excluded by `Colorability.assignColors_no_unspillable_error` once the worklist phase is shown
  to establish `Colorability.selectBound` (§2.1, `colorWorklists_selectBound`, using
  `reservedAdmissible` and `asmFits` for the pool sizes and inline-asm demand). "Missing color"
  and "empty machine register class" need node indices in range (§4.5) and
  `registerPool_length_of_reservedWellFormed`. -/
  color : ∀ round spilled function reused l,
    RoundReaches original round spilled function reused → analyzeLiveness function = .ok l →
    ∃ coloring, findColoring cfg context function l = .ok coloring

/-- LTL emission (plan §5.7, §5.9). -/
structure EmissionObligation (cfg : CompilerConfig) (context : AllocationContext)
    (original : XFunction) : Prop where
  /-- `emitLTL` succeeds in the final round (no spill requested): no unresolved stack-to-stack
  move, every operand that needs a register has one, and parallel moves resolve. Expected from
  §5.7 (`emitLTL_ok`, from `neededSpills = ∅` and the parallel-move temporaries being in
  registers, `Provenance.round_registers`). -/
  emit : ∀ round spilled function reused l coloring needed,
    RoundReaches original round spilled function reused → analyzeLiveness function = .ok l →
    findColoring cfg context function l = .ok coloring →
    neededSpills function coloring = .ok needed → needed.isEmpty = true →
    ∃ r, emitLTL function coloring = .ok r

/-- The validator accepts (plan §5.2–§5.8). -/
structure BudgetObligation (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (env : regenv) : Prop where
  /-- Every allocation `regalloc` returns has an equation budget. Expected from
  `BudgetAnnotation.budget_of_annotation`: the annotation read off the final round passes
  (`annotationOk = true`, §5.2–§5.8), and `allocateTrace`'s target is `allocate`'s result
  (`allocateTrace_target`, still to be stated). -/
  budget : ∀ tf, regalloc cfg context f = .OK tf →
    Nonempty (AllocationComplete.AllocationBudget cfg f tf env)

/-- All open allocator obligations for one function, at the type assignment `type_function`
returns. -/
structure Obligations (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop where
  xtl : ∀ env, RTLtyping.type_function cfg f = .OK env → XFunctionWF cfg f env
  spill : ∀ env original dead, RTLtyping.type_function cfg f = .OK env →
    IsOriginal cfg f env original dead → SpillObligation cfg context original
  color : ∀ env original dead, RTLtyping.type_function cfg f = .OK env →
    IsOriginal cfg f env original dead → ColorabilityObligation cfg context original
  emit : ∀ env original dead, RTLtyping.type_function cfg f = .OK env →
    IsOriginal cfg f env original dead → EmissionObligation cfg context original
  budget : ∀ env, RTLtyping.type_function cfg f = .OK env → BudgetObligation cfg context f env

/-! ## The spill loop terminates successfully -/

/-- Under the open per-round obligations, the spill loop returns a result from every state
satisfying its invariant. The recursion follows `allocationRounds`' measure; each retry is
`SpillLoop.allocationRounds_retry`. -/
theorem rounds_ok (cfg : CompilerConfig) (context : AllocationContext) (original : XFunction)
    (dead : Nat) (hready : SpillReady original) (hS : SpillObligation cfg context original)
    (hC : ColorabilityObligation cfg context original)
    (hE : EmissionObligation cfg context original) :
    ∀ m round spilled, original.variables.size - spilled.size = m →
      RoundInv original round spilled →
      ∃ r, allocationRounds cfg context original dead round spilled = .ok r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro round spilled hm hinv
    obtain ⟨⟨function, reused⟩, h1⟩ := hS.insert round spilled hinv
    have hreach : RoundReaches original round spilled function reused := ⟨hinv, h1⟩
    obtain ⟨l, h2⟩ := hS.liveness round spilled function reused hreach
    obtain ⟨coloring, h3⟩ := hC.color round spilled function reused l hreach h2
    obtain ⟨needed, h4⟩ := hS.needed round spilled function reused l coloring hreach h2 h3
    cases hne : needed.isEmpty
    · obtain ⟨⟨v, hv, hvs⟩, _, hinv', heq⟩ := allocationRounds_retry cfg context original dead
        round spilled function reused l coloring needed hready hinv h1 h2 h3 h4 hne
      rw [heq]
      have hlt := size_lt_union hv hvs
      have hle := size_le_of_lt (A := setUnion spilled needed) (n := original.variables.size)
        fun x hx => hinv'.1 x (Std.TreeSet.mem_iff_contains.mp hx)
      exact ih _ (by omega) (round + 1) _ rfl hinv'
    · obtain ⟨⟨result, removed, words⟩, h5⟩ :=
        hE.emit round spilled function reused l coloring needed hreach h2 h3 h4 hne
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
    (htype : RTLtyping.type_function cfg f = .OK env) (hasm : asmFits context env f = true)
    (O : Obligations cfg context f) : ∃ r, allocate cfg context f = .ok r := by
  have X := O.xtl env htype
  obtain ⟨initial, hb⟩ := X.build
  obtain ⟨liveness, hl⟩ := X.liveness initial hb
  cases hd : eliminateDeadCode initial liveness with
  | mk original dead =>
    have horig : IsOriginal cfg f env original dead := ⟨initial, liveness, hb, hl, hd⟩
    obtain ⟨r, hr⟩ := rounds_ok cfg context original dead (X.spillReady _ _ horig)
      (O.spill env original dead htype horig) (O.color env original dead htype horig)
      (O.emit env original dead htype horig) _ 0 {} rfl (roundInv_start original)
    have hnone : asmOverflow context env f = none := by
      simpa [asmFits, Option.isNone_iff_eq_none] using hasm
    have hwf : reservedWellFormed context = true := hres
    refine ⟨r, ?_⟩
    unfold allocate
    simp [hwin, hwf, htype, hnone, hb, hl, hd, hr, Bind.bind, Except.bind, pure, Except.pure]

/-! ## The final theorem -/

/-- **Completeness of register allocation (§5.10).** On a well-typed RTL function, under the
System V profile, an admissible reservation context and inline assembly that fits the register
file, the allocator returns an LTL function and the unchanged `Allocation` checker accepts it.
The open obligations are the fields of `Obligations`. -/
theorem regalloc_complete (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (hwin : X86_64.Archi.win64 cfg = false) (hres : reservedAdmissible context)
    (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env → asmFits context env f = true)
    (O : Obligations cfg context f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧ regalloc cfg context f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK () := by
  obtain ⟨env0, hw⟩ := hwt
  obtain ⟨env, htype⟩ := RTLtyping.type_function_complete cfg f env0 hw
  obtain ⟨⟨tf, stats⟩, ha⟩ := allocate_ok cfg context f env hwin hres htype (hasm env htype) O
  have hreg : regalloc cfg context f = .OK tf := by simp [regalloc, ha]
  obtain ⟨B⟩ := (O.budget env htype).budget tf hreg
  exact ⟨env, tf, htype, hreg, AllocationComplete.check_function_of_budget B⟩

/-- `Allocation.transf_function` with the allocator as oracle succeeds. -/
theorem transf_function_complete (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env → asmFits context env f = true)
    (O : Obligations cfg context f) :
    ∃ tf, regalloc cfg context f = .OK tf ∧
      Allocation.transf_function cfg (regalloc cfg context) f = .OK tf := by
  obtain ⟨env, tf, htype, hreg, hcheck⟩ := regalloc_complete cfg context f hwin hres hwt hasm O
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

/-! ## The pipeline (§3.2, §5.11) -/

section Pipeline

open CompCert4Lean.Driver.Compiler CompCert4Lean.Driver.CompilerTyping
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Allocator.AsmgenReady (InternalIn FunctionHyps BridgeAccepts downstreamProgram)

variable [binary64_certificate : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

/-- Typing preservation by the passes before register allocation (plan §3.2). -/
structure PrefixObligation (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig) : Prop where
  /-- Inlining preserves well-typedness (alloc-typing track, `inlining_transf_program_wt`). -/
  inlining : InliningPreservesWT cfg inlineCfg
  /-- Constprop preserves well-typedness. Proved on alloc-typing-vaflow
  (`CompilerTyping.constprop_preserves_wt`, from `constprop_transf_program_wt`). -/
  constprop : ConstpropPreservesWT (binary64_certificate := binary64_certificate)
    (binary32_certificate := binary32_certificate) cfg
  /-- CSE preserves well-typedness. `rtlPrefix_wt_of_agree` discharges it from runtime-call
  agreement of the input (`CSEtyping.transf_program_wt`). -/
  cse : CSEPreservesWT (binary64_certificate := binary64_certificate)
    (binary32_certificate := binary32_certificate) cfg
  /-- Deadcode preserves well-typedness. Proved on alloc-typing-vaflow
  (`CompilerTyping.deadcode_preserves_wt`). -/
  deadcode : DeadcodePreservesWT (binary64_certificate := binary64_certificate)
    (binary32_certificate := binary32_certificate) cfg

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

/-- **Pipeline completeness skeleton (§3.2, §5.11).** For a well-typed RTL program, every
function reaching register allocation is allocated and accepted by the checker, and every pass
from Tunneling to Asmgen and the bridge check accept the result: `transf_rtl_program` succeeds
once the prefix before allocation does. -/
theorem pipeline_complete (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (context : AllocationContext) (service : Linearize.EnumerationService)
    (src q : RTL.program) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : wt_program cfg src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (P : PrefixObligation (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg inlineCfg)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env → asmFits context env f = true)
    (O : ∀ f, InternalIn q f → Obligations cfg context f)
    (A : AsmgenObligation cfg context service q) :
    ∃ asm, transf_rtl_program cfg inlineCfg (regalloc cfg context) service src = .OK asm ∧
      BridgeCompat.asmProgramCompatible asm = true := by
  have hwq := rtlPrefix_wt cfg inlineCfg P.inlining P.constprop P.cse P.deadcode src q hwt hq
  obtain ⟨p', hp', hmem⟩ := AsmgenReady.transform_partial_ok
    (Allocation.transf_function cfg (regalloc cfg context)) (InternalIn q)
    (fun f hf => by
      obtain ⟨tf, _, h⟩ := transf_function_complete cfg context f hwin hres (wt_of_internal hwq hf)
        (hasm f hf) (O f hf)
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
