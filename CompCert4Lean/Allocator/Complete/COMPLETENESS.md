# Allocator completeness: failure-site census

The completeness pipeline is opt-in. `leanCompiler --allocator=complete` runs
`Prototype.pipeline true` (`Prototype/Pipeline.lean`): the allocator in this
directory (`Allocator.Complete.regalloc`), the Selection oracle
`selectionForComplete`, and the pass variants selected by the flag
`complete = true` of `Driver.Compiler.transf_c_program` (guarded Constprop
rewrites; fuel-free Allocation, Linearize and Debugvar analyses). Without the
option the CLI runs upstream's pipeline and allocator (`pipeline false`,
`Allocator/*.lean`). `Prototype.PipelineComplete.pipeline_complete` states
the end-to-end theorem about `pipeline true` itself. Allocator file names
below are in `Allocator/Complete/`; `Allocator.X` names in theorem output
are `Allocator.Complete.X`.

Goal: for every function reaching allocation, `regalloc` succeeds and the
`Backend.Allocation` validator accepts its output. No fallback allocator. The
plan, whose section numbers (§) are cited below, is in `COMPLETENESS-PLAN.md`.
This file tracks every way `allocate` can fail today, and how each is to be
discharged.

The final theorems are in `FinalComplete.lean` (`regalloc_complete_final`,
`regalloc_complete_driver_final`, `pipeline_complete_final`,
`pipeline_complete_csyntax_final`; last section). They are the theorems of
`RegallocComplete.lean`
(`regalloc_complete`; `regalloc_complete_driver` at the driver's
configurations; `pipeline_complete` for `transf_rtl_program`;
`AsmgenComplete.pipeline_complete_csyntax` from CompCert C). What remains
open is exactly its hypothesis structures. `Obligations` has one field:
`degenerate` (every spill round's interference graph has an empty unspillable
K-core; colourability follows, `SpillPickProof.findColoring_ok_of_degenerate`).
It is proved (`RoundDegenerate.obligations`) from `D1Kinds.D1For (fun _ => True)`,
and `FinalComplete` states the theorems without `Obligations` (last section).
`BudgetObligation` is proved (`BudgetAssembly.budget_obligation`, under
`SimpleBuiltins`; its last open premises, `debugKeys` and `slotFlow`, are
`DebugKeysProof.debugKeys` and `SlotFlowBuild.slotFlow`), so `OpenBudget` and the
`budget` field are gone; the entry condition is proved. Emission is
proved (`EmitReady.emissionObligation`). For the pipeline, `AsmgenObligation`
is built by `asmgenObligation_of` from `ReadyPremises` (`RTLSupported` and
`NoAny32`, both proved on the Csyntax path) and `FunctionPremises` (executable
checks). The final section lists every premise of the final theorems.
`BudgetObligation` is in `BudgetObligations.lean`: one field per block shape
the validator pairs (the cases of `ShapeObligation`), the XTL edge
correspondence, shape pairing (`PairsWith`) and the entry moves;
`budget_of_obligations` builds the `AllocationBudget` from them. The annotation
always succeeds (`RangeOrigins.trace_annotation_ok`: every live range belongs
to one RTL register).

Status values: **open**, **hypothesis** (becomes a theorem premise),
**proved unreachable**, **removed** (code deleted or made total).

Final audit (integration 10): every row below is **proved unreachable** or a
**hypothesis**, except `SplitRanges.lean:30`, which is not a failure site. Each
hypothesis names its premise in `FinalComplete.regalloc_complete_final` or
`FinalComplete.pipeline_complete_csyntax_final`. A row whose failure site was
removed counts as proved unreachable, because `regalloc_complete_final` covers
the code end to end.

## (h) Theorem hypotheses

| Site | Message | Plan | Status |
| --- | --- | --- | --- |
| `Allocator.lean:119` | allocator requires the System V x86-64 profile | premise `¬ win64 cfg` | hypothesis: `hwin` of `FinalComplete.regalloc_complete_final` and of `FinalComplete.pipeline_complete_csyntax_final` |
| `Allocator.lean` | a builtin needs more registers than its class pool has (`builtinFits`, widened from `asmFits` in `2084017`) | premise `builtinFitsStrict ctx env f` (implies `builtinFits`, `builtinFits_of_strict`) | hypothesis: `hasm` of `FinalComplete.regalloc_complete_final`; in `FinalComplete.pipeline_complete_csyntax_final` it is `hasm : inlineAsmFits` (strengthened), from which `BuiltinFitsPipeline.pipeline_builtinFitsStrict` derives `builtinFitsStrict`. Necessary except for inline asm clobbering `ST0` at full float demand |
| `Allocator.lean:120` | invalid reserved-register allocation context | premise `reservedAdmissible ctx` (§2.2) | hypothesis: `hres` of `FinalComplete.regalloc_complete_final` and of `FinalComplete.pipeline_complete_csyntax_final` (dropped in `regalloc_complete_driver_final`) |
| `Allocator.lean:123` | register allocator received ill-typed RTL | premise `wt_function`; `type_function_complete` (§3.1, proved) makes this unreachable under it; discharged on the pipeline (`selection_rtlgen_wt`, `rtlPrefix_wt_of_agree_discharged`) | proved unreachable: under `hwt` of `FinalComplete.regalloc_complete_final`; unconditionally in `FinalComplete.pipeline_complete_csyntax_final` |
| `AllocationTransfer.remove_equations_builtin_res` (validator) | `check_function` rejects every RTL builtin with a `BR_splitlong` result (as upstream `Allocation.v`); RTL typing accepts it | premise `KeyFinish.SimpleBuiltins f` (every `Ibuiltin` result is `BR _` or `BR_none`); discharged in the pipeline corollary from `BuiltinShapes` (selection never emits `BR_splitlong`); regression `tests/allocator` `splitlongResult` | hypothesis: `hsimple` of `FinalComplete.regalloc_complete_final`; discharged in `FinalComplete.pipeline_complete_csyntax_final` (`simpleBuiltins_of_shapes`) |
| `BridgeCompat.builtinCompatible` (Asm bridge) | builtin rejected by the bridge: `BA_addptr` base register not integer-class | premise `BuiltinReadiness.BasesReady f env` (checker `basesReadyB`, report field `builtinBasesOK`); corpus 7849/7849; principal typing is proved (`BuiltinBasesPrincipal.basesReady_of_typing`: `BasesReady` for any well-typing of `f` gives it for the inferred `env`), so what remains is an environment-free invariant: some well-typing gives `BA_addptr` bases an integer class, carried from Selection through the RTL passes (RTL typing leaves `BA_addptr` subarguments unconstrained, as upstream) | hypothesis: `hbases` of `FinalComplete.pipeline_complete_csyntax_final` (the Asm bridge is not part of `regalloc`, so no premise of `FinalComplete.regalloc_complete_final`) |

## (i) Termination / fuel

| Site | Message | Plan | Status |
| --- | --- | --- | --- |
| `Allocator.lean:56` | spill round made no progress (`noProgressError`; replaces "did not converge within 40 rounds") | WF on `original.variables.size - spilled.size`; `SpillLoop.allocationRounds_retry`: on retry some request is unspilled and all requests are original variables, under `SpillReady` (§4.5) (§4.6) | proved unreachable (`FinalComplete.regalloc_complete_final`; `SpillReady` is discharged inside `regalloc_complete`) |
| `Coloring.lean:266`, `:588` | coalescing exhausted its worklist bound | WF recursion, measure (active nodes, work+active moves, work moves, frozen) (§4.1) | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `SplitRanges.lean:81` | live-range splitting exhausted its worklist bound | WF recursion over use-key count (§4.2) | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `SplitRanges.lean:30` | *(silent)* union-find `search` returns current node on fuel-out | search is total (structural); returning a root needs a forest invariant — moved to §5.4 | not a failure site; covered end to end by `FinalComplete.regalloc_complete_final`. Not replaced (alloc-leftovers): `rangeRoot` is shared with Coloring's coalescing union (`parents.set! right left`, `Coloring.lean:238`, where the direction follows precolouring, not index order), so there is no computable decreasing measure; termination rests on `ColoringInvariants.Forest`'s existential rank `t`. A WF version would need a `Forest`-carrying argument threaded through every caller (about 50 modules mention `rangeRoot`) or a step counter, which is the fuel again. `Forest.root` already proves the fuel (`parents.size`) suffices to reach a root |
| `Spilling.lean:218` | EBB spill traversal exhausted its bound | (unvisited blocks, pending length) (§4.3) | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `Analyses.lean:49` | liveness exhausted its worklist bound | WF recursion; live sets joined monotonically (§4.4) | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `LTL.lean:37` | parallel move resolution exhausted its bound | WF recursion; cycle broken at first blocking move (§4.4) | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `Backend/Allocation.lean` `analyze false` | allocation analysis diverges (validator, `10^12` fuel) | `analyze true`, the fuel-free solver `analyzeWF` (`Backend/KildallWF.lean`); `analyze_isSome` (§1.5, option b) | proved unreachable (`FinalComplete.regalloc_complete_final`: `check_function` returns `.OK ()`) |
| `Backend/Linearize.lean` `reachable false` | *(silent)* reachability analysis marks every node on fuel-out (`10^12`), so the enumeration validation fails | fuel-free `KildallWF.fixpoint` (Boolean lattice-height potential `Linearize.booleanPotential`, worklist size `KildallWF.nodeSetForwardSize`); equal to the fuel-capped `reachable_aux` whenever that converges (`Linearize.reachableWF_eq_of_aux`); small-test assembly byte-identical | removed in `reachable true` (the default pipeline keeps the fallback); the convergence premise `reachableConvergesB` is gone from `FinalComplete.pipeline_complete_csyntax_driver_final` |

`Spilling.lean:116` (`trimEquations`, count 0) is the intentional
three-equation limit, not fuel.

## (ii) Index / well-formedness

| Site | Message | Status |
| --- | --- | --- |
| `Analyses.lean:52` | invalid liveness block index | proved unreachable (`allocate_errors_only`) |
| `SplitRanges.lean:113` | RTL successor has no instruction | proved unreachable (under `wt_function`: `CfgClosed`, `splitLiveRanges_ok`) |
| `SplitRanges.lean:125` | RTL entry point has no instruction | proved unreachable (under `wt_function`: `CfgClosed`) |
| `XTL.lean:78`, `:83` | mismatched XTL (parallel) move arity | proved unreachable (`buildXTL_spec`, `allocate_errors_only`) |
| `XTL.lean:143` | incomplete live-range map for RTL instruction | proved unreachable (`buildXTL_spec`) |
| `XTL.lean:208` | invalid compact RTL index | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `XTL.lean:214` | missing RTL entry point | proved unreachable (`buildXTL_spec`) |
| `XTL.lean:219` | missing compact entry block | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end); the theorem holds whatever the `modify` does, so the argued in-range fact is not load-bearing |
| `Spilling.lean:10` | allocation references an invalid variable index | proved unreachable (`neededSpills_outcome`, `allocate_errors_only`) |
| `Spilling.lean:76` | spill references an invalid variable | proved unreachable (`insertSpills_spec`) |
| `Spilling.lean:223` | invalid block in spill traversal | proved unreachable (`insertSpills_spec`) |
| `LTL.lean:43` | invalid parallel move index | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end) |
| `LTL.lean:59` | empty unresolved parallel move | proved unreachable (`blocking_of_not_ready`) |
| `LTL.lean:177` | invalid allocated function entry | proved unreachable (`emitLTL_outcome`) |
| `Coloring.lean:367` | missing color for an interference node | proved unreachable (`FinalComplete.regalloc_complete_final`: `ColorabilityObligation` from `colorability_of_degenerate` and `RoundDegenerate.obligations`) |
| `Coloring.lean:370` | empty machine register class | proved unreachable (`FinalComplete.regalloc_complete_final`, as the previous row; pools ≥ 9 int / 16 float under `reservedWellFormed`) |

Plan: invariants preserved by `buildXTL`, DCE and spill rounds, or
bounds-carrying arrays (§4.5).

## (iii) Colorability

| Site | Message | Status |
| --- | --- | --- |
| `Coloring.lean:351` | unspillable temporary has no available machine register | proved unreachable under `Obligations.degenerate` (`SpillPickProof.findColoring_ok_of_degenerate`: the spill step picks a spillable node under `Degenerate`, `1f2bd37`, and `SelectBoundProof` gives `selectBound`); `Degenerate` is proved (`RoundDegenerate.obligations`, `D1Kinds.d1_all`), so unconditional in `FinalComplete.regalloc_complete_final` |
| `Allocator.lean:51` | spill temporary could not be allocated | proved unreachable (`allocate_errors_only`) |
| `Spilling.lean:15` | machine register required for an allocated operand | proved unreachable (`Provenance.round_spills`; `LTLReady.allocate_errors_ready`) |

## (iv) Semantic emission invariants

| Site | Message | Status |
| --- | --- | --- |
| `XTL.lean:92`, `:136` | split-long calling convention / result outside x86-64 profile | proved unreachable (`allocate_errors_only`, under `¬ win64`) |
| `Spilling.lean:135` | spill rounds must restart from original XTL | proved unreachable (`insertSpills_spec`: `NoSpillCode` of the original) |
| `LTL.lean:19` | unresolved stack-to-stack move | proved unreachable (`LTLReady.emitLTL_ready`; premise-free by `EmitReady.allocate_errors_colour`) |
| `LTL.lean:76` | parallel move arity mismatch | proved unreachable (`emitLTL_outcome`) |
| `LTL.lean:78` | parallel move temporary has the wrong register class | proved unreachable (`ClassRespect`, `emitLTL_ready`, `EmitReady`) |
| `LTL.lean:81` | parallel move temporary aliases an operand | proved unreachable (failure site removed; `regalloc_complete_final` covers the code end to end; it was a duplicate check) |
| `LTL.lean:120` | unhandled parallel move | proved unreachable (`emitLTL_outcome`) |
| `LTL.lean:127` | two-address result overlaps a remaining operand | proved unreachable (`EmitEdges`, `emitLTL_ready`, `EmitReady`) |
| `LTL.lean:129` | two-address operation has no source operand | proved unreachable (`EmitShape`, `emitLTL_outcome`) |

## Validator acceptance

All validator rejection paths are §5 of the plan. They include the
unmatched-block error in `transfer` (`Backend/Allocation.lean:1841`),
`compat_entry` and the entry-point checks (`:1960-1974`), plus the validator
fuel listed above. Status: proved unreachable. `FinalComplete.regalloc_complete_final` concludes
`Allocation.check_function cfg f tf env = .OK ()`, and `FinalComplete.pipeline_complete_csyntax_final` concludes that
the whole compiler succeeds.


## Decisions

- **Validator fuel (§1.5): option (b), decided 2026-12-11.** Add a fuel-free
  backward solver used only by `Allocation.analyze`, terminating via a bound on
  the height of the equation-set lattice (finite universe of equations over the
  function's registers and locations). It must satisfy the same spec as
  `Kildall.Backward_Dataflow_Solver.fixpoint_allnodes_solution`, which is the
  only solver fact `Allocproof.lean` uses (`:6559`). The other Kildall users
  (CSE, Deadcode, Liveness, Debugvar, Linearize, Unusedglob, ValueAnalysis)
  keep the shared fuelled solver. No size hypothesis on the theorem.

## Spike results

### §1.4 clobber-model audit (done 2026-12-11)

The allocator's interference model (`Analyses.lean:203-265`) calls the
validator's own `destroyed_by_*` / `destroyed_at_call`. 15 cases are equal and 4
are allocator-stricter. There are 3 allocator-weaker cases, all unreachable;
each becomes a §5 proof obligation:

1. No colored location is `R FP0` (float/single setstack destroys FP0). FP0 is
   in no pool (`TargetConstraints.lean:54-56`).
2. A fixed Outgoing variable is never live after a call (`no_caller_saves`).
3. A parallel move with an Incoming source has no source in AX. Only the entry
   parmove has Incoming sources (`XTL.lean:215`), stack-fixed nodes never
   coalesce (`Coloring.lean:293`), and `loc_parameters` excludes AX.

Fixtures: `testClobberModel` in `tests/allocator/Main.lean`.

Draft §5.2 spec: `interference_sound`. Every value live across an instruction
avoids `validatorKills` and Outgoing slots at calls, entry-live values avoid
`destroyed_at_function_entry`, and `ParmoveKillSafe` holds.

Outside the validator: fixed operand constraints (CX for shifts, AX/DX for div)
and two-address placement are checked by Asmgen, not Allocation. They are a
separate acceptance obligation for whole-pipeline completeness.

### §1.2 unspillable demand (done 2026-12-11)

§2.1 is **false for the current lowering**, but only for inline asm. An asm
with more simultaneously live `"r"` operands than the class has free registers
fails at `Coloring.lean:351`. Pinned upstream CompCert also fails on it
(`Regalloc.ml:771` assertion). Regression inputs: `tests/allocator/demand/asm_r16.c`
(16 inputs, pool 15) and `reserved_asm10.c` (6 reserved, pool 9, 10 inputs).

Non-asm demand is bounded: at most ~4 register operands, plus ≤3 reload-reuse
equations, plus ≤3 fixed registers, giving ≤9. That fits even with all 6
reservations. Corpus (426 units, 7,849 functions, O0 and O2): no failures; at
most 5 rounds; worst demand int 7/15, float 9/16; minimum select slack 1; the
K-core of the unspillable+precolored subgraph is empty everywhere.

Design for §2.1:
1. Premise or frontend check: per inline asm, `"r"` operands plus allocatable
   clobbers ≤ free registers in the class.
2. Proof via the IRC simplify argument, not select ordering. Failure needs a
   non-empty K-core of unspillable+precolored nodes. Show that subgraph is
   (K−1)-degenerate from the pointwise bound.
3. Briggs coalescing currently merges unspillable temporaries into spillable
   ranges (≤8 per round, ranges up to 7 members). Extend the `!unspillable`
   guard (`Coloring.lean:193`) to Briggs when exactly one side is unspillable,
   then measure the move-count cost with `compare.py`.

Tooling: `Allocator/Complete/Demand.lean`, `--unspillable-demand` mode,
`tests/allocator/demand.py`, 20 adversarial inputs. Rounds ≥21 (maxAge 0)
were not exercised.

### §1.3 debug-annotation mismatch (done 2026-12-11)

The mismatch is real; upstream `Regalloc.ml:466` has the same DCE behaviour.
The checker's `add_equations_debug_args` (`Backend/Allocation.lean:1550`)
pairs each kept operand with the earliest source operand of matching shape.
So for `[BA r1 (dead), BA r2]`, the kept `[BA l2]` yields the wrong equation
`r1@l2`, and the function is rejected. 7 of 12 operand patterns were rejected.
The C frontend does not reach it (debug annotations have one argument or only
constants; `__builtin_debug` is not user-callable), but RTL fixtures and
interchange inputs do.

Fixed on the allocator side, in `Analyses.lean`: `debugShapesMayMatch` and
`keepDebugArguments` drop a live operand if an operand dropped earlier could
steal its match. Output is unchanged for everything the frontend emits.
Regression tests: `debugArgumentCases` / `testDebugArguments`.

### §2.1 coalescing guard (done 2026-12-11)

`canCoalesce` / `canCoalesceCount` (`Coloring.lean:186`, `:549`) now require
equal unspillable flags for Briggs. George already required both sides to be
spillable. Merges into a fixed machine register are unchanged. The csimp
theorems prove unchanged.

Invariant for §2.1: in every reachable coloring state, every member of a merged
range has its representative's unspillable flag. So unspillable ranges contain
only reload/spill/parmove temporaries, are confined to one EBB, and are cleared
at calls.

Round 4 tightens the guard: two non-precolored nodes merge only if both are
spillable. The step-7 review found that `EF_annot_val [BA a] (BR b)` with `a`
and `b` both spilled records a preference between two unspillable temporaries,
which Briggs could merge. Corpus moves, spills and reloads are unchanged
(63,512 moves over 7,849 functions), and so is `compare.py`. `validate` now
requires every unspillable range to be a single node.

Corpus (7,889 functions): mixed ranges 8 → 0 per round; largest unspillable
range 7 → 1 members; validator accepts everything. Cost: moves +0.7%
(63,057 → 63,512); spills, reloads and stack words unchanged. Worst case:
`almabench.c` O0 function 98, 39 → 84 moves. `compare.py` pressure fixtures:
2 → 8 and 4 → 9 moves (upstream: 1). Possible later relaxation: allow the merge
when the spillable side has no other uses.

### `asmFits` precondition (done 2026-12-11)

Checked in `allocate` right after RTL typing (it needs register types). For each
`EF_inline_asm` and register class:
`max(distinct arg regs, distinct result regs) + |clobbers in pool| ≤ |pool \ reserved|`.
Sound only together with an allocator change in `Spilling.lean`: reload-reuse
equations are cleared after inline asm, as they are after calls, so no
unspillable temporary is live across an asm. They are also cleared before it
(round 4). Otherwise a reload before a branch reaches the asm in both
single-predecessor arms, and the two clobber sets together can cover the class
(`tests/allocator/demand/asm_branches.c`, fixture `testAsmBranches`; upstream
`Regalloc.ml:771` also fails). Corpus assembly is unchanged. The check is not tight when
distinct RTL registers get coalesced. On the corpus it rejected nothing that
was accepted before. Tests: `testInlineAsmFits`.

### §1.5 fuel-free validator solver (done 2026-12-11)

`Backend/KildallWF.lean` iterates the unchanged `Kildall.Dataflow_Solver.step`
by well-founded recursion. The measure is lexicographic: (potential over
targets, worklist size).

The potential comes from a finite equation universe bounded by `shapesBound`
(max register, max |stack offset| in the block shapes). The universe is
proof-only. The invariant (stored values are `Error` or bounded) is erased at
runtime.

Key lemmas:
- `transfer_bounded` (`transfer` preserves the universe as written)
- `eqsPot_grow`
- `KildallWF.Backward.fixpoint_allnodes_solution` (no `= some` premise)
- `analyze_isSome := rfl`

`Allocation.lean`: about +1,080 lines; `transfer` and the checker are
unchanged. `Allocproof.lean`: only `analyze_successors` changed. Other Kildall
users are untouched. Synthetic benchmark: no measurable slowdown.

Follow-ups:
- Remove the now-dead "diverges" branch.
- Confirm `shapesBound` is erased.
- The validator analysis scales about cubically (50 → 200 instructions is
  about 55× slower) with either solver; track separately.

## Integration (2026-12-11)

All of the above is on branch `allocator-completeness`, one commit per
workstream. Checked on the combined tree:
- `lake build` succeeds with no `sorry`/`admit`.
- `allocatorTests` passes.
- `test_interchange.py` passes 2/2.
- Small tests pass at O0 and O2 (139 pass, 0 fail, 9 excluded).
- `compare.py` runs.

Test drivers locate the pinned CompCert checkout through
`COMPCERT4LEAN_COMPCERT_ROOT`, defaulting to `../CompCert`.

## §5.1 validator-acceptance specification

`Backend/AllocationComplete.lean` states what the allocator's output must
satisfy, in terms of the checker's own definitions.

**Budget.** An `AllocationBudget cfg f tf env` gives each node reachable from
the entry (`live`) two equation sets, `after n` and `before n`.
- `shape`: the paired block's `transfer_aux` maps every set below `after n`
  to one below `before n`.
- `edge`: `before s ⊆ after n` for every successor `s`.
- `entry`: `check_entrypoints_aux` accepts everything below `before entry`.

**Reduction.** `check_function_of_budget : AllocationBudget cfg f tf env →
check_function cfg f tf env = OK ()`. It uses the node-indexed solver
invariant `KildallWF.Indexed.backward_invariant`, with no monotonicity
assumption.

**Converse.** `budget_of_check_function` holds under `TransferMonotone` and
`EntryAntitone`, so the specification is no stronger than the checker.
Backend/AllocationMonotone.lean proves both for every shape
(`transferMonotone_all`, `entryAntitone`), from an exact characterisation of
the `subst_reg`/`subst_reg_kind`/`subst_loc` folds and antitonicity of every
Boolean check. Hence `check_function_iff_budget`: the checker accepts exactly
the functions that admit a budget. `monotonicityProbe`, kept as a regression
check, tests the same properties on real output. It runs inside every `validate` in `allocatorTests` and in
`--allocator-report` (`monotonicityProblems`). Small-test corpus, O0 and O2:
7,849 functions, 0 violations.

**Phase obligations.** `ShapeObligation` and `EntryObligation` split each
block into the checker's phases, with intermediate bounds. Soundness:
`shapeObligation_sound`, `entryObligation_sound`,
`AllocationBudget.ofObligations`.

**The allocator's budget** (`Allocator/Complete/BudgetAnnotation.lean`). At each block
boundary, every XTL variable `x` live in the final round contributes
`r = coloring(x)` for each RTL register `r` whose value `x` holds there.
`before n` uses the block's live-in set and `after n` its live-out set. A
live-range root holds its RTL register. A reload or spill temporary holds the
registers of what it copied, propagated forward along edges into
single-predecessor blocks as the EBB reload equations are. Redefining a
register removes it from every temporary, as `killValue` does. Holding is
flow-sensitive: a two-address spill temporary holds its first operand
before the operation and the result after it, so a static
temporary-to-register map gives false equations. `annotationOk` checks
the budget fields with one transfer per block, which is enough by
monotonicity. `budget_of_annotation` turns a pass into an `AllocationBudget`.
`allocatorTests` and `--allocator-report` (`budgetProblems`) run the check. On
the small-test corpus at O0 and O2 (7,849 functions) it finds no
mismatches between the spec and the algorithm. Proving §5.2–§5.8 means
proving that `annotationOk` always holds.

| Phase predicate | Shapes | Allocator component (plan §) |
| --- | --- | --- |
| `MovesWithin` (`track_moves`) | all; entry moves | LTL emission and parallel moves §5.7, spill/reload §5.6, ABI moves §5.8 |
| `Within transfer_use_def` | op, load | interference §5.2, coloring §5.4 |
| `GuardWithin reg_unconstrained` | opdead, loaddead | liveness/DCE §5.3 |
| `GuardWithin can_undef …` | store, cond, jumptable, builtin | interference (validator kill sets, §1.4) §5.2 |
| `Within add_equations*` | store, cond, call, tailcall, builtin, return | operand pairing §5.5, coloring §5.4 |
| `callResultGuard` (`no_caller_saves`) | call | interference across calls §5.2 (§1.4 case b) |
| `builtinArgsStep` | builtin | debug-operand DCE §5.3 (§1.3 fix), argument shapes §5.5 |
| `EntryObligation` (`compat_entry`, `destroyed_at_function_entry`) | entry | entry ABI §5.8 |
| `AllocationBudget.shape` existence and `live_succ` | every reachable node | shape-matching totality §5.5 |

Split-long shapes (`BSmakelong`, `BSlowlong`, `BShighlong`, `BSload2*`,
`BSstore2`) keep the raw `transfer_aux` condition; they do not occur on x86-64.
A later Asmgen-acceptance predicate is meant to be conjoined with
`AllocationBudget`, not folded into it.

**§5.3 progress** (`Allocator/Complete/LivenessSound.lean`). `liveBefore` is monotone.
Dead-code elimination never enlarges an instruction's or a block's liveness
(`eliminate_sub`, `eliminateBlock_sub`; parallel moves need matching arities),
so a liveness post-fixpoint stays one after elimination
(`postFixpoint_eliminate`). Only moves, operations, loads and parallel moves
are ever deleted (`eliminate_nil`). The worklist returns a post-fixpoint
(`analyzeLiveness_post`, given `PredWF`: successors are mirrored in
predecessors). `eliminateDeadCode` is `eliminatedBlock` on every block
(`eliminateDeadCode_blocks`). Dead-code elimination and spilling keep the CFG
(`SameCFG`), so the final round's liveness is a post-fixpoint
(`Allocator/Complete/LivenessRounds.lean`: `roundsTrace_liveness`, `trace_liveness`).
The one remaining premise, `PredWF` of `buildXTL`'s output, is checked by
`predWFProblems`. `livenessProblems` still checks the post-fixpoint property in
`allocatorTests` and in `--allocator-report`.

**§5.2 progress** (`Allocator/Complete/InterferenceSound.lean`). `interference_sound`:
for every instruction of every block, the built graph has an edge from each
defined variable to everything live across it, and from each register the
validator kills (its own `destroyed_by_*`, `destroyed_at_call`,
`destroyed_by_builtin`) to everything live across it (`requiredEdges`).
Entry-live values interfere with `destroyed_at_function_entry`. Combined with
§5.3 this holds at the final round's liveness. The three allocator-weaker
§1.4 cases are not graph edges, so they are not in `requiredEdges`.

**§5.4 progress** (`Allocator/Complete/ColoringSound.lean`). The union-find forest
facts live in `ColoringInvariants.lean` (`Forest.rangeRoot_eq` and the like).
`conflicts_disjoint`, `killed_disjoint` and `entry_disjoint` take a proper
coloring (`Proper`, with `Loc.diff` so typed slot overlap counts) that keeps
machine registers fixed (`FixedColored`). Under that hypothesis they turn
§5.2's edges into the validator's register-conflict conditions: at every
instruction a defined variable avoids everything live across it, and nothing
live across, or live at entry, sits in a killed register. These are the
conflict parts of `transfer_use_def`'s `reg_loc_unconstrained`/`can_undef` and
of the `can_undef` guards (store, cond, jumptable, builtin) and
`no_caller_saves`, at XTL instruction granularity. `findColoring_proper`
(`Allocator/Complete/ColoringProper.lean`) discharges `Proper` and `FixedColored` for
every successful `findColoring`. It rests on these invariants:
- the built graph's edges start at present nodes and are symmetric in bounds
  (`buildInterference_good`);
- during the worklist phase every original edge joins two distinct, adjacent
  representatives (`EdgeInv`; `combineGraph` moves the merged node's edges, and
  adjacent nodes are never merged);
- linking a root moves exactly its range (`Forest.rangeRoot_set` in
  `ColoringInvariants.lean`);
- precolored nodes are never stacked or merged away (`Free`);
- `lowestSlot` picks a slot disjoint from every conflict.

Its premises are facts about XTL's fixed variables: `FixedSeparated`,
`MachineFixed` and `SlotEdgesSeparated`. `Allocator/Complete/XTLFixed.lean` proves the
first two for every allocated function (`trace_fixedSeparated`,
`trace_machineFixed`). Splitting, `buildXTL`'s fixed-location table, spilling
and dead-code elimination only add unfixed variables, and `fixed l` reuses an
existing entry for `l`. `SlotEdgesSeparated` (interfering stack-fixed variables
have disjoint slots) is reduced to block structure in
`Allocator/Complete/SlotSeparation.lean`. Computed liveness is the least post-fixpoint
(`analyzeLiveness_least`). If each block defines the outgoing-slot variables it
uses (`SlotClosed`), none is live at a block boundary (`out_dead`). Every graph
edge comes from an instruction's definitions (`buildInterference_R`). So
`SlotEdgesSeparated` follows from `SlotBlocks` (`trace_slotEdgesSeparated_of`),
and `SlotBlocks` from `SlotList`, a liveness-free backwards discipline on each
block's pending outgoing-slot variables (`slotBlocks_of`). `SlotList` holds for
every block of the final round (`trace_slotList`), in three stages:
- `Allocator/Complete/SlotBuild.lean`: `buildXTL` emits `BlockOK` blocks. Only a call
  uses outgoing-slot variables, and the `parallel` move just before it defines
  exactly its arguments, which `fixedPairs` fixes to the `loc_arguments`
  locations. These are registers or outgoing slots, pairwise disjoint
  (`loc_arguments_argLoc`, `loc_arguments_disjoint` in
  `Allocator/Complete/ConventionsFacts.lean`). `blockOK_slot` turns this into
  `SlotList`.
- `Allocator/Complete/SlotShape.lean`: dead-code elimination keeps `SlotList`
  (`dce_slot`). It only drops definitions nothing pending needs.
- Spill rounds rewrite each instruction into code with the same pending
  effect, and their new variables are unfixed (`insertSpills_slot`).
So `trace_slotEdgesSeparated` holds unconditionally. `premiseProblems` still
checks all three premises in `--allocator-report`.

`Allocator/Complete/AnnotationEdges.lean` lifts §5.3 to the block-boundary
annotation's edge condition at the XTL level (`annotation_edge`,
`trace_annotation_edge`). Along each XTL edge, the successor's start
equations are among the predecessor's end equations: liveness is a
post-fixpoint, and holds flow only into single-predecessor blocks
(`holdsAtBlocks_spec`).

`Allocator/Complete/TraceConflicts.lean` puts §5.2–§5.4 together on the final round of
`allocateTrace`. `trace_final` records that the round's coloring comes from
`findColoring` and its target from `emitLTL`. `trace_coloring` shows the
coloring is `Proper`, `FixedColored` and `FixedKept` (slot-fixed variables
keep their slot). `trace_conflicts`, `trace_killed` and
`trace_entry` give, for every XTL instruction class, the register conflicts
that `ShapeObligation` and `EntryObligation` check: the defined location
avoids what is live across, and destroyed registers avoid what is live across
or live at entry. The file's table lists them. These take
`SlotEdgesSeparated` as a premise (`trace_coloring_of`, ...);
`Allocator/Complete/SlotBuild.lean` discharges it, giving them without premises. Every
variable they mention is in range: the final
function is `XWellFormed` (`trace_wf`, via the termination track's
`buildXTL_spec`, `eliminateDeadCode_wf` and `insertSpills_spec`), and live
sets only hold variables some instruction uses (`analyzeLiveness_bound`).

The rest of each `ShapeObligation` depends on emission and is left to the
emission track (§5.5–§5.8):
- `pair_codes`: each RTL node pairs with the emitted block, and
  `successors_block_shape` matches the XTL edges, so `annotation_edge`
  applies;
- the intermediate bounds (`M1`, `M2`, ...) must be equation sets of the XTL
  live sets inside the block, with each location being `locOf` of its
  variable;
- `MovesWithin` for every emitted move list, including sequentialised
  parallel moves and their temporaries;
- `add_equations*`, `add_equation_ros` and `remove_equations_*`: argument and
  result locations are the colored ones. Call arguments and results sit at
  `loc_arguments`/`loc_result` because every fixed variable, register or
  slot, keeps its location (`FixedKept`, in `trace_coloring`);
- `callResultGuard`, `builtinResultGuard`, the tailcall checks, and the
  dead-op/dead-load `reg_unconstrained` guards;
- `EntryObligation`: `pair_entrypoints`, `compat_entry` with
  `loc_parameters`, and the stack size and signature.

`coloringProblems`
checks the coloring premises and the three allocator-weaker §1.4 cases in
`allocatorTests` and `--allocator-report`. The small-test corpus (7,849
functions, O0 and O2) has no violations.

**Strictness hazards** (places where the checker demands more than semantic
correctness):
- Typed slot overlap in moves. `subst_loc` fails if an equation partially
  overlaps the destination slot, and `well_typed_move` requires
  `loc_type_compat` at stack destinations. Slot reuse must keep
  type/offset-exact slots for anything live.
- `can_undef_except` in moves. Getstack from Incoming destroys AX, and float
  or single setstack destroys FP0 (§1.4 cases a and c).
- `extract_moves` recognizability. Only `Lgetstack`, `Lsetstack` and
  `Lop Omove` count as moves, so anything else between an instruction's moves
  breaks pairing. `pair_instr_block` also requires the exact operand shape
  per RTL instruction (§5.5).
- Debug-operand matching is greedy by shape; fixed on the allocator side (§1.3).
- `add_equations_builtin_args` requires exact shape equality, including
  constants, between RTL and LTL builtin arguments.
- Tail calls require a target outside the callee-save registers
  (`ros_compatible_tailcall`) and matching result signature.

## Round 2 (2026-12-12): pipeline premises and findings

Integrated on `allocator-completeness` (35 commits; every commit builds; CI
and §6 clean).

Premises the whole-pipeline theorem currently carries, beyond the four
allocator premises:

| Premise | Source | Status |
| --- | --- | --- |
| `CfgClosed` | `cfgClosed_of_wt` from `wt_function` | discharged by §3 |
| RTL well-typedness at allocation | §3.2: CSE (`CSEtyping.transf_program_wt`, under `RuntimeCallsAgree`), Inlining (`Inliningtyping.transf_program_wt`, `transf_program_agree`), Constprop (guarded; `constprop_transf_program_wt`, `constprop_transf_program_agree`), Deadcode, Tailcall, Renumber, Unusedglob proved; composition `rtlPrefix_wt_of_agree_discharged` proved with every pass hypothesis discharged | Selection + RTLgen proved (`Selectiontyping.selection_rtlgen_wt`: RTL `wt_program` ∧ `RuntimeCallsAgree`; `CompilerTyping.cminorPrefix_wt` composes with the prefix) under `SelectionPremises` on the Cminor program (helpers neither address-taken nor redeclared, no `Stailcall`, builtin calls use the builtin's signature, bounded switch jumptables) |
| `RTLSupported` (no `Omakelong`/`Ohighlong`, float `Osel`, `Many32`/`Many64`, `Cond_or` `Osel`) | §5.11 | proved: `SupportedOpsPipeline.rtlSupported_clight` (every function reaching allocation, no premise; `Cond_or` via upstream a3606608 in CSE and the strengthened `RTLSupportedOps.opOK`) |
| `DebugvarConverges` (`-g` only) | §5.11 `debugvar_preserves` | open (needs fuel-free Debugvar analysis) |
| `BridgeAccepts` (OCaml `check_builtin`, restated as `asmProgramCompatible`) | §5.11 | open |
| Linearize enumeration success (`FunctionPremises.enumerate`) | §5.11 | proved for the prototype's service: `Prototype.EnumerateValid.enumerateBlocks_valid` shows `enumerateBlocks`' proposal always passes `Linearize.enumerate`'s validation (no duplicate; every node `reachable` marks present). `Linearize.reachable` runs its Kildall analysis fuel-free (`KildallWF.fixpoint`, terminating by lattice height), equal to the fuel-capped `reachable_aux` whenever that converges (`Linearize.reachableWF_eq_of_aux`), so the fallback that marked every node when the 10^12-step fuel ran out is gone; assembly is byte-identical on the corpus. `AsmgenComplete.functionPremises_prototype` drops the enumeration premise; `enumerateB` still checks it for any service (`enumerateOK`, 7,849/7,849) |
| `FrameFits` (`FunctionPremises.frame`) | §5.11 | resource-limit hypothesis: Stacking's frame (`fe_size`) must not exceed `Ptrofs.max_unsigned`; Cminorgen bounds only the locals' block by that limit (`StackFits`), and spill slots, outgoing arguments and callee saves come on top, so valid C can exceed it; checker `frameB` (`frameB_sound`, `FunctionChecks`), report field `frameFits`, 7,849/7,849, largest frame 2,144 bytes |
| `CodeFits` (`FunctionPremises.code`) | §5.11 | resource-limit hypothesis: Asmgen's code must have at most `Ptrofs.max_unsigned` instructions, which nothing in the pipeline bounds (unreachable in practice); checker `codeB` (`codeB_sound`, `FunctionChecks`), report field `codeFits`, 7,849/7,849, longest function 3,267 instructions |

Findings:
- Inlining inlined direct calls through mismatched function types, producing
  ill-typed RTL; CompCert 3.17 then fails at `-O2`. Fixed: Inlining now
  requires the call-site signature to equal the callee's (owner decision,
  user-visible: such programs now compile at `-O2`).
- CSE could CSE two calls to one runtime helper with different call-site
  signatures (RTL-only; C cannot reach it). Handled by the `RuntimeCallsAgree`
  program invariant (no behaviour change).
- Constprop folds a 32-bit `Olea (Aglobal g 0)` to a 64-bit pointer constant
  (RTL-only; x86-64 Selection never emits it). To be fixed by a type guard on
  folding (no C-visible change). Constprop also turns indirect calls direct;
  a second guard will refuse direct calls to runtime helpers, avoiding a
  value-analysis soundness proof.
- Selection turns a call whose callee is a builtin's address into the builtin
  without checking the call's signature, so a call through a cast of a
  builtin's address yields an ill-typed builtin. The frontend does not exclude
  this (the call is undefined behaviour, but typing is static). Fixed by a
  guard in `sel_stmt`: when the signatures differ the call stays an ordinary
  direct call (no C-visible change).
- CSE folds `c == 0` on a float comparison into an `Osel` on `Cnotcompf`,
  which Asmgen cannot emit: CompCert 3.17 fails at `-O2` with
  `Asmgen.mk_sel` (decision 1).
- `Backend/Debugvar.lean`: `join`'s second pattern changed from `_, []` to
  `_ :: _, []` (equivalent) so Lean can generate its equation lemmas.

## §7 Frontend census (2026-12-12): error branches from Csyntax to CminorSel

Every `.Error`/`error` site reachable from `SimplExpr.transl_program`,
`SimplLocals.transf_program`, `Cshmgen.transl_program`,
`Cminorgen.transl_program` and `Selection.sel_program`. Pure propagation
(`| .Error m => .Error m`) is omitted. Classes: (i) a documented rejection,
decidable from the Csyntax program (predicate given); (ii) unreachable given
earlier passes' success or typing; (iii) needs a premise.

| Pass | Site | Trigger | Class | Predicate / argument |
| --- | --- | --- | --- | --- |
| SimplExpr | `transl_expr` `Eloc` | runtime-only form | (i) | `SourceForm p`: no `Eloc`, `Eparen`, or non-numeric `Eval` in any function body (syntactic). Follows from `CsyntaxOk.programOk p`, whose rvalue check rejects all three (`FrontendComplete.sourceForm_of_programOk`); the corpus test also runs `sourceFormB` (113/113) |
| SimplExpr | `transl_expr` `Eval` (`Vundef`/`Vptr`) | runtime-only form | (i) | `SourceForm p` |
| SimplExpr | `transl_expr` `Eparen` | runtime-only form | (i) | `SourceForm p` |
| SimplExpr | `is_bitfield_access` unknown composite / field, non-composite `Efield` | assignment or `++`/`--` through a bad field | (i) | `CWellTyped p` (§7.1): `Efield r f` has `r : Tstruct/Tunion id`, `id ∈ prog_comp_env`, `f` a member. Discharged: `lOk` checks the field, and SimplExpr's lvalue keeps it (`CsyntaxOk.LvInv`), so SimplExpr succeeds under `CsyntaxOk.programOk p` (`FrontendComplete.simplExpr_succeeds`) |
| SimplLocals | `transf_function` `assertion_failed` | a parameter name is also a temporary | (i) | `FreshIdents ctx p`: every identifier of `p` is below `first_unused_ident ctx`, so SimplExpr's temporaries (`gensym`) are fresh |
| SimplLocals | `check_temp` (`Sset`, `Scall`, `Sbuiltin` result) | temporary collides with a lifted local | (i) | `FreshIdents ctx p` |
| Cshmgen | `sizeof`/`alignof` "incomplete type" (`Esizeof`, `Ealignof`, pointer `+`/`-`, struct copy, local variable) | incomplete type | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `make_cast` default | cast between non-scalar types | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `make_notbool`/`make_neg`/`make_absfloat`/`make_notint` default | operator on a bad operand type | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `make_binarith`, `make_binarith_int`, `make_shl`, `make_shr` default | bad operand types | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `make_extract_bitfield`, `make_store_bitfield` | bitfield position/width out of carrier | (ii) | composite layout (`Ctypes.field_offset` yields in-range `Bits`); discharged with the other Cshmgen rows: `FrontendOk.cshmgen_ok` proves Cshmgen succeeds under `CsyntaxOk.programOk p` |
| Cshmgen | `make_load` `By_nothing` | load at `void` type | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `make_store` non-`By_value`/`By_copy` | assignment to array/function/void | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `make_field_access` undefined struct/union, missing field, non-composite | bad field access | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `transl_expr` addrof bitfield | `&bitfield` | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `transl_lvalue` other | address/assignment of a non-lvalue | (ii)/(i) | SimplExpr emits lvalue forms where `CWellTyped p` has lvalues; discharged by `FrontendOk.cshmgen_ok` (under `CsyntaxOk.programOk p`) |
| Cshmgen | `transl_arglist` arity | fewer arguments than parameters | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `transl_statement` call of non-function | callee type not `Tfunction`/pointer to it | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `transl_statement` switch on non-integer | | (i) | `CsyntaxOk.programOk p` (done: `FrontendOk.cshmgen_ok`) |
| Cshmgen | `transl_fundef` "wrong external signature" | `ef_sig ef ≠ signature_of_type args res cc` | (i) | `ExtSigs p`: decidable on Csyntax `External` definitions; follows from `CsyntaxOk.programOk p` (`FrontendComplete.extSigs_of_programOk`), so not a separate hypothesis |
| Cminorgen | `transl_function` "stack size exceeded" | addressable locals exceed `Ptrofs.max_unsigned` | (i) | `StackFits p`: aligned sum of all local variable sizes ≤ `Ptrofs.max_unsigned` (sufficient; lifting only removes variables). A genuine resource hypothesis (a function with 2^64 bytes of locals is valid C that Cminorgen must reject); `FrontendForms.cminorgen_succeeds` proves it sufficient, checker `stackFitsB` (`stackFitsB_sound`), run by the frontend corpus test (113/113) |
| Selection | `type_function` (unification/arity failure) | inconsistent Cminor variable types | (ii) | Cshmgen/Cminorgen produce Cminor consistent with Clight types, from `CWellTyped p` (§7.4); the unifier half is proved (`Cminortyping.type_function_complete`: succeeds whenever some environment makes the function `wt_stmt` with parameters at signature types), the Cminorgen typing half is proved from the Clight check `ClightTy.programTy` (`ClightTy.cminor_type_function`); SimplLocals establishes it from `SimplLocalsTy.functionPre` with fresh temporaries (`SimplLocalsTy.cminor_type_function`); SimplExpr establishes `functionPre` from the CompCert C check `CsyntaxTy.programTy` with distinct fresh temporaries (`CsyntaxTy.cminor_type_function`, end to end from CompCert C); the freshness hypothesis follows from `FrontendFresh.FreshIdents` (`CsyntaxTy.transl_program_tempsFresh`) |
| Selection | `sel_stmt` `validate_switch` false (int, long) | switch oracle output rejected | (iii) | proved for the prototype oracle from the source checks: `CsyntaxTy.programTy` checks case labels against the scrutinee's type, the four passes copy them (`CsyntaxTy.cminor_switch_keys`), so every switch of the Cminor program passes `validate_switch` (`Prototype.SwitchValid.frontend_switches_valid`) and `sel_stmt` succeeds on it (`Prototype.SwitchValid.sel_switch_ok`) |
| Selection | `get_helpers` (15 `lookup_helper`s) | missing or shadowed `__compcert_i64_*` declaration | (i) | `HelpersDeclared p`: decidable on Csyntax externals (defmap entries are preserved by the four passes). A genuine source hypothesis: the elaborator (C2C) adds the `__compcert_i64_*` declarations, not the C program; `FrontendHelpers.get_helpers_succeeds` proves it sufficient, checker `helpersDeclaredB` (`helpersDeclaredB_sound`), run by the frontend corpus test (113/113) |
| RTLgen | `transl_exprlist` arity, `update_instr` (loop node), `Slabel` label missing from the reserved map | internal | — | proved unreachable: `RTLgenSucceeds.transl_function_succeeds` (RTLgen succeeds under `FunReady f`; the reserved label nodes are distinct, fresh and only filled by their own `Slabel`) |
| RTLgen | `find_var` unbound variable | variable outside parameters and locals | (ii) | proved: `SelectionReady.rtlgen_succeeds` (Selection introduces no variable; checker `cv`) from Cminor `CmFunReady`, which the frontend establishes (`Prototype.FrontendInputs.cmReadyOut_of_source`): SimplExpr only assigns and reads temporaries it declares (`SimplExprReady.transl_program_ready`), SimplLocals declares the variables it lifts (`SimplLocalsReady`), and Cshmgen and Cminorgen copy them (`CshmgenReady`, `CminorgenReady`) |
| RTLgen | `find_letvar` unbound let variable | `Eletvar` beyond its `Elet`s | (ii) | proved: `SelectionReady.rtlgen_succeeds` (every smart constructor binds its let variables, `cv`; Cminor has none) |
| RTLgen | `transl_exit` wrong exit | exit or jumptable target beyond the enclosing blocks | (ii)/(i) | proved from the source check `SimplExprReady.cxProgramReady` (`break` only inside a loop or switch, `continue` only inside a loop): SimplExpr's loop tests only `break` out of their loop, Cshmgen turns `break`/`continue` into exits to the blocks it wraps around loops and switches (`CshmgenReady`), Cminorgen shifts exits over its switch blocks (`CminorgenReady.shift_exit_lt`, `switch_table_lt`), and Selection's validated switch trees only jump to the table's exits (`validate_switch_acts`). `cxProgramReady` is run by the frontend corpus test (113/113) |
| RTLgen | `Sreturn` mismatch | `return e` in a `void` function | (ii)/(i) | proved from the source check `SimplExprReady.cxProgramReady` (`return e` only when `rettype_of_type fn_return ≠ Xvoid`), carried through the passes with the signature (`Prototype.FrontendInputs.cmReadyOut_of_source`) |
| RTLgen | `convert_builtin_res` `BR_splitlong` | | (ii) | proved: Selection only builds `BR`/`BR_none` (`SelectionReady.sel_builtin_flat`) |
| RTLgen | multiply defined label, `goto` undefined label | duplicate label, `goto` to a missing label | (i) | proved from the source check `SimplExprReady.cxProgramReady` (labels distinct, every `goto` defined): the frontend passes and Selection copy labels and gotos and add none (`SimplExprReady`, `SimplLocalsReady`, `CshmgenReady`, `CminorgenReady`, `SelectionReady.sel_stmt_ready`). A genuine source check (C requires it; the elaborator rejects violations) |

`SelectionPremises` pushed back:

| Premise | Status |
| --- | --- |
| no `Stailcall` | proved: Csharpminor has none, `CminorgenPremises.transl_program_noTailcall` |
| `helper_unique` | from the Csyntax predicate `FrontendHelpers.HelperUnique p` (`selectionPremises_of_source`): each runtime-helper declaration is the one its name maps to. A genuine source hypothesis (a program may redeclare a helper's identifier); checker `helperUniqueB`, run by the frontend corpus test (113/113) |
| helpers not address-taken except as direct callees with the declared signature; `helpers` (the `get_helpers` helpers Selection calls agree with their declarations); `vars` | proved from decidable Csyntax predicates `NoHelperRefs` and `HelperUnique`: `FrontendHelpers.selectionPremises_of_source` (§7.5); checkers `noHelperRefsB` and `helperUniqueB`, run by the frontend corpus test (113/113) |
| builtin calls use the builtin's signature | removed: `sel_stmt` makes a builtin call only when `ef_sig ef = sg`, and otherwise keeps the ordinary call |
| `SwitchOk` | proved for the prototype oracle: `Prototype.selectionForComplete_switchOk` (the jumptable guard is `span < 2^30 - 1`, so `4 * length ≤ Int.max_unsigned`) |

Builtin premise of `pipeline_complete_csyntax`:

| Premise | Status |
| --- | --- |
| `CsyntaxReadyProgram` (`hready`) | (i) a genuine source check, not implied by `programOk`/`programTy`: it asks that each builtin and inlined external call match the x86 builtin table (operand shapes against `builtin_constraints`, simple results, signature classes of named builtins, arities), which C typing does not see. Checker `csyntaxReadyB` (`csyntaxReady_of_check`), run by the frontend corpus test (113/113) and by `AllocationReport` |


Remaining non-allocator premises of `pipeline_complete_csyntax` / `pipeline_complete_source` (audit, 2026-12-12; (i) derivable from the existing source checks, (ii) a genuine C-source property with an executable checker, (iii) a resource or oracle hypothesis):

| Premise | Class | Status |
| --- | --- | --- |
| `SelectionPremises (selectionForComplete cfg) p3` (`hsel`) | (i)/(ii)/(iii) | discharged in `pipeline_complete_source`: `frontend_inputs` derives it (`FrontendHelpers.selectionPremises_of_source_prototype`). Its parts: no `Stailcall` (i), proved; helper premises from the source checks `NoHelperRefs` and `HelperUnique` (ii), checkers `noHelperRefsB`/`helperUniqueB` run by the frontend corpus test (113/113); `SwitchOk` (iii) is a property of the switch oracle, proved for the prototype oracle (`selectionForComplete_switchOk`) |
| `VariadicNoinline inlineCfg src` (`hvar`) | (iii) | an oracle hypothesis on the inlining configuration: every variadic internal function has inline status `noinline`. Upstream `C2C` sets this (`fd_vararg`, CompCert PR#15) and the bridge passes `C2C.atom_inline` through as `inlineStatus`, so it constrains the bridge-supplied `inlineCfg`, not the C program. Checker `variadicNoinlineB` (`variadicNoinline_of_check`), `AllocationReport` field `variadicNoinline` (7,849/7,849) |
| `basesReadyB f env` for `type_function f = .OK env` (`hbases`) | (i) in principle; kept as a stated hypothesis | not a C-source property: `BA_addptr (BA r) _` is built only by Selection's `builtin_arg_addr` (`Aindexed n` on a pointer-valued base expression), so `r` holds a pointer. Principal typing is proved (`BuiltinBasesPrincipal.basesReady_of_typing`): it suffices that some well-typing gives the bases an integer class. Scoped (2026-12-12) whether the weaker invariant "each pass leaves a `BA_addptr` base register unchanged or renames it consistently" gives a short proof: the RTL passes do satisfy it (Constprop's `builtin_arg_reduction` and CSE keep the base register or replace the whole `BA r` by a constant; Inlining renames), but it does not suffice alone, because neither RTL typing nor CminorSel typing (`wt_BA_addptr` takes any `t1`) constrains the base. The integer class must come from the base's defining instruction, so a proof needs a typing invariant from Selection (strengthen `wt_barg` and `Selectiontyping`), through RTLgen's register typing (`RTLgentyping`), and through each pass's well-typing witness (Inlining's combined environment). That is well beyond a few hundred lines. Checker `basesReadyB` (`basesReady_of_check`), `AllocationReport` field `builtinBasesOK` (7,849/7,849) |
| `rtlPrefix cfg inlineCfg src = .OK q` (`hq`) | (iii), one (ii) site | the failure sites of the passes before allocation: Tailcall, Renumber and Constprop are total; Inlining fails only when the inlined stack frame reaches `Ptrofs.max_unsigned` ("stack too big", a resource bound like `StackFits`); CSE, Deadcode and Unusedglob fail only when their fixpoint (`Kildall` / `PrimIter.iterate`, bounded by `num_iterations`) runs out of iterations (resource). The one non-resource site is Unusedglob's "reference to undefined global", kept as a stated hypothesis: every global the RTL code, a variable initialiser or `prog_public` references must be defined or declared. It holds for C (every identifier used is declared; Selection's runtime helpers by `HelpersDeclared`), and its source form is the executable check `GlobalsDeclared.globalsDeclaredB` (free variables, `Init_addrof` symbols and public names defined or `main`), run by the frontend corpus test (113/113). It is not carried through the passes: Constprop invents `Oaddrsymbol`/`Aglobal` symbols from value-analysis approximations (`Ptr (Gl id _)`), so a proof would need a symbol-support invariant over all of ValueDomain/ValueAOp; judged not worth it for a pre-allocation premise. Exercised by the pipeline on every corpus unit (all units pass) |

## Integration 4 (2026-12-12)

Branch `integration-4` merges the track tips alloc-termination `ffce4a2`,
alloc-validator-spec `bec3011`, alloc-emission `0c57f20`, alloc-asmgen
`e64cd7c` (not `ad857b0`, see below), alloc-final `2da8343`, alloc-entry
`a13c47a`, alloc-frontend `a61944b`, alloc-frontend-small `78ad305` and
alloc-colorability `365d769`. alloc-upstream-fixes has no commits beyond
`allocator-completeness`. Integration changes: the spill proofs of the other
tracks (SlotShape, SpillShape, SpillingWF, ShapeMatching, NoFP0, BuiltinFacts,
SpillLiveness) follow the inline-asm reload change and the saved annotation
results; EntryConflicts and EntryShapes use the premise-free colouring facts;
`EmitReady.lean` is new (below).

The structural rows of tables (ii)–(iv) are discharged by
`allocate_errors_only` (`ErrorsOnly.lean`, from `buildXTL_spec`,
`insertSpills_spec`, `neededSpills_outcome`, `emitLTL_outcome` and
`SpillLoop.allocationRounds_retry`) under `¬ win64`, `reservedWellFormed`,
`wt_function` and `asmFits`. The emitter's semantic rows are discharged by
`LTLReady.emitLTL_ready` (class respect, emitter edges, `neededSpills`
readiness). Its colouring premise, slot separation in every spill round, is
now proved: `EmitReady.coloringFacts` combines the validator track's slot
block structure (`SlotBuild.buildXTL_slot`, `SlotShape.dce_slot`,
`SlotShape.insertSpills_slot`, `SlotSeparation.slotEdgesSeparated_of`) with
the termination track's round facts. So `EmitReady.allocate_errors_colour`
says that on well-typed input `allocate` fails only with `colorMessages`, and
`EmitReady.emissionObligation` proves `RegallocComplete.EmissionObligation`.

### Premises of `regalloc_complete` and `pipeline_complete`

Corpus: the small tests at O0 and O2: 213 sources compile at each level (426 units), 7,849 functions
(`tests/allocator/asmgen_ready.py`, report fields in parentheses). Six
sources stop in the frontend at both levels: abi/layout.c, abi/staticlayout.c,
builtins-aarch64.c, builtins-powerpc.c, extasm.c and funct1.c.

| Premise | Theorem | Checker | Corpus | Status |
| --- | --- | --- | --- | --- |
| `win64 cfg = false` | both | configuration | driver configurations | hypothesis (the driver's are proved, `regalloc_complete_driver`) |
| `reservedAdmissible context` | both | `reservedWellFormed`, run by `allocate` | default context | hypothesis (default proved, `regalloc_complete_driver`) |
| `∃ env, wt_function cfg f env` | `regalloc_complete` | `RTLtyping.type_function` (complete: `type_function_complete`) | 7,849/7,849 | discharged in `pipeline_complete` (`rtlPrefix_wt_of_agree_discharged`) |
| `builtinFitsStrict context env f` | both | `builtinOverflow`, run by `allocate` (`allocate_requires_builtinFits`), checks the weaker `builtinFits` (`builtinFits_of_strict`) | 7,849/7,849 | hypothesis; necessary except for the gap "inline asm clobbering ST0 at full float demand" (below) |
| `Obligations.degenerate` | both | `tests/allocator/demand.py` (`initialCore`) | max `initialCore` 0 over 9,259 rounds (small tests O0+O2, track (B) on `2084017`) | proved from `hall : D1Kinds.D1For (fun _ => True)` (`RoundDegenerate.obligations`, track (B), a241bcc); colourability follows (`SpillPickProof.findColoring_ok_of_degenerate`). Open D1 kinds: `IsMove` (aa078b6) and `IsBuiltin` (a29a / a06153c) |
| `EmissionObligation` | both | — | — | proved (`EmitReady.emissionObligation`; no longer an `Obligations` field) |
| `BudgetObligation` (was `Obligations.budget`, `OpenBudget`) | both | `checkAllocation` (`budgetProblems`), `monotonicityProbe` (`monotonicityProblems`) | 0/7,849 problems each | proved: `BudgetAssembly.budget_obligation` (formerly `budget_of_open`), with `keys`, `callKeys`, `debugKeys` (`DebugKeysProof.debugKeys`) and `slotFlow` (`SlotFlowBuild.slotFlow`) all proved, so `OpenBudget` is removed. History: `pairs`, `split_long`, `xtl_edge` (`XTLEdge.xtl_edge`), the shape fields from `ShapeProof.Premises` with `MoveSideFacts` proved (`IncomingProof`, `TempsDeadProof`, `DstsNodupProof`), `move` (`MoveBlock.move_ok`). `ShapeKeys` and `CallKeys` are `KeyFinish.shapeKeys_of` / `callKeys_of` from the proved key-trace premises (`RootDefs`, `DefChains`, `DefWebs`, `StartChains`, `ClobberDead`, `Terminal`, `KilledDead`, `CallShapes`, and `CoreFacts` from `CoreFactsProof.coreArgs` and `LiveDestProof.liveDest`); `BudgetAssembly.keysFit` proves `KeysFit` from `SlotFlowBuild.slotFlow`, `KeyTypesShapes.terminalAll` and `KeyTypesEnd.endTypedAll`); `MoveKeys` is `MoveKeysProof.moveKeys_of` with `MoveRootsProof.moveRoots` and `MoveChainProof.moveChain` proved |
| entry condition | both | — | — | proved (`EntryShapes.entry_obligation` from E1 `entryBlockFacts`, E4 `EntryLiveRoots.entryLiveRootsFacts`, E7 `entryLayoutFacts`); no longer a premise |
| `wt_program cfg src` | `pipeline_complete` | `type_function` per function | 7,849/7,849 | discharged from Cminor under `SelectionPremises` (`selection_rtlgen_wt`, used by `pipeline_complete_csyntax`) |
| `RuntimeCallsAgree src` | `pipeline_complete` | — | — | discharged with the previous row |
| `rtlPrefix cfg inlineCfg src = .OK q` | `pipeline_complete` | the passes | all units | hypothesis (pass success) |
| `AsmgenObligation.bridge` | `pipeline_complete` | `asmProgramCompatible` (`bridgeCompatible`) | 7,849/7,849 | proved from `CsyntaxReadyProgram`, `VariadicNoinline` and `basesReadyB` (`AsmgenComplete.bridge_of_ready`); those are premises of `pipeline_complete_csyntax`: `csyntaxReady`, `variadicNoinline`, `builtinBasesOK` each 7,849/7,849 |
| `AsmgenObligation.functionHyps` | `pipeline_complete` | `ready` from `AsmgenFinal.regalloc_asmgenReady` under `ReadyPremises`; `FunctionPremises`: enumeration (`enumerateOK`), `FrameFits` (`frameFits`), `CodeFits` (`codeFits`), `AsmgenComplete.functionPremises_of_checks` | 7,849/7,849 each | `ready` proved from `ReadyPremises`, both of whose fields are proved on the Csyntax path: `supported` (`rtlSupported_of_csyntax`) and `noAny32` (`NoAny32Pipeline.pipeline_noAny32`); `ParmovesShared` is no longer needed (`5de04b7`). `FunctionPremises` are executable checks: enumeration is the Linearize oracle, `FrameFits` and `CodeFits` resource limits |
| `SelectionPremises`, frontend success | `pipeline_complete_csyntax` | §7 predicates (`cminorReady`, `cminorOK`) | 7,849/7,849 | partly discharged (§7). `Prototype.FrontendSuccess.frontend_succeeds_source`: SimplExpr through Selection succeed from the source checks alone. Success of SimplLocals, Cshmgen, Cminorgen and Selection (prototype oracle) is proved from SimplExpr success and the source checks `programOk`, `programTy`, `FreshIdents`, `StackFits`, `HelpersDeclared` (`Prototype.FrontendSuccess.frontend_succeeds`; Selection's failure sites are `get_helpers`, `type_function` and `validate_switch` only, `sel_program_succeeds`). Composed with RTLgen and `SelectionPremises`: `Prototype.FrontendInputs.frontend_inputs` derives `h0`–`h5` and `hsel` from `programOk`, `programTy`, `FreshIdents`, `StackFits`, `HelpersDeclared`, `NoHelperRefs`, `HelperUnique` and `cxProgramReady` (which gives the Cminor premise `CmReadyOut`, RTLgen's `FunReady` before Selection, through the four frontend passes: `cmReadyOut_of_source`); `pipeline_complete_source` is the end-to-end corollary, adding the source check `CsyntaxReadyProgram` |

### Counterexamples kept as hypotheses

- **Split-long builtin result.** An RTL `Ibuiltin` with a `BR_splitlong` result is
  well typed (`type_builtin_res` only checks the result type is `Tint`) and the
  allocator accepts it, but the validator's `remove_equations_builtin_res`
  rejects every RTL `BR_splitlong` result, as upstream does. No allocation can
  pass `check_function`, so `regalloc_complete` assumes `SimpleBuiltins f`
  (allocator test `splitlongResult`).

### Counterexamples found and fixed

- **Annotation result on the stack.** An `EF_annot`/`EF_debug` builtin whose
  result variable was spilled was emitted with a stack result, but LTL
  builtin results must be registers. `requiresRegister` now covers
  annotation and debug results, so `spillInstruction` saves them through a
  temporary (`d27d668`). No assembly change on the corpus.
- **Inline-asm shared reload.** A reload temporary reused across several
  inline-asm statements could meet the union of their clobber sets, which may
  cover the whole class, so the unspillable temporary had no register
  (`tests/allocator/demand/asm_branches.c`). Inline asm now reloads its
  operands afresh (`9d4b187`); every unspillable range stays one node during
  coalescing (`c193621`). No assembly change on the corpus at O0 or O2.
- **E1 entry reload/spill shape.** A spill round can rewrite the entry move of
  a stack-passed parameter whose root is coloured to the stack into
  `[reload s t, spill t d]` through a fresh temporary, so the entry obligation
  is stated over the spill round's rewriting (`EntryPremises`, `e1e6e6b`).
- **Parallel-move save slot.** A float temporary saved during a parallel move
  could hold a `Tsingle` value, which a `Tfloat` slot does not admit, so the
  validator rejected the moves. Saves now use `Tany64` (`db9a2c0`; `allocate`
  cannot reach the save path). Open consequence: `alloc-asmgen`'s
  `AsmgenEmission.lean` (`ad857b0`) needs the saved slot's class to equal the
  register's. With `Tany64`, a pending stack-to-stack move from the saved slot
  picks the integer temporary (`locationClass` of `Tany64` is 0) even for a
  float value, and `Lsetstack` of an integer register into a `Tfloat` slot is
  not Asmgen-ready. So `ad857b0` was not merged in integration 4; fixed since
  (`e0e3d11`, `baeb110`, `419f2fc`; integration 5 below).
- Also found: `reloadValue` reused an equation regardless of register class;
  it now requires the temporary's class to match (`a298a9a`, no assembly
  change).

Checks on the tip (§6): `lake build`, `allocatorTests`, NoSorry (306
modules), Trust (327 reports, only `propext`, `Classical.choice`,
`Quot.sound`), RuntimeHelpers/TargetHeader/CodecDecoding/CSESignature/
ConstpropLea32, `test_interchange.py`, `test_optimization.py`,
`test_frontend_checker.py` and `compare.py` all pass. Small tests O0 and O2:
139 pass, 0 fail, 9 excluded. Assembly is byte-identical to
`allocator-completeness` at O0 and O2 (486 `.s` files each, same artifact
paths).

## Integration 5 (2026-12-12)

Branch `integration-5` merges, off `cd9ab9f`, alloc-upstream-fixes `5b59953`,
alloc-frontend `5eb91a6`, alloc-frontend-small `e38c802`, alloc-entry
`2259288`, alloc-emission `f795c3d`, alloc-shapes `fee8622`, alloc-final
`69a9b93` (contained in the others), alloc-asmgen `98e3dad` (now including
`ad857b0`), alloc-colorability `62372b4` and alloc-webs `70726f8`. No commit
is excluded. Merge glue: `MoveSideProof` and `EntryShapes` call the
premise-free `trace_extra`/`trace_coloring`; `AsmgenSpill` and
`EntryLiveRoots` are imported from the library root (they were not imported
on their branches); Trust.lean imports `SelectBoundProof`, whose two
`#print axioms` lines had failed silently. The CI Trust step now fails on Lean
errors, requires one report per `#print axioms` line and handles primed names
(`tests/prototype/check_trust.py`).

Two upstream fixes change code: no tail calls across different
`cc_structret` conventions (`6ab8694`, CompCert #609) and normalisation of
`_Bool` call results (`243d6b7`, #612). Small-test assembly is still
byte-identical to `cd9ab9f` at O0 and O2.

The premises table above is current for integration 5, with one new row
(`Obligations.entryLiveRoots`). Corpus counts are unchanged: 7,849 functions,
all report fields true, 0 budget and 0 monotonicity problems.

### Counterexamples (integration 5)

- **DefWebs (pre-definition form).** In `ShapeWebs`' first statement, a
  variable live into a covered block whose holds include the key of the
  block's result is redefined only by the block's `op`/`load`. A both-spilled
  move's reload temporary holds two keys and stays live across a redefinition
  of the first, so the statement fails (`tests/allocator/webs/Probe.lean`,
  `prog 15 2 false`). It was restated at block ends (`6653180`).
- **DefWebs (block-end form) and `annotationOk`.** A both-spilled copy
  `r2 = r1` leaves a reload temporary holding keys 1 and 2; the redefinition
  `r1 = 8` is dead and removed, so nothing filtered key 1, and the temporary
  stays live for the reuse by a later store. The validator accepts the
  allocation, but the restated `DefWebs` and the annotation check fail
  (`deadCounterexample`, `75937bd`). Fixed in the annotation: block ends drop
  from non-root variables the keys of RTL definitions the block no longer
  realises (`holdsClose`, `a58d5d5`); `DefWebs` is stated over these
  filtered holds (`69a9b93`).
- **Parallel-move copy temporary class.** A stack-to-stack copy out of a
  `Tany64` save slot used the integer temporary even for a saved float,
  emitting `Lsetstack` of an integer register into a `Tfloat` slot (the
  integration-4 finding). `copyTemp` now takes the destination's class for a
  `Tany64` source (`e0e3d11`, regression `testParallelSaveCopyClass`).
- **Parallel-move cycle temporary class.** Breaking a cycle at a `Tany64`
  slot holding a float picked the temporary by the slot's class (integer).
  The cycle-break temporary is now chosen by `copyTemp` (`baeb110`), then by
  `cycleTemp`, the class of a pending destination that is not itself a
  `Tany64` slot (`419f2fc`). `AsmgenEmission` takes the `Shared` resolver
  premise for it (`a9450cf`).
- **Mixed-class slot type.** A two-address preference can coalesce a `Tlong`
  source with its `Tint` result; the class's stack slot had the root's type.
  A class whose members' types differ now gets a `Tany64` slot (`72fe296`,
  regression `testMixedSlots`); `ColourTypes.findColoring_slotType` states the
  slot types.

Checks on the tip (§6): `lake build`, `allocatorTests`, NoSorry, Trust (394
reports for 394 `#print axioms` lines, only `propext`, `Classical.choice`,
`Quot.sound`), RuntimeHelpers/TargetHeader/CodecDecoding/CSESignature/
ConstpropLea32, `test_interchange.py`, `test_optimization.py`,
`test_frontend_checker.py`, `test_frontend_premises.py` and `compare.py` all
pass. Small tests O0 and O2: 139 pass, 0 fail, 9 excluded (one O2 run had a
transient reference-side link failure on `spass`; the rerun was clean). Assembly is
byte-identical to `cd9ab9f` at O0 and O2 (486 `.s` files each, same artifact
paths).

## Integration 6 (2026-12-12)

Branch `integration-6` merges alloc-final `5351b9e` into `951ad8c`, then
alloc-final `f6e29ee` (alloc-frontend `57ba99a`). alloc-final contains
alloc-colorability through `89835c0`/`1f2bd37`, alloc-degenerate `2084017`,
alloc-entry `dcabfe0`, alloc-asmgen `c7601bf`, alloc-webs `1787d5e`,
function-premises, upstream-fixes, frontend and frontend-small. Conflicts with
the round-5 glue were resolved by union (imports, Trust.lean, LICENSE); in
EntryShapes alloc-final's `trace_*_of C.ok C.slot` forms were taken, since the
merged TraceConflicts only has those; and in COMPLETENESS.md the newer rows
were kept. No other glue was needed.

### Premises

`regalloc_complete cfg context f`:

* `win64 cfg = false`;
* `reservedAdmissible context`;
* `∃ env, wt_function cfg f env`;
* `builtinFitsStrict context env f` for the inferred `env` (widened from
  `asmFits`, then strengthened to count `FP0`, see below);
* `O : Obligations cfg context f`, with fields `degenerate` and `budget`
  (`OpenBudget`). (Since alloc-webs `slotFlow`, only `degenerate`: see the
  last section.)

`AsmgenComplete.pipeline_complete_csyntax` additionally takes the frontend and
pass results `h0`–`h5`, `hq`; `CsyntaxReadyProgram` (`hready`);
`VariadicNoinline` (`hvar`); `SelectionPremises` (`hsel`); `basesReadyB` of
each function reaching allocation (`hbases`); `inlineAsmFits` and `Obligations`
of each function reaching allocation; `OpenReady` (`noAny32`, `shared`) of each
such function (`RTLSupported` is now proved, `rtlSupported_of_csyntax`); and
`FunctionPremises` of each allocated function.
`Prototype.FrontendInputs.pipeline_complete_source` derives `h0`–`h5` and
`hsel` from source checks. Its Cminor premise `CmReadyOut` is replaced by the
source check `SimplExprReady.cxProgramReady` (`57ba99a`; `cmReadyOut_of_source`
through SimplExpr, SimplLocals, Cshmgen and Cminorgen; run by the frontend
corpus test).

### Open fields and owners

| Field | Statement | Owner |
| --- | --- | --- |
| `Obligations.degenerate` | `Degenerate.Degenerate` of every round's interference graph | a241bcc (track (B)); false for the current allocator (`Jump.lean` below) |
| `OpenBudget.keys` | `ShapeKeys` | alloc-shapes (aad2534, `KeyTraceProof`) |
| `OpenBudget.callKeys` | `CallPremises.CallKeys` | alloc-shapes (aad2534, `KeyTraceProof`) |
| `OpenBudget.slotFlow` | `KeyTypesStart.SlotFlowAll` under `SimpleBuiltins` | proved since (`SlotFlowBuild.slotFlow`, alloc-webs); `OpenBudget` removed |
| `OpenReady.noAny32` | `AsmgenNoAny32.NoAny32` | a06153c |
| `OpenReady.shared` | `AsmgenFinal.ParmovesShared` | ac1c75 (alloc-parmove; false in general, below) |
| `FunctionPremises` | enumeration, `FrameFits`, `CodeFits` (checks `enumerateB`, `frameB`, `codeB`) | alloc-function-premises; corpus 7,849/7,849 each (`enumerateOK`, `frameFits`, `codeFits`; largest frame 2,144, code 3,267) |

Rows proved this round: colourability under `Degenerate` (spill step picks a
spillable node, `1f2bd37`); emission (no longer an `Obligations` field); the
entry condition including E4 (`EntryLiveRoots.entryLiveRootsFacts`);
`xtl_edge`, `move` (from `moveKeys`), `TempsDead`, `DstsNodup` and
`IncomingFacts`, so `MoveSideFacts` is proved; `AsmgenReady` of the allocated
function from `ReadyPremises` (`AsmgenFinal.regalloc_asmgenReady`);
`RTLSupported` on the Csyntax path; `CmReadyOut` from `cxProgramReady`.

### Counterexamples (integration 6)

- **Many-argument builtins.** `asmFits` bounded only inline assembly, but
  every builtin other than annotations and debug needs its register
  parameters in machine registers. A well-typed `EF_builtin`/`EF_external`
  with more spilled arguments than the class pool left an unspillable reload
  temporary without a register. The premise is widened to `builtinFits`:
  `max(distinct argument registers, distinct result registers) + |destroyed ∩
  pool| ≤ |pool|` for each such builtin (`2084017`, regression
  `testBuiltinFits`). Related: `EF_vstore`/`EF_memcpy` results with an
  arbitrary live range are now spillable (`72773ea`, `testVstoreResults`).
- **Pinned builtin operands.** `builtinConstraints` pins operand positions
  to machine registers whatever the RTL type (an `EF_builtin` signature is
  arbitrary). `__builtin_addl` with four float operands at its pinned
  positions and 15 spilled integer operands passed `builtinFits`, yet the
  first reload temporary had 18 class-0 competitors. `builtinDemand` now
  counts pinned positions by their pinned pool register (`operandDemand`,
  `f513c0e`, regression `testPinnedDemand`); .s byte-identical on the corpus.
- **Inline asm clobbering ST0 at full float demand** (gap of the premise).
  `"ST0"` names `FP0`, an unreserved class-1 register outside the pool, so
  `builtinFits`' clobber count `|destroyed ∩ pool|` misses it, while
  `Degenerate` counts it among an operand reload temporary's competitors:
  16 spilled float operands and an `"ST0"` clobber give 16 competitors
  against 16 registers. `allocate` compiles it today (`testST0Gap`), so the
  runtime check is unchanged; the premise is `builtinFitsStrict`
  (`BuiltinFitsStrict.lean`: clobbers counted over all unreserved registers
  of the class), which implies `builtinFits` and excludes exactly such
  statements. `inlineAsmFits` is strengthened the same way, so
  `builtinFitsStrict_of_ready` gives the strict form on the pipeline.
- **The `Shared` parmove gap.** `ParmovesShared` asks that moves out of one
  `Tany64` slot agree on the class of their other destinations, so one cycle
  temporary suits all. Two coalesced copy sources of different classes can
  share a `Tany64` colour slot that feeds both a float and an integer
  register inside a cycle; no single register temporary suits both, so the
  premise fails. alloc-parmove `5de04b7` (not merged here) breaks such a
  cycle by saving the slot to a fresh `Tany64` save slot and drops `Shared`
  (regression `testParallelCycleAnyMixed`).
- **`Jump.lean` against `Degenerate`.** Two reload temporaries live into the
  arms of a jumptable, each arm reloading a function pointer next to them and
  reusing it as a call target. Cross-block equation reuse makes the targets
  unspillable nodes with the six argument registers and `AX` as neighbours.
  With 6 reserved registers the second round has an unspillable core of 8
  (6 arms), 10, 12 and 14 (8, 10, 12 arms); the worklist picks an unspillable
  node, and allocation still succeeds optimistically. So `Degenerate` is false
  for the current allocator, and no global rank repairs it. Two allocator
  options remove the cores: chains only (option 1, 22 source/level pairs of
  assembly change) or fresh call-target reloads (option 2a, no corpus
  change). Option 2a has since landed on alloc-degenerate (`d98d688`: equations
  are cleared before the call/tailcall target reload; 0 corpus `.s` diffs),
  which is not merged here.

### Checks

Checks on the tip (§6): `lake build`, `allocatorTests`, NoSorry, Trust via
`check_trust.py` (441 reports for 441 `#print axioms` lines, only `propext`,
`Classical.choice`, `Quot.sound`), RuntimeHelpers/TargetHeader/CodecDecoding/
CSESignature/ConstpropLea32, `test_interchange.py`, `test_optimization.py`,
`test_frontend_checker.py`, `test_frontend_premises.py` and `compare.py` all
pass. Small tests O0 and O2: 139 pass, 0 fail, 9 excluded. Assembly is
byte-identical to `951ad8c` at O0 and O2 (486 `.s` files each, both runs at the
same artifact paths; a comparison against round-5 artifacts at other paths
shows 55/54 files differing only in the order of `__FILE__` string literals,
whose contents are the paths). Corpus report: 438 entries, 426 units, 7,849
functions, every field 7,849/7,849 (including `enumerateOK`, `frameFits`,
`codeFits`), 0 budget and 0 monotonicity problems, at most 5 rounds; the same
six sources stop in the frontend.

## Integration 7 (2026-12-12)

Branch `integration-7` merges alloc-final `6bf478c` into `3a9c134`, with no
conflicts and no glue. alloc-final adds fresh call-target reloads (`d98d688`,
option 2a), the parmove resolver's `Tany64` cycle save slots (`5de04b7`,
`1e2b006`, via alloc-asmgen `f82f4ac`), `pipeline_noAny32` (`99c6541`), and
the emission merge `d2fd1e5` (OperandChainsProof adapted to the new equation
clears).

### Premises

`regalloc_complete cfg context f`: `win64 cfg = false`;
`reservedAdmissible context`; `∃ env, wt_function cfg f env`;
`builtinFits context env f` for the inferred `env`; `O : Obligations cfg
context f` (`degenerate`, `budget : OpenBudget`).

`AsmgenComplete.pipeline_complete_csyntax`: the pass results `h0`–`h5`, `hq`;
`CsyntaxReadyProgram` (`hready`, whose `SigReady` now also rejects an
`Xany32` builtin result); the Csyntax checks `programOk` (`hok`),
`programTy` (`hty`) and `FreshIdents` (`hfi`), from which
`pipeline_noAny32` derives `NoAny32`; `VariadicNoinline` (`hvar`);
`SelectionPremises` (`hsel`); `basesReadyB` of each function reaching
allocation (`hbases`); `win64 cfg = false`; `reservedAdmissible context`;
`builtinFits` and `Obligations` of each function reaching allocation; and
`FunctionPremises` of each allocated function (`hfun`). `OpenReady` is gone:
`RTLSupported` and `NoAny32` are proved, and `ParmovesShared` is no longer a
premise.

`Prototype.FrontendInputs.pipeline_complete_source`: the source checks
`programOk`, `programTy`, `FreshIdents`, `StackFits`, `HelpersDeclared`,
`NoHelperRefs`, `HelperUnique`, `cxProgramReady` and `CsyntaxReadyProgram`;
then, for the RTL program `q` that `rtlPrefix` produces, `VariadicNoinline`,
`basesReadyB`, `win64 cfg = false`, `reservedAdmissible`, `builtinFits`,
`Obligations` and `FunctionPremises`. The non-allocator premises are audited
in the §7 table above.

### Open fields and owners

| Field | Statement | Owner |
| --- | --- | --- |
| `Obligations.degenerate` | `Degenerate.Degenerate` of every round's interference graph | a241bcc (track (B)) |
| `OpenBudget.keys` | `ShapeKeys` | aad2534 (alloc-shapes, `KeyTraceProof`) |
| `OpenBudget.callKeys` | `CallPremises.CallKeys` | aad2534 (alloc-shapes) |
| `OpenBudget.moveKeys` | `MoveBlock.MoveKeys` | aa078b6 (alloc-emission) |

`FunctionPremises` (enumeration, `FrameFits`, `CodeFits`) stays a premise:
these are executable checks, an oracle and resource limits, 7,849/7,849 on the
corpus.

### Counterexamples fixed (integration 7)

- **The `Shared` parmove gap** (integration 6) is fixed. The resolver breaks a
  cycle at a `Tany64` slot by saving it to a fresh `Tany64` save slot
  (`anySaveCode`), so no register temporary must suit both a float and an
  integer destination (`5de04b7`, regression `testParallelCycleAnyMixed`).
  `cycleTemp` lost its dead `Tany64` branch (`1e2b006`). `ParmovesShared` is
  no longer a premise.
- **`Jump.lean` against `Degenerate`** (integration 6) is fixed by option 2a.
  `spillInstruction` clears the reload equations before reloading a call or
  tailcall target, so a target is never reused across the argument parallel
  move (`d98d688`). Regression `testFreshCallTargets` covers `jumpArms` with 6,
  8 and 12 arms, a depth-3 cond tree with a call and with a tailcall, and
  jumptables with 8 and 12 arms, all with 6 reserved registers. Each case must
  allocate, validate and have an empty unspillable core in every round.
  `testBuiltinCross` covers an equation crossing a builtin whose spilled
  arguments fill the register file. 0 corpus `.s` diffs.
- **`NoAny32`: an `Xany32` builtin result.** A CompCert C builtin evaluated
  for its effects has an unchecked result type, and RTLgen gives it a fresh
  result register when that type is not `Xvoid`. So
  `Sdo (Ebuiltin (EF_inline_asm "" {[], Xany32}) [] Enil Tvoid)` passes every
  other source check, but `type_function` types a register `Tany32`. The
  source check `BuiltinReadiness.SigReady` now also requires a builtin's
  declared result type not to be `Xany32` (the old check is `SigClassReady`).
  It is part of `csyntaxReadyB`, which the frontend corpus test runs. With it,
  `NoAny32Pipeline.pipeline_noAny32` proves `NoAny32` for every function
  reaching allocation (`99c6541`, groundwork `0bb826d`).

### Checks

Checks on the tip (§6): `lake build`, `allocatorTests`, NoSorry, Trust via
`check_trust.py` (457 reports for 457 `#print axioms` lines, only `propext`,
`Classical.choice`, `Quot.sound`), RuntimeHelpers/TargetHeader/CodecDecoding/
CSESignature/ConstpropLea32, `test_interchange.py`, `test_optimization.py`,
`test_frontend_checker.py`, `test_frontend_premises.py` and `compare.py` all
pass. Small tests O0 and O2: 139 pass, 0 fail, 9 excluded. Assembly is
byte-identical to `3a9c134` at O0 and O2 (486 `.s` files each, both at the same
artifact paths). Corpus report: 438 entries, 426 units, 7,849 functions, every
field 7,849/7,849, 0 budget and 0 monotonicity problems, at most 5 rounds; the
same six sources stop in the frontend.

## Integration 8 (2026-12-12)

Branch `integration-8` merges alloc-final `e14cd79` into `b098295` as one merge
commit, with no conflicts and no glue. Since integration 7, alloc-final adds:

- **D2 clears** (`d6bd3a6`, via alloc-degenerate). `spillInstruction` clears the
  reload equations around `memcpy` (as around inline assembly,
  `clearsAroundBuiltin`) and around a move into a machine register other than
  `AX`, `CX` and `DX`. So a crossing temporary's register neighbours are among
  `{AX, CX, DX}`, the (D2) case of `DegenerateProof`. Proofs that destructure
  `spillInstruction` were adapted to the new move branch.
- **`.spill` liveness** (`e978943`, option (f)). In `Analyses`, `liveBefore` of
  a `.spill` always reads its source (`SpillLiveness` and `MoveStep` adapted).
- **MemberOrigin** (`f1ce026`, I4–I6). I6: original instructions mention only
  original variables (`origVars`), and every machine register's variable is
  original (`machine_lt`). I5: an unspillable variable of a spill round is
  fresh or the scratch of an original parallel move (`unsp_origin`). I4: a
  parallel move's scratch is local to its expansion's window (`scratch_local`).
- **Key trace.** `MoveRootsProof.moveRoots` and `MoveChainProof.moveChain`
  (`5bec5fd`, `e04cf64`), so `MoveKeys` needs only `KeysFit`.
  `CoreFactsProof.coreArgs` (`211f073`) proves the argument part of
  `CoreFacts`, leaving `LiveDest`. `KilledDeadProof.killedDead` (`4249ba6`) and
  `CallShapesProof.callShapes` (`c228c55`) are proved with no premises.

### Premises

`regalloc_complete cfg context f`: `win64 cfg = false`;
`reservedAdmissible context`; `∃ env, wt_function cfg f env`;
`builtinFits context env f` for the inferred `env`;
`KeyFinish.SimpleBuiltins f` (no `BR_splitlong` builtin result); `O :
Obligations cfg context f` (`degenerate`, `budget : OpenBudget`).

`AsmgenComplete.pipeline_complete_csyntax`: as in integration 7, except that
`builtinFits` is replaced by `BuiltinFitsPipeline.inlineAsmFits`, and
`SimpleBuiltins` is derived (`simpleBuiltins_of_shapes`). Premises: `h0`–`h5`, `hq`,
`CsyntaxReadyProgram`, `programOk`, `programTy`, `FreshIdents`,
`VariadicNoinline`, `SelectionPremises`, `basesReadyB`, `win64 cfg = false`,
`reservedAdmissible`, `inlineAsmFits` and `Obligations` of each function
reaching allocation, and `FunctionPremises` of each allocated function.

### Open fields and owners

| Field | Statement | Owner |
| --- | --- | --- |
| `Obligations.degenerate` | `Degenerate.Degenerate` of every round's interference graph | a241bcc (track (B)) |
| `OpenBudget.liveDest` | `CoreFactsProof.LiveDest` | aa078b6 |
| `OpenBudget.keysFit` | `KeyFinish.KeysFit` | ac1c75 (alloc-keytypes) |
| `OpenBudget.debugKeys` | `KeyFinish.DebugKeys` | aad2534 (alloc-shapes) |

`killedDead` and `callShapes`, open on alloc-final since integration 7, are
now proved.
The remaining track (B) obligations behind `degenerate` are N/`hbound`,
`hirr`, `hK`, D1, D2 and `LiveReaders`.

`FunctionPremises` (enumeration, `FrameFits`, `CodeFits`) stays a premise.

### Checks

Checks on the tip (§6): `lake build`, `lake build
CompCert4Lean.Allocator.EntryBlockProof`, `allocatorTests`, NoSorry (121,436
declarations across 409 modules), Trust via `check_trust.py` (522 reports for
522 `#print axioms` lines, only `propext`, `Classical.choice`, `Quot.sound`),
RuntimeHelpers/TargetHeader/CodecDecoding/CSESignature/ConstpropLea32,
`test_interchange.py`, `test_optimization.py`, `test_frontend_checker.py`,
`test_frontend_premises.py` and `compare.py` all pass. No `sorry` or `admit`
in tracked sources (the one textual hit is the word "admit" in a docstring,
`AllocationMonotone.lean:863`). Small tests O0 and O2: 139 pass, 0 fail, 9
excluded. Assembly is byte-identical to `b098295` at O0 and O2 (486 `.s` files
each, compared with the worktree paths normalised), so the D2 clears and the
`.spill` liveness change do not alter any corpus output. Corpus report: 438
entries, 426 units, 7,849 functions, every field 7,849/7,849, 0 budget and 0
monotonicity problems, at most 5 rounds; the same six sources stop in the
frontend.

## Integration 9 (2026-12-12)

Branch `integration-9` merges alloc-final `129d761` into `9b8f88e` as one merge
commit. The only conflict was in this file (two summary lines both branches
had rewritten), resolved to alloc-final's text. No code glue.

### Changes since integration 8

- **`keysFit` narrowed to `slotFlow`** (alloc-keytypes `54de759`).
  `BudgetAssembly.keysFit` proves `KeyFinish.KeysFit` from
  `KeyTypesShapes.terminalAll`, `KeyTypesEnd.endTypedAll` (from
  `KeyTypesMovesProof`: every initial XTL move is typed) and the open
  `KeyTypesStart.SlotFlowAll`, which is the new field `OpenBudget.slotFlow`
  (under `SimpleBuiltins`).
- **`liveDest` proved** (`LiveDestProof.liveDest`, alloc-emission `662fb02`,
  ported to `spillStep` in `3cb033e`). With `CoreFactsProof.coreArgs` it gives
  `KeyFinish.CoreFacts`, so the whole key trace except `DebugKeys` and the
  slot-flow part of `KeysFit` is proved.
- **Compiler changes**, each byte-identical on the corpus:
  - *debug-kill* (`4a73fe5`): `spillInstruction` kills a debug annotation's
    argument equations before it, so a later use of an annotated spilled
    value reloads it and every kept debug operand is live at its annotation
    (for `DebugKeys`). `EF_debug` is unreachable from the driver. Regression
    `testDebugLastUse`.
  - *builtin-pinned* (`f513c0e`): `builtinDemand` counts pinned operand
    positions by the distinct pool registers they pin (`operandDemand`,
    `pinnedRegisters`, `unpinnedRegisters`); unpinned positions still count
    by type class. This closes the float-in-pinned-position gap:
    `__builtin_addl` with four float operands at its pinned positions and 15
    spilled integer operands passed `builtinFits`, yet the first reload
    temporary had 18 class-0 competitors against 15 registers (a D1
    counterexample). `BuiltinFitsPipeline.operandDemand_le` keeps
    `builtinFits_of_ready`. Regression `testPinnedDemand`.
  - *D2 v3* (d2-local `1d8b9dc`, merged as `7582822`): `spillTraversal` runs
    `forM (spillStep spilled maxAge (touchesOutside block))`. A block touches
    outside when it names a machine register other than `AX`/`CX`/`DX`, or
    holds a call, tailcall, parallel move or `clearsAroundBuiltin` builtin;
    `spillStep` then clears the reload equations before and after each
    instruction. `spillStep .. false` is `spillInstruction` by `rfl`. New
    `SpillStep.lean`; all 53 `forM spillInstruction` proof sites ported.

### Open fields and owners

| Field | Statement | Owner |
| --- | --- | --- |
| `Obligations.degenerate` | `Degenerate.Degenerate` of every round's interference graph | a241bcc (track (B)) |
| `OpenBudget.slotFlow` | `KeyTypesStart.SlotFlowAll` under `SimpleBuiltins` | af511b (alloc-webs) |
| `OpenBudget.debugKeys` | `KeyFinish.DebugKeys` | aad2534 (alloc-shapes) |

The track (B) sub-obligations behind `degenerate` are D1 (6 of 10
instruction kinds proved, on branches), D2, `hK`, `hirr` and `hbound`.
`LiveReaders` is proved on alloc-degenerate and not yet merged.

Planned: a proof-side premise `builtinFitsStrict`, for inline assembly that
clobbers `ST0` at full float demand. It is not yet in the statement.

### Checks

Checks on the tip (§6): `lake build`, `lake build
CompCert4Lean.Allocator.EntryBlockProof`, `allocatorTests`, NoSorry (122,471
declarations across 418 modules), Trust via `check_trust.py` (548 reports for
548 `#print axioms` lines, only `propext`, `Classical.choice`, `Quot.sound`),
RuntimeHelpers/TargetHeader/CodecDecoding/CSESignature/ConstpropLea32,
`test_interchange.py`, `test_optimization.py`, `test_frontend_checker.py`,
`test_frontend_premises.py` and `compare.py` all pass. No `sorry` or `admit`
in tracked sources (the one textual hit is the word "admit" in a docstring,
`AllocationMonotone.lean:863`). Small tests O0 and O2: 139 pass, 0 fail, 9
excluded. Assembly is byte-identical to `9b8f88e` at O0 and O2 (486 `.s` files
each, with worktree paths normalised). Corpus report: 438 entries, 426 units,
7,849 functions, every field 7,849/7,849, 0 budget and 0 monotonicity
problems, at most 5 rounds; the same six sources stop in the frontend.

## alloc-webs: `slotFlow` and `debugKeys` proved, `OpenBudget` removed (2026-12-12)

- `SlotFlowBuild.slotFlow : KeyFinish.SimpleBuiltins f → KeyTypesStart.SlotFlowAll cfg context f env`
  (new files `SlotFlowProof.lean`, `SlotFlowBuild.lean`). It bounds the value types along a block
  (`SlotFlowProof.St`): a variable that is not machine-fixed holds values within its own type, and
  a machine register holds what the block's moves and core gave it. `makeBlock` code is moves from
  unfixed variables, then the core and its result move (`makeBlock_bshape`), dead-code elimination
  keeps that shape (`dce_typedL`), and every instruction of a spill round, clears and debug kills
  included, keeps the bound (`spill_st`, `spillBlock_st`). Equations carried across blocks are
  typed through `insertSpills_runs` (`spillBlock_eo`, using `MovesTyped` for moves between spilled
  variables).
- `DebugKeysProof.debugKeys` (debug-keys `b92ff47`).
- `OpenBudget` is removed: `BudgetAssembly.budget_obligation` (formerly `budget_of_open`) takes only
  `win64 cfg = false`, the typing and `SimpleBuiltins`. `RegallocComplete.Obligations` keeps the
  single field `degenerate`, so the hypotheses of `regalloc_complete` are the premises above
  (System V profile, `reservedAdmissible`, a well-typing, `builtinFitsStrict`, `SimpleBuiltins`) and
  `Obligations.degenerate`.

## Colourability, track (B) (alloc-degenerate `3e83ba2`)

`RoundDegenerate.obligations` proves `RegallocComplete.Obligations` from
`reservedAdmissible`, `builtinFitsStrict`, `SimpleBuiltins` and
`hall : D1Kinds.D1For (fun _ => True)`. The pieces behind it: `LiveReaders`,
D2 (`CrossingRegisters`: a crossing member's register neighbours are among
`AX`, `CX`, `DX`), the D1 infrastructure with 8 of the 10 instruction kinds
(via alloc-colorability), `OpFirstArg`, `SpillFix` and `insertSpills_empty`.

`hall` is the sole remaining input. `D1Kinds.d1_of_kinds` assembles it from the
ten kinds; two are open:

| Kind | Owner |
| --- | --- |
| `D1Kinds.D1For D1Kinds.IsMove` | aa078b6 |
| `D1Kinds.D1For D1Kinds.IsBuiltin` | a29a / a06153c |

### Final theorems (`FinalComplete.lean`)

With `hall` as a section variable, these are the originals with `Obligations`
discharged by `RoundDegenerate.obligations`. Their premises are the originals'
without `Obligations`:

- `FinalComplete.regalloc_complete_final` (`RegallocComplete.regalloc_complete`);
- `FinalComplete.regalloc_complete_driver_final` (`regalloc_complete_driver`);
- `FinalComplete.pipeline_complete_final` (`pipeline_complete`);
- `FinalComplete.pipeline_complete_csyntax_final`
  (`AsmgenComplete.pipeline_complete_csyntax`).

Once `D1Kinds.d1_all` lands, `hall` becomes a theorem and every one of them
drops the hypothesis.

## Final theorems (integration 10, 2026-12-12)

`FinalComplete.lean`, with `FinalComplete.hall : D1Kinds.D1For fun _ => True :=
D1Kinds.d1_all`. There is no `Obligations` premise. Each theorem is the
corresponding `RegallocComplete` / `AsmgenComplete` theorem with `Obligations`
discharged by `RoundDegenerate.obligations`.

```lean
theorem regalloc_complete_final (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧ regalloc cfg context f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK ()

theorem regalloc_complete_driver_final (cfg : CompilerConfig)
    (hcfg : cfg = Prototype.cfg ∨ cfg = Prototype.optimizedCfg) (f : RTL.function)
    (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict AllocationContext.empty env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧
      regalloc cfg AllocationContext.empty f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK ()

theorem pipeline_complete_final (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (context : AllocationContext) (service : Linearize.EnumerationService)
    (src q : RTL.program) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : wt_program cfg src)
    (hagree : RuntimeCalls.RuntimeCallsAgree src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env →
        BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : ∀ f, InternalIn q f → KeyFinish.SimpleBuiltins f)
    (A : AsmgenObligation cfg context service q) :
    ∃ asm, transf_rtl_program cfg inlineCfg (regalloc cfg context) service src = .OK asm ∧
      BridgeCompat.asmProgramCompatible asm = true

theorem pipeline_complete_csyntax_final (cfg : CompilerConfig)
    (selOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig) (context : AllocationContext)
    (service : Linearize.EnumerationService) (ctx : Cfrontend.SimplExpr.FreshIdentContext)
    (p : Cfrontend.Csyntax.program) (p0 p1 : Cfrontend.Clight.program)
    (p2 : Cfrontend.Csharpminor.program) (p3 : Cminor.program) (p4 : CminorSel.program)
    (src q : RTL.program)
    (h0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p0)
    (h1 : Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg selOracle p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (hready : BuiltinShapesSimplExpr.CsyntaxReadyProgram p)
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hvar : BuiltinShapesInlining.VariadicNoinline inlineCfg src)
    (hsel : Selectiontyping.SelectionPremises selOracle p3)
    (hbases : ∀ f env, InternalIn q f → RTLtyping.type_function cfg f = .OK env →
      BuiltinReadiness.basesReadyB f env = true)
    (hwin : X86_64.Archi.win64 cfg = false) (hres : reservedAdmissible context)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env →
        BuiltinFitsPipeline.inlineAsmFits context env f = true)
    (hfun : ∀ f tf, InternalIn q f → regalloc cfg context f = .OK tf →
      FunctionPremises cfg service tf) :
    ∃ asm, transf_c_program true cfg selOracle inlineCfg (regalloc cfg context) service ctx p =
        .OK asm ∧ BridgeCompat.asmProgramCompatible asm = true
```

### Premises

The goal (plan, Context) is: for every function that reaches allocation in
the frontend pipeline, `regalloc` succeeds and `Backend.Allocation` accepts its
output. For `regalloc_complete` the goal states its premises: `¬ win64`,
`reservedAdmissible`, `asmFits` and `wt_function`. At the pipeline level the
frontend premises come from the §3.2 corollary. A premise is marked **goal
premise**, **pipeline premise (§3.2)** or **added**.

`regalloc_complete_final` (one RTL function):

| Premise | Kind | Reason |
| --- | --- | --- |
| `hwin : win64 cfg = false` | goal premise | the allocator supports only the System V x86-64 profile (`Allocator.lean:119`) |
| `hres : reservedAdmissible context` | goal premise | a reservation context must leave the register pools large enough (§2.2); the driver's empty context satisfies it (`regalloc_complete_driver_final` drops it) |
| `hwt : ∃ env, wt_function cfg f env` | goal premise | the allocator rejects ill-typed RTL; discharged on the pipeline |
| `hasm : builtinFitsStrict` | goal premise (the goal's `asmFits`, strengthened to `builtinFitsStrict`) | a builtin that needs more registers than its class pool cannot be allocated, so this is necessary, except that `builtinFitsStrict` also counts `FP0` for inline asm that clobbers `ST0` at full float demand (stricter than necessary there) |
| `hsimple : SimpleBuiltins f` | added (the only one at this level) | `check_function` rejects every `BR_splitlong` builtin result, as upstream `Allocation.v` does; discharged on the pipeline |

`regalloc_complete_driver_final`: `hcfg` (one of the two driver
configurations, which gives `hwin`) in place of `hwin`, with `context =
AllocationContext.empty` in place of `hres`; otherwise as above.

`pipeline_complete_final` (RTL program): `hq` (`rtlPrefix` succeeds) is a
goal premise. `hwin`, `hres` and `hasm` / `hsimple` (for each internal
function of `q`) are as above. The rest are pipeline premises (§3.2):
- `hwt : wt_program cfg src` and `hagree : RuntimeCallsAgree src`, both
  discharged from Cminor in the C theorem;
- `A : AsmgenObligation`, covering the passes after allocation. Its `ready`
  part is proved from `ReadyPremises`, and the rest is `FunctionPremises`.

`pipeline_complete_csyntax_final` (CompCert C program):

| Premise | Kind | Reason |
| --- | --- | --- |
| `h0`–`h5`, `hq` | goal premise | the frontend passes SimplExpr to RTLgen and the RTL prefix succeed, so the program's functions reach allocation |
| `hok : programOk p`, `hty : programTy p` | pipeline premise (§3.2) | the CompCert C checker accepts `p`; from them the frontend and typing facts are derived |
| `hfi : FreshIdents ctx p` | pipeline premise (§3.2) | SimplExpr's fresh-identifier context avoids the program's identifiers |
| `hready : CsyntaxReadyProgram p` | pipeline premise (§3.2) | builtin readiness at the source (`SigReady`: for example no `Xany32` builtin result); carried to RTL, it gives `SimpleBuiltins` (`simpleBuiltins_of_shapes`) |
| `hvar : VariadicNoinline inlineCfg src` | pipeline premise (§3.2) | variadic functions are not inlined |
| `hsel : SelectionPremises selOracle p3` | pipeline premise (§3.2) | Selection's Cminor premises: helper signatures (`helpers`), per-function `SelPrem`, no helper addresses in global initialisers (`vars`), and the switch oracle's `SwitchOk` |
| `hbases : basesReadyB` | pipeline premise (§3.2) | the Asm bridge needs `BA_addptr` bases of integer class; executable check, 7,849/7,849 |
| `hwin`, `hres` | goal premise | as above |
| `hasm : inlineAsmFits` | goal premise (the goal's `asmFits` in pipeline form) | the pipeline form of `builtinFitsStrict` (`pipeline_builtinFitsStrict`); necessary except for the `ST0` case above |
| `hfun : FunctionPremises` | pipeline premise (§3.2) | after allocation: the Linearize enumeration oracle, `FrameFits` and `CodeFits` resource limits (executable checks, 7,849/7,849). The theorem is parametric in the enumeration service, so the oracle stays a premise here; for the driver's service it is discharged in `pipeline_complete_csyntax_driver_final` (below, alloc-leftovers) |

`wt_function`/`wt_program`, `RuntimeCallsAgree`, `SimpleBuiltins`,
`builtinFitsStrict` and `Obligations` are not premises here: they are
discharged.

### Axioms

`tests/prototype/FinalAxioms.lean` on the integration-10 tip:

```
'CompCert4Lean.Allocator.Complete.FinalComplete.regalloc_complete_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CompCert4Lean.Allocator.Complete.FinalComplete.regalloc_complete_driver_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CompCert4Lean.Allocator.Complete.FinalComplete.pipeline_complete_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CompCert4Lean.Allocator.Complete.FinalComplete.pipeline_complete_csyntax_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Checks

Branch `integration-10` merges alloc-final `ed63a48` (alloc-degenerate
`5aa6ec8`: `D1Kinds.d1_all`, the four `FinalComplete` theorems, a241's
`LiveDestProof` `RunIn` port) into `c88bdc4`. The only conflict was in this
file, resolved by keeping both sides' sections. Checks on the tip (§6):
`lake build`, `lake build CompCert4Lean.Allocator.EntryBlockProof`,
`allocatorTests`, `FinalAxioms.lean`, NoSorry (125,268 declarations across 457
modules), Trust via `check_trust.py` (647 reports for 647 `#print axioms`
lines, only `propext`, `Classical.choice`, `Quot.sound`),
RuntimeHelpers/TargetHeader/CodecDecoding/CSESignature/ConstpropLea32,
`test_interchange.py`, `test_optimization.py`, `test_frontend_checker.py`,
`test_frontend_premises.py` and `compare.py` all pass. No `sorry` or `admit`
in tracked sources (the one textual hit is the word "admit" in a docstring,
`AllocationMonotone.lean:863`). Small tests O0 and O2: 139 pass, 0 fail, 9
excluded. Assembly is byte-identical to `c88bdc4` at O0 and O2 (486 `.s` files
each). Corpus report: 438 entries, 426 units, 7,849 functions, every field
7,849/7,849, 0 budget and 0 monotonicity problems, at most 5 rounds; the same
six sources stop in the frontend.

## alloc-leftovers (2026-12-13): the enumeration premise for the driver

### Enumeration (alloc-enumerate `75d9382`)

`Prototype.EnumerateValid.enumerateBlocks_valid` proves that the prototype's
enumeration service (`Prototype.enumeration = enumerateBlocks`) always passes
`Linearize.enumerate`'s validation (no node twice; every node `reachable`
marks is present) whenever the Kildall analysis behind `Linearize.reachable`
converges (`reachable_aux f ≠ none`); the next change removes that condition.
No compiler change.

`FinalComplete.pipeline_complete_csyntax_driver_final` specialises
`pipeline_complete_csyntax_final` to the driver: `hcfg : cfg = Prototype.cfg ∨
cfg = Prototype.optimizedCfg` (giving `hwin`), `context =
AllocationContext.empty` (giving `hres`, `reservedAdmissible_empty`) and
`service = Prototype.enumeration` (as `Prototype.Main` uses). Its `hfun` is
split into its remaining parts:

| Premise of `pipeline_complete_csyntax_driver_final` | Kind | Reason |
| --- | --- | --- |
| `hcfg` | goal premise | one of the two driver configurations; replaces `hwin` |
| `h0`–`h5`, `hq`, `hok`, `hty`, `hfi`, `hready`, `hvar`, `hsel`, `hbases`, `hasm` | as in `pipeline_complete_csyntax_final` | `hasm` at `AllocationContext.empty` |
| `hframe : FrameFits` | resource limit | `FunctionPremises.frame`, unchanged |
| `hcode : CodeFits` | resource limit | `FunctionPremises.code`, unchanged |

Removed relative to `pipeline_complete_csyntax_final`: `hwin`, `hres` and the
enumeration part of `hfun` (`FunctionPremises.enumerate`). Only the `FrameFits`
and `CodeFits` resource limits remain of `hfun`. The general theorem, parametric
in the enumeration service, is unchanged. (Before the next change the driver
theorem took `hconv : reachableConvergesB tf` in place of the enumeration
premise.)

### Kildall convergence (alloc-enumerate `ffe9117`, completed)

`Linearize.reachable` used to run the fuel-capped `Dataflow_Solver.fixpoint`
(`reachable_aux`, `PrimIter.num_iterations` = 10^12 steps) and mark every node
when it ran out, which makes the enumeration validation fail (nodes Tunneling
bypassed are marked but never enumerated). It now runs the fuel-free
`KildallWF.fixpoint` (new: single-entry iteration, `iterate_prop`,
`fixpoint_eq`, `fixpoint_solution`, `fixpoint_entry`, worklist size
`nodeSetForwardSize`), terminating by the Boolean lattice height
(`Linearize.booleanPotential`). It returns the same map as `reachable_aux`
whenever that converges (`Linearize.reachableWF_eq_of_aux`).
`Linearizeproof.reachable_entrypoint` and `reachable_successors` are reproved
on it, and `EnumerateValid.enumerateBlocks_valid` no longer takes
`reachable_aux f ≠ none`. Removed: `AsmgenReady.reachableConvergesB`,
`reachableConvergesB_sound`, `AsmgenComplete.enumerate_of_converges` (now
`enumerate_prototype`, premise-free), the `hconv` premise of
`functionPremises_prototype` and of `pipeline_complete_csyntax_driver_final`,
and the report field `reachableConverges`.

This is a compiler change (`Backend/Linearize.lean`). Small-test assembly is
byte-identical to `43c2d0c` at O0 and O2 (486 `.s` files each, same artifact
paths).


### Checks (alloc-leftovers)

On each commit: `lake build`, `lake build CompCert4Lean.Allocator.EntryBlockProof`,
NoSorry as CI runs it (125,440 declarations across 458 modules after the
Kildall change), Trust via `check_trust.py` (655 reports for 655
`#print axioms` lines, only `propext`, `Classical.choice`, `Quot.sound`),
`allocatorTests`, `test_interchange.py`, `compare.py` and `FinalAxioms.lean`
(now including `pipeline_complete_csyntax_driver_final`, same three axioms)
all pass. Small tests O0 and O2: 139 pass, 0 fail, 9 excluded; assembly
byte-identical to `43c2d0c` (486 `.s` files each, 0 differ).
