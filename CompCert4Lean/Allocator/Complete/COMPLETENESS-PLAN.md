# Allocator completeness: plan

**Status: complete (integration 10, 2026-12-12).** The final theorems are in
`FinalComplete.lean` (`regalloc_complete_final`, `regalloc_complete_driver_final`,
`pipeline_complete_final`, `pipeline_complete_csyntax_final`), with no `Obligations`
premise and only `propext`, `Classical.choice` and `Quot.sound`. The premises and the
failure-site audit are in the last section and the census of `COMPLETENESS.md`.

Status of each failure site and the results of finished items are tracked in
`COMPLETENESS.md` beside this file. Section numbers (§) here are the ones
cited there and in commit messages.

## Context

The register allocator (`CompCert4Lean/Allocator/`) is an unverified IRC allocator. Its output is checked by the unchanged translation validator (`Backend/Allocation.lean`), so compiler correctness holds whenever allocation succeeds. The goal is a **completeness theorem**:

> For every function that reaches allocation in the frontend pipeline, `regalloc` succeeds and `Backend.Allocation` accepts its output.

Constraints:
- No fallback allocator.
- The 40-round cap may be replaced by a well-founded bound.
- The allocator algorithm may change. Each change must keep all tests passing and keep validator acceptance.

The plan incorporates independent reviews by Fable and Codex. Both found that colorability (§2) and validator-side termination (§1.5) gate everything in §5.

Final theorem shape (sketch):
```lean
theorem regalloc_complete (cfg) (ctx) (hctx : reservedAdmissible ctx) (hcfg : ¬ win64 cfg)
    (f : RTL.function) (hwt : ∃ env, RTLtyping.wt_function cfg f env)
    (hasm : asmFits ctx f) :
    ∃ tf, regalloc cfg ctx f = .OK tf ∧ Allocation.check_function cfg f env tf = .OK _
```
There is no size hypothesis (§1.5 chose a fuel-free validator solver). A corollary then discharges `hwt` from successful Selection (§3).

---

## §1 Census and spikes — DONE (results in `COMPLETENESS.md`)

1. **Enumerate failure sites.** Mechanically list every `throw`/`.error`/fuel-zero branch reachable from `allocate`. There are about 40 across `Allocator/*.lean`; many are semantic checks, e.g. `LTL.lean:19,76-81,126,177`, `Spilling.lean:12-15,40-44`, `Coloring.lean:351,367-370`. Classify each as:
   - (i) termination,
   - (ii) index/well-formedness,
   - (iii) colorability,
   - (iv) semantic emission invariant.
   
   Each class maps to a section below. Record the result in `CompCert4Lean/Allocator/Complete/COMPLETENESS.md`.
2. **Measure unspillable demand.** For every instruction, measure the maximum number of simultaneously live unspillable nodes per class: reload and parallel-move temporaries, memcpy/vstore results (`Analyses.lean:181-193`), and fixed constraints, minus reserved registers. Run this on the full test corpus at O0 and O2, plus adversarial cases (many spilled operands, maxAge 0, inline-asm clobbers, builtins with many arguments). Decision: if demand can exceed class capacity, item §2.1 is *false* for the current lowering, and §2 starts with a spilling redesign.
3. **Debug-annotation mismatch.** Write a test with a debug annotation whose first register argument is dead and second is live. DCE (`Analyses.lean:88`) drops the dead argument, and the checker's greedy `BA` matching (`Allocation.lean:1507-1550`) may then demand the wrong equation. Fix the allocator if it is rejected.
4. **Clobber-model audit.** Compare `graphDestroyed`/`TargetConstraints` against the validator's `destroyed_by_*` and `can_undef`. The validator's sets become the spec for §5.2. Fix any divergence now.
5. **Validator fuel — decided: option (b).** Kildall `analyze` (`Allocation.lean:1948`) runs under `PrimIter.num_iterations = 10^12` (`Lib/Iteration.lean:72`). Replace it, for `Allocation` only, with a fuel-free backward solver terminating via a lattice-height bound (finite equation universe over f's registers/locations). Prove it satisfies the `fixpoint_allnodes_solution` spec, the only solver fact `Allocproof.lean` uses (`:6559`). Other Kildall users keep the shared solver. Start with the lattice-height lemma.

## §2 Colorability (research) — DONE

Status: §1.2 showed §2.1 is false only for inline asm exceeding the pool; fixed by the
`asmFits` precondition (now a theorem premise) plus clearing reload reuse after asm.
The Briggs coalescing guard (unspillable ranges contain only temporaries) is in.
Colourability is proved from `Degenerate` (`SpillPickProof.findColoring_ok_of_degenerate`);
`Obligations.degenerate` is proved (`RoundDegenerate.obligations` from `D1Kinds.d1_all`;
integration 10 in `COMPLETENESS.md`). §2 is DONE.

1. **Unspillable nodes always receive a register.** Discharges `Coloring.lean:351` and the spill-temporary check at `Allocator.lean:43-44`.
   - The spec must account for coalesced ranges: select sees the union of colored neighbors over a range (`Coloring.lean:331`), including precolored and inline-asm clobber conflicts (`Analyses.lean:244`). A pointwise demand bound is not sufficient.
   - Expected algorithm changes: prevent coalescing that merges unspillable nodes into high-conflict ranges, and/or color unspillable nodes first in select. If §1.2 shows over-demand, bound per-instruction temporary demand in XTL/spilling (`XTL.lean`, `Spilling.lean`).
   - Establish which inline-asm operand/clobber combinations the frontend can emit, and add those as hypotheses or frontend checks.
2. **Admissible reservations.** Derive k (free registers per class) from §2.1, then define `reservedAdmissible`. Do **not** strengthen the runtime `reservedWellFormed` check if that would reject contexts accepted today. Prefer a theorem hypothesis, or show that every admitted context already satisfies it (valid contexts currently leave 9 integer and 16 float registers, `TargetConstraints.lean:54`).
3. **Spill temporaries are never selected for spilling.** Needs a provenance lemma: fresh indices are unspillable, and so are their coalesced representatives.

## §3 Typing (independent) — DONE (§3.1 `type_function_complete`; §3.2 `selection_rtlgen_wt`, `rtlPrefix_wt_of_agree_discharged`, used by `pipeline_complete_csyntax_final`)

1. **Completeness of RTL type inference:** `wt_function f env → ∃ env', type_function f = .OK env'`. Reuse `solve_complete` and the scaffolding at `RTLtyping.lean:147-175` and `Common/Unityping.lean:1263`, and port upstream RTLtyping.v. Rated medium, mostly mechanical.
2. **Well-typedness from Selection onward.**
   - Anchor at successful Cminor inference in Selection (`Selection.lean:816`, witness extracted at `Selectionproof.lean:1811`).
   - Prove preservation through RTLgen, Tailcall, Inlining, Renumber, Constprop, CSE and Deadcode.
   - RTL `wt_function` already includes valid successors and entry point (`RTLtyping.lean:285`). That gives the CFG well-formedness §4.5 needs.
   - Optional extension: show the earlier passes always succeed (Clight → Cminor typing).
   - **RTLgen design (round 3).** The middle step is a CminorSel judgement, `Backend/CminorSeltyping.lean`. Its rules mirror the RTL rule for each emitted instruction. It also carries runtime-call agreement for a helper predicate `H`, so one proof yields both RTL `wt_function` and `FunAgrees`.
     - *RTLgen half* (`CminorSeltyping.wt_function` → RTL `wt_function` ∧ `FunAgrees`) — **DONE**, `RTLgentyping.transl_program_wt`. It is a state-monad invariant like `Inliningtyping`'s.
       - The register typing grows: each `new_reg` is typed by the expression that fills it.
       - Variable and let-variable registers are typed by `env` and `le`.
       - Every written instruction is well typed in any function with the same signature whose code holds its successors.
       - Successors are written, or pending (a reserved loop head or label node).
       - Label nodes are filled because `transl_stmt` visits each `Slabel` that `reserve_labels` reserved. A duplicate label makes `update_instr` fail.
     - *Selection half* (Cminor `wt_function` → CminorSel judgement) — **DONE**, `Selectiontyping.sel_program_wt`; composed with RTLgen in `selection_rtlgen_wt`.
       - A checker `ck ok ext env le` for CminorSel expressions is sound for the judgement. `ok` lists the globals whose address may be taken and `ext` the allowed `Eexternal` calls.
       - Each SelectOp/SelectLong/SelectDiv constructor has a conditional `@[simp]` lemma `X_ck`, proved by `unfold X; repeat' split; simp_all`. Later constructors discharge earlier ones by `simp`.
       - On x86-64 the only `Eexternal` calls are SplitLong's unsigned long/float conversions (`i64_dtou`, `i64_utod`, `i64_utof`). `get_helpers_correct` and helper uniqueness give their `SigAgrees`.
       - The Cminor typing comes from `type_function_sound` on the `type_function` result Selection already computes.
     - *Premises the Cminor typing does not give*, found while designing:
       - `classify_call` turns `Scall sg` into `Sbuiltin ef` with no check that `ef_sig ef = sg`. Upstream C2C declares each builtin `EF_builtin name sg` with its declared type, so direct calls agree. A call through a cast of a builtin's address does not, so this is not a frontend fact. Fixed by a guard: when the signatures differ, `sel_stmt` keeps the ordinary direct call (decision 5a), so no premise remains.
       - `Stailcall` needs `tailcall_possible`. Cshmgen emits no `Stailcall`, so the premise is that Cminor input has none.
       - `validate_switch` checks jumptable entries, not their number, so the `wt_Ijumptable` bound is a premise on the switch oracle (`SwitchOk`).
     - *Agreement at the RTL entry.*
       - Upstream, C2C prepends the `__compcert_i64_*` declarations. A user declaration or implicit declaration of such a name shadows the `EF_runtime` entry in `prog_defmap`, and Selection's `get_helpers` then rejects the program. User code cannot name an undeclared identifier, so it can neither take a helper's address nor call one.
       - This enforcement lives in upstream OCaml, before the Lean pipeline's Csyntax input. It is carried as a premise on the Cminor program: no `Oaddrsymbol`/`Init_addrof` names a helper, and every `EF_runtime` entry is the `prog_defmap` entry for its name (so signatures are unique).
       - Selection's `Eexternal` helper calls use the signature `lookup_helper` checked.

## §4 Termination without fuel — DONE (§4.1–4.4 fuel removed; §4.5–4.6 the spill loop and index invariants, covered by `regalloc_complete_final`; census (i)/(ii) in `COMPLETENESS.md`)

Convert each loop to `termination_by`. Rebuild the `@[csimp]` optimized clones and their five equality theorems (`Coloring.lean:586-639`) on the WF definitions.

1. `colorWorklists`: lexicographic measure (active nodes, |work ∪ active moves|, |work moves|). Needs worklist-membership invariants for freeze. `enableMoves` fires only under node removal.
2. `splitFixpoint` (monotone dataflow on a finite lattice) and union-find `search` (acyclicity/rank invariant). The latter's silent fuel-out must become unreachable.
3. `spillTraversal`: measure is (unvisited blocks, pending length), because visited entries are popped too (`Spilling.lean:215`).
4. Liveness fixpoint (`Analyses.lean:47`) and `parallelMoves` (`LTL.lean:35`). Parallel moves need a Parmov-style measure, since breaking a cycle preserves list length and readiness uses typed-slot overlap.
5. Index/well-formedness errors (class ii from §1.1): invariants preserved by `buildXTL`, DCE and spill rounds, or bounds-carrying arrays.
6. **Outer spill loop** (last; needs §2.1 and §2.3). Recurse well-founded on `original.variables.size - spilled.size`, using the invariant `needed \ spilled ≠ ∅` on retry. Note that `needed ∩ spilled = ∅` is false: see `Spilling.lean:33-39,126-133,155-159`. Delete the 40-round cap.

## §5 Validator acceptance (very hard; specify before proving) — DONE (`check_function_iff_budget`; `BudgetAssembly.budget_obligation`; `regalloc_complete_final` concludes `check_function … = .OK ()`; see the final section of `COMPLETENESS.md`)

The approach is inverted: the invariant is defined against the checker's own definitions, not textbook allocator properties.

1. **Spec (do first).** Give each RTL edge an upper bound on the checker equations it requires. Prove closure under successor union and backward `transfer`, then discharge `compat_entry` (`Allocation.lean:1960`). This is the target the following lemmas feed.
2. Interference graph soundness relative to liveness, using the §1.4 clobber sets.
3. Liveness and DCE soundness. Show DCE removes only ops and loads, the only node kinds with dead shapes (`BSopdead`/`BSloaddead`).
4. The coloring is proper, including typed-slot overlap for stack locations.
5. Shape-matching totality. Every RTL node pairs under `pair_instr_block` (`Allocation.lean:201-336`), so the unmatched-block error at `:1841` is unreachable. Spill/reload sequences must be recognizable by `extract_moves` in the mv1/mv2 positions. Split-range identity must hold across edges.
6. Spill/reload insertion: EBB equation tracking and reload-reuse ages (`Spilling.lean`).
7. LTL emission: parallel-move cycles, stack-to-stack temporaries, redundant-move removal, two-address placement (`LTL.lean`). Includes move substitution with typed-slot overlap.
8. Entry points: `pair_entrypoints`/`check_entrypoints_aux` (`Allocation.lean:345-350,1960-1974`), ABI entry moves, signature and stack-size equality.
9. Validator termination: the fuel-free solver from §1.5 always returns `some` (given §5.1's invariant).
10. Assemble into `regalloc_complete`, then compose with §3.2 to get the pipeline corollary.
11. **Asmgen acceptance** (found by the §1.4 audit). The validator does not check fixed operand
    registers (CX for shifts, AX/DX for div/mod, etc.) or two-address placement; Asmgen does. For
    whole-pipeline completeness, prove the allocator's LTL always satisfies Asmgen's constraints
    (through Tunneling/Linearize/CleanupLabels/Stacking as needed).

Expect checker-strictness mismatches (e.g. `mregs_for`-style call/builtin constraints) to force allocator changes. Every such change re-runs §6.

## §7 Whole pipeline: frontend success and premises — §7.0 census DONE (table in `COMPLETENESS.md`)

Goal: from a Csyntax program satisfying decidable predicates, every pass up to CminorSel succeeds and `SelectionPremises` holds.

1. **§7.1 `CWellTyped` (L–XL).** Port the Csyntax typing judgement of upstream `Ctyping.v` (the Lean `Ctyping.lean` only has value typing), with completeness side conditions for `sizeof`/field access. Show SimplExpr maps it to a Clight typing and SimplLocals preserves it. Discharges the Cshmgen (i) rows and SimplExpr's bitfield row. Largest track; done as a checker plus soundness instead of a relational port. Progress: the Clight checker `ClightOk.programOk` and `ClightOk.transl_program_ok` (Cshmgen succeeds) are DONE, as is `SimplLocalsOk.transf_program_ok` (SimplLocals preserves the checker). `CsyntaxOk.programOk` (the CompCert C checker) and `CsyntaxOk.transl_program_ok` (SimplExpr carries it to the Clight checker) are DONE, so `FrontendOk.cshmgen_ok` gives Cshmgen success from the CompCert C checker plus SimplExpr and SimplLocals success. The checker accepts all 113 small-tests programs that the upstream frontend accepts (c/ and regression/). SimplExpr's `is_bitfield_access` row is DONE: SimplExpr succeeds under `programOk` (`FrontendComplete.simplExpr_succeeds`; its source-form errors are ruled out by `sourceForm_of_programOk`). §7.1 is DONE.
2. **§7.2 `FreshIdents` (S–M).** `gensym` is monotone from `first_unused_ident`; temporaries are fresh, so SimplLocals' two checks pass.
3. **§7.3 `SourceForm`, `ExtSigs`, `StackFits` (S each).** Syntactic or computable predicates; `StackFits` needs monotonicity of `assign_variables` under removal. `ExtSigs` and `SourceForm` follow from `CsyntaxOk.programOk` (`FrontendComplete.extSigs_of_programOk`, `sourceForm_of_programOk`).
4. **§7.4 `type_function` succeeds (L).** Cminor produced from well-typed Clight types every variable consistently; then `type_function_complete`-style reasoning for Cminor's unifier. Depends on §7.1. Progress: the unifier half is DONE, `Cminortyping.type_function_complete` (`type_function` succeeds whenever the parameters have the signature types and the body satisfies `wt_stmt` under some environment). The Cshmgen/Cminorgen half is DONE: `ClightTy.programTy` (a Clight typing check: temporaries at their first declared type, operator/cast/load operand and result types, call/builtin/return signatures) gives `ClightTy.cminor_type_function`, and the check accepts SimplLocals output on all 113 accepted small-tests programs. SimplLocals is DONE: `SimplLocalsTy.functionPre` (the check plus variables used at their declared Cminor type and temporaries declared) on SimplLocals input, with temporaries disjoint from local variables (`TempsFresh`, a §7.2 fact), gives the check on its output (`SimplLocalsTy.cminor_type_function`); all 113 programs pass it after SimplExpr. SimplExpr is DONE: `CsyntaxTy.programTy` (a CompCert C typing check: operator, cast, call and builtin types where values are used, variables at their declared Cminor type) with `CsyntaxOk.programOk` gives `functionPre` on SimplExpr output when its temporaries are distinct and disjoint from parameters and variables (`CsyntaxTy.TempsFreshE`, a §7.2 fact); `CsyntaxTy.cminor_type_function` composes the chain to `type_function` succeeding, and all 113 programs pass both checks and the freshness test. `TempsFreshE` is DONE from `FrontendFresh.FreshIdents` (`CsyntaxTy.transl_program_tempsFresh`). `CsyntaxTy.cminor_type_function` now takes only the source checks `CsyntaxOk.programOk`, `CsyntaxTy.programTy` and `FreshIdents` besides the pass results; the corpus test checks all three.
5. **§7.5 Helper premises (M).** `HelpersDeclared`, no `Evar`/`Eaddrof` of a helper (except the `Evar` callee of a direct call with the declared signature, as C2C emits for `__compcert_va_*`) and no `Init_addrof` of a helper in Csyntax, transported through the four passes (definition lists are mapped pointwise). Done: `Cfrontend/FrontendHelpers.lean`, corpus check `tests/prototype/test_frontend_premises.py`.
6. **§7.6 No `Stailcall` (S) — DONE**, `CminorgenPremises.transl_program_noTailcall`.
7. **§7.7 Switch oracle.** Table bound DONE for the prototype oracle (`Prototype.selectionFor_switchOk`; the jumptable guard was tightened from `span < 2^54 - 1` to `span < 2^30 - 1`, so it only changes switches with at least 2^28 cases). Validation is DONE for the prototype oracle (`Prototype.SwitchValid.selectionFor_validates`): `compileSwitch` output passes `validate_switch` for 32- and 64-bit switches whose case keys lie in `[0, modulus)`. The key range is established from the source: `CsyntaxTy.programTy` checks every case label against the scrutinee's type (`[0, 2^64)` for `long`, `[0, 2^32)` otherwise), and SimplExpr, SimplLocals, Cshmgen and Cminorgen copy labels, so every Cminor switch table satisfies `ClightTy.SwKeys` (`CsyntaxTy.cminor_switch_keys`). Composed: `Prototype.SwitchValid.frontend_switches_valid` (every Cminor switch passes `validate_switch`) and `sel_switch_ok` (`sel_stmt` succeeds on such a switch). DONE for the prototype oracle. `sel_stmt`'s only failures are these checks (`SwitchValid.sel_stmt_succeeds`), and `Prototype.FrontendSuccess.frontend_succeeds` composes §7: from SimplExpr success and the source checks, SimplLocals, Cshmgen, Cminorgen and Selection all succeed. The corpus elaborator already emits labels in range (`switch2.c`'s `case -0x8000000000000000LL` arrives as `2^63`).
8. **Builtin signature.** Premise until the guard/premise decision.

## Dependency order

§1 (all) → §2 → §4.6. In parallel: §3, §4.1–4.5. §5.1 can start after §1.4; §1.5's solver can start now; §5.2–5.10 after §2 freezes the algorithm.

## §6 Verification (run after every algorithm change)

```sh
lake build                                   # all proofs, no sorry in Allocator/ or new files
lake build allocatorTests && .lake/build/bin/allocatorTests
python3 tests/allocator/test_interchange.py
python3 tests/allocator/compare.py           # spill/reload/move/stack-word regressions vs pinned CompCert
```
Also:
- `grep -rn "sorry\|admit" CompCert4Lean/Allocator` must be empty at each milestone.
- Each §1 spike adds a regression test under `tests/allocator/`.
- Track milestones in `Allocator/Complete/COMPLETENESS.md`, with each failure site marked *proved unreachable* or *hypothesis*.

## Working arrangement

- Implementation is done by subagents, each in its own git worktree under `~/worktrees/`,
  on its own branch off `allocator-completeness`. Agents commit at green milestones; they do
  not push and do not edit `COMPLETENESS.md` (the coordinator merges and records results).
- Every merge runs §6 on the combined tree, with `COMPCERT4LEAN_COMPCERT_ROOT` pointing at the
  pinned CompCert checkout.
