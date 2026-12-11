import CompCert4Lean.Prototype.Main
import CompCert4Lean.Allocator.AsmgenPipeline
import CompCert4Lean.Allocator.AsmgenSupport
import CompCert4Lean.Allocator.AsmgenProgram
import CompCert4Lean.Allocator.AsmgenDebugvar
import CompCert4Lean.Backend.Allocproof
import CompCert4Lean.Backend.Inliningproof
import CompCert4Lean.Backend.RTLtypingComplete
import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.CSEtyping
import CompCert4Lean.Backend.RTLruntimeCalls
import CompCert4Lean.Driver.CompilerTyping
import CompCert4Lean.Backend.RTLtypingDeadcode
import CompCert4Lean.Backend.RTLtypingConstprop
import CompCert4Lean.Backend.AllocationComplete
import CompCert4Lean.Backend.AllocationMonotone
import CompCert4Lean.Allocator.BudgetAnnotation

#print axioms CompCert4Lean.Prototype.compileJson
#print axioms CompCert4Lean.Prototype.decodeSource
#print axioms CompCert4Lean.Prototype.decodeConfiguration
#print axioms CompCert4Lean.Prototype.decodeLinkage
#print axioms CompCert4Lean.Prototype.encodeTarget
#print axioms CompCert4Lean.Allocator.regalloc
#print axioms CompCert4Lean.Allocator.allocate
#print axioms CompCert4Lean.Prototype.decodeAllocationContext
#print axioms CompCert4Lean.Prototype.allocationReport
#print axioms CompCert4Lean.Prototype.decodeInlining
#print axioms CompCert4Lean.Prototype.compileSwitch
#print axioms CompCert4Lean.Prototype.ifConversion
#print axioms CompCert4Lean.Prototype.enumerateBlocks
#print axioms CompCert4Lean.Flocq.IEEE754.Binary.binary64_normalize_certificate_proof
#print axioms CompCert4Lean.Flocq.IEEE754.Binary.binary32_normalize_certificate_proof
#print axioms CompCert4Lean.Lib.IEEE754_extra.binary64_exact_inverse_certificate_proof
#print axioms CompCert4Lean.Lib.IEEE754_extra.binary32_exact_inverse_certificate_proof
#print axioms CompCert4Lean.Backend.Allocation.analyze_isSome
#print axioms CompCert4Lean.Backend.KildallWF.Backward.fixpoint_allnodes_solution
#print axioms CompCert4Lean.Backend.Allocproof.analyze_successors
#print axioms CompCert4Lean.Backend.Inliningproof.transf_program_correct
#print axioms CompCert4Lean.Backend.Inliningspec.tr_instr_inlined_call_sig
#print axioms CompCert4Lean.Backend.Inliningspec.tr_instr_inlined_tailcall_sig
#print axioms CompCert4Lean.Allocator.livenessWorklist
#print axioms CompCert4Lean.Allocator.livePotential_update_lt
#print axioms CompCert4Lean.Allocator.spillTraversal
#print axioms CompCert4Lean.Allocator.splitFixpoint
#print axioms CompCert4Lean.Allocator.splitStep_spec
#print axioms CompCert4Lean.Allocator.parallelMoves
#print axioms CompCert4Lean.Allocator.cycle_saved_lt
#print axioms CompCert4Lean.Allocator.colorWorklists
#print axioms CompCert4Lean.Allocator.coalesce_step
#print axioms CompCert4Lean.Allocator.freeze_step
#print axioms CompCert4Lean.Allocator.initialColoring_work
#print axioms CompCert4Lean.Allocator.blocking_of_not_ready
#print axioms CompCert4Lean.Allocator.resolveParallelMoves
#print axioms CompCert4Lean.Allocator.cfgClosed_of_wt
#print axioms CompCert4Lean.Allocator.splitLiveRanges_ok
#print axioms CompCert4Lean.Allocator.entry_findIdx_isSome
#print axioms CompCert4Lean.Allocator.buildXTL
#print axioms CompCert4Lean.Backend.RTLtyping.type_function_complete
#print axioms CompCert4Lean.Backend.RTLtyping.tailcall_transf_function_wt
#print axioms CompCert4Lean.Backend.RTLtyping.renumber_transf_function_wt
#print axioms CompCert4Lean.Backend.RTLtyping.tailcall_transf_program_wt
#print axioms CompCert4Lean.Backend.RTLtyping.renumber_transf_program_wt
#print axioms CompCert4Lean.Backend.RTLtyping.unusedglob_transf_program_wt
#print axioms CompCert4Lean.Backend.RTLtyping.wt_program_transform_partial
#print axioms CompCert4Lean.Backend.RTLtyping.wt_program_transform_partial_mem
#print axioms CompCert4Lean.Backend.CSEtyping.transf_function_wt
#print axioms CompCert4Lean.Backend.CSEtyping.transf_program_wt
#print axioms CompCert4Lean.Backend.RuntimeCalls.cse_premise
#print axioms CompCert4Lean.Backend.RuntimeCalls.tailcall_agree
#print axioms CompCert4Lean.Backend.RuntimeCalls.renumber_agree
#print axioms CompCert4Lean.Backend.RuntimeCalls.unusedglob_agree
#print axioms CompCert4Lean.Driver.CompilerTyping.rtlPrefix_wt
#print axioms CompCert4Lean.Driver.CompilerTyping.rtlPrefix_wt_of_agree
#print axioms CompCert4Lean.Driver.CompilerTyping.transf_rtl_program_prefix
#print axioms CompCert4Lean.Backend.RTLtyping.deadcode_transf_function_wt
#print axioms CompCert4Lean.Backend.RTLtyping.deadcode_transf_program_wt
#print axioms CompCert4Lean.Backend.RTLtyping.constprop_transf_ros_inr
#print axioms CompCert4Lean.Backend.RTLtyping.constprop_call_origin
#print axioms CompCert4Lean.Backend.RTLtyping.constprop_transf_instr_tailcall
#print axioms CompCert4Lean.Backend.KildallWF.Indexed.backward_invariant
#print axioms CompCert4Lean.Backend.AllocationComplete.check_function_of_budget
#print axioms CompCert4Lean.Backend.AllocationComplete.budget_of_check_function
#print axioms CompCert4Lean.Backend.AllocationComplete.shapeObligation_sound
#print axioms CompCert4Lean.Backend.AllocationComplete.AllocationBudget.ofObligations
#print axioms CompCert4Lean.Backend.AllocationComplete.monotonicityProbe
#print axioms CompCert4Lean.Backend.AllocationComplete.transferMonotone_all
#print axioms CompCert4Lean.Backend.AllocationComplete.entryAntitone
#print axioms CompCert4Lean.Backend.AllocationComplete.budget_of_check_function'
#print axioms CompCert4Lean.Backend.AllocationComplete.check_function_iff_budget
#print axioms CompCert4Lean.Allocator.BudgetAnnotation.budget_of_annotation
#print axioms CompCert4Lean.Allocator.LivenessSound.liveBefore_mono
#print axioms CompCert4Lean.Allocator.LivenessSound.eliminate_sub
#print axioms CompCert4Lean.Allocator.LivenessSound.eliminate_nil
#print axioms CompCert4Lean.Allocator.LivenessSound.postFixpoint_eliminate
#print axioms CompCert4Lean.Allocator.AsmgenReady.transl_op_ok
#print axioms CompCert4Lean.Allocator.AsmgenReady.transf_function_ok
#print axioms CompCert4Lean.Allocator.AsmgenReady.stacking_ok
#print axioms CompCert4Lean.Allocator.AsmgenReady.asmgen_accepts
#print axioms CompCert4Lean.Allocator.AsmgenReady.ltlInstrReady_supported
#print axioms CompCert4Lean.Allocator.AsmgenReady.asmgen_accepts_program
#print axioms CompCert4Lean.Allocator.AsmgenReady.compiler_tail
#print axioms CompCert4Lean.Allocator.AsmgenReady.debugvar_preserves
#print axioms CompCert4Lean.Allocator.AsmgenReady.pipeline_accepts_program
