import CompCert4Lean.Allocator.Complete.FinalComplete
import CompCert4Lean.Prototype.PipelineComplete

/-! The final completeness theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`. -/

#print axioms CompCert4Lean.Allocator.Complete.FinalComplete.regalloc_complete_final
#print axioms CompCert4Lean.Allocator.Complete.FinalComplete.regalloc_complete_driver_final
#print axioms CompCert4Lean.Allocator.Complete.FinalComplete.pipeline_complete_final
#print axioms CompCert4Lean.Allocator.Complete.FinalComplete.pipeline_complete_csyntax_final
#print axioms CompCert4Lean.Allocator.Complete.FinalComplete.pipeline_complete_csyntax_driver_final
#print axioms CompCert4Lean.Prototype.PipelineComplete.pipeline_complete
