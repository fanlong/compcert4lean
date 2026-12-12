import CompCert4Lean.Allocator.FinalComplete

/-! The final completeness theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`. -/

#print axioms CompCert4Lean.Allocator.FinalComplete.regalloc_complete_final
#print axioms CompCert4Lean.Allocator.FinalComplete.regalloc_complete_driver_final
#print axioms CompCert4Lean.Allocator.FinalComplete.pipeline_complete_final
#print axioms CompCert4Lean.Allocator.FinalComplete.pipeline_complete_csyntax_final
#print axioms CompCert4Lean.Allocator.FinalComplete.pipeline_complete_csyntax_driver_final
