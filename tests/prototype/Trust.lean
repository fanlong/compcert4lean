import CompCert4Lean.Prototype.Main
import CompCert4Lean.Lib.FloatsBridgeBuiltins
import CompCert4Lean.Backend.CSEproof
import CompCert4Lean.Backend.Inliningproof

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

-- `__builtin_fmin` / `__builtin_fmax` against lean-hardware-float (`Lib/FloatsBridgeBuiltins.lean`)
#print axioms CompCert4Lean.Lib.Floats.Bridge.F64.builtin_fmin
#print axioms CompCert4Lean.Lib.Floats.Bridge.F64.builtin_fmax

-- `Lib/Floats` theorems used by the passes (operations on lean-hardware-float)
#print axioms CompCert4Lean.Lib.Floats.Float.mul_commut
#print axioms CompCert4Lean.Lib.Floats.Float.mul2_add
#print axioms CompCert4Lean.Lib.Floats.Float.div_mul_inverse
#print axioms CompCert4Lean.Lib.Floats.Float.cmp_swap
#print axioms CompCert4Lean.Lib.Floats.Float.of_to_bits
#print axioms CompCert4Lean.Lib.Floats.Float.to_intu_to_long
#print axioms CompCert4Lean.Lib.Floats.Float.of_intu_of_long
#print axioms CompCert4Lean.Lib.Floats.Float.of_intu_of_int_1
#print axioms CompCert4Lean.Lib.Floats.Float.to_intu_to_int_1
#print axioms CompCert4Lean.Lib.Floats.Float32.mul_commut
#print axioms CompCert4Lean.Lib.Floats.Float32.mul2_add
#print axioms CompCert4Lean.Lib.Floats.Float32.div_mul_inverse
#print axioms CompCert4Lean.Lib.Floats.Float32.cmp_swap
#print axioms CompCert4Lean.Lib.Floats.Float32.of_to_bits
#print axioms CompCert4Lean.Lib.Floats.Float32.of_intu_double
#print axioms CompCert4Lean.Lib.Floats.Float32.to_intu_double
#print axioms CompCert4Lean.Lib.Floats.Float32.to_long_double
#print axioms CompCert4Lean.Lib.Floats.Float32.to_longu_double
#print axioms CompCert4Lean.X86.CombineOpproof.combine_op_sound
#print axioms CompCert4Lean.Backend.CSEproof.transf_program_correct
#print axioms CompCert4Lean.Backend.Inliningproof.transf_program_correct
