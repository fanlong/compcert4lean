import CompCert4Lean.Prototype.Main
import CompCert4Lean.Lib.FloatsBridge
import CompCert4Lean.Lib.FloatsBridgeArith
import CompCert4Lean.Lib.FloatsBridgeConv
import CompCert4Lean.Lib.FloatsBridgeBuiltins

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

-- The translated model (`Lib/FloatsLegacy.lean`) against lean-hardware-float (`Lib/FloatsBridge*.lean`)
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.neg_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.abs_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.neg_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.abs_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.compare_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.cmp_ceq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.cmp_cne
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.cmp_clt
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.cmp_cle
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.cmp_cgt
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.cmp_cge
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.ordered_eq
#print axioms CompCert4Lean.Lib.Floats.Bridge.F64.builtin_fmin
#print axioms CompCert4Lean.Lib.Floats.Bridge.F64.builtin_fmax
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.compare_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.cmp_ceq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.cmp_cne
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.cmp_clt
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.cmp_cle
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.cmp_cgt
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.cmp_cge
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.ordered_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.to_int_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.to_intu_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.to_long_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.to_longu_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.to_int_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.to_intu_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.to_long_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.to_longu_eq
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.add_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.sub_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.mul_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.div_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.sqrt_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.add_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.sub_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.mul_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.div_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.sqrt_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.of_int_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.of_intu_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.of_long_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.of_longu_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.of_int_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.of_intu_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.of_long_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F32.of_longu_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.of_single_bits
#print axioms CompCert4Lean.Lib.Floats.Legacy.Bridge.F64.to_single_bits
#print axioms CompCert4Lean.Flocq.IEEE754.CoreModel.bits_normalize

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
