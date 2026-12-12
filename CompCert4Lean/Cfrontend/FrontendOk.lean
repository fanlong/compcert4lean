import CompCert4Lean.Cfrontend.CsyntaxOk
import CompCert4Lean.Cfrontend.SimplLocalsOk

/-!
# Cshmgen succeeds on well-typed CompCert C

For a program accepted by `CsyntaxOk.programOk`, once SimplExpr and
SimplLocals succeed, Cshmgen succeeds too.
-/

namespace CompCert4Lean.Cfrontend.FrontendOk

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)

theorem cshmgen_ok
    [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {ctx cfg} {p : Csyntax.program} {p1 p2 : Clight.program}
    (h : CsyntaxOk.programOk p = true)
    (e1 : SimplExpr.transl_program ctx p = .OK p1)
    (e2 : SimplLocals.transf_program cfg p1 = .OK p2) :
    ∃ q, Cshmgen.transl_program p2 = .OK q :=
  ClightOk.transl_program_ok
    (SimplLocalsOk.transf_program_ok (CsyntaxOk.transl_program_ok h e1) e2)

end CompCert4Lean.Cfrontend.FrontendOk
