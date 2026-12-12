import CompCert4Lean.Driver.Compiler
import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.RTLruntimeCalls
import CompCert4Lean.Backend.Inliningtyping
import CompCert4Lean.Backend.RTLtypingConstprop
import CompCert4Lean.Backend.RTLtypingDeadcode
import CompCert4Lean.Backend.Selectiontyping

/-!
# Well-typedness of the RTL program reaching register allocation

`rtlPrefix` is the part of `Compiler.transf_rtl_program` before register
allocation, written exactly as there so that `transf_rtl_program_prefix`
holds by `rfl`. `rtlPrefix_wt` shows that a well-typed RTL program stays
well typed through that prefix. Passes whose preservation proofs live
elsewhere, or are not yet available, are hypotheses.
-/

namespace CompCert4Lean.Driver.CompilerTyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Backend
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Driver.Compiler
open CompCert4Lean.X86

private abbrev CompilerConfig := CompCert4Lean.Config.CompilerConfig
private abbrev Res := CompCert4Lean.Common.Errors.res
private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat
private abbrev RocqString :=
  CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string

private def ofString (s : String) : RocqString :=
  (String.toUTF8 s).toList.foldr
    (fun byte tail => .String byte tail) .EmptyString

/-! ## Driver combinators preserve well-typedness -/

private theorem total_wt {P Q : RTL.program → Prop} {g : RTL.program → RTL.program}
    (hg : ∀ p, P p → Q (g p)) :
    ∀ (x : Res RTL.program),
      (∀ p, x = .OK p → P p) →
      ∀ q, apply_total _ _ x g = .OK q → Q q
  | .Error _, _, _, h => by cases h
  | .OK p, hx, q, h => by
      simp only [apply_total] at h
      cases h
      exact hg p (hx p rfl)

private theorem partial_wt {P Q : RTL.program → Prop} {g : RTL.program → Res RTL.program}
    (hg : ∀ p p', g p = .OK p' → P p → Q p') :
    ∀ (x : Res RTL.program),
      (∀ p, x = .OK p → P p) →
      ∀ q, apply_partial _ _ x g = .OK q → Q q
  | .Error _, _, _, h => by cases h
  | .OK p, hx, q, h => by
      simp only [apply_partial] at h
      exact hg p q h (hx p rfl)

private theorem total_if_wt {P : RTL.program → Prop} (flag : Unit → Bool)
    {g : RTL.program → RTL.program} (hg : ∀ p, P p → P (g p)) :
    ∀ p, P p → P (total_if flag g p) := by
  intro p hp
  unfold total_if
  split
  · exact hg p hp
  · exact hp

private theorem partial_if_wt {P Q : RTL.program → Prop} (flag : Unit → Bool)
    {g : RTL.program → Res RTL.program}
    (hg : ∀ p p', g p = .OK p' → P p → Q p') (hPQ : ∀ p, P p → Q p) :
    ∀ p p', partial_if flag g p = .OK p' → P p → Q p' := by
  intro p p' h hp
  unfold partial_if at h
  split at h
  · exact hg p p' h hp
  · cases h
    exact hPQ p hp

private theorem print_wt {P : RTL.program → Prop} (printer : RTL.program → Unit) :
    ∀ p, P p → P (print printer p) := fun _ h => h

section

variable [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
variable [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]

/-- The passes of `transf_rtl_program` before register allocation. -/
def rtlPrefix (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (f : RTL.program) : Res RTL.program :=
  let p0 : Res RTL.program := .OK f
  let p1 := apply_total _ _ p0 (print (print_RTL (ZArith.BinInt.Z.of_nat 0)))
  let p2 := apply_total _ _ p1
    (total_if (fun _ => Compopts.optim_tailcalls cfg)
      (time (ofString "Tail calls") (Tailcall.transf_program cfg)))
  let p3 := apply_total _ _ p2 (print (print_RTL (ZArith.BinInt.Z.of_nat 1)))
  let p4 := apply_partial _ _ p3 (time (ofString "Inlining") (Inlining.transf_program inlineCfg))
  let p5 := apply_total _ _ p4 (print (print_RTL (ZArith.BinInt.Z.of_nat 2)))
  let p6 := apply_total _ _ p5 (time (ofString "Renumbering") Renumber.transf_program)
  let p7 := apply_total _ _ p6 (print (print_RTL (ZArith.BinInt.Z.of_nat 3)))
  let p8 := apply_total _ _ p7
    (total_if (fun _ => Compopts.optim_constprop cfg)
      (time (ofString "Constant propagation")
        (Constprop.transf_program
          (binary64_certificate := binary64_certificate)
          (binary32_certificate := binary32_certificate) cfg)))
  let p9 := apply_total _ _ p8 (print (print_RTL (ZArith.BinInt.Z.of_nat 4)))
  let p10 := apply_total _ _ p9
    (total_if (fun _ => Compopts.optim_constprop cfg)
      (time (ofString "Renumbering") Renumber.transf_program))
  let p11 := apply_total _ _ p10 (print (print_RTL (ZArith.BinInt.Z.of_nat 5)))
  let p12 := apply_partial _ _ p11
    (partial_if (fun _ => Compopts.optim_CSE cfg)
      (time (ofString "CSE")
        (CSE.transf_program
          (binary64_certificate := binary64_certificate)
          (binary32_certificate := binary32_certificate) cfg)))
  let p13 := apply_total _ _ p12 (print (print_RTL (ZArith.BinInt.Z.of_nat 6)))
  let p14 := apply_partial _ _ p13
    (partial_if (fun _ => Compopts.optim_redundancy cfg)
      (time (ofString "Redundancy elimination")
        (Deadcode.transf_program
          (binary64_certificate := binary64_certificate)
          (binary32_certificate := binary32_certificate) cfg)))
  let p15 := apply_total _ _ p14 (print (print_RTL (ZArith.BinInt.Z.of_nat 7)))
  let p16 := apply_partial _ _ p15 (time (ofString "Unused globals") Unusedglob.transform_program)
  apply_total _ _ p16 (print (print_RTL (ZArith.BinInt.Z.of_nat 8)))

/-- The rest of `transf_rtl_program`, starting with register allocation. -/
def afterPrefix (cfg : CompilerConfig) (oracle : Allocation.RegallocOracle)
    (enumerationService : Linearize.EnumerationService) (p17 : Res RTL.program) :
    Res Asm.program :=
  let p18 := apply_partial _ _ p17 (time (ofString "Register allocation") (Allocation.transf_program cfg oracle))
  let p19 := apply_total _ _ p18 (print print_LTL)
  let p20 := apply_total _ _ p19 (time (ofString "Branch tunneling") Tunneling.tunnel_program)
  let p21 := apply_partial _ _ p20
    (time (ofString "CFG linearization")
      (Linearize.transf_program enumerationService))
  let p22 := apply_total _ _ p21 (time (ofString "Label cleanup") CleanupLabels.transf_program)
  let p23 := apply_partial _ _ p22
    (partial_if (fun _ => Compopts.debug cfg)
      (time (ofString "Debugging info for local variables") (Debugvar.transf_program cfg)))
  let p24 := apply_partial _ _ p23 (time (ofString "Mach generation") (Stacking.transf_program cfg))
  let p25 := apply_total _ _ p24 (print print_Mach)
  apply_partial _ _ p25 (time (ofString "Asm generation") Asmgen.transf_program)

theorem transf_rtl_program_prefix (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (oracle : Allocation.RegallocOracle) (enumerationService : Linearize.EnumerationService)
    (f : RTL.program) :
    transf_rtl_program cfg inlineCfg oracle enumerationService f =
      afterPrefix cfg oracle enumerationService (rtlPrefix cfg inlineCfg f) := rfl

/-! ## Hypotheses for passes proved elsewhere -/

def InliningPreservesWT (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig) : Prop :=
  ∀ p p', Inlining.transf_program inlineCfg p = .OK p' → wt_program cfg p → wt_program cfg p'

def ConstpropPreservesWT (cfg : CompilerConfig) : Prop :=
  ∀ p, wt_program cfg p →
    wt_program cfg (Constprop.transf_program
      (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg p)

def CSEPreservesWT (cfg : CompilerConfig) : Prop :=
  ∀ p p', CSE.transf_program
      (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg p = .OK p' →
    wt_program cfg p → wt_program cfg p'

def DeadcodePreservesWT (cfg : CompilerConfig) : Prop :=
  ∀ p p', Deadcode.transf_program
      (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg p = .OK p' →
    wt_program cfg p → wt_program cfg p'

/-- The RTL program handed to register allocation by `transf_rtl_program` is
well typed, given a well-typed input and preservation by the passes proved
elsewhere. -/
theorem rtlPrefix_wt (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (hinl : InliningPreservesWT cfg inlineCfg)
    (hcp : ConstpropPreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg)
    (hcse : CSEPreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg)
    (hdc : DeadcodePreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg)
    (f q : RTL.program) (hf : wt_program cfg f)
    (h : rtlPrefix cfg inlineCfg f = .OK q) : wt_program cfg q := by
  unfold rtlPrefix at h
  refine total_wt (print_wt _) _ ?_ q h
  refine partial_wt (fun p p' h hp => unusedglob_transf_program_wt cfg p p' hp h) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine partial_wt (partial_if_wt _ hdc (fun _ h => h)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine partial_wt (partial_if_wt _ hcse (fun _ h => h)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (total_if_wt _ (renumber_transf_program_wt cfg)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (total_if_wt _ hcp) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (renumber_transf_program_wt cfg) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine partial_wt hinl _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (total_if_wt _ (tailcall_transf_program_wt cfg)) _ ?_
  refine total_wt (print_wt _) _ ?_
  intro p hp
  cases hp
  exact hf

/-! ## Discharging CSE with runtime-call agreement -/

open CompCert4Lean.Backend.RuntimeCalls (RuntimeCallsAgree)

def InliningPreservesAgree (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig) : Prop :=
  ∀ p p', Inlining.transf_program inlineCfg p = .OK p' →
    wt_program cfg p → RuntimeCallsAgree p → RuntimeCallsAgree p'

omit binary64_certificate binary32_certificate in
theorem inlining_preserves_wt (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig) :
    InliningPreservesWT cfg inlineCfg :=
  fun p p' h hp => Backend.Inliningtyping.transf_program_wt cfg inlineCfg p p' h hp

omit binary64_certificate binary32_certificate in
theorem inlining_preserves_agree (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig) :
    InliningPreservesAgree cfg inlineCfg :=
  fun p p' h hp ha => Backend.Inliningtyping.transf_program_agree cfg inlineCfg p p' h hp ha

def ConstpropPreservesAgree (cfg : CompilerConfig) : Prop :=
  ∀ p, RuntimeCallsAgree p →
    RuntimeCallsAgree (Constprop.transf_program
      (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg p)

/-- As `rtlPrefix_wt`, with CSE and Inlining discharged: the input's
runtime calls agree with their declarations, and Constprop preserves that. -/
theorem rtlPrefix_wt_of_agree (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (hcp : ConstpropPreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg)
    (hdc : DeadcodePreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg)
    (hcpA : ConstpropPreservesAgree (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg)
    (f q : RTL.program) (hf : wt_program cfg f) (hfa : RuntimeCallsAgree f)
    (h : rtlPrefix cfg inlineCfg f = .OK q) : wt_program cfg q := by
  let P : RTL.program → Prop := fun p => wt_program cfg p ∧ RuntimeCallsAgree p
  unfold rtlPrefix at h
  refine total_wt (print_wt _) _ ?_ q h
  refine partial_wt (fun p p' h hp => unusedglob_transf_program_wt cfg p p' hp h) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine partial_wt (partial_if_wt _ hdc (fun _ h => h)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine partial_wt (Q := wt_program cfg) (P := P)
    (partial_if_wt _
      (fun p p' h hp => CSEtyping.transf_program_wt cfg p p'
        (RuntimeCalls.cse_premise p hp.2) h hp.1)
      (fun _ h => h.1)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (total_if_wt _ (P := P) (fun p hp =>
    ⟨renumber_transf_program_wt cfg p hp.1, RuntimeCalls.renumber_agree p hp.2⟩)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (total_if_wt _ (P := P) (fun p hp => ⟨hcp p hp.1, hcpA p hp.2⟩)) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (P := P) (fun p hp =>
    ⟨renumber_transf_program_wt cfg p hp.1, RuntimeCalls.renumber_agree p hp.2⟩) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine partial_wt (P := P) (fun p p' h hp => ⟨inlining_preserves_wt cfg inlineCfg p p' h hp.1,
    inlining_preserves_agree cfg inlineCfg p p' h hp.1 hp.2⟩) _ ?_
  refine total_wt (print_wt _) _ ?_
  refine total_wt (total_if_wt _ (P := P) (fun p hp =>
    ⟨tailcall_transf_program_wt cfg p hp.1, RuntimeCalls.tailcall_agree cfg p hp.2⟩)) _ ?_
  refine total_wt (print_wt _) _ ?_
  intro p hp
  cases hp
  exact ⟨hf, hfa⟩


/-! ## Constprop and Deadcode discharged -/

theorem constprop_preserves_wt (cfg : CompilerConfig) :
    ConstpropPreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg :=
  fun p hp => constprop_transf_program_wt cfg p hp

theorem constprop_preserves_agree (cfg : CompilerConfig) :
    ConstpropPreservesAgree (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg :=
  fun p hp => constprop_transf_program_agree cfg p hp

theorem deadcode_preserves_wt (cfg : CompilerConfig) :
    DeadcodePreservesWT (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg :=
  fun p p' h hp => deadcode_transf_program_wt cfg p p' hp h

/-- `rtlPrefix_wt_of_agree` with every pass hypothesis discharged: only the
input's typing and runtime-call agreement remain. -/
theorem rtlPrefix_wt_of_agree_discharged (cfg : CompilerConfig)
    (inlineCfg : Inlining.InliningConfig)
    (f q : RTL.program) (hf : wt_program cfg f) (hfa : RuntimeCallsAgree f)
    (h : rtlPrefix cfg inlineCfg f = .OK q) : wt_program cfg q :=
  rtlPrefix_wt_of_agree cfg inlineCfg (constprop_preserves_wt cfg)
    (deadcode_preserves_wt cfg) (constprop_preserves_agree cfg) f q hf hfa h

/-- From Cminor: Selection and RTLgen produce a well-typed RTL program with
agreeing runtime calls, so the program reaching register allocation is well
typed. -/
theorem cminorPrefix_wt
    [i64 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (zOfNat 53) (zOfNat 1024)]
    [i32 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (zOfNat 24) (zOfNat 128)]
    (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (oracle : Selection.SelectionOracle)
    {p : Cminor.program} {ps : CminorSel.program} {pr q : RTL.program}
    (hpre : Selectiontyping.SelectionPremises oracle p)
    (hs : Selection.sel_program cfg oracle p = .OK ps) (hr : RTLgen.transl_program ps = .OK pr)
    (h : rtlPrefix cfg inlineCfg pr = .OK q) : wt_program cfg q :=
  let hpr := Selectiontyping.selection_rtlgen_wt cfg hpre hs hr
  rtlPrefix_wt_of_agree_discharged cfg inlineCfg pr q hpr.1 hpr.2 h

end

end CompCert4Lean.Driver.CompilerTyping
