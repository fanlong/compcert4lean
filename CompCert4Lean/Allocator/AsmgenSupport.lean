import CompCert4Lean.Allocator.AsmgenReady
import CompCert4Lean.Backend.RTL
import CompCert4Lean.Backend.RTLSupportedOps

/-!
# Operations and chunks Asmgen supports

Part of `AsmgenReady` concerns no register choice at all. Asmgen has no x86-64
code for `Omakelong` and `Ohighlong`, for a conditional move on a float type
or under a condition whose test is a disjunction (`Cond_or`, i.e. float `!=`
and its negated forms), or for the `Many32`/`Many64` chunks. The allocator
copies operations, conditions and chunks from RTL unchanged, so these are
conditions on the RTL it receives: `RTLSupported`.

`RTLSupported` is a hypothesis, not a property of Selection's output carried
to RTL, because it does not hold after CSE. Selection avoids such `Osel`s
(`SelectOp.select_supported`, `SelectOp.select_swap`), but CSE's
`CombineOp.combine_cond` rewrites `Osel (Ccompimm Ceq 0) [.., c]` with
`c = Ocmp (Ccompf Ceq) ..` into `Osel (Cnotcompf Ceq)`, whose test is
`Cond_or`. At -O2

    int f(double a, double b, int x, int y) { int c = a == b; return c == 0 ? x : y; }

fails with `Asmgen.mk_sel`, in this port and in CompCert 3.17 alike
(`-fno-cse` avoids it). `Omakelong`/`Ohighlong` come only from `SplitLong`,
which x86-64 does not use, and no front-end pass produces `Many32`/`Many64`;
neither fact is proved here.
-/

namespace CompCert4Lean.Allocator.AsmgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op

/-- Asmgen has code for this operation on x86-64. -/
def opSupported : operation → Bool
  | .Omakelong | .Ohighlong => false
  | .Osel c ty => registerClass ty == 0 && !condIsOr c
  | _ => true

/-- Asmgen can load with this chunk (after Stacking's simplification). -/
def loadSupported (chunk : memory_chunk) : Bool :=
  (loadClass (CompCert4Lean.Backend.Stacking.simplify_load chunk)).isSome

/-- Asmgen can store with this chunk (after Stacking's simplification). -/
def storeSupported (chunk : memory_chunk) : Bool :=
  (storeClass (CompCert4Lean.Backend.Stacking.simplify_store chunk)).isSome

def rtlInstrSupported : CompCert4Lean.Backend.RTL.instruction → Bool
  | .Iop op _ _ _ => opSupported op
  | .Iload chunk _ _ _ _ => loadSupported chunk
  | .Istore chunk _ _ _ _ => storeSupported chunk
  | _ => true

/-- The hypothesis on the allocator's input: every operation and chunk has
Asmgen code. -/
def RTLSupported (f : CompCert4Lean.Backend.RTL.function) : Bool :=
  (CompCert4Lean.Lib.Maps.PTree.elements f.fn_code).all fun (_, i) => rtlInstrSupported i

def ltlInstrSupported : CompCert4Lean.Backend.LTL.instruction → Bool
  | .Lop op _ _ => opSupported op
  | .Lload chunk _ _ _ => loadSupported chunk
  | .Lstore chunk _ _ _ => storeSupported chunk
  | _ => true

/-- Support is necessary for readiness: no register assignment makes an
unsupported operation or chunk ready. -/
theorem opReady_supported (op : operation) (args : List mreg) (dst : mreg)
    (h : opReady op args dst = true) : opSupported op = true := by
  cases op <;> simp_all [opReady, opSupported]

theorem ltlInstrReady_supported (cfg : CompCert4Lean.Config.CompilerConfig) (sig : signature)
    (i : CompCert4Lean.Backend.LTL.instruction) (h : ltlInstrReady cfg sig i = true) :
    ltlInstrSupported i = true := by
  cases i with
  | Lop op args res =>
      simp only [ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true] at h
      exact opReady_supported op args res h.1
  | Lload chunk addr args dst =>
      simp only [ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true] at h
      exact h.1.1.2
  | Lstore chunk addr args src =>
      simp only [ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true] at h
      exact h.1.1.2
  | _ => rfl

/-! ## From `NoUnsupportedOps`

`RTLSupported` is `NoUnsupportedOps` plus the absence of `Osel` under a
`Cond_or` test. -/

/-- No `Osel` of the function has a `Cond_or` test. -/
def NoCondOrSel (f : CompCert4Lean.Backend.RTL.function) : Prop :=
  ∀ pc c ty args dst s, CompCert4Lean.Lib.Maps.PTree.get pc f.fn_code =
    some (.Iop (.Osel c ty) args dst s) → condIsOr c = false

theorem loadSupported_chunkOK (chunk : memory_chunk) :
    loadSupported chunk = CompCert4Lean.Backend.RTLSupportedOps.chunkOK chunk := by
  cases chunk <;> rfl

theorem storeSupported_chunkOK (chunk : memory_chunk) :
    storeSupported chunk = CompCert4Lean.Backend.RTLSupportedOps.chunkOK chunk := by
  cases chunk <;> rfl

theorem rtlSupported_of_noUnsupportedOps (f : CompCert4Lean.Backend.RTL.function)
    (h : CompCert4Lean.Backend.RTLSupportedOps.NoUnsupportedOps f) (hsel : NoCondOrSel f) :
    RTLSupported f = true := by
  unfold RTLSupported
  rw [List.all_eq_true]
  rintro ⟨pc, i⟩ hmem
  have hget := CompCert4Lean.Lib.Maps.PTree.elements_complete_proof f.fn_code pc i hmem
  have hi := h pc i hget
  cases i with
  | Iop op args dst s =>
      cases op <;> simp_all [rtlInstrSupported, opSupported,
        CompCert4Lean.Backend.RTLSupportedOps.instrOK,
        CompCert4Lean.Backend.RTLSupportedOps.opOK.eq_def]
      rename_i c ty
      cases ty <;> simp_all [registerClass, hsel pc c _ args dst s hget]
  | Iload chunk _ _ _ _ =>
      simpa [rtlInstrSupported, loadSupported_chunkOK,
        CompCert4Lean.Backend.RTLSupportedOps.instrOK] using hi
  | Istore chunk _ _ _ _ =>
      simpa [rtlInstrSupported, storeSupported_chunkOK,
        CompCert4Lean.Backend.RTLSupportedOps.instrOK] using hi
  | _ => rfl

end CompCert4Lean.Allocator.AsmgenReady
