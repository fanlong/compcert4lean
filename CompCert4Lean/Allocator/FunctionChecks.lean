import CompCert4Lean.Allocator.AsmgenPipeline

/-!
# Executable checks for the per-function Asmgen premises

`AsmgenComplete.FunctionPremises` lists what `asmgen_accepts` needs of each
allocated function beyond `AsmgenReady`. None of these premises can be proved
outright:

* `enumerate`: Linearize's enumeration is an untrusted oracle, as in CompCert
  (`Linearizeaux.enumerate_aux`), whose proposal `Linearize.enumerate`
  validates: no node twice, every reachable node present. The port's service
  is `Prototype.enumerateBlocks`, a fuel-bounded traversal over hash sets.
  The premise is about that oracle, so it stays a hypothesis, checked here
  (`enumerateB`).

Each check is a `Bool` that the allocation report runs on every allocated
function (`tests/allocator/asmgen_ready.py`), with a soundness theorem.
-/

namespace CompCert4Lean.Allocator.AsmgenReady

open CompCert4Lean.Common.Errors

/-- Linearize's enumeration oracle succeeds on the tunnelled function. -/
def enumerateB (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (tf : LTLFunction) : Bool :=
  match CompCert4Lean.Backend.Linearize.enumerate service
      (CompCert4Lean.Backend.Tunneling.tunnel_function tf) with
  | .OK _ => true
  | .Error _ => false

theorem enumerateB_sound {service : CompCert4Lean.Backend.Linearize.EnumerationService}
    {tf : LTLFunction} (h : enumerateB service tf = true) :
    Succeeds (CompCert4Lean.Backend.Linearize.enumerate service
      (CompCert4Lean.Backend.Tunneling.tunnel_function tf)) := by
  unfold enumerateB at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h

end CompCert4Lean.Allocator.AsmgenReady
