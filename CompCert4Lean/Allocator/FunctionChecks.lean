import CompCert4Lean.Allocator.AsmgenPipeline

/-!
# Executable checks for the per-function Asmgen premises

`AsmgenComplete.FunctionPremises` lists what `asmgen_accepts` needs of each
allocated function beyond `AsmgenReady`. None of these premises can be proved
outright:

* `enumerate`: Linearize's enumeration is an untrusted oracle, as in CompCert
  (`Linearizeaux.enumerate_aux`), whose proposal `Linearize.enumerate`
  validates: no node twice, every reachable node present. For the port's
  service, `Prototype.enumerateBlocks`, the proposal always passes once the
  Kildall reachability analysis behind `Linearize.reachable` converges within
  its fuel (`Prototype.EnumerateValid.enumerateBlocks_valid`). That
  convergence is a resource limit (`PrimIter.num_iterations`, 10^12 steps),
  checked here (`reachableConvergesB`); `enumerateB` checks the premise for
  any service.
* `frame`: Stacking's frame size must not exceed `Ptrofs.max_unsigned`.
  Cminorgen bounds the locals' block by the same limit (`StackFits`), and the
  frame adds the spill slots, outgoing arguments and callee-save area on top,
  so valid C can exceed it and Stacking must reject the function. It is a
  resource-limit hypothesis, checked on the Linear function the pipeline hands
  to Stacking (`frameB`).
* `code`: Asmgen's code must have at most `Ptrofs.max_unsigned` instructions.
  Nothing in the pipeline bounds a function's length, so this is also a
  resource-limit hypothesis (`codeB`), unreachable in practice.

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

/-- Linearize's reachability analysis converges on the tunnelled function. -/
def reachableConvergesB (tf : LTLFunction) : Bool :=
  (CompCert4Lean.Backend.Linearize.reachable_aux
    (CompCert4Lean.Backend.Tunneling.tunnel_function tf)).isSome

theorem reachableConvergesB_sound {tf : LTLFunction} (h : reachableConvergesB tf = true) :
    CompCert4Lean.Backend.Linearize.reachable_aux
      (CompCert4Lean.Backend.Tunneling.tunnel_function tf) ≠ none := by
  unfold reachableConvergesB at h
  intro hn; rw [hn] at h; cases h

/-- The Linear function the pipeline hands to Stacking, if Linearize and (under `-g`)
Debugvar succeed. -/
def stackingInput (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (tf : LTLFunction) : Option LinearFunction :=
  match linearOf service tf with
  | .OK lf =>
      match debugStage cfg lf with
      | .OK lf' => some lf'
      | .Error _ => none
  | .Error _ => none

theorem stackingInput_of_reaches {cfg : Cfg}
    {service : CompCert4Lean.Backend.Linearize.EnumerationService} {tf : LTLFunction}
    {lf' : LinearFunction} (h : ReachesStacking cfg service tf lf') :
    stackingInput cfg service tf = some lf' := by
  obtain ⟨lf, hl, hd⟩ := h
  simp only [stackingInput, hl, hd]

/-- Stacking's frame size test, as `Stacking.transf_function` runs it. -/
def frameFitsB (cfg : Cfg) (lf : LinearFunction) : Bool :=
  match CompCert4Lean.Lib.Coqlib.zlt CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned
      (CompCert4Lean.X86.Stacklayout.make_env cfg
        (CompCert4Lean.Backend.Bounds.function_bounds cfg lf)).fe_size with
  | .left _ => false
  | .right _ => true

theorem frameFitsB_sound {cfg : Cfg} {lf : LinearFunction} (h : frameFitsB cfg lf = true) :
    FrameFits cfg lf := by
  unfold frameFitsB at h
  split at h
  · cases h
  · rename_i hge _
    exact fun hlt => Int.not_le.mpr hlt hge

/-- `FunctionPremises.frame`, checked on the function's Stacking input. -/
def frameB (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (tf : LTLFunction) : Bool :=
  match stackingInput cfg service tf with
  | some lf' => frameFitsB cfg lf'
  | none => true

theorem frameB_sound {cfg : Cfg} {service : CompCert4Lean.Backend.Linearize.EnumerationService}
    {tf : LTLFunction} (h : frameB cfg service tf = true) :
    ∀ lf', ReachesStacking cfg service tf lf' → FrameFits cfg lf' := by
  intro lf' hr
  unfold frameB at h
  rw [stackingInput_of_reaches hr] at h
  exact frameFitsB_sound h

/-- Asmgen's code size test, as `Asmgen.transf_function` runs it. -/
def codeFitsB (mf : CompCert4Lean.Backend.Mach.function) : Bool :=
  match CompCert4Lean.X86.Asmgen.transl_function mf with
  | .OK tf =>
      match CompCert4Lean.Lib.Coqlib.zlt CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned
          (CompCert4Lean.Lib.Coqlib.list_length_z tf.fn_code) with
      | .left _ => false
      | .right _ => true
  | .Error _ => true

theorem codeFitsB_sound {mf : CompCert4Lean.Backend.Mach.function} (h : codeFitsB mf = true) :
    CodeFits mf := by
  intro tf htf
  unfold codeFitsB at h
  rw [htf] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hge _
    exact fun hlt => Int.not_le.mpr hlt hge

/-- `FunctionPremises.code`, checked on the Mach function Stacking produces. -/
def codeB (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService)
    (tf : LTLFunction) : Bool :=
  match stackingInput cfg service tf with
  | some lf' =>
      match CompCert4Lean.Backend.Stacking.transf_function cfg lf' with
      | .OK mf => codeFitsB mf
      | .Error _ => true
  | none => true

theorem codeB_sound {cfg : Cfg} {service : CompCert4Lean.Backend.Linearize.EnumerationService}
    {tf : LTLFunction} (h : codeB cfg service tf = true) :
    ∀ lf' mf, ReachesStacking cfg service tf lf' →
      CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf → CodeFits mf := by
  intro lf' mf hr hs
  unfold codeB at h
  rw [stackingInput_of_reaches hr] at h
  dsimp only at h
  rw [hs] at h
  exact codeFitsB_sound h

end CompCert4Lean.Allocator.AsmgenReady
