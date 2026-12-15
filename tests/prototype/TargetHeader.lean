import CompCert4Lean.Prototype.Main

open Lean CompCert4Lean CompCert4Lean.Prototype

namespace TargetHeaderTest

theorem encodeHeader_eq (input : Json) (target : X86.Asm.program) :
    encodeHeader (targetHeader input) target = encodeTarget input target := by
  rfl

def originalCompileJson (value : Json) : CodecResult Json := do
  let (source, fresh) ← decodeSource value
  let configuration ← decodeConfiguration value
  let allocationContext ← decodeAllocationContext value
  let inlining ← decodeInlining value
  match Driver.Compiler.transf_c_program false configuration (selectionFor configuration) inlining
      (Allocator.regalloc configuration allocationContext) enumeration fresh source with
  | .Error errors => throw ("Lean compiler: " ++ errorText errors)
  | .OK target => encodeTarget value target

/-- The default CLI pipeline is the one before `--allocator=complete` existed. -/
theorem compileJson_eq (value : Json) : compileJson false value = originalCompileJson value := by
  rfl

def completeCompileJson (value : Json) : CodecResult Json := do
  let (source, fresh) ← decodeSource value
  let configuration ← decodeConfiguration value
  let allocationContext ← decodeAllocationContext value
  let inlining ← decodeInlining value
  match Driver.Compiler.transf_c_program true configuration (selectionForComplete configuration)
      inlining (Allocator.Complete.regalloc configuration allocationContext) enumeration fresh
      source with
  | .Error errors => throw ("Lean compiler: " ++ errorText errors)
  | .OK target => encodeTarget value target

/-- `--allocator=complete` runs the completeness theorem's pipeline. -/
theorem compileJson_complete_eq (value : Json) :
    compileJson true value = completeCompileJson value := by
  rfl

/-- The option parser: no option and `--allocator=default` select the default
pipeline, `--allocator=complete` the completeness pipeline. -/
example (args : List String) :
    allocatorOption ("--allocator=complete" :: args) = some (true, args) := rfl
example (args : List String) :
    allocatorOption ("--allocator=default" :: args) = some (false, args) := rfl
example : allocatorOption ["in.json", "out.json"] = some (false, ["in.json", "out.json"]) := by
  simp [allocatorOption]
example : allocatorOption ["--allocator-report", "in.json", "out.json"] =
    some (false, ["--allocator-report", "in.json", "out.json"]) := by
  simp [allocatorOption]
example : allocatorOption ["--allocator=irc", "in.json", "out.json"] = none := by
  simp [allocatorOption]

#print axioms encodeHeader_eq
#print axioms compileJson_eq
#print axioms compileJson_complete_eq

end TargetHeaderTest
