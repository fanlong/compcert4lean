import CompCert4Lean.Allocator.Complete.MoveKeysProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof

set_option autoImplicit false

/-!
# `MoveKeysProof.MoveRoots`

The block of an RTL move `dst := src` defines only variables without an owner and the root
`makeBlock` writes for `dst`, as for any block (`KeyFinishProof.rootDefs_at`).
-/

namespace CompCert4Lean.Allocator.Complete.MoveRootsProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete

/-- **`MoveRoots`**. -/
theorem moveRoots (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    MoveKeysProof.MoveRoots cfg context f := by
  intro t origin ht hor i b hb hi src dst s hget x hx z hz k hk
  have h := KeyFinishProof.rootDefs_at ht hor hb hi hget
    (fun _ _ _ _ e => by cases e) x hx z hz k hk
  rw [KeyFinishProof.resKey_eq] at h
  simpa [RTL.instr_defs] using h

end CompCert4Lean.Allocator.Complete.MoveRootsProof
