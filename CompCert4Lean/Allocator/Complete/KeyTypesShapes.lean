import CompCert4Lean.Allocator.Complete.KeyTypesStart
import CompCert4Lean.Allocator.Complete.KeyFinishLive

set_option autoImplicit false

/-!
# Block-shape premises of `KeyTypesStart.keysFit`

* `terminalAll`: nothing is live after a return or tail call, in every non-entry block of the
  final round. A return or tail call ends its block (`KeyFinishLive.tshaped_term`), whose RTL
  instruction has no successors (`KeyFinishLive.final_successors`), so least liveness has nothing
  live after it. `KeyFinish.Terminal` follows (`terminal_of_all`).
-/

namespace CompCert4Lean.Allocator.Complete.KeyTypesShapes

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyFinish ShapeMatching KeyTypesStart
open CompCert4Lean.Config (CompilerConfig)

/-- **`TerminalAll`.** -/
theorem terminalAll (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    TerminalAll cfg context f := by
  intro t h i b hb hne ins hins pre x post hx hterm z hz
  have hshape := (ShapeProof.trace_xshaped h).shape b (Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? hb)) ins hins
  rw [hx, List.map_append, List.map_cons] at hshape
  obtain ⟨hpost, hsucc⟩ := KeyFinishLive.tshaped_term hshape (by
    rcases hterm with ⟨xs, rfl⟩ | ⟨sg, tg, args, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨sg, rfl⟩)
  rw [List.map_eq_nil_iff] at hpost
  subst hpost
  rw [hx, (ShapeProof.liveAt_split).2, List.foldr_nil] at hz
  obtain ⟨b', hb', s, hs, -⟩ :=
    ((LiveLeast.analyzeLiveness_live (TraceConflicts.trace_final h).2.1) i z).2 hz
  rw [hb] at hb'; cases hb'
  rw [KeyFinishLive.final_successors h hb hne hins, hsucc] at hs
  cases hs

/-- **`KeyFinish.Terminal`**, from `terminalAll`. -/
theorem terminal_of_all (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Terminal cfg context f :=
  fun t _ h _ i b hb hne ins hins _ _ => terminalAll cfg context f t h i b hb hne ins hins

end CompCert4Lean.Allocator.Complete.KeyTypesShapes
