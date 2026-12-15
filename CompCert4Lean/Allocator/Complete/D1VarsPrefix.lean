import CompCert4Lean.Allocator.Complete.D1Kinds

set_option autoImplicit false

/-!
# The window's end variables are a prefix of the round's

`D1Ctx.vars_prefix`: the final function `F` agrees with the window's end state `s'` on every
variable index below `s'.variables.size`. The block's recorded run (`SpillIncoming.Ran`) ends with
a prefix of `F.variables`, and the rest of the block, run from `s'`, only pushes variables.
-/

namespace CompCert4Lean.Allocator.Complete.D1Kinds

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open Common.AST Backend Backend.Locations X86.Machregs

theorem D1Ctx.vars_prefix {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness}
    {spilled : IndexSet} {round n : Nat} {F : XFunction} {L : Liveness}
    {rec : Nat → SpillState × SpillState} {j : Nat} {pre : List XInstruction} {J : XInstruction}
    {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState} {u : Nat}
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) :
    ∀ i < s'.variables.size, F.variables[i]? = s'.variables[i]? := by
  obtain ⟨b, hb, -⟩ := h.win.exp.block
  obtain ⟨b0, b', hb0, hb', -, hrun, -, -, -, -, hpre⟩ := (h.rec_ok j b hb).1
  obtain ⟨b0', hb0', hsplit⟩ := h.win.exp.orig
  rw [hb0] at hb0'; cases hb0'
  rw [hsplit, ← SpillStep.blockTouches_eq hb0] at hrun
  obtain ⟨sA, hA, hrest⟩ := SpillWindows.run_forM_append pre (J :: rest) hrun
  rw [h.win.run] at hA; cases hA
  obtain ⟨sB, hB, hpost⟩ := SpillWindows.run_forM_cons hrest
  rw [h.win.exp.run] at hB; cases hB
  have hext := SpillIncoming.run_ext spilled (SpillTraversal.roundAge round) _ rest _ _ hpost
  intro i hi
  exact (hpre i (Nat.lt_of_lt_of_le hi hext.1)).trans (hext.2.1 i hi)

end CompCert4Lean.Allocator.Complete.D1Kinds
