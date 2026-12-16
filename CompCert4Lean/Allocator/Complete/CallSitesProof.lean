import CompCert4Lean.Allocator.Complete.CallPremises
import CompCert4Lean.Allocator.Complete.SlotBuild
import CompCert4Lean.Allocator.Complete.SpillPreserve
import CompCert4Lean.Allocator.Complete.TraceConflicts

/-!
# The call sites of the final round

`callSites` proves `CallPremises.CallSites`: in the final round, every call's result is the
machine variable of `loc_result`, and every call's and tail call's arguments are fixed, position
by position, to `loc_arguments`.

`buildXTL` places them so (`SlotBuild.CallI`); dead-code elimination keeps calls whole; spilling
renames only the target. The variable table only grows by unfixed variables (`XTLFixed.Ext`), so
the fixed locations survive.
-/

namespace CompCert4Lean.Allocator.Complete.CallSitesProof

open CompCert4Lean.Allocator.Complete XTLFixed SlotBuild SpillPreserve
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Config (CompilerConfig)

/-- The call-site facts relative to a variable table. -/
def CallV (cfg : CompilerConfig) (V : Array Variable) : XInstruction → Prop
  | .call sg _ locs res => FixedList V (X86.Conventions1.loc_arguments cfg sg) locs ∧
      ∃ m, X86.Conventions1.loc_result sg = .One m ∧ res = [machineIndex m]
  | .tailcall sg _ locs => FixedList V (X86.Conventions1.loc_arguments cfg sg) locs
  | _ => True

theorem fixedList_ext {a b : Array Variable} (he : Ext a b) :
    ∀ {L : List (rpair loc)} {xs : List Nat}, FixedList a L xs → FixedList b L xs
  | _, _, .nil => .nil
  | _, _, .cons ⟨l, h1, h2⟩ t => .cons ⟨l, h1, (SlotShape.ext_fixedAt he _).trans h2⟩ (fixedList_ext he t)

theorem callV_ext {cfg : CompilerConfig} {a b : Array Variable} (he : Ext a b) {x : XInstruction}
    (h : CallV cfg a x) : CallV cfg b x := by
  cases x <;> simp only [CallV] at h ⊢
  · exact ⟨fixedList_ext he h.1, h.2⟩
  · exact fixedList_ext he h

theorem callV_erase {cfg : CompilerConfig} {V : Array Variable} {x : XInstruction}
    (h : CallV cfg V x) : ∀ y, erase y = erase x → CallV cfg V y := by
  intro y hy
  cases x <;> cases y <;> simp only [erase, reduceCtorEq, XInstruction.call.injEq,
    XInstruction.tailcall.injEq, true_and] at hy <;> simp only [CallV] at h ⊢
  · obtain ⟨rfl, rfl, rfl⟩ := hy; exact h
  · obtain ⟨rfl, rfl⟩ := hy; exact h

theorem callV_helpers (cfg : CompilerConfig) (V : Array Variable) : Helpers (CallV cfg V) :=
  fun _ _ => ⟨trivial, trivial, trivial⟩

theorem callV_of_not_callLike {cfg : CompilerConfig} {V : Array Variable} {x : XInstruction}
    (h : ¬ SlotShape.CallLike x) : CallV cfg V x := by
  cases x <;> first | trivial | exact absurd trivial h

theorem callV_of_blockOK {cfg : CompilerConfig} {V : Array Variable} {code : List XInstruction}
    (h : BlockOK cfg V code) : ∀ x ∈ code, CallV cfg V x := by
  rcases h with hp | ⟨mv, c, post, locs, rfl, hc, -, hm, hp⟩
  · exact fun x hx => callV_of_not_callLike (hp x hx).1
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · rcases hm with ⟨rfl, -⟩ | ⟨s, y, rfl, -, -⟩ | ⟨srcs, it, ft, rfl, -⟩ <;>
      simp only [List.not_mem_nil, List.mem_singleton] at hx <;> subst hx <;> trivial
  · cases x <;> simp only [CallI] at hc <;> simp only [CallV]
    · obtain ⟨rfl, -, h1, h2⟩ := hc; exact ⟨h1, h2⟩
    · obtain ⟨rfl, -, h1, -⟩ := hc; exact h1
  · exact callV_of_not_callLike (hp x hx).1

theorem blocksQ_of {Q : Nat → XInstruction → Prop} {blocks : Array XBlock} (h : BlocksQ Q blocks)
    (P : XInstruction → Prop) (hQ : ∀ k y, Q k y → P y) :
    ∀ b ∈ blocks.toList, ∀ x ∈ b.instructions, P x := by
  intro b hb x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact hQ k x (h k _ (by simp at hk; simp [hk]) x hx)

theorem dce_callV {cfg : CompilerConfig} (g : XFunction) (L : Liveness)
    (h : ∀ b ∈ g.blocks.toList, ∀ x ∈ b.instructions, CallV cfg g.variables x) :
    BlocksQ (fun _ => CallV cfg g.variables) (eliminateDeadCode g L).1.blocks := by
  refine SpillPreserve.eliminateDeadCode_preserves g L _ fun k b hb x hx A y hy => ?_
  have hx' := h b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) x hx
  rcases eliminateInstruction_cases g x A y hy with rfl | he | ⟨ss, ds, it, ft, rfl, hy'⟩
  · exact hx'
  · exact callV_erase hx' y he
  · rcases hy' with ⟨s, d, -, rfl⟩ | ⟨pairs, -, rfl⟩ <;> trivial

theorem fixedList_get {V : Array Variable} :
    ∀ {L : List (rpair loc)} {xs : List Nat}, FixedList V L xs →
      ∀ j (h1 : j < xs.length) (h2 : j < L.length), ∃ l, L[j] = .One l ∧ fixedAt V xs[j] = some l
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons ⟨l, h, hf⟩ _, 0, _, _ => ⟨l, h, hf⟩
  | _, _, .cons _ t, j + 1, h1, h2 =>
      fixedList_get t j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem argsFixed_of {cfg : CompilerConfig} {f : XFunction} {sg : signature} {locs : List Nat}
    (h : FixedList f.variables (X86.Conventions1.loc_arguments cfg sg) locs) :
    CallPremises.ArgsFixed cfg f sg locs := by
  have hl := h.length_eq
  refine ⟨hl, ?_, fun j h1 h2 => ?_⟩
  · rw [hl]; exact (loc_arguments_allOne cfg sg).2.symm
  · obtain ⟨l, hl, hf⟩ := fixedList_get h j h1 h2
    exact ⟨fixedAt_lt hf, l, hl, variableInfo_of_fixedAt hf⟩

/-- **The call sites of the final round.** -/
theorem callSites (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    CallPremises.CallSites cfg context f := by
  intro t ht
  obtain ⟨types, hb⟩ := trace_initial ht
  have h0 := fun b hb' => callV_of_blockOK (buildXTL_blockOK hb b hb')
  have hd := dce_callV (cfg := cfg) t.initial t.initialLiveness h0
  have hfin : ∀ b ∈ t.function.blocks.toList, ∀ x ∈ b.instructions,
      CallV cfg t.function.variables x := by
    rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
    · rw [he]; exact blocksQ_of hd _ fun _ _ h => h
    · have hq := insertSpills_preserves _ hd (fun maxAge k b hkb x hxb =>
        spillInstruction_codeP (callV_helpers _ _) sp maxAge x (callV_erase (hd k b hkb x hxb))) hs
      exact blocksQ_of hq _ fun _ _ h => callV_ext (insertSpills_ext hs) h
  intro b hb' x hx
  have := hfin b hb' x hx
  cases x <;> simp only [CallV] at this <;> simp only [CallPremises.CallFixed]
  · exact ⟨this.2, argsFixed_of this.1⟩
  · exact argsFixed_of this

end CompCert4Lean.Allocator.Complete.CallSitesProof
