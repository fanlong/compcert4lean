import CompCert4Lean.Allocator.KeyFinishPremises
import CompCert4Lean.Allocator.XTLEdgeProof
import CompCert4Lean.Allocator.ShapeProof
import CompCert4Lean.Allocator.LiveLeast

set_option autoImplicit false

/-!
# Liveness after calls, builtins, returns and tail calls (`KeyFinish.ClobberDead`, `Terminal`)

`Terminal`: a return or tail call ends its final block (the block grammar `TShaped`), and the
block of an RTL return or tail call has no successors (`XTLEdge.FinalCFG`), so the least
liveness (`LiveLeast.analyzeLiveness_live`) has nothing live after it.
-/

namespace CompCert4Lean.Allocator.KeyFinishLive

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator BudgetAnnotation ShapeKeys KeyFinish ShapeMatching
open CompCert4Lean.Config (CompilerConfig)

/-! ## The CFG of the final round -/

/-- A non-entry final block has the compact indices of its RTL instruction's successors. -/
theorem final_successors {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (h : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) (hne : i ≠ t.function.entry) {ins : RTL.instruction}
    (hins : PTree.get b.source f.fn_code = some ins) :
    b.successors = (RTL.successors_instr ins).map fun s =>
      (compactIndices (PTree.elements f.fn_code).toArray)[regKey s]?.getD 0 := by
  obtain ⟨types, -, hsplit, hbuild, -⟩ := XTLEdge.trace_build h
  obtain ⟨hrel, hsame⟩ := XTLEdge.trace_rel h
  obtain ⟨hsz, hent, hall⟩ := (XTLEdge.buildXTL_final hsplit hbuild).transfer hrel hsame
  have hbl : i < t.function.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hi : i < (PTree.elements f.fn_code).toArray.size := by
    have : i ≠ (PTree.elements f.fn_code).toArray.size := hent ▸ hne
    rw [hsz] at hbl
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hbl) this
  obtain ⟨b', hb', hs, hsu⟩ := hall i hi
  rw [hb] at hb'; cases hb'
  have hget := PTree.elements_complete_proof _ _ _
    (List.mem_toArray.mp (Array.getElem_mem hi))
  have hget' : PTree.get b.source f.fn_code = some (PTree.elements f.fn_code).toArray[i].2 := by
    rw [hs]; exact hget
  cases Option.some.inj (hins.symm.trans hget')
  exact hsu

/-! ## Returns and tail calls end their blocks -/

theorem last_tok {A B ms : List Tok} {T X : Tok} (h : A ++ T :: B = ms ++ [X]) (hms : AllMv ms)
    (hT : T ≠ .mv) : B = [] ∧ T = X := by
  rcases List.eq_nil_or_concat B with rfl | ⟨L, y, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact ⟨rfl, this.2⟩
  · have h' : (A ++ T :: L) ++ [y] = ms ++ [X] := by simpa using h
    have := List.append_inj' h' rfl
    exact (hT (hms T (this.1 ▸ by simp))).elim

def Term (T : Tok) : Prop := T = .ret ∨ ∃ sg, T = .tailcall sg

/-- In the block grammar, a return or tail call is the last token, of a return or tail call. -/
theorem tshaped_term {ins : RTL.instruction} {A B : List Tok} {T : Tok}
    (h : TShaped ins (A ++ T :: B)) (hT : Term T) : B = [] ∧ RTL.successors_instr ins = [] := by
  have hmv : T ≠ .mv := by rcases hT with rfl | ⟨_, rfl⟩ <;> nofun
  have hmem : T ∈ A ++ T :: B := by simp
  have nm : ∀ ms : List Tok, AllMv ms → T ∉ ms := fun ms hms hm => hmv (hms T hm)
  cases ins with
  | Itailcall => obtain ⟨ms, hms, e⟩ := h; exact ⟨(last_tok e hms hmv).1, rfl⟩
  | Ireturn => obtain ⟨ms, hms, e⟩ := h; exact ⟨(last_tok e hms hmv).1, rfl⟩
  | Inop s =>
    obtain ⟨ms, hms, e⟩ := h
    rcases hT with rfl | ⟨_, rfl⟩ <;> cases (last_tok e hms hmv).2
  | Icond c a s1 s2 =>
    obtain ⟨ms, hms, e⟩ := h
    rcases hT with rfl | ⟨_, rfl⟩ <;> cases (last_tok e hms hmv).2
  | Ijumptable a tbl =>
    obtain ⟨ms, hms, e⟩ := h
    rcases hT with rfl | ⟨_, rfl⟩ <;> cases (last_tok e hms hmv).2
  | Istore =>
    obtain ⟨ms, hms, e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hm | hm
    · exact (nm ms hms hm).elim
    all_goals rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
  | Icall =>
    obtain ⟨ms, ms', hms, hms', e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hm | hm | hm) | hm
    · exact (nm ms hms hm).elim
    · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
    · exact (nm ms' hms' hm).elim
    · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
  | Ibuiltin =>
    obtain ⟨ms, ms', hms, hms', e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hm | hm | hm) | hm
    · exact (nm ms hms hm).elim
    · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
    · exact (nm ms' hms' hm).elim
    · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
  | Iop =>
    obtain ⟨ms, ms', hms, hms', e | e⟩ := h <;> rw [e] at hmem <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with (hm | hm) | hm
      · exact (nm ms hms hm).elim
      · exact (nm ms' hms' hm).elim
      · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
    · rcases hmem with (hm | hm | hm) | hm
      · exact (nm ms hms hm).elim
      · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
      · exact (nm ms' hms' hm).elim
      · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
  | Iload =>
    obtain ⟨ms, ms', hms, hms', e | e⟩ := h <;> rw [e] at hmem <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with (hm | hm) | hm
      · exact (nm ms hms hm).elim
      · exact (nm ms' hms' hm).elim
      · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
    · rcases hmem with (hm | hm | hm) | hm
      · exact (nm ms hms hm).elim
      · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm
      · exact (nm ms' hms' hm).elim
      · rcases hT with rfl | ⟨_, rfl⟩ <;> cases hm

/-- **`KeyFinish.Terminal`.** Nothing is live after a return or tail call. -/
theorem terminal (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Terminal cfg context f := by
  intro t origin h _ i b hb hne ins hins _ _ pre x post hx hterm z hz
  have hshape := (ShapeProof.trace_xshaped h).shape b (Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? hb)) ins hins
  rw [hx, List.map_append, List.map_cons] at hshape
  obtain ⟨hpost, hsucc⟩ := tshaped_term hshape (by
    rcases hterm with ⟨xs, rfl⟩ | ⟨sg, tg, args, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨sg, rfl⟩)
  rw [List.map_eq_nil_iff] at hpost
  subst hpost
  rw [hx, (ShapeProof.liveAt_split).2, List.foldr_nil] at hz
  obtain ⟨b', hb', s, hs, -⟩ :=
    ((LiveLeast.analyzeLiveness_live (TraceConflicts.trace_final h).2.1) i z).2 hz
  rw [hb] at hb'; cases hb'
  rw [final_successors h hb hne hins, hsucc] at hs
  cases hs

end CompCert4Lean.Allocator.KeyFinishLive
