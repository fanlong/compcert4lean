import CompCert4Lean.Allocator.Complete.KeyFinishPremises
import CompCert4Lean.Allocator.Complete.XTLEdgeProof
import CompCert4Lean.Allocator.Complete.ShapeProof
import CompCert4Lean.Allocator.Complete.LiveLeast
import CompCert4Lean.Allocator.Complete.EntryLiveRoots
import CompCert4Lean.Allocator.Complete.ElimOperandsProof

set_option autoImplicit false

/-!
# Liveness after calls, builtins, returns and tail calls (`KeyFinish.ClobberDead`, `Terminal`)

`Terminal`: a return or tail call ends its final block (the block grammar `TShaped`), and the
block of an RTL return or tail call has no successors (`XTLEdge.FinalCFG`), so the least
liveness (`LiveLeast.analyzeLiveness_live`) has nothing live after it.
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinishLive

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyFinish ShapeMatching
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

/-- A token that is neither a move nor the branch sits where the block grammar puts its core. -/
theorem tok_pos {A B : List XInstruction} {y : XInstruction} {ms rest : List Tok} {T : Tok}
    {s : RTL.node} (hL : (A ++ y :: B).map xtok = ms ++ T :: rest) (hms : AllMv ms)
    (hr : ∀ u ∈ rest, u = .mv ∨ u = .branch s) (hy : xtok y ≠ .mv) (hy' : xtok y ≠ .branch s) :
    A.length = ms.length := by
  rw [List.map_append, List.map_cons] at hL
  rcases List.append_eq_append_iff.mp hL with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil => rw [List.append_nil] at h1; rw [h1, List.length_map]
    | cons u a'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact (hy (hms _ (by rw [h1, ← h2.1]; simp))).elim
  · cases c' with
    | nil => rw [List.append_nil] at h1; rw [← h1, List.length_map]
    | cons u c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases hr (xtok y) (by rw [h2.2]; simp) with h | h
        · exact (hy h).elim
        · exact (hy' h).elim

/-- Two splits of a list at elements of the same index agree. -/
theorem split_eq {α : Type} {A B C D : List α} {y y' : α} (h : A ++ y :: B = C ++ y' :: D)
    (hl : A.length = C.length) : A = C ∧ y = y' ∧ B = D := by
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  simp only [List.cons.injEq] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem tshaped_call {ins : RTL.instruction} {A B : List Tok} {sg : signature}
    (h : TShaped ins (A ++ .call sg :: B)) :
    ∃ csg ros rargs dst succ, ins = .Icall csg ros rargs dst succ := by
  have hmem : Tok.call sg ∈ A ++ .call sg :: B := by simp
  have nm : ∀ ms : List Tok, AllMv ms → Tok.call sg ∉ ms := fun ms hms hm => nomatch hms _ hm
  cases ins with
  | Icall csg ros rargs dst succ => exact ⟨_, _, _, _, _, rfl⟩
  | Inop | Itailcall | Ireturn | Icond | Ijumptable | Istore =>
    obtain ⟨ms, hms, e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hm | hm <;> first | exact (nm ms hms hm).elim | cases hm
  | Ibuiltin =>
    obtain ⟨ms, ms', hms, hms', e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hm | hm | hm) | hm
    · exact (nm ms hms hm).elim
    · cases hm
    · exact (nm ms' hms' hm).elim
    · cases hm
  | Iop | Iload =>
    obtain ⟨ms, ms', hms, hms', e | e⟩ := h <;> rw [e] at hmem <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with (hm | hm) | hm
      · exact (nm ms hms hm).elim
      · exact (nm ms' hms' hm).elim
      · cases hm
    · rcases hmem with (hm | hm | hm) | hm
      · exact (nm ms hms hm).elim
      · cases hm
      · exact (nm ms' hms' hm).elim
      · cases hm

theorem tshaped_builtin {ins : RTL.instruction} {A B : List Tok} {ef : external_function}
    (h : TShaped ins (A ++ .builtin ef :: B)) :
    ∃ rargs rres succ, ins = .Ibuiltin ef rargs rres succ := by
  have hmem : Tok.builtin ef ∈ A ++ .builtin ef :: B := by simp
  have nm : ∀ ms : List Tok, AllMv ms → Tok.builtin ef ∉ ms := fun ms hms hm => nomatch hms _ hm
  cases ins with
  | Ibuiltin ef' rargs rres succ =>
    obtain ⟨ms, ms', hms, hms', e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hm | hm | hm) | hm
    · exact (nm ms hms hm).elim
    · cases hm; exact ⟨_, _, _, rfl⟩
    · exact (nm ms' hms' hm).elim
    · cases hm
  | Inop | Itailcall | Ireturn | Icond | Ijumptable | Istore =>
    obtain ⟨ms, hms, e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hm | hm <;> first | exact (nm ms hms hm).elim | cases hm
  | Icall =>
    obtain ⟨ms, ms', hms, hms', e⟩ := h
    rw [e] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hm | hm | hm) | hm
    · exact (nm ms hms hm).elim
    · cases hm
    · exact (nm ms' hms' hm).elim
    · cases hm
  | Iop | Iload =>
    obtain ⟨ms, ms', hms, hms', e | e⟩ := h <;> rw [e] at hmem <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with (hm | hm) | hm
      · exact (nm ms hms hm).elim
      · exact (nm ms' hms' hm).elim
      · cases hm
    · rcases hmem with (hm | hm | hm) | hm
      · exact (nm ms hms hm).elim
      · cases hm
      · exact (nm ms' hms' hm).elim
      · cases hm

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

/-! ## Unowned variables are dead at the boundaries of the built blocks -/

section Dead

open SpillLiveness

/-- Every use of a variable satisfying `P` comes after a kill of it. -/
def Crit (P : Nat → Prop) : List XInstruction → Prop
  | [] => True
  | y :: rest => (∀ x, P x → ¬ LUse y x) ∧ Crit (fun x => P x ∧ ¬ LKill y x) rest

theorem crit_live (f : XFunction) : ∀ (code : List XInstruction) (P : Nat → Prop), Crit P code →
    ∀ T x, P x → x ∈ code.foldr (liveBefore f) T → x ∈ T
  | [], _, _, _, _, _, h => h
  | y :: rest, P, ⟨h1, h2⟩, T, x, hx, h => by
      rw [List.foldr_cons] at h
      rcases liveBefore_upper f y _ x h with ⟨h, hk⟩ | hu
      · exact crit_live f rest _ h2 T x ⟨hx, hk⟩ h
      · exact (h1 x hx hu).elim

theorem crit_mono : ∀ {code : List XInstruction} {P Q : Nat → Prop}, Crit P code →
    (∀ x, Q x → P x) → Crit Q code
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, ⟨h1, h2⟩, hq =>
      ⟨fun x hx => h1 x (hq x hx), crit_mono h2 fun x hx => ⟨hq x hx.1, hx.2⟩⟩

theorem crit_append : ∀ {c1 c2 : List XInstruction} {P : Nat → Prop}, Crit P c1 →
    Crit (fun x => P x ∧ ∀ y ∈ c1, ¬ LKill y x) c2 → Crit P (c1 ++ c2)
  | [], _, _, _, h2 => crit_mono h2 fun x hx => ⟨hx, by simp⟩
  | _ :: _, _, _, ⟨h1, h1'⟩, h2 => ⟨h1, crit_append h1' (crit_mono h2 fun x hx => ⟨hx.1.1, by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx.1.2
      · exact hx.2 z hz⟩)⟩

theorem crit_nouse : ∀ {c : List XInstruction} {P : Nat → Prop},
    (∀ y ∈ c, ∀ x, P x → ¬ LUse y x) → Crit P c
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h _ List.mem_cons_self, crit_nouse fun z hz x hx =>
      h z (List.mem_cons_of_mem _ hz) x hx.1⟩

/-- A block of moves, a core instruction reading what the moves define, moves reading what the
core defines, and a last instruction reading nothing. -/
theorem crit_block {c1 c2 : List XInstruction} {core last : XInstruction} {P : Nat → Prop}
    (h1 : ∀ y ∈ c1, ∀ x, P x → ¬ LUse y x)
    (h2 : ∀ x, P x → LUse core x → ∃ y ∈ c1, LKill y x)
    (h3 : ∀ y ∈ c2, ∀ x, LUse y x → LKill core x) (h4 : ∀ x, ¬ LUse last x) :
    Crit P (c1 ++ [core] ++ c2 ++ [last]) := by
  refine crit_append (crit_append (crit_append (crit_nouse h1) ?_) ?_) (crit_nouse ?_)
  · exact crit_nouse fun y hy x hx hu => by
      simp only [List.mem_singleton] at hy; subst hy
      obtain ⟨z, hz, hk⟩ := h2 x hx.1 hu
      exact hx.2 z hz hk
  · exact crit_nouse fun y hy x hx hu => hx.2 core (by simp) (h3 y hy x hu)
  · intro y hy x _ hu
    simp only [List.mem_singleton] at hy; subst hy
    exact h4 x hu

theorem crit_tail {c1 : List XInstruction} {core : XInstruction} {P : Nat → Prop}
    (h1 : ∀ y ∈ c1, ∀ x, P x → ¬ LUse y x)
    (h2 : ∀ x, P x → LUse core x → ∃ y ∈ c1, LKill y x) : Crit P (c1 ++ [core]) := by
  refine crit_append (crit_nouse h1) (crit_nouse fun y hy x hx hu => ?_)
  simp only [List.mem_singleton] at hy; subst hy
  obtain ⟨z, hz, hk⟩ := h2 x hx.1 hu
  exact hx.2 z hz hk

open EntryLiveRoots EntryBlockProof XTLFixed EntryPremises in
theorem moveList_kill {owner : Nat → Option Nat} {S D : List Nat} {c : List XInstruction}
    (hm : moveList S D = .ok c) (hS : ∀ x ∈ S, owner x ≠ none) :
    ∀ x ∈ D, owner x = none → ∃ y ∈ c, LKill y x := by
  obtain ⟨hlen, -, k⟩ := moveList_mem hm
  intro x hx ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < S.length := hlen ▸ hi
  have hz : (S[i], D[i]) ∈ S.zip D := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  have hne : S[i] ≠ D[i] := fun e => hS _ (List.getElem_mem hi') (e ▸ ho)
  exact ⟨_, k _ _ hz hne, lkill_move _ _⟩

open EntryLiveRoots in
theorem moveList_use {S D : List Nat} {c : List XInstruction} (hm : moveList S D = .ok c) :
    ∀ y ∈ c, ∀ x, LUse y x → x ∈ S := by
  obtain ⟨-, m, -⟩ := moveList_mem hm
  intro y hy x hx
  obtain ⟨a, b, hab, -, rfl⟩ := m y hy
  rw [luse_move hx]
  exact (List.of_mem_zip hab).1

open EntryLiveRoots EntryBlockProof XTLFixed EntryPremises BudgetAnnotation in
/-- Every use in a built block of a variable no RTL register owns comes after a kill of it. -/
theorem makeBlock_crit {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} {owner : Nat → Option Nat} (hown : RangeOrigins.Owned owner R)
    (hgood : RangeOrigins.EntryGood owner info) (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    Crit (fun x => owner x = none) code := by
  have hU : ∀ r ∈ RTL.instr_uses ins, owner (useV R info r) ≠ none := fun r hr => by
    rw [ElimOperandsProof.owner_useV hown hgood ((makeBlock_uk hs h).1 r hr)]; simp
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  have nb : ∀ (n : RTL.node) x, ¬ LUse (.branch n) x := fun _ _ hx => by
    simp [LUse, instructionUses] at hx
  have own : ∀ {r : reg}, r ∈ RTL.instr_uses ins → ∀ x, owner x = none → x = useV R info r → False :=
    fun hr x hx he => hU _ hr (he ▸ hx)
  cases ins
  all_goals try dsimp only at h
  case Inop =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact crit_nouse fun y hy x _ => by simp at hy; subst hy; exact nb _ x
  case Iload chunk addr args dst succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine crit_nouse fun y hy x hx hu => ?_
    simp at hy
    rcases hy with rfl | rfl
    · simp only [LUse, instructionUses, List.mem_map] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      exact own hr _ hx rfl
    · exact nb _ x hu
  case Istore chunk addr args src succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine crit_nouse fun y hy x hx hu => ?_
    simp at hy
    rcases hy with rfl | rfl
    · simp only [LUse, instructionUses, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨r, hr, rfl⟩
      · exact own (r := src) (by simp [RTL.instr_uses]) _ hx rfl
      · exact own (r := r) (by simp [RTL.instr_uses, hr]) _ hx rfl
    · exact nb _ x hu
  case Icond cond args s1 s2 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine crit_nouse fun y hy x hx hu => ?_
    simp at hy; subst hy
    simp only [LUse, instructionUses, List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    exact own hr _ hx rfl
  case Ijumptable arg tbl =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine crit_nouse fun y hy x hx hu => ?_
    simp at hy; subst hy
    simp only [LUse, instructionUses, List.mem_singleton] at hu
    exact own (r := arg) (by simp [RTL.instr_uses]) _ hx hu
  case Ireturn res =>
    cases res with
    | none =>
        obtain ⟨rfl, rfl⟩ := run_pure h
        refine crit_nouse fun y hy x _ hu => ?_
        simp at hy; subst hy; simp [LUse, instructionUses] at hu
    | some arg =>
        dsimp only at h
        obtain ⟨m, hm⟩ := resultLocation_eq sg
        rw [hm, pure_bind] at h
        obtain ⟨c1, s1, h1, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        obtain ⟨-, u1, k1⟩ := parallel_uk h1
        have harg : arg ∈ RTL.instr_uses (RTL.Ireturn (some arg)) := by simp [RTL.instr_uses]
        refine crit_tail (fun y hy x hx hu => ?_) fun x hx hu => ?_
        · have := u1 y hy x hu
          simp at this
          exact own harg _ hx this
        · simp [LUse, instructionUses] at hu; subst hu
          rcases k1 _ (List.mem_singleton_self _) with hk | he
          · exact hk
          · simp at he; exact (own harg _ hx he).elim
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq csg
    rw [hm, pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, u2, k2⟩ := parallel_uk h2
    obtain ⟨-, u3, -⟩ := parallel_uk h3
    have huse : ∀ r ∈ args, r ∈ RTL.instr_uses (RTL.Icall csg callee args dst succ) := by
      intro r hr; cases callee <;> simp [RTL.instr_uses, hr]
    refine crit_block (fun y hy x hx hu => ?_) (fun x hx hu => ?_) (fun y hy x hu => ?_) (nb succ)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (u2 y hy x hu)
      exact own (huse r hr) _ hx rfl
    · simp only [LUse, instructionUses, List.mem_append] at hu
      rcases hu with hu | hu
      · rcases k2 x hu with hk | he
        · exact hk
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
          exact (own (huse r hr) _ hx rfl).elim
      · cases callee with
        | inl r =>
            simp [targetUses] at hu; subst hu
            exact (own (r := r) (by simp [RTL.instr_uses]) _ hx rfl).elim
        | inr _ => simp [targetUses] at hu
    · have := u3 y hy x hu
      simp at this; subst this
      show machineIndex m ∈ [machineIndex m]
      exact List.mem_singleton_self _
  case Itailcall csg callee args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, u2, k2⟩ := parallel_uk h2
    have huse : ∀ r ∈ args, r ∈ RTL.instr_uses (RTL.Itailcall csg callee args) := by
      intro r hr; cases callee <;> simp [RTL.instr_uses, hr]
    refine crit_tail (fun y hy x hx hu => ?_) fun x hx hu => ?_
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (u2 y hy x hu)
      exact own (huse r hr) _ hx rfl
    · simp only [LUse, instructionUses, List.mem_append] at hu
      rcases hu with hu | hu
      · rcases k2 x hu with hk | he
        · exact hk
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
          exact (own (huse r hr) _ hx rfl).elim
      · cases callee with
        | inl r =>
            simp [targetUses] at hu; subst hu
            exact (own (r := r) (by simp [RTL.instr_uses]) _ hx rfl).elim
        | inr _ => simp [targetUses] at hu
  case Iop op args dst succ =>
    have hsrc : ∀ x ∈ args.map (useV R info), owner x ≠ none := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact hU r (by simp [RTL.instr_uses, hr])
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      refine crit_nouse fun y hy x hx hu => ?_
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have := moveList_use hm1 y hy x hu
        simp at this
        exact own (r := a) (by simp [RTL.instr_uses]) _ hx this
      · exact nb _ x hu
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have fin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          Crit (fun x => owner x = none) (c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ]) := by
        intro aa ar c1 c2 hm1 hm2
        refine crit_block (fun y hy x hx hu => hsrc x (moveList_use hm1 y hy x hu) hx)
          (fun x hx hu => moveList_kill hm1 hsrc x (by simpa [LUse, instructionUses] using hu) hx)
          (fun y hy x hu => ?_) (nb succ)
        have := moveList_use hm2 y hy x hu
        simp at this; subst this; rfl
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact fin _ _ c1 c2 hm1 hm2
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact fin _ _ c1 c2 hm1 hm2
    all_goals (rename_i heq; cases heq)
  case Ibuiltin ef ra rr succ =>
    obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    have hAm := (BuiltinFacts.argsMatch_map (useV R info) ra).params
    have hsrc : ∀ y ∈ params_of_builtin_args (ra.map (map_builtin_arg (useV R info))),
        owner y ≠ none := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := hAm.mem y hy
      exact hU r hr
    refine crit_block (fun y hy x hx hu => hsrc x (moveList_use hm1 y hy x hu) hx)
      (fun x hx hu => ?_) (fun y hy x hu => ?_) (nb succ)
    · refine moveList_kill hm1 hsrc x ?_ hx
      cases ef <;> first | exact hu | exact False.elim hu
    · exact moveList_use hm2 y hy x hu

theorem resMatch_BR {α β : Type} {P : α → β → Prop} {x : α} {b : builtin_res β}
    (h : BuiltinFacts.ResMatch P (.BR x) b) : ∃ y, b = .BR y := by
  cases h; exact ⟨_, rfl⟩

theorem resMatch_none {α β : Type} {P : α → β → Prop} {b : builtin_res β}
    (h : BuiltinFacts.ResMatch P (.BR_none : builtin_res α) b) : b = .BR_none := by
  cases h; rfl

/-- Moves whose sources satisfy `U`. -/
def MovesFrom (U : Nat → Prop) (c : List XInstruction) : Prop := ∀ y ∈ c, ∃ a b, y = .move a b ∧ U a

theorem movesFrom_moveList {S D : List Nat} {c : List XInstruction} (hm : moveList S D = .ok c) :
    MovesFrom (· ∈ S) c := by
  obtain ⟨-, m, -⟩ := EntryLiveRoots.moveList_mem hm
  intro y hy
  obtain ⟨a, b, hab, -, rfl⟩ := m y hy
  exact ⟨a, b, rfl, (List.of_mem_zip hab).1⟩

open EntryLiveRoots EntryBlockProof XTLFixed EntryPremises BudgetAnnotation in
theorem makeBlock_call {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {s s' : BuildState} {code : List XInstruction}
    {csg : signature} {ros : Sum reg ident} {rargs : List reg} {dst : reg} {succ : RTL.node}
    (h : (makeBlock cfg sg types R info (.Icall csg ros rargs dst succ)).run s = .ok (code, s')) :
    ∃ c1 tgt locs m c2, code = c1 ++ .call csg tgt locs [machineIndex m] :: (c2 ++ [.branch succ]) ∧
      MovesFrom (· = machineIndex m) c2 := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  obtain ⟨locs, s1, h1, h⟩ := run_bind h
  obtain ⟨m, hm⟩ := resultLocation_eq csg
  rw [hm, pure_bind] at h
  obtain ⟨c1, s2, h2, h⟩ := run_bind h
  obtain ⟨c2, s3, h3, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_pure h
  refine ⟨c1, _, locs, m, c2, by simp only [List.append_assoc, List.cons_append]; exact rfl, ?_⟩
  obtain ⟨-, -, hsh⟩ := run_parallel _ _ h3
  rcases hsh with ⟨h0, -⟩ | ⟨x, y, hx, hy, rfl⟩ | ⟨h2, -⟩
  · cases h0
  · simp only [List.cons.injEq, and_true] at hx
    subst hx
    split
    · intro y hy; cases hy
    · intro z hz; simp at hz; exact ⟨_, _, hz, rfl⟩
  · simp at h2

open EntryLiveRoots EntryBlockProof XTLFixed EntryPremises BudgetAnnotation in
theorem makeBlock_builtin {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {s s' : BuildState} {code : List XInstruction}
    {ef : external_function} {rargs : List (builtin_arg reg)} {rres : builtin_res reg}
    {succ : RTL.node}
    (h : (makeBlock cfg sg types R info (.Ibuiltin ef rargs rres succ)).run s = .ok (code, s')) :
    ∃ c1 cargs cres c2, code = c1 ++ .builtin ef cargs cres :: (c2 ++ [.branch succ]) ∧
      MovesFrom (· ∈ params_of_builtin_res cres) c2 ∧
      (∀ d, rres = .BR d → ∃ c, cres = .BR c) ∧ (rres = .BR_none → cres = .BR_none) := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  obtain ⟨c1, s1, h1, h2⟩ := run_bind h
  obtain ⟨hm1, rfl⟩ := run_liftM' h1
  obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
  obtain ⟨hm2, rfl⟩ := run_liftM' h3
  obtain ⟨rfl, rfl⟩ := run_pure h4
  have hCR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (defV R info) rres)
    (builtinConstraints ef).2).1
  refine ⟨c1, _, _, c2, by simp only [List.append_assoc, List.cons_append]; exact rfl, movesFrom_moveList hm2, fun d hd => ?_, fun hd => ?_⟩
  · subst hd; exact resMatch_BR hCR
  · subst hd; exact resMatch_none hCR

open EntryLiveRoots EntryBlockProof XTLFixed EntryPremises LivenessSound SlotSeparation in
/-- In the built XTL, a variable live after a non-entry block is owned by an RTL register. -/
theorem initial_dead {cfg : Config.CompilerConfig} {src : RTL.function} {types : RTLtyping.regenv}
    {X : XFunction} {L : Liveness} {R : RangeState} {P : IndexMap}
    {I : Array (RTL.node × RTL.instruction)} {owner : Nat → Option Nat}
    (hX : buildXTL cfg src types = .ok X) (hsplit : splitLiveRanges src types = .ok (R, P, I))
    (hL : analyzeLiveness X = .ok L) (hpost : PostFixpoint X L) (hcl : CfgClosed src)
    (hown : RangeOrigins.Owned owner R) :
    ∀ k < I.size, ∀ x, x ∈ L.after[k]?.getD {} → owner x ≠ none := by
  obtain ⟨R', P', I', hs', -, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl, rfl⟩ := hs'
  obtain ⟨entry, hI, -, hsr⟩ := splitLiveRanges_unfold hsplit
  have hfacts := splitRanges_spec src types I (compactIndices I) entry
  rw [hsr] at hfacts
  have hsucc : ∀ k (hk : k < I.size), ∀ s ∈ (entryOf R k).successors, s < I.size :=
    fun k hk => successor_lt src hcl I hI R k hk (hfacts.facts k hk)
  let Q : Nat → Nat → Prop := fun k x => k < I.size → owner x ≠ none
  let PL : Liveness := ⟨L.before.mapIdx fun k S => filt (Q k) S, L.after.mapIdx fun k S => filt (Q k) S⟩
  have hP : PostFixpoint X PL := by
    intro i b hb
    obtain ⟨h1, h2⟩ := hpost i b hb
    refine ⟨fun s hs x hx => ?_, fun x hx => ?_⟩
    · rw [getD_mapIdx_filt] at hx ⊢
      refine ⟨h1 s hs x hx.1, fun hi => ?_⟩
      obtain ⟨b', -, -, -, hb', -, -, hbs, -⟩ := hblk i hi
      rw [hb] at hb'; cases hb'
      rw [hbs] at hs
      exact hx.2 (hsucc i hi s hs)
    · rw [getD_mapIdx_filt]
      have hsub : Sub (PL.after[i]?.getD {}) (L.after[i]?.getD {}) := fun y hy =>
        ((getD_mapIdx_filt _ _ _ _).1 hy).1
      refine ⟨h2 x (foldr_liveBefore_mono X _ hsub x hx), fun hi hxo => ?_⟩
      obtain ⟨b', t, c, t', hb', -, hcode, -, hbt, -, hrun, -⟩ := hblk i hi
      rw [hb] at hb'; cases hb'
      have hcr := makeBlock_crit hown (hown.entries i) hbt hrun
      rw [hcode] at hx
      have := crit_live X c _ hcr _ x hxo hx
      exact ((getD_mapIdx_filt _ _ _ _).1 this).2 hi hxo
  have hb := analyzeLiveness_least hL hP
  intro k hk x hx
  exact ((getD_mapIdx_filt _ _ _ _).1 ((hb k).2 x hx)).2 hk

end Dead

/-! ## The final block of a built block -/

section Final

open SpillLiveness SpillShape ShapeWebsProof XTLFixed EntryBlockProof EntryLiveRoots LivenessSound

/-- The final block `i` is the dead-code-eliminated built block, or a spill rewriting of it from a
state whose fresh variables and equation temporaries are at least the built size. -/
theorem final_block {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) :
    ∃ bX, t.initial.blocks[i]? = some bX ∧ b.source = bX.source ∧
      (b.instructions = eliminateBlock t.initial bX.instructions (t.initialLiveness.after[i]?.getD {}) ∨
        ∃ (s0 s1 : SpillState) (spilled : IndexSet) (maxAge : Nat) (iso : Bool),
          Inv t.initial.variables.size NoAllow s0 ∧ s0.code = #[] ∧
          ((eliminateBlock t.initial bX.instructions (t.initialLiveness.after[i]?.getD {})).forM
            (spillStep spilled maxAge iso)).run s0 = .ok ((), s1) ∧
          b.instructions = s1.code.toList) := by
  let V := t.initial.variables.size
  let D := (eliminateDeadCode t.initial t.initialLiveness).1
  have hDb : ∀ j, D.blocks[j]? = (t.initial.blocks[j]?).map
      (eliminatedBlock t.initial t.initialLiveness j) := fun j => eliminateDeadCode_blocks _ _ j
  obtain ⟨⟨round, spilled, reused, hround⟩, -⟩ := EntryLayoutProof.trace_round ht
  obtain ⟨bD, hbD, hsrc, hrel⟩ : ∃ bD, D.blocks[i]? = some bD ∧ b.source = bD.source ∧
      (b.instructions = bD.instructions ∨ ∃ (s0 s1 : SpillState) (maxAge : Nat) (iso : Bool),
        Inv V NoAllow s0 ∧ s0.code = #[] ∧
        (bD.instructions.forM (spillStep spilled maxAge iso)).run s0 = .ok ((), s1) ∧
        b.instructions = s1.code.toList) := by
    by_cases h0 : round = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hround
      obtain ⟨hfun, -⟩ := hround
      rw [← hfun] at hb
      exact ⟨b, hb, rfl, .inl rfl⟩
    · have h0' : (round == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hround
      have hcfg := LivenessSound.sameCFG_insertSpills _ _ _ _ _ hround i
      rw [hb] at hcfg
      cases hDi : D.blocks[i]? with
      | none => rw [hDi] at hcfg; cases hcfg
      | some bD =>
          rw [hDi] at hcfg
          simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape,
            Prod.mk.injEq] at hcfg
          have hpredD : PredWF D := LivenessSound.predWF_of_sameCFG
            (LivenessSound.sameCFG_eliminateDeadCode _ _) (SlotSeparation.trace_predWF ht)
          obtain ⟨fin, -, -, hall⟩ := SpillTraversal.insertSpills_runs
            (step := fun H _ => H) (close := fun _ H => H)
            (I := fun E _ _ => ∀ e ∈ E, V ≤ e.temporary) (S := fun s => V ≤ s.variables.size)
            (R := fun _ _ => True) round hpredD (fun _ _ e he => by cases he) (fun _ _ h => h)
            (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
            (fun _ _ _ _ _ h => h)
            (fun _ blk _ s0 s1 _ hS0 hc0 hI0 hrun => by
              have := forM_spill_track (V := V) spilled (SpillTraversal.roundAge round)
                (touchesOutside blk) blk.instructions [] s0
                ⟨⟨hS0, fun e he => .inl (hI0 e he)⟩, by simp [hc0]⟩
              rw [hrun] at this
              obtain ⟨hinv, -⟩ := this
              exact ⟨hinv.1, trivial, fun e he => (hinv.2 e he).elim id False.elim⟩)
            (by simp only [D, eliminateDeadCode_variables]; exact Nat.le_refl _) hround
          obtain ⟨visited, hd⟩ := hall i b hb
          unfold SpillTraversal.Done at hd
          obtain ⟨b0, b', E, s0, s1, hb0, hb', hS0, hc0, hE, hrun, hins, hinc, -⟩ := hd
          rw [hb] at hb'; cases hb'
          rw [hDi] at hb0; cases hb0
          have hIE : ∀ e ∈ s0.equations, V ≤ e.temporary := by
            rw [hE]
            rcases hinc with h | ⟨h, -⟩
            · rw [h]; intro e he; cases he
            · exact h
          exact ⟨bD, rfl, hcfg.1, .inr ⟨s0, s1, _, _, ⟨hS0, fun e he => .inl (hIE e he)⟩, hc0, hrun, hins⟩⟩
  rw [hDb] at hbD
  cases hX : t.initial.blocks[i]? with
  | none => rw [hX] at hbD; cases hbD
  | some bX =>
      rw [hX] at hbD; cases hbD
      refine ⟨bX, rfl, hsrc, ?_⟩
      rcases hrel with h | ⟨s0, s1, maxAge, iso, h1, h2, h3, h4⟩
      · exact .inl h
      · exact .inr ⟨s0, s1, spilled, maxAge, iso, h1, h2, h3, h4⟩

/-- Code made only of moves was appended, and the variables grew. -/
def MvApp (s s' : SpillState) : Prop :=
  s.variables.size ≤ s'.variables.size ∧
    ∃ o, s'.code.toList = s.code.toList ++ o ∧ ∀ y ∈ o, xtok y = .mv

theorem MvApp.refl (s : SpillState) : MvApp s s := ⟨Nat.le_refl _, [], by simp, by simp⟩

theorem MvApp.trans {s1 s2 s3 : SpillState} (h1 : MvApp s1 s2) (h2 : MvApp s2 s3) : MvApp s1 s3 := by
  obtain ⟨a1, o1, e1, m1⟩ := h1
  obtain ⟨a2, o2, e2, m2⟩ := h2
  refine ⟨Nat.le_trans a1 a2, o1 ++ o2, by rw [e2, e1, List.append_assoc], fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact m1 y hy
  · exact m2 y hy

theorem run_reload_mv (sp : IndexSet) (v : Nat) :
    Run (reloadValue sp v) (fun s _ s' => MvApp s s') := by
  refine (run_reloadValue sp v).mono fun s r s' ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rcases h2 with ⟨hc, -, -⟩ | ⟨hc, -, -⟩
  · exact ⟨[], by rw [hc]; simp, by simp⟩
  · exact ⟨[.reload v r], by rw [hc]; simp, by simp [xtok]⟩

theorem run_reloadBuiltin_mv (sp : IndexSet) :
    ∀ a : builtin_arg Nat, Run (reloadBuiltin sp a) (fun s _ s' => MvApp s s')
  | .BA v => by
      unfold reloadBuiltin
      exact (Run.bind (run_reload_mv sp v) fun _ => Run.pure _).mono
        fun s _ s' ⟨_, s1, h1, _, h2⟩ => h2 ▸ h1
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact (Run.bind (run_reloadBuiltin_mv sp h) fun _ => Run.bind (run_reloadBuiltin_mv sp l)
        fun _ => Run.pure _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, _, h3⟩ => h3 ▸ h1.trans h2
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact (Run.bind (run_reloadBuiltin_mv sp h) fun _ => Run.bind (run_reloadBuiltin_mv sp l)
        fun _ => Run.pure _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, _, h3⟩ => h3 ▸ h1.trans h2
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin
      exact (Run.pure _).mono fun s _ s' ⟨_, h⟩ => h ▸ MvApp.refl s

theorem run_reloadBuiltins_mv (sp : IndexSet) :
    ∀ l : List (builtin_arg Nat), Run (l.mapM (reloadBuiltin sp)) (fun s _ s' => MvApp s s')
  | [] => (Run.pure _).mono fun s _ s' ⟨_, h⟩ => h ▸ MvApp.refl s
  | a :: l => by
      simp only [List.mapM_cons]
      exact (Run.bind (run_reloadBuiltin_mv sp a) fun _ => Run.bind (run_reloadBuiltins_mv sp l)
        fun _ => Run.pure _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, _, h3⟩ => h3 ▸ h1.trans h2

theorem MvApp.trim (s : SpillState) (E : List Equation) : MvApp s { s with equations := E } :=
  ⟨Nat.le_refl _, [], by simp, by simp⟩

theorem run_spill_call (sp : IndexSet) (age : Nat) (sg : signature) (tgt : Sum Nat ident)
    (args rs : List Nat) :
    Run (spillInstruction sp age (.call sg tgt args rs)) (fun s _ s' =>
      ∃ s1 tgt', MvApp s s1 ∧ s'.code.toList = s1.code.toList ++ [.call sg tgt' args rs]) := by
  unfold spillInstruction
  refine (Run.bind (R' := fun _ s0 _ s' => ∃ s1 tgt', MvApp s0 s1 ∧
      s'.code.toList = s1.code.toList ++ [.call sg tgt' args rs]) (run_trim age) fun _ => ?_).mono
    fun s _ s' ⟨_, s0, h0, s1, tg, h1, h2⟩ => ⟨s1, tg, (h0 ▸ MvApp.trim s _ : MvApp s s0).trans h1, h2⟩
  dsimp only
  -- the target is reloaded with no equations in scope
  refine (Run.bind (R' := fun _ s0 _ s' => ∃ s1 tgt', MvApp s0 s1 ∧
      s'.code.toList = s1.code.toList ++ [.call sg tgt' args rs])
      (Run.modify (fun state : SpillState => { state with equations := [] })) fun _ => ?_).mono
    fun s _ s' ⟨_, s0, h0, s1, tg, h1, h2⟩ => ⟨s1, tg, (h0 ▸ MvApp.trim s _ : MvApp s s0).trans h1, h2⟩
  have fin : ∀ (m : SpillM (Sum Nat ident)), Run m (fun s _ s' => MvApp s s') →
      Run (do let target ← m; emitSpill (.call sg target args rs)
              modify fun state => { state with equations := [] }) (fun s0 _ s' => ∃ s1 tgt',
        MvApp s0 s1 ∧ s'.code.toList = s1.code.toList ++ [.call sg tgt' args rs]) := by
    intro m hm
    refine (Run.bind hm fun tg => Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
      fun s _ s' ⟨tg, s1, h1, _, s2, h2, h3⟩ => ⟨s1, tg, h1, ?_⟩
    subst h2 h3; simp
  cases tgt with
  | inl v =>
      refine fin _ ?_
      rw [← bind_pure_comp]
      exact (Run.bind (run_reload_mv sp v) fun _ => Run.pure _).mono
        fun s _ s' ⟨_, s1, h1, _, h2⟩ => h2 ▸ h1
  | inr g => exact fin _ ((Run.pure _).mono fun s _ s' ⟨_, h⟩ => h ▸ MvApp.refl s)

/-- What saving a simple builtin result produces. -/
def SaveR (n : Nat) : builtin_res Nat → builtin_res Nat → List XInstruction → Prop
  | .BR c, r, a => (r = .BR c ∧ a = []) ∨ ∃ t, n ≤ t ∧ r = .BR t ∧ a = [.spill t c]
  | .BR_none, r, a => r = .BR_none ∧ a = []
  | .BR_splitlong .., _, _ => True

theorem run_saveBuiltin (sp : IndexSet) : ∀ r : builtin_res Nat,
    Run (saveBuiltin sp r) (fun s p s' => s'.code = s.code ∧ s.variables.size ≤ s'.variables.size ∧
      SaveR s.variables.size r p.1 p.2)
  | .BR c => by
      unfold saveBuiltin
      refine (Run.bind (run_saveValue sp c) fun _ => Run.pure _).mono
        fun s p s' ⟨q, s1, ⟨hc, hs, hq⟩, hp, h2⟩ => ?_
      subst h2 hp
      refine ⟨hc, hs, ?_⟩
      rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, Nat.le_refl _, rfl, rfl⟩
  | .BR_none => by
      unfold saveBuiltin
      exact (Run.pure _).mono fun s p s' ⟨hp, h⟩ => by subst hp h; exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | .BR_splitlong hi lo => by
      unfold saveBuiltin
      refine (Run.bind (run_saveBuiltin sp hi) fun _ => Run.bind (run_saveBuiltin sp lo) fun _ =>
        Run.pure _).mono fun s p s' ⟨_, s1, ⟨c1, z1, _⟩, _, s2, ⟨c2, z2, _⟩, _, h3⟩ => ?_
      subst h3
      exact ⟨c2.trans c1, Nat.le_trans z1 z2, trivial⟩

theorem run_spill_builtin (sp : IndexSet) (age : Nat) (ef : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat)
    (hd : X86.Machregs.destroyed_by_builtin ef ≠ []) :
    Run (spillInstruction sp age (.builtin ef args res)) (fun s _ s' =>
      ∃ s1 args' res' after, MvApp s s1 ∧
        s'.code.toList = s1.code.toList ++ [.builtin ef args' res'] ++ after ∧
        SaveR s1.variables.size res res' after) := by
  unfold spillInstruction
  refine (Run.bind (R' := fun _ s0 _ s' => ∃ s1 args' res' after, MvApp s0 s1 ∧
      s'.code.toList = s1.code.toList ++ [.builtin ef args' res'] ++ after ∧
      SaveR s1.variables.size res res' after) (run_trim age) fun _ => ?_).mono
    fun s _ s' ⟨_, s0, h0, s1, a, r, af, h1, h2⟩ =>
      ⟨s1, a, r, af, (h0 ▸ MvApp.trim s _ : MvApp s s0).trans h1, h2⟩
  dsimp only
  split
  all_goals first
    | (rename_i heq; cases heq; done)
    | skip
  · rename_i heq; cases heq; exact absurd rfl hd
  · rename_i heq; cases heq; exact absurd rfl hd
  ·
    rename_i heq; cases heq
    have fin : ∀ (m : SpillM Unit), Run m (fun s _ s' => s'.code = s.code) →
        Run (do let arguments ← args.mapM (reloadBuiltin sp)
                let (result, after) ← saveBuiltin sp res
                emitSpill (.builtin ef arguments result)
                after.forM emitSpill
                m) (fun s0 _ s' => ∃ s1 args' res' after, MvApp s0 s1 ∧
          s'.code.toList = s1.code.toList ++ [.builtin ef args' res'] ++ after ∧
          SaveR s1.variables.size res res' after) := by
      intro m hm
      refine (Run.bind (run_reloadBuiltins_mv sp args) fun a => Run.bind (run_saveBuiltin sp res)
        fun p => Run.bind (run_emitSpill _) fun _ => Run.bind (run_forM_emit _) fun _ => hm).mono
        fun s _ s' ⟨a, s1, h1, p, s2, ⟨c2, z2, h2⟩, _, s3, h3, _, s4, h4, h5⟩ => ?_
      refine ⟨s1, a, p.1, p.2, h1, ?_, h2⟩
      rw [h5, h4, h3]
      simp [c2]
    have hclr : Run (modify fun state : SpillState => { state with equations := [] } : SpillM Unit)
        (fun s _ s' => s'.code = s.code) := (Run.modify _).mono fun s _ s' h => by subst h; rfl
    have hnil : Run (pure () : SpillM Unit) (fun s _ s' => s'.code = s.code) :=
      (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by subst h; rfl
    split
    · -- inline assembly and memcpy: the equations are cleared before the reloads, and after
      refine (Run.bind (Run.modify (fun state : SpillState => { state with equations := [] }))
        fun _ => fin _ ?_).mono
        fun s _ s' ⟨_, s0, h0, s1, a, r, af, h1, h2⟩ =>
          ⟨s1, a, r, af, (h0 ▸ MvApp.trim s _ : MvApp s s0).trans h1, h2⟩
      first | exact hclr | (split <;> first | exact hclr | exact hnil)
    · first
        | exact fin _ hnil
        | exact fin _ hclr
        | (refine fin _ ?_; split <;> first | exact hclr | exact hnil)

theorem run_step_call (sp : IndexSet) (age : Nat) (iso : Bool) (sg : signature)
    (tgt : Sum Nat ident) (args rs : List Nat) :
    Run (spillStep sp age iso (.call sg tgt args rs)) (fun s _ s' =>
      ∃ s1 tgt', MvApp s s1 ∧ s'.code.toList = s1.code.toList ++ [.call sg tgt' args rs]) :=
  Run.spillStep (run_spill_call sp age sg tgt args rs) fun _ _ h => by cases iso <;> exact h

theorem run_step_builtin (sp : IndexSet) (age : Nat) (iso : Bool) (ef : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat)
    (hd : X86.Machregs.destroyed_by_builtin ef ≠ []) :
    Run (spillStep sp age iso (.builtin ef args res)) (fun s _ s' =>
      ∃ s1 args' res' after, MvApp s s1 ∧
        s'.code.toList = s1.code.toList ++ [.builtin ef args' res'] ++ after ∧
        SaveR s1.variables.size res res' after) :=
  Run.spillStep (run_spill_builtin sp age ef args res hd) fun _ _ h => by cases iso <;> exact h

/-- What the spill rewriting of a call or builtin `x0` emits: the rewritten `y`, then `T`. -/
def SpillCore (V : Nat) : XInstruction → XInstruction → List XInstruction → Prop
  | .call sg _ args rs, y, T => (∃ tgt', y = .call sg tgt' args rs) ∧ T = []
  | .builtin ef _ res, y, T => ∃ args' res' n, y = .builtin ef args' res' ∧ V ≤ n ∧ SaveR n res res' T
  | _, _, _ => False

def CallOrBuiltin (x0 : XInstruction) : Prop :=
  (∃ sg tgt args rs, x0 = .call sg tgt args rs) ∨
    ∃ ef args res, x0 = .builtin ef args res ∧ X86.Machregs.destroyed_by_builtin ef ≠ []

theorem saveR_refl (n : Nat) : ∀ res : builtin_res Nat, SaveR n res res []
  | .BR _ => .inl ⟨rfl, rfl⟩
  | .BR_none => ⟨rfl, rfl⟩
  | .BR_splitlong .. => trivial

theorem spillCore_refl (V : Nat) {x0 : XInstruction} (h : CallOrBuiltin x0) : SpillCore V x0 x0 [] := by
  rcases h with ⟨sg, tgt, args, rs, rfl⟩ | ⟨ef, args, res, rfl, -⟩
  · exact ⟨⟨tgt, rfl⟩, rfl⟩
  · exact ⟨args, res, V, rfl, Nat.le_refl _, saveR_refl V res⟩

theorem elim_core (f : XFunction) (Y : IndexSet) {x0 : XInstruction} (h : CallOrBuiltin x0) :
    eliminateInstruction f x0 Y = [x0] := by
  rcases h with ⟨sg, tgt, args, rs, rfl⟩ | ⟨ef, args, res, rfl, hd⟩
  · rfl
  · cases ef <;> first | rfl | exact absurd rfl hd

theorem final_core {V : Nat} {f0 : XFunction} {A : IndexSet} {b : XBlock} {c1 R' : List XInstruction}
    {x0 : XInstruction} (hx0 : CallOrBuiltin x0)
    (hrel : b.instructions = eliminateBlock f0 (c1 ++ x0 :: R') A ∨
        ∃ (s0 s1 : SpillState) (spilled : IndexSet) (maxAge : Nat) (iso : Bool),
          Inv V NoAllow s0 ∧ s0.code = #[] ∧
          ((eliminateBlock f0 (c1 ++ x0 :: R') A).forM
            (spillStep spilled maxAge iso)).run s0 = .ok ((), s1) ∧
          b.instructions = s1.code.toList) :
    ∃ P y T N2, b.instructions = P ++ y :: (T ++ N2) ∧ Segs V (eliminateBlock f0 R' A) N2 ∧
      SpillCore V x0 y T := by
  have hE : eliminateBlock f0 (c1 ++ x0 :: R') A =
      eliminateBlock f0 c1 (liveBefore f0 x0 (R'.foldr (liveBefore f0) A)) ++ [x0] ++
        eliminateBlock f0 R' A := by
    rw [ElimOperandsProof.eliminateBlock_append, SlotShape.eliminateBlock_cons, elim_core f0 _ hx0,
      List.foldr_cons, List.append_assoc]
  rw [hE] at hrel
  rcases hrel with h | ⟨s0, s1, spilled, age, iso, hinv0, hc0, hrun, hb⟩
  · exact ⟨eliminateBlock f0 c1 (liveBefore f0 x0 (R'.foldr (liveBefore f0) A)), x0, [],
      eliminateBlock f0 R' A, by rw [h]; simp, Segs.refl _ _, spillCore_refl V hx0⟩
  rw [forM_append', forM_append'] at hrun
  obtain ⟨_, sA, hA, h2⟩ := run_bind hrun
  obtain ⟨_, sE, h1, hx⟩ := run_bind hA
  rw [forM_cons', forM_nil'] at hx
  obtain ⟨_, sA, hx, hp⟩ := run_bind hx
  obtain ⟨-, hsA⟩ := run_pure hp
  subst hsA
  have t1 := forM_spill_track (V := V) spilled age iso
    (eliminateBlock f0 c1 (liveBefore f0 x0 (R'.foldr (liveBefore f0) A))) [] s0 ⟨hinv0, by simp [hc0]⟩
  rw [h1] at t1
  obtain ⟨hinv1, -⟩ := t1
  have t2 := spillStep_track (V := V) (C := sE.code.toList) spilled age iso x0 sE
    ⟨hinv1, [], by simp, GK.nil V⟩
  rw [hx] at t2
  obtain ⟨hinv2, -⟩ := t2
  have t3 := forM_spill_track (V := V) spilled age iso (eliminateBlock f0 R' A) sA.code.toList sA
    ⟨hinv2, rfl⟩
  rw [h2] at t3
  obtain ⟨-, N2, hN2, hseg⟩ := t3
  rcases hx0 with ⟨sg, tgt, args, rs, rfl⟩ | ⟨ef, args, res, rfl, hd⟩
  · obtain ⟨sM, tg, -, hcode⟩ := run_step_call spilled age iso sg tgt args rs sE () sA hx
    exact ⟨sM.code.toList, _, [], N2, by rw [hb, hN2, hcode]; simp, hseg, ⟨tg, rfl⟩, rfl⟩
  · obtain ⟨sM, a', r', af, hmv, hcode, hsv⟩ := run_step_builtin spilled age iso ef args res hd sE () sA hx
    exact ⟨sM.code.toList, _, af, N2, by rw [hb, hN2, hcode]; simp, hseg,
      a', r', _, rfl, Nat.le_trans hinv1.1 hmv.1, hsv⟩

end Final

/-! ## `ClobberDead` -/

section Clobber

open SpillLiveness SpillShape ShapeWebsProof XTLFixed EntryBlockProof EntryLiveRoots LivenessSound
open KeyTraceProof

/-- `z` is not fixed in the final round. -/
def Free (t : Trace) (z : Nat) : Prop := fixedAt t.function.variables z = none

theorem trace_ext {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) :
    Ext t.initial.variables t.function.variables := by
  rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
  · rw [he, eliminateDeadCode_variables]; exact Ext.refl _
  · have := insertSpills_ext hs
    rw [eliminateDeadCode_variables] at this
    exact this

theorem free_of_fresh {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {z : Nat}
    (hz : t.initial.variables.size ≤ z) : Free t z := by
  unfold Free fixedAt
  cases hv : t.function.variables[z]? with
  | none => rfl
  | some v => exact (trace_ext ht).2.2 z v hz hv

theorem free_of_owned {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {owner : Nat → Option Nat}
    (hown : RangeOrigins.Owned owner t.ranges) (hP : Prefix t.ranges.variables t.initial.variables)
    {z : Nat} (hz : owner z ≠ none) : Free t z := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hz
  have hlt : z < t.ranges.variables.size := by
    rw [hown.sizes]
    rcases Nat.lt_or_ge z t.ranges.parents.size with h | h
    · exact h
    · exact (hz (hown.fresh z h)).elim
  obtain ⟨v, hv⟩ : ∃ v, t.ranges.variables[z]? = some v :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hfix := hown.unfixed z k v hk hv
  have h1 : t.initial.variables[z]? = some v := (hP.2 z hlt).trans hv
  have h2 : t.function.variables[z]? = some v :=
    ((trace_ext ht).2.1 z (Nat.lt_of_lt_of_le hlt hP.1)).trans h1
  unfold Free fixedAt
  rw [h2]
  exact hfix

theorem clob_free {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {z : Nat} (hz : Free t z) :
    callClobbered cfg t z = false ∧ ∀ ef, builtinClobbered ef z = false := by
  have hm : ∀ m : X86.Machregs.mreg, (machineIndex m == z) = false := by
    intro m
    rw [beq_eq_false_iff_ne]
    rintro rfl
    have := ((trace_fixedV ht).2 m).2
    unfold Free at hz
    rw [hz] at this
    cases this
  refine ⟨?_, fun ef => ?_⟩
  · unfold callClobbered
    rw [Bool.or_eq_false_iff]
    refine ⟨by simp [hm], ?_⟩
    unfold outgoingVar
    split
    · rename_i o ty hc
      have := BuiltinFacts.findColoring_local cfg context t.function t.liveness t.coloring
        (TraceConflicts.trace_final ht).2.2.1 z _ _ _ hc (fun sl d ty' he => by
          have := fixedAt_of_variableInfo he
          unfold Free at hz
          rw [hz] at this
          cases this)
      cases this
    · rfl
  · unfold builtinClobbered
    simp [hm]

/-- After the core of a block, an original variable live in the final rewriting of the block's
tail `R'` is live after the built block or read by `R'`. -/
theorem tail_live {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {U : Nat → Prop}
    {c2 : List XInstruction} {s : RTL.node} (hmv : MovesFrom U c2) {N2 : List XInstruction}
    (hseg : Segs t.initial.variables.size
      (eliminateBlock t.initial (c2 ++ [.branch s]) (t.initialLiveness.after[i]?.getD {})) N2)
    {z : Nat} (hV : z < t.initial.variables.size)
    (hz : z ∈ N2.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) :
    z ∈ t.initialLiveness.after[i]?.getD {} ∨ U z := by
  have hwf : ∀ y ∈ c2 ++ [.branch s], ParmoveWF y ∧ isSpillCode y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨a, b, rfl, -⟩ := hmv y hy; exact ⟨trivial, rfl⟩
    · simp at hy; subst hy; exact ⟨trivial, rfl⟩
  have h := block_lo t.initial t.function _ _ _ N2 _ hwf hseg
    (fun x hx hxV => (trace_live_original ht i x hxV).2 hx) z hz hV
  rcases live_through t.initial _ _ z h with ⟨h, -⟩ | ⟨c, hc, hu⟩
  · exact .inl h
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a, b, rfl, ha⟩ := hmv c hc
      rw [luse_move hu]; exact .inr ha
    · simp at hc; subst hc; simp [LUse, instructionUses] at hu

theorem rest_ok {ms' : List Tok} (h : AllMv ms') (s : RTL.node) :
    ∀ u ∈ ms' ++ [Tok.branch s], u = .mv ∨ u = .branch s := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact .inl (h u hu)
  · simp at hu; exact .inr hu

/-- **`KeyFinish.ClobberDead`.** Nothing a call or builtin clobbers is live after it, except its
result. -/
theorem clobberDead (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    ClobberDead cfg context f := by
  intro t origin ht _ i b hb hi ins hget _ hsimple pre x post hx z hz
  rw [hx, (ShapeProof.liveAt_split).2] at hz
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := trace_parts ht
  obtain ⟨R, P, I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  obtain ⟨owner, ho, -⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  obtain ⟨bX, hbX, -, hrel⟩ := final_block ht hb
  obtain ⟨_, -, -, -, hent⟩ := XTLEdge.trace_build ht
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hent, hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, hpost1⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  have hins : ins = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    have hsrc : b.source = bX.source := by
      obtain ⟨bX0, hbX0, hs, -⟩ := final_block ht hb
      rw [hbX] at hbX0; cases hbX0; exact hs
    rw [hsrc, hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  rw [← hins] at hmk
  have hPre : Prefix t.ranges.variables t.initial.variables := by
    have := g_makeBlock tk.variables cfg f.fn_sig types t.ranges (entryOf t.ranges i) ins
    unfold Pres at this
    exact hpre1.trans ((this tk ⟨hBI, Prefix.refl _⟩ code tk' hmk).2.trans hpost1)
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨-, -, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hX
  obtain ⟨hpost0, -, -⟩ := trace_liveness cfg context f t ht hpred0
  have hcl := cfgClosed_of_wt cfg f _ hwt
  have freeA : ∀ y ∈ t.initialLiveness.after[i]?.getD {}, Free t y := fun y hy =>
    free_of_owned ht ho hPre (initial_dead hX hsplit hL0 hpost0 hcl ho i hk y hy)
  have hshape := (ShapeProof.trace_xshaped ht).shape b (Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? hb)) ins hget
  have hsh := hshape
  rw [hx, List.map_append, List.map_cons] at hsh
  rw [hinsX] at hrel
  refine ⟨fun sg tgt args rs hxc hzr => ?_, fun ef args res hxb hzr => ?_⟩
  · subst hxc
    obtain ⟨csg, ros, rargs, dst, succ, hI⟩ := tshaped_call hsh
    rw [hI] at hmk hshape
    obtain ⟨c1, tgt0, locs, m, c2, hcode, hmv⟩ := makeBlock_call hmk
    rw [hcode] at hrel
    obtain ⟨P', y, T, N2, hbi, hseg, ⟨tg', rfl⟩, rfl⟩ := final_core (Or.inl ⟨_, _, _, _, rfl⟩) hrel
    obtain ⟨ms, ms', hms, hms', e⟩ := hshape
    simp only [List.append_assoc, List.cons_append] at e
    have p1 := tok_pos (by rw [← hx]; exact e) hms (rest_ok hms' succ) (by simp [xtok])
      (by simp [xtok])
    have p2 := tok_pos (by rw [← hbi]; exact e) hms (rest_ok hms' succ) (by simp [xtok])
      (by simp [xtok])
    obtain ⟨-, hxy, hpost⟩ := split_eq (hx.symm.trans hbi) (p1.trans p2.symm)
    cases hxy
    subst hpost
    refine (clob_free ht ?_).1
    rcases Nat.lt_or_ge z t.initial.variables.size with hV | hV
    · rcases tail_live ht hmv hseg hV (by simpa using hz) with h | h
      · exact freeA z h
      · exact (hzr (by rw [h]; exact List.mem_singleton_self _)).elim
    · exact free_of_fresh ht hV
  · subst hxb
    by_cases hd : X86.Machregs.destroyed_by_builtin ef = []
    · unfold builtinClobbered; simp [hd]
    obtain ⟨rargs, rres, succ, hI⟩ := tshaped_builtin hsh
    rw [hI] at hmk hshape
    have hsr := hsimple ef rargs rres succ hI
    obtain ⟨c1, cargs, cres, c2, hcode, hmv, hBR, hnone⟩ := makeBlock_builtin hmk
    rw [hcode] at hrel
    obtain ⟨P', y, T, N2, hbi, hseg, a', r', n, rfl, hVn, hsv⟩ :=
      final_core (Or.inr ⟨_, _, _, rfl, hd⟩) hrel
    obtain ⟨ms, ms', hms, hms', e⟩ := hshape
    simp only [List.append_assoc, List.cons_append] at e
    have p1 := tok_pos (by rw [← hx]; exact e) hms (rest_ok hms' succ) (by simp [xtok])
      (by simp [xtok])
    have p2 := tok_pos (by rw [← hbi]; exact e) hms (rest_ok hms' succ) (by simp [xtok])
      (by simp [xtok])
    obtain ⟨-, hxy, hpost⟩ := split_eq (hx.symm.trans hbi) (p1.trans p2.symm)
    cases hxy
    subst hpost
    refine (clob_free ht ?_).2 ef
    rcases Nat.lt_or_ge z t.initial.variables.size with hV | hV
    · rw [List.foldr_append] at hz
      cases rres with
      | BR d =>
          obtain ⟨c, rfl⟩ := hBR d rfl
          rcases hsv with ⟨rfl, rfl⟩ | ⟨tt, htt, rfl, rfl⟩
          · rcases tail_live ht hmv hseg hV (by simpa using hz) with h | h
            · exact freeA z h
            · simp [params_of_builtin_res] at h
              exact (hzr c rfl h).elim
          · simp only [List.foldr_cons, List.foldr_nil] at hz
            rcases liveBefore_upper _ _ _ z hz with ⟨hz, hk⟩ | hu
            · rcases tail_live ht hmv hseg hV hz with h | h
              · exact freeA z h
              · simp [params_of_builtin_res] at h
                exact (hk h).elim
            · simp [LUse, instructionUses] at hu
              omega
      | BR_none =>
          rw [hnone rfl] at hsv hmv
          obtain ⟨rfl, rfl⟩ := hsv
          rcases tail_live ht hmv hseg hV (by simpa using hz) with h | h
          · exact freeA z h
          · simp [params_of_builtin_res] at h
      | BR_splitlong => exact hsr.elim
    · exact free_of_fresh ht hV

end Clobber

end CompCert4Lean.Allocator.Complete.KeyFinishLive
