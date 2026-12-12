import CompCert4Lean.Allocator.KeyFinishPremises
import CompCert4Lean.Allocator.XTLEdgeProof
import CompCert4Lean.Allocator.ShapeProof
import CompCert4Lean.Allocator.LiveLeast
import CompCert4Lean.Allocator.EntryLiveRoots
import CompCert4Lean.Allocator.ElimOperandsProof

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
        ∃ (s0 s1 : SpillState) (spilled : IndexSet) (maxAge : Nat),
          Inv t.initial.variables.size NoAllow s0 ∧ s0.code = #[] ∧
          ((eliminateBlock t.initial bX.instructions (t.initialLiveness.after[i]?.getD {})).forM
            (spillInstruction spilled maxAge)).run s0 = .ok ((), s1) ∧
          b.instructions = s1.code.toList) := by
  let V := t.initial.variables.size
  let D := (eliminateDeadCode t.initial t.initialLiveness).1
  have hDb : ∀ j, D.blocks[j]? = (t.initial.blocks[j]?).map
      (eliminatedBlock t.initial t.initialLiveness j) := fun j => eliminateDeadCode_blocks _ _ j
  obtain ⟨⟨round, spilled, reused, hround⟩, -⟩ := EntryLayoutProof.trace_round ht
  obtain ⟨bD, hbD, hsrc, hrel⟩ : ∃ bD, D.blocks[i]? = some bD ∧ b.source = bD.source ∧
      (b.instructions = bD.instructions ∨ ∃ (s0 s1 : SpillState) (maxAge : Nat),
        Inv V NoAllow s0 ∧ s0.code = #[] ∧
        (bD.instructions.forM (spillInstruction spilled maxAge)).run s0 = .ok ((), s1) ∧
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
              have := forM_spill_track (V := V) spilled (SpillTraversal.roundAge round) blk.instructions [] s0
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
          exact ⟨bD, rfl, hcfg.1, .inr ⟨s0, s1, _, ⟨hS0, fun e he => .inl (hIE e he)⟩, hc0, hrun, hins⟩⟩
  rw [hDb] at hbD
  cases hX : t.initial.blocks[i]? with
  | none => rw [hX] at hbD; cases hbD
  | some bX =>
      rw [hX] at hbD; cases hbD
      refine ⟨bX, rfl, hsrc, ?_⟩
      rcases hrel with h | ⟨s0, s1, maxAge, h1, h2, h3, h4⟩
      · exact .inl h
      · exact .inr ⟨s0, s1, spilled, maxAge, h1, h2, h3, h4⟩

end Final

end CompCert4Lean.Allocator.KeyFinishLive
