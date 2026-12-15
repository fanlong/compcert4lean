import CompCert4Lean.Allocator.Complete.SlotSeparation
import CompCert4Lean.Allocator.Complete.ConventionsFacts
import CompCert4Lean.Allocator.Complete.SpillStep

/-!
# Allocated XTL meets `SlotList`

`SlotSeparation.slotBlocks_of` reduces the slot half of the interference proof to `SlotList`, a
backwards discipline on each block's outgoing-slot variables. `SlotList` holds for every block of
the final round's function, in three stages; this file does the last two.

* `buildXTL` emits blocks of a fixed shape (`SlotBuild.BlockOK`): only a call or tail call uses
  an outgoing-slot variable, and the parallel move before it defines exactly the call's argument
  variables, which are fixed to the pairwise disjoint `loc_arguments` locations.
* Dead-code elimination only drops definitions nothing pending needs (`Rel`, `dce_rel`,
  `dce_slot`).
* A spill round rewrites each instruction into code with the same pending effect, whose new
  variables are unfixed (`em_block`, `insertSpills_slot`).

Both relate source and target blocks by `Rel`, which carries `SlotList` from source to target
(`slotList_rel`).
-/

namespace CompCert4Lean.Allocator.Complete.SlotShape
open CompCert4Lean.Allocator.Complete ColoringProper ColoringSound InterferenceSound LivenessSound XTLFixed
open SlotSeparation
open Common.AST Backend.Locations X86.Machregs

/-! ## Relating blocks -/

section Generic
variable {f : XFunction}

theorem pend_outB : ∀ {is : List XInstruction} {v : Nat}, Pend f is v → outB f v = true
  | [], _, h => h.elim
  | _ :: _, _, .inl h => pend_outB h.1
  | _ :: _, _, .inr h => h.2

theorem defOK_anti {i : XInstruction} {P Q : Nat → Prop} (h : DefOK f i P)
    (hQ : ∀ v, Q v → P v) : DefOK f i Q := by
  cases i <;> simp only [DefOK] at h ⊢ <;> first
    | exact h
    | exact fun hd => ⟨(h hd).1, fun v hv => (h hd).2 v (hQ v hv)⟩
    | exact ⟨h.1, h.2.1, h.2.2.1, fun d hd hr => ⟨(h.2.2.2.1 d hd hr).1,
        fun v hv => (h.2.2.2.1 d hd hr).2 v (hQ v hv)⟩, h.2.2.2.2⟩

/-- `GoodAll` for the prefix `c` of `c ++ rs`. -/
def GoodT (f : XFunction) : List XInstruction → List XInstruction → Prop
  | [], _ => True
  | i :: c, rs => DefOK f i (Pend f (c ++ rs)) ∧ GoodT f c rs

theorem goodAll_append : ∀ (c rs : List XInstruction),
    GoodAll f (c ++ rs) ↔ GoodT f c rs ∧ GoodAll f rs
  | [], rs => by simp [GoodT]
  | i :: c, rs => by
      simp only [List.cons_append, GoodAll, GoodT, goodAll_append c rs, and_assoc]

theorem goodT_append : ∀ (a b rs : List XInstruction),
    GoodT f (a ++ b) rs ↔ GoodT f a (b ++ rs) ∧ GoodT f b rs
  | [], b, rs => by simp [GoodT]
  | i :: a, b, rs => by
      simp only [List.cons_append, GoodT, goodT_append a b rs, List.append_assoc, and_assoc]

theorem goodT_of_all : ∀ (c rs : List XInstruction), (∀ ins ∈ c, ∀ P, DefOK f ins P) → GoodT f c rs
  | [], _, _ => trivial
  | i :: c, rs, h => ⟨h i List.mem_cons_self _, goodT_of_all c rs fun ins hi => h ins (by simp [hi])⟩

theorem pend_append : ∀ (c rs : List XInstruction) (v : Nat), Pend f (c ++ rs) v →
    (Pend f rs v ∧ (∀ ins ∈ c, v ∉ instrDefs ins) ∧ ∀ ins ∈ c, keeps ins = true) ∨
      ((∃ ins ∈ c, v ∈ instructionUses ins) ∧ outB f v = true)
  | [], rs, v, h => .inl ⟨h, by simp, by simp⟩
  | i :: c, rs, v, h => by
      simp only [List.cons_append, Pend] at h
      rcases h with ⟨h, hd, hk⟩ | ⟨hu, ho⟩
      · rcases pend_append c rs v h with ⟨h1, h2, h3⟩ | ⟨⟨ins, hi, hu⟩, ho⟩
        · refine .inl ⟨h1, fun ins hi => ?_, fun ins hi => ?_⟩
          · rcases List.mem_cons.1 hi with rfl | hi
            · exact hd
            · exact h2 ins hi
          · rcases List.mem_cons.1 hi with rfl | hi
            · exact hk
            · exact h3 ins hi
        · exact .inr ⟨⟨ins, List.mem_cons_of_mem _ hi, hu⟩, ho⟩
      · exact .inr ⟨⟨i, List.mem_cons_self, hu⟩, ho⟩

/-- Replacing source instruction `i` (followed by `rs`) by code `c` (followed by `rs'`) keeps the
pending sets within the source's and the definitions acceptable. -/
def StepOK (f : XFunction) (i : XInstruction) (c rs rs' : List XInstruction) : Prop :=
  (∀ v, Pend f rs' v → Pend f rs v) → DefOK f i (Pend f rs) →
    (∀ v, Pend f (c ++ rs') v → Pend f (i :: rs) v) ∧ GoodT f c rs'

/-- A target block built from a source block, instruction by instruction. -/
inductive Rel (f : XFunction) : List XInstruction → List XInstruction → Prop
  | nil : Rel f [] []
  | cons {i : XInstruction} {c rs rs' : List XInstruction} :
      Rel f rs rs' → StepOK f i c rs rs' → Rel f (i :: rs) (c ++ rs')

theorem Rel.sound : ∀ {S T : List XInstruction}, Rel f S T → GoodAll f S →
    (∀ v, Pend f T v → Pend f S v) ∧ GoodAll f T
  | _, _, .nil, _ => ⟨fun _ h => h, trivial⟩
  | _, _, .cons hr hs, hg => by
      obtain ⟨h1, h2⟩ := hr.sound hg.2
      obtain ⟨h3, h4⟩ := hs h1 hg.1
      exact ⟨h3, (goodAll_append _ _).2 ⟨h4, h2⟩⟩

theorem slotList_rel {S T : List XInstruction} (hr : Rel f S T) (h : SlotList f S) :
    SlotList f T :=
  let ⟨h1, h2⟩ := hr.sound h.2
  ⟨fun v hv => h.1 v (h1 v hv), h2⟩

theorem stepOK_self (i : XInstruction) (rs rs' : List XInstruction) : StepOK f i [i] rs rs' := by
  intro hsub hdef
  refine ⟨fun v hv => ?_, defOK_anti hdef hsub, trivial⟩
  simp only [List.singleton_append, Pend] at hv ⊢
  rcases hv with ⟨h1, h2, h3⟩ | h
  · exact .inl ⟨hsub v h1, h2, h3⟩
  · exact .inr h

theorem stepOK_gen {i : XInstruction} {c rs rs' : List XInstruction}
    (hU : ∀ ins ∈ c, ∀ v ∈ instructionUses ins, outB f v = true → v ∈ instructionUses i)
    (hD : DefOK f i (Pend f rs) → ∀ v, Pend f rs v → v ∈ instrDefs i → ∃ ins ∈ c, v ∈ instrDefs ins)
    (hK : keeps i = false → ∃ ins ∈ c, keeps ins = false)
    (hG : (∀ v, Pend f rs' v → Pend f rs v) → DefOK f i (Pend f rs') → GoodT f c rs') :
    StepOK f i c rs rs' := by
  intro hsub hdef
  refine ⟨fun v hv => ?_, hG hsub (defOK_anti hdef hsub)⟩
  simp only [Pend]
  rcases pend_append c rs' v hv with ⟨h1, h2, h3⟩ | ⟨⟨ins, hi, hu⟩, ho⟩
  · have hp := hsub v h1
    refine .inl ⟨hp, fun hd => ?_, ?_⟩
    · obtain ⟨ins, hi, hd'⟩ := hD hdef v hp hd
      exact h2 ins hi hd'
    · cases hk : keeps i
      · obtain ⟨ins, hi, hk'⟩ := hK hk
        rw [h3 ins hi] at hk'; cases hk'
      · rfl
  · exact .inr ⟨hU ins hi v hu ho, ho⟩

/-- Code whose instructions all accept any pending set. -/
theorem goodT_last {c : List XInstruction} {last : XInstruction} {rs : List XInstruction}
    (hc : ∀ ins ∈ c, ∀ P, DefOK f ins P) (hl : DefOK f last (Pend f rs)) :
    GoodT f (c ++ [last]) rs :=
  (goodT_append c [last] rs).2 ⟨goodT_of_all _ _ hc, hl, trivial⟩

theorem not_pend_of {is : List XInstruction}
    (h : ∀ ins ∈ is, ∀ v ∈ instructionUses ins, outB f v = false) (v : Nat) : ¬ Pend f is v := by
  intro hp
  rcases pend_append is [] v (by simpa using hp) with ⟨h1, _⟩ | ⟨⟨ins, hi, hu⟩, ho⟩
  · exact h1
  · rw [h ins hi v hu] at ho; cases ho

end Generic

/-! ## Only fixed locations matter -/

theorem fixed_eq_fixedAt (f : XFunction) (x : Nat) :
    (variableInfo f x).fixed = fixedAt f.variables x := by
  unfold variableInfo fixedAt; cases f.variables[x]? <;> rfl

theorem slotList_congr {f g : XFunction} (h : ∀ x, fixedAt f.variables x = fixedAt g.variables x)
    (is : List XInstruction) (hs : SlotList f is) : SlotList g is := by
  have hv : ∀ x, (variableInfo f x).fixed = (variableInfo g x).fixed := fun x => by
    rw [fixed_eq_fixedAt, fixed_eq_fixedAt, h]
  have hr : registerNode f = registerNode g := funext fun x => by unfold registerNode; rw [hv]
  have ho : outB f = outB g := funext fun x => by unfold outB; rw [hv]
  have hS : SlotR f = SlotR g := funext fun x => funext fun y => by
    unfold SlotR; rw [hr, hv x, hv y]
  have hp : Pend f = Pend g := by
    funext is v
    induction is with
    | nil => rfl
    | cons i is ih => simp only [Pend, ih, ho]
  have hd : DefOK f = DefOK g := by
    funext i P
    cases i <;> simp only [DefOK, hr, ho, hS]
  have hg : GoodAll f = GoodAll g := by
    funext is
    induction is with
    | nil => rfl
    | cons i is ih => simp only [GoodAll, ih, hd, hp]
  unfold SlotList at hs ⊢
  rw [← hp, ← hg]; exact hs

theorem ext_fixedAt {v v' : Array Variable} (h : Ext v v') (x : Nat) : fixedAt v' x = fixedAt v x := by
  unfold fixedAt
  by_cases hx : x < v.size
  · rw [h.2.1 x hx]
  · rw [Array.getElem?_eq_none (by omega : v.size ≤ x)]
    cases hy : v'[x]? with
    | none => rfl
    | some y => simp [h.2.2 x y (by omega) hy]

/-! ## Dead-code elimination -/

/-- Calls and tail calls, the only instructions whose uses `liveBefore` adds unconditionally
among those that may use an outgoing-slot variable. -/
def CallLike : XInstruction → Prop
  | .call .. | .tailcall .. => True
  | _ => False

/-- Only calls and tail calls use outgoing-slot variables. -/
def NoOutUse (f : XFunction) (ins : XInstruction) : Prop :=
  ¬ CallLike ins → ∀ v ∈ instructionUses ins, outB f v = false

theorem live_keep (g : XFunction) (i : XInstruction) (A : IndexSet) (v : Nat) (hA : v ∈ A)
    (hd : v ∉ instrDefs i) (hk : keeps i = true) : v ∈ liveBefore g i A := by
  cases i with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove] <;>
        simp only [instrDefs] at hd <;> grind
  | _ =>
      simp only [liveBefore]
      repeat' split
      all_goals
        try simp only [mem_addUses, mem_setRemove, mem_insert', mem_erase', mem_setOfList]
        simp only [instrDefs, keeps, List.mem_cons, List.not_mem_nil, or_false] at hd hk ⊢
        grind

theorem live_call (g : XFunction) (i : XInstruction) (A : IndexSet) (v : Nat) (hc : CallLike i)
    (hu : v ∈ instructionUses i) : v ∈ liveBefore g i A := by
  cases i <;> simp only [CallLike] at hc
  · simp only [liveBefore, mem_addUses]; exact .inr hu
  · simp only [liveBefore, mem_setOfList]; exact hu

theorem pend_live {f : XFunction} (g : XFunction) (A : IndexSet) :
    ∀ (rs : List XInstruction), (∀ ins ∈ rs, NoOutUse f ins) → ∀ v, Pend f rs v →
      v ∈ rs.foldr (liveBefore g) A
  | [], _, _, h => h.elim
  | i :: rs, hR, v, h => by
      rw [List.foldr_cons]
      rcases h with ⟨h, hd, hk⟩ | ⟨hu, ho⟩
      · exact live_keep g i _ v (pend_live g A rs (fun ins hi => hR ins (by simp [hi])) v h) hd hk
      · by_cases hc : CallLike i
        · exact live_call g i _ v hc hu
        · rw [hR i List.mem_cons_self hc v hu] at ho; cases ho

theorem eliminateBlock_cons (g : XFunction) (i : XInstruction) (is : List XInstruction)
    (A : IndexSet) : eliminateBlock g (i :: is) A =
      eliminateInstruction g i (is.foldr (liveBefore g) A) ++ eliminateBlock g is A := by
  have h1 := eliminateBlock_fst g is A
  unfold eliminateBlock at h1 ⊢
  rw [List.foldr_cons]
  revert h1
  generalize List.foldr _ (A, []) is = p
  obtain ⟨a, c⟩ := p
  intro h1
  simp only at h1 ⊢
  rw [h1]

theorem mem_keepDebug_go (keep : builtin_arg Nat → Bool) :
    ∀ (dropped args : List (builtin_arg Nat)) (a : builtin_arg Nat),
      a ∈ keepDebugArguments.go keep dropped args → a ∈ args
  | _, [], a, h => by simp [keepDebugArguments.go] at h
  | dropped, b :: args, a, h => by
      unfold keepDebugArguments.go at h
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_keepDebug_go keep [] args a h)
      · exact List.mem_cons_of_mem _ (mem_keepDebug_go keep _ args a h)

theorem mem_params_args {v : Nat} : ∀ {args : List (builtin_arg Nat)},
    v ∈ params_of_builtin_args args ↔ ∃ a ∈ args, v ∈ params_of_builtin_arg a
  | [] => by simp [params_of_builtin_args]
  | a :: args => by
      rw [params_of_builtin_args_cons, List.mem_append, mem_params_args]
      simp

theorem dce_step {f : XFunction} (g : XFunction) (i : XInstruction) (after : IndexSet)
    (rs rs' : List XInstruction) (hlive : ∀ v, Pend f rs v → v ∈ after) :
    StepOK f i (eliminateInstruction g i after) rs rs' := by
  -- Dropping `i` entirely: its definitions are not pending.
  have drop : ∀ ds : List Nat, instrDefs i = ds → keeps i = true → (∀ d ∈ ds, d ∉ after) →
      StepOK f i [] rs rs' := fun ds hds hk hd =>
    stepOK_gen (by simp) (fun _ v hp hv => absurd (hlive v hp) (hd v (hds ▸ hv)))
      (fun h => by rw [hk] at h; cases h) fun _ _ => trivial
  cases i with
  | move s d =>
      simp only [eliminateInstruction]
      split
      · exact stepOK_self _ _ _
      · rename_i hc
        exact drop [d] rfl rfl fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          intro hm; exact hc (by simp [contains_iff.2 hm])
  | op o args d | load c a args d =>
      simp only [eliminateInstruction]
      split
      · exact stepOK_self _ _ _
      · rename_i hc
        exact drop [d] rfl rfl fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          intro hm; exact hc (contains_iff.2 hm)
  | parmove srcs ds it ft =>
      simp only [eliminateInstruction]
      generalize hK : (srcs.zip ds).filter (fun p => after.contains p.2 || fixedStack g p.1) = K
      have hKz : ∀ p ∈ K, p ∈ srcs.zip ds := fun p hp => by
        rw [← hK] at hp; exact (List.mem_filter.1 hp).1
      have hfst : ∀ s ∈ K.map Prod.fst, s ∈ srcs := fun s hs => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs; exact (List.of_mem_zip (hKz p hp)).1
      have hsnd : ∀ d ∈ K.map Prod.snd, d ∈ ds := fun d hd => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd; exact (List.of_mem_zip (hKz p hp)).2
      -- A live destination keeps its pair, given matching lengths.
      have hkeep : srcs.length = ds.length → ∀ v ∈ ds, v ∈ after → v ∈ K.map Prod.snd := by
        intro hlen v hv ha
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        refine List.mem_map.2 ⟨(srcs[k]'(by omega), ds[k]), ?_, rfl⟩
        rw [← hK, List.mem_filter]
        refine ⟨List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩, ?_⟩
        simp [contains_iff.2 ha]
      have hlen_of : DefOK f (.parmove srcs ds it ft) (Pend f rs) → srcs.length = ds.length :=
        fun h => h.2.2.1
      have hdefs : DefOK f (.parmove srcs ds it ft) (Pend f rs) → ∀ v, Pend f rs v → v ∈ ds →
          v ∈ K.map Prod.snd := fun h v hp hv => hkeep (hlen_of h) v hv (hlive v hp)
      split
      · exact stepOK_gen (by simp) (fun h v hp hv => by
          have := hdefs h v hp hv; simp at this) (fun h => by cases h) fun _ _ => trivial
      · rename_i s d
        refine stepOK_gen (fun ins hi v hv _ => ?_) (fun h v hp hv => ⟨_, List.mem_singleton_self _, ?_⟩)
          (fun h => by cases h) fun hsub h => ⟨?_, trivial⟩
        · simp only [List.mem_singleton] at hi; subst hi
          simp only [instructionUses, List.mem_singleton] at hv; subst hv
          exact hfst _ (by simp)
        · have := hdefs h v hp hv; simp at this; simp [instrDefs, this]
        · obtain ⟨hit, hft, hlen, hdo, hpair⟩ := h
          have hd : d ∈ ds := hsnd d (by simp)
          intro hdr
          refine ⟨(hdo d hd hdr).1, fun v hv => ?_⟩
          have hvd := (hdo d hd hdr).2 v hv
          have := hkeep hlen v hvd (hlive v (hsub v hv))
          simpa using this
      · refine stepOK_gen (fun ins hi v hv _ => ?_) (fun h v hp hv => ⟨_, List.mem_singleton_self _, ?_⟩)
          (fun h => by cases h) fun hsub h => ⟨?_, trivial⟩
        · simp only [List.mem_singleton] at hi; subst hi
          exact hfst v hv
        · exact hdefs h v hp hv
        · obtain ⟨hit, hft, hlen, hdo, hpair⟩ := h
          refine ⟨hit, hft, by simp, fun d hd hdr => ⟨(hdo d (hsnd d hd) hdr).1, fun v hv => ?_⟩,
            fun d hd d' hd' hne => hpair d (hsnd d hd) d' (hsnd d' hd') hne⟩
          exact hkeep hlen v ((hdo d (hsnd d hd) hdr).2 v hv) (hlive v (hsub v hv))
  | builtin e args res =>
      cases e
      case EF_debug kind text types =>
        simp only [eliminateInstruction]
        refine stepOK_gen (fun ins hi v hv _ => ?_) (fun _ v _ hv => ⟨_, List.mem_singleton_self _, hv⟩)
          (fun h => by cases h) fun _ h => ⟨h, trivial⟩
        simp only [List.mem_singleton] at hi; subst hi
        simp only [instructionUses] at hv ⊢
        obtain ⟨a, ha, hv⟩ := mem_params_args.1 hv
        exact mem_params_args.2 ⟨a, mem_keepDebug_go _ _ _ a ha, hv⟩
      all_goals exact stepOK_self _ _ _
  | _ => exact stepOK_self _ _ _

theorem dce_rel {f : XFunction} (g : XFunction) (A : IndexSet) :
    ∀ (is : List XInstruction), (∀ ins ∈ is, NoOutUse f ins) → Rel f is (eliminateBlock g is A)
  | [], _ => .nil
  | i :: is, h => by
      rw [eliminateBlock_cons]
      have hR : ∀ ins ∈ is, NoOutUse f ins := fun ins hi => h ins (by simp [hi])
      exact .cons (dce_rel g A is hR) (dce_step g i _ _ _ (pend_live g A is hR))

/-- Dead-code elimination keeps `SlotList`, for blocks where only calls use outgoing-slot
variables. -/
theorem dce_slot {g : XFunction} (L : Liveness)
    (h : ∀ b ∈ g.blocks.toList, SlotList g b.instructions ∧ ∀ ins ∈ b.instructions, NoOutUse g ins) :
    ∀ b ∈ (eliminateDeadCode g L).1.blocks.toList,
      SlotList (eliminateDeadCode g L).1 b.instructions := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have he := eliminateDeadCode_blocks g L i
  rw [Array.getElem?_eq_getElem (by simpa using hi)] at he
  cases hg : g.blocks[i]? with
  | none => rw [hg] at he; cases he
  | some b0 =>
      rw [hg] at he
      simp only [Option.map_some, Option.some.injEq] at he
      simp only [Array.getElem_toList, he, eliminatedBlock]
      have hmem : b0 ∈ g.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
      exact slotList_congr (f := g) (g := (eliminateDeadCode g L).1) (fun _ => rfl) _
        (slotList_rel (dce_rel g _ _ (h b0 hmem).2) (h b0 hmem).1)

/-! ## Spill rounds -/

section Spill

theorem fresh_info {f : XFunction} {t : Nat} (h : f.variables.size ≤ t) :
    variableInfo f t = { type := .Tint } := by
  unfold variableInfo; rw [Array.getElem?_eq_none h]; rfl

theorem fresh_out {f : XFunction} {t : Nat} (h : f.variables.size ≤ t) : outB f t = false := by
  unfold outB; rw [fresh_info h]

theorem fresh_reg {f : XFunction} {t : Nat} (h : f.variables.size ≤ t) :
    registerNode f t = true := by
  unfold registerNode; rw [fresh_info h]

theorem reg_of_outB {f : XFunction} {v : Nat} (h : outB f v = true) : registerNode f v = false := by
  obtain ⟨d, t, hv⟩ := outB_true h
  unfold registerNode; rw [hv]

theorem out_of_reg {f : XFunction} {v : Nat} (h : registerNode f v = true) : outB f v = false := by
  cases ho : outB f v
  · rfl
  · rw [reg_of_outB ho] at h; cases h

variable (f : XFunction)

/-- The spill state has at least `f`'s variables, and no remembered temporary is an
outgoing-slot variable. -/
def SI (s : SpillState) : Prop :=
  f.variables.size ≤ s.variables.size ∧ ∀ e ∈ s.equations, outB f e.temporary = false

/-- Partial correctness of a spill action: from a state meeting `SI`, a successful run keeps `SI`
and appends code `d` with `Q a d`. -/
def Em {α : Type} (Q : α → List XInstruction → Prop) (m : SpillM α) : Prop :=
  ∀ (L : List XInstruction) (s : SpillState), SI f s → s.code.toList = L →
    ∀ a s', m.run s = .ok (a, s') → SI f s' ∧ ∃ d, s'.code.toList = L ++ d ∧ Q a d

variable {f}

theorem em_pure {α : Type} {Q : α → List XInstruction → Prop} {a : α} (h : Q a []) :
    Em f Q (pure a) := by
  intro L s hs hc b s' hr
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs, [], by simp [hc], h⟩

theorem em_bind {α β : Type} {Q1 : α → List XInstruction → Prop} {Q : β → List XInstruction → Prop}
    {m : SpillM α} {k : α → SpillM β} (hm : Em f Q1 m)
    (hk : ∀ a d1, Q1 a d1 → Em f (fun b d2 => Q b (d1 ++ d2)) (k a)) : Em f Q (m >>= k) := by
  intro L s hs hc b s' hr
  simp only [StateT.run, bind, StateT.bind, Except.bind] at hr
  split at hr
  · cases hr
  · next p hp =>
      obtain ⟨hs1, d1, hc1, hq1⟩ := hm L s hs hc p.1 p.2 hp
      obtain ⟨hs2, d2, hc2, hq2⟩ := hk p.1 d1 hq1 (L ++ d1) p.2 hs1 hc1 b s' hr
      exact ⟨hs2, d1 ++ d2, by simp [hc2], hq2⟩

theorem em_mono {α : Type} {Q Q' : α → List XInstruction → Prop} {m : SpillM α} (hm : Em f Q m)
    (h : ∀ a d, Q a d → Q' a d) : Em f Q' m := fun L s hs hc a s' hr =>
  let ⟨h1, d, h2, h3⟩ := hm L s hs hc a s' hr; ⟨h1, d, h2, h a d h3⟩

theorem em_map {α β : Type} {Q : α → List XInstruction → Prop} {m : SpillM α} (g : α → β)
    (hm : Em f Q m) : Em f (fun b d => ∃ a, b = g a ∧ Q a d) (g <$> m) := by
  intro L s hs hc b s' hr
  simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind] at hr
  split at hr
  · cases hr
  · next p hp =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨h1, d, h2, h3⟩ := hm L s hs hc p.1 p.2 hp
      exact ⟨h1, d, h2, p.1, rfl, h3⟩

theorem em_throw {α : Type} {Q : α → List XInstruction → Prop} (e : String) :
    Em f Q (throw e : SpillM α) := by
  intro L s _ _ b s' h
  simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  cases h

theorem em_get_bind {β : Type} {Q : β → List XInstruction → Prop} {k : SpillState → SpillM β}
    (h : ∀ st, SI f st → Em f Q (k st)) : Em f Q (get >>= k) := by
  intro L s hs hc b s' hr
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure] at hr
  exact h s hs L s hs hc b s' hr

theorem em_modify (g : SpillState → SpillState) (hg : ∀ s, SI f s → SI f (g s))
    (hc : ∀ s, (g s).code = s.code) : Em f (fun _ d => d = []) (modify g : SpillM Unit) := by
  intro L s hs hcs a s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq] at h
  cases h
  exact ⟨hg s hs, [], by rw [hc, hcs]; simp, rfl⟩

theorem em_emit (i : XInstruction) : Em f (fun _ d => d = [i]) (emitSpill i) := by
  intro L s hs hcs a s' h
  simp only [emitSpill, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run,
    pure, Except.pure, Except.ok.injEq] at h
  cases h
  exact ⟨hs, [i], by simp [hcs], rfl⟩

theorem em_kill (v : Nat) : Em f (fun _ d => d = []) (killValue v) := by
  unfold killValue
  exact em_modify _ (fun s hs => ⟨hs.1, fun e he => hs.2 e (List.mem_filter.1 he).1⟩) fun _ => rfl

theorem em_remember (v t : Nat) (ht : outB f t = false) :
    Em f (fun _ d => d = []) (rememberValue v t) := by
  unfold rememberValue
  refine em_modify _ (fun s hs => ⟨hs.1, fun e he => ?_⟩) fun _ => rfl
  rcases List.mem_cons.1 he with rfl | he
  · exact ht
  · exact hs.2 e he

theorem em_spillTemp (v : Nat) :
    Em f (fun t d => d = [] ∧ f.variables.size ≤ t) (spillTemporary v) := by
  intro L s hs hcs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.bind, Except.pure] at h
  cases hv : s.variables[v]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨by simp; have := hs.1; omega, hs.2⟩, [], by simp [hcs], rfl, hs.1⟩

theorem em_forM_emit : ∀ l : List XInstruction, Em f (fun _ d => d = l) (l.forM emitSpill)
  | [] => em_pure rfl
  | i :: l => by
      show Em f _ (emitSpill i >>= fun _ => l.forM emitSpill)
      refine em_bind (em_emit i) fun _ d1 h1 => ?_
      subst h1
      exact em_mono (em_forM_emit l) fun _ d h => by subst h; rfl

theorem em_forM_kill : ∀ l : List Nat, Em f (fun _ d => d = []) (l.forM killValue)
  | [] => em_pure rfl
  | v :: l => by
      show Em f _ (killValue v >>= fun _ => l.forM killValue)
      refine em_bind (em_kill v) fun _ d1 h1 => ?_
      subst h1
      exact em_mono (em_forM_kill l) fun _ d h => by subst h; rfl

/-- What a reload leaves behind. -/
def RL1 (f : XFunction) (sp : IndexSet) (v r : Nat) (d : List XInstruction) : Prop :=
  (d = [] ∧ ((sp.contains v = false ∧ r = v) ∨ outB f r = false)) ∨
    (d = [.reload v r] ∧ f.variables.size ≤ r)

theorem em_reload (sp : IndexSet) (v : Nat) : Em f (RL1 f sp v) (reloadValue sp v) := by
  unfold reloadValue
  split
  · rename_i hc
    exact em_pure (.inl ⟨rfl, .inl ⟨by revert hc; cases sp.contains v <;> simp, rfl⟩⟩)
  · refine em_get_bind fun st hst => ?_
    split
    · rename_i e he
      refine em_bind (em_modify _ (fun s hs => hs) fun _ => rfl) fun _ d1 h1 => ?_
      subst h1
      exact em_pure (.inl ⟨rfl, .inr (hst.2 e (List.mem_of_find?_eq_some he))⟩)
    · refine em_bind (em_spillTemp v) fun t d1 h1 => ?_
      obtain ⟨rfl, ht⟩ := h1
      refine em_bind (em_emit _) fun _ d2 h2 => ?_
      subst h2
      refine em_bind (em_remember v t (fresh_out ht)) fun _ d3 h3 => ?_
      subst h3
      exact em_pure (.inr ⟨by simp, ht⟩)

/-- Reload code for values among `vs`, and the operands that replace them. -/
def RLs (f : XFunction) (vs : List Nat) (d : List XInstruction) (rs : List Nat) : Prop :=
  (∀ ins ∈ d, ∃ v ∈ vs, ∃ t, ins = .reload v t ∧ f.variables.size ≤ t) ∧
    ∀ r ∈ rs, r ∈ vs ∨ outB f r = false

theorem RL1.rls {sp : IndexSet} {v r : Nat} {d : List XInstruction} (h : RL1 f sp v r d) :
    RLs f [v] d [r] := by
  refine ⟨fun ins hi => ?_, fun x hx => ?_⟩
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, ht⟩
    · cases hi
    · simp only [List.mem_singleton] at hi; exact ⟨v, by simp, r, hi, ht⟩
  · simp only [List.mem_singleton] at hx; subst hx
    rcases h with ⟨_, ⟨_, rfl⟩ | h⟩ | ⟨_, ht⟩
    · exact .inl (by simp)
    · exact .inr h
    · exact .inr (fresh_out ht)

theorem RLs.append {vs ws : List Nat} {d e : List XInstruction} {rs qs : List Nat}
    (h1 : RLs f vs d rs) (h2 : RLs f ws e qs) : RLs f (vs ++ ws) (d ++ e) (rs ++ qs) := by
  refine ⟨fun ins hi => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨v, hv, t, h, ht⟩ := h1.1 ins hi; exact ⟨v, by simp [hv], t, h, ht⟩
    · obtain ⟨v, hv, t, h, ht⟩ := h2.1 ins hi; exact ⟨v, by simp [hv], t, h, ht⟩
  · rcases List.mem_append.1 hx with hx | hx
    · rcases h1.2 x hx with h | h
      · exact .inl (by simp [h])
      · exact .inr h
    · rcases h2.2 x hx with h | h
      · exact .inl (by simp [h])
      · exact .inr h

theorem em_reloads (sp : IndexSet) :
    ∀ vs : List Nat, Em f (fun rs d => RLs f vs d rs) (vs.mapM (reloadValue sp))
  | [] => em_pure ⟨by simp, by simp⟩
  | v :: vs => by
      rw [List.mapM_cons]
      refine em_bind (em_reload sp v) fun r d1 h1 => ?_
      refine em_bind (em_reloads sp vs) fun rs d2 h2 => ?_
      refine em_pure ?_
      simpa using h1.rls.append h2

theorem em_save (sp : IndexSet) (v : Nat) :
    Em f (fun p d => d = [] ∧ ((p.1 = v ∧ p.2 = []) ∨
      (f.variables.size ≤ p.1 ∧ p.2 = [.spill p.1 v]))) (saveValue sp v) := by
  unfold saveValue
  refine em_bind (em_kill v) fun _ d1 h1 => ?_
  subst h1
  split
  · exact em_pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · refine em_bind (em_spillTemp v) fun t d2 h2 => ?_
    obtain ⟨rfl, ht⟩ := h2
    refine em_bind (em_remember v t (fresh_out ht)) fun _ d3 h3 => ?_
    subst h3
    exact em_pure ⟨rfl, .inr ⟨ht, rfl⟩⟩

theorem em_reloadBuiltin (sp : IndexSet) : ∀ a : builtin_arg Nat,
    Em f (fun a' d => RLs f (params_of_builtin_arg a) d (params_of_builtin_arg a'))
      (reloadBuiltin sp a)
  | .BA x => by
      unfold reloadBuiltin
      refine em_bind (em_reload sp x) fun r d1 h1 => em_pure ?_
      simpa [params_of_builtin_arg] using h1.rls
  | .BA_splitlong h l | .BA_addptr h l => by
      unfold reloadBuiltin
      refine em_bind (em_reloadBuiltin sp h) fun h' d1 h1 => ?_
      refine em_bind (em_reloadBuiltin sp l) fun l' d2 h2 => em_pure ?_
      simpa [params_of_builtin_arg] using h1.append h2
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin; exact em_pure ⟨by simp, by simp [params_of_builtin_arg]⟩

theorem em_reloadBuiltins (sp : IndexSet) : ∀ args : List (builtin_arg Nat),
    Em f (fun args' d => RLs f (params_of_builtin_args args) d (params_of_builtin_args args'))
      (args.mapM (reloadBuiltin sp))
  | [] => em_pure ⟨by simp [params_of_builtin_args], by simp [params_of_builtin_args]⟩
  | a :: args => by
      rw [List.mapM_cons]
      refine em_bind (em_reloadBuiltin sp a) fun a' d1 h1 => ?_
      refine em_bind (em_reloadBuiltins sp args) fun args' d2 h2 => em_pure ?_
      simpa [params_of_builtin_args_cons] using h1.append h2

theorem em_saveBuiltin (sp : IndexSet) : ∀ res : builtin_res Nat,
    Em f (fun p d => d = [] ∧
      (∀ r ∈ params_of_builtin_res p.1, r ∈ params_of_builtin_res res ∨ f.variables.size ≤ r) ∧
      ∀ ins ∈ p.2, ∃ t r, ins = .spill t r ∧ f.variables.size ≤ t ∧ r ∈ params_of_builtin_res res)
      (saveBuiltin sp res)
  | .BR x => by
      unfold saveBuiltin
      refine em_bind (em_save sp x) fun p d1 h1 => em_pure ?_
      obtain ⟨rfl, h | h⟩ := h1
      · refine ⟨rfl, fun r hr => .inl ?_, fun ins hi => ?_⟩
        · simpa [params_of_builtin_res, h.1] using hr
        · rw [h.2] at hi; cases hi
      · refine ⟨rfl, fun r hr => .inr ?_, fun ins hi => ?_⟩
        · simp only [params_of_builtin_res, List.mem_singleton] at hr; subst hr; exact h.1
        · rw [h.2, List.mem_singleton] at hi
          exact ⟨_, _, hi, h.1, by simp [params_of_builtin_res]⟩
  | .BR_none => by unfold saveBuiltin; exact em_pure ⟨rfl, by simp [params_of_builtin_res], by simp⟩
  | .BR_splitlong h l => by
      unfold saveBuiltin
      refine em_bind (em_saveBuiltin sp h) fun ph d1 h1 => ?_
      refine em_bind (em_saveBuiltin sp l) fun pl d2 h2 => em_pure ?_
      obtain ⟨rfl, a1, b1⟩ := h1
      obtain ⟨rfl, a2, b2⟩ := h2
      refine ⟨rfl, fun r hr => ?_, fun ins hi => ?_⟩
      · simp only [params_of_builtin_res, List.mem_append] at hr ⊢
        rcases hr with hr | hr
        · rcases a1 r hr with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · rcases a2 r hr with h | h
          · exact .inl (.inr h)
          · exact .inr h
      · simp only [List.mem_append] at hi
        rcases hi with hi | hi
        · obtain ⟨t, r, e, ht, hr⟩ := b1 ins hi
          exact ⟨t, r, e, ht, by simp [params_of_builtin_res, hr]⟩
        · obtain ⟨t, r, e, ht, hr⟩ := b2 ins hi
          exact ⟨t, r, e, ht, by simp [params_of_builtin_res, hr]⟩

/-- The common shape of spill code: helpers around one instruction `core` that inherits the source
instruction's definitions. -/
theorem stepOK_spill {i core : XInstruction} {c pre post : List XInstruction}
    (hc : c = pre ++ core :: post)
    (hU : ∀ ins ∈ c, ∀ v ∈ instructionUses ins, v ∈ instructionUses i ∨ outB f v = false)
    (hA : ∀ ins ∈ pre ++ post, ∀ P, DefOK f ins P)
    (hD : ∀ P, DefOK f i P → ∀ v, outB f v = true → v ∈ instrDefs i → v ∈ instrDefs core)
    (hK : keeps i = false → keeps core = false)
    (hG : ∀ P, DefOK f i P → DefOK f core P)
    (hpost : post = [] ∨ ∀ P, DefOK f core P) (rs rs' : List XInstruction) :
    StepOK f i c rs rs' := by
  subst hc
  refine stepOK_gen (fun ins hi v hv ho => (hU ins hi v hv).resolve_right (by rw [ho]; simp))
    (fun hdef v hp hv => ⟨core, by simp, hD _ hdef v (pend_outB hp) hv⟩)
    (fun hk => ⟨core, by simp, hK hk⟩) fun _ hdef => ?_
  refine (goodT_append pre (core :: post) rs').2
    ⟨goodT_of_all _ _ fun ins hi => hA ins (by simp [hi]), ?_,
      goodT_of_all _ _ fun ins hi => hA ins (by simp [hi])⟩
  rcases hpost with rfl | h
  · exact hG _ hdef
  · exact h _


theorem stepOK_spill' {i core : XInstruction} {c pre post : List XInstruction}
    (hc : c = pre ++ core :: post)
    (hU : ∀ ins ∈ pre ++ core :: post, ∀ v ∈ instructionUses ins,
      v ∈ instructionUses i ∨ outB f v = false)
    (hA : ∀ ins ∈ pre ++ post, ∀ P, DefOK f ins P)
    (hD : ∀ P, DefOK f i P → ∀ v, outB f v = true → v ∈ instrDefs i → v ∈ instrDefs core)
    (hK : keeps i = false → keeps core = false)
    (hG : ∀ P, DefOK f i P → DefOK f core P)
    (hpost : post = [] ∨ ∀ P, DefOK f core P) (rs rs' : List XInstruction) :
    StepOK f i c rs rs' :=
  stepOK_spill hc (hc ▸ hU) hA hD hK hG hpost rs rs'

theorem uses_of_rls {i core : XInstruction} {vs ops : List Nat} {pre post : List XInstruction}
    (h : RLs f vs pre ops) (hsub : ∀ v ∈ vs, v ∈ instructionUses i)
    (hcore : ∀ v ∈ instructionUses core, v ∈ ops ∨ v ∈ instructionUses i)
    (hpost : ∀ ins ∈ post, ∀ v ∈ instructionUses ins, outB f v = false) :
    ∀ ins ∈ pre ++ core :: post, ∀ v ∈ instructionUses ins,
      v ∈ instructionUses i ∨ outB f v = false := by
  intro ins hi v hv
  rcases List.mem_append.1 hi with hi | hi
  · obtain ⟨w, hw, t, rfl, _⟩ := h.1 ins hi
    simp only [instructionUses, List.mem_singleton] at hv; subst hv
    exact .inl (hsub _ hw)
  · rcases List.mem_cons.1 hi with rfl | hi
    · rcases hcore v hv with h' | h'
      · rcases h.2 v h' with h'' | h''
        · exact .inl (hsub v h'')
        · exact .inr h''
      · exact .inl h'
    · exact .inr (hpost ins hi v hv)

theorem defs_reg {i : XInstruction} (h : ∀ v ∈ instrDefs i, registerNode f v = true)
    (core : XInstruction) (P : Nat → Prop) (_ : DefOK f i P) (v : Nat) (hv : outB f v = true)
    (hd : v ∈ instrDefs i) : v ∈ instrDefs core := by
  have := h v hd; rw [reg_of_outB hv] at this; cases this

theorem save_facts {r r' : Nat} {aft : List XInstruction}
    (hp : r' = r ∧ aft = [] ∨ f.variables.size ≤ r' ∧ aft = [.spill r' r])
    (hr : registerNode f r = true) :
    registerNode f r' = true ∧ (∀ ins ∈ aft, ∀ v ∈ instructionUses ins, outB f v = false) ∧
      ∀ ins ∈ aft, ∀ P, DefOK f ins P := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨hr, by simp, by simp⟩
  · refine ⟨fresh_reg h, ?_, ?_⟩
    · simp only [List.mem_singleton]; rintro _ rfl v hv
      simp only [instructionUses, List.mem_singleton] at hv; subst hv; exact fresh_out h
    · simp only [List.mem_singleton]; rintro _ rfl P hr'; rw [hr] at hr'; cases hr'

theorem stepOK_of_eq {i : XInstruction} {c c' rs rs' : List XInstruction} (h : c = c')
    (hs : StepOK f i c' rs rs') : StepOK f i c rs rs' := h ▸ hs

theorem em_clear : Em f (fun _ d => d = [])
    (modify fun state => { state with equations := [] } : SpillM Unit) :=
  em_modify _ (fun _ hs => ⟨hs.1, by simp⟩) fun _ => rfl

theorem RLs.uses {vs : List Nat} {d : List XInstruction} {rs : List Nat} (h : RLs f vs d rs) :
    ∀ ins ∈ d, ∀ v ∈ instructionUses ins, v ∈ vs := by
  intro ins hi v hv
  obtain ⟨w, hw, t, rfl, _⟩ := h.1 ins hi
  simp only [instructionUses, List.mem_singleton] at hv; subst hv; exact hw

theorem RLs.defs {vs : List Nat} {d : List XInstruction} {rs : List Nat} (h : RLs f vs d rs) :
    ∀ ins ∈ d, ∀ P, DefOK f ins P := by
  intro ins hi P
  obtain ⟨w, hw, t, rfl, ht⟩ := h.1 ins hi
  intro hr; rw [fresh_reg ht] at hr; cases hr

end Spill

section SpillInstr
variable {f : XFunction}

theorem stepOK_asis {i : XInstruction} {c : List XInstruction} (hc : c = [i])
    (rs rs' : List XInstruction) : StepOK f i c rs rs' := by
  subst hc; exact stepOK_self i rs rs'

-- Uses of spill code: reloads of values the source uses (`hu`, `hsub`), and operands drawn from
-- them or not outgoing-slot variables.
set_option hygiene false in
macro "uses_tac" : tactic => `(tactic| (
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
    List.singleton_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp,
    forall_and, forall_eq]
  try and_intros
  all_goals first
    | (intro x hx v hv; exact .inl (hsub v (hu x hx v hv)))
    | (simp only [instructionUses, targetUses]; grind)))

theorem trim_SI (age : Nat) (s : SpillState) (hs : SI f s) :
    SI f { s with equations := trimEquations 3 age s.equations } := by
  refine ⟨hs.1, fun e he => ?_⟩
  obtain ⟨o, ho, -, ht⟩ := trimEquations_mem _ _ _ e he
  rw [ht]; exact hs.2 o ho

theorem em_spill_move (sp : IndexSet) (age : Nat) (s d : Nat) {P0 : Nat → Prop}
    (_hdi : DefOK f (.move s d) P0) :
    Em f (fun _ c => ∀ rs rs', StepOK f (.move s d) c rs rs') (spillInstruction sp age (.move s d)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  dsimp only
  split
  · refine em_bind em_clear fun _ dc hc => ?_; subst hc
    refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
    exact em_mono em_clear fun _ d3 h3 => by subst h3; exact stepOK_asis (by simp)
  split
  · rename_i hboth
    simp only [Bool.and_eq_true] at hboth
    refine em_bind (em_reload sp s) fun t d1 h1 => ?_
    have ht : outB f t = false ∧ RLs f [s] d1 [t] := by
      refine ⟨?_, h1.rls⟩
      rcases h1 with ⟨rfl, ⟨hc, _⟩ | h⟩ | ⟨rfl, ht⟩
      · rw [hboth.1] at hc; cases hc
      · exact h
      · exact fresh_out ht
    have hu := ht.2.uses
    refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
    refine em_bind (em_kill _) fun _ d3 h3 => ?_; subst h3
    refine em_mono (em_remember _ _ ht.1) fun _ d4 h4 => ?_; subst h4
    intro rs rs'
    refine stepOK_spill (i := .move s d) (pre := d1) (core := .spill t d) (post := []) (by simp) ?_
      (fun ins hi => ht.2.defs ins ((List.mem_append.1 hi).resolve_right (fun h => by cases h))) (fun _ _ v _ hv => by simpa [instrDefs] using hv)
      (fun h => by cases h) (fun _ h => h) (.inl rfl) rs rs'
    intro ins hi v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append,
      List.append_nil] at hi
    rcases hi with hi | rfl
    · exact .inl (by simpa [instructionUses] using hu ins hi v hv)
    · simp only [instructionUses, List.mem_singleton] at hv; subst hv; exact .inr ht.1
  · refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
    exact em_mono (em_kill _) fun _ d3 h3 => by subst h3; exact stepOK_asis (by simp)

theorem em_spill_parmove (sp : IndexSet) (age : Nat) (srcs ds : List Nat) (it ft : Nat) {P0 : Nat → Prop}
    (_hdi : DefOK f (.parmove srcs ds it ft) P0) :
    Em f (fun _ c => ∀ rs rs', StepOK f (.parmove srcs ds it ft) c rs rs') (spillInstruction sp age (.parmove srcs ds it ft)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
  exact em_mono (em_forM_kill _) fun _ d3 h3 => by subst h3; exact stepOK_asis (by simp)

theorem em_spill_op (sp : IndexSet) (age : Nat) (o : X86.Op.operation) (args : List Nat) (r : Nat) {P0 : Nat → Prop}
    (hdi : DefOK f (.op o args r) P0) :
    Em f (fun _ c => ∀ rs rs', StepOK f (.op o args r) c rs rs') (spillInstruction sp age (.op o args r)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  have hr : registerNode f r = true := hdi
  have hro := out_of_reg hr
  have hD : ∀ (P : Nat → Prop), DefOK f (.op o args r) P → ∀ v, outB f v = true →
      v ∈ instrDefs (.op o args r) → v ∈ instrDefs (.op o args r) := fun _ _ _ _ h => h
  have hDn : ∀ (core : XInstruction) (P : Nat → Prop), DefOK f (.op o args r) P → ∀ v,
      outB f v = true → v ∈ instrDefs (.op o args r) → v ∈ instrDefs core := by
    intro _ _ _ v hv hd
    simp only [instrDefs, List.mem_singleton] at hd; subst hd; rw [hro] at hv; cases hv
  dsimp only
  split
  · rename_i first rest heq
    split
    · refine em_bind (em_reloads sp rest) fun rest' d1 h1 => ?_
      have hu := h1.uses; have hq := h1.2
      have hsub : ∀ v ∈ rest, v ∈ instructionUses (.op o (first :: rest) r) := fun v hv => by
        simp [instructionUses, hv]
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_mono (em_kill _) fun _ d3 h3 => ?_; subst h3
      intro rs rs'
      refine stepOK_spill (pre := d1) (core := .op o (first :: rest') r) (post := []) (by simp)
        ?_ (fun ins hi => h1.defs ins ((List.mem_append.1 hi).resolve_right (fun h => by cases h))) (hDn _) (fun h => by cases h)
        (fun _ _ => hr) (.inl rfl) rs rs'
      uses_tac
    · refine em_bind (em_spillTemp r) fun t d0 h0 => ?_
      obtain ⟨rfl, ht⟩ := h0
      refine em_bind (em_reloads sp rest) fun rest' d1 h1 => ?_
      have hu := h1.uses; have hq := h1.2
      have hsub : ∀ v ∈ rest, v ∈ instructionUses (.op o (first :: rest) r) := fun v hv => by
        simp [instructionUses, hv]
      have hto := fresh_out ht
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_kill _) fun _ d3 h3 => ?_; subst h3
      refine em_mono (em_remember _ _ hto) fun _ d4 h4 => ?_; subst h4
      intro rs rs'
      refine stepOK_spill (pre := d1 ++ [.move first t, .op o (t :: rest') t])
        (core := .spill t r) (post := []) (by simp) ?_ ?_ (hDn _) (fun h => by cases h)
        (fun _ _ h => by rw [hr] at h; cases h) (.inl rfl) rs rs'
      · uses_tac
      · intro ins hi P
        simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hi
        rcases hi with hi | rfl | rfl
        · exact h1.defs ins hi P
        · intro h; rw [fresh_reg ht] at h; cases h
        · exact fresh_reg ht
    · refine em_bind (em_kill _) fun _ d3 h3 => ?_; subst h3
      refine em_bind (em_remember _ _ hro) fun _ d3 h3 => ?_; subst h3
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_reloads sp rest) fun rest' d1 h1 => ?_
      have hu := h1.uses; have hq := h1.2
      have hsub : ∀ v ∈ rest, v ∈ instructionUses (.op o (first :: rest) r) := fun v hv => by
        simp [instructionUses, hv]
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_mono (em_kill _) fun _ d3 h3 => ?_; subst h3
      intro rs rs'
      refine stepOK_spill (pre := [.move first r] ++ d1) (core := .op o (r :: rest') r)
        (post := []) (by simp) ?_ ?_ (hDn _) (fun h => by cases h) (fun _ _ => hr) (.inl rfl) rs rs'
      · uses_tac
      · intro ins hi P
        simp only [List.append_nil, List.mem_cons,
          List.singleton_append] at hi
        rcases hi with rfl | hi
        · intro h; rw [hr] at h; cases h
        · exact h1.defs ins hi P
    · refine em_bind (em_spillTemp r) fun t d0 h0 => ?_
      obtain ⟨rfl, ht⟩ := h0
      have hto := fresh_out ht
      refine em_bind (em_remember _ _ hto) fun _ d3 h3 => ?_; subst h3
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_reloads sp rest) fun rest' d1 h1 => ?_
      have hu := h1.uses; have hq := h1.2
      have hsub : ∀ v ∈ rest, v ∈ instructionUses (.op o (first :: rest) r) := fun v hv => by
        simp [instructionUses, hv]
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_bind (em_kill _) fun _ d3 h3 => ?_; subst h3
      refine em_bind (em_kill _) fun _ d3 h3 => ?_; subst h3
      refine em_mono (em_remember _ _ hto) fun _ d4 h4 => ?_; subst h4
      intro rs rs'
      refine stepOK_spill (pre := [.reload first t] ++ d1 ++ [.op o (t :: rest') t])
        (core := .spill t r) (post := []) (by simp) ?_ ?_ (hDn _) (fun h => by cases h)
        (fun _ _ h => by rw [hr] at h; cases h) (.inl rfl) rs rs'
      · uses_tac
      · intro ins hi P
        simp only [List.cons_append, List.nil_append,
          List.append_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | hi | rfl
        · intro h; rw [fresh_reg ht] at h; cases h
        · exact h1.defs ins hi P
        · exact fresh_reg ht
  · rename_i args _ _ _
    refine em_bind (em_reloads sp args) fun args' d1 h1 => ?_
    have hu := h1.uses; have hq := h1.2
    refine em_bind (em_save sp r) fun p d2 h2 => ?_
    obtain ⟨rfl, hp⟩ := h2
    obtain ⟨r', aft⟩ := p
    simp only at hp
    have hreg' : registerNode f r' = true := by
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact hr
      · exact fresh_reg h
    refine em_bind (em_emit _) fun _ d3 h3 => ?_; subst h3
    refine em_mono (em_forM_emit _) fun _ d4 h4 => ?_; subst d4
    intro rs rs'
    refine stepOK_spill (pre := d1) (core := .op o args' r') (post := aft) (by simp) ?_ ?_
      (hDn _) (fun h => by cases h) (fun _ _ => hreg') (.inr fun _ => hreg') rs rs'
    · have haft : ∀ ins ∈ aft, ∀ v ∈ instructionUses ins, outB f v = false := by
        rcases hp with ⟨_, rfl⟩ | ⟨h, rfl⟩
        · simp
        · simp only [List.mem_singleton]; rintro _ rfl v hv
          simp only [instructionUses, List.mem_singleton] at hv; subst hv; exact fresh_out h
      intro ins hi v hv
      simp only [List.cons_append, List.nil_append,
        List.mem_cons, List.mem_append] at hi
      rcases hi with hi | rfl | hi
      · exact .inl (hu ins hi v hv)
      · exact hq v hv
      · exact .inr (haft ins hi v hv)
    · intro ins hi P
      rcases List.mem_append.1 hi with hi | hi
      · exact h1.defs ins hi P
      · rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · cases hi
        · simp only [List.mem_singleton] at hi; subst hi
          intro h; rw [hr] at h; cases h

theorem em_spill_load (sp : IndexSet) (age : Nat) (c : memory_chunk) (a : X86.Op.addressing)
    (args : List Nat) (r : Nat) {P0 : Nat → Prop} (hdi : DefOK f (.load c a args r) P0) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.load c a args r) code rs rs')
      (spillInstruction sp age (.load c a args r)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  have hr : registerNode f r = true := hdi
  dsimp only
  refine em_bind (em_reloads sp args) fun args' d1 h1 => ?_
  refine em_bind (em_save sp r) fun p d2 h2 => ?_
  obtain ⟨rfl, hp⟩ := h2
  obtain ⟨r', aft⟩ := p
  simp only at hp
  obtain ⟨hreg', haft, hdaft⟩ := save_facts hp hr
  refine em_bind (em_emit _) fun _ d3 h3 => ?_; subst h3
  refine em_mono (em_forM_emit _) fun _ d4 h4 => ?_; subst d4
  intro rs rs'
  refine stepOK_spill' (i := .load c a args r) (pre := d1) (core := .load c a args' r') (post := aft)
    (by simp) (uses_of_rls h1 (fun v hv => hv) (fun v hv => .inl hv) haft) ?_
    (defs_reg (by simpa [instrDefs] using hr) _) (fun h => by cases h) (fun _ _ => hreg')
    (.inr fun _ => hreg') rs rs'
  intro ins hi P
  rcases List.mem_append.1 hi with hi | hi
  · exact h1.defs ins hi P
  · exact hdaft ins hi P

theorem em_spill_store (sp : IndexSet) (age : Nat) (c : memory_chunk) (a : X86.Op.addressing)
    (args : List Nat) (src : Nat) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.store c a args src) code rs rs')
      (spillInstruction sp age (.store c a args src)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  dsimp only
  refine em_bind (em_reloads sp args) fun args' d1 h1 => ?_
  refine em_bind (em_reload sp src) fun src' d2 h2 => ?_
  have h12 := h1.append h2.rls
  refine em_mono (em_emit _) fun _ d3 h3 => ?_; subst h3
  intro rs rs'
  refine stepOK_spill' (i := .store c a args src) (pre := d1 ++ d2) (core := .store c a args' src')
    (post := []) (by simp)
    (uses_of_rls h12 (fun v hv => by simp [instructionUses] at hv ⊢; grind)
      (fun v hv => .inl (by simp [instructionUses] at hv ⊢; grind)) (by simp))
    (fun ins hi => h12.defs ins (by simpa using hi)) (fun _ _ v _ h => by cases h)
    (fun h => by cases h) (fun _ _ => trivial) (.inl rfl) rs rs'

theorem em_spill_call (sp : IndexSet) (age : Nat) (sg : signature) (tgt : Sum Nat ident)
    (args res : List Nat) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.call sg tgt args res) code rs rs')
      (spillInstruction sp age (.call sg tgt args res)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  refine em_bind em_clear fun _ dc hc => ?_
  subst hc
  cases tgt with
  | inl v =>
      dsimp only
      refine em_bind (em_map _ (em_reload sp v)) fun tgt' d1 h1 => ?_
      obtain ⟨r, rfl, h1⟩ := h1
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_mono em_clear fun _ d3 h3 => ?_; subst h3
      intro rs rs'
      refine stepOK_spill' (i := .call sg (.inl v) args res) (pre := d1)
        (core := .call sg (.inl r) args res) (post := []) (by simp)
        (uses_of_rls h1.rls (fun w hw => by simp [instructionUses, targetUses] at hw ⊢; grind)
          (fun w hw => by simp [instructionUses, targetUses] at hw ⊢; grind) (by simp))
        (fun ins hi => h1.rls.defs ins (by simpa using hi)) (fun _ _ _ _ h => h)
        (fun h => by cases h) (fun _ _ => trivial) (.inl rfl) rs rs'
  | inr s =>
      dsimp only
      refine em_bind (em_pure (Q := fun (a : Sum Nat ident) (d : List XInstruction) =>
        a = .inr s ∧ d = []) ⟨rfl, rfl⟩) fun tgt' d1 h1 => ?_
      obtain ⟨rfl, rfl⟩ := h1
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      exact em_mono em_clear fun _ d3 h3 => by subst h3; exact stepOK_asis (by simp)

theorem em_spill_tailcall (sp : IndexSet) (age : Nat) (sg : signature) (tgt : Sum Nat ident)
    (args : List Nat) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.tailcall sg tgt args) code rs rs')
      (spillInstruction sp age (.tailcall sg tgt args)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  refine em_bind em_clear fun _ dc hc => ?_
  subst hc
  cases tgt with
  | inl v =>
      dsimp only
      refine em_bind (em_map _ (em_reload sp v)) fun tgt' d1 h1 => ?_
      obtain ⟨r, rfl, h1⟩ := h1
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      refine em_mono em_clear fun _ d3 h3 => ?_; subst h3
      intro rs rs'
      refine stepOK_spill' (i := .tailcall sg (.inl v) args) (pre := d1)
        (core := .tailcall sg (.inl r) args) (post := []) (by simp)
        (uses_of_rls h1.rls (fun w hw => by simp [instructionUses, targetUses] at hw ⊢; grind)
          (fun w hw => by simp [instructionUses, targetUses] at hw ⊢; grind) (by simp))
        (fun ins hi => h1.rls.defs ins (by simpa using hi)) (fun _ _ _ _ h => h)
        (fun _ => rfl) (fun _ _ => trivial) (.inl rfl) rs rs'
  | inr s =>
      dsimp only
      refine em_bind (em_pure (Q := fun (a : Sum Nat ident) (d : List XInstruction) =>
        a = .inr s ∧ d = []) ⟨rfl, rfl⟩) fun tgt' d1 h1 => ?_
      obtain ⟨rfl, rfl⟩ := h1
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      exact em_mono em_clear fun _ d3 h3 => by subst h3; exact stepOK_asis (by simp)

theorem em_spill_builtin (sp : IndexSet) (age : Nat) (e : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat) {P0 : Nat → Prop}
    (hdi : DefOK f (.builtin e args res) P0) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.builtin e args res) code rs rs')
      (spillInstruction sp age (.builtin e args res)) := by
  have hr : ∀ r ∈ params_of_builtin_res res, registerNode f r = true := hdi
  -- The generic builtin case, after reloading arguments and saving results.
  have core : ∀ (args' : List (builtin_arg Nat)) (d1 : List XInstruction) (res' : builtin_res Nat)
      (aft : List XInstruction),
      RLs f (params_of_builtin_args args) d1 (params_of_builtin_args args') →
      (∀ r ∈ params_of_builtin_res res', r ∈ params_of_builtin_res res ∨ f.variables.size ≤ r) →
      (∀ ins ∈ aft, ∃ t r, ins = .spill t r ∧ f.variables.size ≤ t ∧ r ∈ params_of_builtin_res res) →
      ∀ rs rs', StepOK f (.builtin e args res) (d1 ++ .builtin e args' res' :: aft) rs rs' := by
    intro args' d1 res' aft h1 hres haft rs rs'
    have hreg : ∀ P, DefOK f (.builtin e args' res') P := fun P r hr' => by
      rcases hres r hr' with h | h
      · exact hr r h
      · exact fresh_reg h
    refine stepOK_spill' (i := .builtin e args res) (core := .builtin e args' res') (pre := d1)
      (post := aft) rfl
      (uses_of_rls h1 (fun v hv => hv) (fun v hv => .inl hv) ?_) ?_
      (defs_reg (by simpa [instrDefs] using hr) _) (fun h => by cases h) (fun _ _ => hreg _)
      (.inr hreg) rs rs'
    · intro ins hi v hv
      obtain ⟨t, r, rfl, ht, _⟩ := haft ins hi
      simp only [instructionUses, List.mem_singleton] at hv; subst hv; exact fresh_out ht
    · intro ins hi P
      rcases List.mem_append.1 hi with hi | hi
      · exact h1.defs ins hi P
      · obtain ⟨t, r, rfl, _, hrr⟩ := haft ins hi
        intro h; rw [hr r hrr] at h; cases h
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  cases e
  case EF_annot | EF_debug =>
    dsimp only
    -- Debug arguments' equations are killed first; that emits nothing.
    try (refine em_bind (em_forM_kill _) fun _ d1 h1 => ?_; subst h1; simp only [List.nil_append])
    -- Emitted as is, or (when their results must be registers) with the results saved.
    first
      | exact em_mono (em_emit _) fun _ d h => by subst h; exact stepOK_asis (by simp)
      | refine em_bind (em_saveBuiltin sp res) fun p d2 h2 => ?_
        obtain ⟨rfl, hres, haft⟩ := h2
        refine em_bind (em_emit _) fun _ d3 h3 => ?_; subst h3
        refine em_mono (em_forM_emit _) fun _ d4 h4 => ?_; subst d4
        intro rs rs'
        exact stepOK_of_eq (by simp)
          (core args [] p.1 p.2 ⟨by simp, fun r hr => .inl hr⟩ hres haft rs rs')
  all_goals
    dsimp only
    -- Inline assembly first forgets the reload equations.
    try (refine em_bind em_clear fun _ dc hc => ?_; subst hc)
    refine em_bind (em_reloadBuiltins sp args) fun args' d1 h1 => ?_
    refine em_bind (em_saveBuiltin sp res) fun p d2 h2 => ?_
    obtain ⟨rfl, hres, haft⟩ := h2
    refine em_bind (em_emit _) fun _ d3 h3 => ?_; subst h3
    refine em_bind (em_forM_emit _) fun _ d4 h4 => ?_; subst d4
    have fin := core args' d1 p.1 p.2 h1 hres haft
    first
      | exact em_mono em_clear fun _ d h => by
          subst h; intro rs rs'; exact stepOK_of_eq (by simp) (fin rs rs')
      | exact em_pure fun rs rs' => stepOK_of_eq (by simp) (fin rs rs')

theorem em_spill_cond (sp : IndexSet) (age : Nat) (cnd : X86.Op.condition) (args : List Nat)
    (s1 s2 : Backend.RTL.node) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.cond cnd args s1 s2) code rs rs')
      (spillInstruction sp age (.cond cnd args s1 s2)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  dsimp only
  refine em_bind (em_reloads sp args) fun args' d1 h1 => ?_
  refine em_mono (em_emit _) fun _ d3 h3 => ?_; subst h3
  intro rs rs'
  exact stepOK_spill' (i := .cond cnd args s1 s2) (pre := d1) (core := .cond cnd args' s1 s2)
    (post := []) (by simp) (uses_of_rls h1 (fun v hv => hv) (fun v hv => .inl hv) (by simp))
    (fun ins hi => h1.defs ins (by simpa using hi)) (fun _ _ _ _ h => by cases h)
    (fun h => by cases h) (fun _ _ => trivial) (.inl rfl) rs rs'

theorem em_spill_jumptable (sp : IndexSet) (age : Nat) (x : Nat) (tbl : List Backend.RTL.node) :
    Em f (fun _ code => ∀ rs rs', StepOK f (.jumptable x tbl) code rs rs')
      (spillInstruction sp age (.jumptable x tbl)) := by
  unfold spillInstruction
  refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
  subst h0
  dsimp only
  refine em_bind (em_reload sp x) fun x' d1 h1 => ?_
  refine em_mono (em_emit _) fun _ d3 h3 => ?_; subst h3
  intro rs rs'
  exact stepOK_spill' (i := .jumptable x tbl) (pre := d1) (core := .jumptable x' tbl)
    (post := []) (by simp) (uses_of_rls h1.rls (fun v hv => hv) (fun v hv => .inl hv) (by simp))
    (fun ins hi => h1.rls.defs ins (by simpa using hi)) (fun _ _ _ _ h => by cases h)
    (fun h => by cases h) (fun _ _ => trivial) (.inl rfl) rs rs'

theorem em_spillInstruction (sp : IndexSet) (age : Nat) (i : XInstruction) {P0 : Nat → Prop}
    (hdi : DefOK f i P0) :
    Em f (fun _ c => ∀ rs rs', StepOK f i c rs rs') (spillInstruction sp age i) := by
  cases i with
  | move s d => exact em_spill_move sp age s d hdi
  | parmove srcs ds it ft => exact em_spill_parmove sp age srcs ds it ft hdi
  | op o args r => exact em_spill_op sp age o args r hdi
  | load c a args r => exact em_spill_load sp age c a args r hdi
  | store c a args src => exact em_spill_store sp age c a args src
  | call sg tgt args res => exact em_spill_call sp age sg tgt args res
  | tailcall sg tgt args => exact em_spill_tailcall sp age sg tgt args
  | builtin e args res => exact em_spill_builtin sp age e args res hdi
  | cond cnd args s1 s2 => exact em_spill_cond sp age cnd args s1 s2
  | jumptable x tbl => exact em_spill_jumptable sp age x tbl
  | reload | spill =>
      unfold spillInstruction
      exact em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ _ _ => em_throw _
  | ret args =>
      unfold spillInstruction
      refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
      subst h0
      refine em_bind (em_emit _) fun _ d2 h2 => ?_; subst h2
      exact em_mono em_clear fun _ d3 h3 => by subst h3; exact stepOK_asis (by simp)
  | branch s =>
      unfold spillInstruction
      refine em_bind (em_modify _ (trim_SI age) fun _ => rfl) fun _ d0 h0 => ?_
      subst h0
      exact em_mono (em_emit _) fun _ d2 h2 => by subst h2; exact stepOK_asis (by simp)

theorem em_spillStep (sp : IndexSet) (age : Nat) (b : Bool) (i : XInstruction) {P0 : Nat → Prop}
    (hdi : DefOK f i P0) :
    Em f (fun _ c => ∀ rs rs', StepOK f i c rs rs') (spillStep sp age b i) := by
  intro L s hs hL a s' hr
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run hr
  have hs0 : SI f (SpillStep.clearIf b s) := by
    cases b
    · exact hs
    · exact ⟨hs.1, by simp⟩
  obtain ⟨hs1, d, hd, hq⟩ := em_spillInstruction sp age i hdi L _ hs0 (by simpa using hL) () s1 h1
  refine ⟨?_, d, by simpa using hd, hq⟩
  cases b
  · exact hs1
  · exact ⟨hs1.1, by simp⟩

theorem em_block (sp : IndexSet) (age : Nat) (b : Bool) : ∀ is : List XInstruction, GoodAll f is →
    Em f (fun _ d => Rel f is d) (is.forM (spillStep sp age b))
  | [], _ => em_pure .nil
  | i :: is, h => by
      show Em f _ (spillStep sp age b i >>= fun _ => is.forM (spillStep sp age b))
      refine em_bind (em_spillStep sp age b i h.1) fun _ c hc => ?_
      exact em_mono (em_block sp age b is h.2) fun _ d hd => .cons hd (hc _ _)

theorem spillTraversal_slot (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (hsrc : ∀ b ∈ original.blocks.toList, SlotList original b.instructions)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r : Array XBlock × SpillState × IndexSet)
    (hb : ∀ b ∈ blocks.toList, SlotList original b.instructions)
    (hs : original.variables.size ≤ state.variables.size)
    (hp : ∀ e ∈ pending, ∀ q ∈ e.2, outB original q.temporary = false)
    (h : spillTraversal original spilled maxAge pending visited blocks state = .ok r) :
    ∀ b ∈ r.1.toList, SlotList original b.instructions := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  · cases h; exact hb
  · rename_i ih; exact ih r hb hs (fun e he => hp e (by simp [he])) h
  · cases h
  case case4 visited blocks st0 index eqs pend hv block hblock st ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hrun
      obtain ⟨_, st'⟩ := p
      dsimp only at h
      have hmem : block ∈ original.blocks.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
      have hsl := hsrc block hmem
      have hst : SI original st := ⟨hs, hp (index, eqs) (by simp)⟩
      obtain ⟨hsi', d, hcode, hrel⟩ :=
        em_block spilled maxAge _ block.instructions hsl.2 [] st hst (by simp [st]) _ _ hrun
      have ih' := ih st' r
      rw [LivenessSound.filterMap_attach_eq block.successors (fun successor =>
          match original.blocks[successor]? with
          | some next => if (next.predecessors.length == 1) = true then some (successor, st'.equations) else none
          | none => none) _ (fun x => by
            rcases x with ⟨x, _⟩; simp only [dite_eq_ite]; cases original.blocks[x]? <;> rfl)] at ih'
      refine ih' (fun b hb' => ?_) hsi'.1 (fun e he q hq => ?_) h
      · rcases mem_set!_toList _ _ _ _ hb' with hb' | rfl
        · exact hb b hb'
        · rw [hcode, List.nil_append]; exact slotList_rel hrel hsl
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨successor, _, hsucc⟩ := List.mem_filterMap.1 he
          split at hsucc
          · split at hsucc
            · cases hsucc; exact hsi'.2 q hq
            · cases hsucc
          · cases hsucc
        · exact hp e (by simp [he]) q hq

/-- Every block of a spill round's result meets `SlotList` with respect to the original function's
fixed locations, given that the original's blocks do. -/
theorem insertSpills_slot {original g : XFunction} {spilled : IndexSet} {round n : Nat}
    (hsrc : ∀ b ∈ original.blocks.toList, SlotList original b.instructions)
    (h : insertSpills original spilled round = .ok (g, n)) :
    ∀ b ∈ g.blocks.toList, SlotList g b.instructions := by
  have hext := insertSpills_ext h
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨blocks, state, _⟩ := r
    cases h
    intro b hb
    refine slotList_congr (fun x => (ext_fixedAt hext x).symm) _ ?_
    refine spillTraversal_slot original spilled _ hsrc _ {} original.blocks
      { variables := original.variables } _ hsrc (Nat.le_refl _) (fun e he q hq => ?_) hr b hb
    simp only [List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    cases hq

end SpillInstr

end CompCert4Lean.Allocator.Complete.SlotShape
