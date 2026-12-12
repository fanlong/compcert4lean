import CompCert4Lean.Allocator.EmissionLocations
import CompCert4Lean.Allocator.AsmgenReady
import CompCert4Lean.Allocator.BuiltinFacts

/-!
# Emitted LTL is ready for Asmgen (step 1 of `allocate_asmgenReady`)

`emitLTL_asmgenReady`: if every XTL instruction of a function meets `XL` under a colouring, the
LTL code `emitLTL` emits is `AsmgenReady`. `XL` is stated on the colours of the instruction's
variables:

* moves (`move`, `reload`, `spill`, the pairs of a `parmove`) join good locations of the same
  class (`MoveOK`), and never write an incoming slot;
* operations, loads, stores, conditions, jump tables and calls read and write registers of the
  classes and fixed registers Asmgen expects (`OpX`, `addrReady`, `loadClass`, ...).

A location is good (`GoodLoc`) if it is not `FP0` and, if it is a slot, its type is not `Tany32`
and the slot is valid for `Lineartyping`. A location's class is `locationClass`: the machine
class of a register, the register class of a slot's type.
-/

namespace CompCert4Lean.Allocator.AsmgenEmission

open CompCert4Lean.Allocator CompCert4Lean.Allocator.AsmgenReady
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps

variable (cfg : CompCert4Lean.Config.CompilerConfig) (sig : signature)

/-! ## Locations -/

/-- A location the emitted code may name. -/
def GoodLoc : loc → Prop
  | .R m => m ≠ .FP0
  | .S sl o ty => ty ≠ .Tany32 ∧
      CompCert4Lean.Backend.Lineartyping.slot_valid cfg (sigShell sig) sl o ty = true

/-- A `Tany64` stack slot, which holds a value of either class. -/
def Any64 : loc → Prop
  | .S _ _ .Tany64 => True
  | _ => False

theorem any64_S {sl : slot} {o} {ty : typ} : Any64 (.S sl o ty) ↔ ty = .Tany64 := by
  cases ty <;> simp [Any64]

theorem not_any64_R {m : mreg} : ¬ Any64 (.R m) := fun h => by simp [Any64] at h

/-- The classes of `a` and `b` agree, or one of them is a `Tany64` slot. -/
def Compat (a b : loc) : Prop := locationClass a = locationClass b ∨ Any64 a ∨ Any64 b

/-- A move from `a` to `b` the emitted code may perform. -/
def MoveOK (a b : loc) : Prop :=
  GoodLoc cfg sig a ∧ GoodLoc cfg sig b ∧ Compat a b ∧ ∀ o ty, b ≠ .S .Incoming o ty

theorem isAny64Slot_iff (l : loc) : isAny64Slot l = true ↔ Any64 l := by
  cases l with
  | R m => simp [isAny64Slot, Any64]
  | S sl o ty => cases ty <;> simp [isAny64Slot, Any64]

/-- Moves from one `Tany64` slot agree on the class of their other destinations, so the
cycle temporary (`cycleTemp`, picked by the first such destination) suits all of them. -/
def Shared (moves : List (loc × loc)) : Prop :=
  ∀ p ∈ moves, ∀ q ∈ moves, p.1 = q.1 → Any64 p.1 → ¬ Any64 p.2 → ¬ Any64 q.2 →
    locationClass p.2 = locationClass q.2

theorem shared_sub {moves moves' : List (loc × loc)} (h : Shared moves)
    (hs : ∀ m ∈ moves', m ∈ moves) : Shared moves' :=
  fun p hp q hq e => h p (hs p hp) q (hs q hq) e

/-- Moves with no `Tany64` source slot are `Shared`. -/
theorem shared_of_src {moves : List (loc × loc)} (hs : ∀ p ∈ moves, ¬ Any64 p.1) : Shared moves :=
  fun p hp _ _ _ ha => absurd ha (hs p hp)

/-- Class-preserving moves are `Shared`. -/
theorem shared_of_class {moves : List (loc × loc)}
    (hc : ∀ p ∈ moves, locationClass p.1 = locationClass p.2) : Shared moves :=
  fun p hp q hq e _ _ _ => (hc p hp).symm.trans (e ▸ hc q hq)

theorem regClass_of {m : mreg} (h : m ≠ .FP0) : regClass m = some (machineClass m) := by
  cases m <;> first | rfl | exact absurd rfl h

theorem machineClass_cases (m : mreg) : machineClass m = 0 ∨ machineClass m = 1 := by
  cases m <;> simp [machineClass]

theorem stackReady_of {ty : typ} {m : mreg} (hm : m ≠ .FP0) (ht : ty ≠ .Tany32)
    (hc : machineClass m = registerClass ty ∨ ty = .Tany64) : stackReady ty m = true := by
  cases m <;> cases ty <;> simp_all [stackReady, machineClass, registerClass,
    CompCert4Lean.X86.Asm.preg_of]

theorem compat_rr {a b : mreg} (h : Compat (.R a) (.R b)) : machineClass a = machineClass b := by
  rcases h with h | h | h
  · exact h
  · exact absurd h not_any64_R
  · exact absurd h not_any64_R

theorem compat_rs {a : mreg} {sl o ty} (h : Compat (.R a) (.S sl o ty)) :
    machineClass a = registerClass ty ∨ ty = .Tany64 := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact absurd h not_any64_R
  · exact Or.inr (any64_S.mp h)

theorem compat_sr {a : mreg} {sl o ty} (h : Compat (.S sl o ty) (.R a)) :
    registerClass ty = machineClass a ∨ ty = .Tany64 := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (any64_S.mp h)
  · exact absurd h not_any64_R


theorem slot_writable_of {sl : slot} (h : sl ≠ .Incoming) :
    CompCert4Lean.Backend.Lineartyping.slot_writable sl = true := by
  cases sl
  · rfl
  · exact absurd rfl h
  · rfl

/-- What every emitted instruction satisfies. -/
abbrev Ready (i : LTL.instruction) : Prop := ltlInstrReady cfg sig i = true

theorem move_rr {a b : mreg} (ha : a ≠ .FP0) (hb : b ≠ .FP0) (hc : machineClass a = machineClass b) :
    Ready cfg sig (.Lop .Omove [a] b) := by
  simp only [Ready, ltlInstrReady, ltlToLinear, linearInstrReady, opReady, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [regClass_of ha, regClass_of hb, hc]; simp
  · rw [regClass_of ha]; rfl
  · simp [CompCert4Lean.Backend.Lineartyping.wt_instr, is_move_operation,
      BuiltinFacts.subtype_mreg]


theorem move_rs {a : mreg} {sl o ty} (h : MoveOK cfg sig (.R a) (.S sl o ty)) :
    Ready cfg sig (.Lsetstack a sl o ty) := by
  obtain ⟨ha, ⟨ht, hv⟩, hc, hw⟩ := h
  simp only [Ready, ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true]
  refine ⟨stackReady_of ha ht (compat_rs hc), ?_⟩
  simp only [CompCert4Lean.Backend.Lineartyping.wt_instr, hv, Bool.true_and]
  exact slot_writable_of (fun e => by subst e; exact hw o ty rfl)

theorem move_sr {a : mreg} {sl o ty} (ht : ty ≠ .Tany32)
    (hv : CompCert4Lean.Backend.Lineartyping.slot_valid cfg (sigShell sig) sl o ty = true)
    (ha : a ≠ .FP0) (hc : registerClass ty = machineClass a ∨ ty = .Tany64) :
    Ready cfg sig (.Lgetstack sl o ty a) := by
  simp only [Ready, ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true]
  refine ⟨stackReady_of ha ht (hc.imp_left Eq.symm), ?_⟩
  simp [CompCert4Lean.Backend.Lineartyping.wt_instr, hv, BuiltinFacts.subtype_mreg]


theorem locEqual_eq {a b : loc} (h : locEqual a b = true) : a = b := by
  unfold locEqual at h; split at h
  · assumption
  · cases h

theorem emitMove_ready {a b : loc} {c : List LTL.instruction} (h : MoveOK cfg sig a b)
    (he : emitMove a b = .ok c) : ∀ i ∈ c, Ready cfg sig i := by
  unfold emitMove at he
  split at he
  · cases he; intro i hi; cases hi
  · split at he <;> cases he <;> intro i hi <;> simp only [List.mem_singleton] at hi <;> subst hi
    · exact move_rr cfg sig h.1 h.2.1 (compat_rr h.2.2.1)
    · exact move_rs cfg sig h
    · exact move_sr cfg sig h.1.1 h.1.2 h.2.1 (compat_sr h.2.2.1)

/-- The parallel-move temporaries. -/
structure Temps (t1 t2 : mreg) : Prop where
  ne1 : t1 ≠ .FP0
  ne2 : t2 ≠ .FP0
  c1 : machineClass t1 = 0
  c2 : machineClass t2 = 1

theorem temp_class {t1 t2 : mreg} (ht : Temps t1 t2) (a : loc) :
    machineClass (if locationClass a == 0 then t1 else t2) = locationClass a := by
  have : locationClass a = 0 ∨ locationClass a = 1 := by
    cases a with
    | R m => exact machineClass_cases m
    | S _ _ ty => cases ty <;> simp [locationClass, registerClass]
  rcases this with h | h <;> simp [h, ht.c1, ht.c2]

theorem temp_ne {t1 t2 : mreg} (ht : Temps t1 t2) (p : Prop) [Decidable p] :
    (if p then t1 else t2) ≠ .FP0 := by
  split
  · exact ht.ne1
  · exact ht.ne2

theorem copyTemp_ne {t1 t2 : mreg} (ht : Temps t1 t2) (a b : loc) : copyTemp a b t1 t2 ≠ .FP0 := by
  unfold copyTemp
  dsimp only
  split <;> exact temp_ne ht _

theorem copyTemp_ok {t1 t2 : mreg} (ht : Temps t1 t2) {sa sb : slot} {oa ob} {ta tb : typ}
    (hc : Compat (.S sa oa ta) (.S sb ob tb)) :
    (registerClass ta = machineClass (copyTemp (.S sa oa ta) (.S sb ob tb) t1 t2) ∨
        ta = .Tany64) ∧
      (machineClass (copyTemp (.S sa oa ta) (.S sb ob tb) t1 t2) = registerClass tb ∨
        tb = .Tany64) := by
  have h1 := ht.c1
  have h2 := ht.c2
  cases ta <;> cases tb <;> simp_all [copyTemp, Compat, Any64, locationClass, registerClass]

theorem emitParallelCopy_ready {a b : loc} {t1 t2 : mreg} {c : List LTL.instruction}
    (h : MoveOK cfg sig a b) (ht : Temps t1 t2)
    (he : emitParallelCopy a b t1 t2 = .ok c) : ∀ i ∈ c, Ready cfg sig i := by
  unfold emitParallelCopy at he
  split at he
  · cases he; intro i hi; cases hi
  · split at he
    · rename_i sa oa ta sb ob tb _
      cases he
      obtain ⟨⟨hta, hva⟩, ⟨htb, hvb⟩, hc, hw⟩ := h
      obtain ⟨hca, hcb⟩ := copyTemp_ok ht hc
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact move_sr cfg sig hta hva (copyTemp_ne ht _ _) hca
      · refine move_rs cfg sig ⟨copyTemp_ne ht _ _, ⟨htb, hvb⟩, ?_, hw⟩
        rcases hcb with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (any64_S.mpr e))
    · exact emitMove_ready cfg sig h he

theorem blocks_sub {moves moves' : List (loc × loc)} {a : loc} (hs : ∀ m ∈ moves', m ∈ moves)
    (h : blocksMoves moves' a = true) : blocksMoves moves a = true := by
  unfold blocksMoves at *
  obtain ⟨m, hm, hb⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨m, hs m hm, hb⟩

theorem blocks_replace (src rep a : loc) (moves : List (loc × loc)) :
    blocksMoves (replaceMoveSources src rep moves) a = blocksMoves moves a := by
  induction moves with
  | nil => rfl
  | cons m ms ih =>
      obtain ⟨o, d⟩ := m
      simp only [replaceMoveSources, blocksMoves, List.map_cons, List.any_cons] at ih ⊢
      rw [ih]

theorem temp_not_blocking {t1 t2 t : mreg} {moves : List (loc × loc)} (hs : MovesSafe t1 t2 moves)
    (ht : t = t1 ∨ t = t2) : blocksMoves moves (.R t) = false := by
  unfold blocksMoves
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨⟨o, d⟩, hm, hb⟩ := List.any_eq_true.mp hany
  obtain ⟨h1, h2⟩ := hs _ hm
  rcases ht with rfl | rfl <;> simp_all

/-- Every pending move is a `MoveOK`, and the moves of a blocking source are `Shared`. -/
def MovesOK (moves : List (loc × loc)) : Prop :=
  (∀ m ∈ moves, MoveOK cfg sig m.1 m.2) ∧
    ∀ p ∈ moves, ∀ q ∈ moves, p.1 = q.1 → blocksMoves moves p.1 = true → Any64 p.1 →
      ¬ Any64 p.2 → ¬ Any64 q.2 → locationClass p.2 = locationClass q.2

theorem movesOK_sub {moves moves' : List (loc × loc)} (hm : MovesOK cfg sig moves)
    (hs : ∀ m ∈ moves', m ∈ moves) : MovesOK cfg sig moves' :=
  ⟨fun m h => hm.1 m (hs m h), fun p hp q hq e hb => hm.2 p (hs p hp) q (hs q hq) e (blocks_sub hs hb)⟩

theorem mem_replace_ne {src rep a b : loc} {moves : List (loc × loc)}
    (h : (a, b) ∈ replaceMoveSources src rep moves) (ha : a ≠ rep) : (a, b) ∈ moves := by
  simp only [replaceMoveSources, List.mem_map] at h
  obtain ⟨⟨o, d⟩, ho, e⟩ := h
  simp only at e
  split at e
  · cases e; exact absurd rfl ha
  · cases e; exact ho

theorem mem_replace_keep {src rep a b : loc} {moves : List (loc × loc)}
    (h : (a, b) ∈ moves) (ha : a ≠ src) : (a, b) ∈ replaceMoveSources src rep moves := by
  simp only [replaceMoveSources, List.mem_map]
  refine ⟨(a, b), h, ?_⟩
  simp only
  split
  · rename_i he; exact absurd (locEqual_eq he) ha
  · rfl

theorem movesOK_replace {src rep : loc} {moves : List (loc × loc)} (hm : MovesOK cfg sig moves)
    (hg : GoodLoc cfg sig rep) (hnb : blocksMoves moves rep = false)
    (hc : ∀ d, (src, d) ∈ moves → Compat rep d) :
    MovesOK cfg sig (replaceMoveSources src rep moves) := by
  refine ⟨fun m hmem => ?_, fun p hp q hq e hb => ?_⟩
  · have hmem' := hmem
    simp only [replaceMoveSources, List.mem_map] at hmem'
    obtain ⟨⟨o, d⟩, ho, rfl⟩ := hmem'
    have := hm.1 _ ho
    simp only
    split
    · rename_i he
      have := locEqual_eq he
      subst this
      exact ⟨hg, this.2.1, hc d ho, this.2.2.2⟩
    · exact this
  · rw [blocks_replace] at hb
    have hne : p.1 ≠ rep := fun e' => by rw [e', hnb] at hb; cases hb
    have hp' := mem_replace_ne (a := p.1) (b := p.2) hp hne
    have hq' := mem_replace_ne (a := q.1) (b := q.2) hq (e ▸ hne)
    exact hm.2 _ hp' _ hq' e hb

section
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

theorem typealign_tint : intOfZ (typealign .Tint) = 1 := by decide

theorem modulo_one (o : Z) : ZArith.BinInt.Z.modulo o (typealign .Tint) = ZArith.BinInt.Z.Z0 := by
  have h := ZArith.BinInt.Z.modulo_range o (typealign .Tint) (by
    change (intOfZ ZArith.BinInt.Z.Z0 : Int) < intOfZ _; rw [typealign_tint]; decide)
  apply intOfZ_injective
  have h1 := h.1; have h2 := h.2
  change intOfZ ZArith.BinInt.Z.Z0 ≤ intOfZ _ at h1
  change intOfZ _ < intOfZ _ at h2
  rw [typealign_tint] at h2
  have h0 : intOfZ ZArith.BinInt.Z.Z0 = 0 := by decide
  rw [h0] at h1 ⊢
  omega

/-- Unfold the private helpers of `slot_valid`. -/
local macro "unfold_private" : tactic => `(tactic| run_tac
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let target ← goal.getType
      let target' ← Lean.Meta.transform target (pre := fun e => do
        match e.getAppFn.constName? with
        | some name =>
            if Lean.Name.isPrefixOf `_private name then
              let e' ← Lean.Meta.withTransparency .all <| Lean.Meta.whnf e
              return Lean.TransformStep.done e'
            else
              return Lean.TransformStep.continue
        | none => return Lean.TransformStep.continue)
      let goal ← Lean.Meta.withTransparency .all <| goal.change target'
      return [goal])

theorem slot_valid_local (f : CompCert4Lean.Backend.Linear.function) (o : Z) (ty : typ)
    (h0 : ZArith.BinInt.Z.le ZArith.BinInt.Z.Z0 o) (ha : typealign ty = typealign .Tint) :
    CompCert4Lean.Backend.Lineartyping.slot_valid cfg f .Local o ty = true := by
  unfold CompCert4Lean.Backend.Lineartyping.slot_valid
  rw [ha]
  unfold_private
  simp only [Bool.and_eq_true]
  constructor
  · generalize hle : CompCert4Lean.Lib.Coqlib.zle ZArith.BinInt.Z.Z0 o = d
    cases d with
    | left hp => rfl
    | right hp =>
        change intOfZ _ ≤ intOfZ o at h0
        change intOfZ o < intOfZ _ at hp
        omega
  · generalize hz : CompCert4Lean.Lib.Coqlib.zeq
        (ZArith.BinInt.Z.modulo o (typealign .Tint)) ZArith.BinInt.Z.Z0 = d
    cases d with
    | left hp => rfl
    | right hp => exact False.elim (hp (modulo_one o))

end

theorem saved_good (n : Nat) :
    GoodLoc cfg sig (.S .Local (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat n)
      typ.Tany64) := by
  refine ⟨by simp, slot_valid_local cfg _ _ _ ?_ rfl⟩
  change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ _ ≤
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt _)
  rw [CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]
  have : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.Z0 = 0 := by decide
  rw [this]
  exact Int.natCast_nonneg n

theorem class_cases (a : loc) : locationClass a = 0 ∨ locationClass a = 1 := by
  cases a with
  | R m => exact machineClass_cases m
  | S _ _ ty => cases ty <;> simp [locationClass, registerClass]

theorem ite_cases {t1 t2 : mreg} (p : Prop) [Decidable p] :
    (if p then t1 else t2) = t1 ∨ (if p then t1 else t2) = t2 := by
  by_cases h : p
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

theorem copyTemp_cases' (a b : loc) (t1 t2 : mreg) :
    copyTemp a b t1 t2 = t1 ∨ copyTemp a b t1 t2 = t2 := by
  unfold copyTemp; exact ite_cases _

theorem temp_class' {t1 t2 : mreg} (ht : Temps t1 t2) (c : Nat) (hc : c = 0 ∨ c = 1) :
    machineClass (if c == 0 then t1 else t2) = c := by
  rcases hc with rfl | rfl <;> simp [ht.c1, ht.c2]

theorem cycleTemp_ne {t1 t2 : mreg} (ht : Temps t1 t2) (a : loc) (moves : List (loc × loc)) :
    cycleTemp a moves t1 t2 ≠ .FP0 := by
  rcases cycleTemp_cases a moves t1 t2 with h | h <;> rw [h]
  · exact ht.ne1
  · exact ht.ne2

theorem cycle_src {t1 t2 : mreg} (ht : Temps t1 t2) (a : loc) (moves : List (loc × loc)) :
    Compat a (.R (cycleTemp a moves t1 t2)) := by
  unfold cycleTemp
  by_cases ha : isAny64Slot a = true
  · exact Or.inr (Or.inl ((isAny64Slot_iff a).mp ha))
  · rw [if_neg ha]
    exact Or.inl (temp_class' ht _ (class_cases a)).symm

/-- The cycle temporary suits every move of a blocking source. -/
theorem cycle_compat {t1 t2 : mreg} (ht : Temps t1 t2) {moves : List (loc × loc)} {a d : loc}
    (hm : MovesOK cfg sig moves) (hmem : (a, d) ∈ moves) (hblk : blocksMoves moves a = true) :
    Compat (.R (cycleTemp a moves t1 t2)) d := by
  by_cases hd : Any64 d
  · exact Or.inr (Or.inr hd)
  unfold cycleTemp
  by_cases ha : isAny64Slot a = true
  · rw [if_pos ha]
    split
    · rename_i s0 d0 hf
      have hm0 := List.mem_of_find?_eq_some hf
      have hc0 := List.find?_some hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc0
      have hs0 := locEqual_eq hc0.1
      subst hs0
      have hd0 : ¬ Any64 d0 := fun h => by rw [← isAny64Slot_iff] at h; rw [h] at hc0; cases hc0.2
      refine Or.inl ((temp_class' ht _ (class_cases d0)).trans ?_)
      exact hm.2 _ hm0 _ hmem rfl hblk ((isAny64Slot_iff _).mp ha) hd0 hd
    · rename_i hf
      have := List.find?_eq_none.mp hf _ hmem
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at this
      have hd' : isAny64Slot d = false := by
        cases h : isAny64Slot d
        · rfl
        · exact absurd ((isAny64Slot_iff d).mp h) hd
      exact absurd hd' (this (XTLFixed.locEqual_refl a))
  · rw [if_neg ha]
    have hc := (hm.1 _ hmem).2.2.1
    refine Or.inl ((temp_class' ht _ (class_cases a)).trans ?_)
    rcases hc with hc | hc | hc
    · exact hc
    · exact absurd ((isAny64Slot_iff a).mpr hc) ha
    · exact absurd hc hd

theorem ne_of_blocks {moves : List (loc × loc)} {a b : loc} (ha : blocksMoves moves a = true)
    (hb : blocksMoves moves b = false) : a ≠ b := fun e => by rw [e, hb] at ha; cases ha

/-- The pending moves after breaking a cycle at a blocking source. -/
theorem movesOK_cycle {t1 t2 : mreg} (ht : Temps t1 t2) {moves : List (loc × loc)} {source : loc}
    (hm : MovesOK cfg sig moves) (hs : MovesSafe t1 t2 moves)
    (hblk : blocksMoves moves source = true) (fresh : Nat)
    (hf : ∀ m ∈ moves, destinationEnd m.2 ≤ fresh) :
    MovesOK cfg sig (replaceMoveSources source (.R (cycleTemp source moves t1 t2))
      (replaceMoveSources (.R (cycleTemp source moves t1 t2))
        (.S .Local (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat fresh) .Tany64)
        moves)) := by
  have hnt := temp_not_blocking (moves := moves) hs (cycleTemp_cases source moves t1 t2)
  have hnf := fresh_not_blocking moves fresh .Tany64 hf
  have hS := movesOK_replace cfg sig (src := .R (cycleTemp source moves t1 t2)) hm
    (saved_good cfg sig fresh) hnf (fun _ _ => Or.inr (Or.inl trivial))
  exact movesOK_replace cfg sig hS (cycleTemp_ne ht _ _)
    (by rw [blocks_replace]; exact hnt)
    (fun d hd => cycle_compat cfg sig ht hm (mem_replace_ne hd (ne_of_blocks hblk hnf)) hblk)

theorem parallelMoves_ready {t1 t2 : mreg} (ht : Temps t1 t2) (moves : List (loc × loc)) (n : Nat)
    (code : List LTL.instruction) (hs : MovesSafe t1 t2 moves) (r : List LTL.instruction × Nat)
    (hm : MovesOK cfg sig moves) (hc : ∀ i ∈ code, Ready cfg sig i) :
    parallelMoves t1 t2 moves n code hs = .ok r → ∀ i ∈ r.1, Ready cfg sig i := by
  fun_induction parallelMoves t1 t2 moves n code hs generalizing r
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (cases h; exact hc)
    | skip
  case case4 =>
    rename_i ih
    refine ih r ?_ ?_ h
    · exact movesOK_replace cfg sig (movesOK_sub cfg sig hm fun _ h => List.mem_of_mem_eraseIdx h)
        (saved_good cfg sig _) (fresh_not_blocking _ _ _ (freshSlot_ge _ _).2)
        (fun _ _ => Or.inr (Or.inl trivial))
    · intro i hi
      simp only [List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · exact hc i hi
      · refine emitMove_ready cfg sig (a := .R (copyTemp _ _ t1 t2)) ⟨copyTemp_ne ht _ _, saved_good cfg sig _,
          Or.inr (Or.inr trivial), fun _ _ e => by cases e⟩ (by assumption) i hi
      · exact emitParallelCopy_ready cfg sig (hm.1 _ (List.getElem_mem _)) ht (by assumption) i hi
  case case6 =>
    rename_i ih
    refine ih r (movesOK_sub cfg sig hm fun _ h => List.mem_of_mem_eraseIdx h) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · exact hc i hi
    · exact emitParallelCopy_ready cfg sig (hm.1 _ (List.getElem_mem _)) ht (by assumption) i hi
  case case9 =>
    rename_i ih
    have hpick := ‹List.find? _ _ = some _›
    have hmem := List.mem_of_find?_eq_some hpick
    have hmv := hm.1 _ hmem
    have hblk := List.find?_some hpick
    simp only at hblk
    refine ih r (movesOK_cycle cfg sig ht hm ‹_› hblk _ (freshSlot_ge _ _).2) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hc i hi
    · exact emitMove_ready cfg sig (a := .R (cycleTemp _ _ t1 t2)) ⟨cycleTemp_ne ht _ _, saved_good cfg sig _,
        Or.inr (Or.inr trivial), fun _ _ e => by cases e⟩ (by assumption) i hi
    · exact emitMove_ready cfg sig (b := .R (cycleTemp _ _ t1 t2)) ⟨hmv.1, cycleTemp_ne ht _ _, cycle_src ht _ _,
        fun _ _ e => by cases e⟩ (by assumption) i hi
  case case11 =>
    rename_i ih
    have hpick := ‹List.find? _ _ = some _›
    have hmem := List.mem_of_find?_eq_some hpick
    have hmv := hm.1 _ hmem
    have hblk := List.find?_some hpick
    simp only at hblk
    refine ih r (movesOK_replace cfg sig hm (cycleTemp_ne ht _ _)
      (temp_not_blocking ‹_› (cycleTemp_cases _ _ _ _))
      (fun d hd => cycle_compat cfg sig ht hm hd hblk)) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · exact hc i hi
    · exact emitMove_ready cfg sig (b := .R (cycleTemp _ _ t1 t2)) ⟨hmv.1, cycleTemp_ne ht _ _, cycle_src ht _ _,
        fun _ _ e => by cases e⟩ (by assumption) i hi

theorem resolveParallelMoves_ready {ss ds : List loc} {t1 t2 : mreg} {n : Nat} {r}
    (hp : ∀ p ∈ ss.zip ds, MoveOK cfg sig p.1 p.2) (hsh : Shared (ss.zip ds))
    (h1 : t1 ≠ .FP0) (h2 : t2 ≠ .FP0)
    (h : resolveParallelMoves ss ds t1 t2 n = .ok r) : ∀ i ∈ r.1, Ready cfg sig i := by
  unfold resolveParallelMoves at h
  by_cases hl : (ss.length == ds.length) = true
  · by_cases hc : (machineClass t1 == 0 && machineClass t2 == 1) = true
    · by_cases hd : ((ss ++ ds).all fun location =>
          locDisjoint location (.R t1) && locDisjoint location (.R t2)) = true
      · simp only [hl, hc, hd, bind, Except.bind,
          dite_true] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact parallelMoves_ready cfg sig ⟨h1, h2, hc.1, hc.2⟩ _ _ _ _ _
          ⟨fun m hm => hp m (List.mem_filter.mp hm).1,
            fun p hp' q hq e _ => hsh p (List.mem_filter.mp hp').1 q (List.mem_filter.mp hq).1 e⟩
          (fun _ h => by cases h) h
      · simp [hl, hc, hd, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
    · simp [hl, hc, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hl, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h

/-! ## Instructions -/

/-- The operation a (possibly two-address) XTL `op` emits is ready. -/
def OpX (op : operation) (ras : List mreg) (rd : mreg) : Prop :=
  if twoAddress op then
    ∃ s rest, ras = s :: rest ∧ s ≠ .FP0 ∧ rd ≠ .FP0 ∧ machineClass s = machineClass rd ∧
      opReady op (rd :: rest) rd = true
  else opReady op ras rd = true

/-- What `emitInstruction` needs of the colours of an XTL instruction. -/
def XL (col : Coloring) : XInstruction → Prop
  | .move s d | .reload s d | .spill s d => ∀ a b, allocatedLocation col s = .ok a →
      allocatedLocation col d = .ok b → MoveOK cfg sig a b
  | .parmove ss ds t1 t2 => ∀ ls ld r1 r2, ss.mapM (allocatedLocation col) = .ok ls →
      ds.mapM (allocatedLocation col) = .ok ld → allocatedRegister col t1 = .ok r1 →
      allocatedRegister col t2 = .ok r2 →
      (∀ p ∈ ls.zip ld, MoveOK cfg sig p.1 p.2) ∧ Shared (ls.zip ld) ∧ r1 ≠ .FP0 ∧ r2 ≠ .FP0
  | .op op as d => ∀ ras rd, as.mapM (allocatedRegister col) = .ok ras →
      allocatedRegister col d = .ok rd → OpX op ras rd
  | .load ch a as d => ∀ ras rd, as.mapM (allocatedRegister col) = .ok ras →
      allocatedRegister col d = .ok rd → Ready cfg sig (.Lload ch a ras rd)
  | .store ch a as d => ∀ ras rd, as.mapM (allocatedRegister col) = .ok ras →
      allocatedRegister col d = .ok rd → Ready cfg sig (.Lstore ch a ras rd)
  | .call sg t _ _ => ∀ t', allocatedTarget col t = .ok t' → Ready cfg sig (.Lcall sg t')
  | .tailcall sg t _ => ∀ t', allocatedTarget col t = .ok t' → Ready cfg sig (.Ltailcall sg t')
  | .builtin ef as r => ∀ as' r', as.mapM (allocatedBuiltinArg col) = .ok as' →
      allocatedBuiltinResult col r = .ok r' → Ready cfg sig (.Lbuiltin ef as' r')
  | .cond c as _ _ => ∀ ras, as.mapM (allocatedRegister col) = .ok ras → condReady c ras = true
  | .jumptable a _ => ∀ r, allocatedRegister col a = .ok r → isInt r = true
  | .branch _ | .ret _ => True

theorem op_ready {op : operation} {ras : List mreg} {rd : mreg} (h : opReady op ras rd = true) :
    Ready cfg sig (.Lop op ras rd) := by
  simp only [Ready, ltlInstrReady, ltlToLinear, linearInstrReady, h, Bool.true_and]
  simp only [CompCert4Lean.Backend.Lineartyping.wt_instr]
  split <;> exact BuiltinFacts.subtype_mreg _ _

theorem emitInstruction_ready (col : Coloring) (x : XInstruction) (n : Nat) {code n'}
    (hx : XL cfg sig col x) (h : emitInstruction col x n = .ok (code, n')) :
    ∀ i ∈ code, Ready cfg sig i := by
  cases x with
  | parmove ss ds t1 t2 =>
      simp only [emitInstruction, bind, Except.bind] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i hss _ _ hds _ _ ht1 _ _ ht2
      obtain ⟨hp, hsh, h1, h2⟩ := hx _ _ _ _ hss hds ht1 ht2
      exact resolveParallelMoves_ready cfg sig hp hsh h1 h2 h
  | move s d | reload s d | spill s d =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i a ha _ b hb _ c hc
      cases h
      exact emitMove_ready cfg sig (hx a b ha hb) hc
  | op op as d =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      rename_i ras hras
      split at h
      · cases h
      rename_i rd hrd
      have ho := hx ras rd hras hrd
      unfold OpX at ho
      split at h
      · rename_i htwo
        rw [if_pos htwo] at ho
        obtain ⟨s0, rest, rfl, hs, hdn, hc, hr⟩ := ho
        simp only at h
        repeat' (split at h)
        all_goals try (cases h; done)
        all_goals try (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at *; done)
        all_goals (cases h)
        all_goals
          rename_i hmv
          intro i hi
          rcases List.mem_append.mp hi with hi | hi
          · exact emitMove_ready cfg sig (a := .R s0) (b := .R rd) ⟨hs, hdn, Or.inl hc, fun _ _ e => by cases e⟩ hmv i hi
          · simp only [List.mem_singleton] at hi; subst hi; exact op_ready cfg sig hr
      · rename_i htwo
        rw [if_neg (by simpa using htwo)] at ho
        cases h
        intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact op_ready cfg sig ho
  | load ch a as d | store ch a as d =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i ras hras _ rd hrd
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact hx ras rd hras hrd
  | call sg t _ _ | tailcall sg t _ =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i t' ht
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact hx t' ht
  | builtin ef as r =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i as' has _ r' hr
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact hx as' r' has hr
  | cond c as t f =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i ras hras
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact hx ras hras
  | jumptable a ts =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i r hr
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi
      simp [Ready, ltlInstrReady, ltlToLinear, linearInstrReady, hx r hr,
        CompCert4Lean.Backend.Lineartyping.wt_instr]
  | branch s =>
      simp only [emitInstruction, pure, Except.pure] at h
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi; rfl
  | ret as =>
      simp only [emitInstruction, pure, Except.pure] at h
      cases h
      intro i hi; simp only [List.mem_singleton] at hi; subst hi; rfl


/-! ## Functions -/

/-- **Emitted code is ready for Asmgen** when every XTL instruction meets `XL` under the
colouring, at the signature of the function. -/
theorem emitLTL_asmgenReady (X : XFunction) (col : Coloring)
    (hX : ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, XL cfg X.signature col x)
    {tf : LTL.function} {r : Nat × Nat} (h : emitLTL X col = .ok (tf, r)) :
    AsmgenReady cfg tf = true := by
  have hall := EmissionLocations.emitLTL_forall X col (XL cfg X.signature col)
    (Ready cfg X.signature) (fun x n code n' hx he => emitInstruction_ready cfg _ col x n hx he) hX h
  have hsig := (ShapeMatching.emitLTL_spec X col h).sig
  unfold AsmgenReady
  rw [List.all_eq_true]
  rintro ⟨pc, block⟩ hmem
  show List.all (block : List LTL.instruction) (ltlInstrReady cfg tf.fn_sig) = true
  refine List.all_eq_true.mpr fun i hi => ?_
  rw [hsig]
  exact hall pc block (PTree.elements_complete_proof _ _ _ hmem) i hi

end CompCert4Lean.Allocator.AsmgenEmission
