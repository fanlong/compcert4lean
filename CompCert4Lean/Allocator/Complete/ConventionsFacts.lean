import CompCert4Lean.X86.Conventions1

/-!
# Facts about the x86-64 calling conventions

`loc_arguments_disjoint`: on x86-64 every argument location is a single location, and distinct
positions of `loc_arguments` are pairwise disjoint (`Loc.diff`). Upstream CompCert proves the
corresponding `loc_arguments_norepet`; the port does not carry it, so it is proved here from the
definitions.
-/

namespace CompCert4Lean.Allocator.Complete.ConventionsFacts
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST CompCert4Lean.Backend.Locations CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Conventions1

theorem intOfZ_add (x y : Z) : intOfZ (ZArith.BinInt.Z.add x y) = intOfZ x + intOfZ y := by
  change intOfZ (zOfInt (intOfZ x + intOfZ y)) = _
  rw [intOfZ_zOfInt]

theorem intOfZ_ofNat (n : Nat) : intOfZ (ZArith.BinInt.Z.of_nat n) = n := by
  change intOfZ (zOfInt (Int.ofNat n)) = _
  rw [intOfZ_zOfInt]; rfl

theorem intOfZ_pred (x : Z) : intOfZ (ZArith.BinInt.Z.pred x) = intOfZ x - 1 := by
  change intOfZ (zOfInt (intOfZ x - intOfZ (.Zpos .xH))) = _
  rw [intOfZ_zOfInt]; rfl

theorem typesize_le (ty : typ) : intOfZ (Backend.Locations.typesize ty) ≤ 2 := by
  cases ty <;> simp [Backend.Locations.typesize, intOfZ_ofNat]

theorem list_nth_z_some {α : Type} :
    ∀ (l : List α) (n : Z) (x : α), CompCert4Lean.Lib.Coqlib.list_nth_z l n = some x →
      ∃ k : Nat, intOfZ n = k ∧ l[k]? = some x
  | [], _, _, h => by cases h
  | a :: l, n, x, h => by
      unfold CompCert4Lean.Lib.Coqlib.list_nth_z at h
      split at h
      · rename_i hn _
        cases h
        exact ⟨0, by rw [hn]; rfl, rfl⟩
      · obtain ⟨k, hk, hx⟩ := list_nth_z_some l _ x h
        rw [intOfZ_pred] at hk
        exact ⟨k + 1, by omega, hx⟩

/-- A location at or past the given register indices and stack offset. -/
def Above (ints floats : List mreg) (i f o : Int) : loc → Prop
  | .R r => (∃ k : Nat, i ≤ k ∧ ints[k]? = some r) ∨ (∃ k : Nat, f ≤ k ∧ floats[k]? = some r)
  | .S .Outgoing ofs _ => o ≤ intOfZ ofs
  | _ => False

theorem Above.mono {ints floats : List mreg} {i f o i' f' o' : Int} (hi : i' ≤ i) (hf : f' ≤ f)
    (ho : o' ≤ o) {l : loc} (h : Above ints floats i f o l) : Above ints floats i' f' o' l := by
  cases l with
  | R r =>
      rcases h with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
      · exact .inl ⟨k, by omega, h⟩
      · exact .inr ⟨k, by omega, h⟩
  | S sl ofs ty => cases sl <;> simp_all [Above] <;> omega

/-- Single locations, pairwise disjoint. -/
def Disjoint (ps : List (rpair loc)) : Prop :=
  (∀ p ∈ ps, ∃ l, p = .One l) ∧ ps.Pairwise fun p q => ∀ a b, p = .One a → q = .One b → Loc.diff a b

theorem getElem?_inj_of_nodup {l : List mreg} (h : l.Nodup) {i j : Nat} {r : mreg}
    (hi : l[i]? = some r) (hj : l[j]? = some r) : i = j := by
  obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.1 hj
  exact (h.getElem_inj (hi := hi1) (hj := hj1)).1 (hi2.trans hj2.symm)

theorem disjoint_regs {l l' : List mreg} (h : ∀ r ∈ l, r ∉ l') {i j : Nat} {r : mreg}
    (hi : l[i]? = some r) (hj : l'[j]? = some r) : False :=
  h r (List.mem_of_getElem? hi) (List.mem_of_getElem? hj)

theorem int2 : intOfZ (ZArith.BinInt.Z.of_nat 2) = 2 := intOfZ_ofNat 2
theorem int1 : intOfZ (ZArith.BinInt.Z.of_nat 1) = 1 := intOfZ_ofNat 1

abbrev AboveE := Above int_param_regs_elf64 float_param_regs_elf64

theorem elf64_above : ∀ (tys : List typ) (ir fr ofs : Z),
    ∀ p ∈ loc_arguments_elf64 tys ir fr ofs, ∃ l, p = .One l ∧ AboveE (intOfZ ir) (intOfZ fr) (intOfZ ofs) l
  | [], _, _, _, p, hp => by simp [loc_arguments_elf64] at hp
  | ty :: tys, ir, fr, ofs, p, hp => by
      cases ty <;> simp only [loc_arguments_elf64] at hp <;> split at hp <;>
        rename_i hn <;> rcases List.mem_cons.1 hp with rfl | hp
      all_goals first
        | (refine ⟨_, rfl, ?_⟩; simp [Above]; done)
        | (obtain ⟨k, hk, hx⟩ := list_nth_z_some _ _ _ hn
           refine ⟨_, rfl, ?_⟩
           first | exact .inl ⟨k, by omega, hx⟩ | exact .inr ⟨k, by omega, hx⟩)
        | (obtain ⟨l, rfl, hl⟩ := elf64_above tys _ _ _ p hp
           refine ⟨l, rfl, Above.mono ?_ ?_ ?_ hl⟩ <;> simp [intOfZ_add, int1, int2] <;> omega)

private def mregDecEq : DecidableEq mreg := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

private instance : DecidableEq mreg := mregDecEq

theorem int_float_elf64 : ∀ r ∈ int_param_regs_elf64, r ∉ float_param_regs_elf64 := by decide
theorem int_nodup_elf64 : int_param_regs_elf64.Nodup := by decide
theorem float_nodup_elf64 : float_param_regs_elf64.Nodup := by decide

theorem slot_diff {ofs o : Z} {ty ty' : typ} (h : intOfZ ofs + 2 ≤ intOfZ o) :
    Loc.diff (.S .Outgoing ofs ty) (.S .Outgoing o ty') := by
  have := typesize_le ty
  refine .inr (.inl ?_)
  show intOfZ (ZArith.BinInt.Z.add ofs (Backend.Locations.typesize ty)) ≤ intOfZ o
  rw [intOfZ_add]; omega

theorem elf64_disjoint : ∀ (tys : List typ) (ir fr ofs : Z), Disjoint (loc_arguments_elf64 tys ir fr ofs)
  | [], _, _, _ => ⟨by simp [loc_arguments_elf64], by simp [loc_arguments_elf64]⟩
  | ty :: tys, ir, fr, ofs => by
      cases ty <;> simp only [loc_arguments_elf64] <;> split <;> rename_i hn
      all_goals
        obtain ⟨h1, h2⟩ := elf64_disjoint tys _ _ _
        refine ⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq a b ha hb => ?_, h2⟩⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨_, rfl⟩
          · exact h1 p hp
        · cases ha
          obtain ⟨l, rfl, hl⟩ := elf64_above tys _ _ _ q hq
          cases hb
          first
            | (cases b with
               | R r => trivial
               | S sl o t =>
                   cases sl <;> simp only [Above] at hl
                   exact slot_diff (by simp only [intOfZ_add, int2] at hl; omega))
            | (obtain ⟨k, hk, hx⟩ := list_nth_z_some _ _ _ hn
               cases b with
               | S sl o t => cases sl <;> trivial
               | R r =>
                   simp only [Above, intOfZ_add, int1] at hl
                   intro hrr
                   subst hrr
                   rcases hl with ⟨k', hk', hx'⟩ | ⟨k', hk', hx'⟩
                   · first
                       | exact absurd (getElem?_inj_of_nodup int_nodup_elf64 hx hx') (by omega)
                       | exact disjoint_regs int_float_elf64 hx' hx
                   · first
                       | exact disjoint_regs int_float_elf64 hx hx'
                       | exact absurd (getElem?_inj_of_nodup float_nodup_elf64 hx hx') (by omega))

abbrev AboveW := Above int_param_regs_win64 float_param_regs_win64

theorem win64_above : ∀ (tys : List typ) (ir ofs : Z),
    ∀ p ∈ loc_arguments_win64 tys ir ofs, ∃ l, p = .One l ∧ AboveW (intOfZ ir) (intOfZ ir) (intOfZ ofs) l
  | [], _, _, p, hp => by simp [loc_arguments_win64] at hp
  | ty :: tys, ir, ofs, p, hp => by
      cases ty <;> simp only [loc_arguments_win64] at hp <;> split at hp <;>
        rename_i hn <;> rcases List.mem_cons.1 hp with rfl | hp
      all_goals first
        | (refine ⟨_, rfl, ?_⟩; simp [Above]; done)
        | (obtain ⟨k, hk, hx⟩ := list_nth_z_some _ _ _ hn
           refine ⟨_, rfl, ?_⟩
           first | exact .inl ⟨k, by omega, hx⟩ | exact .inr ⟨k, by omega, hx⟩)
        | (obtain ⟨l, rfl, hl⟩ := win64_above tys _ _ p hp
           refine ⟨l, rfl, Above.mono ?_ ?_ ?_ hl⟩ <;> simp [intOfZ_add, int1, int2] <;> omega)

theorem int_float_win64 : ∀ r ∈ int_param_regs_win64, r ∉ float_param_regs_win64 := by decide
theorem int_nodup_win64 : int_param_regs_win64.Nodup := by decide
theorem float_nodup_win64 : float_param_regs_win64.Nodup := by decide

theorem win64_disjoint : ∀ (tys : List typ) (ir ofs : Z), Disjoint (loc_arguments_win64 tys ir ofs)
  | [], _, _ => ⟨by simp [loc_arguments_win64], by simp [loc_arguments_win64]⟩
  | ty :: tys, ir, ofs => by
      cases ty <;> simp only [loc_arguments_win64] <;> split <;> rename_i hn
      all_goals
        obtain ⟨h1, h2⟩ := win64_disjoint tys _ _
        refine ⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq a b ha hb => ?_, h2⟩⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨_, rfl⟩
          · exact h1 p hp
        · cases ha
          obtain ⟨l, rfl, hl⟩ := win64_above tys _ _ q hq
          cases hb
          first
            | (cases b with
               | R r => trivial
               | S sl o t =>
                   cases sl <;> simp only [Above] at hl
                   exact slot_diff (by simp only [intOfZ_add, int2] at hl; omega))
            | (obtain ⟨k, hk, hx⟩ := list_nth_z_some _ _ _ hn
               cases b with
               | S sl o t => cases sl <;> trivial
               | R r =>
                   simp only [Above, intOfZ_add, int1] at hl
                   intro hrr
                   subst hrr
                   rcases hl with ⟨k', hk', hx'⟩ | ⟨k', hk', hx'⟩
                   · first
                       | exact absurd (getElem?_inj_of_nodup int_nodup_win64 hx hx') (by omega)
                       | exact disjoint_regs int_float_win64 hx' hx
                   · first
                       | exact disjoint_regs int_float_win64 hx hx'
                       | exact absurd (getElem?_inj_of_nodup float_nodup_win64 hx hx') (by omega))

/-- On x86-64 every argument location is a single location, and distinct positions of
`loc_arguments` are disjoint. -/
theorem loc_arguments_disjoint (cfg : CompCert4Lean.Config.CompilerConfig) (s : signature) :
    Disjoint (loc_arguments cfg s) := by
  unfold loc_arguments
  simp only [CompCert4Lean.X86_64.Archi.ptr64, ite_true]
  split
  · exact win64_disjoint _ _ _
  · exact elf64_disjoint _ _ _ _

/-- A register or an outgoing stack slot: where `loc_arguments` places arguments. -/
def ArgLoc : loc → Prop
  | .R _ => True
  | .S .Outgoing _ _ => True
  | _ => False

theorem above_argLoc {ints floats : List mreg} {i f o : Int} {l : loc} (h : Above ints floats i f o l) :
    ArgLoc l := by
  cases l with
  | R r => trivial
  | S sl ofs t => cases sl <;> first | trivial | exact h.elim

/-- On x86-64 every argument location is a register or an outgoing slot. -/
theorem loc_arguments_argLoc (cfg : CompCert4Lean.Config.CompilerConfig) (s : signature) :
    ∀ p ∈ loc_arguments cfg s, ∃ l, p = .One l ∧ ArgLoc l := by
  unfold loc_arguments
  simp only [CompCert4Lean.X86_64.Archi.ptr64, ite_true]
  split
  · intro p hp
    obtain ⟨l, rfl, hl⟩ := win64_above _ _ _ p hp
    exact ⟨l, rfl, above_argLoc hl⟩
  · intro p hp
    obtain ⟨l, rfl, hl⟩ := elf64_above _ _ _ _ p hp
    exact ⟨l, rfl, above_argLoc hl⟩

end CompCert4Lean.Allocator.Complete.ConventionsFacts
