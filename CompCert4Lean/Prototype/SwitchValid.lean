import CompCert4Lean.Prototype.SwitchBound
import CompCert4Lean.Cfrontend.CsyntaxTy

/-!
# The prototype switch compiler's trees pass `validate_switch`

`compileSwitch` deduplicates and sorts the case table, then emits either one
jumptable or a balanced tree of `CTiflt` tests ending in short `CTifeq`
chains. `compileSwitch_valid` proves that its output passes Selection's
`validate_switch` whenever every case key lies in `[0, modulus)` and
`2^30 ≤ modulus` (true of both switch widths).

`sel_switch_ok` turns that into success of Selection's `sel_stmt` on a switch
whose keys are in range, and `frontend_switches_valid` composes it with
`CsyntaxTy.cminor_switch_keys`: on the Cminor program the frontend produces from
a checked CompCert C program, every switch passes `validate_switch`.
-/

namespace CompCert4Lean.Prototype.SwitchValid

open Common.Switch
open Foundation.Numbers.Rocq.Coq

set_option allowUnsafeReducibility true in
attribute [local reducible] table

/-! ## Arithmetic -/

@[simp] theorem iZ0 : intOfZ Z0 = 0 := rfl
@[simp] theorem iZ1 : intOfZ (Zpos xH) = 1 := rfl
@[simp] theorem iadd (a b : Z) : intOfZ (ZArith.BinInt.Z.add a b) = intOfZ a + intOfZ b := by
  simp [ZArith.BinInt.Z.add, intOfZ_zOfInt]
@[simp] theorem isub (a b : Z) : intOfZ (ZArith.BinInt.Z.sub a b) = intOfZ a - intOfZ b := by
  simp [ZArith.BinInt.Z.sub, intOfZ_zOfInt]
@[simp] theorem isucc (a : Z) : intOfZ (ZArith.BinInt.Z.succ a) = intOfZ a + 1 := by
  simp [ZArith.BinInt.Z.succ]

theorem zeq_iff (a b : Z) : a = b ↔ intOfZ a = intOfZ b :=
  ⟨congrArg _, fun h => intOfZ_injective h⟩

@[simp] theorem bos_zeq (a b : Z) :
    boolOfSumbool (Lib.Coqlib.zeq a b) = decide (intOfZ a = intOfZ b) := by
  cases h : Lib.Coqlib.zeq a b with
  | left p => simp [boolOfSumbool, p]
  | right p =>
      have : ¬ intOfZ a = intOfZ b := fun e => p ((zeq_iff a b).mpr e)
      simp [boolOfSumbool, this]

@[simp] theorem bos_zlt (a b : Z) :
    boolOfSumbool (Lib.Coqlib.zlt a b) = decide (intOfZ a < intOfZ b) := by
  cases h : Lib.Coqlib.zlt a b with
  | left p =>
      have : intOfZ a < intOfZ b := p
      simp [boolOfSumbool, this]
  | right p =>
      have : intOfZ b ≤ intOfZ a := p
      simp [boolOfSumbool]; omega

@[simp] theorem bos_zle (a b : Z) :
    boolOfSumbool (Lib.Coqlib.zle a b) = decide (intOfZ a ≤ intOfZ b) := by
  cases h : Lib.Coqlib.zle a b with
  | left p =>
      have : intOfZ a ≤ intOfZ b := p
      simp [boolOfSumbool, this]
  | right p =>
      have : intOfZ b < intOfZ a := p
      simp [boolOfSumbool]; omega

@[simp] theorem eqb_iff (a b : Nat) :
    Foundation.Numbers.Rocq.Coq.Arith.PeanoNat.Nat.eqb a b = decide (a = b) := rfl

/-! ## First-occurrence lookup -/

/-- The action of the first case with key `x`. -/
def lk (x : Int) : List (Z × Nat) → Option Nat
  | [] => none
  | (k, a) :: rem => if intOfZ k = x then some a else lk x rem

def keys (l : List (Z × Nat)) : List Int := l.map (fun p => intOfZ p.1)

@[simp] theorem keys_nil : keys [] = [] := rfl
@[simp] theorem keys_cons (p : Z × Nat) (l) : keys (p :: l) = intOfZ p.1 :: keys l := rfl
@[simp] theorem keys_append (l l' : List (Z × Nat)) : keys (l ++ l') = keys l ++ keys l' := by
  simp [keys]

theorem lk_some {x : Int} : ∀ {l : List (Z × Nat)} {a}, lk x l = some a → x ∈ keys l
  | (k, b) :: rem, a, h => by
      simp only [lk] at h
      split at h
      · rename_i e; simp [keys, e]
      · simp only [keys, List.map_cons, List.mem_cons]; exact .inr (lk_some h)

theorem lk_none {x : Int} : ∀ {l : List (Z × Nat)}, x ∉ keys l → lk x l = none
  | [], _ => rfl
  | (k, b) :: rem, h => by
      simp only [keys, List.map_cons, List.mem_cons, not_or] at h
      simp only [lk, Ne.symm h.1, ite_false]
      exact lk_none (by simpa [keys] using h.2)

theorem mem_keys_lk {x : Int} : ∀ {l : List (Z × Nat)}, x ∈ keys l → ∃ a, lk x l = some a
  | (k, b) :: rem, h => by
      simp only [lk]
      split
      · exact ⟨_, rfl⟩
      · rename_i e
        simp only [keys, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm e
        · exact mem_keys_lk h

theorem lk_mem {x : Int} : ∀ {l : List (Z × Nat)} {a}, lk x l = some a → ∃ k, (k, a) ∈ l ∧ intOfZ k = x
  | (k, b) :: rem, a, h => by
      simp only [lk] at h
      split at h
      · cases h; exact ⟨k, List.mem_cons_self, by assumption⟩
      · obtain ⟨k', hm, he⟩ := lk_mem h; exact ⟨k', List.mem_cons_of_mem _ hm, he⟩

/-- With distinct keys, lookup is invariant under permutation. -/
theorem lk_perm {x : Int} {l l' : List (Z × Nat)} (hp : l.Perm l') (hn : (keys l).Nodup) :
    lk x l = lk x l' := by
  induction hp with
  | nil => rfl
  | cons p _ ih =>
      simp only [keys, List.map_cons, List.nodup_cons] at hn
      simp only [lk, ih hn.2]
  | swap p q l =>
      simp only [keys, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
      simp only [lk]
      by_cases h1 : intOfZ q.1 = x <;> by_cases h2 : intOfZ p.1 = x <;> simp [h1, h2]
      exact absurd (h1.trans h2.symm) hn.1.1
  | trans h1 h2 ih1 ih2 =>
      rw [ih1 hn, ih2 ((h1.map _).nodup_iff.mp hn)]

/-- A table of distinct keys is determined by its lookup on a list. -/
theorem lk_nil {l : List (Z × Nat)} (h : ∀ x, lk x l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons p rem => have := h (intOfZ p.1); simp [lk] at this

theorem lk_append {x : Int} : ∀ (l l' : List (Z × Nat)), lk x (l ++ l') = (lk x l).or (lk x l')
  | [], _ => by simp [lk]
  | (k, a) :: rem, l' => by
      simp only [List.cons_append, lk]
      split <;> simp [lk_append rem l']

/-! ## Normalization -/

def nstep (state : Std.HashSet Int × List (Z × Nat)) (c : Z × Nat) :
    Std.HashSet Int × List (Z × Nat) :=
  if state.1.contains (intOfZ c.1) then state
  else (state.1.insert (intOfZ c.1), c :: state.2)

theorem normalize_eq (cases : table) :
    normalizeSwitch cases = (cases.foldl nstep ({}, [])).2 := rfl

def NInv (st : Std.HashSet Int × List (Z × Nat)) (P : List (Z × Nat)) : Prop :=
  (∀ x, st.1.contains x = decide (x ∈ keys P)) ∧ (keys st.2).Nodup ∧
    ∀ x, lk x st.2 = lk x P

theorem ninv_keys {st P} (h : NInv st P) {x} (hx : x ∈ keys st.2) : x ∈ keys P := by
  obtain ⟨a, ha⟩ := mem_keys_lk hx
  rw [h.2.2] at ha
  exact lk_some ha

theorem nstep_inv : ∀ (rest : List (Z × Nat)) st P, NInv st P →
    NInv (rest.foldl nstep st) (P ++ rest)
  | [], st, P, h => by simpa using h
  | c :: rest, st, P, h => by
      rw [List.foldl_cons, show P ++ c :: rest = (P ++ [c]) ++ rest by simp]
      apply nstep_inv rest
      obtain ⟨hc, hn, hl⟩ := h
      unfold nstep
      split
      · rename_i hin
        rw [hc] at hin
        have hin' : intOfZ c.1 ∈ keys P := by simpa using hin
        refine ⟨fun x => ?_, hn, fun x => ?_⟩
        · rw [hc]
          by_cases hx : x = intOfZ c.1
          · subst hx; simp [hin']
          · simp [hx]
        · rw [hl, lk_append]
          cases hp : lk x P with
          | some a => rfl
          | none =>
              have hx : x ≠ intOfZ c.1 := by
                rintro rfl; obtain ⟨a, ha⟩ := mem_keys_lk hin'; rw [ha] at hp; cases hp
              simp [lk, Ne.symm hx]
      · rename_i hin
        rw [hc] at hin
        have hin' : intOfZ c.1 ∉ keys P := by simpa using hin
        refine ⟨fun x => ?_, ?_, fun x => ?_⟩
        · simp only [Std.HashSet.contains_insert, hc]
          by_cases hx : x = intOfZ c.1
          · subst hx; simp
          · simp [hx, Ne.symm hx]
        · simp only [keys_cons, List.nodup_cons]
          exact ⟨fun hm => hin' (ninv_keys ⟨hc, hn, hl⟩ hm), hn⟩
        · rw [lk_append]
          simp only [lk]
          by_cases hx : intOfZ c.1 = x
          · subst hx; simp [lk_none hin']
          · simp [hx, hl]

theorem normalize_props (cases : table) :
    (keys (normalizeSwitch cases)).Nodup ∧
      ∀ x, lk x (normalizeSwitch cases) = lk x cases := by
  have h := nstep_inv cases ({}, []) [] ⟨fun x => by simp [keys], List.nodup_nil, fun _ => rfl⟩
  have h' : NInv (List.foldl nstep (∅, []) cases) cases := h
  rw [normalize_eq]
  replace h := h'
  exact ⟨h.2.1, h.2.2⟩

/-- Strictly sorted keys. -/
def Sorted (l : List (Z × Nat)) : Prop := (keys l).Pairwise (· < ·)

def sortLe (l r : Z × Nat) : Bool := decide (intOfZ l.1 ≤ intOfZ r.1)

theorem sorted_props (cases : table) :
    Sorted ((normalizeSwitch cases).mergeSort sortLe) ∧
      ∀ x, lk x ((normalizeSwitch cases).mergeSort sortLe) = lk x cases := by
  obtain ⟨hn, hl⟩ := normalize_props cases
  have hp := List.mergeSort_perm (normalizeSwitch cases) sortLe
  have hn' : (keys ((normalizeSwitch cases).mergeSort sortLe)).Nodup :=
    (hp.map _).nodup_iff.mpr hn
  refine ⟨?_, fun x => (lk_perm hp hn').trans (hl x)⟩
  have hs := List.pairwise_mergeSort (le := sortLe)
    (fun a b c h1 h2 => by simp only [sortLe, decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [sortLe, Bool.or_eq_true, decide_eq_true_eq]; omega)
    (normalizeSwitch cases)
  unfold Sorted keys at *
  rw [List.nodup_iff_pairwise_ne] at hn'
  rw [List.pairwise_map] at hn' ⊢
  refine (hs.and hn').imp fun ⟨h1, h2⟩ => ?_
  simp only [sortLe, decide_eq_true_eq] at h1
  omega

/-! ## The validator's splits -/

theorem split_eq_lk (p : Z) : ∀ vc : List (Z × Nat), ∃ others,
    split_eq p vc = (lk (intOfZ p) vc, others) ∧
      ∀ x, lk x others = if x = intOfZ p then none else lk x vc
  | [] => ⟨[], rfl, fun x => by simp [lk]⟩
  | (k, a) :: rem => by
      obtain ⟨o, hs, ho⟩ := split_eq_lk p rem
      simp only [split_eq, hs, lk]
      split
      · rename_i e _
        have e' : intOfZ k = intOfZ p := congrArg _ e
        refine ⟨o, by simp [e'], fun x => ?_⟩
        rw [ho]
        by_cases hx : x = intOfZ p
        · simp [hx]
        · have : intOfZ p ≠ x := fun h => hx h.symm
          simp [hx, e', this]
      · rename_i e _
        have e' : intOfZ k ≠ intOfZ p := fun h => e (intOfZ_injective h)
        refine ⟨(k, a) :: o, by simp [e'], fun x => ?_⟩
        simp only [lk, ho]
        by_cases hx : x = intOfZ p
        · subst hx; simp [e']
        · simp [hx]

theorem split_lt_lk (p : Z) : ∀ vc : List (Z × Nat),
    (∀ x, lk x (split_lt p vc).1 = if x < intOfZ p then lk x vc else none) ∧
      (∀ x, lk x (split_lt p vc).2 = if x < intOfZ p then none else lk x vc)
  | [] => ⟨fun x => by simp [split_lt, lk], fun x => by simp [split_lt, lk]⟩
  | (k, a) :: rem => by
      obtain ⟨h1, h2⟩ := split_lt_lk p rem
      rcases hs : split_lt p rem with ⟨l, r⟩
      rw [hs] at h1 h2
      simp only at h1 h2
      simp only [split_lt, hs]
      split
      · rename_i e _
        have e' : intOfZ k < intOfZ p := e
        refine ⟨fun x => ?_, fun x => ?_⟩
        · simp only [lk, h1]
          by_cases hx : intOfZ k = x
          · subst hx; simp [e']
          · simp [hx]
        · simp only [lk, h2]
          by_cases hx : intOfZ k = x
          · subst hx; simp [e']
          · simp [hx]
      · rename_i e _
        have e' : intOfZ p ≤ intOfZ k := e
        refine ⟨fun x => ?_, fun x => ?_⟩
        · simp only [lk, h1]
          by_cases hx : intOfZ k = x
          · subst hx; simp [Int.not_lt.mpr e']
          · simp [hx]
        · simp only [lk, h2]
          by_cases hx : intOfZ k = x
          · subst hx; simp [Int.not_lt.mpr e']
          · simp [hx]

theorem refine_low (v lo : Z) :
    intOfZ (refine_low_bound v lo) = if intOfZ v = intOfZ lo then intOfZ lo + 1 else intOfZ lo := by
  unfold refine_low_bound
  split
  · rename_i e _; simp [congrArg intOfZ e]
  · rename_i e _
    have e' : intOfZ v ≠ _ := fun h => e (intOfZ_injective h)
    simp [e']

theorem refine_high (v hi : Z) :
    intOfZ (refine_high_bound v hi) = if intOfZ v = intOfZ hi then intOfZ hi - 1 else intOfZ hi := by
  unfold refine_high_bound
  split
  · rename_i e _; simp [congrArg intOfZ e]
  · rename_i e _
    have e' : intOfZ v ≠ _ := fun h => e (intOfZ_injective h)
    simp [e']

/-! ## Leaves and chains -/

variable (modulus : Z) (dfl : Nat)

theorem leaf_empty {vc : List (Z × Nat)} (h : ∀ x, lk x vc = none) (lo hi : Z) :
    validate modulus dfl vc (.CTaction dfl) lo hi = true := by
  rw [lk_nil h]; simp [validate]

theorem leaf_one {vc : List (Z × Nat)} {k : Z} {t : Nat}
    (h : ∀ x, lk x vc = lk x [(k, t)]) {lo hi : Z}
    (hlo : intOfZ k = intOfZ lo) (hhi : intOfZ lo = intOfZ hi) :
    validate modulus dfl vc (.CTaction t) lo hi = true := by
  cases vc with
  | nil => have := h (intOfZ k); simp [lk] at this
  | cons p rem =>
      have := h (intOfZ p.1)
      simp only [lk, ite_true] at this
      split at this
      · rename_i e
        cases this
        simp [validate, ← e, hlo, hhi]
      · cases this

theorem ifeq_step {vc : List (Z × Nat)} {k : Z} {t : Nat} {rest : comptree} {lo hi : Z}
    (h0 : 0 ≤ intOfZ k) (hm : intOfZ k < intOfZ modulus) (hk : lk (intOfZ k) vc = some t)
    (hrest : ∀ o : List (Z × Nat), (∀ x, lk x o = if x = intOfZ k then none else lk x vc) →
      validate modulus dfl o rest (refine_low_bound k lo) (refine_high_bound k hi) = true) :
    validate modulus dfl vc (.CTifeq k t rest) lo hi = true := by
  obtain ⟨o, hs, ho⟩ := split_eq_lk k vc
  simp only [validate, bos_zle, bos_zlt, iZ0, hs, hk, eqb_iff, h0, hm, decide_true,
    Bool.true_and]
  exact hrest o ho

/-- A chain of `CTifeq` tests over the distinct keys of `cs`, ending in the
default, validates against any table with the same lookups. -/
theorem chain_valid : ∀ (cs vc : List (Z × Nat)) (lo hi : Z), (keys cs).Nodup →
    (∀ x ∈ keys cs, 0 ≤ x ∧ x < intOfZ modulus) → (∀ x, lk x vc = lk x cs) →
    validate modulus dfl vc
      (cs.foldr (fun (c : Z × Nat) rest => .CTifeq c.1 c.2 rest) (.CTaction dfl)) lo hi = true
  | [], vc, lo, hi, _, _, hl => leaf_empty modulus dfl (fun x => by simp [hl, lk]) lo hi
  | (k, t) :: cs, vc, lo, hi, hn, hr, hl => by
      simp only [keys_cons, List.nodup_cons] at hn
      have hk := hr _ List.mem_cons_self
      refine ifeq_step modulus dfl hk.1 hk.2 (by simp [hl, lk]) fun o ho =>
        chain_valid cs o _ _ hn.2 (fun x hx => hr x (List.mem_cons_of_mem _ hx)) fun x => ?_
      rw [ho, hl]
      by_cases hx : x = intOfZ k
      · subst hx; simp [lk_none hn.1]
      · simp [lk, hx, Ne.symm hx]

/-! ## The balanced tree -/

theorem sorted_nodup {cs : List (Z × Nat)} (h : Sorted cs) : (keys cs).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (h.imp fun h => Int.ne_of_lt h)

theorem sorted_sub {cs cs' : List (Z × Nat)} (h : Sorted cs) (hs : cs'.Sublist cs) :
    Sorted cs' := h.sublist (hs.map _)

theorem lk_take_drop {cs : List (Z × Nat)} (hs : Sorted cs) (m : Nat) {pv : Z} {a : Nat}
    (hh : (cs.drop m).head? = some (pv, a)) :
    (∀ x, lk x (cs.take m) = if x < intOfZ pv then lk x cs else none) ∧
      (∀ x, lk x (cs.drop m) = if x < intOfZ pv then none else lk x cs) := by
  have hcs : cs = cs.take m ++ cs.drop m := (List.take_append_drop m cs).symm
  have hs' : Sorted (cs.take m ++ cs.drop m) := by rw [← hcs]; exact hs
  unfold Sorted at hs'
  rw [keys_append, List.pairwise_append] at hs'
  obtain ⟨-, hsd, hlt⟩ := hs'
  obtain ⟨rest, hd⟩ : ∃ rest, cs.drop m = (pv, a) :: rest := by
    cases e : cs.drop m with
    | nil => rw [e] at hh; cases hh
    | cons q rest => rw [e] at hh; cases hh; exact ⟨rest, rfl⟩
  have hpv : intOfZ pv ∈ keys (cs.drop m) := by rw [hd]; simp
  have hge : ∀ y ∈ keys (cs.drop m), intOfZ pv ≤ y := by
    rw [hd] at hsd ⊢
    simp only [keys_cons, List.pairwise_cons] at hsd
    intro y hy
    simp only [keys_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Int.le_refl _
    · exact Int.le_of_lt (hsd.1 y hy)
  have hlt' : ∀ y ∈ keys (cs.take m), y < intOfZ pv := fun y hy => hlt y hy _ hpv
  refine ⟨fun x => ?_, fun x => ?_⟩
  · conv => rhs; rw [hcs, lk_append]
    by_cases hx : x < intOfZ pv
    · rw [lk_none (x := x) (l := cs.drop m) (fun h => absurd (hge x h) (Int.not_le.mpr hx))]
      simp [hx]
    · rw [lk_none (x := x) (l := cs.take m) (fun h => hx (hlt' x h))]
      simp [hx]
  · conv => rhs; rw [hcs, lk_append]
    by_cases hx : x < intOfZ pv
    · rw [lk_none (x := x) (l := cs.drop m) (fun h => absurd (hge x h) (Int.not_le.mpr hx))]
      simp [hx]
    · rw [lk_none (x := x) (l := cs.take m) (fun h => hx (hlt' x h))]
      simp [hx]

theorem keys_of_lk {cs cs' : List (Z × Nat)} {P : Int → Prop} [DecidablePred P]
    (h : ∀ x, lk x cs' = if P x then lk x cs else none) :
    ∀ x ∈ keys cs', P x ∧ x ∈ keys cs := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_keys_lk hx
  rw [h] at ha
  split at ha
  · exact ⟨by assumption, lk_some ha⟩
  · cases ha

set_option linter.unusedSimpArgs false in
theorem tree_valid : ∀ (fuel : Nat) (cs vc : List (Z × Nat)) (lo hi : Z) (mn mx : Int),
    Sorted cs → (∀ x, lk x vc = lk x cs) →
    (∀ x ∈ keys cs, intOfZ lo ≤ x ∧ x ≤ intOfZ hi) →
    intOfZ lo = mn → intOfZ hi ≤ mx → 0 ≤ intOfZ lo → intOfZ hi < intOfZ modulus →
    validate modulus dfl vc (switchTree fuel dfl cs mn mx) lo hi = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro cs vc lo hi mn mx hs hl hb _ _ h0 hm
      exact chain_valid modulus dfl cs vc lo hi (sorted_nodup hs)
        (fun x hx => ⟨by have := hb x hx; omega, by have := hb x hx; omega⟩) hl
  | succ fuel ih =>
      intro cs vc lo hi mn mx hs hl hb hmn hmx h0 hm
      have hr : ∀ x ∈ keys cs, 0 ≤ x ∧ x < intOfZ modulus :=
        fun x hx => ⟨by have := hb x hx; omega, by have := hb x hx; omega⟩
      have chain := chain_valid modulus dfl cs vc lo hi (sorted_nodup hs) hr hl
      unfold switchTree
      split
      · exact leaf_empty modulus dfl (fun x => by simp [hl, lk]) lo hi
      · rename_i k t
        have hk := hb (intOfZ k) (by simp)
        by_cases hc : (mx - mn == 0) = true
        · simp only [hc, ite_true]
          simp only [beq_iff_eq] at hc
          exact leaf_one modulus dfl hl (by omega) (by omega)
        · simp only [hc]; exact chain
      · rename_i k t k2 t2
        have hk := hb (intOfZ k) (by simp)
        have hk2 := hb (intOfZ k2) (by simp)
        have hlt : intOfZ k < intOfZ k2 := by simpa [Sorted] using hs
        have n12 : intOfZ k ≠ intOfZ k2 := by omega
        have n21 : intOfZ k2 ≠ intOfZ k := by omega
        by_cases hc : (mx - mn == 1) = true
        · simp only [hc, ite_true]
          simp only [beq_iff_eq] at hc
          refine ifeq_step modulus dfl (by omega) (by omega) (by simp [hl, lk]) fun o ho => ?_
          refine leaf_one modulus dfl (k := k2) (fun x => ?_) ?_ ?_
          · rw [ho, hl]
            by_cases hx : x = intOfZ k
            · subst hx; simp [lk, n12, n21]
            · simp [lk, hx, Ne.symm hx, n12, n21]
          · rw [refine_low]; split <;> omega
          · rw [refine_low, refine_high]; split <;> split <;> omega
        · simp only [hc]; exact chain
      · rename_i k t k2 t2 k3 t3
        have hk := hb (intOfZ k) (by simp)
        have hk2 := hb (intOfZ k2) (by simp)
        have hk3 := hb (intOfZ k3) (by simp)
        have hlt : intOfZ k < intOfZ k2 ∧ intOfZ k < intOfZ k3 ∧ intOfZ k2 < intOfZ k3 := by
          simp only [Sorted, keys_cons, keys_nil, List.pairwise_cons, List.mem_cons,
            List.mem_singleton, forall_eq_or_imp, forall_eq] at hs
          exact ⟨hs.1.1, hs.1.2.1, hs.2.1.1⟩
        have n12 : intOfZ k ≠ intOfZ k2 := by omega
        have n21 : intOfZ k2 ≠ intOfZ k := by omega
        have n13 : intOfZ k ≠ intOfZ k3 := by omega
        have n31 : intOfZ k3 ≠ intOfZ k := by omega
        have n23 : intOfZ k2 ≠ intOfZ k3 := by omega
        have n32 : intOfZ k3 ≠ intOfZ k2 := by omega
        by_cases hc : (mx - mn == 2) = true
        · simp only [hc, ite_true]
          simp only [beq_iff_eq] at hc
          refine ifeq_step modulus dfl (by omega) (by omega) (by simp [hl, lk]) fun o ho => ?_
          refine ifeq_step modulus dfl (by omega) (by omega) ?_ fun o2 ho2 => ?_
          · rw [ho, hl]; simp [lk, n12, n21]
          refine leaf_one modulus dfl (k := k3) (fun x => ?_) ?_ ?_
          · rw [ho2, ho, hl]
            by_cases hx : x = intOfZ k2
            · subst hx; simp [lk, n12, n21, n13, n31, n23, n32]
            · by_cases hx' : x = intOfZ k
              · subst hx'; simp [lk, n12, n21, n13, n31, n23, n32]
              · simp [lk, hx, hx', Ne.symm hx, Ne.symm hx', n12, n21, n13, n31, n23, n32]
          · rw [refine_low, refine_low]; split <;> split <;> omega
          · rw [refine_low, refine_low, refine_high, refine_high]
            split <;> split <;> split <;> split <;> omega
        · simp only [hc]; exact chain
      · rename_i hne1 hne2 hne3 hne4
        dsimp only
        split
        · rename_i hnone
          exfalso
          rw [List.head?_eq_none_iff, List.drop_eq_nil_iff] at hnone
          have : cs.length = 0 := by omega
          exact hne1 (List.length_eq_zero_iff.mp this)
        · rename_i pv a hh
          obtain ⟨htk, hdr⟩ := lk_take_drop hs _ hh
          have hpv : intOfZ pv ∈ keys cs := by
            have : (pv, a) ∈ cs.drop (cs.length / 2) := List.mem_of_mem_head? hh
            exact List.mem_map.mpr ⟨_, List.mem_of_mem_drop this, rfl⟩
          have hbp := hb _ hpv
          obtain ⟨l, r, hsl⟩ : ∃ l r, split_lt pv vc = (l, r) := ⟨_, _, rfl⟩
          have hsplit := split_lt_lk pv vc
          rw [hsl] at hsplit
          simp only [validate, bos_zle, bos_zlt, iZ0, hsl, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by apply decide_eq_true; omega, by omega, ?_, ?_⟩
          · refine ih _ l lo _ mn _ (sorted_sub hs (List.take_sublist _ _)) (fun x => ?_)
              (fun x hx => ?_) hmn (by simp) h0 (by simp; omega)
            · rw [hsplit.1, hl, htk]
            · obtain ⟨h1, h2⟩ := keys_of_lk htk x hx
              have := hb x h2; simp; omega
          · refine ih _ r pv hi _ mx (sorted_sub hs (List.drop_sublist _ _)) (fun x => ?_)
              (fun x hx => ?_) rfl hmx (by omega) hm
            · rw [hsplit.2, hl, hdr]
            · have hdr' : ∀ x, lk x (cs.drop (cs.length / 2)) =
                  if ¬ x < intOfZ pv then lk x cs else none := fun x => by
                rw [hdr]; by_cases h : x < intOfZ pv <;> simp [h]
              obtain ⟨h1, h2⟩ := keys_of_lk hdr' x hx
              have := hb x h2; omega

/-! ## The jumptable -/

theorem split_between_lk (ofs sz : Z) : ∀ vc : List (Z × Nat),
    (∀ p ∈ vc, intOfZ (ZArith.BinInt.Z.modulo (ZArith.BinInt.Z.sub p.1 ofs) modulus) <
      intOfZ sz) →
    (split_between modulus dfl ofs sz vc).2 = [] ∧
      ∀ n, Lib.Maps.ZMap.get n (split_between modulus dfl ofs sz vc).1 =
        (lk (intOfZ n) vc).getD dfl
  | [], _ => ⟨rfl, fun n => by simp [split_between, lk, Lib.Maps.ZMap.gi_proof _ dfl n]⟩
  | (k, a) :: rem, hw => by
      obtain ⟨h1, h2⟩ := split_between_lk ofs sz rem (fun p hp => hw p (List.mem_cons_of_mem _ hp))
      have hk := hw _ List.mem_cons_self
      obtain ⟨ins, out, hs⟩ : ∃ ins out, split_between modulus dfl ofs sz rem = (ins, out) :=
        ⟨_, _, rfl⟩
      rw [hs] at h1 h2
      simp only at h1 h2
      simp only [split_between, hs]
      split
      · refine ⟨h1, fun n => ?_⟩
        simp only [lk]
        by_cases hn : n = k
        · subst hn; simp [Lib.Maps.ZMap.gss_proof _ n a ins]
        · have : intOfZ k ≠ intOfZ n := fun h => hn (intOfZ_injective h).symm
          simp [Lib.Maps.ZMap.gso_proof _ n k a ins hn, h2, this]
      · rename_i e _
        exact absurd hk (Int.not_lt.mpr e)

theorem vj (inside : Lib.Maps.ZMap.t Nat) (ofs : Z) (f : Nat → Nat) :
    ∀ (n s : Nat) (z : Z), intOfZ z = intOfZ ofs + s →
      (∀ i, s ≤ i → i < s + n → f i = Lib.Maps.ZMap.get (zOfInt (intOfZ ofs + i)) inside) →
      validate_jumptable inside ((List.range' s n).map f) z = true
  | 0, _, _, _, _ => rfl
  | n + 1, s, z, hz, hf => by
      simp only [List.range'_succ, List.map_cons, validate_jumptable, Bool.and_eq_true, eqb_iff,
        decide_eq_true_eq]
      refine ⟨?_, vj inside ofs f n (s + 1) _ (by simp [hz]; omega)
        fun i h1 h2 => hf i (by omega) (by omega)⟩
      rw [hf s (Nat.le_refl _) (by omega), ← hz, zOfInt_intOfZ]

def tins (targets : Std.HashMap Int Nat) (c : Z × Nat) : Std.HashMap Int Nat :=
  targets.insert (intOfZ c.1) c.2

theorem tins_get (x : Int) : ∀ (l : List (Z × Nat)) (m : Std.HashMap Int Nat), (keys l).Nodup →
    (l.foldl tins m).get? x = (lk x l).or (m.get? x)
  | [], m, _ => by simp [lk]
  | (k, t) :: l, m, hn => by
      simp only [keys_cons, List.nodup_cons] at hn
      rw [List.foldl_cons, tins_get x l _ hn.2]
      simp only [tins, Std.HashMap.get?_insert, beq_iff_eq, lk]
      by_cases hx : intOfZ k = x
      · subst hx; simp [lk_none hn.1]
      · simp [hx]

theorem intOfZ_int_modulus : intOfZ Lib.Integers.Int.modulus = 4294967296 := by decide

theorem lk_sub_keys {cs vc : List (Z × Nat)} (hl : ∀ x, lk x cs = lk x vc)
    (hr : ∀ p ∈ vc, 0 ≤ intOfZ p.1 ∧ intOfZ p.1 < intOfZ modulus) :
    ∀ x ∈ keys cs, 0 ≤ x ∧ x < intOfZ modulus := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_keys_lk hx
  rw [hl] at ha
  obtain ⟨k, hm, rfl⟩ := lk_mem ha
  exact hr _ hm

/-- The prototype switch compiler's trees pass Selection's validation. -/
theorem compileSwitch_valid (cases : table)
    (hrange : ∀ p ∈ cases, 0 ≤ intOfZ p.1 ∧ intOfZ p.1 < intOfZ modulus)
    (hmod : 2 ^ 30 ≤ intOfZ modulus) :
    validate_switch modulus dfl cases (compileSwitch modulus dfl cases) = true := by
  obtain ⟨hsrt, hlk⟩ := sorted_props cases
  unfold validate_switch compileSwitch
  dsimp only
  have hcs : (normalizeSwitch cases).mergeSort
      (fun left right => decide (intOfZ left.1 ≤ intOfZ right.1)) =
      (normalizeSwitch cases).mergeSort sortLe := rfl
  rw [hcs]
  generalize (normalizeSwitch cases).mergeSort sortLe = cs at hsrt hlk ⊢
  have hr := lk_sub_keys modulus hlk hrange
  split
  · rename_i mn a mx b hh hlast
    obtain ⟨rest, rfl⟩ : ∃ rest, cs = (mn, a) :: rest := by
      cases cs with
      | nil => cases hh
      | cons q rest => cases hh; exact ⟨rest, rfl⟩
    obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hlast
    have hlo : ∀ y ∈ keys ((mn, a) :: rest), intOfZ mn ≤ y := by
      intro y hy
      simp only [Sorted, keys_cons, List.pairwise_cons] at hsrt
      simp only [keys_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Int.le_refl _
      · exact Int.le_of_lt (hsrt.1 y hy)
    have hhi : ∀ y ∈ keys ((mn, a) :: rest), y ≤ intOfZ mx := by
      intro y hy
      have hs' := hsrt
      unfold Sorted at hs'
      rw [hinit, keys_append, List.pairwise_append] at hs'
      rw [hinit, keys_append] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Int.le_of_lt (hs'.2.2 y hy _ (by simp))
      · simp at hy; omega
    have hmn := hr (intOfZ mn) (by simp)
    have hmx := hr (intOfZ mx) (by rw [hinit]; simp)
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨-, hspan⟩, -⟩, hsmall⟩ := hcond
      obtain ⟨hsb1, hsb2⟩ := split_between_lk modulus dfl mn
        (zOfInt (intOfZ mx - intOfZ mn + 1)) cases (fun p hp => by
          have hk : intOfZ p.1 ∈ keys ((mn, a) :: rest) := by
            obtain ⟨c, hc⟩ := mem_keys_lk (x := intOfZ p.1) (l := cases)
              (List.mem_map.mpr ⟨_, hp, rfl⟩)
            rw [← hlk] at hc
            exact lk_some hc
          have h1 := hlo _ hk
          have h2 := hhi _ hk
          rw [ZArith.BinInt.Z.mod_small _ _ ⟨by show intOfZ Z0 ≤ _; simp; omega,
            by show intOfZ _ < intOfZ _; simp; omega⟩]
          simp [intOfZ_zOfInt]; omega)
      obtain ⟨ins, out, hs⟩ : ∃ ins out, split_between modulus dfl mn
          (zOfInt (intOfZ mx - intOfZ mn + 1)) cases = (ins, out) := ⟨_, _, rfl⟩
      rw [hs] at hsb1 hsb2
      simp only at hsb1 hsb2
      subst hsb1
      simp only [validate, bos_zle, bos_zlt, iZ0, hs, Bool.and_eq_true, decide_eq_true_eq,
        intOfZ_zOfInt, intOfZ_list_length_z, List.length_map, List.length_range,
        intOfZ_int_modulus, iadd, eqb_iff]
      refine ⟨by apply decide_eq_true; omega, by omega, by omega, by omega, by omega,
        by omega, by omega, ?_⟩
      rw [List.range_eq_range']
      refine ⟨vj ins mn _ _ 0 mn (by simp) fun i _ hi => ?_, trivial⟩
      have e := hsb2 (zOfInt (intOfZ mn + i))
      simp only [intOfZ_zOfInt] at e
      refine Eq.trans ?_ e.symm
      change ((((mn, a) :: rest).foldl tins ∅).get? _).getD dfl = _
      rw [tins_get _ _ _ (sorted_nodup hsrt), hlk]
      simp
    · exact tree_valid modulus dfl _ _ cases _ _ 0 (intOfZ modulus) hsrt (fun x => (hlk x).symm)
        (fun x hx => ⟨by have := hr x hx; simp only [iZ0]; omega,
          by have := hr x hx; simp only [isub, iZ1]; omega⟩)
        (by simp) (by simp only [isub, iZ1]; omega) (by simp) (by simp only [isub, iZ1]; omega)
  · rename_i hno
    have : cs = [] := by
      cases cs with
      | nil => rfl
      | cons q rest =>
          exfalso
          obtain ⟨y, hy⟩ : ∃ y, (q :: rest).getLast? = some y :=
            ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil q rest)⟩
          exact hno q.1 q.2 y.1 y.2 rfl hy
    subst this
    exact leaf_empty modulus dfl (fun x => by rw [← hlk]; rfl) _ _

theorem intOfZ_int64_modulus : intOfZ Lib.Integers.Int64.modulus = 18446744073709551616 := by
  decide

/-- Selection's switch validation succeeds on the prototype oracle for 32- and
64-bit switches whose case keys are in range. -/
theorem selectionFor_validates (configuration : Config.CompilerConfig) (m : Z) (dfl : Nat)
    (cases : table) (hm : m = Lib.Integers.Int.modulus ∨ m = Lib.Integers.Int64.modulus)
    (hrange : ∀ p ∈ cases, 0 ≤ intOfZ p.1 ∧ intOfZ p.1 < intOfZ m) :
    validate_switch m dfl cases
      (Backend.Selection.compile_switch (selectionFor configuration) m dfl cases) = true :=
  compileSwitch_valid m dfl cases hrange (by
    rcases hm with rfl | rfl
    · rw [intOfZ_int_modulus]; decide
    · rw [intOfZ_int64_modulus]; decide)

/-! ## From the source to Selection -/

open Cfrontend.ClightTy (SwKeys modOf)
open Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open Lib.IEEE754_extra (Bexact_inverse_certificate)

/-- `sel_stmt` with the prototype oracle succeeds on a switch whose case keys lie in
`[0, modulus)`: the `validate_switch` failure is unreachable. -/
theorem sel_switch_ok
    [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [Bexact_inverse_certificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [Bexact_inverse_certificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [Backend.SplitLong.helper_functions]
    (configuration cfg : Config.CompilerConfig) (dm ki env) (isLong : Bool) (e)
    (cases : List (Z × Nat)) (dfl : Nat) (k)
    (h : ∀ p ∈ cases, 0 ≤ intOfZ p.1 ∧ intOfZ p.1 < intOfZ (modOf isLong)) :
    ∃ s', Backend.Selection.sel_stmt cfg (selectionFor configuration) dm ki env
      (.Sswitch isLong e cases dfl) k = .OK s' := by
  cases isLong
  · simp only [Backend.Selection.sel_stmt,
      selectionFor_validates configuration _ dfl cases (Or.inl rfl) h, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [Backend.Selection.sel_stmt,
      selectionFor_validates configuration _ dfl cases (Or.inr rfl) h, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- Every switch of a Cminor statement passes Selection's `validate_switch` with
oracle `oracle`. -/
def SwValid (oracle : Backend.Selection.SelectionOracle) : Backend.Cminor.stmt → Prop
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => SwValid oracle s1 ∧ SwValid oracle s2
  | .Sloop s | .Sblock s | .Slabel _ s => SwValid oracle s
  | .Sswitch isLong _ cases dfl =>
      validate_switch (modOf isLong) dfl cases
        (Backend.Selection.compile_switch oracle (modOf isLong) dfl cases) = true
  | _ => True

theorem swValid_of_keys (configuration : Config.CompilerConfig) :
    ∀ s : Backend.Cminor.stmt, SwKeys s → SwValid (selectionFor configuration) s
  | .Sseq s1 s2, h | .Sifthenelse _ s1 s2, h =>
      ⟨swValid_of_keys configuration s1 h.1, swValid_of_keys configuration s2 h.2⟩
  | .Sloop s, h | .Sblock s, h | .Slabel _ s, h => swValid_of_keys configuration s h
  | .Sswitch isLong _ cases dfl, h =>
      selectionFor_validates configuration _ dfl cases
        (by cases isLong <;> simp [modOf]) h
  | .Sskip, _ | .Sassign .., _ | .Sstore .., _ | .Scall .., _ | .Stailcall .., _
  | .Sbuiltin .., _ | .Sexit _, _ | .Sreturn _, _ | .Sgoto _, _ => trivial

section SelStmt

variable [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [Bexact_inverse_certificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [Bexact_inverse_certificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [Backend.SplitLong.helper_functions]

/-- `sel_stmt`'s only failures are the two `validate_switch` checks: on a statement
whose switches validate, it succeeds, for any oracle. -/
theorem sel_stmt_succeeds (cfg : Config.CompilerConfig) (oracle) (dm ki env) :
    ∀ (s : Backend.Cminor.stmt) (k), SwValid oracle s →
      ∃ s', Backend.Selection.sel_stmt cfg oracle dm ki env s k = .OK s'
  | .Sskip, _, _ | .Sassign .., _, _ | .Sstore .., _, _ | .Scall .., _, _
  | .Stailcall .., _, _ | .Sbuiltin .., _, _ | .Sexit _, _, _ | .Sreturn none, _, _
  | .Sreturn (some _), _, _ | .Sgoto _, _, _ => by
      simp only [Backend.Selection.sel_stmt]
      first
        | exact ⟨_, rfl⟩
        | (split <;> exact ⟨_, rfl⟩)
  | .Sseq s1 s2, k, h => by
      obtain ⟨s2', h2⟩ := sel_stmt_succeeds cfg oracle dm ki env s2 k h.2
      obtain ⟨s1', h1⟩ := sel_stmt_succeeds cfg oracle dm ki env s1 s2' h.1
      simp only [Backend.Selection.sel_stmt, h2, h1]
      exact ⟨_, rfl⟩
  | .Sifthenelse e s1 s2, k, h => by
      obtain ⟨s1', h1⟩ := sel_stmt_succeeds cfg oracle dm ki env s1 k h.1
      obtain ⟨s2', h2⟩ := sel_stmt_succeeds cfg oracle dm ki env s2 k h.2
      simp only [Backend.Selection.sel_stmt, h1, h2]
      split <;> exact ⟨_, rfl⟩
  | .Sloop s, k, h => by
      obtain ⟨s', h1⟩ := sel_stmt_succeeds cfg oracle dm ki env s .Sskip h
      simp only [Backend.Selection.sel_stmt, h1]
      exact ⟨_, rfl⟩
  | .Sblock s, k, h => by
      obtain ⟨s', h1⟩ := sel_stmt_succeeds cfg oracle dm ki env s k h
      simp only [Backend.Selection.sel_stmt, h1]
      exact ⟨_, rfl⟩
  | .Slabel l s, k, h => by
      obtain ⟨s', h1⟩ := sel_stmt_succeeds cfg oracle dm ki env s k h
      simp only [Backend.Selection.sel_stmt, h1]
      exact ⟨_, rfl⟩
  | .Sswitch isLong e cases dfl, k, h => by
      cases isLong
      · simp only [Backend.Selection.sel_stmt]
        rw [ite_eq_left_of_eq_true _ _ (by simpa [SwValid, modOf] using h)]
        exact ⟨_, rfl⟩
      · simp only [Backend.Selection.sel_stmt]
        rw [ite_eq_left_of_eq_true _ _ (by simpa [SwValid, modOf] using h)]
        exact ⟨_, rfl⟩

end SelStmt

/-- On the Cminor program the frontend produces from a CompCert C program that
passes the source checks, every switch passes Selection's `validate_switch`
with the prototype oracle. -/
theorem frontend_switches_valid (configuration : Config.CompilerConfig) {ctx cfg}
    {p : Cfrontend.Csyntax.program} {p1 p2 : Cfrontend.Clight.program}
    {q : Cfrontend.Csharpminor.program} {r : Backend.Cminor.program}
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (e0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p1)
    (e1 : Cfrontend.SimplLocals.transf_program cfg p1 = .OK p2)
    (e2 : Cfrontend.Cshmgen.transl_program p2 = .OK q)
    (e3 : Cfrontend.Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Common.AST.globdef.Gfun (Common.AST.Internal g)) ∈ r.prog_defs →
      SwValid (selectionFor configuration) g.fn_body := fun i g hm =>
  swValid_of_keys configuration _
    (Cfrontend.CsyntaxTy.cminor_switch_keys hok hty hfi e0 e1 e2 e3 i g hm)

end CompCert4Lean.Prototype.SwitchValid
