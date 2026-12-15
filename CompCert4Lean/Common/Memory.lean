import CompCert4Lean.Common.Memdata
import CompCert4Lean.Common.Memtype
import CompCert4Lean.Lib.Intv
import CompCert4Lean.Lib.Maps
import CompCert4Lean.Lib.FloatsTheory

/-!
# Concrete memory states

Definition-bearing translation of CompCert's `common/Memory.v`.  Proofs assigned
to later proof migration are exposed as transparent proposition descriptors.
-/

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Integers

private abbrev Sumbool := CompCert4Lean.Foundation.Logic.Support.Sumbool
private abbrev block := positive
private abbrev val := CompCert4Lean.Common.Values.val
private abbrev meminj := CompCert4Lean.Common.Values.Val.meminj
private abbrev z0 : Z := .Z0
private abbrev z1 : Z := .Zpos .xH
private abbrev zAdd := ZArith.BinInt.Z.add
private abbrev zSub := ZArith.BinInt.Z.sub
private abbrev zMul := ZArith.BinInt.Z.mul
private abbrev zLe := ZArith.BinInt.Z.le
private abbrev zLt := ZArith.BinInt.Z.lt
private abbrev zLeb := ZArith.BinInt.Z.leb
private abbrev zLtb := ZArith.BinInt.Z.ltb
private abbrev zOfNat := ZArith.BinInt.Z.of_nat
private abbrev zToNat := ZArith.BinInt.Z.to_nat
private abbrev zDivide := ZArith.BinInt.Z.divide
private abbrev posSucc := PArith.BinPos.Pos.succ
private abbrev posLt := PArith.BinPos.Pos.lt

private theorem intOfZ_add_one (x : Z) :
    intOfZ (zAdd x z1) = intOfZ x + 1 := by
  change intOfZ (ZArith.BinInt.Z.add x z1) = intOfZ x + 1
  change intOfZ (zOfInt (intOfZ x + intOfZ z1)) = intOfZ x + 1
  rw [intOfZ_zOfInt]
  rfl

private def boolOfSumbool {P Q : Prop} (d : Sumbool P Q) : Bool :=
  match d with
  | .left _ => true
  | .right _ => false

private theorem ptreeGetSet0Same {A : Type} (i : positive) (x : A) :
    PTree.get' i (PTree.set0 i x) = some x := by
  induction i <;> simp [PTree.get', PTree.set0, *]

private theorem ptreeGetSet'Same {A : Type} (i : positive) (x : A) (m : PTree.tree' A) :
    PTree.get' i (PTree.set' i x m) = some x := by
  induction i generalizing m <;> cases m <;>
    simp [PTree.get', PTree.set', ptreeGetSet0Same, *]

private theorem ptreeGetSetSame {A : Type} (i : positive) (x : A) (m : PTree.t A) :
    PTree.get i (PTree.set i x m) = some x := by
  cases m <;> simp [PTree.get, PTree.set, ptreeGetSet0Same, ptreeGetSet'Same]

private theorem ptreeGetSet0Other {A : Type} (i j : positive) (x : A) (h : i ≠ j) :
    PTree.get' i (PTree.set0 j x) = none := by
  induction j generalizing i with
  | xH => cases i <;> simp_all [PTree.get', PTree.set0]
  | xI j ih => cases i <;> simp_all [PTree.get', PTree.set0]
  | xO j ih => cases i <;> simp_all [PTree.get', PTree.set0]

private theorem ptreeGetSet'Other {A : Type} (i j : positive) (x : A)
    (m : PTree.tree' A) (h : i ≠ j) :
    PTree.get' i (PTree.set' j x m) = PTree.get' i m := by
  induction j generalizing i m with
  | xH => cases i <;> cases m <;> simp_all [PTree.get', PTree.set']
  | xI j ih =>
      cases i <;> cases m <;>
        simp_all [PTree.get', PTree.set', ptreeGetSet0Other]
  | xO j ih =>
      cases i <;> cases m <;>
        simp_all [PTree.get', PTree.set', ptreeGetSet0Other]

private theorem ptreeGetSetOther {A : Type} (i j : positive) (x : A) (m : PTree.t A)
    (h : i ≠ j) : PTree.get i (PTree.set j x m) = PTree.get i m := by
  cases m <;>
    simp [PTree.get, PTree.set, ptreeGetSet0Other, ptreeGetSet'Other, h]

private theorem pmapGetInit {A : Type} (i : positive) (x : A) :
    PMap.get i (PMap.init x) = x := by
  simp [PMap.get, PMap.init, PTree.get, PTree.empty]

private theorem pmapGetSetSame {A : Type} (i : positive) (x : A) (m : PMap.t A) :
    PMap.get i (PMap.set i x m) = x := by
  simp [PMap.get, PMap.set, ptreeGetSetSame]

private theorem pmapGetSetOther {A : Type} (i j : positive) (x : A) (m : PMap.t A)
    (h : i ≠ j) : PMap.get i (PMap.set j x m) = PMap.get i m := by
  simp [PMap.get, PMap.set, ptreeGetSetOther, h]

private theorem pltSucc (b : positive) : Plt b (posSucc b) := by
  induction b with
  | xH =>
      change 1 < 2
      omega
  | xI b ih =>
      change PArith.BinPos.Pos.to_nat b <
        PArith.BinPos.Pos.to_nat (posSucc b) at ih
      change 2 * PArith.BinPos.Pos.to_nat b + 1 <
        2 * PArith.BinPos.Pos.to_nat (posSucc b)
      omega
  | xO b ih =>
      change 2 * PArith.BinPos.Pos.to_nat b <
        2 * PArith.BinPos.Pos.to_nat b + 1
      omega

namespace Mem

def perm_order' (po : Option permission) (p : permission) : Prop :=
  match po with
  | some p' => perm_order p' p
  | none => False

def perm_order_dec : ∀ p1 p2, Sumbool (perm_order p1 p2) (¬ perm_order p1 p2)
  | Freeable, p => .left (perm_F_any p)
  | Writable, Freeable => .right (by intro h; cases h)
  | Writable, Writable => .left (perm_refl Writable)
  | Writable, Readable => .left perm_W_R
  | Writable, Memtype.Nonempty => .left (perm_any_N Writable)
  | Readable, Freeable => .right (by intro h; cases h)
  | Readable, Writable => .right (by intro h; cases h)
  | Readable, Readable => .left (perm_refl Readable)
  | Readable, Memtype.Nonempty => .left (perm_any_N Readable)
  | Memtype.Nonempty, Freeable => .right (by intro h; cases h)
  | Memtype.Nonempty, Writable => .right (by intro h; cases h)
  | Memtype.Nonempty, Readable => .right (by intro h; cases h)
  | Memtype.Nonempty, Memtype.Nonempty => .left (perm_refl Memtype.Nonempty)

def perm_order'_dec : ∀ op p, Sumbool (perm_order' op p) (¬ perm_order' op p)
  | some p', p => perm_order_dec p' p
  | none, _ => .right (by intro h; exact h)

def perm_order'' (po1 po2 : Option permission) : Prop :=
  match po1, po2 with
  | some p1, some p2 => perm_order p1 p2
  | _, none => True
  | none, some _ => False

structure mem' : Type where
  mem_contents : PMap.t (ZMap.t memval)
  mem_access : PMap.t (Z → perm_kind → Option permission)
  nextblock : block
  access_max : ∀ b ofs,
    perm_order'' ((PMap.get b mem_access) ofs Max) ((PMap.get b mem_access) ofs Cur)
  nextblock_noaccess : ∀ b ofs k,
    ¬ Plt b nextblock → (PMap.get b mem_access) ofs k = none
  contents_default : ∀ b, (PMap.get b mem_contents).1 = Undef

abbrev mem := mem'

export mem' (mem_contents mem_access nextblock access_max nextblock_noaccess contents_default)

def valid_block (m : mem) (b : block) : Prop :=
  Plt b m.nextblock

def perm (m : mem) (b : block) (ofs : Z) (k : perm_kind) (p : permission) : Prop :=
  perm_order' ((PMap.get b m.mem_access) ofs k) p

def perm_dec : ∀ m b ofs k p, Sumbool (perm m b ofs k p) (¬ perm m b ofs k p)
  | m, b, ofs, k, p => perm_order'_dec ((PMap.get b m.mem_access) ofs k) p

def range_perm (m : mem) (b : block) (lo hi : Z) (k : perm_kind)
    (p : permission) : Prop :=
  ∀ ofs, zLe lo ofs ∧ zLt ofs hi → perm m b ofs k p

private theorem range_perm_vacuous (m : mem) (b : block) (lo hi : Z)
    (k : perm_kind) (p : permission) (hge : zLe hi lo) :
    range_perm m b lo hi k p := by
  intro ofs hof
  change intOfZ hi ≤ intOfZ lo at hge
  change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi at hof
  exfalso
  omega

private theorem zToNat_sub_succ (lo hi : Z) (hlt : zLt lo hi) :
    zToNat (zSub hi (zAdd lo z1)) + 1 = zToNat (zSub hi lo) := by
  change intOfZ lo < intOfZ hi at hlt
  have hsub_next : intOfZ (zSub hi (zAdd lo z1)) =
      intOfZ hi - (intOfZ lo + 1) := by
    change intOfZ (zOfInt (intOfZ hi - intOfZ (zAdd lo z1))) =
      intOfZ hi - (intOfZ lo + 1)
    rw [intOfZ_zOfInt, intOfZ_add_one]
  have hsub : intOfZ (zSub hi lo) = intOfZ hi - intOfZ lo := by
    change intOfZ (zOfInt (intOfZ hi - intOfZ lo)) = intOfZ hi - intOfZ lo
    rw [intOfZ_zOfInt]
  change Int.toNat (intOfZ (zSub hi (zAdd lo z1))) + 1 =
    Int.toNat (intOfZ (zSub hi lo))
  rw [hsub_next, hsub]
  have hnonneg_next : 0 ≤ intOfZ hi - (intOfZ lo + 1) := by omega
  have hnonneg : 0 ≤ intOfZ hi - intOfZ lo := by omega
  have hn1 := Int.toNat_of_nonneg hnonneg_next
  have hn2 := Int.toNat_of_nonneg hnonneg
  change Int.toNat (intOfZ hi - (intOfZ lo + 1)) + 1 =
    Int.toNat (intOfZ hi - intOfZ lo)
  have hcast1 : (↑(Int.toNat (intOfZ hi - (intOfZ lo + 1))) : Int) =
      intOfZ hi - (intOfZ lo + 1) := hn1
  have hcast2 : (↑(Int.toNat (intOfZ hi - intOfZ lo)) : Int) =
      intOfZ hi - intOfZ lo := hn2
  omega

private def range_perm_dec_aux (m : mem) (b : block) (hi : Z) (k : perm_kind)
    (p : permission) (lo : Z) : (fuel : Nat) →
      zToNat (zSub hi lo) = fuel →
      Sumbool (range_perm m b lo hi k p) (¬ range_perm m b lo hi k p)
  | 0, hfuel =>
      match zlt lo hi with
      | .left hlt =>
          False.elim (by
            have hsub : intOfZ (zSub hi lo) = intOfZ hi - intOfZ lo := by
              change intOfZ (zOfInt (intOfZ hi - intOfZ lo)) = intOfZ hi - intOfZ lo
              rw [intOfZ_zOfInt]
            change Int.toNat (intOfZ (zSub hi lo)) = 0 at hfuel
            rw [hsub] at hfuel
            change intOfZ lo < intOfZ hi at hlt
            have hnonneg : 0 ≤ intOfZ hi - intOfZ lo := by omega
            have hcast := Int.toNat_of_nonneg hnonneg
            change Int.toNat (intOfZ hi - intOfZ lo) = 0 at hfuel
            omega)
      | .right hge => .left (range_perm_vacuous m b lo hi k p hge)
  | n + 1, hfuel =>
      match zlt lo hi with
      | .right hge => .left (range_perm_vacuous m b lo hi k p hge)
      | .left hlt =>
          match perm_dec m b lo k p with
          | .right hn =>
              .right (by
                intro hr
                apply hn
                exact hr lo ⟨by change intOfZ lo ≤ intOfZ lo; omega, hlt⟩)
          | .left hp =>
              have hnext : zToNat (zSub hi (zAdd lo z1)) = n := by
                have hs := zToNat_sub_succ lo hi hlt
                omega
              match range_perm_dec_aux m b hi k p (zAdd lo z1) n hnext with
              | .left hr =>
                  .left (by
                    intro ofs hof
                    change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi at hof
                    rcases hof with ⟨hoflo, hofhi⟩
                    by_cases heq : ofs = lo
                    · subst ofs
                      exact hp
                    · apply hr ofs
                      constructor
                      · change intOfZ (zAdd lo z1) ≤ intOfZ ofs
                        rw [intOfZ_add_one]
                        change intOfZ lo ≤ intOfZ ofs at hoflo
                        have hne : intOfZ ofs ≠ intOfZ lo := by
                          intro h
                          apply heq
                          exact intOfZ_injective h
                        omega
                      · exact hofhi)
              | .right hn =>
                  .right (by
                    intro hr
                    apply hn
                    intro ofs hof
                    rcases hof with ⟨hoflo, hofhi⟩
                    change intOfZ (zAdd lo z1) ≤ intOfZ ofs at hoflo
                    rw [intOfZ_add_one] at hoflo
                    change intOfZ ofs < intOfZ hi at hofhi
                    apply hr ofs
                    constructor
                    · change intOfZ lo ≤ intOfZ ofs
                      omega
                    · exact hofhi)

def range_perm_dec : ∀ m b lo hi k p,
    Sumbool (range_perm m b lo hi k p) (¬ range_perm m b lo hi k p) :=
  fun m b lo hi k p => range_perm_dec_aux m b hi k p lo (zToNat (zSub hi lo)) rfl

def valid_access (m : mem) (chunk : memory_chunk) (b : block) (ofs : Z)
    (p : permission) : Prop :=
  range_perm m b ofs (zAdd ofs (size_chunk chunk)) Cur p ∧
    zDivide (align_chunk chunk) ofs

private def zdivide_dec (a b : Z) : Sumbool (zDivide a b) (¬ zDivide a b) := by
  by_cases h : intOfZ b % intOfZ a = 0
  · left
    refine ⟨zOfInt (intOfZ b / intOfZ a), ?_⟩
    apply intOfZ_injective
    change intOfZ b = intOfZ
      (zOfInt (intOfZ a * intOfZ (zOfInt (intOfZ b / intOfZ a))))
    rw [intOfZ_zOfInt, intOfZ_zOfInt]
    exact (Int.mul_ediv_cancel_of_emod_eq_zero h).symm
  · right
    intro hd
    apply h
    apply (Int.dvd_iff_emod_eq_zero).mp
    rcases hd with ⟨q, hq⟩
    refine ⟨intOfZ q, ?_⟩
    have hq' := congrArg intOfZ hq
    change intOfZ b = intOfZ (zOfInt (intOfZ a * intOfZ q)) at hq'
    rw [intOfZ_zOfInt] at hq'
    exact hq'

def valid_access_dec : ∀ m chunk b ofs p,
    Sumbool (valid_access m chunk b ofs p) (¬ valid_access m chunk b ofs p) :=
  fun m chunk b ofs p =>
    match range_perm_dec m b ofs (zAdd ofs (size_chunk chunk)) Cur p with
    | .right hn => .right (by intro h; exact hn h.1)
    | .left hr =>
        match zdivide_dec (align_chunk chunk) ofs with
        | .left hd => .left ⟨hr, hd⟩
        | .right hd => .right (by intro h; exact hd h.2)

def valid_pointer (m : mem) (b : block) (ofs : Z) : Bool :=
  boolOfSumbool (perm_dec m b ofs Cur Nonempty)

def weak_valid_pointer (m : mem) (b : block) (ofs : Z) : Bool :=
  valid_pointer m b ofs || valid_pointer m b (zSub ofs z1)

def empty : mem :=
  { mem_contents := PMap.init (ZMap.init Undef)
    mem_access := PMap.init (fun _ _ => none)
    nextblock := .xH
    access_max := by
      intro b ofs
      rw [pmapGetInit]
      simp [perm_order'']
    nextblock_noaccess := by
      intro b ofs k _
      rw [pmapGetInit]
    contents_default := by
      intro b
      rw [pmapGetInit]
      rfl }

private def inRange (lo hi ofs : Z) : Bool :=
  zLeb lo ofs && zLtb ofs hi

def alloc (m : mem) (lo hi : Z) : mem × block :=
  let fresh := m.nextblock
  let newAccess : Z → perm_kind → Option permission :=
    fun ofs _ => if inRange lo hi ofs then some Freeable else none
  let m' : mem :=
    { mem_contents := PMap.set fresh (ZMap.init Undef) m.mem_contents
      mem_access := PMap.set fresh newAccess m.mem_access
      nextblock := posSucc fresh
      access_max := by
        intro b ofs
        by_cases h : b = fresh
        · subst b
          rw [pmapGetSetSame]
          simp only [newAccess]
          split
          · exact perm_refl Freeable
          · trivial
        · rw [pmapGetSetOther _ _ _ _ h]
          exact m.access_max b ofs
      nextblock_noaccess := by
        intro b ofs k hnot
        by_cases h : b = fresh
        · subst b
          exact False.elim (hnot (pltSucc fresh))
        · rw [pmapGetSetOther _ _ _ _ h]
          apply m.nextblock_noaccess
          intro hlt
          apply hnot
          exact Nat.lt_trans hlt (pltSucc fresh)
      contents_default := by
        intro b
        by_cases h : b = fresh
        · subst b
          rw [pmapGetSetSame]
          rfl
        · rw [pmapGetSetOther _ _ _ _ h]
          exact m.contents_default b }
  (m', fresh)

def unchecked_free (m : mem) (b : block) (lo hi : Z) : mem :=
  let oldAccess := PMap.get b m.mem_access
  let newAccess : Z → perm_kind → Option permission :=
    fun ofs k => if inRange lo hi ofs then none else oldAccess ofs k
  { mem_contents := m.mem_contents
    mem_access := PMap.set b newAccess m.mem_access
    nextblock := m.nextblock
    access_max := by
      intro b' ofs
      by_cases h : b' = b
      · subst b'
        rw [pmapGetSetSame]
        simp only [newAccess]
        split
        · simp [perm_order'']
        · exact m.access_max b ofs
      · rw [pmapGetSetOther _ _ _ _ h]
        exact m.access_max b' ofs
    nextblock_noaccess := by
      intro b' ofs k hnot
      by_cases h : b' = b
      · subst b'
        rw [pmapGetSetSame]
        simp only [newAccess]
        split
        · rfl
        · exact m.nextblock_noaccess b ofs k hnot
      · rw [pmapGetSetOther _ _ _ _ h]
        exact m.nextblock_noaccess b' ofs k hnot
    contents_default := m.contents_default }

def free (m : mem) (b : block) (lo hi : Z) : Option mem :=
  if boolOfSumbool (range_perm_dec m b lo hi Cur Freeable) then
    some (unchecked_free m b lo hi)
  else
    none

def free_list : mem → List (block × Z × Z) → Option mem
  | m, [] => some m
  | m, (b, lo, hi) :: rest =>
      match free m b lo hi with
      | none => none
      | some m' => free_list m' rest

def getN : Nat → Z → ZMap.t memval → List memval
  | 0, _, _ => []
  | n + 1, p, c => ZMap.get p c :: getN n (zAdd p z1) c

def load (chunk : memory_chunk) (m : mem) (b : block) (ofs : Z) : Option val :=
  if boolOfSumbool (valid_access_dec m chunk b ofs Readable) then
    some (decode_val chunk (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents)))
  else
    none

def loadv (chunk : memory_chunk) (m : mem) (addr : val) : Option val :=
  match addr with
  | Vptr b ofs => load chunk m b (Ptrofs.unsigned ofs)
  | _ => none

def loadbytes (m : mem) (b : block) (ofs n : Z) : Option (List memval) :=
  if boolOfSumbool (range_perm_dec m b ofs (zAdd ofs n) Cur Readable) then
    some (getN (zToNat n) ofs (PMap.get b m.mem_contents))
  else
    none

def setN : List memval → Z → ZMap.t memval → ZMap.t memval
  | [], _, c => c
  | v :: rest, p, c => setN rest (zAdd p z1) (ZMap.set p v c)

private theorem setNDefault (vl : List memval) (p : Z) (c : ZMap.t memval) :
    (setN vl p c).1 = c.1 := by
  induction vl generalizing p c with
  | nil => rfl
  | cons v rest ih =>
      simpa [setN, ZMap.set, PMap.set] using ih (zAdd p z1) (ZMap.set p v c)

def store (chunk : memory_chunk) (m : mem) (b : block) (ofs : Z) (v : val) : Option mem :=
  if boolOfSumbool (valid_access_dec m chunk b ofs Writable) then
    let contents := setN (encode_val chunk v) ofs (PMap.get b m.mem_contents)
    some
      { mem_contents := PMap.set b contents m.mem_contents
        mem_access := m.mem_access
        nextblock := m.nextblock
        access_max := m.access_max
        nextblock_noaccess := m.nextblock_noaccess
        contents_default := by
          intro b'
          by_cases h : b' = b
          · subst b'
            rw [pmapGetSetSame]
            exact (setNDefault _ _ _).trans (m.contents_default b)
          · rw [pmapGetSetOther _ _ _ _ h]
            exact m.contents_default b' }
  else
    none

def storev (chunk : memory_chunk) (m : mem) (addr v : val) : Option mem :=
  match addr with
  | Vptr b ofs => store chunk m b (Ptrofs.unsigned ofs) v
  | _ => none

def storebytes (m : mem) (b : block) (ofs : Z) (bytes : List memval) : Option mem :=
  if boolOfSumbool (range_perm_dec m b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable) then
    let contents := setN bytes ofs (PMap.get b m.mem_contents)
    some
      { mem_contents := PMap.set b contents m.mem_contents
        mem_access := m.mem_access
        nextblock := m.nextblock
        access_max := m.access_max
        nextblock_noaccess := m.nextblock_noaccess
        contents_default := by
          intro b'
          by_cases h : b' = b
          · subst b'
            rw [pmapGetSetSame]
            exact (setNDefault _ _ _).trans (m.contents_default b)
          · rw [pmapGetSetOther _ _ _ _ h]
            exact m.contents_default b' }
  else
    none

def drop_perm (m : mem) (b : block) (lo hi : Z) (p : permission) : Option mem :=
  match range_perm_dec m b lo hi Cur Freeable with
  | .left hRange =>
    let oldAccess := PMap.get b m.mem_access
    let newAccess : Z → perm_kind → Option permission :=
      fun ofs k =>
        if inRange lo hi ofs then some p else oldAccess ofs k
    some
      { mem_contents := m.mem_contents
        mem_access := PMap.set b newAccess m.mem_access
        nextblock := m.nextblock
        access_max := by
          intro b' ofs
          by_cases h : b' = b
          · subst b'
            rw [pmapGetSetSame]
            simp only [newAccess]
            split
            · exact perm_refl p
            · exact m.access_max b ofs
          · rw [pmapGetSetOther _ _ _ _ h]
            exact m.access_max b' ofs
        nextblock_noaccess := by
          intro b' ofs k hnot
          by_cases h : b' = b
          · subst b'
            rw [pmapGetSetSame]
            simp only [newAccess]
            have oldNone := m.nextblock_noaccess b ofs k hnot
            change oldAccess ofs k = none at oldNone
            split <;> rename_i hIn
            · exfalso
              have hBounds : zLe lo ofs ∧ zLt ofs hi := by
                change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi
                simpa [inRange, ZArith.BinInt.Z.leb, ZArith.BinInt.Z.ltb] using hIn
              have hPerm := hRange ofs hBounds
              unfold perm at hPerm
              change perm_order' (oldAccess ofs Cur) Freeable at hPerm
              have oldCurNone := m.nextblock_noaccess b ofs Cur hnot
              change oldAccess ofs Cur = none at oldCurNone
              rw [oldCurNone] at hPerm
              exact hPerm
            · exact oldNone
          · rw [pmapGetSetOther _ _ _ _ h]
            exact m.nextblock_noaccess b' ofs k hnot
        contents_default := m.contents_default }
  | .right _ => none

def compat_pointer_chunks (chunk1 chunk2 : memory_chunk) : Prop :=
  match chunk1, chunk2 with
  | Mint32, Mint32 | Mint32, Many32 | Many32, Mint32 | Many32, Many32 => True
  | Mint64, Mint64 | Mint64, Many64 | Many64, Mint64 | Many64, Many64 => True
  | _, _ => False

structure mem_inj (f : meminj) (m1 m2 : mem) : Prop where
  mi_perm : ∀ b1 b2 delta ofs k p,
    f b1 = some (b2, delta) →
    perm m1 b1 ofs k p →
    perm m2 b2 (zAdd ofs delta) k p
  mi_align : ∀ b1 b2 delta chunk ofs p,
    f b1 = some (b2, delta) →
    range_perm m1 b1 ofs (zAdd ofs (size_chunk chunk)) Max p →
    zDivide (align_chunk chunk) delta
  mi_memval : ∀ b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    perm m1 b1 ofs Cur Readable →
    memval_inject f
      (ZMap.get ofs (PMap.get b1 m1.mem_contents))
      (ZMap.get (zAdd ofs delta) (PMap.get b2 m2.mem_contents))

export mem_inj (mi_perm mi_align mi_memval)

def meminj_no_overlap (f : meminj) (m : mem) : Prop :=
  ∀ b1 b1' delta1 b2 b2' delta2 ofs1 ofs2,
    b1 ≠ b2 →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    perm m b1 ofs1 Max Memtype.Nonempty →
    perm m b2 ofs2 Max Memtype.Nonempty →
    b1' ≠ b2' ∨ zAdd ofs1 delta1 ≠ zAdd ofs2 delta2

def inj_offset_aligned (delta size : Z) : Prop :=
  ∀ chunk, zLe (size_chunk chunk) size → zDivide (align_chunk chunk) delta

structure extends' (m1 m2 : mem) : Prop where
  mext_next : m1.nextblock = m2.nextblock
  mext_inj : mem_inj inject_id m1 m2
  mext_perm_inv : ∀ b ofs k p,
    perm m2 b ofs k p →
    perm m1 b ofs k p ∨ ¬ perm m1 b ofs Max Memtype.Nonempty

export extends' (mext_next mext_inj mext_perm_inv)

abbrev «extends» := extends'

structure inject' (f : meminj) (m1 m2 : mem) : Prop where
  mi_inj : mem_inj f m1 m2
  mi_freeblocks : ∀ b, ¬ valid_block m1 b → f b = none
  mi_mappedblocks : ∀ b b' delta,
    f b = some (b', delta) → valid_block m2 b'
  mi_no_overlap : meminj_no_overlap f m1
  mi_representable : ∀ b b' delta ofs,
    f b = some (b', delta) →
    (perm m1 b (Ptrofs.unsigned ofs) Max Memtype.Nonempty ∨
      perm m1 b (zSub (Ptrofs.unsigned ofs) z1) Max Memtype.Nonempty) →
    zLe z0 delta ∧
      zLe z0 (zAdd (Ptrofs.unsigned ofs) delta) ∧
      zLe (zAdd (Ptrofs.unsigned ofs) delta) Ptrofs.max_unsigned
  mi_perm_inv : ∀ b1 ofs b2 delta k p,
    f b1 = some (b2, delta) →
    perm m2 b2 (zAdd ofs delta) k p →
    perm m1 b1 ofs k p ∨ ¬ perm m1 b1 ofs Max Memtype.Nonempty

export inject' (mi_inj mi_freeblocks mi_mappedblocks mi_no_overlap mi_representable mi_perm_inv)

abbrev inject := inject'

def flat_inj (thr : block) : meminj :=
  fun b =>
    match plt b thr with
    | .left _ => some (b, z0)
    | .right _ => none

def inject_neutral (thr : block) (m : mem) : Prop :=
  mem_inj (flat_inj thr) m m

structure unchanged_on (P : block → Z → Prop) (m_before m_after : mem) : Prop where
  unchanged_on_nextblock : Ple m_before.nextblock m_after.nextblock
  unchanged_on_perm : ∀ b ofs k p,
    P b ofs → valid_block m_before b →
      (perm m_before b ofs k p ↔ perm m_after b ofs k p)
  unchanged_on_contents : ∀ b ofs,
    P b ofs → perm m_before b ofs Cur Readable →
      ZMap.get ofs (PMap.get b m_after.mem_contents) =
        ZMap.get ofs (PMap.get b m_before.mem_contents)

export unchanged_on (unchanged_on_nextblock unchanged_on_perm unchanged_on_contents)

/-! ## Exact statement descriptors for later proof migration -/

def mkmem_extStatement : Prop :=
  ∀ (cont1 cont2 : PMap.t (ZMap.t memval))
    (acc1 acc2 : PMap.t (Z → perm_kind → Option permission))
    (next1 next2 : block)
    (a1 : ∀ b ofs, perm_order'' ((PMap.get b acc1) ofs Max) ((PMap.get b acc1) ofs Cur))
    (a2 : ∀ b ofs, perm_order'' ((PMap.get b acc2) ofs Max) ((PMap.get b acc2) ofs Cur))
    (b1 : ∀ b ofs k, ¬ Plt b next1 → (PMap.get b acc1) ofs k = none)
    (b2 : ∀ b ofs k, ¬ Plt b next2 → (PMap.get b acc2) ofs k = none)
    (c1 : ∀ b, (PMap.get b cont1).1 = Undef)
    (c2 : ∀ b, (PMap.get b cont2).1 = Undef),
    cont1 = cont2 → acc1 = acc2 → next1 = next2 →
      mem'.mk cont1 acc1 next1 a1 b1 c1 = mem'.mk cont2 acc2 next2 a2 b2 c2

def valid_not_valid_diffStatement : Prop :=
  ∀ m b b', valid_block m b → ¬ valid_block m b' → b ≠ b'

def perm_impliesStatement : Prop :=
  ∀ m b ofs k p1 p2,
    perm m b ofs k p1 → perm_order p1 p2 → perm m b ofs k p2

def perm_cur_maxStatement : Prop :=
  ∀ m b ofs p, perm m b ofs Cur p → perm m b ofs Max p

def perm_curStatement : Prop :=
  ∀ m b ofs k p, perm m b ofs Cur p → perm m b ofs k p

def perm_maxStatement : Prop :=
  ∀ m b ofs k p, perm m b ofs k p → perm m b ofs Max p

def perm_valid_blockStatement : Prop :=
  ∀ m b ofs k p, perm m b ofs k p → valid_block m b

def perm_order_decStatement : Type :=
  ∀ p1 p2, Sumbool (perm_order p1 p2) (¬ perm_order p1 p2)

def perm_order'_decStatement : Type :=
  ∀ op p, Sumbool (perm_order' op p) (¬ perm_order' op p)

def perm_decStatement : Type :=
  ∀ m b ofs k p, Sumbool (perm m b ofs k p) (¬ perm m b ofs k p)

def range_perm_impliesStatement : Prop :=
  ∀ m b lo hi k p1 p2,
    range_perm m b lo hi k p1 → perm_order p1 p2 → range_perm m b lo hi k p2

def range_perm_maxStatement : Prop :=
  ∀ m b lo hi k p,
    range_perm m b lo hi k p → range_perm m b lo hi Max p

def range_perm_decStatement : Type :=
  ∀ m b lo hi k p,
    Sumbool (range_perm m b lo hi k p) (¬ range_perm m b lo hi k p)

def valid_access_impliesStatement : Prop :=
  ∀ m chunk b ofs p1 p2,
    valid_access m chunk b ofs p1 → perm_order p1 p2 → valid_access m chunk b ofs p2

def valid_access_compatStatement : Prop :=
  ∀ m chunk1 chunk2 b ofs p,
    size_chunk chunk1 = size_chunk chunk2 →
    zLe (align_chunk chunk2) (align_chunk chunk1) →
    valid_access m chunk1 b ofs p →
    valid_access m chunk2 b ofs p

def valid_access_decStatement : Type :=
  ∀ m chunk b ofs p,
    Sumbool (valid_access m chunk b ofs p) (¬ valid_access m chunk b ofs p)

def valid_pointer_nonempty_permStatement : Prop :=
  ∀ m b ofs,
    valid_pointer m b ofs = true ↔ perm m b ofs Cur Memtype.Nonempty

def valid_pointer_valid_accessStatement : Prop :=
  ∀ m b ofs,
    valid_pointer m b ofs = true ↔ valid_access m Mint8unsigned b ofs Memtype.Nonempty

def weak_valid_pointer_specStatement : Prop :=
  ∀ m b ofs,
    weak_valid_pointer m b ofs = true ↔
      valid_pointer m b ofs = true ∨ valid_pointer m b (zSub ofs z1) = true

def valid_pointer_impliesStatement : Prop :=
  ∀ m b ofs,
    valid_pointer m b ofs = true → weak_valid_pointer m b ofs = true

def setN_otherStatement : Prop :=
  ∀ vl c p q,
    (∀ r, zLe p r ∧ zLt r (zAdd p (zOfNat vl.length)) → r ≠ q) →
      ZMap.get q (setN vl p c) = ZMap.get q c

def setN_outsideStatement : Prop :=
  ∀ vl c p q,
    zLt q p ∨ zLe (zAdd p (zOfNat vl.length)) q →
      ZMap.get q (setN vl p c) = ZMap.get q c

def getN_setN_sameStatement : Prop :=
  ∀ vl p c, getN vl.length p (setN vl p c) = vl

def getN_extenStatement : Prop :=
  ∀ c1 c2 n p,
    (∀ i, zLe p i ∧ zLt i (zAdd p (zOfNat n)) → ZMap.get i c1 = ZMap.get i c2) →
      getN n p c1 = getN n p c2

def getN_setN_disjointStatement : Prop :=
  ∀ vl q c n p,
    CompCert4Lean.Lib.Intv.disjoint (p, zAdd p (zOfNat n))
      (q, zAdd q (zOfNat vl.length)) →
      getN n p (setN vl q c) = getN n p c

def getN_setN_outsideStatement : Prop :=
  ∀ vl q c n p,
    zLe (zAdd p (zOfNat n)) q ∨ zLe (zAdd q (zOfNat vl.length)) p →
      getN n p (setN vl q c) = getN n p c

def setN_defaultStatement : Prop :=
  ∀ vl q c, (setN vl q c).1 = c.1

def nextblock_emptyStatement : Prop :=
  empty.nextblock = .xH

def valid_access_loadStatement : Prop :=
  ∀ m chunk b ofs,
    valid_access m chunk b ofs Readable → ∃ v, load chunk m b ofs = some v

def load_valid_accessStatement : Prop :=
  ∀ m chunk b ofs v,
    load chunk m b ofs = some v → valid_access m chunk b ofs Readable

def load_resultStatement : Prop :=
  ∀ chunk m b ofs v,
    load chunk m b ofs = some v →
      v = decode_val chunk (getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents))

def load_typeStatement : Prop :=
  ∀ m chunk b ofs v,
    load chunk m b ofs = some v → Val.has_type v (type_of_chunk chunk)

def load_xtypeStatement : Prop :=
  ∀ m chunk b ofs v,
    load chunk m b ofs = some v → Val.has_rettype v (xtype_of_chunk chunk)

def load_castStatement : Prop :=
  ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
      match chunk with
      | Mbool => v = Val.norm_bool v
      | Mint8signed => v = Val.sign_ext (zOfNat 8) v
      | Mint8unsigned => v = Val.zero_ext (zOfNat 8) v
      | Mint16signed => v = Val.sign_ext (zOfNat 16) v
      | Mint16unsigned => v = Val.zero_ext (zOfNat 16) v
      | _ => True

def load_bool_int8_unsignedStatement : Prop :=
  ∀ m b ofs,
    load Mbool m b ofs = option_map Val.norm_bool (load Mint8unsigned m b ofs)

def loadbytes_range_permStatement : Prop :=
  ∀ m b ofs len bytes,
    loadbytes m b ofs len = some bytes →
      range_perm m b ofs (zAdd ofs len) Cur Readable

def loadbytes_loadStatement : Prop :=
  ∀ chunk m b ofs bytes,
    loadbytes m b ofs (size_chunk chunk) = some bytes →
    zDivide (align_chunk chunk) ofs →
    load chunk m b ofs = some (decode_val chunk bytes)

def load_loadbytesStatement : Prop :=
  ∀ chunk m b ofs v,
    load chunk m b ofs = some v →
      ∃ bytes, loadbytes m b ofs (size_chunk chunk) = some bytes ∧
        v = decode_val chunk bytes

def getN_lengthStatement : Prop :=
  ∀ c n p, (getN n p c).length = n

def loadbytes_lengthStatement : Prop :=
  ∀ m b ofs n bytes,
    loadbytes m b ofs n = some bytes → bytes.length = zToNat n

def loadbytes_emptyStatement : Prop :=
  ∀ m b ofs n, zLe n z0 → loadbytes m b ofs n = some []

def getN_concatStatement : Prop :=
  ∀ c n1 n2 p,
    getN (n1 + n2) p c = getN n1 p c ++ getN n2 (zAdd p (zOfNat n1)) c

def loadbytes_concatStatement : Prop :=
  ∀ m b ofs n1 n2 bytes1 bytes2,
    loadbytes m b ofs n1 = some bytes1 →
    loadbytes m b (zAdd ofs n1) n2 = some bytes2 →
    zLe z0 n1 → zLe z0 n2 →
    loadbytes m b ofs (zAdd n1 n2) = some (bytes1 ++ bytes2)

def loadbytes_splitStatement : Prop :=
  ∀ m b ofs n1 n2 bytes,
    loadbytes m b ofs (zAdd n1 n2) = some bytes →
    zLe z0 n1 → zLe z0 n2 →
    ∃ bytes1 bytes2,
      loadbytes m b ofs n1 = some bytes1 ∧
      loadbytes m b (zAdd ofs n1) n2 = some bytes2 ∧
      bytes = bytes1 ++ bytes2

def load_int64_splitStatement : Prop :=
  ∀ m b ofs v,
    load Mint64 m b ofs = some v →
    CompCert4Lean.X86_64.Archi.ptr64 = false →
    ∃ v1 v2,
      load Mint32 m b ofs =
        some (if CompCert4Lean.X86_64.Archi.big_endian then v1 else v2) ∧
      load Mint32 m b (zAdd ofs (zOfNat 4)) =
        some (if CompCert4Lean.X86_64.Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2)

def addressing_int64_splitStatement : Prop :=
  ∀ i : Ptrofs.int,
    CompCert4Lean.X86_64.Archi.ptr64 = false →
    zDivide (zOfNat 8) (Ptrofs.unsigned i) →
    Ptrofs.unsigned (Ptrofs.add i
      (Ptrofs.of_int (CompCert4Lean.Lib.Integers.Int.repr (zOfNat 4)))) =
      zAdd (Ptrofs.unsigned i) (zOfNat 4)

def loadv_int64_splitStatement : Prop :=
  ∀ m a v,
    loadv Mint64 m a = some v →
    CompCert4Lean.X86_64.Archi.ptr64 = false →
    ∃ v1 v2,
      loadv Mint32 m a =
        some (if CompCert4Lean.X86_64.Archi.big_endian then v1 else v2) ∧
      loadv Mint32 m (Val.add a
        (Vint (CompCert4Lean.Lib.Integers.Int.repr (zOfNat 4)))) =
        some (if CompCert4Lean.X86_64.Archi.big_endian then v2 else v1) ∧
      Val.lessdef v (Val.longofwords v1 v2)

def valid_access_storeStatement :=
  ∀ m1 chunk b ofs v,
    valid_access m1 chunk b ofs Writable →
      Subtype (fun m2 : mem => store chunk m1 b ofs v = some m2)

def store_accessStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 → m2.mem_access = m1.mem_access

def store_mem_contentsStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
      m2.mem_contents =
        PMap.set b (setN (encode_val chunk v) ofs (PMap.get b m1.mem_contents))
          m1.mem_contents

def perm_store_1Statement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ b' ofs' k p, perm m1 b' ofs' k p → perm m2 b' ofs' k p

def perm_store_2Statement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ b' ofs' k p, perm m2 b' ofs' k p → perm m1 b' ofs' k p

def nextblock_storeStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 → m2.nextblock = m1.nextblock

def store_valid_block_1Statement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ b', valid_block m1 b' → valid_block m2 b'

def store_valid_access_1Statement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ chunk' b' ofs' p,
      valid_access m1 chunk' b' ofs' p → valid_access m2 chunk' b' ofs' p

def store_valid_access_3Statement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 → valid_access m1 chunk b ofs Writable

def load_store_similarStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ chunk',
      size_chunk chunk' = size_chunk chunk →
      zLe (align_chunk chunk') (align_chunk chunk) →
      ∃ v', load chunk' m2 b ofs = some v' ∧
        decode_encode_val v chunk chunk' v'

def load_store_similar_2Statement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ chunk',
      size_chunk chunk' = size_chunk chunk →
      zLe (align_chunk chunk') (align_chunk chunk) →
      type_of_chunk chunk' = type_of_chunk chunk →
      load chunk' m2 b ofs = some (Val.load_result chunk' v)

def load_store_sameStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
      load chunk m2 b ofs = some (Val.load_result chunk v)

def load_store_otherStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ chunk' b' ofs',
      b' ≠ b ∨
      zLe (zAdd ofs' (size_chunk chunk')) ofs ∨
      zLe (zAdd ofs (size_chunk chunk)) ofs' →
      load chunk' m2 b' ofs' = load chunk' m1 b' ofs'

def loadbytes_store_sameStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
      loadbytes m2 b ofs (size_chunk chunk) = some (encode_val chunk v)

def loadbytes_store_otherStatement : Prop :=
  ∀ chunk m1 b ofs v m2,
    store chunk m1 b ofs v = some m2 →
    ∀ b' ofs' n,
      b' ≠ b ∨ zLe n z0 ∨
      zLe (zAdd ofs' n) ofs ∨
      zLe (zAdd ofs (size_chunk chunk)) ofs' →
      loadbytes m2 b' ofs' n = loadbytes m1 b' ofs' n

def setN_inStatement : Prop :=
  ∀ vl p q c,
    zLe p q ∧ zLt q (zAdd p (zOfNat vl.length)) →
      ZMap.get q (setN vl p c) ∈ vl

def getN_inStatement : Prop :=
  ∀ c q n p,
    zLe p q ∧ zLt q (zAdd p (zOfNat n)) → ZMap.get q c ∈ getN n p c

def load_store_overlapStatement : Prop :=
  ∀ chunk m1 b ofs v m2 chunk' ofs' v',
    store chunk m1 b ofs v = some m2 →
    load chunk' m2 b ofs' = some v' →
    zLt ofs (zAdd ofs' (size_chunk chunk')) →
    zLt ofs' (zAdd ofs (size_chunk chunk)) →
    ∃ mv1 mvl mv1' mvl',
      shape_encoding chunk v (mv1 :: mvl) ∧
      shape_decoding chunk' (mv1' :: mvl') v' ∧
      ((ofs' = ofs ∧ mv1' = mv1) ∨
       (zLt ofs ofs' ∧ mv1' ∈ mvl) ∨
       (zLt ofs' ofs ∧ mv1 ∈ mvl'))

def compat_pointer_chunks_trueStatement : Prop :=
  ∀ chunk1 chunk2,
    (chunk1 = Mint32 ∨ chunk1 = Many32 ∨ chunk1 = Mint64 ∨ chunk1 = Many64) →
    (chunk2 = Mint32 ∨ chunk2 = Many32 ∨ chunk2 = Mint64 ∨ chunk2 = Many64) →
    quantity_chunk chunk1 = quantity_chunk chunk2 →
    compat_pointer_chunks chunk1 chunk2

def load_pointer_storeStatement : Prop :=
  ∀ chunk m1 b ofs v m2 chunk' b' ofs' v_b v_o,
    store chunk m1 b ofs v = some m2 →
    load chunk' m2 b' ofs' = some (Vptr v_b v_o) →
    (v = Vptr v_b v_o ∧ compat_pointer_chunks chunk chunk' ∧ b' = b ∧ ofs' = ofs) ∨
    (b' ≠ b ∨
      zLe (zAdd ofs' (size_chunk chunk')) ofs ∨
      zLe (zAdd ofs (size_chunk chunk)) ofs')

def store_similar_chunksStatement : Prop :=
  ∀ chunk1 chunk2 v1 v2 m b ofs,
    encode_val chunk1 v1 = encode_val chunk2 v2 →
    align_chunk chunk1 = align_chunk chunk2 →
    store chunk1 m b ofs v1 = store chunk2 m b ofs v2

def store_bool_unsigned_8Statement : Prop :=
  ∀ m b ofs v, store Mbool m b ofs v = store Mint8unsigned m b ofs v

def store_signed_unsigned_8Statement : Prop :=
  ∀ m b ofs v, store Mint8signed m b ofs v = store Mint8unsigned m b ofs v

def store_signed_unsigned_16Statement : Prop :=
  ∀ m b ofs v, store Mint16signed m b ofs v = store Mint16unsigned m b ofs v

def range_perm_storebytesStatement :=
  ∀ m1 b ofs bytes,
    range_perm m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable →
      Subtype (fun m2 : mem => storebytes m1 b ofs bytes = some m2)

def storebytes_storeStatement : Prop :=
  ∀ m1 b ofs chunk v m2,
    storebytes m1 b ofs (encode_val chunk v) = some m2 →
    zDivide (align_chunk chunk) ofs →
    store chunk m1 b ofs v = some m2

def store_storebytesStatement : Prop :=
  ∀ m1 b ofs chunk v m2,
    store chunk m1 b ofs v = some m2 →
      storebytes m1 b ofs (encode_val chunk v) = some m2

def storebytes_accessStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 → m2.mem_access = m1.mem_access

def storebytes_mem_contentsStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
      m2.mem_contents =
        PMap.set b (setN bytes ofs (PMap.get b m1.mem_contents)) m1.mem_contents

def perm_storebytes_1Statement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' k p, perm m1 b' ofs' k p → perm m2 b' ofs' k p

def perm_storebytes_2Statement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' k p, perm m2 b' ofs' k p → perm m1 b' ofs' k p

def nextblock_storebytesStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 → m2.nextblock = m1.nextblock

def storebytes_valid_block_1Statement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
    ∀ b', valid_block m1 b' → valid_block m2 b'

def storebytes_range_permStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
      range_perm m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable

def loadbytes_storebytes_sameStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
      loadbytes m2 b ofs (zOfNat bytes.length) = some bytes

def loadbytes_storebytes_disjointStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' len,
      zLe z0 len →
      (b' ≠ b ∨ CompCert4Lean.Lib.Intv.disjoint
        (ofs', zAdd ofs' len) (ofs, zAdd ofs (zOfNat bytes.length))) →
      loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len

def loadbytes_storebytes_otherStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' len,
      zLe z0 len →
      (b' ≠ b ∨ zLe (zAdd ofs' len) ofs ∨
        zLe (zAdd ofs (zOfNat bytes.length)) ofs') →
      loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len

def load_storebytes_otherStatement : Prop :=
  ∀ m1 b ofs bytes m2,
    storebytes m1 b ofs bytes = some m2 →
    ∀ chunk b' ofs',
      (b' ≠ b ∨ zLe (zAdd ofs' (size_chunk chunk)) ofs ∨
        zLe (zAdd ofs (zOfNat bytes.length)) ofs') →
      load chunk m2 b' ofs' = load chunk m1 b' ofs'

def setN_concatStatement : Prop :=
  ∀ bytes1 bytes2 ofs c,
    setN (bytes1 ++ bytes2) ofs c =
      setN bytes2 (zAdd ofs (zOfNat bytes1.length)) (setN bytes1 ofs c)

def storebytes_concatStatement : Prop :=
  ∀ m b ofs bytes1 m1 bytes2 m2,
    storebytes m b ofs bytes1 = some m1 →
    storebytes m1 b (zAdd ofs (zOfNat bytes1.length)) bytes2 = some m2 →
    storebytes m b ofs (bytes1 ++ bytes2) = some m2

def storebytes_splitStatement : Prop :=
  ∀ m b ofs bytes1 bytes2 m2,
    storebytes m b ofs (bytes1 ++ bytes2) = some m2 →
    ∃ m1, storebytes m b ofs bytes1 = some m1 ∧
      storebytes m1 b (zAdd ofs (zOfNat bytes1.length)) bytes2 = some m2

def store_int64_splitStatement : Prop :=
  ∀ m b ofs v m',
    store Mint64 m b ofs v = some m' →
    CompCert4Lean.X86_64.Archi.ptr64 = false →
    ∃ m1,
      store Mint32 m b ofs
        (if CompCert4Lean.X86_64.Archi.big_endian then Val.hiword v else Val.loword v) = some m1 ∧
      store Mint32 m1 b (zAdd ofs (zOfNat 4))
        (if CompCert4Lean.X86_64.Archi.big_endian then Val.loword v else Val.hiword v) = some m'

def storev_int64_splitStatement : Prop :=
  ∀ m a v m',
    storev Mint64 m a v = some m' →
    CompCert4Lean.X86_64.Archi.ptr64 = false →
    ∃ m1,
      storev Mint32 m a
        (if CompCert4Lean.X86_64.Archi.big_endian then Val.hiword v else Val.loword v) = some m1 ∧
      storev Mint32 m1 (Val.add a
        (Vint (CompCert4Lean.Lib.Integers.Int.repr (zOfNat 4))))
        (if CompCert4Lean.X86_64.Archi.big_endian then Val.loword v else Val.hiword v) = some m'

def nextblock_allocStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) → m2.nextblock = posSucc m1.nextblock

def alloc_resultStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) → b = m1.nextblock

def valid_block_allocStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ b', valid_block m1 b' → valid_block m2 b'

def fresh_block_allocStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) → ¬ valid_block m1 b

def valid_new_blockStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) → valid_block m2 b

def perm_alloc_1Statement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ b' ofs k p, perm m1 b' ofs k p → perm m2 b' ofs k p

def perm_alloc_2Statement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ ofs k, zLe lo ofs ∧ zLt ofs hi → perm m2 b ofs k Freeable

def perm_alloc_invStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ b' ofs k p,
      perm m2 b' ofs k p →
      match eq_block b' b with
      | .left _ => zLe lo ofs ∧ zLt ofs hi
      | .right _ => perm m1 b' ofs k p

def perm_alloc_3Statement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ ofs k p, perm m2 b ofs k p → zLe lo ofs ∧ zLt ofs hi

def perm_alloc_4Statement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ b' ofs k p, perm m2 b' ofs k p → b' ≠ b → perm m1 b' ofs k p

def valid_access_alloc_invStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs p,
      valid_access m2 chunk b' ofs p →
      match eq_block b' b with
      | .left _ =>
          zLe lo ofs ∧ zLe (zAdd ofs (size_chunk chunk)) hi ∧
            zDivide (align_chunk chunk) ofs
      | .right _ => valid_access m1 chunk b' ofs p

def load_alloc_unchangedStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs,
      valid_block m1 b' → load chunk m2 b' ofs = load chunk m1 b' ofs

def load_alloc_otherStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs v,
      load chunk m1 b' ofs = some v → load chunk m2 b' ofs = some v

def load_alloc_sameStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ chunk ofs v, load chunk m2 b ofs = some v → v = Vundef

def load_alloc_same'Statement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ chunk ofs,
      zLe lo ofs → zLe (zAdd ofs (size_chunk chunk)) hi →
      zDivide (align_chunk chunk) ofs →
      load chunk m2 b ofs = some Vundef

def loadbytes_alloc_unchangedStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ b' ofs n,
      valid_block m1 b' → loadbytes m2 b' ofs n = loadbytes m1 b' ofs n

def loadbytes_alloc_sameStatement : Prop :=
  ∀ m1 lo hi m2 b,
    alloc m1 lo hi = (m2, b) →
    ∀ n ofs bytes byte,
      loadbytes m2 b ofs n = some bytes → byte ∈ bytes → byte = Undef

def range_perm_freeStatement :=
  ∀ m1 b lo hi,
    range_perm m1 b lo hi Cur Freeable →
      Subtype (fun m2 : mem => free m1 b lo hi = some m2)

def free_range_permStatement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 → range_perm m1 bf lo hi Cur Freeable

def free_resultStatement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 → m2 = unchecked_free m1 bf lo hi

def nextblock_freeStatement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 → m2.nextblock = m1.nextblock

def perm_free_1Statement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ b ofs k p,
      (b ≠ bf ∨ zLt ofs lo ∨ zLe hi ofs) →
      perm m1 b ofs k p → perm m2 b ofs k p

def perm_free_2Statement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ ofs k p, zLe lo ofs ∧ zLt ofs hi → ¬ perm m2 bf ofs k p

def perm_free_3Statement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ b ofs k p, perm m2 b ofs k p → perm m1 b ofs k p

def perm_free_invStatement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ b ofs k p,
      perm m1 b ofs k p →
      (b = bf ∧ zLe lo ofs ∧ zLt ofs hi) ∨ perm m2 b ofs k p

def valid_access_free_1Statement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ chunk b ofs p,
      valid_access m1 chunk b ofs p →
      (b ≠ bf ∨ zLe hi lo ∨ zLe (zAdd ofs (size_chunk chunk)) lo ∨ zLe hi ofs) →
      valid_access m2 chunk b ofs p

def valid_access_free_inv_1Statement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ chunk b ofs p,
      valid_access m2 chunk b ofs p → valid_access m1 chunk b ofs p

def load_freeStatement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ chunk b ofs,
      (b ≠ bf ∨ zLe hi lo ∨ zLe (zAdd ofs (size_chunk chunk)) lo ∨ zLe hi ofs) →
      load chunk m2 b ofs = load chunk m1 b ofs

def loadbytes_free_2Statement : Prop :=
  ∀ m1 bf lo hi m2,
    free m1 bf lo hi = some m2 →
    ∀ b ofs n bytes,
      loadbytes m2 b ofs n = some bytes → loadbytes m1 b ofs n = some bytes

def range_perm_drop_1Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' → range_perm m b lo hi Cur Freeable

def range_perm_drop_2Statement :=
  ∀ m b lo hi p,
    range_perm m b lo hi Cur Freeable →
      Subtype (fun m' : mem => drop_perm m b lo hi p = some m')

def nextblock_dropStatement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' → m'.nextblock = m.nextblock

def perm_drop_1Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ ofs k, zLe lo ofs ∧ zLt ofs hi → perm m' b ofs k p

def perm_drop_2Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ ofs k p',
      zLe lo ofs ∧ zLt ofs hi → perm m' b ofs k p' → perm_order p p'

def perm_drop_3Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ b' ofs k p',
      (b' ≠ b ∨ zLt ofs lo ∨ zLe hi ofs) →
      perm m b' ofs k p' → perm m' b' ofs k p'

def perm_drop_4Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ b' ofs k p', perm m' b' ofs k p' → perm m b' ofs k p'

def valid_access_drop_1Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ chunk b' ofs p',
      (b' ≠ b ∨ zLe (zAdd ofs (size_chunk chunk)) lo ∨
        zLe hi ofs ∨ perm_order p p') →
      valid_access m chunk b' ofs p' → valid_access m' chunk b' ofs p'

def valid_access_drop_2Statement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ chunk b' ofs p',
      valid_access m' chunk b' ofs p' → valid_access m chunk b' ofs p'

def load_dropStatement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ chunk b' ofs,
      (b' ≠ b ∨ zLe (zAdd ofs (size_chunk chunk)) lo ∨
        zLe hi ofs ∨ perm_order p Readable) →
      load chunk m' b' ofs = load chunk m b' ofs

def loadbytes_dropStatement : Prop :=
  ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    ∀ b' ofs n,
      (b' ≠ b ∨ zLe (zAdd ofs n) lo ∨ zLe hi ofs ∨ perm_order p Readable) →
      loadbytes m' b' ofs n = loadbytes m b' ofs n

def perm_injStatement : Prop :=
  ∀ f m1 m2 b1 ofs k p b2 delta,
    mem_inj f m1 m2 →
    perm m1 b1 ofs k p →
    f b1 = some (b2, delta) →
    perm m2 b2 (zAdd ofs delta) k p

def range_perm_injStatement : Prop :=
  ∀ f m1 m2 b1 lo hi k p b2 delta,
    mem_inj f m1 m2 →
    range_perm m1 b1 lo hi k p →
    f b1 = some (b2, delta) →
    range_perm m2 b2 (zAdd lo delta) (zAdd hi delta) k p

def valid_access_injStatement : Prop :=
  ∀ f m1 m2 b1 b2 delta chunk ofs p,
    mem_inj f m1 m2 →
    f b1 = some (b2, delta) →
    valid_access m1 chunk b1 ofs p →
    valid_access m2 chunk b2 (zAdd ofs delta) p

def getN_injStatement : Prop :=
  ∀ f m1 m2 b1 b2 delta,
    mem_inj f m1 m2 →
    f b1 = some (b2, delta) →
    ∀ n ofs,
      range_perm m1 b1 ofs (zAdd ofs (zOfNat n)) Cur Readable →
      CompCert4Lean.Lib.Coqlib.list_forall2 (memval_inject f)
        (getN n ofs (PMap.get b1 m1.mem_contents))
        (getN n (zAdd ofs delta) (PMap.get b2 m2.mem_contents))

def load_injStatement : Prop :=
  ∀ f m1 m2 chunk b1 ofs b2 delta v1,
    mem_inj f m1 m2 →
    load chunk m1 b1 ofs = some v1 →
    f b1 = some (b2, delta) →
    ∃ v2, load chunk m2 b2 (zAdd ofs delta) = some v2 ∧ Val.inject f v1 v2

def loadbytes_injStatement : Prop :=
  ∀ f m1 m2 len b1 ofs b2 delta bytes1,
    mem_inj f m1 m2 →
    loadbytes m1 b1 ofs len = some bytes1 →
    f b1 = some (b2, delta) →
    ∃ bytes2,
      loadbytes m2 b2 (zAdd ofs delta) len = some bytes2 ∧
      CompCert4Lean.Lib.Coqlib.list_forall2 (memval_inject f) bytes1 bytes2

def setN_injStatement : Prop :=
  ∀ (access : Z → Prop) delta f vl1 vl2,
    CompCert4Lean.Lib.Coqlib.list_forall2 (memval_inject f) vl1 vl2 →
    ∀ p c1 c2,
      (∀ q, access q →
        memval_inject f (ZMap.get q c1) (ZMap.get (zAdd q delta) c2)) →
      ∀ q, access q →
        memval_inject f (ZMap.get q (setN vl1 p c1))
          (ZMap.get (zAdd q delta) (setN vl2 (zAdd p delta) c2))

def store_mapped_injStatement : Prop :=
  ∀ f chunk m1 b1 ofs v1 n1 m2 b2 delta v2,
    mem_inj f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    meminj_no_overlap f m1 →
    f b1 = some (b2, delta) →
    Val.inject f v1 v2 →
    ∃ n2,
      store chunk m2 b2 (zAdd ofs delta) v2 = some n2 ∧
      mem_inj f n1 n2

def store_unmapped_injStatement : Prop :=
  ∀ f chunk m1 b1 ofs v1 n1 m2,
    mem_inj f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = none →
    mem_inj f n1 m2

def storebytes_mapped_injStatement : Prop :=
  ∀ f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2,
    mem_inj f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    meminj_no_overlap f m1 →
    f b1 = some (b2, delta) →
    CompCert4Lean.Lib.Coqlib.list_forall2 (memval_inject f) bytes1 bytes2 →
    ∃ n2,
      storebytes m2 b2 (zAdd ofs delta) bytes2 = some n2 ∧
      mem_inj f n1 n2

def storebytes_empty_injStatement : Prop :=
  ∀ f m1 b1 ofs1 m1' m2 b2 ofs2 m2',
    mem_inj f m1 m2 →
    storebytes m1 b1 ofs1 [] = some m1' →
    storebytes m2 b2 ofs2 [] = some m2' →
    mem_inj f m1' m2'

def alloc_right_injStatement : Prop :=
  ∀ f m1 m2 lo hi b2 m2',
    mem_inj f m1 m2 →
    alloc m2 lo hi = (m2', b2) →
    mem_inj f m1 m2'

def alloc_left_unmapped_injStatement : Prop :=
  ∀ f m1 m2 lo hi m1' b1,
    mem_inj f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    f b1 = none →
    mem_inj f m1' m2

def alloc_left_mapped_injStatement : Prop :=
  ∀ f m1 m2 lo hi m1' b1 b2 delta,
    mem_inj f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    valid_block m2 b2 →
    inj_offset_aligned delta (zSub hi lo) →
    (∀ ofs k p, zLe lo ofs ∧ zLt ofs hi →
      perm m2 b2 (zAdd ofs delta) k p) →
    f b1 = some (b2, delta) →
    mem_inj f m1' m2

def free_left_injStatement : Prop :=
  ∀ f m1 m2 b lo hi m1',
    mem_inj f m1 m2 →
    free m1 b lo hi = some m1' →
    mem_inj f m1' m2

def free_right_injStatement : Prop :=
  ∀ f m1 m2 b lo hi m2',
    mem_inj f m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ b' delta ofs k p,
      f b' = some (b, delta) →
      perm m1 b' ofs k p →
      zLe lo (zAdd ofs delta) ∧ zLt (zAdd ofs delta) hi → False) →
    mem_inj f m1 m2'

def drop_mapped_injStatement : Prop :=
  ∀ f m1 m2 b1 b2 delta lo hi p m1',
    mem_inj f m1 m2 →
    drop_perm m1 b1 lo hi p = some m1' →
    meminj_no_overlap f m1 →
    f b1 = some (b2, delta) →
    ∃ m2',
      drop_perm m2 b2 (zAdd lo delta) (zAdd hi delta) p = some m2' ∧
      mem_inj f m1' m2'

def extends_reflStatement : Prop :=
  ∀ m, «extends» m m

def load_extendsStatement : Prop :=
  ∀ chunk m1 m2 b ofs v1,
    «extends» m1 m2 →
    load chunk m1 b ofs = some v1 →
    ∃ v2, load chunk m2 b ofs = some v2 ∧ Val.lessdef v1 v2

def loadv_extendsStatement : Prop :=
  ∀ chunk m1 m2 addr1 addr2 v1,
    «extends» m1 m2 →
    loadv chunk m1 addr1 = some v1 →
    Val.lessdef addr1 addr2 →
    ∃ v2, loadv chunk m2 addr2 = some v2 ∧ Val.lessdef v1 v2

def loadbytes_extendsStatement : Prop :=
  ∀ m1 m2 b ofs len bytes1,
    «extends» m1 m2 →
    loadbytes m1 b ofs len = some bytes1 →
    ∃ bytes2,
      loadbytes m2 b ofs len = some bytes2 ∧
      CompCert4Lean.Lib.Coqlib.list_forall2 memval_lessdef bytes1 bytes2

def store_within_extendsStatement : Prop :=
  ∀ chunk m1 m2 b ofs v1 m1' v2,
    «extends» m1 m2 →
    store chunk m1 b ofs v1 = some m1' →
    Val.lessdef v1 v2 →
    ∃ m2', store chunk m2 b ofs v2 = some m2' ∧ «extends» m1' m2'

def storev_extendsStatement : Prop :=
  ∀ chunk m1 m2 addr1 v1 m1' addr2 v2,
    «extends» m1 m2 →
    storev chunk m1 addr1 v1 = some m1' →
    Val.lessdef addr1 addr2 →
    Val.lessdef v1 v2 →
    ∃ m2', storev chunk m2 addr2 v2 = some m2' ∧ «extends» m1' m2'

def storebytes_within_extendsStatement : Prop :=
  ∀ m1 m2 b ofs bytes1 m1' bytes2,
    «extends» m1 m2 →
    storebytes m1 b ofs bytes1 = some m1' →
    CompCert4Lean.Lib.Coqlib.list_forall2 memval_lessdef bytes1 bytes2 →
    ∃ m2', storebytes m2 b ofs bytes2 = some m2' ∧ «extends» m1' m2'

def alloc_extendsStatement : Prop :=
  ∀ m1 m2 lo1 hi1 b m1' lo2 hi2,
    «extends» m1 m2 →
    alloc m1 lo1 hi1 = (m1', b) →
    zLe lo2 lo1 → zLe hi1 hi2 →
    ∃ m2', alloc m2 lo2 hi2 = (m2', b) ∧ «extends» m1' m2'

def free_left_extendsStatement : Prop :=
  ∀ m1 m2 b lo hi m1',
    «extends» m1 m2 →
    free m1 b lo hi = some m1' →
    «extends» m1' m2

def free_right_extendsStatement : Prop :=
  ∀ m1 m2 b lo hi m2',
    «extends» m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ ofs k p, perm m1 b ofs k p →
      zLe lo ofs ∧ zLt ofs hi → False) →
    «extends» m1 m2'

def free_parallel_extendsStatement : Prop :=
  ∀ m1 m2 b lo hi m1',
    «extends» m1 m2 →
    free m1 b lo hi = some m1' →
    ∃ m2', free m2 b lo hi = some m2' ∧ «extends» m1' m2'

def valid_access_extendsStatement : Prop :=
  ∀ m1 m2 chunk b ofs p,
    «extends» m1 m2 →
    valid_access m1 chunk b ofs p →
    valid_access m2 chunk b ofs p

def valid_pointer_extendsStatement : Prop :=
  ∀ m1 m2 b ofs,
    «extends» m1 m2 →
    valid_pointer m1 b ofs = true →
    valid_pointer m2 b ofs = true

def weak_valid_pointer_extendsStatement : Prop :=
  ∀ m1 m2 b ofs,
    «extends» m1 m2 →
    weak_valid_pointer m1 b ofs = true →
    weak_valid_pointer m2 b ofs = true

def valid_block_inject_1Statement : Prop :=
  ∀ f m1 m2 b1 b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_block m1 b1

def valid_block_inject_2Statement : Prop :=
  ∀ f m1 m2 b1 b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_block m2 b2

def perm_injectStatement : Prop :=
  ∀ f m1 m2 b1 b2 delta ofs k p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    perm m1 b1 ofs k p →
    perm m2 b2 (zAdd ofs delta) k p

def range_perm_injectStatement : Prop :=
  ∀ f m1 m2 b1 b2 delta lo hi k p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    range_perm m1 b1 lo hi k p →
    range_perm m2 b2 (zAdd lo delta) (zAdd hi delta) k p

def valid_access_injectStatement : Prop :=
  ∀ f m1 m2 chunk b1 ofs b2 delta p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_access m1 chunk b1 ofs p →
    valid_access m2 chunk b2 (zAdd ofs delta) p

def valid_pointer_injectStatement : Prop :=
  ∀ f m1 m2 b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_pointer m1 b1 ofs = true →
    valid_pointer m2 b2 (zAdd ofs delta) = true

def weak_valid_pointer_injectStatement : Prop :=
  ∀ f m1 m2 b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    weak_valid_pointer m1 b1 ofs = true →
    weak_valid_pointer m2 b2 (zAdd ofs delta) = true

def address_inject_genStatement : Prop :=
  ∀ f m1 m2 b1 ofs1 b2 delta p,
    inject f m1 m2 →
    (perm m1 b1 (Ptrofs.unsigned ofs1) Cur p ∨
      perm m1 b1 (zSub (Ptrofs.unsigned ofs1) z1) Cur p) →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
      zAdd (Ptrofs.unsigned ofs1) delta

def address_injectStatement : Prop :=
  ∀ f m1 m2 b1 ofs1 b2 delta p,
    inject f m1 m2 →
    perm m1 b1 (Ptrofs.unsigned ofs1) Cur p →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
      zAdd (Ptrofs.unsigned ofs1) delta

def address_inject'Statement : Prop :=
  ∀ f m1 m2 chunk b1 ofs1 b2 delta,
    inject f m1 m2 →
    valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Memtype.Nonempty →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
      zAdd (Ptrofs.unsigned ofs1) delta

def weak_valid_pointer_inject_no_overflowStatement : Prop :=
  ∀ f m1 m2 b ofs b' delta,
    inject f m1 m2 →
    weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    f b = some (b', delta) →
    zLe z0 (zAdd (Ptrofs.unsigned ofs) (Ptrofs.unsigned (Ptrofs.repr delta))) ∧
    zLe (zAdd (Ptrofs.unsigned ofs) (Ptrofs.unsigned (Ptrofs.repr delta)))
      Ptrofs.max_unsigned

def valid_pointer_inject_valStatement : Prop :=
  ∀ f m1 m2 b ofs b' ofs',
    inject f m1 m2 →
    valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    Val.inject f (Vptr b ofs) (Vptr b' ofs') →
    valid_pointer m2 b' (Ptrofs.unsigned ofs') = true

def weak_valid_pointer_inject_valStatement : Prop :=
  ∀ f m1 m2 b ofs b' ofs',
    inject f m1 m2 →
    weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    Val.inject f (Vptr b ofs) (Vptr b' ofs') →
    weak_valid_pointer m2 b' (Ptrofs.unsigned ofs') = true

def different_pointers_injectStatement : Prop :=
  ∀ f m m' b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
    inject f m m' →
    b1 ≠ b2 →
    valid_pointer m b1 (Ptrofs.unsigned ofs1) = true →
    valid_pointer m b2 (Ptrofs.unsigned ofs2) = true →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    b1' ≠ b2' ∨
      Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
        Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2))

def disjoint_or_equal_injectStatement : Prop :=
  ∀ f m m' b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 sz,
    inject f m m' →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    range_perm m b1 ofs1 (zAdd ofs1 sz) Max Memtype.Nonempty →
    range_perm m b2 ofs2 (zAdd ofs2 sz) Max Memtype.Nonempty →
    zLt z0 sz →
    (b1 ≠ b2 ∨ ofs1 = ofs2 ∨ zLe (zAdd ofs1 sz) ofs2 ∨
      zLe (zAdd ofs2 sz) ofs1) →
    b1' ≠ b2' ∨ zAdd ofs1 delta1 = zAdd ofs2 delta2 ∨
      zLe (zAdd (zAdd ofs1 delta1) sz) (zAdd ofs2 delta2) ∨
      zLe (zAdd (zAdd ofs2 delta2) sz) (zAdd ofs1 delta1)

def aligned_area_injectStatement : Prop :=
  ∀ f m m' b ofs al sz b' delta,
    inject f m m' →
    (al = z1 ∨ al = zOfNat 2 ∨ al = zOfNat 4 ∨ al = zOfNat 8) →
    zLt z0 sz →
    zDivide al sz →
    range_perm m b ofs (zAdd ofs sz) Cur Memtype.Nonempty →
    zDivide al ofs →
    f b = some (b', delta) →
    zDivide al (zAdd ofs delta)

def load_injectStatement : Prop :=
  ∀ f m1 m2 chunk b1 ofs b2 delta v1,
    inject f m1 m2 →
    load chunk m1 b1 ofs = some v1 →
    f b1 = some (b2, delta) →
    ∃ v2, load chunk m2 b2 (zAdd ofs delta) = some v2 ∧ Val.inject f v1 v2

def loadv_injectStatement : Prop :=
  ∀ f m1 m2 chunk a1 a2 v1,
    inject f m1 m2 →
    loadv chunk m1 a1 = some v1 →
    Val.inject f a1 a2 →
    ∃ v2, loadv chunk m2 a2 = some v2 ∧ Val.inject f v1 v2

def loadbytes_injectStatement : Prop :=
  ∀ f m1 m2 b1 ofs len b2 delta bytes1,
    inject f m1 m2 →
    loadbytes m1 b1 ofs len = some bytes1 →
    f b1 = some (b2, delta) →
    ∃ bytes2,
      loadbytes m2 b2 (zAdd ofs delta) len = some bytes2 ∧
      CompCert4Lean.Lib.Coqlib.list_forall2 (memval_inject f) bytes1 bytes2

def store_mapped_injectStatement : Prop :=
  ∀ f chunk m1 b1 ofs v1 n1 m2 b2 delta v2,
    inject f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = some (b2, delta) →
    Val.inject f v1 v2 →
    ∃ n2, store chunk m2 b2 (zAdd ofs delta) v2 = some n2 ∧ inject f n1 n2

def store_unmapped_injectStatement : Prop :=
  ∀ f chunk m1 b1 ofs v1 n1 m2,
    inject f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = none →
    inject f n1 m2

def storev_mapped_injectStatement : Prop :=
  ∀ f chunk m1 a1 v1 n1 m2 a2 v2,
    inject f m1 m2 →
    storev chunk m1 a1 v1 = some n1 →
    Val.inject f a1 a2 →
    Val.inject f v1 v2 →
    ∃ n2, storev chunk m2 a2 v2 = some n2 ∧ inject f n1 n2

def storebytes_mapped_injectStatement : Prop :=
  ∀ f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2,
    inject f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    f b1 = some (b2, delta) →
    CompCert4Lean.Lib.Coqlib.list_forall2 (memval_inject f) bytes1 bytes2 →
    ∃ n2,
      storebytes m2 b2 (zAdd ofs delta) bytes2 = some n2 ∧ inject f n1 n2

def storebytes_empty_injectStatement : Prop :=
  ∀ f m1 b1 ofs1 m1' m2 b2 ofs2 m2',
    inject f m1 m2 →
    storebytes m1 b1 ofs1 [] = some m1' →
    storebytes m2 b2 ofs2 [] = some m2' →
    inject f m1' m2'

def alloc_right_injectStatement : Prop :=
  ∀ f m1 m2 lo hi b2 m2',
    inject f m1 m2 →
    alloc m2 lo hi = (m2', b2) →
    inject f m1 m2'

def alloc_left_unmapped_injectStatement : Prop :=
  ∀ f m1 m2 lo hi m1' b1,
    inject f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    ∃ f',
      inject f' m1' m2 ∧ inject_incr f f' ∧ f' b1 = none ∧
      ∀ b, b ≠ b1 → f' b = f b

def alloc_left_mapped_injectStatement : Prop :=
  ∀ f m1 m2 lo hi m1' b1 b2 delta,
    inject f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    valid_block m2 b2 →
    (zLe z0 delta ∧ zLe delta Ptrofs.max_unsigned) →
    (∀ ofs k p, perm m2 b2 ofs k p →
      delta = z0 ∨ (zLe z0 ofs ∧ zLt ofs Ptrofs.max_unsigned)) →
    (∀ ofs k p, zLe lo ofs ∧ zLt ofs hi →
      perm m2 b2 (zAdd ofs delta) k p) →
    inj_offset_aligned delta (zSub hi lo) →
    (∀ b delta' ofs k p,
      f b = some (b2, delta') →
      perm m1 b ofs k p →
      zLe (zAdd lo delta) (zAdd ofs delta') ∧
        zLt (zAdd ofs delta') (zAdd hi delta) → False) →
    ∃ f',
      inject f' m1' m2 ∧ inject_incr f f' ∧ f' b1 = some (b2, delta) ∧
      ∀ b, b ≠ b1 → f' b = f b

def alloc_parallel_injectStatement : Prop :=
  ∀ f m1 m2 lo1 hi1 m1' b1 lo2 hi2,
    inject f m1 m2 →
    alloc m1 lo1 hi1 = (m1', b1) →
    zLe lo2 lo1 → zLe hi1 hi2 →
    ∃ f' m2' b2,
      alloc m2 lo2 hi2 = (m2', b2) ∧
      inject f' m1' m2' ∧ inject_incr f f' ∧ f' b1 = some (b2, z0) ∧
      ∀ b, b ≠ b1 → f' b = f b

def free_left_injectStatement : Prop :=
  ∀ f m1 m2 b lo hi m1',
    inject f m1 m2 →
    free m1 b lo hi = some m1' →
    inject f m1' m2

def free_list_left_injectStatement : Prop :=
  ∀ f m2 l m1 m1',
    inject f m1 m2 →
    free_list m1 l = some m1' →
    inject f m1' m2

def free_right_injectStatement : Prop :=
  ∀ f m1 m2 b lo hi m2',
    inject f m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ b1 delta ofs k p,
      f b1 = some (b, delta) →
      perm m1 b1 ofs k p →
      zLe lo (zAdd ofs delta) ∧ zLt (zAdd ofs delta) hi → False) →
    inject f m1 m2'

def perm_free_listStatement : Prop :=
  ∀ l m m' b ofs k p,
    free_list m l = some m' →
    perm m' b ofs k p →
    perm m b ofs k p ∧
    ∀ lo hi, (b, lo, hi) ∈ l → zLe lo ofs ∧ zLt ofs hi → False

def free_injectStatement : Prop :=
  ∀ f m1 l m1' m2 b lo hi m2',
    inject f m1 m2 →
    free_list m1 l = some m1' →
    free m2 b lo hi = some m2' →
    (∀ b1 delta ofs k p,
      f b1 = some (b, delta) →
      perm m1 b1 ofs k p →
      zLe lo (zAdd ofs delta) ∧ zLt (zAdd ofs delta) hi →
      ∃ lo1 hi1, (b1, lo1, hi1) ∈ l ∧ zLe lo1 ofs ∧ zLt ofs hi1) →
    inject f m1' m2'

def free_parallel_injectStatement : Prop :=
  ∀ f m1 m2 b lo hi m1' b' delta,
    inject f m1 m2 →
    free m1 b lo hi = some m1' →
    f b = some (b', delta) →
    ∃ m2',
      free m2 b' (zAdd lo delta) (zAdd hi delta) = some m2' ∧
      inject f m1' m2'

def flat_inj_no_overlapStatement : Prop :=
  ∀ thr m, meminj_no_overlap (flat_inj thr) m

def neutral_injectStatement : Prop :=
  ∀ m, inject_neutral m.nextblock m → inject (flat_inj m.nextblock) m m

def empty_inject_neutralStatement : Prop :=
  ∀ thr, inject_neutral thr empty

def alloc_inject_neutralStatement : Prop :=
  ∀ thr m lo hi b m',
    alloc m lo hi = (m', b) →
    inject_neutral thr m →
    Plt m.nextblock thr →
    inject_neutral thr m'

def store_inject_neutralStatement : Prop :=
  ∀ chunk m b ofs v m' thr,
    store chunk m b ofs v = some m' →
    inject_neutral thr m →
    Plt b thr →
    Val.inject (flat_inj thr) v v →
    inject_neutral thr m'

def drop_inject_neutralStatement : Prop :=
  ∀ m b lo hi p m' thr,
    drop_perm m b lo hi p = some m' →
    inject_neutral thr m →
    Plt b thr →
    inject_neutral thr m'

def unchanged_on_reflStatement : Prop :=
  ∀ (P : block → Z → Prop) m, unchanged_on P m m

def valid_block_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m m' b,
    unchanged_on P m m' →
    valid_block m b →
    valid_block m' b

def perm_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m m' b ofs k p,
    unchanged_on P m m' →
    P b ofs →
    perm m b ofs k p →
    perm m' b ofs k p

def perm_unchanged_on_2Statement : Prop :=
  ∀ (P : block → Z → Prop) m m' b ofs k p,
    unchanged_on P m m' →
    P b ofs →
    valid_block m b →
    perm m' b ofs k p →
    perm m b ofs k p

def unchanged_on_transStatement : Prop :=
  ∀ (P : block → Z → Prop) m1 m2 m3,
    unchanged_on P m1 m2 →
    unchanged_on P m2 m3 →
    unchanged_on P m1 m3

def loadbytes_unchanged_on_1Statement : Prop :=
  ∀ (P : block → Z → Prop) m m' b ofs n,
    unchanged_on P m m' →
    valid_block m b →
    (∀ i, zLe ofs i ∧ zLt i (zAdd ofs n) → P b i) →
    loadbytes m' b ofs n = loadbytes m b ofs n

def loadbytes_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m m' b ofs n bytes,
    unchanged_on P m m' →
    (∀ i, zLe ofs i ∧ zLt i (zAdd ofs n) → P b i) →
    loadbytes m b ofs n = some bytes →
    loadbytes m' b ofs n = some bytes

def load_unchanged_on_1Statement : Prop :=
  ∀ (P : block → Z → Prop) m m' chunk b ofs,
    unchanged_on P m m' →
    valid_block m b →
    (∀ i, zLe ofs i ∧ zLt i (zAdd ofs (size_chunk chunk)) → P b i) →
    load chunk m' b ofs = load chunk m b ofs

def load_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m m' chunk b ofs v,
    unchanged_on P m m' →
    (∀ i, zLe ofs i ∧ zLt i (zAdd ofs (size_chunk chunk)) → P b i) →
    load chunk m b ofs = some v →
    load chunk m' b ofs = some v

def store_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) chunk m b ofs v m',
    store chunk m b ofs v = some m' →
    (∀ i, zLe ofs i ∧ zLt i (zAdd ofs (size_chunk chunk)) → ¬ P b i) →
    unchanged_on P m m'

def storebytes_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m b ofs bytes m',
    storebytes m b ofs bytes = some m' →
    (∀ i, zLe ofs i ∧ zLt i (zAdd ofs (zOfNat bytes.length)) → ¬ P b i) →
    unchanged_on P m m'

def alloc_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m lo hi m' b,
    alloc m lo hi = (m', b) →
    unchanged_on P m m'

def free_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m b lo hi m',
    free m b lo hi = some m' →
    (∀ i, zLe lo i ∧ zLt i hi → ¬ P b i) →
    unchanged_on P m m'

def drop_perm_unchanged_onStatement : Prop :=
  ∀ (P : block → Z → Prop) m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    (∀ i, zLe lo i ∧ zLt i hi → ¬ P b i) →
    unchanged_on P m m'

def unchanged_on_impliesStatement : Prop :=
  ∀ (P Q : block → Z → Prop) m m',
    unchanged_on P m m' →
    (∀ b ofs, Q b ofs → valid_block m b → P b ofs) →
    unchanged_on Q m m'

end Mem

abbrev mem := Mem.mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

theorem mkmem_ext : mkmem_extStatement := by
  intro cont1 cont2 acc1 acc2 next1 next2 a1 a2 b1 b2 c1 c2 hcont hacc hnext
  subst cont2
  subst acc2
  subst next2
  rfl

theorem valid_not_valid_diff : valid_not_valid_diffStatement := by
  intro m b b' hvalid hnot heq
  subst b'
  exact hnot hvalid

theorem perm_implies : perm_impliesStatement := by
  intro m b ofs k p1 p2 hperm horder
  unfold perm perm_order' at hperm ⊢
  cases haccess : (PMap.get b m.mem_access) ofs k with
  | none =>
      exfalso
      simp [haccess] at hperm
  | some p =>
      exact perm_order_trans p p1 p2 (by simpa [haccess] using hperm) horder

private theorem perm_order'_of_perm_order'' (po1 po2 : Option permission) (p : permission) :
    perm_order' po2 p → perm_order'' po1 po2 → perm_order' po1 p := by
  intro h2 h12
  cases po1 <;> cases po2 <;> simp [perm_order', perm_order''] at *
  exact perm_order_trans _ _ _ h12 h2

theorem perm_cur_max : perm_cur_maxStatement := by
  intro m b ofs p hperm
  unfold perm at hperm ⊢
  exact perm_order'_of_perm_order''
    ((PMap.get b m.mem_access) ofs Max)
    ((PMap.get b m.mem_access) ofs Cur)
    p hperm (m.access_max b ofs)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_cur : perm_curStatement := by
  intro m b ofs k p hperm
  cases k with
  | Max => exact perm_cur_max m b ofs p hperm
  | Cur => exact hperm

theorem perm_max : perm_maxStatement := by
  intro m b ofs k p hperm
  cases k with
  | Max => exact hperm
  | Cur => exact perm_cur_max m b ofs p hperm

theorem perm_valid_block : perm_valid_blockStatement := by
  intro m b ofs k p hperm
  cases hplt : CompCert4Lean.Lib.Coqlib.plt b m.nextblock with
  | left hvalid => exact hvalid
  | right hnot =>
      unfold perm at hperm
      rw [m.nextblock_noaccess b ofs k hnot] at hperm
      simp [perm_order'] at hperm

theorem range_perm_implies : range_perm_impliesStatement := by
  intro m b lo hi k p1 p2 hperm horder ofs hof
  exact perm_implies m b ofs k p1 p2 (hperm ofs hof) horder

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem range_perm_max : range_perm_maxStatement := by
  intro m b lo hi k p hperm ofs hof
  exact perm_max m b ofs k p (hperm ofs hof)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem valid_access_implies : valid_access_impliesStatement := by
  intro m chunk b ofs p1 p2 hvalid horder
  exact ⟨range_perm_implies m b ofs (zAdd ofs (size_chunk chunk)) Cur p1 p2 hvalid.1 horder,
    hvalid.2⟩

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memtype

namespace Mem

theorem valid_pointer_nonempty_perm : valid_pointer_nonempty_permStatement := by
  intro m b ofs
  unfold valid_pointer
  cases h : perm_dec m b ofs Cur Memtype.Nonempty with
  | left hp =>
      simp [boolOfSumbool, h, hp]
  | right hp =>
      simp [boolOfSumbool, h, hp]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem valid_pointer_valid_access : valid_pointer_valid_accessStatement := by
  intro m b ofs
  rw [valid_pointer_nonempty_perm]
  constructor
  · intro hp
    constructor
    · intro ofs' hof
      change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs ≤
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' ∧
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' <
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add ofs
              (size_chunk CompCert4Lean.Common.AST.Mint8unsigned)) at hof
      simp [size_chunk,
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add,
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat,
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt] at hof
      have heq : ofs' = ofs := by
        apply CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_injective
        omega
      subst ofs'
      exact hp
    · exact ⟨ofs, by
        change ofs =
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
                (CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt (Int.ofNat 1)) *
              CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs)
        rw [CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]
        simpa using (CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt_intOfZ ofs).symm
        ⟩
  · rintro ⟨hr, _⟩
    exact hr ofs (by
      constructor
      · change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs ≤
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs
        omega
      · change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs <
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add ofs
              (size_chunk CompCert4Lean.Common.AST.Mint8unsigned))
        simp [size_chunk,
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add,
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat,
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]
        omega
      )

theorem weak_valid_pointer_spec : weak_valid_pointer_specStatement := by
  intro m b ofs
  simp [weak_valid_pointer]

theorem valid_pointer_implies : valid_pointer_impliesStatement := by
  intro m b ofs h
  apply (weak_valid_pointer_spec m b ofs).2
  exact Or.inl h

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem pmap_get_set_other_memproof {A : Type} (i j : positive) (x : A)
    (m : PMap.t A) (h : i ≠ j) : PMap.get i (PMap.set j x m) = PMap.get i m := by
  change (match PTree.get i (PTree.set j x m.2) with
    | some y => y
    | none => m.1) =
    (match PTree.get i m.2 with
    | some y => y
    | none => m.1)
  rw [PTree.gsspec_proof]
  cases hpeq : CompCert4Lean.Lib.Coqlib.peq i j with
  | left hij => exact False.elim (h hij)
  | right hne => simp [hpeq]

private theorem zmap_get_set_other_memproof {A : Type} (i j : Z) (x : A)
    (m : ZMap.t A) (h : i ≠ j) : ZMap.get i (ZMap.set j x m) = ZMap.get i m := by
  apply pmap_get_set_other_memproof (ZIndexed.index i) (ZIndexed.index j) x m
  intro hij
  apply h
  exact ZIndexed.index_inj i j hij

private theorem intOfZ_zadd_mem (x y : Z) :
    intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add x y) =
      intOfZ x + intOfZ y := by
  change intOfZ (zOfInt (intOfZ x + intOfZ y)) = intOfZ x + intOfZ y
  rw [intOfZ_zOfInt]

private theorem intOfZ_zofnat_mem (n : Nat) :
    intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat n) =
      Int.ofNat n := by
  change intOfZ (zOfInt (Int.ofNat n)) = Int.ofNat n
  rw [intOfZ_zOfInt]

theorem setN_other : setN_otherStatement := by
  intro vl
  induction vl with
  | nil =>
      intro c p q h
      rfl
  | cons v rest ih =>
      intro c p q h
      simp only [List.length_cons] at h
      have hTail : ∀ r,
          zLe (zAdd p z1) r ∧
              zLt r (zAdd (zAdd p z1) (zOfNat rest.length)) → r ≠ q := by
        intro r hr
        rcases hr with ⟨hrlo, hrhi⟩
        apply h r
        constructor
        · change intOfZ p ≤ intOfZ r
          change intOfZ (zAdd p z1) ≤ intOfZ r at hrlo
          rw [intOfZ_add_one] at hrlo
          omega
        · change intOfZ r < intOfZ (zAdd p (zOfNat (List.length (v :: rest))))
          change intOfZ r < intOfZ (zAdd (zAdd p z1) (zOfNat rest.length)) at hrhi
          have hnat : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := by
            simpa using (Int.ofNat_add_ofNat rest.length 1).symm
          rw [show (v :: rest).length = rest.length + 1 by rfl]
          rw [intOfZ_zadd_mem, intOfZ_zofnat_mem, hnat]
          rw [intOfZ_zadd_mem, intOfZ_zadd_mem, intOfZ_zofnat_mem] at hrhi
          have hz1 : intOfZ z1 = (1 : Int) := by rfl
          rw [hz1] at hrhi
          omega
      have hs := ih (ZMap.set p v c) (zAdd p z1) q hTail
      have hneq : q ≠ p := by
        intro heq
        subst q
        have hbad : p ≠ p := h p (by
          constructor
          · change intOfZ p ≤ intOfZ p
            omega
          · change intOfZ p < intOfZ (zAdd p (zOfNat (List.length (v :: rest))))
            rw [intOfZ_zadd_mem, intOfZ_zofnat_mem]
            have hnat : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := by
              simpa using (Int.ofNat_add_ofNat rest.length 1).symm
            rw [show (v :: rest).length = rest.length + 1 by rfl]
            rw [hnat]
            have hnonneg : (0 : Int) ≤ Int.ofNat rest.length := Int.natCast_nonneg _
            omega)
        exact hbad rfl
      calc
        ZMap.get q (setN (v :: rest) p c) =
            ZMap.get q (setN rest (zAdd p z1) (ZMap.set p v c)) := by rfl
        _ = ZMap.get q (ZMap.set p v c) := hs
        _ = ZMap.get q c := zmap_get_set_other_memproof q p v c hneq

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem pmap_get_set_same_memproof {A : Type} (i : positive) (x : A)
    (m : PMap.t A) : PMap.get i (PMap.set i x m) = x := by
  change (match PTree.get i (PTree.set i x m.2) with
    | some y => y
    | none => m.1) = x
  rw [PTree.gsspec_proof]
  cases hpeq : CompCert4Lean.Lib.Coqlib.peq i i with
  | left _ => simp
  | right hne => exact False.elim (hne rfl)

theorem getN_setN_same : getN_setN_sameStatement := by
  intro vl
  induction vl with
  | nil =>
      intro p c
      rfl
  | cons v rest ih =>
      intro p c
      have hneq : ∀ r,
          zLe (zAdd p z1) r ∧
              zLt r (zAdd (zAdd p z1) (zOfNat rest.length)) → r ≠ p := by
        intro r hr
        rcases hr with ⟨hrlo, _⟩
        intro hrp
        subst r
        change intOfZ (zAdd p z1) ≤ intOfZ p at hrlo
        rw [intOfZ_add_one] at hrlo
        omega
      have hhead :
          ZMap.get p (setN rest (zAdd p z1) (ZMap.set p v c)) =
            ZMap.get p (ZMap.set p v c) := by
        apply setN_other
        intro r hr
        exact hneq r hr
      calc
        getN (List.length (v :: rest)) p (setN (v :: rest) p c) =
            ZMap.get p (setN rest (zAdd p z1) (ZMap.set p v c)) ::
              getN rest.length (zAdd p z1)
                (setN rest (zAdd p z1) (ZMap.set p v c)) := by
                rfl
        _ = ZMap.get p (ZMap.set p v c) :: rest := by
          rw [hhead, ih]
        _ = v :: rest := by
          congr 1
          change PMap.get (ZIndexed.index p)
            (PMap.set (ZIndexed.index p) v c) = v
          exact pmap_get_set_same_memproof _ _ _

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps

namespace Mem

theorem getN_exten : getN_extenStatement := by
  intro c1 c2 n
  induction n with
  | zero =>
      intro p h
      rfl
  | succ n ih =>
      intro p h
      have hhead : ZMap.get p c1 = ZMap.get p c2 := by
        apply h p
        constructor
        · change intOfZ p ≤ intOfZ p
          omega
        · change intOfZ p < intOfZ (zAdd p (zOfNat (Nat.succ n)))
          have hnat : Int.ofNat (Nat.succ n) = Int.ofNat n + 1 := by
            simpa using (Int.ofNat_add_ofNat n 1).symm
          rw [intOfZ_zadd_mem, intOfZ_zofnat_mem, hnat]
          have hnonneg : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg _
          omega
      have htail :
          getN n (zAdd p z1) c1 = getN n (zAdd p z1) c2 := by
        apply ih (p := zAdd p z1)
        intro i hi
        apply h i
        rcases hi with ⟨hi_lo, hi_hi⟩
        constructor
        · change intOfZ p ≤ intOfZ i
          change intOfZ (zAdd p z1) ≤ intOfZ i at hi_lo
          rw [intOfZ_add_one] at hi_lo
          omega
        · change intOfZ i < intOfZ (zAdd p (zOfNat (Nat.succ n)))
          change intOfZ i < intOfZ (zAdd (zAdd p z1) (zOfNat n)) at hi_hi
          have hnat : Int.ofNat (Nat.succ n) = Int.ofNat n + 1 := by
            simpa using (Int.ofNat_add_ofNat n 1).symm
          rw [intOfZ_zadd_mem, intOfZ_zofnat_mem, hnat]
          rw [intOfZ_zadd_mem, intOfZ_zadd_mem, intOfZ_zofnat_mem] at hi_hi
          have hz1 : intOfZ z1 = (1 : Int) := by rfl
          rw [hz1] at hi_hi
          omega
      change ZMap.get p c1 :: getN n (zAdd p z1) c1 =
        ZMap.get p c2 :: getN n (zAdd p z1) c2
      rw [hhead, htail]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps

namespace Mem

theorem getN_setN_disjoint : getN_setN_disjointStatement := by
  intro vl q c n p hdis
  apply getN_exten
  intro i hi
  apply setN_other
  intro r hr
  intro hri
  subst r
  exact hdis i hi hr

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps

namespace Mem

theorem getN_setN_outside : getN_setN_outsideStatement := by
  intro vl q c n p h
  apply getN_setN_disjoint vl q c n p
  exact CompCert4Lean.Lib.Intv.disjoint_range _ _ h

theorem setN_default : setN_defaultStatement := by
  intro vl q c
  exact setNDefault vl q c

theorem nextblock_empty : nextblock_emptyStatement := by
  rfl

theorem valid_access_load : valid_access_loadStatement := by
  intro m chunk b ofs hvalid
  refine ⟨CompCert4Lean.Common.Memdata.decode_val chunk
      (getN (CompCert4Lean.Common.Memdata.size_chunk_nat chunk) ofs
        (PMap.get b m.mem_contents)), ?_⟩
  unfold load
  cases hdec : valid_access_dec m chunk b ofs CompCert4Lean.Common.Memtype.Readable with
  | left hproof =>
      simp [boolOfSumbool, hdec]
  | right hnproof =>
      exact False.elim (hnproof hvalid)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

theorem load_valid_access : load_valid_accessStatement := by
  intro m chunk b ofs v hload
  unfold load at hload
  cases hdec : valid_access_dec m chunk b ofs Readable with
  | left hvalid => exact hvalid
  | right hinvalid => simp [boolOfSumbool, hdec] at hload

theorem load_result : load_resultStatement := by
  intro chunk m b ofs v hload
  unfold load at hload
  cases hdec : valid_access_dec m chunk b ofs Readable with
  | left hvalid =>
      simp [boolOfSumbool, hdec] at hload
      exact hload.symm
  | right hinvalid => simp [boolOfSumbool, hdec] at hload

theorem load_type : load_typeStatement := by
  intro m chunk b ofs v hload
  rw [load_result chunk m b ofs v hload]
  exact CompCert4Lean.Common.Memdata.decode_val_type chunk _

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem loadbytes_range_perm : loadbytes_range_permStatement := by
  intro m b ofs len bytes hload
  unfold loadbytes at hload
  cases hdec : range_perm_dec m b ofs (zAdd ofs len) Cur Readable with
  | left hperm =>
      exact hperm
  | right hnperm =>
      simp [boolOfSumbool, hdec] at hload

theorem loadbytes_load : loadbytes_loadStatement := by
  intro chunk m b ofs bytes hload halign
  unfold loadbytes at hload
  unfold load
  cases hdec : range_perm_dec m b ofs (zAdd ofs (size_chunk chunk)) Cur Readable with
  | right hnperm =>
      simp [boolOfSumbool, hdec] at hload
  | left hperm =>
      have hbytes : bytes = getN (zToNat (size_chunk chunk)) ofs
          (PMap.get b m.mem_contents) := by
        simpa [boolOfSumbool, hdec] using hload.symm
      cases halign' : zdivide_dec (align_chunk chunk) ofs with
      | right hnalign =>
          exact False.elim (hnalign halign)
      | left halign_dec =>
          simp [valid_access_dec, boolOfSumbool, hdec, halign', hbytes,
            size_chunk_nat]

theorem load_bool_int8_unsigned : load_bool_int8_unsignedStatement := by
  intro m b ofs
  unfold load
  change
    (if boolOfSumbool (valid_access_dec m Mbool b ofs Readable) then
        some (decode_val Mbool (getN 1 ofs (PMap.get b m.mem_contents)))
      else none) =
      option_map Val.norm_bool
        (if boolOfSumbool (valid_access_dec m Mint8unsigned b ofs Readable) then
            some (decode_val Mint8unsigned (getN 1 ofs (PMap.get b m.mem_contents)))
          else none)
  have hbool_eq :
      boolOfSumbool (valid_access_dec m Mbool b ofs Readable) =
        boolOfSumbool (valid_access_dec m Mint8unsigned b ofs Readable) := by
    have hs : size_chunk Mbool = size_chunk Mint8unsigned := by rfl
    have ha : align_chunk Mbool = align_chunk Mint8unsigned := by rfl
    have hvalid_bool (chunk : AST.memory_chunk) :
        boolOfSumbool (valid_access_dec m chunk b ofs Readable) =
          (boolOfSumbool
              (range_perm_dec m b ofs (zAdd ofs (size_chunk chunk)) Cur Readable) &&
            boolOfSumbool (zdivide_dec (align_chunk chunk) ofs)) := by
      unfold valid_access_dec
      cases hr : range_perm_dec m b ofs (zAdd ofs (size_chunk chunk)) Cur Readable with
      | right hn => simp [hr, boolOfSumbool]
      | left hp =>
          cases hd : zdivide_dec (align_chunk chunk) ofs with
          | left h => simp [hr, hd, boolOfSumbool]
          | right h => simp [hr, hd, boolOfSumbool]
    have hrange :
        boolOfSumbool
              (range_perm_dec m b ofs (zAdd ofs (size_chunk Mbool)) Cur Readable) =
          boolOfSumbool
              (range_perm_dec m b ofs (zAdd ofs (size_chunk Mint8unsigned)) Cur Readable) := by
      cases hp : range_perm_dec m b ofs (zAdd ofs (size_chunk Mbool)) Cur Readable with
      | left hpp =>
          have hpp' : range_perm m b ofs (zAdd ofs (size_chunk Mint8unsigned)) Cur Readable := by
            simpa [hs] using hpp
          cases hq : range_perm_dec m b ofs (zAdd ofs (size_chunk Mint8unsigned)) Cur Readable with
          | left _ => rfl
          | right hn => exact False.elim (hn hpp')
      | right hnp =>
          have hnp' : ¬ range_perm m b ofs (zAdd ofs (size_chunk Mint8unsigned)) Cur Readable := by
            intro hq
            apply hnp
            simpa [hs] using hq
          cases hq : range_perm_dec m b ofs (zAdd ofs (size_chunk Mint8unsigned)) Cur Readable with
          | left hp => exact False.elim (hnp' hp)
          | right _ => rfl
    have hdivide :
        boolOfSumbool (zdivide_dec (align_chunk Mbool) ofs) =
          boolOfSumbool (zdivide_dec (align_chunk Mint8unsigned) ofs) := by
      cases hp : zdivide_dec (align_chunk Mbool) ofs with
      | left hpp =>
          have hpp' : zDivide (align_chunk Mint8unsigned) ofs := by
            simpa [ha] using hpp
          cases hq : zdivide_dec (align_chunk Mint8unsigned) ofs with
          | left _ => rfl
          | right hn => exact False.elim (hn hpp')
      | right hnp =>
          have hnp' : ¬ zDivide (align_chunk Mint8unsigned) ofs := by
            intro hq
            apply hnp
            simpa [ha] using hq
          cases hq : zdivide_dec (align_chunk Mint8unsigned) ofs with
          | left hp => exact False.elim (hnp' hp)
          | right _ => rfl
    rw [hvalid_bool Mbool, hvalid_bool Mint8unsigned, hrange, hdivide]
  rw [hbool_eq]
  cases hbool : boolOfSumbool (valid_access_dec m Mint8unsigned b ofs Readable) with
  | false =>
      simp [hbool]
      rfl
  | true =>
      have hdecode : decode_val Mbool (getN 1 ofs (PMap.get b m.mem_contents)) =
          Val.norm_bool (decode_val Mint8unsigned
            (getN 1 ofs (PMap.get b m.mem_contents))) := by
        unfold decode_val
        cases hp : proj_bytes (getN 1 ofs (PMap.get b m.mem_contents)) with
        | none => simp [hp, Val.norm_bool]
        | some bl => simp [hp]
      simpa [hbool, option_map, hdecode]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem load_loadbytes : load_loadbytesStatement := by
  intro chunk m b ofs v hload
  refine ⟨getN (size_chunk_nat chunk) ofs (PMap.get b m.mem_contents), ?_, ?_⟩
  · have hperm : range_perm m b ofs (zAdd ofs (size_chunk chunk)) Cur Readable :=
      (load_valid_access m chunk b ofs v hload).1
    unfold loadbytes
    cases hdec : range_perm_dec m b ofs (zAdd ofs (size_chunk chunk)) Cur Readable with
    | left _ => simp [boolOfSumbool, hdec, size_chunk_nat]
    | right hnot => exact False.elim (hnot hperm)
  · exact load_result chunk m b ofs v hload

theorem getN_length : getN_lengthStatement := by
  intro c n p
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [getN, ih]

theorem loadbytes_length : loadbytes_lengthStatement := by
  intro m b ofs n bytes hload
  unfold loadbytes at hload
  cases hdec : range_perm_dec m b ofs (zAdd ofs n) Cur Readable with
  | left _ =>
      simp [boolOfSumbool, hdec] at hload
      subst bytes
      exact getN_length (PMap.get b m.mem_contents) (zToNat n) ofs
  | right _ => simp [boolOfSumbool, hdec] at hload

theorem loadbytes_empty : loadbytes_emptyStatement := by
  intro m b ofs n hn
  unfold loadbytes
  have hperm : range_perm m b ofs (zAdd ofs n) Cur Readable := by
    apply range_perm_vacuous
    change intOfZ (zAdd ofs n) ≤ intOfZ ofs
    change intOfZ (zOfInt (intOfZ ofs + intOfZ n)) ≤ intOfZ ofs
    rw [intOfZ_zOfInt]
    change intOfZ n ≤ 0 at hn
    omega
  have hnat : zToNat n = 0 := Z_to_nat_neg n hn
  cases hdec : range_perm_dec m b ofs (zAdd ofs n) Cur Readable with
  | left _ => simp [boolOfSumbool, hdec, hnat, getN]
  | right hnot => exact False.elim (hnot hperm)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem zadd_succ_nat_memproof (p : Z) (n : Nat) :
    zAdd (zAdd p z1) (zOfNat n) = zAdd p (zOfNat (Nat.succ n)) := by
  apply intOfZ_injective
  simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem]
  have hnat : Int.ofNat (Nat.succ n) = Int.ofNat n + 1 := by
    simpa using (Int.ofNat_add_ofNat n 1).symm
  have hz1 : intOfZ z1 = (1 : Int) := by rfl
  rw [hnat, hz1]
  omega

theorem getN_concat : getN_concatStatement := by
  intro c n1
  induction n1 with
  | zero =>
      intro n2 p
      have hz0 : zAdd p (zOfNat 0) = p := by
        apply intOfZ_injective
        simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem]
        simp
      rw [show 0 + n2 = n2 by omega]
      simp only [getN, List.nil_append]
      rw [hz0]
  | succ n1 ih =>
      intro n2 p
      rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
      simp only [getN, List.cons_append]
      rw [ih]
      rw [zadd_succ_nat_memproof]

end Mem

end CompCert4Lean.Common.Memory
namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem zToNat_add_nonneg_memproof (a b : Z)
    (ha : zLe z0 a) (hb : zLe z0 b) :
    zToNat (zAdd a b) = zToNat a + zToNat b := by
  change Int.toNat (intOfZ (zAdd a b)) =
    Int.toNat (intOfZ a) + Int.toNat (intOfZ b)
  rw [intOfZ_zadd_mem]
  have ha' : 0 ≤ intOfZ a := ha
  have hb' : 0 ≤ intOfZ b := hb
  have hia : Int.ofNat (Int.toNat (intOfZ a)) = intOfZ a :=
    Int.toNat_of_nonneg ha'
  have hib : Int.ofNat (Int.toNat (intOfZ b)) = intOfZ b :=
    Int.toNat_of_nonneg hb'
  have hsum_nonneg : 0 ≤ intOfZ a + intOfZ b := by omega
  exact Int.toNat_add ha' hb'

theorem loadbytes_concat : loadbytes_concatStatement := by
  intro m b ofs n1 n2 bytes1 bytes2 h1 h2 hn1 hn2
  unfold loadbytes at h1 h2 ⊢
  cases hdec1 : range_perm_dec m b ofs (zAdd ofs n1) Cur Readable with
  | right hn => simp [boolOfSumbool, hdec1] at h1
  | left hr1 =>
      cases hdec2 : range_perm_dec m b (zAdd ofs n1)
          (zAdd (zAdd ofs n1) n2) Cur Readable with
      | right hn => simp [boolOfSumbool, hdec2] at h2
      | left hr2 =>
          have hperm : range_perm m b ofs (zAdd ofs (zAdd n1 n2)) Cur Readable := by
            intro ofs0 hof
            by_cases hlt : intOfZ ofs0 < intOfZ (zAdd ofs n1)
            · apply hr1 ofs0
              constructor
              · exact hof.1
              · change intOfZ ofs0 < intOfZ (zAdd ofs n1)
                exact hlt
            · apply hr2 ofs0
              constructor
              · have hmid : intOfZ (zAdd ofs n1) ≤ intOfZ ofs0 := by omega
                change intOfZ (zAdd ofs n1) ≤ intOfZ ofs0
                exact hmid
              · change intOfZ ofs0 < intOfZ (zAdd (zAdd ofs n1) n2)
                change intOfZ ofs ≤ intOfZ ofs0 ∧
                  intOfZ ofs0 < intOfZ (zAdd ofs (zAdd n1 n2)) at hof
                have hsum :
                    intOfZ (zAdd (zAdd ofs n1) n2) =
                      intOfZ (zAdd ofs (zAdd n1 n2)) := by
                  rw [intOfZ_zadd_mem, intOfZ_zadd_mem,
                    intOfZ_zadd_mem, intOfZ_zadd_mem]
                  omega
                rw [hsum]
                exact hof.2
          have hnadd : zToNat (zAdd n1 n2) = zToNat n1 + zToNat n2 :=
            zToNat_add_nonneg_memproof n1 n2 hn1 hn2
          simp [boolOfSumbool, hdec1] at h1
          simp [boolOfSumbool, hdec2] at h2
          cases hdec3 : range_perm_dec m b ofs (zAdd ofs (zAdd n1 n2)) Cur Readable with
          | right hn => exact False.elim (hn hperm)
          | left _ =>
            simp [boolOfSumbool, hdec3]
            rw [hnadd]
            rw [getN_concat]
            have hn1z : zOfNat (zToNat n1) = n1 :=
              (ZArith.Znat.Z2Nat.id n1 hn1)
            rw [hn1z]
            rw [h1, h2]

theorem loadbytes_split : loadbytes_splitStatement := by
  intro m b ofs n1 n2 bytes hload hn1 hn2
  unfold loadbytes at hload ⊢
  cases hdec : range_perm_dec m b ofs (zAdd ofs (zAdd n1 n2)) Cur Readable with
  | right hn => simp [boolOfSumbool, hdec] at hload
  | left hr =>
      have hr1 : range_perm m b ofs (zAdd ofs n1) Cur Readable := by
        intro ofs0 hof
        apply hr ofs0
        constructor
        · exact hof.1
        · change intOfZ ofs0 < intOfZ (zAdd ofs (zAdd n1 n2))
          change intOfZ ofs ≤ intOfZ ofs0 ∧
            intOfZ ofs0 < intOfZ (zAdd ofs n1) at hof
          have hofs :
              intOfZ (zAdd ofs (zAdd n1 n2)) =
                intOfZ ofs + intOfZ n1 + intOfZ n2 := by
            rw [intOfZ_zadd_mem, intOfZ_zadd_mem]
            simp [Int.add_assoc]
          have hn2' : (0 : Int) ≤ intOfZ n2 := hn2
          rw [hofs]
          have hlt1 : intOfZ ofs0 < intOfZ ofs + intOfZ n1 := by
            simpa only [intOfZ_zadd_mem] using hof.2
          omega
      have hr2 : range_perm m b (zAdd ofs n1)
          (zAdd (zAdd ofs n1) n2) Cur Readable := by
        intro ofs0 hof
        apply hr ofs0
        constructor
        · rcases hof with ⟨hoflo, hofhi⟩
          change intOfZ (zAdd ofs n1) ≤ intOfZ ofs0 at hoflo
          change intOfZ ofs ≤ intOfZ ofs0
          have hmid : intOfZ ofs + intOfZ n1 ≤ intOfZ ofs0 := by
            simpa only [intOfZ_zadd_mem] using hoflo
          have hn1' : (0 : Int) ≤ intOfZ n1 := hn1
          omega
        · rcases hof with ⟨hoflo, hofhi⟩
          change intOfZ ofs0 < intOfZ (zAdd ofs (zAdd n1 n2))
          have hupper :
              intOfZ (zAdd (zAdd ofs n1) n2) =
                intOfZ (zAdd ofs (zAdd n1 n2)) := by
            rw [intOfZ_zadd_mem, intOfZ_zadd_mem,
              intOfZ_zadd_mem, intOfZ_zadd_mem]
            simp [Int.add_assoc]
          change intOfZ ofs0 < intOfZ (zAdd (zAdd ofs n1) n2) at hofhi
          rw [← hupper]
          exact hofhi
      have hnadd : zToNat (zAdd n1 n2) = zToNat n1 + zToNat n2 :=
        zToNat_add_nonneg_memproof n1 n2 hn1 hn2
      have hn1z : zOfNat (zToNat n1) = n1 :=
        (ZArith.Znat.Z2Nat.id n1 hn1)
      simp [boolOfSumbool, hdec] at hload
      rw [hnadd, getN_concat, hn1z] at hload
      cases hdec1 : range_perm_dec m b ofs (zAdd ofs n1) Cur Readable with
      | right hn => exact False.elim (hn hr1)
      | left _ =>
          cases hdec2 : range_perm_dec m b (zAdd ofs n1)
              (zAdd (zAdd ofs n1) n2) Cur Readable with
          | right hn => exact False.elim (hn hr2)
          | left _ =>
              refine ⟨getN (zToNat n1) ofs (PMap.get b m.mem_contents),
                getN (zToNat n2) (zAdd ofs n1) (PMap.get b m.mem_contents), ?_, ?_, ?_⟩
              · simp [boolOfSumbool, hdec1]
              · simp [boolOfSumbool, hdec2]
              · exact hload.symm

theorem load_int64_split : load_int64_splitStatement := by
  intro m b ofs v hload hptr
  simp [CompCert4Lean.X86_64.Archi.ptr64] at hptr

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem addressing_int64_split : addressing_int64_splitStatement := by
  intro i hptr hdiv
  simp [CompCert4Lean.X86_64.Archi.ptr64] at hptr

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
namespace Mem
theorem loadv_int64_split : loadv_int64_splitStatement := by
  intro m a v hload hptr
  simp [CompCert4Lean.X86_64.Archi.ptr64] at hptr
end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

def valid_access_store : valid_access_storeStatement := by
  intro m1 chunk b ofs v hvalid
  unfold store
  cases hdec : valid_access_dec m1 chunk b ofs Memtype.Writable with
  | left hproof =>
      simp [boolOfSumbool, hdec]
      exact ⟨_, rfl⟩
  | right hnproof =>
      exact False.elim (hnproof hvalid)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem store_access : store_accessStatement := by
  intro chunk m1 b ofs v m2 hstore
  unfold store at hstore
  split at hstore
  · cases hstore
    rfl
  · cases hstore

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem store_mem_contents : store_mem_contentsStatement := by
  intro chunk m1 b ofs v m2 hstore
  unfold store at hstore
  split at hstore
  · cases hstore
    rfl
  · cases hstore

theorem perm_store_1 : perm_store_1Statement := by
  intro chunk m1 b ofs v m2 hstore b' ofs' k p hperm
  unfold store at hstore
  split at hstore
  · cases hstore
    exact hperm
  · cases hstore

theorem perm_store_2 : perm_store_2Statement := by
  intro chunk m1 b ofs v m2 hstore b' ofs' k p hperm
  unfold store at hstore
  split at hstore
  · cases hstore
    exact hperm
  · cases hstore

theorem nextblock_store : nextblock_storeStatement := by
  intro chunk m1 b ofs v m2 hstore
  unfold store at hstore
  split at hstore
  · cases hstore
    rfl
  · cases hstore

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem store_valid_block_1 : store_valid_block_1Statement := by
  intro chunk m1 b ofs v m2 hstore b' hvalid
  unfold valid_block at hvalid ⊢
  have hnext : m2.nextblock = m1.nextblock :=
    nextblock_store chunk m1 b ofs v m2 hstore
  rw [hnext]
  exact hvalid

theorem store_valid_access_1 : store_valid_access_1Statement := by
  intro chunk m1 b ofs v m2 hstore chunk' b' ofs' p hvalid
  unfold valid_access at hvalid ⊢
  rcases hvalid with ⟨hrange, halign⟩
  constructor
  · intro ofs0 hof
    exact perm_store_1 chunk m1 b ofs v m2 hstore b' ofs0 Memtype.Cur p
      (hrange ofs0 hof)
  · exact halign

theorem store_valid_access_3 : store_valid_access_3Statement := by
  intro chunk m1 b ofs v m2 hstore
  unfold store at hstore
  cases hdec : valid_access_dec m1 chunk b ofs Memtype.Writable with
  | left hvalid =>
      simp [boolOfSumbool, hdec] at hstore
      exact hvalid
  | right hnot =>
      simp [boolOfSumbool, hdec] at hstore

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
namespace Mem

theorem loadbytes_store_same : loadbytes_store_sameStatement := by
  intro chunk m1 b ofs v m2 hstore
  have hv : valid_access m2 chunk b ofs Readable := by
    apply store_valid_access_1 chunk m1 b ofs v m2 hstore chunk b ofs Readable
    exact valid_access_implies m1 chunk b ofs Writable Readable
      (store_valid_access_3 chunk m1 b ofs v m2 hstore) perm_W_R
  have hrange : range_perm m2 b ofs (zAdd ofs (size_chunk chunk)) Cur Readable := hv.1
  unfold loadbytes
  cases hdec : range_perm_dec m2 b ofs (zAdd ofs (size_chunk chunk)) Cur Readable with
  | right hn => exact False.elim (hn hrange)
  | left hp =>
      simp [boolOfSumbool, hdec]
      rw [store_mem_contents chunk m1 b ofs v m2 hstore, pmapGetSetSame]
      change getN (size_chunk_nat chunk) ofs
        (setN (encode_val chunk v) ofs (PMap.get b m1.mem_contents)) =
        encode_val chunk v
      rw [← CompCert4Lean.Common.Memdata.encode_val_length]
      rw [getN_setN_same]

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
namespace Mem

theorem load_store_other : load_store_otherStatement := by
  intro chunk m1 b ofs v m2 hstore chunk' b' ofs' hcond
  have valid_access_2_to_1 : ∀ {ch b0 o p},
      valid_access m2 ch b0 o p → valid_access m1 ch b0 o p := by
    intro ch b0 o p hv
    unfold valid_access at hv ⊢
    constructor
    · intro o0 ho0
      exact perm_store_2 chunk m1 b ofs v m2 hstore b0 o0 Memtype.Cur p
        (hv.1 o0 ho0)
    · exact hv.2
  unfold load
  cases hdec1 : valid_access_dec m1 chunk' b' ofs' Readable with
  | right hn1 =>
      have hn2 : ¬ valid_access m2 chunk' b' ofs' Readable := by
        intro h2
        exact hn1 (valid_access_2_to_1 h2)
      cases hdec2 : valid_access_dec m2 chunk' b' ofs' Readable with
      | left h2 => exact False.elim (hn2 h2)
      | right _ => simp [boolOfSumbool, hdec1, hdec2]
  | left h1 =>
      have h2 : valid_access m2 chunk' b' ofs' Readable :=
        store_valid_access_1 chunk m1 b ofs v m2 hstore chunk' b' ofs' Readable h1
      cases hdec2 : valid_access_dec m2 chunk' b' ofs' Readable with
      | right hn2 => exact False.elim (hn2 h2)
      | left _ =>
          simp only [boolOfSumbool, hdec1, hdec2, ↓reduceIte]
          congr 1
          rw [store_mem_contents chunk m1 b ofs v m2 hstore]
          by_cases hb : b' = b
          · subst b'
            rw [pmapGetSetSame]
            have hget : getN (size_chunk_nat chunk') ofs'
                (setN (encode_val chunk v) ofs (PMap.get b m1.mem_contents)) =
                getN (size_chunk_nat chunk') ofs' (PMap.get b m1.mem_contents) := by
              apply getN_setN_outside (encode_val chunk v) ofs
              have hsize : zOfNat (size_chunk_nat chunk') = size_chunk chunk' := by
                cases chunk' <;> rfl
              have hsize0 : zOfNat (size_chunk_nat chunk) = size_chunk chunk := by
                cases chunk <;> rfl
              rcases hcond with hneq | hleft | hright
              · exact False.elim (hneq rfl)
              · left
                simpa [hsize] using hleft
              · right
                have hlen : (encode_val chunk v).length = size_chunk_nat chunk :=
                  CompCert4Lean.Common.Memdata.encode_val_length chunk v
                simpa [hsize0, hlen] using hright
            rw [hget]
          · rw [pmapGetSetOther _ _ _ _ hb]

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
namespace Mem

theorem loadbytes_store_other : loadbytes_store_otherStatement := by
  intro chunk m1 b ofs v m2 hstore b' ofs' n hcond
  have range_perm_1_to_2 :
      range_perm m1 b' ofs' (zAdd ofs' n) Cur Readable →
        range_perm m2 b' ofs' (zAdd ofs' n) Cur Readable := by
    intro hrange o ho
    exact perm_store_1 chunk m1 b ofs v m2 hstore b' o Cur Readable (hrange o ho)
  have range_perm_2_to_1 :
      range_perm m2 b' ofs' (zAdd ofs' n) Cur Readable →
        range_perm m1 b' ofs' (zAdd ofs' n) Cur Readable := by
    intro hrange o ho
    exact perm_store_2 chunk m1 b ofs v m2 hstore b' o Cur Readable (hrange o ho)
  unfold loadbytes
  cases hdec1 : range_perm_dec m1 b' ofs' (zAdd ofs' n) Cur Readable with
  | right hn1 =>
      have hn2 : ¬ range_perm m2 b' ofs' (zAdd ofs' n) Cur Readable := by
        intro h2
        exact hn1 (range_perm_2_to_1 h2)
      cases hdec2 : range_perm_dec m2 b' ofs' (zAdd ofs' n) Cur Readable with
      | left h2 => exact False.elim (hn2 h2)
      | right _ => simp [boolOfSumbool, hdec1, hdec2]
  | left h1 =>
      have h2 : range_perm m2 b' ofs' (zAdd ofs' n) Cur Readable :=
        range_perm_1_to_2 h1
      cases hdec2 : range_perm_dec m2 b' ofs' (zAdd ofs' n) Cur Readable with
      | right hn2 => exact False.elim (hn2 h2)
      | left _ =>
          simp only [boolOfSumbool, hdec1, hdec2, ↓reduceIte]
          congr 1
          rw [store_mem_contents chunk m1 b ofs v m2 hstore]
          by_cases hb : b' = b
          · subst b'
            rw [pmapGetSetSame]
            by_cases hn : zLe n z0
            · have hnat : zToNat n = 0 := Z_to_nat_neg n hn
              simp [hnat, getN]
            · have hnnonneg : zLe z0 n := by
                change ¬ intOfZ n ≤ intOfZ z0 at hn
                change intOfZ z0 ≤ intOfZ n
                omega
              have hnat : zOfNat (zToNat n) = n :=
                ZArith.Znat.Z2Nat.id n hnnonneg
              have hsize : zOfNat (encode_val chunk v).length = size_chunk chunk := by
                rw [CompCert4Lean.Common.Memdata.encode_val_length]
                cases chunk <;> rfl
              apply getN_setN_outside (encode_val chunk v) ofs
              rcases hcond with hneq | hnonpos | hleft | hright
              · exact False.elim (hneq rfl)
              · exact False.elim (hn hnonpos)
              · left
                simpa only [hnat] using hleft
              · right
                simpa only [hsize] using hright
          · rw [pmapGetSetOther _ _ _ _ hb]

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Lib.Maps
namespace Mem

theorem setN_in : setN_inStatement := by
  intro vl
  induction vl with
  | nil =>
      intro p q c h
      have hfalse : False := by
        have hlo := h.1
        have hlt := h.2
        change intOfZ p ≤ intOfZ q at hlo
        change intOfZ q < intOfZ (zAdd p (zOfNat (List.length ([] : List memval)))) at hlt
        rw [show List.length ([] : List memval) = 0 by rfl]
          at hlt
        rw [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hlt
        have hzero : Int.ofNat 0 = 0 := by rfl
        rw [hzero] at hlt
        omega
      exact hfalse.elim
  | cons v rest ih =>
      intro p q c h
      by_cases hpq : q = p
      · subst q
        have hhead :
            ZMap.get p (setN rest (zAdd p z1) (ZMap.set p v c)) =
              ZMap.get p (ZMap.set p v c) := by
          apply setN_other
          intro r hr
          intro hrp
          subst r
          have hrlo := hr.1
          change intOfZ (zAdd p z1) ≤ intOfZ p at hrlo
          rw [intOfZ_add_one] at hrlo
          omega
        have hset : ZMap.get p (ZMap.set p v c) = v := by
          change PMap.get (ZIndexed.index p)
            (PMap.set (ZIndexed.index p) v c) = v
          exact pmap_get_set_same_memproof _ _ _
        change ZMap.get p (setN rest (zAdd p z1) (ZMap.set p v c)) ∈ v :: rest
        rw [hhead, hset]
        exact List.mem_cons_self
      · right
        apply ih (p := zAdd p z1) (q := q) (c := ZMap.set p v c)
        constructor
        · have hlo := h.1
          have hne : intOfZ q ≠ intOfZ p := by
            intro heq
            apply hpq
            exact intOfZ_injective heq
          change intOfZ (zAdd p z1) ≤ intOfZ q
          change intOfZ p ≤ intOfZ q at hlo
          rw [intOfZ_add_one]
          omega
        · have hhi := h.2
          change intOfZ q <
            intOfZ (zAdd p (zOfNat (List.length (v :: rest)))) at hhi
          change intOfZ q <
            intOfZ (zAdd (zAdd p z1) (zOfNat rest.length))
          have hnat : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := by
            simpa using (Int.ofNat_add_ofNat rest.length 1).symm
          rw [show (v :: rest).length = rest.length + 1 by rfl]
            at hhi
          rw [intOfZ_zadd_mem, intOfZ_zofnat_mem, hnat] at hhi
          rw [intOfZ_zadd_mem, intOfZ_zadd_mem, intOfZ_zofnat_mem]
          have hz1 : intOfZ z1 = (1 : Int) := by rfl
          rw [hz1]
          omega

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps

namespace Mem

theorem getN_in : getN_inStatement := by
  intro c q n
  induction n with
  | zero =>
      intro p h
      rcases h with ⟨hpq, hqp⟩
      change intOfZ p ≤ intOfZ q at hpq
      change intOfZ q < intOfZ (zAdd p (zOfNat 0)) at hqp
      rw [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hqp
      have hqp' : intOfZ q < intOfZ p := by simpa using hqp
      omega
  | succ n ih =>
      intro p h
      simp only [getN, List.mem_cons]
      by_cases hpq : p = q
      · subst q
        exact Or.inl rfl
      · right
        apply ih (p := zAdd p z1)
        rcases h with ⟨hpq', hqend⟩
        constructor
        · change intOfZ (zAdd p z1) ≤ intOfZ q
          change intOfZ p ≤ intOfZ q at hpq'
          have hpqne : intOfZ p ≠ intOfZ q := by
            intro heq
            apply hpq
            exact intOfZ_injective heq
          rw [intOfZ_add_one]
          omega
        · change intOfZ q <
              intOfZ (zAdd (zAdd p z1) (zOfNat n))
          change intOfZ q < intOfZ (zAdd p (zOfNat (Nat.succ n))) at hqend
          have hnat : Int.ofNat (Nat.succ n) = Int.ofNat n + 1 := by
            simpa using (Int.ofNat_add_ofNat n 1).symm
          rw [intOfZ_zadd_mem, intOfZ_zofnat_mem, hnat] at hqend
          rw [intOfZ_zadd_mem, intOfZ_zadd_mem, intOfZ_zofnat_mem]
          have hz1 : intOfZ z1 = (1 : Int) := by rfl
          rw [hz1]
          omega

end Mem

end CompCert4Lean.Common.Memory
namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
namespace Mem

theorem load_store_overlap : load_store_overlapStatement := by
  intro chunk m1 b ofs v m2 chunk' ofs' v' hstore hload hleft hright
  obtain ⟨sz, hsz⟩ := size_chunk_nat_pos chunk
  obtain ⟨sz', hsz'⟩ := size_chunk_nat_pos chunk'
  have hloadres := load_result chunk' m2 b ofs' v' hload
  let c := PMap.get b m1.mem_contents
  let c' := setN (encode_val chunk v) ofs c
  have hloadc : v' = decode_val chunk' (getN (size_chunk_nat chunk') ofs' c') := by
    simpa [c, c', store_mem_contents chunk m1 b ofs v m2 hstore,
      pmapGetSetSame] using hloadres
  cases henc : encode_val chunk v with
  | nil =>
      have hlen := encode_val_length chunk v
      rw [henc, hsz] at hlen
      simp at hlen
  | cons mv1 mvl =>
      have hshapeEnc : shape_encoding chunk v (mv1 :: mvl) := by
        rw [← henc]
        exact encode_val_shape chunk v
      have hlen : (mv1 :: mvl).length = size_chunk_nat chunk := by
        simpa [henc] using (encode_val_length chunk v)
      let mv1' := ZMap.get ofs' c'
      let mvl' := getN sz' (zAdd ofs' z1) c'
      have hloadc' : v' = decode_val chunk' (mv1' :: mvl') := by
        rw [hsz'] at hloadc
        simpa [getN, mv1', mvl'] using hloadc
      have hshapeDec : shape_decoding chunk' (mv1' :: mvl') v' := by
        rw [hloadc']
        exact decode_val_shape chunk' mv1' mvl'
      have hhead : ZMap.get ofs c' = mv1 := by
        dsimp [c']
        rw [henc]
        change ZMap.get ofs (setN mvl (zAdd ofs z1) (ZMap.set ofs mv1 c)) = mv1
        have htail : ZMap.get ofs (setN mvl (zAdd ofs z1) (ZMap.set ofs mv1 c)) =
            ZMap.get ofs (ZMap.set ofs mv1 c) := by
          apply setN_other
          intro r hr
          rcases hr with ⟨hrlo, hrhi⟩
          intro hro
          subst r
          change intOfZ (zAdd ofs z1) ≤ intOfZ ofs at hrlo
          rw [intOfZ_add_one] at hrlo
          omega
        rw [htail]
        change PMap.get (ZIndexed.index ofs) (PMap.set (ZIndexed.index ofs) mv1 c) = mv1
        exact pmap_get_set_same_memproof _ _ _
      refine ⟨mv1, mvl, mv1', mvl', hshapeEnc, hshapeDec, ?_⟩
      by_cases heq : ofs' = ofs
      · left
        subst ofs'
        constructor
        · rfl
        · simpa [mv1'] using hhead
      · have hneInt : intOfZ ofs ≠ intOfZ ofs' := by
          intro he
          apply heq
          exact (intOfZ_injective he).symm
        by_cases hlt : zLt ofs ofs'
        · right
          left
          constructor
          · exact hlt
          · dsimp [mv1', c']
            rw [henc]
            change ZMap.get ofs' (setN mvl (zAdd ofs z1) (ZMap.set ofs mv1 c)) ∈ mvl
            apply setN_in
            constructor
            · change intOfZ (zAdd ofs z1) ≤ intOfZ ofs'
              change intOfZ ofs < intOfZ ofs' at hlt
              rw [intOfZ_add_one]
              omega
            · change intOfZ ofs' < intOfZ (zAdd (zAdd ofs z1) (zOfNat mvl.length))
              have hsize : zOfNat (mv1 :: mvl).length = size_chunk chunk := by
                rw [hlen]
                cases chunk <;> rfl
              change intOfZ ofs' < intOfZ (zAdd ofs (size_chunk chunk)) at hright
              rw [show (mv1 :: mvl).length = mvl.length + 1 by rfl] at hsize
              have hsizeInt : intOfZ (size_chunk chunk) = Int.ofNat mvl.length + 1 := by
                have hh := congrArg intOfZ hsize
                rw [intOfZ_zofnat_mem] at hh
                change Int.ofNat (mvl.length + 1) = intOfZ (size_chunk chunk) at hh
                have hnat : Int.ofNat (mvl.length + 1) = Int.ofNat mvl.length + 1 := by
                  simpa using (Int.ofNat_add_ofNat mvl.length 1).symm
                rw [hnat] at hh
                exact hh.symm
              have hz1 : intOfZ z1 = (1 : Int) := by rfl
              rw [intOfZ_zadd_mem, intOfZ_zadd_mem, intOfZ_zofnat_mem, hz1]
              rw [intOfZ_zadd_mem, hsizeInt] at hright
              omega
        · right
          right
          constructor
          · change intOfZ ofs' < intOfZ ofs
            have hlt' : ¬ intOfZ ofs < intOfZ ofs' := by
              intro h'
              apply hlt
              change intOfZ ofs < intOfZ ofs'
              exact h'
            omega
          · dsimp [mvl']
            rw [← hhead]
            apply getN_in
            constructor
            · change intOfZ (zAdd ofs' z1) ≤ intOfZ ofs
              have hlt' : intOfZ ofs' < intOfZ ofs := by
                have hnot : ¬ intOfZ ofs < intOfZ ofs' := by
                  intro h'
                  apply hlt
                  change intOfZ ofs < intOfZ ofs'
                  exact h'
                omega
              rw [intOfZ_add_one]
              omega
            · change intOfZ ofs < intOfZ (zAdd (zAdd ofs' z1) (zOfNat sz'))
              change intOfZ ofs < intOfZ (zAdd ofs' (size_chunk chunk')) at hleft
              have hsize' : intOfZ (size_chunk chunk') = Int.ofNat sz' + 1 := by
                have hnat : intOfZ (size_chunk chunk') = Int.ofNat (size_chunk_nat chunk') := by
                  cases chunk' <;> rfl
                rw [hnat, hsz']
                simpa using (Int.ofNat_add_ofNat sz' 1).symm
              simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hleft ⊢
              rw [hsize'] at hleft
              have hz1 : intOfZ z1 = (1 : Int) := by rfl
              simp [hz1] at hleft ⊢
              omega

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
namespace Mem

theorem compat_pointer_chunks_true : compat_pointer_chunks_trueStatement := by
  intro chunk1 chunk2 h1 h2 hq
  rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [Memdata.quantity_chunk, compat_pointer_chunks] at hq ⊢

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
namespace Mem

theorem load_pointer_store : load_pointer_storeStatement := by
  intro chunk m1 b ofs v m2 chunk' b' ofs' v_b v_o hstore hload
  by_cases hb : b' = b
  · subst b'
    by_cases hleft : zLe (zAdd ofs' (size_chunk chunk')) ofs
    · exact Or.inr (Or.inr (Or.inl hleft))
    by_cases hright : zLe (zAdd ofs (size_chunk chunk)) ofs'
    · exact Or.inr (Or.inr (Or.inr hright))
    have hlt1 : zLt ofs (zAdd ofs' (size_chunk chunk')) := by
      change intOfZ ofs < intOfZ (zAdd ofs' (size_chunk chunk'))
      change ¬ intOfZ (zAdd ofs' (size_chunk chunk')) ≤ intOfZ ofs at hleft
      omega
    have hlt2 : zLt ofs' (zAdd ofs (size_chunk chunk)) := by
      change intOfZ ofs' < intOfZ (zAdd ofs (size_chunk chunk))
      change ¬ intOfZ (zAdd ofs (size_chunk chunk)) ≤ intOfZ ofs' at hright
      omega
    obtain ⟨mv1, mvl, mv1', mvl', henc, hdec, hcases⟩ :=
      load_store_overlap chunk m1 b ofs v m2 chunk' ofs' (Vptr v_b v_o)
        hstore hload hlt1 hlt2
    have hdec_inv : ∀ (mv : memval) (tail : List memval) (w : val),
        shape_decoding chunk' (mv :: tail) w →
        w = Vptr v_b v_o →
        ∃ vv q i, mv = Fragment vv q i ∧
          (chunk' = Mint32 ∨ chunk' = Many32 ∨ chunk' = Mint64 ∨ chunk' = Many64) ∧
          q = quantity_chunk chunk' ∧
          Nat.succ i = size_quantity_nat q ∧
          Vptr v_b v_o = Val.load_result chunk' vv := by
      intro mv tail w hh hw
      cases hh with
      | fragment vv q i mvl hch hq hi htail =>
          exact ⟨vv, q, i, by simp, hch, hq, hi, hw.symm⟩
      | shape_decoding_b bb mvl vv hv htail =>
          exfalso
          simpa [hw] using hv
      | shape_decoding_u mvl =>
          cases hw
    have hdec_tail : ∀ (mv : memval) (head : memval) (tail : List memval) (w : val),
        shape_decoding chunk' (head :: tail) w →
        w = Vptr v_b v_o →
        mv ∈ tail →
        ∃ vv q j, mv = Fragment vv q j ∧
          Nat.succ j ≠ size_quantity_nat q := by
      intro mv head tail w hh hw hm
      cases hh with
      | fragment vv q i mvl hch hq hi htail =>
          obtain ⟨j, hj, hjne⟩ := htail mv hm
          exact ⟨vv, q, j, hj, hjne⟩
      | shape_decoding_b bb mvl vv hv htail =>
          exact False.elim (by simpa [hw] using hv)
      | shape_decoding_u mvl =>
          cases hw
    cases hcases with
    | inl heq =>
        rcases heq with ⟨heqofs, heqmv⟩
        subst ofs'
        obtain ⟨vv, q, i, hmv, hchunk', hq', hi', hval⟩ :=
          hdec_inv mv1' mvl' (Vptr v_b v_o) hdec rfl
        subst mv1'
        have henc' : v = vv ∧
            (chunk = Mint32 ∨ chunk = Many32 ∨ chunk = Mint64 ∨ chunk = Many64) ∧
            q = quantity_chunk chunk := by
          cases henc with
          | fragment q0 i0 tail0 hch hq0 hi0 htail0 => simp_all
          | bytes b0 tail0 hv htail => simp_all
          | undef tail0 htail => simp_all
        have hvv : vv = Vptr v_b v_o := by
          cases chunk' <;> cases vv <;>
            simp only [Val.load_result, CompCert4Lean.X86_64.Archi.ptr64] at hval
          all_goals try contradiction
          all_goals cases hval; rfl
        have hcomp : compat_pointer_chunks chunk chunk' := by
          exact compat_pointer_chunks_true chunk chunk' henc'.2.1 hchunk'
            (by rw [← henc'.2.2, hq'])
        exact Or.inl ⟨by simpa [hvv] using henc'.1, hcomp, rfl, rfl⟩
    | inr hrest =>
        cases hrest with
        | inl hgt =>
            rcases hgt with ⟨_, hmem⟩
            cases henc with
            | fragment q0 i0 tail0 hch hq0 hi0 htail0 =>
                obtain ⟨j, hj, hjne⟩ := htail0 mv1' hmem
                obtain ⟨vv, q', i', hmv, hch', hq', hi', hval'⟩ :=
                  hdec_inv mv1' mvl' (Vptr v_b v_o) hdec rfl
                rw [hmv] at hj
                have hiTmp := hi'
                have hqTmp := hq'
                cases hj
                exact False.elim (hjne (by simpa [hq0, hqTmp] using hiTmp))
            | bytes b0 tail0 hv htail0 =>
                obtain ⟨b', hb'⟩ := htail0 mv1' hmem
                obtain ⟨vv, q', i', hmv, hch', hq', hi', hval'⟩ :=
                  hdec_inv mv1' mvl' (Vptr v_b v_o) hdec rfl
                rw [hmv] at hb'
                cases hb'
            | undef tail0 htail0 =>
                have hmveq : mv1' = Undef := htail0 mv1' hmem
                obtain ⟨vv, q', i', hmv, hch', hq', hi', hval'⟩ :=
                  hdec_inv mv1' mvl' (Vptr v_b v_o) hdec rfl
                rw [hmv] at hmveq
                cases hmveq
        | inr hlt =>
            rcases hlt with ⟨_, hmem⟩
            obtain ⟨jv, qv, j, hj, hjne⟩ :=
              hdec_tail mv1 mv1' mvl' (Vptr v_b v_o) hdec rfl hmem
            cases henc with
            | fragment q0 i0 tail0 hch hq0 hi0 htail0 =>
                have hi0Tmp := hi0
                cases hj
                exact False.elim (hjne (by simpa [hq0] using hi0Tmp))
            | bytes b0 tail0 hv htail0 =>
                cases hj
            | undef tail0 htail0 =>
                cases hj
  · exact Or.inr (Or.inl hb)

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem store_similar_chunks : store_similar_chunksStatement := by
  intro chunk1 chunk2 v1 v2 m b ofs hencode halign
  have hsizeNat : size_chunk_nat chunk1 = size_chunk_nat chunk2 := by
    have hlength := congrArg List.length hencode
    rw [CompCert4Lean.Common.Memdata.encode_val_length chunk1 v1,
      CompCert4Lean.Common.Memdata.encode_val_length chunk2 v2] at hlength
    exact hlength
  have hsize : size_chunk chunk1 = size_chunk chunk2 := by
    rw [size_chunk_conv chunk1, size_chunk_conv chunk2, hsizeNat]
  have hvalid :
      valid_access m chunk1 b ofs Writable ↔
        valid_access m chunk2 b ofs Writable := by
    unfold valid_access
    rw [hsize, halign]
  unfold store
  cases hdec1 : valid_access_dec m chunk1 b ofs Writable with
  | left hv1 =>
      cases hdec2 : valid_access_dec m chunk2 b ofs Writable with
      | left hv2 => simp [boolOfSumbool, hdec1, hdec2, hencode]
      | right hnv2 => exact False.elim (hnv2 (hvalid.mp hv1))
  | right hnv1 =>
      cases hdec2 : valid_access_dec m chunk2 b ofs Writable with
      | left hv2 => exact False.elim (hnv1 (hvalid.mpr hv2))
      | right hnv2 => simp [boolOfSumbool, hdec1, hdec2]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem store_bool_unsigned_8 : store_bool_unsigned_8Statement := by
  intro m b ofs v
  apply store_similar_chunks
  · cases v <;> rfl
  · rfl

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem store_signed_unsigned_8 : store_signed_unsigned_8Statement := by
  intro m b ofs v
  apply store_similar_chunks
  · exact CompCert4Lean.Common.Memdata.encode_val_int8_signed_unsigned v
  · rfl

theorem store_signed_unsigned_16 : store_signed_unsigned_16Statement := by
  intro m b ofs v
  apply store_similar_chunks
  · exact CompCert4Lean.Common.Memdata.encode_val_int16_signed_unsigned v
  · rfl

def range_perm_storebytes : range_perm_storebytesStatement := by
  intro m1 b ofs bytes hperm
  unfold storebytes
  cases hdec : range_perm_dec m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable with
  | left _ =>
      simp [boolOfSumbool, hdec]
      exact ⟨_, rfl⟩
  | right hn =>
      exact False.elim (hn hperm)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem storebytes_store : storebytes_storeStatement := by
  intro m1 b ofs chunk v m2 hstore halign
  have hlen : zOfNat (encode_val chunk v).length = size_chunk chunk := by
    rw [CompCert4Lean.Common.Memdata.encode_val_length, size_chunk_conv]
  unfold storebytes at hstore
  cases hdec : range_perm_dec m1 b ofs (zAdd ofs (zOfNat (encode_val chunk v).length))
      Cur Writable with
  | right hn =>
      simp [boolOfSumbool, hdec] at hstore
  | left hr =>
      have hr' : range_perm m1 b ofs (zAdd ofs (size_chunk chunk)) Cur Writable := by
        simpa [hlen] using hr
      have hv : valid_access m1 chunk b ofs Writable := ⟨hr', halign⟩
      unfold store
      cases hvalid : valid_access_dec m1 chunk b ofs Writable with
      | right hnvalid => exact False.elim (hnvalid hv)
      | left hp =>
          simp [boolOfSumbool, hvalid, hdec, hlen] at hstore ⊢
          exact hstore

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem store_storebytes : store_storebytesStatement := by
  intro m1 b ofs chunk v m2 hstore
  have hlen : zOfNat (encode_val chunk v).length = size_chunk chunk := by
    rw [CompCert4Lean.Common.Memdata.encode_val_length, size_chunk_conv]
  unfold store at hstore
  cases hvalid : valid_access_dec m1 chunk b ofs Writable with
  | right _ => simp [boolOfSumbool, hvalid] at hstore
  | left hv =>
      have hr :
          range_perm m1 b ofs (zAdd ofs (zOfNat (encode_val chunk v).length)) Cur Writable := by
        simpa [hlen] using hv.1
      unfold storebytes
      cases hdec : range_perm_dec m1 b ofs
          (zAdd ofs (zOfNat (encode_val chunk v).length)) Cur Writable with
      | right hn => exact False.elim (hn hr)
      | left _ =>
          simp [boolOfSumbool, hvalid, hdec, hlen] at hstore ⊢
          exact hstore

theorem storebytes_access : storebytes_accessStatement := by
  intro m1 b ofs bytes m2 hstore
  unfold storebytes at hstore
  cases hdec : range_perm_dec m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable with
  | right _ => simp [boolOfSumbool, hdec] at hstore
  | left _ =>
      simp [boolOfSumbool, hdec] at hstore
      subst m2
      rfl

theorem storebytes_mem_contents : storebytes_mem_contentsStatement := by
  intro m1 b ofs bytes m2 hstore
  unfold storebytes at hstore
  cases hdec : range_perm_dec m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable with
  | right _ => simp [boolOfSumbool, hdec] at hstore
  | left _ =>
      simp [boolOfSumbool, hdec] at hstore
      subst m2
      rfl

theorem perm_storebytes_1 : perm_storebytes_1Statement := by
  intro m1 b ofs bytes m2 hstore b' ofs' k p hp
  unfold perm at hp ⊢
  rw [storebytes_access m1 b ofs bytes m2 hstore]
  exact hp

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem storebytes_range_perm : storebytes_range_permStatement := by
  intro m1 b ofs bytes m2 hstore
  unfold storebytes at hstore
  cases hdec : range_perm_dec m1 b ofs (zAdd ofs (zOfNat bytes.length))
      CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Writable with
  | right _ => simp [boolOfSumbool, hdec] at hstore
  | left hr =>
      simp [boolOfSumbool, hdec] at hstore
      exact hr

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem perm_storebytes_2 : perm_storebytes_2Statement := by
  intro m1 b ofs bytes m2 hstore b' ofs' k p hp
  unfold perm at hp ⊢
  rw [CompCert4Lean.Common.Memory.Mem.storebytes_access m1 b ofs bytes m2 hstore] at hp
  exact hp

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem nextblock_storebytes : nextblock_storebytesStatement := by
  intro m1 b ofs bytes m2 hstore
  unfold storebytes at hstore
  cases hdec : range_perm_dec m1 b ofs (zAdd ofs (zOfNat bytes.length))
      CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Writable with
  | right _ => simp [boolOfSumbool, hdec] at hstore
  | left _ =>
      simp [boolOfSumbool, hdec] at hstore
      subst m2
      rfl

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem storebytes_valid_block_1 : storebytes_valid_block_1Statement := by
  intro m1 b ofs bytes m2 hstore b' hb
  unfold valid_block at hb ⊢
  rw [nextblock_storebytes m1 b ofs bytes m2 hstore]
  exact hb

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

theorem loadbytes_storebytes_same : loadbytes_storebytes_sameStatement := by
  intro m1 b ofs bytes m2 hstore
  have hperm : range_perm m2 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Readable := by
    intro ofs0 hof
    apply perm_storebytes_1 m1 b ofs bytes m2 hstore b ofs0 Cur Readable
    have hperm1 : range_perm m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Writable :=
      storebytes_range_perm m1 b ofs bytes m2 hstore
    have hperm1r : range_perm m1 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Readable :=
      range_perm_implies m1 b ofs (zAdd ofs (zOfNat bytes.length))
        Cur Writable Readable hperm1 perm_W_R
    exact hperm1r ofs0 hof
  unfold loadbytes
  cases hdec : range_perm_dec m2 b ofs (zAdd ofs (zOfNat bytes.length)) Cur Readable with
  | right hn => exact False.elim (hn hperm)
  | left _ =>
      simp [boolOfSumbool, hdec]
      rw [storebytes_mem_contents m1 b ofs bytes m2 hstore, pmapGetSetSame]
      exact getN_setN_same bytes ofs (PMap.get b m1.mem_contents)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem loadbytes_storebytes_disjoint_aux : loadbytes_storebytes_disjointStatement := by
  intro m1 b ofs bytes m2 hstore b' ofs' len hlen hcond
  have range_perm_1_to_2 :
      range_perm m1 b' ofs' (zAdd ofs' len) Cur Readable ->
        range_perm m2 b' ofs' (zAdd ofs' len) Cur Readable := by
    intro hrange o ho
    exact perm_storebytes_1 m1 b ofs bytes m2 hstore b' o Cur Readable
      (hrange o ho)
  have range_perm_2_to_1 :
      range_perm m2 b' ofs' (zAdd ofs' len) Cur Readable ->
        range_perm m1 b' ofs' (zAdd ofs' len) Cur Readable := by
    intro hrange o ho
    exact perm_storebytes_2 m1 b ofs bytes m2 hstore b' o Cur Readable
      (hrange o ho)
  unfold loadbytes
  cases hdec1 : range_perm_dec m1 b' ofs' (zAdd ofs' len) Cur Readable with
  | right hn1 =>
      have hn2 : ¬ range_perm m2 b' ofs' (zAdd ofs' len) Cur Readable := by
        intro h2
        exact hn1 (range_perm_2_to_1 h2)
      cases hdec2 : range_perm_dec m2 b' ofs' (zAdd ofs' len) Cur Readable with
      | left h2 => exact False.elim (hn2 h2)
      | right _ => simp [boolOfSumbool, hdec1, hdec2]
  | left h1 =>
      have h2 : range_perm m2 b' ofs' (zAdd ofs' len) Cur Readable :=
        range_perm_1_to_2 h1
      cases hdec2 : range_perm_dec m2 b' ofs' (zAdd ofs' len) Cur Readable with
      | right hn2 => exact False.elim (hn2 h2)
      | left _ =>
          simp only [boolOfSumbool, hdec1, hdec2, ↓reduceIte]
          congr 1
          rw [storebytes_mem_contents m1 b ofs bytes m2 hstore]
          by_cases hb : b' = b
          · subst b'
            rw [pmapGetSetSame]
            have hnat : zOfNat (zToNat len) = len :=
              CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.Znat.Z2Nat.id len hlen
            apply getN_setN_disjoint bytes ofs (PMap.get b m1.mem_contents)
              (zToNat len) ofs'
            rcases hcond with hneq | hdis
            · exact False.elim (hneq rfl)
            · simpa only [hnat] using hdis
          · rw [pmapGetSetOther _ _ _ _ hb]

theorem loadbytes_storebytes_other : loadbytes_storebytes_otherStatement := by
  intro m1 b ofs bytes m2 hstore b' ofs' len hlen hcond
  apply loadbytes_storebytes_disjoint_aux m1 b ofs bytes m2 hstore b' ofs' len hlen
  rcases hcond with hneq | hleft | hright
  · exact Or.inl hneq
  · exact Or.inr (CompCert4Lean.Lib.Intv.disjoint_range _ _ (Or.inl hleft))
  · exact Or.inr (CompCert4Lean.Lib.Intv.disjoint_range _ _ (Or.inr hright))

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

theorem load_storebytes_other : load_storebytes_otherStatement := by
  intro m1 b ofs bytes m2 hstore chunk b' ofs' hcond
  have valid_access_1_to_2 : ∀ {ch b0 o p},
      valid_access m1 ch b0 o p → valid_access m2 ch b0 o p := by
    intro ch b0 o p hv
    unfold valid_access at hv ⊢
    constructor
    · intro o0 ho0
      exact perm_storebytes_1 m1 b ofs bytes m2 hstore b0 o0 Memtype.Cur p
        (hv.1 o0 ho0)
    · exact hv.2
  have valid_access_2_to_1 : ∀ {ch b0 o p},
      valid_access m2 ch b0 o p → valid_access m1 ch b0 o p := by
    intro ch b0 o p hv
    unfold valid_access at hv ⊢
    constructor
    · intro o0 ho0
      exact perm_storebytes_2 m1 b ofs bytes m2 hstore b0 o0 Memtype.Cur p
        (hv.1 o0 ho0)
    · exact hv.2
  unfold load
  cases hdec1 : valid_access_dec m1 chunk b' ofs' Readable with
  | right hn1 =>
      have hn2 : ¬ valid_access m2 chunk b' ofs' Readable := by
        intro h2
        exact hn1 (valid_access_2_to_1 h2)
      cases hdec2 : valid_access_dec m2 chunk b' ofs' Readable with
      | left h2 => exact False.elim (hn2 h2)
      | right _ => simp [boolOfSumbool, hdec1, hdec2]
  | left h1 =>
      have h2 : valid_access m2 chunk b' ofs' Readable :=
        valid_access_1_to_2 h1
      cases hdec2 : valid_access_dec m2 chunk b' ofs' Readable with
      | right hn2 => exact False.elim (hn2 h2)
      | left _ =>
          simp only [boolOfSumbool, hdec1, hdec2, ↓reduceIte]
          congr 1
          rw [storebytes_mem_contents m1 b ofs bytes m2 hstore]
          by_cases hb : b' = b
          · subst b'
            rw [pmapGetSetSame]
            have hget : getN (size_chunk_nat chunk) ofs'
                (setN bytes ofs (PMap.get b m1.mem_contents)) =
                getN (size_chunk_nat chunk) ofs' (PMap.get b m1.mem_contents) := by
              apply getN_setN_outside bytes ofs
              have hsize : zOfNat (size_chunk_nat chunk) = size_chunk chunk := by
                cases chunk <;> rfl
              rcases hcond with hneq | hleft | hright
              · exact False.elim (hneq rfl)
              · left
                simpa [hsize] using hleft
              · right
                exact hright
            rw [hget]
          · rw [pmapGetSetOther _ _ _ _ hb]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem setN_concat_zadd_zero_memproof (ofs : Z) :
    zAdd ofs (zOfNat 0) = ofs := by
  apply intOfZ_injective
  simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem]
  simp

private theorem setN_concat_zadd_succ_memproof (ofs : Z) (n : Nat) :
    zAdd ofs (zOfNat (Nat.succ n)) =
      zAdd (zAdd ofs z1) (zOfNat n) := by
  symm
  apply zadd_succ_nat_memproof

theorem setN_concat : setN_concatStatement := by
  intro bytes1 bytes2 ofs c
  induction bytes1 generalizing ofs c with
  | nil =>
      simp only [List.nil_append, List.length_nil, setN]
      rw [setN_concat_zadd_zero_memproof]
  | cons b rest ih =>
      simp only [List.cons_append, List.length_cons, setN]
      rw [ih]
      rw [setN_concat_zadd_succ_memproof]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem storebytes_concat_zadd_len (ofs : Z) (bytes1 bytes2 : List memval) :
    zAdd ofs (zOfNat (bytes1 ++ bytes2).length) =
      zAdd (zAdd ofs (zOfNat bytes1.length)) (zOfNat bytes2.length) := by
  apply intOfZ_injective
  rw [intOfZ_zadd_mem, intOfZ_zofnat_mem,
    intOfZ_zadd_mem, intOfZ_zadd_mem, intOfZ_zofnat_mem,
    intOfZ_zofnat_mem]
  simp only [List.length_append]
  have hnat : Int.ofNat (bytes1.length + bytes2.length) =
      Int.ofNat bytes1.length + Int.ofNat bytes2.length :=
    Int.natCast_add bytes1.length bytes2.length
  rw [hnat]
  omega

theorem storebytes_concat : storebytes_concatStatement := by
  intro m b ofs bytes1 m1 bytes2 m2 h1 h2
  have hlen := storebytes_concat_zadd_len ofs bytes1 bytes2
  unfold storebytes at h1 h2 ⊢
  cases hd1 : range_perm_dec m b ofs (zAdd ofs (zOfNat bytes1.length)) Cur Writable with
  | right hn1 => simp [boolOfSumbool, hd1] at h1
  | left hr1 =>
      cases hd2 : range_perm_dec m1 b (zAdd ofs (zOfNat bytes1.length))
          (zAdd (zAdd ofs (zOfNat bytes1.length)) (zOfNat bytes2.length)) Cur Writable with
      | right hn2 => simp [boolOfSumbool, hd2] at h2
      | left hr2 =>
          have hr : range_perm m b ofs
              (zAdd (zAdd ofs (zOfNat bytes1.length)) (zOfNat bytes2.length)) Cur Writable := by
            intro o ho
            change intOfZ ofs ≤ intOfZ o ∧
              intOfZ o < intOfZ (zAdd (zAdd ofs (zOfNat bytes1.length))
                (zOfNat bytes2.length)) at ho
            by_cases hbefore : intOfZ o < intOfZ (zAdd ofs (zOfNat bytes1.length))
            · apply hr1 o
              constructor
              · exact ho.1
              · exact hbefore
            · apply perm_storebytes_2 m b ofs bytes1 m1 h1 b o Cur Writable
                (hr2 o (by
                  constructor
                  · change intOfZ (zAdd ofs (zOfNat bytes1.length)) ≤ intOfZ o
                    exact Int.le_of_not_gt hbefore
                  · exact ho.2))
          cases hd : range_perm_dec m b ofs
              (zAdd ofs (zOfNat (bytes1 ++ bytes2).length)) Cur Writable with
          | right hn =>
              exfalso
              apply hn
              rw [hlen]
              exact hr
          | left hr' =>
              simp [boolOfSumbool, hd1, hd2, hd, hlen] at h1 h2 ⊢
              subst m1
              subst m2
              simp only [pmapGetSetSame]
              apply mkmem_ext
              · have hmap :
                    PMap.set b (setN bytes2 (zAdd ofs (zOfNat bytes1.length))
                      (setN bytes1 ofs (PMap.get b m.mem_contents)))
                      (PMap.set b (setN bytes1 ofs (PMap.get b m.mem_contents)) m.mem_contents) =
                    PMap.set b (setN bytes2 (zAdd ofs (zOfNat bytes1.length))
                      (setN bytes1 ofs (PMap.get b m.mem_contents))) m.mem_contents :=
                  PMap.set2 (A := ZMap.t memval) b
                    (setN bytes1 ofs (PMap.get b m.mem_contents))
                    (setN bytes2 (zAdd ofs (zOfNat bytes1.length))
                      (setN bytes1 ofs (PMap.get b m.mem_contents))) m.mem_contents
                rw [hmap]
                rw [setN_concat]
              · rfl
              · rfl

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

theorem storebytes_split : storebytes_splitStatement := by
  intro m b ofs bytes1 bytes2 m2 hstore
  have hlen := storebytes_concat_zadd_len ofs bytes1 bytes2
  have hwhole : range_perm m b ofs
      (zAdd ofs (zOfNat (bytes1 ++ bytes2).length)) Cur Writable :=
    storebytes_range_perm m b ofs (bytes1 ++ bytes2) m2 hstore
  have hfirst : range_perm m b ofs
      (zAdd ofs (zOfNat bytes1.length)) Cur Writable := by
    intro ofs0 hof
    apply hwhole ofs0
    constructor
    · exact hof.1
    · change intOfZ ofs0 < intOfZ (zAdd ofs (zOfNat (bytes1 ++ bytes2).length))
      rw [hlen]
      change intOfZ ofs0 < intOfZ
        (zAdd (zAdd ofs (zOfNat bytes1.length)) (zOfNat bytes2.length))
      rw [intOfZ_zadd_mem, intOfZ_zofnat_mem,
        intOfZ_zadd_mem, intOfZ_zofnat_mem]
      change intOfZ ofs0 < intOfZ ofs + Int.ofNat bytes1.length + Int.ofNat bytes2.length
      change intOfZ ofs ≤ intOfZ ofs0 ∧
        intOfZ ofs0 < intOfZ (zAdd ofs (zOfNat bytes1.length)) at hof
      rw [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hof
      have hnonneg : 0 ≤ Int.ofNat bytes2.length := Int.ofNat_zero_le _
      omega
  obtain ⟨m1, hstore1⟩ := range_perm_storebytes m b ofs bytes1 hfirst
  have hsecond : range_perm m1 b
      (zAdd ofs (zOfNat bytes1.length))
      (zAdd (zAdd ofs (zOfNat bytes1.length)) (zOfNat bytes2.length)) Cur Writable := by
    intro ofs0 hof
    apply perm_storebytes_1 m b ofs bytes1 m1 hstore1 b ofs0 Cur Writable
    apply hwhole ofs0
    constructor
    · change intOfZ ofs ≤ intOfZ ofs0
      have hoflo := hof.1
      change intOfZ (zAdd ofs (zOfNat bytes1.length)) ≤ intOfZ ofs0 at hoflo
      rw [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hoflo
      have hnonneg : 0 ≤ Int.ofNat bytes1.length := Int.ofNat_zero_le _
      omega
    · change intOfZ ofs0 < intOfZ (zAdd ofs (zOfNat (bytes1 ++ bytes2).length))
      rw [hlen]
      change intOfZ ofs0 < intOfZ
        (zAdd (zAdd ofs (zOfNat bytes1.length)) (zOfNat bytes2.length))
      exact hof.2
  obtain ⟨m2', hstore2⟩ := range_perm_storebytes m1
    b (zAdd ofs (zOfNat bytes1.length)) bytes2 hsecond
  have hconcat := storebytes_concat m b ofs bytes1 m1 bytes2 m2' hstore1 hstore2
  have heq : some m2 = some m2' := hstore.symm.trans hconcat
  have hm : m2 = m2' := Option.some.inj heq
  subst m2'
  exact ⟨m1, hstore1, hstore2⟩

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem store_int64_split : store_int64_splitStatement := by
  intro m b ofs v m' hstore hptr
  simp [CompCert4Lean.X86_64.Archi.ptr64] at hptr

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem nextblock_alloc : nextblock_allocStatement := by
  intro m1 lo hi m2 b halloc
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  rfl

theorem alloc_result : alloc_resultStatement := by
  intro m1 lo hi m2 b halloc
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  rfl

theorem valid_block_alloc : valid_block_allocStatement := by
  intro m1 lo hi m2 b halloc b' hb'
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  unfold valid_block at hb' ⊢
  change CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat b' <
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat m1.nextblock at hb'
  change CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat b' <
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat (posSucc m1.nextblock)
  have hs := pltSucc m1.nextblock
  change CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat m1.nextblock <
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.posToNat (posSucc m1.nextblock) at hs
  exact Nat.lt_trans hb' hs

theorem storev_int64_split : storev_int64_splitStatement := by
  intro m a v m' hstore hptr
  simp [CompCert4Lean.X86_64.Archi.ptr64] at hptr

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem fresh_block_alloc : fresh_block_allocStatement := by
  intro m1 lo hi m2 b halloc
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  unfold valid_block
  intro hvalid
  exact (Plt_strict _ hvalid)

theorem valid_new_block : valid_new_blockStatement := by
  intro m1 lo hi m2 b halloc
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  unfold valid_block
  exact pltSucc m1.nextblock

theorem perm_alloc_1 : perm_alloc_1Statement := by
  intro m1 lo hi m2 b halloc b' ofs k p hperm
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  unfold perm at hperm ⊢
  by_cases hblock : b' = m1.nextblock
  · subst b'
    rw [pmapGetSetSame]
    by_cases hrange : inRange lo hi ofs
    · simpa [hrange, perm_order'] using (perm_F_any p)
    · simp [hrange]
      have hnone := m1.nextblock_noaccess m1.nextblock ofs k (Plt_strict _)
      rw [hnone] at hperm
      simp [perm_order'] at hperm
  · rw [pmapGetSetOther _ _ _ _ hblock]
    exact hperm

theorem perm_alloc_2 : perm_alloc_2Statement := by
  intro m1 lo hi m2 b halloc ofs k hbounds
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  unfold perm
  rw [pmapGetSetSame]
  have hlo : zLeb lo ofs = true := by
    change (if CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ lo ≤
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs then true else false) = true
    have hle := hbounds.1
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ lo ≤
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs at hle
    simp [hle]
  have hhi : zLtb ofs hi = true := by
    change (if CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs <
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi then true else false) = true
    have hlt := hbounds.2
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs <
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi at hlt
    simp [hlt]
  simpa [inRange, hlo, hhi, perm_order'] using (perm_refl Freeable)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

private theorem scc083_pmap_get_set_spec {A : Type} (i j : positive) (x : A)
    (m : PMap.t A) :
    PMap.get i (PMap.set j x m) = if h : i = j then x else PMap.get i m := by
  by_cases h : i = j
  · subst j
    simp [pmapGetSetSame]
  · simp [pmapGetSetOther _ _ _ _ h, h]

theorem perm_alloc_inv : perm_alloc_invStatement := by
  intro m1 lo hi m2 b halloc b' ofs k p hperm
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  cases heq : eq_block b' m1.nextblock with
  | left hbeq =>
      subst b'
      unfold perm at hperm
      rw [scc083_pmap_get_set_spec] at hperm
      simp at hperm
      unfold perm_order' at hperm
      split at hperm
      · rename_i hIn
        split at hIn
        · rename_i hRange
          simp only [heq]
          change (ZArith.BinInt.Z.leb lo ofs &&
            ZArith.BinInt.Z.ltb ofs hi) = true at hRange
          simp only [Bool.and_eq_true] at hRange
          constructor
          · change intOfZ lo ≤ intOfZ ofs
            simpa [ZArith.BinInt.Z.leb] using hRange.1
          · change intOfZ ofs < intOfZ hi
            simpa [ZArith.BinInt.Z.ltb] using hRange.2
        · simp at hIn
      · simp at hperm
  | right hbneq =>
      unfold perm at hperm
      rw [scc083_pmap_get_set_spec] at hperm
      have hbneq' : b' ≠ m1.nextblock := by
        intro h
        apply hbneq
        exact h
      simp [heq, hbneq, hbneq'] at hperm ⊢
      exact hperm

theorem perm_alloc_3 : perm_alloc_3Statement := by
  intro m1 lo hi m2 b halloc ofs k p hperm
  have hinv := perm_alloc_inv m1 lo hi m2 b halloc b ofs k p hperm
  cases heq : eq_block b b with
  | left _ => simpa [heq] using hinv
  | right hne => exact False.elim (hne rfl)

theorem perm_alloc_4 : perm_alloc_4Statement := by
  intro m1 lo hi m2 b halloc b' ofs k p hperm hne
  have hinv := perm_alloc_inv m1 lo hi m2 b halloc b' ofs k p hperm
  cases heq : eq_block b' b with
  | left hbeq => exact False.elim (hne hbeq)
  | right _ => simpa [heq] using hinv

theorem valid_access_alloc_inv : valid_access_alloc_invStatement := by
  intro m1 lo hi m2 b halloc chunk b' ofs p hvalid
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  cases heq : eq_block b' m1.nextblock with
  | left hbeq =>
      subst b'
      have hsize := CompCert4Lean.Common.Memdata.size_chunk_pos chunk
      have hofs_lt : zLt ofs (zAdd ofs (size_chunk chunk)) := by
        change intOfZ ofs < intOfZ (zAdd ofs (size_chunk chunk))
        unfold zAdd ZArith.BinInt.Z.add
        rw [intOfZ_zOfInt]
        change 0 < intOfZ (size_chunk chunk) at hsize
        omega
      have hperm0 : perm (let m' := alloc m1 lo hi |>.1; m')
          m1.nextblock ofs Cur p := by
        exact hvalid.1 ofs ⟨by change intOfZ ofs ≤ intOfZ ofs; omega, hofs_lt⟩
      have hinv0 := perm_alloc_inv m1 lo hi
        (alloc m1 lo hi).1 m1.nextblock rfl m1.nextblock ofs Cur p hperm0
      have hinv0' : zLe lo ofs ∧ zLt ofs hi := by
        simpa [heq] using hinv0
      let ofs1 : Z := zSub (zAdd ofs (size_chunk chunk)) z1
      have hofs1lo : zLe ofs ofs1 := by
        change intOfZ ofs ≤ intOfZ ofs1
        change intOfZ ofs ≤ intOfZ (zSub (zAdd ofs (size_chunk chunk)) z1)
        unfold zSub ZArith.BinInt.Z.sub
        rw [intOfZ_zOfInt]
        unfold zAdd ZArith.BinInt.Z.add
        rw [intOfZ_zOfInt]
        change 0 < intOfZ (size_chunk chunk) at hsize
        have hz1 : intOfZ z1 = (1 : Int) := by rfl
        rw [hz1]
        have hsize1 : (1 : Int) ≤ intOfZ (size_chunk chunk) := by omega
        omega
      have hofs1hi : zLt ofs1 (zAdd ofs (size_chunk chunk)) := by
        change intOfZ ofs1 < intOfZ (zAdd ofs (size_chunk chunk))
        unfold ofs1 zSub ZArith.BinInt.Z.sub
        rw [intOfZ_zOfInt]
        change intOfZ (zAdd ofs (size_chunk chunk)) - 1 <
          intOfZ (zAdd ofs (size_chunk chunk))
        omega
      have hperm1 : perm (let m' := alloc m1 lo hi |>.1; m')
          m1.nextblock ofs1 Cur p := by
        exact hvalid.1 ofs1 ⟨hofs1lo, hofs1hi⟩
      have hinv1 := perm_alloc_inv m1 lo hi
        (alloc m1 lo hi).1 m1.nextblock rfl m1.nextblock ofs1 Cur p hperm1
      have hinv1' : zLe lo ofs1 ∧ zLt ofs1 hi := by
        simpa [heq] using hinv1
      constructor
      · exact hinv0'.1
      constructor
      · change intOfZ (zAdd ofs (size_chunk chunk)) ≤ intOfZ hi
        unfold zAdd ZArith.BinInt.Z.add
        rw [intOfZ_zOfInt]
        have hupper1 := hinv1'.2
        change intOfZ (zSub (zAdd ofs (size_chunk chunk)) z1) < intOfZ hi at hupper1
        unfold zSub ZArith.BinInt.Z.sub at hupper1
        rw [intOfZ_zOfInt] at hupper1
        have hz1 : intOfZ z1 = (1 : Int) := by rfl
        rw [hz1] at hupper1
        unfold zAdd ZArith.BinInt.Z.add at hupper1
        rw [intOfZ_zOfInt] at hupper1
        omega
      · exact hvalid.2
  | right hbneq =>
      have hresult : valid_access m1 chunk b' ofs p := by
        refine ⟨?_, hvalid.2⟩
        intro ofs' hof'
        have hperm := hvalid.1 ofs' hof'
        have hinv := perm_alloc_inv m1 lo hi
          (alloc m1 lo hi).1 m1.nextblock rfl b' ofs' Cur p hperm
        simpa [heq, hbneq] using hinv
      simpa [heq, hbneq] using hresult

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem load_alloc_unchanged : load_alloc_unchangedStatement := by
  intro m1 lo hi m2 b halloc chunk b' ofs hbvalid
  have hneq : b' ≠ b := by
    intro heq
    subst b'
    have hb : b = m1.nextblock := alloc_result m1 lo hi m2 b halloc
    subst b
    exact Plt_strict _ hbvalid
  cases h1 : valid_access_dec m1 chunk b' ofs Readable with
  | left hv1 =>
      have hv2 : valid_access m2 chunk b' ofs Readable := by
        refine ⟨?_, hv1.2⟩
        intro ofs' hofs'
        exact perm_alloc_1 m1 lo hi m2 b halloc b' ofs' Cur Readable
          (hv1.1 ofs' hofs')
      cases h2 : valid_access_dec m2 chunk b' ofs Readable with
      | left _ =>
          unfold load
          simp [boolOfSumbool, h1, h2]
          have halloc' := halloc
          simp [alloc] at halloc'
          rcases halloc' with ⟨rfl, rfl⟩
          simp [alloc, pmapGetSetOther _ _ _ _ hneq]
      | right hn2 => exact False.elim (hn2 hv2)
  | right hn1 =>
      cases h2 : valid_access_dec m2 chunk b' ofs Readable with
      | left hv2 =>
          have hinv := valid_access_alloc_inv m1 lo hi m2 b halloc
            chunk b' ofs Readable hv2
          cases heq : eq_block b' b with
          | left hbeq => exact False.elim (hneq hbeq)
          | right _ => exact False.elim (hn1 (by simpa [heq] using hinv))
      | right _ =>
          unfold load
          simp [boolOfSumbool, h1, h2]

theorem load_alloc_other : load_alloc_otherStatement := by
  intro m1 lo hi m2 b halloc chunk b' ofs v hload
  have hvalid : valid_access m1 chunk b' ofs Readable :=
    load_valid_access m1 chunk b' ofs v hload
  have hsize := CompCert4Lean.Common.Memdata.size_chunk_pos chunk
  have hofs : zLt ofs (zAdd ofs (size_chunk chunk)) := by
    change intOfZ ofs < intOfZ (zAdd ofs (size_chunk chunk))
    unfold zAdd ZArith.BinInt.Z.add
    rw [intOfZ_zOfInt]
    change 0 < intOfZ (size_chunk chunk) at hsize
    omega
  have hbvalid : valid_block m1 b' :=
    perm_valid_block m1 b' ofs Cur Readable
      (hvalid.1 ofs ⟨by change intOfZ ofs ≤ intOfZ ofs; omega, hofs⟩)
  rw [load_alloc_unchanged m1 lo hi m2 b halloc chunk b' ofs hbvalid]
  exact hload

theorem load_alloc_same : load_alloc_sameStatement := by
  intro m1 lo hi m2 b halloc chunk ofs v hload
  have hres := load_result chunk m2 b ofs v hload
  have halloc' := halloc
  simp [alloc] at halloc'
  rcases halloc' with ⟨rfl, rfl⟩
  rw [hres]
  obtain ⟨n, hn⟩ := CompCert4Lean.Common.Memdata.size_chunk_nat_pos chunk
  simp only [alloc, pmapGetSetSame]
  rw [hn]
  simp only [getN]
  rw [show ZMap.get ofs (ZMap.init Undef) = Undef by rfl]
  exact CompCert4Lean.Common.Memdata.decode_val_undef _ _

theorem load_alloc_same' : load_alloc_same'Statement := by
  intro m1 lo hi m2 b halloc chunk ofs hlo hhi halign
  have hvalidF : valid_access m2 chunk b ofs Freeable := by
    refine ⟨?_, halign⟩
    intro ofs' hofs'
    have hofslo : zLe lo ofs' := by
      change intOfZ lo ≤ intOfZ ofs'
      change intOfZ lo ≤ intOfZ ofs at hlo
      have hofslo' := hofs'.1
      change intOfZ ofs ≤ intOfZ ofs' at hofslo'
      omega
    have hofshi : zLt ofs' hi := by
      change intOfZ ofs' < intOfZ hi
      have hofshi' := hofs'.2
      change intOfZ ofs' < intOfZ (zAdd ofs (size_chunk chunk)) at hofshi'
      change intOfZ (zAdd ofs (size_chunk chunk)) ≤ intOfZ hi at hhi
      unfold zAdd ZArith.BinInt.Z.add at hofshi'
      rw [intOfZ_zOfInt] at hofshi'
      unfold zAdd ZArith.BinInt.Z.add at hhi
      rw [intOfZ_zOfInt] at hhi
      omega
    exact perm_alloc_2 m1 lo hi m2 b halloc ofs' Cur ⟨hofslo, hofshi⟩
  have hvalidR : valid_access m2 chunk b ofs Readable :=
    valid_access_implies m2 chunk b ofs Freeable Readable hvalidF
      (perm_F_any Readable)
  obtain ⟨v, hload⟩ := valid_access_load m2 chunk b ofs hvalidR
  have hv := load_alloc_same m1 lo hi m2 b halloc chunk ofs v hload
  subst v
  exact hload

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem loadbytes_alloc_unchanged : loadbytes_alloc_unchangedStatement := by
  intro m1 lo hi m2 b halloc b' ofs n hbvalid
  have hneq : b' ≠ b := by
    intro heq
    subst b'
    have hb : b = m1.nextblock := by
      have := alloc_result m1 lo hi m2 b halloc
      exact this
    subst b
    exact Plt_strict _ hbvalid
  have h1to2 : ∀ {o},
      perm m1 b' o Cur Readable → perm m2 b' o Cur Readable := by
    intro o hp
    exact perm_alloc_1 m1 lo hi m2 b halloc b' o Cur Readable hp
  have h2to1 : ∀ {o},
      perm m2 b' o Cur Readable → perm m1 b' o Cur Readable := by
    intro o hp
    exact perm_alloc_4 m1 lo hi m2 b halloc b' o Cur Readable hp hneq
  unfold loadbytes
  cases h1 : range_perm_dec m1 b' ofs (zAdd ofs n) Cur Readable with
  | left hv1 =>
      have hv2 : range_perm m2 b' ofs (zAdd ofs n) Cur Readable := by
        intro o ho
        exact h1to2 (hv1 o ho)
      cases h2 : range_perm_dec m2 b' ofs (zAdd ofs n) Cur Readable with
      | left _ =>
          simp [boolOfSumbool, h1, h2]
          have halloc' := halloc
          simp [alloc] at halloc'
          rcases halloc' with ⟨rfl, rfl⟩
          simp [pmapGetSetOther _ _ _ _ hneq]
      | right hn2 => exact False.elim (hn2 hv2)
  | right hn1 =>
      cases h2 : range_perm_dec m2 b' ofs (zAdd ofs n) Cur Readable with
      | left hv2 =>
          apply False.elim
          apply hn1
          intro o ho
          exact h2to1 (hv2 o ho)
      | right _ => simp [boolOfSumbool, h1, h2]

theorem loadbytes_alloc_same : loadbytes_alloc_sameStatement := by
  intro m1 lo hi m2 b halloc n ofs bytes byte hload hmem
  unfold loadbytes at hload
  cases hdec : range_perm_dec m2 b ofs (zAdd ofs n) Cur Readable with
  | right hn => simp [boolOfSumbool, hdec] at hload
  | left _ =>
      have hbytes : bytes = getN (zToNat n) ofs
          (PMap.get b m2.mem_contents) := by
        simpa [boolOfSumbool, hdec] using hload.symm
      subst bytes
      have halloc' := halloc
      simp [alloc] at halloc'
      rcases halloc' with ⟨rfl, rfl⟩
      have hmem' : byte ∈ getN (zToNat n) ofs (ZMap.init Undef) := by
        simpa [alloc, pmapGetSetSame] using hmem
      have hundef : ∀ (k : Nat) (p : Z),
          byte ∈ getN k p (ZMap.init Undef) → byte = Undef := by
        intro k
        induction k with
        | zero => intro p hm; simp [getN] at hm
        | succ k ih =>
            intro p hm
            simp only [getN, List.mem_cons] at hm
            rw [show ZMap.get p (ZMap.init Undef) = Undef by rfl] at hm
            rcases hm with hhead | htail
            · exact hhead
            · exact ih (zAdd p z1) htail
      exact hundef (zToNat n) ofs hmem'

def range_perm_free : range_perm_freeStatement := by
  intro m1 b lo hi hperm
  refine ⟨unchecked_free m1 b lo hi, ?_⟩
  unfold free
  cases hdec : range_perm_dec m1 b lo hi Cur Freeable with
  | left _ => simp [boolOfSumbool, hdec]
  | right hn => exact False.elim (hn hperm)

theorem free_range_perm : free_range_permStatement := by
  intro m1 bf lo hi m2 hfree
  unfold free at hfree
  cases hdec : range_perm_dec m1 bf lo hi Cur Freeable with
  | left hperm => exact hperm
  | right _ => simp [boolOfSumbool, hdec] at hfree

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem free_result : free_resultStatement := by
  intro m1 bf lo hi m2 hfree
  unfold free at hfree
  cases hdec : range_perm_dec m1 bf lo hi Cur Freeable with
  | left _ =>
      simp [boolOfSumbool, hdec] at hfree
      cases hfree
      rfl
  | right _ =>
      simp [boolOfSumbool, hdec] at hfree

theorem nextblock_free : nextblock_freeStatement := by
  intro m1 bf lo hi m2 hfree
  have hresult := free_result m1 bf lo hi m2 hfree
  rw [hresult]
  rfl

theorem perm_free_1 : perm_free_1Statement := by
  intro m1 bf lo hi m2 hfree b ofs k p hout hp
  have hresult := free_result m1 bf lo hi m2 hfree
  rw [hresult]
  unfold perm unchecked_free
  simp only
  by_cases hblock : b = bf
  · subst b
    rw [pmapGetSetSame]
    split
    · rename_i hin
      exfalso
      rcases hout with hne | hlt | hge
      · exact hne rfl
      · change intOfZ ofs < intOfZ lo at hlt
        have hin' := hin
        change (zLeb lo ofs && zLtb ofs hi) = true at hin'
        have hlo : intOfZ lo ≤ intOfZ ofs := by
          simpa [ZArith.BinInt.Z.leb] using (Bool.and_eq_true_iff.mp hin').1
        omega
      · change intOfZ hi ≤ intOfZ ofs at hge
        have hin' := hin
        change (zLeb lo ofs && zLtb ofs hi) = true at hin'
        have hhi : intOfZ ofs < intOfZ hi := by
          simpa [ZArith.BinInt.Z.ltb] using (Bool.and_eq_true_iff.mp hin').2
        omega
    · exact hp
  · rw [pmapGetSetOther _ _ _ _ hblock]
    exact hp

theorem perm_free_2 : perm_free_2Statement := by
  intro m1 bf lo hi m2 hfree ofs k p hbounds hp
  have hresult := free_result m1 bf lo hi m2 hfree
  rw [hresult] at hp
  unfold perm unchecked_free at hp
  simp only at hp
  rw [pmapGetSetSame] at hp
  split at hp
  · exact hp
  · rename_i hnot
    apply hnot
    change (zLeb lo ofs && zLtb ofs hi) = true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · change (if intOfZ lo ≤ intOfZ ofs then true else false) = true
      have hle := hbounds.1
      change intOfZ lo ≤ intOfZ ofs at hle
      simp [hle]
    · change (if intOfZ ofs < intOfZ hi then true else false) = true
      have hlt := hbounds.2
      change intOfZ ofs < intOfZ hi at hlt
      simp [hlt]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_free_3 : perm_free_3Statement := by
  intro m1 bf lo hi m2 hfree b ofs k p hp
  unfold free at hfree
  cases hdec : range_perm_dec m1 bf lo hi Cur Freeable with
  | right _ => simp [boolOfSumbool, hdec] at hfree
  | left _ =>
      simp [boolOfSumbool, hdec] at hfree
      cases hfree
      unfold perm at hp ⊢
      unfold unchecked_free at hp
      simp only at hp ⊢
      by_cases hblock : b = bf
      · subst b
        rw [pmapGetSetSame] at hp
        split at hp
        · rename_i hin
          exact False.elim hp
        · exact hp
      · rw [pmapGetSetOther _ _ _ _ hblock] at hp
        exact hp

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_free_inv : perm_free_invStatement := by
  intro m1 bf lo hi m2 hfree b ofs k p hp
  by_cases hblock : b = bf
  · subst b
    by_cases hlo : zLe lo ofs
    · by_cases hhi : zLt ofs hi
      · exact Or.inl ⟨rfl, hlo, hhi⟩
      · right
        apply perm_free_1 m1 bf lo hi m2 hfree bf ofs k p
        right
        right
        change intOfZ hi ≤ intOfZ ofs
        have hhi' : intOfZ hi ≤ intOfZ ofs := by
          simpa [ZArith.BinInt.Z.lt] using hhi
        exact hhi'
        exact hp
    · right
      apply perm_free_1 m1 bf lo hi m2 hfree bf ofs k p
      right
      left
      change intOfZ ofs < intOfZ lo
      have hlo' : intOfZ ofs < intOfZ lo := by
        simpa [ZArith.BinInt.Z.le] using hlo
      exact hlo'
      exact hp
  · right
    apply perm_free_1 m1 bf lo hi m2 hfree b ofs k p
    exact Or.inl hblock
    exact hp

theorem valid_access_free_inv_1 : valid_access_free_inv_1Statement := by
  intro m1 bf lo hi m2 hfree chunk b ofs p hv
  unfold valid_access at hv ⊢
  constructor
  · intro ofs' hofs'
    exact perm_free_3 m1 bf lo hi m2 hfree b ofs' Cur p (hv.1 ofs' hofs')
  · exact hv.2

theorem valid_access_free_1 : valid_access_free_1Statement := by
  intro m1 bf lo hi m2 hfree chunk b ofs p hv hout
  unfold valid_access at hv ⊢
  constructor
  · intro ofs' hofs'
    apply perm_free_1 m1 bf lo hi m2 hfree b ofs' Cur p
    · rcases hout with hne | hge | hlo | hhi
      · exact Or.inl hne
      · right
        by_cases hlt : zLt ofs' lo
        · exact Or.inl hlt
        · right
          change intOfZ hi ≤ intOfZ ofs'
          have hge' : intOfZ hi ≤ intOfZ lo := by
            simpa [ZArith.BinInt.Z.le] using hge
          have hlt' : intOfZ lo ≤ intOfZ ofs' := by
            simpa [ZArith.BinInt.Z.lt] using hlt
          omega
      · right
        left
        change intOfZ ofs' < intOfZ lo
        have hofslt : intOfZ ofs' < intOfZ
            (zAdd ofs (CompCert4Lean.Common.Memdata.size_chunk chunk)) := by
          simpa [ZArith.BinInt.Z.lt] using hofs'.2
        have hlo' : intOfZ
            (zAdd ofs (CompCert4Lean.Common.Memdata.size_chunk chunk)) ≤ intOfZ lo := by
          simpa [ZArith.BinInt.Z.le] using hlo
        omega
      · right
        right
        change intOfZ hi ≤ intOfZ ofs'
        have hhi' : intOfZ hi ≤ intOfZ ofs := by
          simpa [ZArith.BinInt.Z.le] using hhi
        have hofsge : intOfZ ofs ≤ intOfZ ofs' := by
          simpa [ZArith.BinInt.Z.le] using hofs'.1
        omega
    · exact hv.1 ofs' hofs'
  · exact hv.2

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem range_perm_drop_1 : range_perm_drop_1Statement := by
  intro m b lo hi p m' hdrop
  unfold drop_perm at hdrop
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | left hRange => exact hRange
  | right hn => simp [hdec] at hdrop

def range_perm_drop_2 : range_perm_drop_2Statement := by
  intro m b lo hi p hRange
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | left _ =>
      unfold drop_perm
      rw [hdec]
      exact ⟨_, rfl⟩
  | right hn => exact False.elim (hn hRange)

theorem load_free : load_freeStatement := by
  intro m1 bf lo hi m2 hfree chunk b ofs hout
  unfold load
  cases hdec : valid_access_dec m2 chunk b ofs Readable with
  | left hv2 =>
      have hv1 := valid_access_free_inv_1 m1 bf lo hi m2 hfree chunk b ofs Readable hv2
      cases hdec1 : valid_access_dec m1 chunk b ofs Readable with
      | left _ =>
          simp [boolOfSumbool, hdec, hdec1]
          rw [free_result m1 bf lo hi m2 hfree]
          rfl
      | right hn1 => exact False.elim (hn1 hv1)
  | right hn2 =>
      cases hdec1 : valid_access_dec m1 chunk b ofs Readable with
      | left hv1 =>
          exact False.elim
            (hn2 (valid_access_free_1 m1 bf lo hi m2 hfree chunk b ofs Readable hv1 hout))
      | right _ => simp [boolOfSumbool, hdec, hdec1]

theorem loadbytes_free_2 : loadbytes_free_2Statement := by
  intro m1 bf lo hi m2 hfree b ofs n bytes hload
  unfold loadbytes at hload ⊢
  cases hdec2 : range_perm_dec m2 b ofs (zAdd ofs n) Cur Readable with
  | right hn2 => simp [boolOfSumbool, hdec2] at hload
  | left hv2 =>
      have hv1 : range_perm m1 b ofs (zAdd ofs n) Cur Readable := by
        intro ofs' hofs'
        exact perm_free_3 m1 bf lo hi m2 hfree b ofs' Cur Readable (hv2 ofs' hofs')
      cases hdec1 : range_perm_dec m1 b ofs (zAdd ofs n) Cur Readable with
      | right hn1 => exact False.elim (hn1 hv1)
      | left _ =>
          simp [boolOfSumbool, hdec1] at ⊢
          simp [boolOfSumbool, hdec2] at hload
          rw [free_result m1 bf lo hi m2 hfree] at hload
          simpa [unchecked_free] using hload

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_drop_1 : perm_drop_1Statement := by
  intro m b lo hi p m' hdrop ofs k hbounds
  unfold drop_perm at hdrop
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | right _ => simp [hdec] at hdrop
  | left _ =>
      simp [hdec] at hdrop
      cases hdrop
      unfold perm
      rw [pmapGetSetSame]
      simp only [inRange]
      have hlo : zLeb lo ofs = true := by
        change (if intOfZ lo ≤ intOfZ ofs then true else false) = true
        have h := hbounds.1
        change intOfZ lo ≤ intOfZ ofs at h
        simp [h]
      have hhi : zLtb ofs hi = true := by
        change (if intOfZ ofs < intOfZ hi then true else false) = true
        have h := hbounds.2
        change intOfZ ofs < intOfZ hi at h
        simp [h]
      simp [hlo, hhi, perm_order']
      exact perm_refl p

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem nextblock_drop : nextblock_dropStatement := by
  intro m b lo hi p m' hdrop
  unfold drop_perm at hdrop
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | left _ =>
      simp [hdec] at hdrop
      cases hdrop
      rfl
  | right _ => simp [hdec] at hdrop

theorem perm_drop_2 : perm_drop_2Statement := by
  intro m b lo hi p m' hdrop ofs k p' hbounds hperm
  unfold drop_perm at hdrop
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | right _ => simp [hdec] at hdrop
  | left _ =>
      simp [hdec] at hdrop
      cases hdrop
      unfold perm at hperm
      rw [pmapGetSetSame] at hperm
      simp only [inRange] at hperm
      have hlo : zLeb lo ofs = true := by
        change (if intOfZ lo ≤ intOfZ ofs then true else false) = true
        have h := hbounds.1
        change intOfZ lo ≤ intOfZ ofs at h
        simp [h]
      have hhi : zLtb ofs hi = true := by
        change (if intOfZ ofs < intOfZ hi then true else false) = true
        have h := hbounds.2
        change intOfZ ofs < intOfZ hi at h
        simp [h]
      simp [hlo, hhi, perm_order'] at hperm
      exact hperm

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_drop_3 : perm_drop_3Statement := by
  intro m b lo hi p m' hdrop b' ofs k p' hout hperm
  unfold drop_perm at hdrop
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | right _ => simp [hdec] at hdrop
  | left _ =>
      simp [hdec] at hdrop
      cases hdrop
      unfold perm at hperm ⊢
      change perm_order'
        (PMap.get b'
          (PMap.set b
            (fun ofs k => if inRange lo hi ofs then some p
              else (PMap.get b m.mem_access) ofs k)
            m.mem_access)
          ofs k)
        p'
      by_cases hblock : b' = b
      · subst b'
        rw [pmapGetSetSame]
        have hnot : ¬ inRange lo hi ofs := by
          intro hin
          have hbounds : zLe lo ofs ∧ zLt ofs hi := by
            change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi
            change (zLeb lo ofs && zLtb ofs hi) = true at hin
            simp only [Bool.and_eq_true] at hin
            constructor
            · simpa [ZArith.BinInt.Z.leb] using hin.1
            · simpa [ZArith.BinInt.Z.ltb] using hin.2
          have hlo : intOfZ lo ≤ intOfZ ofs := by
            simpa [ZArith.BinInt.Z.le] using hbounds.1
          have hhi : intOfZ ofs < intOfZ hi := by
            simpa [ZArith.BinInt.Z.lt] using hbounds.2
          rcases hout with hne | hlt | hge
          · exact hne rfl
          · change intOfZ ofs < intOfZ lo at hlt
            omega
          · change intOfZ hi ≤ intOfZ ofs at hge
            omega
        simp [hnot] at hperm ⊢
        exact hperm
      · rw [pmapGetSetOther _ _ _ _ hblock]
        exact hperm

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_drop_4 : perm_drop_4Statement := by
  intro m b lo hi p m' hdrop b' ofs k p' hperm
  unfold drop_perm at hdrop
  cases hdec : range_perm_dec m b lo hi Cur Freeable with
  | right _ => simp [hdec] at hdrop
  | left hRange =>
      simp [hdec] at hdrop
      cases hdrop
      unfold perm at hperm ⊢
      change perm_order'
        (PMap.get b'
          (PMap.set b
            (fun ofs k => if inRange lo hi ofs then some p
              else (PMap.get b m.mem_access) ofs k)
            m.mem_access)
          ofs k)
        p' at hperm
      by_cases hblock : b' = b
      · subst b'
        rw [pmapGetSetSame] at hperm
        by_cases hin : inRange lo hi ofs
        · simp [hin] at hperm
          have hbounds : zLe lo ofs ∧ zLt ofs hi := by
            change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi
            change (zLeb lo ofs && zLtb ofs hi) = true at hin
            simp only [Bool.and_eq_true] at hin
            constructor
            · simpa [ZArith.BinInt.Z.leb] using hin.1
            · simpa [ZArith.BinInt.Z.ltb] using hin.2
          have hfree : perm m b ofs Cur Freeable := hRange ofs hbounds
          have hfree' : perm m b ofs k Freeable := by
            cases k with
            | Max => exact perm_cur_max m b ofs Freeable hfree
            | Cur => exact hfree
          have hp : perm m b ofs k p :=
            perm_implies m b ofs k Freeable p hfree' (perm_F_any p)
          exact perm_implies m b ofs k p p' hp hperm
        · simp [hin] at hperm ⊢
          exact hperm
      · rw [pmapGetSetOther _ _ _ _ hblock] at hperm
        exact hperm

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

theorem valid_access_drop_2 : valid_access_drop_2Statement := by
  intro m b lo hi p m' hdrop chunk b' ofs p' hvalid
  rcases hvalid with ⟨hperm, halign⟩
  refine ⟨?_, halign⟩
  intro ofs' hbounds
  exact perm_drop_4 m b lo hi p m' hdrop b' ofs' Cur p'
    (hperm ofs' hbounds)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem valid_access_drop_1 : valid_access_drop_1Statement := by
  intro m b lo hi p m' hdrop chunk b' ofs p' hout hv
  unfold valid_access at hv ⊢
  constructor
  · intro ofs' hofs'
    rcases hout with hne | hlo | hhi | hp
    · exact perm_drop_3 m b lo hi p m' hdrop b' ofs' Cur p'
        (Or.inl hne) (hv.1 ofs' hofs')
    · apply perm_drop_3 m b lo hi p m' hdrop b' ofs' Cur p'
      · right
        by_cases hlt : zLt ofs' lo
        · exact Or.inl hlt
        · right
          change intOfZ hi ≤ intOfZ ofs'
          have hlo' : intOfZ (zAdd ofs (size_chunk chunk)) ≤ intOfZ lo := by
            simpa [ZArith.BinInt.Z.le] using hlo
          have hofslt : intOfZ ofs' < intOfZ (zAdd ofs (size_chunk chunk)) := by
            simpa [ZArith.BinInt.Z.lt] using hofs'.2
          have hlt' : intOfZ lo ≤ intOfZ ofs' := by
            simpa [ZArith.BinInt.Z.lt] using hlt
          omega
      · exact hv.1 ofs' hofs'
    · apply perm_drop_3 m b lo hi p m' hdrop b' ofs' Cur p'
      · right
        right
        change intOfZ hi ≤ intOfZ ofs'
        have hhi' : intOfZ hi ≤ intOfZ ofs := by
          simpa [ZArith.BinInt.Z.le] using hhi
        have hofsge : intOfZ ofs ≤ intOfZ ofs' := by
          simpa [ZArith.BinInt.Z.le] using hofs'.1
        omega
      · exact hv.1 ofs' hofs'
    · by_cases hblock : b' = b
      · by_cases hlt : zLt ofs' lo
        · exact perm_drop_3 m b lo hi p m' hdrop b' ofs' Cur p'
            (Or.inr (Or.inl hlt)) (hv.1 ofs' hofs')
        · by_cases hge : zLe hi ofs'
          · exact perm_drop_3 m b lo hi p m' hdrop b' ofs' Cur p'
              (Or.inr (Or.inr hge)) (hv.1 ofs' hofs')
          · subst b'
            apply perm_implies m' b ofs' Cur p p'
            · apply perm_drop_1 m b lo hi p m' hdrop ofs' Cur
              constructor
              · change intOfZ lo ≤ intOfZ ofs'
                simpa [ZArith.BinInt.Z.lt] using hlt
              · change intOfZ ofs' < intOfZ hi
                simpa [ZArith.BinInt.Z.le] using hge
            · exact hp
      · exact perm_drop_3 m b lo hi p m' hdrop b' ofs' Cur p'
          (Or.inl hblock) (hv.1 ofs' hofs')
  · exact hv.2

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem load_drop : load_dropStatement := by
  intro m b lo hi p m' hdrop chunk b' ofs hout
  unfold load
  cases hdec2 : valid_access_dec m' chunk b' ofs Readable with
  | left hv2 =>
      have hv1 := valid_access_drop_2 m b lo hi p m' hdrop chunk b' ofs Readable hv2
      cases hdec1 : valid_access_dec m chunk b' ofs Readable with
      | left _ =>
          simp [boolOfSumbool, hdec1, hdec2]
          unfold drop_perm at hdrop
          cases hdec : range_perm_dec m b lo hi Cur Freeable with
          | right _ => simp [hdec] at hdrop
          | left _ =>
              simp [hdec] at hdrop
              cases hdrop
              rfl
      | right hn1 => exact False.elim (hn1 hv1)
  | right hn2 =>
      cases hdec1 : valid_access_dec m chunk b' ofs Readable with
      | left hv1 =>
          exact False.elim
            (hn2 (valid_access_drop_1 m b lo hi p m' hdrop chunk b' ofs Readable hout hv1))
      | right _ => simp [boolOfSumbool, hdec1, hdec2]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem perm_inj : perm_injStatement := by
  intro f m1 m2 b1 ofs k p b2 delta hinj hperm hf
  exact hinj.mi_perm b1 b2 delta ofs k p hf hperm

theorem range_perm_inj : range_perm_injStatement := by
  intro f m1 m2 b1 lo hi k p b2 delta hinj hrange hf
  intro ofs' hofs'
  have hzadd (x y : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z) :
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (zAdd x y) =
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ x +
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ y := by
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
      (CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt
        (CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ x +
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ y)) = _
    rw [CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]
  have hzsub (x y : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z) :
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (zSub x y) =
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ x -
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ y := by
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
      (CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt
        (CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ x -
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ y)) = _
    rw [CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]
  have hofs_eq : zAdd (zSub ofs' delta) delta = ofs' := by
    apply CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_injective
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
      (zAdd (zSub ofs' delta) delta) =
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs'
    rw [hzadd, hzsub]
    omega
  rw [← hofs_eq]
  rcases hofs' with ⟨hlower, hupper⟩
  apply perm_inj f m1 m2 b1 (zSub ofs' delta) k p b2 delta hinj
    (hrange (zSub ofs' delta) ?_) hf
  constructor <;>
    change _
  · change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ lo ≤
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (zSub ofs' delta)
    rw [hzsub]
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
      (zAdd lo delta) ≤
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' at hlower
    rw [hzadd] at hlower
    omega
  · change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
      (zSub ofs' delta) < CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi
    rw [hzsub]
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' <
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (zAdd hi delta) at hupper
    rw [hzadd] at hupper
    omega

theorem valid_access_inj : valid_access_injStatement := by
  intro f m1 m2 b1 b2 delta chunk ofs p hinj hf hv
  rcases hv with ⟨hrange, halign⟩
  have hzadd (x y : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z) :
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (zAdd x y) =
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ x +
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ y := by
    change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
      (CompCert4Lean.Foundation.Numbers.Rocq.Coq.zOfInt
        (CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ x +
          CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ y)) = _
    rw [CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]
  have hri := range_perm_inj f m1 m2 b1 ofs
    (zAdd ofs (CompCert4Lean.Common.Memdata.size_chunk chunk))
      CompCert4Lean.Common.Memtype.Cur p b2 delta hinj hrange hf
  constructor
  · intro ofs' hofs'
    apply hri ofs'
    rcases hofs' with ⟨hlower, hupper⟩
    constructor
    · exact hlower
    · change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' <
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
          (zAdd (zAdd ofs (CompCert4Lean.Common.Memdata.size_chunk chunk)) delta)
      rw [hzadd]
      change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' <
        CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
          (zAdd (zAdd ofs delta) (CompCert4Lean.Common.Memdata.size_chunk chunk)) at hupper
      rw [hzadd] at hupper
      rw [hzadd] at *
      omega
  · have hmax : range_perm m1 b1 ofs
        (zAdd ofs (CompCert4Lean.Common.Memdata.size_chunk chunk))
        CompCert4Lean.Common.Memtype.Max p := by
      intro q hq
      exact perm_cur_max m1 b1 q p (hrange q hq)
    apply CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.divide_add_r
      (CompCert4Lean.Common.Memdata.align_chunk chunk) ofs delta halign
    exact hinj.mi_align b1 b2 delta chunk ofs p hf hmax

theorem loadbytes_drop : loadbytes_dropStatement := by
  intro m b lo hi p m' hdrop b' ofs n hout
  unfold loadbytes
  cases hdec2 : range_perm_dec m' b' ofs (zAdd ofs n)
      CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable with
  | left hv2 =>
      have hv1 : range_perm m b' ofs (zAdd ofs n)
          CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable := by
        intro ofs' hofs'
        exact perm_drop_4 m b lo hi p m' hdrop b' ofs'
          CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
          (hv2 ofs' hofs')
      cases hdec1 : range_perm_dec m b' ofs (zAdd ofs n)
          CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable with
      | left _ =>
          simp [boolOfSumbool, hdec1, hdec2]
          unfold drop_perm at hdrop
          cases hdec : range_perm_dec m b lo hi
              CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Freeable with
          | right _ => simp [hdec] at hdrop
          | left _ =>
              simp [hdec] at hdrop
              cases hdrop
              rfl
      | right hn1 => exact False.elim (hn1 hv1)
  | right hn2 =>
      cases hdec1 : range_perm_dec m b' ofs (zAdd ofs n)
          CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable with
      | left hv1 =>
          have hv2 : range_perm m' b' ofs (zAdd ofs n)
              CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable := by
            intro ofs' hofs'
            rcases hout with hne | hlo | hhi | hp
            · exact perm_drop_3 m b lo hi p m' hdrop b' ofs'
                CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
                (Or.inl hne) (hv1 ofs' hofs')
            · apply perm_drop_3 m b lo hi p m' hdrop b' ofs'
                CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
              right
              by_cases hlt : zLt ofs' lo
              · exact Or.inl hlt
              · right
                change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi ≤
                  CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs'
                have hlo' : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ
                    (zAdd ofs n) ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ lo := by
                  simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le] using hlo
                have hofslt : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' <
                    CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (zAdd ofs n) := by
                  simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt] using hofs'.2
                have hlt' : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ lo ≤
                    CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' := by
                  simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt] using hlt
                omega
              exact hv1 ofs' hofs'
            · apply perm_drop_3 m b lo hi p m' hdrop b' ofs'
                CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
              right
              right
              change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi ≤
                CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs'
              have hhi' : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi ≤
                  CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs := by
                simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le] using hhi
              have hofsge : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs ≤
                  CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' := by
                simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le] using hofs'.1
              omega
              exact hv1 ofs' hofs'
            · by_cases hblock : b' = b
              · by_cases hlt : zLt ofs' lo
                · exact perm_drop_3 m b lo hi p m' hdrop b' ofs'
                    CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
                    (Or.inr (Or.inl hlt)) (hv1 ofs' hofs')
                · by_cases hge : zLe hi ofs'
                  · exact perm_drop_3 m b lo hi p m' hdrop b' ofs'
                      CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
                      (Or.inr (Or.inr hge)) (hv1 ofs' hofs')
                  · subst b'
                    apply perm_implies m' b ofs'
                      CompCert4Lean.Common.Memtype.Cur p
                      CompCert4Lean.Common.Memtype.Readable
                    · apply perm_drop_1 m b lo hi p m' hdrop ofs'
                        CompCert4Lean.Common.Memtype.Cur
                        (by
                          constructor
                          · exact (by
                              change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ lo ≤
                                CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs'
                              simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt] using hlt)
                          · exact (by
                              change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs' <
                                CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ hi
                              simpa [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le] using hge))
                    · exact hp
              · exact perm_drop_3 m b lo hi p m' hdrop b' ofs'
                  CompCert4Lean.Common.Memtype.Cur CompCert4Lean.Common.Memtype.Readable
                  (Or.inl hblock) (hv1 ofs' hofs')
          exact False.elim (hn2 hv2)
      | right _ => simp [boolOfSumbool, hdec1, hdec2]

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem intOfZ_zadd_mem_suffix (x y : Z) :
    intOfZ (zAdd x y) = intOfZ x + intOfZ y := by
  change intOfZ (zOfInt (intOfZ x + intOfZ y)) = _
  rw [intOfZ_zOfInt]

private theorem intOfZ_zofnat_mem_suffix (n : Nat) :
    intOfZ (zOfNat n) = Int.ofNat n := by
  change intOfZ (zOfInt (Int.ofNat n)) = _
  rw [intOfZ_zOfInt]

theorem getN_inj : getN_injStatement := by
  intro f m1 m2 b1 b2 delta hinj hf n ofs hrange
  induction n generalizing ofs with
  | zero => exact list_forall2_nil _
  | succ n ih =>
      apply list_forall2.cons
      · apply hinj.mi_memval b1 ofs b2 delta hf
        apply hrange ofs
        constructor
        · change intOfZ ofs ≤ intOfZ ofs
          omega
        · change intOfZ ofs < intOfZ (zAdd ofs (zOfNat (Nat.succ n)))
          rw [intOfZ_zadd_mem_suffix, intOfZ_zofnat_mem_suffix]
          have hn : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg _
          have hsucc : Int.ofNat (Nat.succ n) = Int.ofNat n + 1 := by
            simpa using (Int.ofNat_add_ofNat n 1).symm
          rw [hsucc]
          omega
      · have hoff : zAdd (zAdd ofs delta) z1 = zAdd (zAdd ofs z1) delta := by
          apply intOfZ_injective
          rw [intOfZ_zadd_mem_suffix, intOfZ_zadd_mem_suffix,
            intOfZ_zadd_mem_suffix, intOfZ_zadd_mem_suffix]
          have hz1 : intOfZ z1 = (1 : Int) := by rfl
          rw [hz1]
          omega
        rw [hoff]
        apply ih (ofs := zAdd ofs z1)
        intro ofs' hofs'
        apply hrange ofs'
        rcases hofs' with ⟨hlower, hupper⟩
        constructor
        · change intOfZ ofs ≤ intOfZ ofs'
          change intOfZ (zAdd ofs z1) ≤ intOfZ ofs' at hlower
          rw [intOfZ_add_one] at hlower
          omega
        · change intOfZ ofs' < intOfZ (zAdd ofs (zOfNat (Nat.succ n)))
          rw [intOfZ_zadd_mem_suffix, intOfZ_zofnat_mem_suffix]
          change intOfZ ofs' < intOfZ (zAdd (zAdd ofs z1) (zOfNat n)) at hupper
          rw [intOfZ_zadd_mem_suffix, intOfZ_zofnat_mem_suffix] at hupper
          rw [intOfZ_add_one] at hupper
          have hsucc : Int.ofNat (Nat.succ n) = Int.ofNat n + 1 := by
            simpa using (Int.ofNat_add_ofNat n 1).symm
          rw [hsucc]
          omega

theorem load_inj : load_injStatement := by
  intro f m1 m2 chunk b1 ofs b2 delta v1 hinj hload hf
  have hv1 : valid_access m1 chunk b1 ofs Readable :=
    load_valid_access m1 chunk b1 ofs v1 hload
  have hv2 : valid_access m2 chunk b2 (zAdd ofs delta) Readable :=
    valid_access_inj f m1 m2 b1 b2 delta chunk ofs Readable hinj hf hv1
  refine ⟨decode_val chunk
      (getN (size_chunk_nat chunk) (zAdd ofs delta)
        (PMap.get b2 m2.mem_contents)), ?_, ?_⟩
  · unfold load
    cases hdec : valid_access_dec m2 chunk b2 (zAdd ofs delta) Readable with
    | left _ => simp [boolOfSumbool, hdec]
    | right hn => exact False.elim (hn hv2)
  · rw [load_result chunk m1 b1 ofs v1 hload]
    apply decode_val_inject
    apply getN_inj f m1 m2 b1 b2 delta hinj hf
    have hsize := size_chunk_conv chunk
    simpa [hsize] using hv1.1

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem setN_inj : setN_injStatement := by
  intro access delta f vl1 vl2 hlist
  induction vl1 generalizing vl2 with
  | nil =>
      cases hlist with
      | nil =>
          intro p c1 c2 haccess q hq
          exact haccess q hq
  | cons mv1 vl1 ih =>
      cases hlist with
      | cons mv2 vl2 hmv htail =>
          rename_i tail
          intro p c1 c2 haccess q hq
          by_cases heq : q = p
          · subst q
            have htail1 : ZMap.get p
                (setN vl1 (zAdd p z1) (ZMap.set p mv1 c1)) =
                ZMap.get p (ZMap.set p mv1 c1) := by
              apply setN_other
              intro r hr hrp
              subst r
              have hlo := hr.1
              change intOfZ (zAdd p z1) ≤ intOfZ p at hlo
              rw [intOfZ_add_one] at hlo
              omega
            have htail2 : ZMap.get (zAdd p delta)
                (setN tail (zAdd (zAdd p delta) z1)
                  (ZMap.set (zAdd p delta) vl2 c2)) =
                ZMap.get (zAdd p delta) (ZMap.set (zAdd p delta) vl2 c2) := by
              apply setN_other
              intro r hr hrp
              subst r
              have hlo := hr.1
              change intOfZ (zAdd (zAdd p delta) z1) ≤
                intOfZ (zAdd p delta) at hlo
              rw [intOfZ_zadd_mem_suffix] at hlo
              have hz1 : intOfZ z1 = (1 : Int) := by rfl
              rw [hz1] at hlo
              omega
            change memval_inject f
              (ZMap.get p (setN vl1 (zAdd p z1) (ZMap.set p mv1 c1)))
              (ZMap.get (zAdd p delta)
                (setN tail (zAdd (zAdd p delta) z1)
                  (ZMap.set (zAdd p delta) vl2 c2)))
            rw [htail1, htail2]
            change memval_inject f
              (PMap.get (ZIndexed.index p) (PMap.set (ZIndexed.index p) mv1 c1))
              (PMap.get (ZIndexed.index (zAdd p delta))
                (PMap.set (ZIndexed.index (zAdd p delta)) vl2 c2))
            rw [pmap_get_set_same_memproof, pmap_get_set_same_memproof]
            exact hmv
          · have hqneq : q ≠ p := heq
            have hqdelta : zAdd q delta ≠ zAdd p delta := by
              intro h
              apply hqneq
              apply intOfZ_injective
              have h' := congrArg intOfZ h
              rw [intOfZ_zadd_mem_suffix, intOfZ_zadd_mem_suffix] at h'
              omega
            have haccess' : ∀ r, access r →
                memval_inject f (ZMap.get r (ZMap.set p mv1 c1))
                  (ZMap.get (zAdd r delta)
                    (ZMap.set (zAdd p delta) vl2 c2)) := by
              intro r hr
              by_cases hrp : r = p
              · subst r
                change memval_inject f
                  (PMap.get (ZIndexed.index p)
                    (PMap.set (ZIndexed.index p) mv1 c1))
                  (PMap.get (ZIndexed.index (zAdd p delta))
                    (PMap.set (ZIndexed.index (zAdd p delta)) vl2 c2))
                rw [pmap_get_set_same_memproof, pmap_get_set_same_memproof]
                exact hmv
              · rw [zmap_get_set_other_memproof r p mv1 c1 hrp,
                  zmap_get_set_other_memproof (zAdd r delta) (zAdd p delta)
                    vl2 c2 (by
                      intro h
                      have h' := congrArg intOfZ h
                      rw [intOfZ_zadd_mem_suffix, intOfZ_zadd_mem_suffix] at h'
                      apply hrp
                      apply intOfZ_injective
                      omega)]
                exact haccess r hr
            have hoff : zAdd (zAdd p delta) z1 = zAdd (zAdd p z1) delta := by
              apply intOfZ_injective
              rw [intOfZ_zadd_mem_suffix, intOfZ_zadd_mem_suffix,
                intOfZ_zadd_mem_suffix, intOfZ_zadd_mem_suffix]
              have hz1 : intOfZ z1 = (1 : Int) := by rfl
              rw [hz1]
              omega
            change memval_inject f
              (ZMap.get q (setN vl1 (zAdd p z1) (ZMap.set p mv1 c1)))
              (ZMap.get (zAdd q delta)
                (setN tail (zAdd (zAdd p delta) z1)
                  (ZMap.set (zAdd p delta) vl2 c2)))
            rw [hoff]
            apply ih tail htail (p := zAdd p z1)
              (c1 := ZMap.set p mv1 c1)
              (c2 := ZMap.set (zAdd p delta) vl2 c2) haccess' q hq

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem loadbytes_inj : loadbytes_injStatement := by
  intro f m1 m2 len b1 ofs b2 delta bytes1 hinj hload hf
  unfold loadbytes at hload
  cases hdec : range_perm_dec m1 b1 ofs (zAdd ofs len) Cur Readable with
  | right _ => simp [boolOfSumbool, hdec] at hload
  | left hperm1 =>
      simp [boolOfSumbool, hdec] at hload
      subst bytes1
      refine ⟨getN (zToNat len) (zAdd ofs delta)
          (PMap.get b2 m2.mem_contents), ?_, ?_⟩
      · have hend : zAdd (zAdd ofs len) delta =
            zAdd (zAdd ofs delta) len := by
          apply intOfZ_injective
          rw [intOfZ_zadd_mem, intOfZ_zadd_mem,
            intOfZ_zadd_mem, intOfZ_zadd_mem]
          omega
        have hperm2 : range_perm m2 b2 (zAdd ofs delta)
            (zAdd (zAdd ofs delta) len) Cur Readable := by
          have hri := range_perm_inj f m1 m2 b1 ofs (zAdd ofs len)
            Cur Readable b2 delta hinj hperm1 hf
          rw [hend] at hri
          exact hri
        unfold loadbytes
        cases hdec2 : range_perm_dec m2 b2 (zAdd ofs delta)
            (zAdd (zAdd ofs delta) len) Cur Readable with
        | left _ => simp [boolOfSumbool, hdec2]
        | right hn2 => exact False.elim (hn2 hperm2)
      · have hpermNat : range_perm m1 b1 ofs
            (zAdd ofs (zOfNat (zToNat len))) Cur Readable := by
          by_cases hnonneg : zLe z0 len
          · have hnat : zOfNat (zToNat len) = len :=
                ZArith.Znat.Z2Nat.id len hnonneg
            simpa [hnat] using hperm1
          · have hlen : zLe len z0 := by
              change ¬ intOfZ z0 ≤ intOfZ len at hnonneg
              change intOfZ len ≤ intOfZ z0
              omega
            have hnat : zToNat len = 0 := Z_to_nat_neg len hlen
            apply range_perm_vacuous
            change intOfZ (zAdd ofs (zOfNat (zToNat len))) ≤ intOfZ ofs
            rw [intOfZ_zadd_mem, intOfZ_zofnat_mem, hnat]
            have hzero : Int.ofNat 0 = 0 := by rfl
            rw [hzero]
            omega
        exact getN_inj f m1 m2 b1 b2 delta hinj hf
          (zToNat len) ofs hpermNat

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem store_mapped_inj : store_mapped_injStatement := by
  intro f chunk m1 b1 ofs v1 n1 m2 b2 delta v2 hinj hstore hno hf hv
  have hvalid1 : valid_access m1 chunk b1 ofs Writable :=
    store_valid_access_3 chunk m1 b1 ofs v1 n1 hstore
  have hvalid2 : valid_access m2 chunk b2 (zAdd ofs delta) Writable :=
    valid_access_inj f m1 m2 b1 b2 delta chunk ofs Writable hinj hf hvalid1
  rcases valid_access_store m2 chunk b2 (zAdd ofs delta) v2 hvalid2 with
    ⟨n2, hstore2⟩
  refine ⟨n2, hstore2, ?_⟩
  constructor
  · intro b1' b2' delta' ofs' k p hmap hperm
    apply perm_store_1 chunk m2 b2 (zAdd ofs delta) v2 n2 hstore2
    apply hinj.mi_perm b1' b2' delta' ofs' k p hmap
    apply perm_store_2 chunk m1 b1 ofs v1 n1 hstore b1' ofs' k p
    exact hperm
  · intro b1' b2' delta' chunk' ofs' p hmap hrange
    apply hinj.mi_align b1' b2' delta' chunk' ofs' p hmap
    intro q hq
    apply perm_store_2 chunk m1 b1 ofs v1 n1 hstore b1' q Max p
    exact hrange q hq
  · intro b1' ofs' b2' delta' hmap hperm
    have hperm1 : perm m1 b1' ofs' Cur Readable := by
      apply perm_store_2 chunk m1 b1 ofs v1 n1 hstore b1' ofs' Cur Readable
      exact hperm
    rw [store_mem_contents chunk m1 b1 ofs v1 n1 hstore]
    rw [store_mem_contents chunk m2 b2 (zAdd ofs delta) v2 n2 hstore2]
    by_cases hsrc : b1' = b1
    · subst b1'
      rw [pmapGetSetSame]
      rw [hf] at hmap
      cases hmap
      rw [pmapGetSetSame b2 _ _]
      exact setN_inj (access := fun q => perm m1 b1 q Cur Readable)
        delta f (encode_val chunk v1) (encode_val chunk v2)
        (encode_val_inject f v1 v2 chunk hv)
        ofs (PMap.get b1 m1.mem_contents) (PMap.get b2 m2.mem_contents)
        (by
          intro q hq
          exact hinj.mi_memval b1 q b2 delta hf hq)
        ofs' hperm1
    · rw [pmap_get_set_other_memproof _ _ _ _ hsrc]
      by_cases hdst : b2' = b2
      · subst b2'
        rw [pmapGetSetSame b2 _ _]
        have hofs_lt : zLt ofs (zAdd ofs (size_chunk chunk)) := by
          have hs := size_chunk_pos chunk
          change intOfZ ofs < intOfZ (zAdd ofs (size_chunk chunk))
          rw [intOfZ_zadd_mem]
          change (0 : Int) < intOfZ (size_chunk chunk) at hs
          omega
        have hpstore : perm m1 b1 ofs Max Nonempty := by
          apply perm_implies m1 b1 ofs Max Writable Nonempty
            (perm_cur_max m1 b1 ofs Writable (hvalid1.1 ofs
              ⟨by change intOfZ ofs ≤ intOfZ ofs; omega, hofs_lt⟩))
            (perm_any_N Writable)
        have hpquery : perm m1 b1' ofs' Max Nonempty := by
          apply perm_implies m1 b1' ofs' Max Readable Nonempty
            (perm_cur_max m1 b1' ofs' Readable hperm1) (perm_any_N Readable)
        have intOfZ_zsub_local (x y : Z) :
            intOfZ (zSub x y) = intOfZ x - intOfZ y := by
          change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
          rw [intOfZ_zOfInt]
        have houtside : ∀ q,
            zLe (zAdd ofs delta) q ∧
              zLt q (zAdd (zAdd ofs delta)
                (zOfNat (encode_val chunk v2).length)) →
            q ≠ zAdd ofs' delta' := by
          intro q hq heq
          have hlen : (encode_val chunk v2).length = size_chunk_nat chunk :=
            encode_val_length chunk v2
          rw [hlen] at hq
          change (intOfZ (zAdd ofs delta) ≤ intOfZ q ∧
            intOfZ q < intOfZ (zAdd (zAdd ofs delta)
              (zOfNat (size_chunk_nat chunk)))) at hq
          simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hq
          have hsrcRangeNat : zLe ofs (zSub q delta) ∧
              zLt (zSub q delta) (zAdd ofs (zOfNat (size_chunk_nat chunk))) := by
            constructor
            · change intOfZ ofs ≤ intOfZ (zSub q delta)
              rw [intOfZ_zsub_local]
              omega
            · change intOfZ (zSub q delta) <
                intOfZ (zAdd ofs (zOfNat (size_chunk_nat chunk)))
              rw [intOfZ_zsub_local, intOfZ_zadd_mem,
                intOfZ_zofnat_mem]
              omega
          have hsrcRange : zLe ofs (zSub q delta) ∧
              zLt (zSub q delta) (zAdd ofs (size_chunk chunk)) := by
            rw [size_chunk_conv chunk]
            exact hsrcRangeNat
          have hpq : perm m1 b1 (zSub q delta) Max Nonempty := by
            apply perm_implies m1 b1 (zSub q delta) Max Writable Nonempty
              (perm_cur_max m1 b1 (zSub q delta) Writable
                (hvalid1.1 (zSub q delta) hsrcRange)) (perm_any_N Writable)
          have hcontra := hno b1 b2 delta b1' b2 delta'
            (zSub q delta) ofs'
            (by intro he; exact hsrc he.symm) hf hmap hpq hpquery
          rcases hcontra with hne | hne
          · exact (hne rfl).elim
          · apply hne
            apply intOfZ_injective
            rw [intOfZ_zadd_mem, intOfZ_zsub_local,
              intOfZ_zadd_mem, heq, intOfZ_zadd_mem]
            omega
        rw [setN_other (encode_val chunk v2)
          (PMap.get b2 m2.mem_contents) (zAdd ofs delta)
          (zAdd ofs' delta') houtside]
        exact hinj.mi_memval b1' ofs' b2 delta' hmap hperm1
      · rw [pmap_get_set_other_memproof _ _ _ _ hdst]
        exact hinj.mi_memval b1' ofs' b2' delta' hmap hperm1

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem store_unmapped_inj : store_unmapped_injStatement := by
  intro f chunk m1 b1 ofs v1 n1 m2 hinj hstore hf
  constructor
  · intro b1' b2 delta ofs' k p hmap hperm
    apply hinj.mi_perm b1' b2 delta ofs' k p hmap
    apply perm_store_2 chunk m1 b1 ofs v1 n1 hstore b1' ofs' k p
    exact hperm
  · intro b1' b2 delta chunk' ofs' p hmap hrange
    apply hinj.mi_align b1' b2 delta chunk' ofs' p hmap
    intro q hq
    apply perm_store_2 chunk m1 b1 ofs v1 n1 hstore b1' q Max p
    exact hrange q hq
  · intro b1' ofs' b2 delta hmap hperm
    rw [store_mem_contents chunk m1 b1 ofs v1 n1 hstore]
    have hblock : b1' ≠ b1 := by
      intro heq
      rw [heq, hf] at hmap
      cases hmap
    rw [pmap_get_set_other_memproof _ _ _ _ hblock]
    apply hinj.mi_memval b1' ofs' b2 delta hmap
    apply perm_store_2 chunk m1 b1 ofs v1 n1 hstore b1' ofs' Cur Readable
    exact hperm

theorem storebytes_empty_inj : storebytes_empty_injStatement := by
  intro f m1 b1 ofs1 m1' m2 b2 ofs2 m2' hinj hstore1 hstore2
  constructor
  · intro b1' b2' delta ofs' k p hmap hperm
    apply perm_storebytes_1 m2 b2 ofs2 [] m2' hstore2 b2' (zAdd ofs' delta) k p
    apply hinj.mi_perm b1' b2' delta ofs' k p hmap
    apply perm_storebytes_2 m1 b1 ofs1 [] m1' hstore1 b1' ofs' k p
    exact hperm
  · intro b1' b2' delta chunk ofs' p hmap hrange
    apply hinj.mi_align b1' b2' delta chunk ofs' p hmap
    intro q hq
    apply perm_storebytes_2 m1 b1 ofs1 [] m1' hstore1 b1' q Max p
    exact hrange q hq
  · intro b1' ofs' b2' delta hmap hperm
    have hperm1 : perm m1 b1' ofs' Cur Readable := by
      apply perm_storebytes_2 m1 b1 ofs1 [] m1' hstore1 b1' ofs' Cur Readable
      exact hperm
    rw [storebytes_mem_contents m1 b1 ofs1 [] m1' hstore1]
    rw [storebytes_mem_contents m2 b2 ofs2 [] m2' hstore2]
    change memval_inject f
      (ZMap.get ofs' (PMap.get b1' (PMap.set b1
        (setN [] ofs1 (PMap.get b1 m1.mem_contents)) m1.mem_contents)))
      (ZMap.get (zAdd ofs' delta) (PMap.get b2' (PMap.set b2
        (setN [] ofs2 (PMap.get b2 m2.mem_contents)) m2.mem_contents)))
    simp only [setN]
    have hsrc : PMap.get b1' (PMap.set b1 (PMap.get b1 m1.mem_contents)
        m1.mem_contents) = PMap.get b1' m1.mem_contents := by
      by_cases h : b1' = b1
      · subst b1'
        rw [pmapGetSetSame]
      · exact pmap_get_set_other_memproof _ _ _ _ h
    have hdst : PMap.get b2' (PMap.set b2 (PMap.get b2 m2.mem_contents)
        m2.mem_contents) = PMap.get b2' m2.mem_contents := by
      by_cases h : b2' = b2
      · subst b2'
        rw [pmapGetSetSame]
      · exact pmap_get_set_other_memproof _ _ _ _ h
    rw [hsrc, hdst]
    exact hinj.mi_memval b1' ofs' b2' delta hmap hperm1

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem storebytes_mapped_inj : storebytes_mapped_injStatement := by
  intro f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2 hinj hstore hno hf hlist
  have hlen : bytes1.length = bytes2.length :=
    list_forall2_length _ _ _ bytes1 bytes2 hlist
  have hrange1 : range_perm m1 b1 ofs
      (zAdd ofs (zOfNat bytes1.length)) Cur Writable := by
    exact storebytes_range_perm m1 b1 ofs bytes1 n1 hstore
  have hend : zAdd (zAdd ofs (zOfNat bytes1.length)) delta =
      zAdd (zAdd ofs delta) (zOfNat bytes2.length) := by
    apply intOfZ_injective
    simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem]
    have hlen' : (Int.ofNat bytes1.length) = Int.ofNat bytes2.length :=
      congrArg Int.ofNat hlen
    omega
  have hrange2 : range_perm m2 b2 (zAdd ofs delta)
      (zAdd (zAdd ofs delta) (zOfNat bytes2.length)) Cur Writable := by
    have hr := range_perm_inj f m1 m2 b1 ofs
      (zAdd ofs (zOfNat bytes1.length)) Cur Writable b2 delta
      hinj hrange1 hf
    rw [hend] at hr
    exact hr
  rcases range_perm_storebytes m2 b2 (zAdd ofs delta) bytes2 hrange2 with
    ⟨n2, hstore2⟩
  refine ⟨n2, hstore2, ?_⟩
  constructor
  · intro b1' b2' delta' ofs' k p hmap hperm
    apply perm_storebytes_1 m2 b2 (zAdd ofs delta) bytes2 n2 hstore2
    apply hinj.mi_perm b1' b2' delta' ofs' k p hmap
    apply perm_storebytes_2 m1 b1 ofs bytes1 n1 hstore b1' ofs' k p
    exact hperm
  · intro b1' b2' delta' chunk ofs' p hmap hrange
    apply hinj.mi_align b1' b2' delta' chunk ofs' p hmap
    intro q hq
    apply perm_storebytes_2 m1 b1 ofs bytes1 n1 hstore b1' q Max p
    exact hrange q hq
  · intro b1' ofs' b2' delta' hmap hperm
    have hperm1 : perm m1 b1' ofs' Cur Readable := by
      apply perm_storebytes_2 m1 b1 ofs bytes1 n1 hstore b1' ofs' Cur Readable
      exact hperm
    rw [storebytes_mem_contents m1 b1 ofs bytes1 n1 hstore]
    rw [storebytes_mem_contents m2 b2 (zAdd ofs delta) bytes2 n2 hstore2]
    by_cases hsrc : b1' = b1
    · subst b1'
      rw [pmapGetSetSame]
      rw [hf] at hmap
      cases hmap
      rw [pmapGetSetSame b2 _ _]
      exact setN_inj (access := fun q => perm m1 b1 q Cur Readable)
        delta f bytes1 bytes2 hlist ofs
        (PMap.get b1 m1.mem_contents) (PMap.get b2 m2.mem_contents)
        (by
          intro q hq
          exact hinj.mi_memval b1 q b2 delta hf hq)
        ofs' hperm1
    · rw [pmap_get_set_other_memproof _ _ _ _ hsrc]
      by_cases hdst : b2' = b2
      · subst b2'
        rw [pmapGetSetSame b2 _ _]
        have hpquery : perm m1 b1' ofs' Max Nonempty := by
          apply perm_implies m1 b1' ofs' Max Readable Nonempty
            (perm_cur_max m1 b1' ofs' Readable hperm1) (perm_any_N Readable)
        have houtside : ∀ q,
            zLe (zAdd ofs delta) q ∧
              zLt q (zAdd (zAdd ofs delta) (zOfNat bytes2.length)) →
            q ≠ zAdd ofs' delta' := by
          intro q hq heq
          rw [← hlen] at hq
          have hsrcRange : zLe ofs (zSub q delta) ∧
              zLt (zSub q delta) (zAdd ofs (zOfNat bytes1.length)) := by
            constructor
            · change intOfZ ofs ≤ intOfZ (zSub q delta)
              have hzsub (x y : Z) :
                  intOfZ (zSub x y) = intOfZ x - intOfZ y := by
                change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
                rw [intOfZ_zOfInt]
              change (intOfZ (zAdd ofs delta) ≤ intOfZ q ∧
                intOfZ q < intOfZ (zAdd (zAdd ofs delta)
                  (zOfNat bytes1.length))) at hq
              simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hq
              rw [hzsub]
              omega
            · change intOfZ (zSub q delta) <
                intOfZ (zAdd ofs (zOfNat bytes1.length))
              have hzsub (x y : Z) :
                  intOfZ (zSub x y) = intOfZ x - intOfZ y := by
                change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
                rw [intOfZ_zOfInt]
              rw [hzsub, intOfZ_zadd_mem, intOfZ_zofnat_mem]
              change (intOfZ (zAdd ofs delta) ≤ intOfZ q ∧
                intOfZ q < intOfZ (zAdd (zAdd ofs delta)
                  (zOfNat bytes1.length))) at hq
              simp only [intOfZ_zadd_mem, intOfZ_zofnat_mem] at hq
              omega
          have hpq : perm m1 b1 (zSub q delta) Max Nonempty := by
            apply perm_implies m1 b1 (zSub q delta) Max Writable Nonempty
              (perm_cur_max m1 b1 (zSub q delta) Writable
                (hrange1 (zSub q delta) hsrcRange)) (perm_any_N Writable)
          have hcontra := hno b1 b2 delta b1' b2 delta'
            (zSub q delta) ofs'
            (by intro he; exact hsrc he.symm) hf hmap hpq hpquery
          rcases hcontra with hne | hne
          · exact (hne rfl).elim
          · apply hne
            apply intOfZ_injective
            have hzsub (x y : Z) :
                intOfZ (zSub x y) = intOfZ x - intOfZ y := by
              change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
              rw [intOfZ_zOfInt]
            rw [intOfZ_zadd_mem, hzsub,
              intOfZ_zadd_mem, heq, intOfZ_zadd_mem]
            omega
        rw [setN_other bytes2 (PMap.get b2 m2.mem_contents)
          (zAdd ofs delta) (zAdd ofs' delta') houtside]
        exact hinj.mi_memval b1' ofs' b2 delta' hmap hperm1
      · rw [pmap_get_set_other_memproof _ _ _ _ hdst]
        exact hinj.mi_memval b1' ofs' b2' delta' hmap hperm1

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem free_left_inj : free_left_injStatement := by
  intro f m1 m2 b lo hi m1' hmem hfree
  have hresult := free_result m1 b lo hi m1' hfree
  rw [hresult]
  have hfree' : free m1 b lo hi = some (unchecked_free m1 b lo hi) := by
    simpa [hresult] using hfree
  constructor
  · intro b1 b2 delta ofs k p hmap hperm
    exact hmem.mi_perm b1 b2 delta ofs k p hmap
      (perm_free_3 m1 b lo hi (unchecked_free m1 b lo hi) hfree'
        b1 ofs k p hperm)
  · intro b1 b2 delta chunk ofs p hmap hrange
    apply hmem.mi_align b1 b2 delta chunk ofs p hmap
    intro q hq
    exact perm_free_3 m1 b lo hi (unchecked_free m1 b lo hi) hfree'
      b1 q Max p (hrange q hq)
  · intro b1 ofs b2 delta hmap hperm
    have hperm_old : perm m1 b1 ofs Cur Readable :=
      perm_free_3 m1 b lo hi (unchecked_free m1 b lo hi) hfree'
        b1 ofs Cur Readable hperm
    have hmemval := hmem.mi_memval b1 ofs b2 delta hmap hperm_old
    exact hmemval

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem alloc_right_inj : alloc_right_injStatement := by
  intro f m1 m2 lo hi b2 m2' hinj halloc
  constructor
  · intro b1 b2' delta ofs k p hmap hperm
    have hperm_old := hinj.mi_perm b1 b2' delta ofs k p hmap hperm
    simpa [halloc] using
      (perm_alloc_1 m2 lo hi m2' b2 halloc b2' (zAdd ofs delta) k p hperm_old)
  · intro b1 b2' delta chunk ofs p hmap hrange
    exact hinj.mi_align b1 b2' delta chunk ofs p hmap hrange
  · intro b1 ofs b2' delta hmap hperm
    have hperm2 : perm m2 b2' (zAdd ofs delta) Cur Readable :=
      hinj.mi_perm b1 b2' delta ofs Cur Readable hmap hperm
    have hvalid : valid_block m2 b2' :=
      perm_valid_block m2 b2' (zAdd ofs delta) Cur Readable hperm2
    have hfresh : ¬ valid_block m2 b2 :=
      fresh_block_alloc m2 lo hi m2' b2 halloc
    have hneq : b2' ≠ b2 := by
      intro heq
      apply hfresh
      simpa [heq] using hvalid
    have halloc' := halloc
    simp [alloc] at halloc'
    rcases halloc' with ⟨rfl, rfl⟩
    rw [pmapGetSetOther _ _ _ _ hneq]
    exact hinj.mi_memval b1 ofs b2' delta hmap hperm

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem alloc_left_unmapped_inj : alloc_left_unmapped_injStatement := by
  intro f m1 m2 lo hi m1' b1 hmem halloc hf
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  have hbneq : ∀ b b2 delta, f b = some (b2, delta) →
      b ≠ m1.nextblock := by
    intro b b2 delta hmap heq
    subst b
    rw [hf] at hmap
    cases hmap
  constructor
  · intro b b2 delta ofs k p hmap hperm
    have hinv := perm_alloc_inv m1 lo hi (alloc m1 lo hi).1
      m1.nextblock rfl b ofs k p hperm
    have hperm_old : perm m1 b ofs k p := by
      have hneq := hbneq b b2 delta hmap
      cases heq : CompCert4Lean.Common.Values.eq_block b m1.nextblock with
      | left hbeq => exact (hneq hbeq).elim
      | right _ => simpa [heq] using hinv
    exact hmem.mi_perm b b2 delta ofs k p hmap hperm_old
  · intro b b2 delta chunk ofs p hmap hrange
    apply hmem.mi_align b b2 delta chunk ofs p hmap
    intro q hq
    have hinv := perm_alloc_inv m1 lo hi (alloc m1 lo hi).1
      m1.nextblock rfl b q Max p (hrange q hq)
    have hneq := hbneq b b2 delta hmap
    cases heq : CompCert4Lean.Common.Values.eq_block b m1.nextblock with
    | left hbeq => exact (hneq hbeq).elim
    | right _ => simpa [heq] using hinv
  · intro b ofs b2 delta hmap hperm
    have hinv := perm_alloc_inv m1 lo hi (alloc m1 lo hi).1
      m1.nextblock rfl b ofs Cur Readable hperm
    have hperm_old : perm m1 b ofs Cur Readable := by
      have hneq := hbneq b b2 delta hmap
      cases heq : CompCert4Lean.Common.Values.eq_block b m1.nextblock with
      | left hbeq => exact (hneq hbeq).elim
      | right _ => simpa [heq] using hinv
    have hmemval := hmem.mi_memval b ofs b2 delta hmap hperm_old
    have hneq := hbneq b b2 delta hmap
    simpa [alloc, pmapGetSetOther _ _ _ _ hneq] using hmemval

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem alloc_left_mapped_inj : alloc_left_mapped_injStatement := by
  intro f m1 m2 lo hi m1' b1 b2 delta hmem halloc hvalid haligned htarget hf
  simp [alloc] at halloc
  rcases halloc with ⟨rfl, rfl⟩
  constructor
  · intro b b2' delta' ofs k p hmap hperm
    cases heq : CompCert4Lean.Common.Values.eq_block b m1.nextblock with
    | left hbeq =>
        subst b
        have hpair : (b2', delta') = (b2, delta) :=
          Option.some.inj (hmap.symm.trans hf)
        cases hpair
        have hbnds := perm_alloc_3 m1 lo hi (alloc m1 lo hi).1
          m1.nextblock rfl ofs k p hperm
        exact htarget ofs k p hbnds
    | right hneq =>
        apply hmem.mi_perm b b2' delta' ofs k p hmap
        exact perm_alloc_4 m1 lo hi (alloc m1 lo hi).1 m1.nextblock rfl
          b ofs k p hperm hneq
  · intro b b2' delta' chunk ofs p hmap hrange
    cases heq : CompCert4Lean.Common.Values.eq_block b m1.nextblock with
    | left hbeq =>
        subst b
        have hpair : (b2', delta') = (b2, delta) :=
          Option.some.inj (hmap.symm.trans hf)
        cases hpair
        apply haligned chunk
        have hsize := CompCert4Lean.Common.Memdata.size_chunk_pos chunk
        have hzsub (x y : Z) :
            intOfZ (zSub x y) = intOfZ x - intOfZ y := by
          change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
          rw [intOfZ_zOfInt]
        have hofslt : zLt ofs (zAdd ofs (size_chunk chunk)) := by
          change intOfZ ofs < intOfZ (zAdd ofs (size_chunk chunk))
          simp only [intOfZ_zadd_mem]
          change 0 < intOfZ (size_chunk chunk) at hsize
          omega
        have hp0 := hrange ofs
          ⟨by change intOfZ ofs ≤ intOfZ ofs; omega, hofslt⟩
        have hb0 := perm_alloc_3 m1 lo hi (alloc m1 lo hi).1
          m1.nextblock rfl ofs Max p hp0
        let last := zSub (zAdd ofs (size_chunk chunk)) (zOfNat 1)
        have hlastRange : zLe ofs last ∧
            zLt last (zAdd ofs (size_chunk chunk)) := by
          dsimp [last]
          change intOfZ ofs ≤ intOfZ (zSub (zAdd ofs (size_chunk chunk))
              (zOfNat 1)) ∧
            intOfZ (zSub (zAdd ofs (size_chunk chunk)) (zOfNat 1)) <
              intOfZ (zAdd ofs (size_chunk chunk))
          rw [hzsub, intOfZ_zadd_mem, intOfZ_zofnat_mem]
          change 0 < intOfZ (size_chunk chunk) at hsize
          have hsize1 : (1 : Int) ≤ intOfZ (size_chunk chunk) := by omega
          simp at hsize1 ⊢
          omega
        have hplast := hrange last hlastRange
        have hblast := perm_alloc_3 m1 lo hi (alloc m1 lo hi).1
          m1.nextblock rfl last Max p hplast
        change intOfZ (size_chunk chunk) ≤ intOfZ (zSub hi lo)
        rw [hzsub]
        dsimp [last] at hblast
        change intOfZ lo ≤ intOfZ ofs ∧
          intOfZ ofs < intOfZ hi at hb0
        change intOfZ lo ≤
            intOfZ (zSub (zAdd ofs (size_chunk chunk)) (zOfNat 1)) ∧
          intOfZ (zSub (zAdd ofs (size_chunk chunk)) (zOfNat 1)) <
            intOfZ hi at hblast
        rw [hzsub, intOfZ_zadd_mem, intOfZ_zofnat_mem] at hblast
        simp at hblast
        have hsize1 : (1 : Int) ≤ intOfZ (size_chunk chunk) := by
          change 0 < intOfZ (size_chunk chunk) at hsize
          omega
        simp at hsize1 ⊢
        omega
    | right hneq =>
        apply hmem.mi_align b b2' delta' chunk ofs p hmap
        intro q hq
        exact perm_alloc_4 m1 lo hi (alloc m1 lo hi).1 m1.nextblock rfl
          b q Max p (hrange q hq) hneq
  · intro b ofs b2' delta' hmap hperm
    cases heq : CompCert4Lean.Common.Values.eq_block b m1.nextblock with
    | left hbeq =>
        subst b
        simp [alloc, pmapGetSetSame]
        exact memval_inject.undef f
          (ZMap.get (zAdd ofs delta') (PMap.get b2' m2.mem_contents))
    | right hneq =>
        have hperm_old : perm m1 b ofs Cur Readable :=
          perm_alloc_4 m1 lo hi (alloc m1 lo hi).1 m1.nextblock rfl
            b ofs Cur Readable hperm hneq
        have hmemval := hmem.mi_memval b ofs b2' delta' hmap hperm_old
        simpa [alloc, pmapGetSetOther _ _ _ _ hneq] using hmemval

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps

namespace Mem

theorem extends_refl : extends_reflStatement := by
  intro m
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro b1 b2 delta ofs k p hmap hp
      have hpair : (b1, (.Z0 : Z)) = (b2, delta) := by
        simpa [CompCert4Lean.Common.Values.inject_id] using Option.some.inj hmap
      cases hpair
      change Mem.perm m b1 (zAdd ofs (.Z0 : Z)) k p
      have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
        apply intOfZ_injective
        change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
        rw [intOfZ_zOfInt]
        simp
      rw [hzadd]
      exact hp
    · intro b1 b2 delta chunk ofs p hmap hp
      have hpair : (b1, (.Z0 : Z)) = (b2, delta) := by
        simpa [CompCert4Lean.Common.Values.inject_id] using Option.some.inj hmap
      cases hpair
      refine ⟨.Z0, ?_⟩
      apply intOfZ_injective
      change 0 = intOfZ (zMul (align_chunk chunk) (.Z0 : Z))
      change 0 = intOfZ (zOfInt (intOfZ (align_chunk chunk) * 0))
      rw [intOfZ_zOfInt]
      simp
    · intro b1 ofs b2 delta hmap hp
      have hpair : (b1, (.Z0 : Z)) = (b2, delta) := by
        simpa [CompCert4Lean.Common.Values.inject_id] using Option.some.inj hmap
      cases hpair
      change memval_inject inject_id
        (ZMap.get ofs (PMap.get b1 m.mem_contents))
        (ZMap.get (zAdd ofs (.Z0 : Z)) (PMap.get b1 m.mem_contents))
      have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
        apply intOfZ_injective
        change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
        rw [intOfZ_zOfInt]
        simp
      rw [hzadd]
      exact memval_lessdef_refl _
  · intro b ofs k p hp
    exact Or.inl hp

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Values

namespace Mem

theorem load_extends : load_extendsStatement := by
  intro chunk m1 m2 b ofs v1 hext hload
  rcases load_inj inject_id m1 m2 chunk b ofs b (.Z0 : Z) v1
      hext.mext_inj hload rfl with ⟨v2, hload2, hinj⟩
  refine ⟨v2, ?_, ?_⟩
  · have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
      apply intOfZ_injective
      change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
      rw [intOfZ_zOfInt]
      simp
    simpa [hzadd] using hload2
  · exact (val_inject_id v1 v2).mp hinj

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps

namespace Mem

theorem free_right_inj : free_right_injStatement := by
  intro f m1 m2 b lo hi m2' hmem hfree hno
  have hresult := free_result m2 b lo hi m2' hfree
  rw [hresult]
  have hfree' : free m2 b lo hi = some (unchecked_free m2 b lo hi) := by
    simpa [hresult] using hfree
  constructor
  · intro b1 b2 delta ofs k p hmap hperm
    apply perm_free_1 m2 b lo hi (unchecked_free m2 b lo hi) hfree' b2
      (zAdd ofs delta) k p
    · by_cases hblock : b2 = b
      · subst b2
        by_cases hlo : zLt (zAdd ofs delta) lo
        · exact Or.inr (Or.inl hlo)
        · by_cases hhi : zLe hi (zAdd ofs delta)
          · exact Or.inr (Or.inr hhi)
          · exfalso
            apply hno b1 delta ofs k p hmap hperm
            exact ⟨by
              change intOfZ lo ≤ intOfZ (zAdd ofs delta)
              simpa [ZArith.BinInt.Z.lt] using hlo,
              by
                change intOfZ (zAdd ofs delta) < intOfZ hi
                simpa [ZArith.BinInt.Z.le] using hhi⟩
      · exact Or.inl hblock
    · exact hmem.mi_perm b1 b2 delta ofs k p hmap hperm
  · intro b1 b2 delta chunk ofs p hmap hrange
    exact hmem.mi_align b1 b2 delta chunk ofs p hmap hrange
  · intro b1 ofs b2 delta hmap hperm
    have hmemval := hmem.mi_memval b1 ofs b2 delta hmap hperm
    simpa [unchecked_free] using hmemval

end Mem

end CompCert4Lean.Common.Memory

/-
namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps

namespace Mem

theorem drop_mapped_inj : drop_mapped_injStatement := by
  intro f m1 m2 b1 b2 delta lo hi p m1' hmem hdrop hno hf
  have hzadd (x y : Z) : intOfZ (zAdd x y) = intOfZ x + intOfZ y := by
    change intOfZ (zOfInt (intOfZ x + intOfZ y)) = _
    rw [intOfZ_zOfInt]
  have hzsub (x y : Z) : intOfZ (zSub x y) = intOfZ x - intOfZ y := by
    change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
    rw [intOfZ_zOfInt]
  have hzadd_sub (x y : Z) : zAdd (zSub x y) y = x := by
    apply intOfZ_injective
    rw [hzadd, hzsub]
    omega
  have hsrcRange := range_perm_drop_1 m1 b1 lo hi p m1' hdrop
  have hdstRange : range_perm m2 b2 (zAdd lo delta) (zAdd hi delta)
      Cur Freeable := by
    intro ofs' hofs'
    apply perm_inj f m1 m2 b1 (zSub ofs' delta) Cur Freeable b2 delta hmem
      (hsrcRange (zSub ofs' delta) ?_) hf
    rcases hofs' with ⟨hlo', hhi'⟩
    constructor
    · change intOfZ lo ≤ intOfZ (zSub ofs' delta)
      rw [hzsub]
      change intOfZ (zAdd lo delta) ≤ intOfZ ofs' at hlo'
      rw [hzadd] at hlo'
      omega
    · change intOfZ (zSub ofs' delta) < intOfZ hi
      rw [hzsub]
      change intOfZ ofs' < intOfZ (zAdd hi delta) at hhi'
      rw [hzadd] at hhi'
      omega
  rcases range_perm_drop_2 m2 b2 (zAdd lo delta) (zAdd hi delta) p hdstRange with
    ⟨m2', hdrop2⟩
  refine ⟨m2', hdrop2, ?_⟩
  constructor
  · intro b1' b2' delta' ofs k p' hmap hperm'
    have hperm_old : perm m1 b1' ofs k p' :=
      perm_drop_4 m1 b1 lo hi p m1' hdrop b1' ofs k p' hperm'
    have hperm_target : perm m2 b2' (zAdd ofs delta') k p' :=
      hmem.mi_perm b1' b2' delta' ofs k p' hmap hperm_old
    by_cases hsrc : b1' = b1
    · subst b1'
      have hpair : (b2', delta') = (b2, delta) :=
        Option.some.inj (hmap.symm.trans hf)
      cases hpair
      by_cases houtlo : zLt (zAdd ofs delta) (zAdd lo delta)
      · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
          hdrop2 b2 (zAdd ofs delta) k p' (Or.inr (Or.inl houtlo))
          hperm_target
      · by_cases outhi : zLe (zAdd hi delta) (zAdd ofs delta)
        · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
            hdrop2 b2 (zAdd ofs delta) k p' (Or.inr (Or.inr outhi))
            hperm_target
        · have hbounds : zLe lo ofs ∧ zLt ofs hi := by
            constructor
            · change intOfZ lo ≤ intOfZ ofs
              rw [← hzadd_sub (zAdd ofs delta) delta]
              change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta)
              have h := houtlo
              change ¬ intOfZ (zAdd ofs delta) < intOfZ (zAdd lo delta) at h
              omega
            · change intOfZ ofs < intOfZ hi
              rw [← hzadd_sub (zAdd ofs delta) delta]
              change intOfZ (zAdd ofs delta) < intOfZ (zAdd hi delta)
              have h := outhi
              change ¬ intOfZ (zAdd hi delta) ≤ intOfZ (zAdd ofs delta) at h
              omega
          apply perm_implies m2' b2 (zAdd ofs delta) k p p'
            (perm_drop_1 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
              hdrop2 (zAdd ofs delta) k
              (by
                constructor
                · exact by
                    change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta)
                    rw [hzadd]
                    change intOfZ lo ≤ intOfZ ofs
                    exact hbounds.1
                · exact by
                    change intOfZ (zAdd ofs delta) < intOfZ (zAdd hi delta)
                    rw [hzadd]
                    change intOfZ ofs < intOfZ hi
                    exact hbounds.2))
            (perm_drop_2 m1 b1 lo hi p m1' hdrop ofs k p' hbounds hperm')
    · by_cases hdst : b2' = b2
      · subst b2'
        by_cases houtlo : zLt (zAdd ofs delta') (zAdd lo delta)
        · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
            hdrop2 b2 (zAdd ofs delta') k p'
            (Or.inr (Or.inl houtlo)) hperm_target
        · by_cases outhi : zLe (zAdd hi delta) (zAdd ofs delta')
          · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
              hdrop2 b2 (zAdd ofs delta') k p'
              (Or.inr (Or.inr outhi)) hperm_target
          · have hlow : zLe (zAdd lo delta) (zAdd ofs delta') := by
              change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta')
              have h := houtlo
              change ¬ intOfZ (zAdd ofs delta') < intOfZ (zAdd lo delta) at h
              omega
            have hhigh : zLt (zAdd ofs delta') (zAdd hi delta) := by
              change intOfZ (zAdd ofs delta') < intOfZ (zAdd hi delta)
              have h := outhi
              change ¬ intOfZ (zAdd hi delta) ≤ intOfZ (zAdd ofs delta') at h
              omega
            have hsrcBounds : zLe lo (zSub (zAdd ofs delta') delta) ∧
                zLt (zSub (zAdd ofs delta') delta) hi := by
              constructor
              · change intOfZ lo ≤ intOfZ (zSub (zAdd ofs delta') delta)
                rw [hzsub]
                rw [hzadd] at hlow
                omega
              · change intOfZ (zSub (zAdd ofs delta') delta) < intOfZ hi
                rw [hzsub]
                rw [hzadd] at hhigh
                omega
            have hpq : perm m1 b1' ofs Max Memtype.Nonempty := by
              apply perm_implies m1 b1' ofs Max p' Memtype.Nonempty
                (perm_max m1 b1' ofs k p' hperm_old)
                (perm_any_N p')
            have hpq' : perm m1 b1 (zSub (zAdd ofs delta') delta)
                Max Memtype.Nonempty := by
              apply perm_implies m1 b1 (zSub (zAdd ofs delta') delta)
                Max Freeable Memtype.Nonempty
                (perm_cur_max m1 b1 (zSub (zAdd ofs delta') delta) Freeable
                  (hsrcRange (zSub (zAdd ofs delta') delta) hsrcBounds))
                (perm_any_N Freeable)
            have hcontra := hno b1' b1 delta' delta ofs
              (zSub (zAdd ofs delta') delta) hmap hf hpq hpq'
            rcases hcontra with hne | hne
            · exact (hdst hne).elim
            · apply False.elim
              apply hne
              apply intOfZ_injective
              rw [hzadd, hzsub, hzadd]
              omega
      · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
          hdrop2 b2' (zAdd ofs delta') k p' (Or.inl hdst) hperm_target
  · intro b1' b2' delta' chunk ofs p' hmap hrange
    apply hmem.mi_align b1' b2' delta' chunk ofs p' hmap
    intro q hq
    exact perm_drop_4 m1 b1 lo hi p m1' hdrop b1' q Max p'
      (hrange q hq)
  · intro b1' ofs b2' delta' hmap hperm'
    have hperm_old : perm m1 b1' ofs Cur Readable :=
      perm_drop_4 m1 b1 lo hi p m1' hdrop b1' ofs Cur Readable hperm'
    have hmemval := hmem.mi_memval b1' ofs b2' delta' hmap hperm_old
    have hcont1 : m1'.mem_contents = m1.mem_contents := by
      have hd := hdrop
      unfold drop_perm at hd
      cases hdec : range_perm_dec m1 b1 lo hi Cur Freeable with
      | right _ => simp [hdec] at hd
      | left _ =>
          simp [hdec] at hd
          cases hd
          rfl
    have hcont2 : m2'.mem_contents = m2.mem_contents := by
      have hd := hdrop2
      unfold drop_perm at hd
      cases hdec : range_perm_dec m2 b2 (zAdd lo delta) (zAdd hi delta)
          Cur Freeable with
      | right _ => simp [hdec] at hd
      | left _ =>
          simp [hdec] at hd
          cases hd
          rfl
    rw [hcont1, hcont2]
    exact hmemval

end Mem

end CompCert4Lean.Common.Memory
-/

namespace CompCert4Lean.Common.Memory
namespace Mem

theorem valid_access_compat : valid_access_compatStatement := by
  intro m chunk1 chunk2 b ofs p hsize halign hvalid
  rcases hvalid with ⟨hrange, hdiv⟩
  constructor
  · simpa [hsize] using hrange
  · exact CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.divide_trans
      (CompCert4Lean.Common.Memdata.align_chunk chunk2) (CompCert4Lean.Common.Memdata.align_chunk chunk1) ofs
      (CompCert4Lean.Common.Memdata.align_le_divides chunk2 chunk1 halign) hdiv

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
namespace Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq

theorem setN_outside : setN_outsideStatement := by
  intro vl c p q h
  apply setN_other vl c p q
  intro r hr hreq
  subst q
  rcases hr with ⟨hrlo, hrhi⟩
  rcases h with hlt | hge
  · change intOfZ r < intOfZ p at hlt
    change intOfZ p ≤ intOfZ r at hrlo
    omega
  · change intOfZ (zAdd p (zOfNat vl.length)) ≤ intOfZ r at hge
    change intOfZ r < intOfZ (zAdd p (zOfNat vl.length)) at hrhi
    omega

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
namespace Mem

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

private theorem load_result_xtype_local :
    ∀ chunk v, Val.has_rettype (Val.load_result chunk v) (xtype_of_chunk chunk) := by
  intro chunk v
  cases chunk with
  | Mbool =>
      cases v with
      | Vint n =>
          rcases Val.norm_bool_cases (Vint (CompCert4Lean.Lib.Integers.Int.zero_ext
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) n)) with h | h | h
          · simp [Val.load_result, Val.has_rettype, xtype_of_chunk, h, Vfalse, Vtrue]
          · simp [Val.load_result, Val.has_rettype, xtype_of_chunk, h, Vfalse, Vtrue]
          · simp [Val.load_result, Val.has_rettype, xtype_of_chunk, h, Vfalse, Vtrue]
      | _ => simp [Val.load_result, Val.has_rettype, xtype_of_chunk]
  | Mint8signed =>
      cases v with
      | Vint n =>
          simp only [Val.load_result, xtype_of_chunk, Val.has_rettype]
          simpa using (CompCert4Lean.Lib.Integers.Int.sign_ext_idem_proof
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) n
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) by
              change 0 < (8 : Int); omega)).symm
      | _ => simp [Val.load_result, Val.has_rettype, xtype_of_chunk]
  | Mint8unsigned =>
      cases v with
      | Vint n =>
          simp only [Val.load_result, xtype_of_chunk, Val.has_rettype]
          simpa using (CompCert4Lean.Lib.Integers.Int.zero_ext_idem_proof_api
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) n
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) by
              change 0 ≤ (8 : Int); omega)).symm
      | _ => simp [Val.load_result, Val.has_rettype, xtype_of_chunk]
  | Mint16signed =>
      cases v with
      | Vint n =>
          simp only [Val.load_result, xtype_of_chunk, Val.has_rettype]
          simpa using (CompCert4Lean.Lib.Integers.Int.sign_ext_idem_proof
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16) n
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16) by
              change 0 < (16 : Int); omega)).symm
      | _ => simp [Val.load_result, Val.has_rettype, xtype_of_chunk]
  | Mint16unsigned =>
      cases v with
      | Vint n =>
          simp only [Val.load_result, xtype_of_chunk, Val.has_rettype]
          simpa using (CompCert4Lean.Lib.Integers.Int.zero_ext_idem_proof_api
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16) n
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16) by
              change 0 ≤ (16 : Int); omega)).symm
      | _ => simp [Val.load_result, Val.has_rettype, xtype_of_chunk]
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 =>
      cases v <;>
        simp [Val.load_result, Val.has_rettype, xtype_of_chunk,
          CompCert4Lean.X86_64.Archi.ptr64]

private theorem decode_val_xtype_local :
    CompCert4Lean.Common.Memdata.decode_val_xtypeStatement := by
  intro chunk cl
  cases h : proj_bytes cl with
  | none =>
      cases chunk with
      | Mbool => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mint8signed => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mint8unsigned => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mint16signed => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mint16unsigned => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mint32 =>
          by_cases hp : CompCert4Lean.X86_64.Archi.ptr64
          · simp [decode_val, h, hp, Val.has_rettype, xtype_of_chunk]
          · simpa [decode_val, h, hp] using
              load_result_xtype_local CompCert4Lean.Common.AST.Mint32
                (proj_value Q32 cl)
      | Mint64 =>
          by_cases hp : CompCert4Lean.X86_64.Archi.ptr64
          · simpa [decode_val, h, hp] using
              load_result_xtype_local CompCert4Lean.Common.AST.Mint64
                (proj_value Q64 cl)
          · simp [decode_val, h, hp, Val.has_rettype, xtype_of_chunk]
      | Mfloat32 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mfloat64 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Many32 =>
          simpa [decode_val, h] using
            load_result_xtype_local CompCert4Lean.Common.AST.Many32
              (proj_value Q32 cl)
      | Many64 =>
          simpa [decode_val, h] using
            load_result_xtype_local CompCert4Lean.Common.AST.Many64
              (proj_value Q64 cl)
  | some bl =>
      cases chunk with
      | Mbool =>
          rcases Val.norm_bool_cases
              (Vint (CompCert4Lean.Lib.Integers.Int.zero_ext
                (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8)
                (CompCert4Lean.Lib.Integers.Int.repr (decode_int bl)))) with hbool | hbool | hbool
          · simp [decode_val, h, Val.has_rettype, xtype_of_chunk, hbool, Vfalse, Vtrue]
          · simp [decode_val, h, Val.has_rettype, xtype_of_chunk, hbool, Vfalse, Vtrue]
          · simp [decode_val, h, Val.has_rettype, xtype_of_chunk, hbool, Vfalse, Vtrue]
      | Mint8signed =>
          simp only [decode_val, h, Val.has_rettype, xtype_of_chunk]
          simpa using (CompCert4Lean.Lib.Integers.Int.sign_ext_idem_proof
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8)
            (CompCert4Lean.Lib.Integers.Int.repr (decode_int bl))
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) by
              change 0 < (8 : Int); omega)).symm
      | Mint8unsigned =>
          simp only [decode_val, h, Val.has_rettype, xtype_of_chunk]
          simpa using (CompCert4Lean.Lib.Integers.Int.zero_ext_idem_proof_api
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8)
            (CompCert4Lean.Lib.Integers.Int.repr (decode_int bl))
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) by
              change 0 ≤ (8 : Int); omega)).symm
      | Mint16signed =>
          simp only [decode_val, h, Val.has_rettype, xtype_of_chunk]
          simpa using (CompCert4Lean.Lib.Integers.Int.sign_ext_idem_proof
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16)
            (CompCert4Lean.Lib.Integers.Int.repr (decode_int bl))
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16) by
              change 0 < (16 : Int); omega)).symm
      | Mint16unsigned =>
          simp only [decode_val, h, Val.has_rettype, xtype_of_chunk]
          simpa using (CompCert4Lean.Lib.Integers.Int.zero_ext_idem_proof_api
            (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16)
            (CompCert4Lean.Lib.Integers.Int.repr (decode_int bl))
            (show CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le
                .Z0 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 16) by
              change 0 ≤ (16 : Int); omega)).symm
      | Mint32 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mint64 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mfloat32 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Mfloat64 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Many32 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]
      | Many64 => simp [decode_val, h, Val.has_rettype, xtype_of_chunk]

theorem load_xtype : load_xtypeStatement := by
  intro m chunk b ofs v hload
  rw [load_result chunk m b ofs v hload]
  exact decode_val_xtype_local chunk _

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Lib.Maps

namespace Mem

theorem load_cast : load_castStatement := by
  intro m chunk b ofs v hload
  have htype := load_xtype m chunk b ofs v hload
  cases chunk with
  | Mbool =>
      rw [load_result Mbool m b ofs v hload]
      cases hbytes : proj_bytes (getN (size_chunk_nat Mbool) ofs
          (PMap.get b m.mem_contents)) with
      | none => simp [decode_val, hbytes, Val.norm_bool]
      | some bytes =>
          simp only [decode_val, hbytes]
          exact (Val.norm_bool_idem _).symm
  | Mint8signed =>
      cases v <;> simp only [xtype_of_chunk, Val.has_rettype] at htype <;>
        first | contradiction | rfl | exact congrArg Vint htype
  | Mint8unsigned =>
      cases v <;> simp only [xtype_of_chunk, Val.has_rettype] at htype <;>
        first | contradiction | rfl | exact congrArg Vint htype
  | Mint16signed =>
      cases v <;> simp only [xtype_of_chunk, Val.has_rettype] at htype <;>
        first | contradiction | rfl | exact congrArg Vint htype
  | Mint16unsigned =>
      cases v <;> simp only [xtype_of_chunk, Val.has_rettype] at htype <;>
        first | contradiction | rfl | exact congrArg Vint htype
  | Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 => trivial

end Mem
end CompCert4Lean.Common.Memory
namespace CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
namespace Mem
private theorem load_store_same_decode_undef_replicate (chunk : memory_chunk) :
    decode_val chunk (List.replicate (size_chunk_nat chunk) Undef) = Vundef := by
  obtain ⟨n, hn⟩ := size_chunk_nat_pos chunk
  rw [hn]
  simp only [List.replicate_succ]
  exact decode_val_undef _ _
private theorem load_store_same_check_value_inj (n : Nat) (v : val) (q : quantity) :
    check_value n v q (inj_value_rec n v q) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [inj_value_rec, check_value, Bool.and_eq_true]
      cases hv : Val.eq v v with
      | left hveq =>
          cases hq : quantity_eq q q with
          | left hqq =>
              exact ⟨⟨⟨by rfl, by rfl⟩, by simp⟩, ih⟩
          | right hn => exact False.elim (hn rfl)
      | right hn => exact False.elim (hn rfl)
private theorem load_store_same_proj_value_inj (v : val) (q : quantity) :
    proj_value q (inj_value q v) = v := by
  obtain ⟨n, hn⟩ := size_quantity_nat_pos q
  unfold inj_value
  rw [hn]
  unfold proj_value
  have hcv : check_value (Nat.succ n) v q
      (Fragment v q n :: inj_value_rec n v q) = true := by
    simp only [check_value, Bool.and_eq_true]
    cases hv : Val.eq v v with
    | left hveq =>
        cases hq : quantity_eq q q with
        | left hqq =>
            exact ⟨⟨⟨by rfl, by rfl⟩, by simp⟩, load_store_same_check_value_inj n v q⟩
        | right hn => exact False.elim (hn rfl)
    | right hn => exact False.elim (hn rfl)
  simp only [inj_value_rec]
  have htrue : check_value (size_quantity_nat q) v q
      (Fragment v q n :: inj_value_rec n v q) = true := by
    simpa [hn] using hcv
  by_cases h : check_value (size_quantity_nat q) v q
      (Fragment v q n :: inj_value_rec n v q) = true
  · simp [h]
  · exact False.elim (h htrue)
private theorem load_store_same_frag (chunk : memory_chunk) (v : val) (q : quantity)
    (hq : q = quantity_chunk chunk)
    (hc : chunk = Many32 ∨ chunk = Many64) :
    decode_val chunk (inj_value q v) = Val.load_result chunk v := by
  have hnone : ∀ (q : quantity) (v : val), proj_bytes (inj_value q v) = none := by
    intro q v
    obtain ⟨n, hn⟩ := size_quantity_nat_pos q
    rw [inj_value, hn]
    rfl
  rw [hq]
  unfold decode_val
  rw [hnone (quantity_chunk chunk) v]
  cases hc with
  | inl h =>
      subst chunk
      change Val.load_result Many32 (proj_value Q32 (inj_value Q32 v)) =
        Val.load_result Many32 v
      rw [load_store_same_proj_value_inj]
  | inr h =>
      subst chunk
      change Val.load_result Many64 (proj_value Q64 (inj_value Q64 v)) =
        Val.load_result Many64 v
      rw [load_store_same_proj_value_inj]
private theorem load_store_same_ptr32 (b : CompCert4Lean.Common.Values.block) (ofs : _) :
    decode_val Mint32 (encode_val Mint32 (Vptr b ofs)) =
      Val.load_result Mint32 (Vptr b ofs) := by
  by_cases hp : CompCert4Lean.X86_64.Archi.ptr64 = true
  · simp [encode_val, hp, decode_val, proj_bytes, Val.load_result]
  · simp [encode_val, hp]
    unfold decode_val
    have hnone : proj_bytes (inj_value Q32 (Vptr b ofs)) = none := by
      obtain ⟨n, hn⟩ := size_quantity_nat_pos Q32
      rw [inj_value, hn]
      rfl
    rw [hnone]
    rw [load_store_same_proj_value_inj]
    simp [hp, Val.load_result]
private theorem load_store_same_ptr64 (b : CompCert4Lean.Common.Values.block) (ofs : _) :
    decode_val Mint64 (encode_val Mint64 (Vptr b ofs)) =
      Val.load_result Mint64 (Vptr b ofs) := by
  by_cases hp : CompCert4Lean.X86_64.Archi.ptr64 = true
  · simp [encode_val, hp]
    unfold decode_val
    have hnone : proj_bytes (inj_value Q64 (Vptr b ofs)) = none := by
      obtain ⟨n, hn⟩ := size_quantity_nat_pos Q64
      rw [inj_value, hn]
      rfl
    rw [hnone]
    rw [load_store_same_proj_value_inj]
    simp [hp, Val.load_result]
  · simp [encode_val, hp, decode_val, proj_bytes, Val.load_result]
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Integers.WordCore
private theorem load_store_same_repr_pos (bits : Nat) (p : positive) :
    intOfZ (WordCore.unsigned (WordCore.repr bits (Zpos p))) =
      (posToNat p % (2 ^ bits) : Nat) := by
  change intOfZ (ZArith.BinInt.Z.of_nat _) = _
  rw [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  apply congrArg Int.ofNat
  change _ % (2 ^ bits) = posToNat p % (2 ^ bits)
  congr 1
  induction p with
  | xH => rfl
  | xI p ih => change 2 * _ + 1 = 2 * _ + 1; rw [ih]
  | xO p ih => change 2 * _ = 2 * _; rw [ih]

private theorem load_store_same_repr_nonneg (bits : Nat) (z : Z)
    (hz : 0 ≤ intOfZ z) :
    intOfZ (WordCore.unsigned (WordCore.repr bits z)) =
      intOfZ z % (2 : Int) ^ bits := by
  cases z with
  | Z0 => change (0 : Int) = 0 % (2 : Int) ^ bits; simp
  | Zpos p =>
      rw [load_store_same_repr_pos]
      simp only [intOfZ, Int.natCast_emod, Int.natCast_pow]
      rfl
  | Zneg p =>
      have hp := posToNat_positive p
      change 0 ≤ -(Int.ofNat (posToNat p)) at hz
      simp only [Int.ofNat_eq_natCast] at hz
      omega

private theorem load_store_same_div256 (z : Z) :
    intOfZ (ZArith.BinInt.Z.div z (zOfNat 256)) = intOfZ z / 256 := by
  unfold ZArith.BinInt.Z.div
  rw [intOfZ_zOfInt]
  rfl

private theorem load_store_same_bytes_step (n : Nat) (z : Z) (hz : 0 ≤ intOfZ z) :
    intOfZ (int_of_bytes (bytes_of_int (n + 1) z)) =
      intOfZ z % 256 +
        intOfZ (int_of_bytes (bytes_of_int n
          (ZArith.BinInt.Z.div z (zOfNat 256)))) * 256 := by
  simp only [bytes_of_int, int_of_bytes, ZArith.BinInt.Z.add,
    ZArith.BinInt.Z.mul, intOfZ_zOfInt]
  change intOfZ (CompCert4Lean.Lib.Integers.Byte.unsigned (CompCert4Lean.Lib.Integers.Byte.repr z)) +
    intOfZ (int_of_bytes (bytes_of_int n (ZArith.BinInt.Z.div z (zOfNat 256)))) * 256 = _
  rw [show intOfZ (CompCert4Lean.Lib.Integers.Byte.unsigned (CompCert4Lean.Lib.Integers.Byte.repr z)) = intOfZ z % 256 from
    load_store_same_repr_nonneg 8 z hz]

private theorem load_store_same_bytes_bounded (n : Nat) (z : Z)
    (hz : 0 ≤ intOfZ z) (hbound : intOfZ z < (256 : Int) ^ n) :
    intOfZ (int_of_bytes (bytes_of_int n z)) = intOfZ z := by
  induction n generalizing z with
  | zero =>
      change (0 : Int) = intOfZ z
      simp only [Int.pow_zero] at hbound
      omega
  | succ n ih =>
      rw [load_store_same_bytes_step n z hz]
      rw [ih]
      · rw [load_store_same_div256]
        exact Int.emod_add_ediv_mul _ _
      · rw [load_store_same_div256]
        omega
      · rw [load_store_same_div256]
        rw [Int.pow_succ] at hbound
        omega

private theorem load_store_same_proj_bytes (bl : List CompCert4Lean.Lib.Integers.byte) :
    proj_bytes (inj_bytes bl) = some bl := by
  induction bl with
  | nil => rfl
  | cons b bl ih =>
      change (match proj_bytes (inj_bytes bl) with
        | none => none | some l => some (b :: l)) = some (b :: bl)
      rw [ih]

private theorem load_store_same_word_nonneg {bits : Nat} (w : WordCore.Word bits) :
    0 ≤ intOfZ (WordCore.unsigned w) := by
  have h := w.intrange.1
  change (-1 : Int) < intOfZ (WordCore.unsigned w) at h
  omega

private theorem load_store_same_decode_word (bits n : Nat) (w : WordCore.Word bits)
    (hbound : intOfZ (WordCore.unsigned w) < (256 : Int) ^ n)
    (hbound' : intOfZ (WordCore.unsigned w) < (2 : Int) ^ bits) :
    WordCore.repr bits (decode_int (encode_int n (WordCore.unsigned w))) = w := by
  have hn := load_store_same_word_nonneg w
  have hdec : decode_int (encode_int n (WordCore.unsigned w)) = WordCore.unsigned w := by
    apply intOfZ_injective
    exact load_store_same_bytes_bounded n _ hn hbound
  rw [hdec]
  apply WordCore.ext
  apply intOfZ_injective
  change intOfZ (WordCore.unsigned (WordCore.repr bits (WordCore.unsigned w))) = _
  rw [load_store_same_repr_nonneg bits _ hn]
  exact Int.emod_eq_of_lt hn hbound'

private theorem load_store_same_decode_int32 (w : int) :
    CompCert4Lean.Lib.Integers.Int.repr (decode_int (encode_int 4 (Int.unsigned w))) = w := by
  apply load_store_same_decode_word 32 4 w
  all_goals exact w.intrange.2

private theorem load_store_same_decode_int64 (w : int64) :
    Int64.repr (decode_int (encode_int 8 (Int64.unsigned w))) = w := by
  apply load_store_same_decode_word 64 8 w
  all_goals exact w.intrange.2

private theorem load_store_same_decode_byte (z : Z) (hz : 0 ≤ intOfZ z) :
    intOfZ (decode_int (encode_int 1 z)) = intOfZ z % 256 := by
  change intOfZ (int_of_bytes (bytes_of_int (0 + 1) z)) = _
  rw [load_store_same_bytes_step 0 z hz]
  change intOfZ z % 256 + 0 * 256 = _
  omega

private theorem load_store_same_decode_short (z : Z) (hz : 0 ≤ intOfZ z) :
    intOfZ (decode_int (encode_int 2 z)) = intOfZ z % 65536 := by
  change intOfZ (int_of_bytes (bytes_of_int (1 + 1) z)) = _
  rw [load_store_same_bytes_step 1 z hz]
  have hd : 0 ≤ intOfZ (ZArith.BinInt.Z.div z (zOfNat 256)) := by
    rw [load_store_same_div256]
    omega
  rw [load_store_same_bytes_step 0 _ hd, load_store_same_div256]
  change intOfZ z % 256 + (intOfZ z / 256 % 256 + 0 * 256) * 256 = _
  omega

private theorem load_store_same_zero_ext8 (w : int) :
    Int.zero_ext (zOfNat 8) (CompCert4Lean.Lib.Integers.Int.repr (decode_int (encode_int 1 (Int.unsigned w)))) =
      Int.zero_ext (zOfNat 8) w := by
  have hn := load_store_same_word_nonneg w
  have hd := load_store_same_decode_byte (Int.unsigned w) hn
  have hdn : 0 ≤ intOfZ (decode_int (encode_int 1 (Int.unsigned w))) := by
    rw [hd]
    omega
  apply WordCore.ext
  change Int.unsigned (Int.zero_ext (zOfNat 8) _) = Int.unsigned (Int.zero_ext (zOfNat 8) w)
  rw [Int.zero_ext_mod_proof_api _ _ (by change (0 : Int) ≤ 8 ∧ (8 : Int) < 32; omega),
    Int.zero_ext_mod_proof_api _ _ (by change (0 : Int) ≤ 8 ∧ (8 : Int) < 32; omega)]
  apply intOfZ_injective
  simp only [ZArith.BinInt.Z.modulo, intOfZ_zOfInt]
  change intOfZ (Int.unsigned (CompCert4Lean.Lib.Integers.Int.repr (decode_int (encode_int 1 (Int.unsigned w))))) % 256 =
    intOfZ (Int.unsigned w) % 256
  change intOfZ (WordCore.unsigned (WordCore.repr 32 _)) % _ = _
  rw [load_store_same_repr_nonneg 32 _ hdn, hd]
  omega

private theorem load_store_same_zero_ext16 (w : int) :
    Int.zero_ext (zOfNat 16) (CompCert4Lean.Lib.Integers.Int.repr (decode_int (encode_int 2 (Int.unsigned w)))) =
      Int.zero_ext (zOfNat 16) w := by
  have hn := load_store_same_word_nonneg w
  have hd := load_store_same_decode_short (Int.unsigned w) hn
  have hdn : 0 ≤ intOfZ (decode_int (encode_int 2 (Int.unsigned w))) := by
    rw [hd]
    omega
  apply WordCore.ext
  change Int.unsigned (Int.zero_ext (zOfNat 16) _) = Int.unsigned (Int.zero_ext (zOfNat 16) w)
  rw [Int.zero_ext_mod_proof_api _ _ (by change (0 : Int) ≤ 16 ∧ (16 : Int) < 32; omega),
    Int.zero_ext_mod_proof_api _ _ (by change (0 : Int) ≤ 16 ∧ (16 : Int) < 32; omega)]
  apply intOfZ_injective
  simp only [ZArith.BinInt.Z.modulo, intOfZ_zOfInt]
  change intOfZ (Int.unsigned (CompCert4Lean.Lib.Integers.Int.repr (decode_int (encode_int 2 (Int.unsigned w))))) % 65536 =
    intOfZ (Int.unsigned w) % 65536
  change intOfZ (WordCore.unsigned (WordCore.repr 32 _)) % _ = _
  rw [load_store_same_repr_nonneg 32 _ hdn, hd]
  omega

private theorem load_store_same_decode_int8_val (w : int) :
    decode_val Mint8unsigned (encode_val Mint8unsigned (Vint w)) =
      Val.zero_ext (zOfNat 8) (Vint w) := by
  simp only [encode_val, decode_val, load_store_same_proj_bytes]
  exact congrArg Vint (load_store_same_zero_ext8 w)

private theorem load_store_same_decode_int16_val (w : int) :
    decode_val Mint16unsigned (encode_val Mint16unsigned (Vint w)) =
      Val.zero_ext (zOfNat 16) (Vint w) := by
  simp only [encode_val, decode_val, load_store_same_proj_bytes]
  exact congrArg Vint (load_store_same_zero_ext16 w)

private theorem load_store_same_decode_int32_val (w : int) :
    decode_val Mint32 (encode_val Mint32 (Vint w)) = Vint w := by
  simp only [encode_val, decode_val, load_store_same_proj_bytes]
  exact congrArg Vint (load_store_same_decode_int32 w)

private theorem load_store_same_decode_int64_val (w : int64) :
    decode_val Mint64 (encode_val Mint64 (Vlong w)) = Vlong w := by
  simp only [encode_val, decode_val, load_store_same_proj_bytes]
  exact congrArg Vlong (load_store_same_decode_int64 w)

private theorem load_store_same_decode_float32_val (w : CompCert4Lean.Lib.Floats.float32) :
    decode_val Mfloat32 (encode_val Mfloat32 (Vsingle w)) = Vsingle w := by
  simp only [encode_val, decode_val, load_store_same_proj_bytes]
  change Vsingle (CompCert4Lean.Lib.Floats.Float32.of_bits (CompCert4Lean.Lib.Integers.Int.repr
    (decode_int (encode_int 4 (Int.unsigned (CompCert4Lean.Lib.Floats.Float32.to_bits w)))))) = _
  rw [load_store_same_decode_int32, CompCert4Lean.Lib.Floats.Float32.of_to_bits]

private theorem load_store_same_decode_float64_val (w : CompCert4Lean.Lib.Floats.float) :
    decode_val Mfloat64 (encode_val Mfloat64 (Vfloat w)) = Vfloat w := by
  simp only [encode_val, decode_val, load_store_same_proj_bytes]
  change Vfloat (CompCert4Lean.Lib.Floats.Float.of_bits (Int64.repr
    (decode_int (encode_int 8 (Int64.unsigned (CompCert4Lean.Lib.Floats.Float.to_bits w)))))) = _
  rw [load_store_same_decode_int64, CompCert4Lean.Lib.Floats.Float.of_to_bits]

private def load_store_same_private_integer_name (suffix : String) : Lean.Name :=
  let p := Lean.Name.str
    (Lean.Name.str
      (Lean.Name.str
        (Lean.Name.str Lean.Name.anonymous "_private") "CompCert4Lean") "Lib")
    "Integers"
  let p := Lean.Name.num p 0
  suffix.splitOn "." |>.foldl Lean.Name.str p

private def load_store_same_simp_private (suffixes : List String) :
    Lean.Elab.Tactic.TacticM Unit := do
  let mut ts : Lean.Meta.SimpTheorems := {}
  for suffix in suffixes do
    let eqs ← Lean.Meta.getEqnsFor? (load_store_same_private_integer_name suffix)
    match eqs with
    | some eqs =>
        for eqn in eqs do
          let xs ← Lean.Meta.mkSimpTheoremFromConst eqn
          for x in xs do ts := ts.addSimpTheorem x
    | none => pure ()
  let ctx ← Lean.Meta.Simp.mkContext {} #[ts]
  let g ← Lean.Elab.Tactic.getMainGoal
  let (r, _) ← Lean.Meta.simpGoal g ctx
  match r with
  | none => Lean.Elab.Tactic.replaceMainGoal []
  | some (_, g') => Lean.Elab.Tactic.replaceMainGoal [g']

private theorem load_store_same_zero_ext_bit (n : Z) (x : int) (j : Z)
    (hj0 : 0 ≤ intOfZ j) (hjn : intOfZ j < intOfZ n) :
    Int.testbit (Int.zero_ext n x) j = Int.testbit x j := by
  rw [Int.bits_zero_ext_proof n x j hj0]
  run_tac load_store_same_simp_private ["CompCert4Lean.Lib.Integers.zltSelect"]
  cases hs : CompCert4Lean.Lib.Coqlib.zlt j n with
  | left _ =>
      run_tac load_store_same_simp_private ["CompCert4Lean.Lib.Integers.sumboolSelect"]
      rfl
  | right hge =>
      change intOfZ n ≤ intOfZ j at hge
      omega

private theorem load_store_same_sign_ext_congr (n : Z) (x y : int)
    (hn : 0 < intOfZ n) (hzero : Int.zero_ext n x = Int.zero_ext n y) :
    Int.sign_ext n x = Int.sign_ext n y := by
  have hlow (j : Z) (hj0 : 0 ≤ intOfZ j) (hjn : intOfZ j < intOfZ n) :
      Int.testbit x j = Int.testbit y j := by
    rw [← load_store_same_zero_ext_bit n x j hj0 hjn, hzero,
      load_store_same_zero_ext_bit n y j hj0 hjn]
  apply Int.same_bits_eq_proof
  intro i hi
  rw [Int.bits_sign_ext_proof n x i hi, Int.bits_sign_ext_proof n y i hi]
  run_tac load_store_same_simp_private ["CompCert4Lean.Lib.Integers.zltSelect"]
  cases hs : CompCert4Lean.Lib.Coqlib.zlt i n with
  | left hlt =>
      run_tac load_store_same_simp_private ["CompCert4Lean.Lib.Integers.sumboolSelect"]
      exact hlow i hi.1 hlt
  | right _ =>
      run_tac load_store_same_simp_private ["CompCert4Lean.Lib.Integers.sumboolSelect",
        "CompCert4Lean.Lib.Integers.zSub", "CompCert4Lean.Lib.Integers.zOne"]
      have hsub : intOfZ (zSub n z1) = intOfZ n - 1 := by
        change intOfZ (zOfInt (intOfZ n - 1)) = _
        rw [intOfZ_zOfInt]
      exact hlow (zSub n z1) (by rw [hsub]; omega) (by rw [hsub]; omega)

private theorem load_store_same_decode_id (v : val) (chunk : memory_chunk) :
    decode_val chunk (encode_val chunk v) = Val.load_result chunk v := by
  cases v with
  | Vundef =>
      cases chunk with
      | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mint64 | Mfloat32 | Mfloat64 =>
          exact load_store_same_decode_undef_replicate _
      | Many32 => exact load_store_same_frag Many32 Vundef Q32 rfl (Or.inl rfl)
      | Many64 => exact load_store_same_frag Many64 Vundef Q64 rfl (Or.inr rfl)
  | Vint n =>
      cases chunk with
      | Mbool =>
          simp only [encode_val, decode_val, load_store_same_proj_bytes]
          simp only [Val.load_result]
          change Val.norm_bool (Vint
            (CompCert4Lean.Lib.Integers.Int.zero_ext
              (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8)
              (CompCert4Lean.Lib.Integers.Int.repr
                (decode_int (encode_int 1 (CompCert4Lean.Lib.Integers.Int.unsigned n)))))) =
            Val.norm_bool (Vint
              (CompCert4Lean.Lib.Integers.Int.zero_ext
                (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 8) n))
          rw [load_store_same_zero_ext8 n]
      | Mint8signed =>
          simp only [encode_val, decode_val, load_store_same_proj_bytes]
          exact congrArg Vint (load_store_same_sign_ext_congr (zOfNat 8) _ _
            (by decide) (load_store_same_zero_ext8 n))
      | Mint8unsigned => exact load_store_same_decode_int8_val n
      | Mint16signed =>
          simp only [encode_val, decode_val, load_store_same_proj_bytes]
          exact congrArg Vint (load_store_same_sign_ext_congr (zOfNat 16) _ _
            (by decide) (load_store_same_zero_ext16 n))
      | Mint16unsigned => exact load_store_same_decode_int16_val n
      | Mint32 => exact load_store_same_decode_int32_val n
      | Mint64 | Mfloat32 | Mfloat64 => exact load_store_same_decode_undef_replicate _
      | Many32 => exact load_store_same_frag Many32 (Vint n) Q32 rfl (Or.inl rfl)
      | Many64 => exact load_store_same_frag Many64 (Vint n) Q64 rfl (Or.inr rfl)
  | Vlong n =>
      cases chunk with
      | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mfloat32 | Mfloat64 => exact load_store_same_decode_undef_replicate _
      | Mint64 => exact load_store_same_decode_int64_val n
      | Many32 => exact load_store_same_frag Many32 (Vlong n) Q32 rfl (Or.inl rfl)
      | Many64 => exact load_store_same_frag Many64 (Vlong n) Q64 rfl (Or.inr rfl)
  | Vfloat f =>
      cases chunk with
      | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mint64 | Mfloat32 => exact load_store_same_decode_undef_replicate _
      | Mfloat64 => exact load_store_same_decode_float64_val f
      | Many32 => exact load_store_same_frag Many32 (Vfloat f) Q32 rfl (Or.inl rfl)
      | Many64 => exact load_store_same_frag Many64 (Vfloat f) Q64 rfl (Or.inr rfl)
  | Vsingle f =>
      cases chunk with
      | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mint64 | Mfloat64 => exact load_store_same_decode_undef_replicate _
      | Mfloat32 => exact load_store_same_decode_float32_val f
      | Many32 => exact load_store_same_frag Many32 (Vsingle f) Q32 rfl (Or.inl rfl)
      | Many64 => exact load_store_same_frag Many64 (Vsingle f) Q64 rfl (Or.inr rfl)
  | Vptr b ofs =>
      cases chunk with
      | Mbool | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mfloat32 | Mfloat64 => exact load_store_same_decode_undef_replicate _
      | Mint32 => exact load_store_same_ptr32 b ofs
      | Mint64 => exact load_store_same_ptr64 b ofs
      | Many32 => exact load_store_same_frag Many32 (Vptr b ofs) Q32 rfl (Or.inl rfl)
      | Many64 => exact load_store_same_frag Many64 (Vptr b ofs) Q64 rfl (Or.inr rfl)

theorem load_store_same : load_store_sameStatement := by
  intro chunk m1 b ofs v m2 hstore
  have hv : valid_access m2 chunk b ofs Readable := by
    apply store_valid_access_1 chunk m1 b ofs v m2 hstore chunk b ofs Readable
    exact valid_access_implies m1 chunk b ofs Writable Readable
      (store_valid_access_3 chunk m1 b ofs v m2 hstore) perm_W_R
  unfold load
  cases hdec : valid_access_dec m2 chunk b ofs Readable with
  | right hn => exact False.elim (hn hv)
  | left hp =>
      simp only [boolOfSumbool, Bool.true_eq, if_true]
      rw [store_mem_contents chunk m1 b ofs v m2 hstore, pmapGetSetSame]
      rw [← CompCert4Lean.Common.Memdata.encode_val_length chunk v, getN_setN_same]
      exact congrArg some (load_store_same_decode_id v chunk)

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory
namespace Mem

theorem loadbytes_storebytes_disjoint : loadbytes_storebytes_disjointStatement :=
  loadbytes_storebytes_disjoint_aux

end Mem
end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps

namespace Mem

theorem drop_mapped_inj : drop_mapped_injStatement := by
  intro f m1 m2 b1 b2 delta lo hi p m1' hmem hdrop hno hf
  have hzadd (x y : Z) : intOfZ (zAdd x y) = intOfZ x + intOfZ y := by
    change intOfZ (zOfInt (intOfZ x + intOfZ y)) = _
    rw [intOfZ_zOfInt]
  have hzsub (x y : Z) : intOfZ (zSub x y) = intOfZ x - intOfZ y := by
    change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
    rw [intOfZ_zOfInt]
  have hzadd_sub (x y : Z) : zAdd (zSub x y) y = x := by
    apply intOfZ_injective
    rw [hzadd, hzsub]
    omega
  have hsrcRange := range_perm_drop_1 m1 b1 lo hi p m1' hdrop
  have hdstRange : range_perm m2 b2 (zAdd lo delta) (zAdd hi delta)
      Cur Freeable := by
    intro ofs' hofs'
    rw [← hzadd_sub ofs' delta]
    apply perm_inj f m1 m2 b1 (zSub ofs' delta) Cur Freeable b2 delta hmem
      (hsrcRange (zSub ofs' delta) ?_) hf
    rcases hofs' with ⟨hlo', hhi'⟩
    constructor
    · change intOfZ lo ≤ intOfZ (zSub ofs' delta)
      rw [hzsub]
      change intOfZ (zAdd lo delta) ≤ intOfZ ofs' at hlo'
      rw [hzadd] at hlo'
      omega
    · change intOfZ (zSub ofs' delta) < intOfZ hi
      rw [hzsub]
      change intOfZ ofs' < intOfZ (zAdd hi delta) at hhi'
      rw [hzadd] at hhi'
      omega
  rcases range_perm_drop_2 m2 b2 (zAdd lo delta) (zAdd hi delta) p hdstRange with
    ⟨m2', hdrop2⟩
  refine ⟨m2', hdrop2, ?_⟩
  constructor
  · intro b1' b2' delta' ofs k p' hmap hperm'
    have hperm_old : perm m1 b1' ofs k p' :=
      perm_drop_4 m1 b1 lo hi p m1' hdrop b1' ofs k p' hperm'
    have hperm_target : perm m2 b2' (zAdd ofs delta') k p' :=
      hmem.mi_perm b1' b2' delta' ofs k p' hmap hperm_old
    by_cases hsrc : b1' = b1
    · subst b1'
      have hpair : (b2', delta') = (b2, delta) :=
        Option.some.inj (hmap.symm.trans hf)
      cases hpair
      by_cases houtlo : zLt (zAdd ofs delta) (zAdd lo delta)
      · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
          hdrop2 b2 (zAdd ofs delta) k p' (Or.inr (Or.inl houtlo))
          hperm_target
      · by_cases outhi : zLe (zAdd hi delta) (zAdd ofs delta)
        · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
            hdrop2 b2 (zAdd ofs delta) k p' (Or.inr (Or.inr outhi))
            hperm_target
        · have hbounds : zLe lo ofs ∧ zLt ofs hi := by
            constructor
            · change intOfZ lo ≤ intOfZ ofs
              have h := houtlo
              change ¬ intOfZ (zAdd ofs delta) < intOfZ (zAdd lo delta) at h
              have h' : ¬ (intOfZ ofs + intOfZ delta < intOfZ lo + intOfZ delta) := by
                simpa only [hzadd] using h
              omega
            · change intOfZ ofs < intOfZ hi
              have h := outhi
              change ¬ intOfZ (zAdd hi delta) ≤ intOfZ (zAdd ofs delta) at h
              have h' : ¬ (intOfZ hi + intOfZ delta ≤ intOfZ ofs + intOfZ delta) := by
                simpa only [hzadd] using h
              omega
          apply perm_implies m2' b2 (zAdd ofs delta) k p p'
            (perm_drop_1 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
              hdrop2 (zAdd ofs delta) k
              (by
                constructor
                · exact by
                    have hb : intOfZ lo ≤ intOfZ ofs := by
                      change intOfZ lo ≤ intOfZ ofs
                      exact hbounds.1
                    change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta)
                    rw [hzadd lo delta, hzadd ofs delta]
                    omega
                · exact by
                    have hb : intOfZ ofs < intOfZ hi := by
                      change intOfZ ofs < intOfZ hi
                      exact hbounds.2
                    change intOfZ (zAdd ofs delta) < intOfZ (zAdd hi delta)
                    rw [hzadd ofs delta, hzadd hi delta]
                    omega))
            (perm_drop_2 m1 b1 lo hi p m1' hdrop ofs k p' hbounds hperm')
    · by_cases hdst : b2' = b2
      · subst b2'
        by_cases houtlo : zLt (zAdd ofs delta') (zAdd lo delta)
        · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
            hdrop2 b2 (zAdd ofs delta') k p'
            (Or.inr (Or.inl houtlo)) hperm_target
        · by_cases outhi : zLe (zAdd hi delta) (zAdd ofs delta')
          · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
              hdrop2 b2 (zAdd ofs delta') k p'
              (Or.inr (Or.inr outhi)) hperm_target
          · have hlow : zLe (zAdd lo delta) (zAdd ofs delta') := by
              change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta')
              have h := houtlo
              change ¬ intOfZ (zAdd ofs delta') < intOfZ (zAdd lo delta) at h
              omega
            have hhigh : zLt (zAdd ofs delta') (zAdd hi delta) := by
              change intOfZ (zAdd ofs delta') < intOfZ (zAdd hi delta)
              have h := outhi
              change ¬ intOfZ (zAdd hi delta) ≤ intOfZ (zAdd ofs delta') at h
              omega
            have hsrcBounds : zLe lo (zSub (zAdd ofs delta') delta) ∧
                zLt (zSub (zAdd ofs delta') delta) hi := by
              constructor
              · change intOfZ lo ≤ intOfZ (zSub (zAdd ofs delta') delta)
                rw [hzsub, hzadd ofs delta']
                have hlow' := hlow
                change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta') at hlow'
                rw [hzadd lo delta, hzadd ofs delta'] at hlow'
                omega
              · change intOfZ (zSub (zAdd ofs delta') delta) < intOfZ hi
                rw [hzsub, hzadd ofs delta']
                have hhigh' := hhigh
                change intOfZ (zAdd ofs delta') < intOfZ (zAdd hi delta) at hhigh'
                rw [hzadd ofs delta', hzadd hi delta] at hhigh'
                omega
            have hpq : perm m1 b1' ofs Max Memtype.Nonempty := by
              apply perm_implies m1 b1' ofs Max p' Memtype.Nonempty
                (perm_max m1 b1' ofs k p' hperm_old)
                (perm_any_N p')
            have hpq' : perm m1 b1 (zSub (zAdd ofs delta') delta)
                Max Memtype.Nonempty := by
              apply perm_implies m1 b1 (zSub (zAdd ofs delta') delta)
                Max Freeable Memtype.Nonempty
                (perm_cur_max m1 b1 (zSub (zAdd ofs delta') delta) Freeable
                  (hsrcRange (zSub (zAdd ofs delta') delta) hsrcBounds))
                (perm_any_N Freeable)
            have hcontra := hno b1' b2 delta' b1 b2 delta ofs
              (zSub (zAdd ofs delta') delta) (by exact hsrc) hmap hf hpq hpq'
            rcases hcontra with hne | hne
            · exact (hne rfl).elim
            · apply False.elim
              apply hne
              apply intOfZ_injective
              simp only [hzadd, hzsub]
              omega
      · exact perm_drop_3 m2 b2 (zAdd lo delta) (zAdd hi delta) p m2'
          hdrop2 b2' (zAdd ofs delta') k p' (Or.inl hdst) hperm_target
  · intro b1' b2' delta' chunk ofs p' hmap hrange
    apply hmem.mi_align b1' b2' delta' chunk ofs p' hmap
    intro q hq
    exact perm_drop_4 m1 b1 lo hi p m1' hdrop b1' q Max p'
      (hrange q hq)
  · intro b1' ofs b2' delta' hmap hperm'
    have hperm_old : perm m1 b1' ofs Cur Readable :=
      perm_drop_4 m1 b1 lo hi p m1' hdrop b1' ofs Cur Readable hperm'
    have hmemval := hmem.mi_memval b1' ofs b2' delta' hmap hperm_old
    have hcont1 : m1'.mem_contents = m1.mem_contents := by
      have hd := hdrop
      unfold drop_perm at hd
      cases hdec : range_perm_dec m1 b1 lo hi Cur Freeable with
      | right _ => simp [hdec] at hd
      | left _ =>
          simp [hdec] at hd
          cases hd
          rfl
    have hcont2 : m2'.mem_contents = m2.mem_contents := by
      have hd := hdrop2
      unfold drop_perm at hd
      cases hdec : range_perm_dec m2 b2 (zAdd lo delta) (zAdd hi delta)
          Cur Freeable with
      | right _ => simp [hdec] at hd
      | left _ =>
          simp [hdec] at hd
          cases hd
          rfl
    rw [hcont1, hcont2]
    exact hmemval

end Mem

end CompCert4Lean.Common.Memory
namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem loadv_extends : loadv_extendsStatement := by
  intro chunk m1 m2 addr1 addr2 v1 hext hload haddr
  cases haddr with
  | lessdef_refl =>
      unfold loadv at hload ⊢
      cases addr1 with
      | Vundef => simp at hload
      | Vint _ => simp at hload
      | Vlong _ => simp at hload
      | Vfloat _ => simp at hload
      | Vsingle _ => simp at hload
      | Vptr b ofs =>
          rcases load_extends chunk m1 m2 b (Ptrofs.unsigned ofs) v1 hext hload with
            ⟨v2, hload2, hv⟩
          exact ⟨v2, hload2, hv⟩
  | lessdef_undef =>
      simp [loadv] at hload

theorem loadbytes_extends : loadbytes_extendsStatement := by
  intro m1 m2 b ofs len bytes1 hext hload
  rcases loadbytes_inj inject_id m1 m2 len b ofs b (.Z0 : Z) bytes1
      hext.mext_inj hload rfl with ⟨bytes2, hload2, hlist⟩
  refine ⟨bytes2, ?_, ?_⟩
  · have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
      apply intOfZ_injective
      change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
      rw [intOfZ_zOfInt]
      simp
    simpa [hzadd] using hload2
  · exact hlist

theorem store_within_extends : store_within_extendsStatement := by
  intro chunk m1 m2 b ofs v1 m1' v2 hext hstore hv
  have hno : meminj_no_overlap inject_id m1 := by
    unfold meminj_no_overlap
    unfold inject_id
    intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hneq hmap1 hmap2 hp1 hp2
    left
    cases hmap1
    cases hmap2
    exact hneq
  have hv' : Val.inject inject_id v1 v2 := (val_inject_id v1 v2).mpr hv
  rcases store_mapped_inj inject_id chunk m1 b ofs v1 m1' m2 b (.Z0 : Z) v2
      hext.mext_inj hstore hno rfl hv' with ⟨m2', hstore2, hinj⟩
  have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
    apply intOfZ_injective
    change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
    rw [intOfZ_zOfInt]
    simp
  have hstore2' : store chunk m2 b ofs v2 = some m2' := by
    simpa [hzadd] using hstore2
  refine ⟨m2', hstore2', ?_⟩
  constructor
  · calc
      m1'.nextblock = m1.nextblock := nextblock_store chunk m1 b ofs v1 m1' hstore
      _ = m2.nextblock := hext.mext_next
      _ = m2'.nextblock := (nextblock_store chunk m2 b ofs v2 m2' hstore2').symm
  · exact hinj
  · intro b' ofs' k p hperm
    have hperm2 : perm m2 b' ofs' k p :=
      perm_store_2 chunk m2 b ofs v2 m2' hstore2' b' ofs' k p hperm
    rcases hext.mext_perm_inv b' ofs' k p hperm2 with hperm1 | hnot
    · exact Or.inl (perm_store_1 chunk m1 b ofs v1 m1' hstore b' ofs' k p hperm1)
    · right
      intro hperm1'
      apply hnot
      exact perm_store_2 chunk m1 b ofs v1 m1' hstore b' ofs' Max Nonempty hperm1'

theorem storev_extends : storev_extendsStatement := by
  intro chunk m1 m2 addr1 v1 m1' addr2 v2 hext hstore haddr hv
  cases haddr with
  | lessdef_refl =>
      unfold storev at hstore ⊢
      cases addr1 with
      | Vundef => simp at hstore
      | Vint _ => simp at hstore
      | Vlong _ => simp at hstore
      | Vfloat _ => simp at hstore
      | Vsingle _ => simp at hstore
      | Vptr b ofs =>
          exact store_within_extends chunk m1 m2 b (Ptrofs.unsigned ofs) v1 m1' v2
            hext hstore hv
  | lessdef_undef =>
      simp [storev] at hstore

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem storebytes_within_extends : storebytes_within_extendsStatement := by
  intro m1 m2 b ofs bytes1 m1' bytes2 hext hstore hbytes
  have hno : meminj_no_overlap inject_id m1 := by
    unfold meminj_no_overlap
    unfold inject_id
    intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hneq hmap1 hmap2 hp1 hp2
    left
    cases hmap1
    cases hmap2
    exact hneq
  rcases storebytes_mapped_inj inject_id m1 b ofs bytes1 m1'
      m2 b (.Z0 : Z) bytes2 hext.mext_inj hstore hno rfl hbytes with
    ⟨m2', hstore2, hinj⟩
  have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
    apply intOfZ_injective
    change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
    rw [intOfZ_zOfInt]
    simp
  have hstore2' : storebytes m2 b ofs bytes2 = some m2' := by
    simpa [hzadd] using hstore2
  refine ⟨m2', hstore2', ?_⟩
  constructor
  · calc
      m1'.nextblock = m1.nextblock := nextblock_storebytes m1 b ofs bytes1 m1' hstore
      _ = m2.nextblock := hext.mext_next
      _ = m2'.nextblock := (nextblock_storebytes m2 b ofs bytes2 m2' hstore2').symm
  · exact hinj
  · intro b' ofs' k p hperm
    have hperm2 : perm m2 b' ofs' k p :=
      perm_storebytes_2 m2 b ofs bytes2 m2' hstore2' b' ofs' k p hperm
    rcases hext.mext_perm_inv b' ofs' k p hperm2 with hperm1 | hnot
    · exact Or.inl (perm_storebytes_1 m1 b ofs bytes1 m1' hstore b' ofs' k p hperm1)
    · right
      intro hperm1'
      apply hnot
      exact perm_storebytes_2 m1 b ofs bytes1 m1' hstore b' ofs' Max Nonempty hperm1'

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem alloc_extends : alloc_extendsStatement := by
  intro m1 m2 lo1 hi1 b m1' lo2 hi2 hext halloc hlo hhi
  cases halloc2 : alloc m2 lo2 hi2 with
  | mk m2' b2 =>
      have hb : b2 = b := by
        rw [alloc_result m2 lo2 hi2 m2' b2 halloc2,
          alloc_result m1 lo1 hi1 m1' b halloc]
        exact hext.mext_next.symm
      subst b2
      refine ⟨m2', rfl, ?_⟩
      constructor
      · rw [nextblock_alloc m1 lo1 hi1 m1' b halloc,
          nextblock_alloc m2 lo2 hi2 m2' b halloc2, hext.mext_next]
      · apply alloc_left_mapped_inj inject_id m1 m2' lo1 hi1 m1' b b (.Z0 : Z)
          (alloc_right_inj inject_id m1 m2 lo2 hi2 b m2' hext.mext_inj halloc2)
          halloc (valid_new_block m2 lo2 hi2 m2' b halloc2)
        · intro chunk _
          refine ⟨.Z0, ?_⟩
          apply intOfZ_injective
          change 0 = intOfZ (zOfInt (intOfZ (align_chunk chunk) * 0))
          rw [intOfZ_zOfInt]
          simp
        · intro ofs k p hrange
          have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
            apply intOfZ_injective
            change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
            rw [intOfZ_zOfInt]
            simp
          rw [hzadd]
          apply perm_implies m2' b ofs k Freeable p
          · apply perm_alloc_2 m2 lo2 hi2 m2' b halloc2 ofs k
            change intOfZ lo2 ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi2
            change intOfZ lo1 ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi1 at hrange
            change intOfZ lo2 ≤ intOfZ lo1 at hlo
            change intOfZ hi1 ≤ intOfZ hi2 at hhi
            omega
          · exact perm_F_any p
        · rfl
      · intro b' ofs k p hperm
        by_cases hb' : b' = b
        · subst b'
          by_cases hrange : zLe lo1 ofs ∧ zLt ofs hi1
          · left
            exact perm_implies m1' b ofs k Freeable p
              (perm_alloc_2 m1 lo1 hi1 m1' b halloc ofs k hrange)
              (perm_F_any p)
          · right
            intro hp
            exact hrange (perm_alloc_3 m1 lo1 hi1 m1' b halloc ofs Max Nonempty hp)
        · have hperm2 := perm_alloc_4 m2 lo2 hi2 m2' b halloc2 b' ofs k p hperm hb'
          rcases hext.mext_perm_inv b' ofs k p hperm2 with hp1 | hn
          · exact Or.inl (perm_alloc_1 m1 lo1 hi1 m1' b halloc b' ofs k p hp1)
          · right
            intro hp
            exact hn (perm_alloc_4 m1 lo1 hi1 m1' b halloc b' ofs Max Nonempty hp hb')

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem free_left_extends : free_left_extendsStatement := by
  intro m1 m2 b lo hi m1' hext hfree
  constructor
  · rw [nextblock_free m1 b lo hi m1' hfree]
    exact hext.mext_next
  · exact free_left_inj inject_id m1 m2 b lo hi m1' hext.mext_inj hfree
  · intro b' ofs k p hp
    rcases hext.mext_perm_inv b' ofs k p hp with hp1 | hn
    · rcases perm_free_inv m1 b lo hi m1' hfree b' ofs k p hp1 with
        ⟨hb, hlo, hhi⟩ | hp1'
      · subst b'
        right
        exact perm_free_2 m1 b lo hi m1' hfree ofs Max Nonempty ⟨hlo, hhi⟩
      · exact Or.inl hp1'
    · right
      intro hp1'
      exact hn (perm_free_3 m1 b lo hi m1' hfree b' ofs Max Nonempty hp1')

theorem free_right_extends : free_right_extendsStatement := by
  intro m1 m2 b lo hi m2' hext hfree hno
  constructor
  · rw [nextblock_free m2 b lo hi m2' hfree]
    exact hext.mext_next
  · apply free_right_inj inject_id m1 m2 b lo hi m2' hext.mext_inj hfree
    intro b' delta ofs k p hmap hp hrange
    have heq : (b', (.Z0 : Z)) = (b, delta) := Option.some.inj hmap
    cases heq
    apply hno ofs k p hp
    have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
      apply intOfZ_injective
      change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
      rw [intOfZ_zOfInt]
      simp
    simpa [hzadd] using hrange
  · intro b' ofs k p hp
    exact hext.mext_perm_inv b' ofs k p
      (perm_free_3 m2 b lo hi m2' hfree b' ofs k p hp)

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem valid_access_extends : valid_access_extendsStatement := by
  intro m1 m2 chunk b ofs p hext hv
  have hmap : inject_id b = some (b, (.Z0 : Z)) := by rfl
  have h := valid_access_inj inject_id m1 m2 b b (.Z0 : Z) chunk ofs p
    hext.mext_inj hmap hv
  have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
    apply intOfZ_injective
    change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
    rw [intOfZ_zOfInt]
    simp
  simpa [hzadd] using h

theorem valid_pointer_extends : valid_pointer_extendsStatement := by
  intro m1 m2 b ofs hext hv
  rw [valid_pointer_valid_access] at hv ⊢
  exact valid_access_extends m1 m2 Mint8unsigned b ofs Memtype.Nonempty hext hv

theorem weak_valid_pointer_extends : weak_valid_pointer_extendsStatement := by
  intro m1 m2 b ofs hext hv
  unfold weak_valid_pointer at hv ⊢
  rcases Bool.or_eq_true_iff.mp hv with h | h
  · apply Bool.or_eq_true_iff.mpr
    left
    exact valid_pointer_extends m1 m2 b ofs hext h
  · apply Bool.or_eq_true_iff.mpr
    right
    exact valid_pointer_extends m1 m2 b (zSub ofs z1) hext h

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem free_parallel_extends : free_parallel_extendsStatement := by
  intro m1 m2 b lo hi m1' hext hfree
  have hperm1 : range_perm m1 b lo hi Cur Freeable :=
    free_range_perm m1 b lo hi m1' hfree
  have hperm2 : range_perm m2 b lo hi Cur Freeable := by
    intro ofs hofs
    have hp := hperm1 ofs hofs
    have hp2 := hext.mext_inj.mi_perm b b (.Z0 : Z) ofs Cur Freeable
      (by rfl) hp
    have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
      apply intOfZ_injective
      change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
      rw [intOfZ_zOfInt]
      simp
    simpa [hzadd] using hp2
  obtain ⟨m2', hfree2⟩ := range_perm_free m2 b lo hi hperm2
  refine ⟨m2', hfree2, ?_⟩
  have hleft : «extends» m1' m2 := free_left_extends m1 m2 b lo hi m1' hext hfree
  constructor
  · rw [nextblock_free m1 b lo hi m1' hfree,
      nextblock_free m2 b lo hi m2' hfree2]
    exact hext.mext_next
  · apply free_right_inj inject_id m1' m2 b lo hi m2' hleft.mext_inj hfree2
    intro b' delta ofs k p hmap hp hrange
    have heq : (b', (.Z0 : Z)) = (b, delta) := Option.some.inj hmap
    cases heq
    apply (perm_free_2 m1 b lo hi m1' hfree ofs k p ?_) hp
    have hzadd : zAdd ofs (.Z0 : Z) = ofs := by
      apply intOfZ_injective
      change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
      rw [intOfZ_zOfInt]
      simp
    simpa [hzadd] using hrange
  · intro b' ofs k p hp
    have hp2 := perm_free_3 m2 b lo hi m2' hfree2 b' ofs k p hp
    rcases hext.mext_perm_inv b' ofs k p hp2 with hp1 | hn
    · rcases perm_free_inv m1 b lo hi m1' hfree b' ofs k p hp1 with
        ⟨hb, hlo, hhi⟩ | hp1'
      · subst b'
        right
        exact perm_free_2 m1 b lo hi m1' hfree ofs Max Nonempty ⟨hlo, hhi⟩
      · exact Or.inl hp1'
    · right
      intro hp1'
      exact hn (perm_free_3 m1 b lo hi m1' hfree b' ofs Max Nonempty hp1')

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

namespace Mem

theorem valid_block_inject_1 : valid_block_inject_1Statement := by
  intro f m1 m2 b1 b2 delta hmap hinj
  by_cases hvalid : valid_block m1 b1
  · exact hvalid
  · exfalso
    have hnone := hinj.mi_freeblocks b1 hvalid
    rw [hmap] at hnone
    cases hnone

theorem valid_block_inject_2 : valid_block_inject_2Statement := by
  intro f m1 m2 b1 b2 delta hmap hinj
  exact hinj.mi_mappedblocks b1 b2 delta hmap

theorem perm_inject : perm_injectStatement := by
  intro f m1 m2 b1 b2 delta ofs k p hmap hinj hperm
  exact hinj.mi_inj.mi_perm b1 b2 delta ofs k p hmap hperm

theorem range_perm_inject : range_perm_injectStatement := by
  intro f m1 m2 b1 b2 delta lo hi k p hmap hinj hrange
  exact range_perm_inj f m1 m2 b1 lo hi k p b2 delta hinj.mi_inj hrange hmap

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem valid_access_inject : valid_access_injectStatement := by
  intro f m1 m2 chunk b1 ofs b2 delta p hmap hinj hvalid
  exact valid_access_inj f m1 m2 b1 b2 delta chunk ofs p hinj.mi_inj hmap hvalid

theorem valid_pointer_inject : valid_pointer_injectStatement := by
  intro f m1 m2 b1 ofs b2 delta hmap hinj hvalid
  rw [valid_pointer_valid_access] at hvalid ⊢
  exact valid_access_inject f m1 m2 Mint8unsigned b1 ofs b2 delta
    Nonempty hmap hinj hvalid

theorem weak_valid_pointer_inject : weak_valid_pointer_injectStatement := by
  intro f m1 m2 b1 ofs b2 delta hmap hinj hvalid
  unfold weak_valid_pointer at hvalid ⊢
  rcases Bool.or_eq_true_iff.mp hvalid with hvalid | hvalid
  · apply Bool.or_eq_true_iff.mpr
    left
    exact valid_pointer_inject f m1 m2 b1 ofs b2 delta hmap hinj hvalid
  · apply Bool.or_eq_true_iff.mpr
    right
    have h := valid_pointer_inject f m1 m2 b1 (zSub ofs z1) b2 delta
      hmap hinj hvalid
    have haddr : zSub (zAdd ofs delta) z1 = zAdd (zSub ofs z1) delta := by
      apply intOfZ_injective
      change intOfZ (zOfInt (intOfZ (zAdd ofs delta) - intOfZ z1)) =
        intOfZ (zAdd (zSub ofs z1) delta)
      simp only [intOfZ_zOfInt, zAdd, zSub, ZArith.BinInt.Z.add,
        ZArith.BinInt.Z.sub]
      omega
    rw [← haddr] at h
    exact h

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open Lean Elab Tactic Meta

namespace Mem

private theorem memory_ptrofs_unsigned_repr (z : Z)
    (hz : zLe z0 z ∧ zLe z Ptrofs.max_unsigned) :
    Ptrofs.unsigned (Ptrofs.repr z) = z := by
  have hzi : z = zOfInt (intOfZ z) := (zOfInt_intOfZ z).symm
  rw [hzi]
  change (CompCert4Lean.Lib.Integers.WordCore.repr Ptrofs.wordsize
      (zOfInt (intOfZ z))).intval = zOfInt (intOfZ z)
  let w := CompCert4Lean.Lib.Integers.WordCore.repr Ptrofs.wordsize
      (zOfInt (intOfZ z))
  have hi : w.val = Int.toNat
      (intOfZ z % ((2 ^ Ptrofs.wordsize : Nat) : Int)) := by
    dsimp [w]
    run_tac
      let env ← getEnv
      let some (n, _) := env.constants.toList.find?
          (fun (n, _) => (toString n).endsWith "WordCore.val_repr")
        | throwError "WordCore.val_repr helper not found"
      let stx := Lean.mkIdent n
      let arg := Lean.mkIdent `z
      evalTactic
        (← `(tactic| exact $stx Ptrofs.wordsize
          (CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ $arg)))
  have hwi : w.intval = zOfNat w.val := by
    run_tac
      let env ← getEnv
      let some (n, _) := env.constants.toList.find?
          (fun (n, _) => (toString n).endsWith
            "WordCore.intval_eq_zOfNat_val")
        | throwError "WordCore.intval_eq_zOfNat_val helper not found"
      let stx := Lean.mkIdent n
      let arg := Lean.mkIdent `w
      evalTactic (← `(tactic| exact $stx $arg))
  change w.intval = _
  rw [hwi, hi]
  have hznonneg : 0 ≤ intOfZ z := hz.1
  have hzmax := hz.2
  have hm : intOfZ Ptrofs.max_unsigned =
      (2 ^ Ptrofs.wordsize : Int) - 1 := by rfl
  have hzlt : intOfZ z < ((2 ^ Ptrofs.wordsize : Nat) : Int) := by
    change intOfZ z ≤ intOfZ Ptrofs.max_unsigned at hzmax
    rw [hm] at hzmax
    have hpcast : ((2 ^ Ptrofs.wordsize : Nat) : Int) =
        (2 : Int) ^ Ptrofs.wordsize := by
      exact (Int.natCast_pow 2 Ptrofs.wordsize).symm
    rw [hpcast]
    omega
  rw [Int.emod_eq_of_lt hznonneg hzlt]
  change zOfInt (↑(Int.toNat (intOfZ z)) : Int) = _
  rw [Int.toNat_of_nonneg hznonneg]

theorem address_inject_gen : address_inject_genStatement := by
  intro f m1 m2 b1 ofs1 b2 delta p hinj hperm hmap
  have hpmax :
      perm m1 b1 (Ptrofs.unsigned ofs1) Max Nonempty ∨
        perm m1 b1 (zSub (Ptrofs.unsigned ofs1) z1) Max Nonempty := by
    rcases hperm with hp | hp
    · left
      exact perm_implies m1 b1 (Ptrofs.unsigned ofs1) Max p Nonempty
        (perm_cur_max m1 b1 (Ptrofs.unsigned ofs1) p hp) (perm_any_N p)
    · right
      exact perm_implies m1 b1 (zSub (Ptrofs.unsigned ofs1) z1) Max p Nonempty
        (perm_cur_max m1 b1 (zSub (Ptrofs.unsigned ofs1) z1) p hp) (perm_any_N p)
  obtain ⟨hdelta, hsum⟩ := hinj.mi_representable b1 b2 delta ofs1 hmap hpmax
  have hofs0 : 0 ≤ intOfZ (Ptrofs.unsigned ofs1) := by
    have h := ofs1.intrange.1
    change (-1 : Int) < intOfZ (Ptrofs.unsigned ofs1) at h
    omega
  have hdeltaMax : zLe delta Ptrofs.max_unsigned := by
    change intOfZ delta ≤ intOfZ Ptrofs.max_unsigned
    have h := hsum.2
    change intOfZ (zAdd (Ptrofs.unsigned ofs1) delta) ≤
      intOfZ Ptrofs.max_unsigned at h
    simp only [zAdd, ZArith.BinInt.Z.add, intOfZ_zOfInt] at h
    omega
  have hdelta_repr : Ptrofs.unsigned (Ptrofs.repr delta) = delta :=
    memory_ptrofs_unsigned_repr delta ⟨hdelta, hdeltaMax⟩
  change Ptrofs.unsigned (Ptrofs.repr
    (zAdd (Ptrofs.unsigned ofs1)
      (Ptrofs.unsigned (Ptrofs.repr delta)))) = _
  rw [hdelta_repr]
  exact memory_ptrofs_unsigned_repr _ hsum

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem address_inject : address_injectStatement := by
  intro f m1 m2 b1 ofs1 b2 delta p hinj hperm hmap
  exact address_inject_gen f m1 m2 b1 ofs1 b2 delta p hinj (Or.inl hperm) hmap

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem address_inject' : address_inject'Statement := by
  intro f m1 m2 chunk b1 ofs1 b2 delta hinj hvalid hmap
  apply address_inject f m1 m2 b1 ofs1 b2 delta Memtype.Nonempty hinj ?_ hmap
  apply hvalid.1
  constructor
  · change intOfZ (Ptrofs.unsigned ofs1) ≤ intOfZ (Ptrofs.unsigned ofs1)
    omega
  · change intOfZ (Ptrofs.unsigned ofs1) <
      intOfZ (zAdd (Ptrofs.unsigned ofs1) (size_chunk chunk))
    have hzadd : intOfZ (zAdd (Ptrofs.unsigned ofs1) (size_chunk chunk)) =
        intOfZ (Ptrofs.unsigned ofs1) + intOfZ (size_chunk chunk) := by
      change intOfZ (zOfInt (intOfZ (Ptrofs.unsigned ofs1) +
        intOfZ (size_chunk chunk))) = _
      rw [intOfZ_zOfInt]
    rw [hzadd]
    have hsize := size_chunk_pos chunk
    change intOfZ (size_chunk chunk) > 0 at hsize
    omega

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem weak_valid_pointer_inject_no_overflow :
    weak_valid_pointer_inject_no_overflowStatement := by
  intro f m1 m2 b ofs b' delta hinj hvalid hmap
  rw [weak_valid_pointer_spec] at hvalid
  have hpmax :
      perm m1 b (Ptrofs.unsigned ofs) Max Memtype.Nonempty ∨
        perm m1 b (zSub (Ptrofs.unsigned ofs) z1) Max Memtype.Nonempty := by
    rcases hvalid with hp | hp
    · exact Or.inl (perm_cur_max m1 b (Ptrofs.unsigned ofs) Memtype.Nonempty
        ((valid_pointer_nonempty_perm m1 b (Ptrofs.unsigned ofs)).mp hp))
    · exact Or.inr (perm_cur_max m1 b (zSub (Ptrofs.unsigned ofs) z1)
        Memtype.Nonempty
        ((valid_pointer_nonempty_perm m1 b (zSub (Ptrofs.unsigned ofs) z1)).mp hp))
  obtain ⟨hdelta, hsum⟩ := hinj.mi_representable b b' delta ofs hmap hpmax
  have hofs0 : 0 ≤ intOfZ (Ptrofs.unsigned ofs) := by
    have h := ofs.intrange.1
    change (-1 : Int) < intOfZ (Ptrofs.unsigned ofs) at h
    omega
  have hdeltaMax : zLe delta Ptrofs.max_unsigned := by
    change intOfZ delta ≤ intOfZ Ptrofs.max_unsigned
    have h := hsum.2
    change intOfZ (zAdd (Ptrofs.unsigned ofs) delta) ≤
      intOfZ Ptrofs.max_unsigned at h
    simp only [zAdd, ZArith.BinInt.Z.add, intOfZ_zOfInt] at h
    omega
  have hdelta_repr : Ptrofs.unsigned (Ptrofs.repr delta) = delta :=
    memory_ptrofs_unsigned_repr delta ⟨hdelta, hdeltaMax⟩
  rw [hdelta_repr]
  exact ⟨hsum.1, hsum.2⟩

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem valid_pointer_inject_val : valid_pointer_inject_valStatement := by
  intro f m1 m2 b ofs b' ofs' hinj hvalid hv
  cases hv with
  | inject_ptr =>
      rename_i delta hmap hofs
      have hvalid_access :=
        (valid_pointer_valid_access m1 b (Ptrofs.unsigned ofs)).mp hvalid
      have haddr := address_inject' f m1 m2 Mint8unsigned b ofs b' delta hinj
        hvalid_access hmap
      have hp := valid_pointer_inject f m1 m2 b (Ptrofs.unsigned ofs) b' delta
        hmap hinj hvalid
      rw [hofs, haddr]
      exact hp

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem weak_valid_pointer_inject_val : weak_valid_pointer_inject_valStatement := by
  intro f m1 m2 b ofs b' ofs' hinj hvalid hv
  cases hv with
  | inject_ptr =>
      rename_i delta hmap hofs
      have hweak := weak_valid_pointer_inject f m1 m2 b
        (Ptrofs.unsigned ofs) b' delta hmap hinj hvalid
      rw [weak_valid_pointer_spec] at hvalid
      have hpmax :
          perm m1 b (Ptrofs.unsigned ofs) Max Memtype.Nonempty ∨
            perm m1 b (zSub (Ptrofs.unsigned ofs) z1) Max Memtype.Nonempty := by
        rcases hvalid with hp | hp
        · exact Or.inl (perm_cur_max m1 b (Ptrofs.unsigned ofs) Memtype.Nonempty
            ((valid_pointer_nonempty_perm m1 b (Ptrofs.unsigned ofs)).mp hp))
        · exact Or.inr (perm_cur_max m1 b (zSub (Ptrofs.unsigned ofs) z1)
            Memtype.Nonempty
            ((valid_pointer_nonempty_perm m1 b (zSub (Ptrofs.unsigned ofs) z1)).mp hp))
      obtain ⟨hdelta, hsum⟩ :=
        hinj.mi_representable b b' delta ofs hmap hpmax
      have hofs0 : 0 ≤ intOfZ (Ptrofs.unsigned ofs) := by
        have h := ofs.intrange.1
        change (-1 : Int) < intOfZ (Ptrofs.unsigned ofs) at h
        omega
      have hdeltaMax : zLe delta Ptrofs.max_unsigned := by
        change intOfZ delta ≤ intOfZ Ptrofs.max_unsigned
        have h := hsum.2
        change intOfZ (zAdd (Ptrofs.unsigned ofs) delta) ≤
          intOfZ Ptrofs.max_unsigned at h
        simp only [zAdd, ZArith.BinInt.Z.add, intOfZ_zOfInt] at h
        omega
      have hdelta_repr : Ptrofs.unsigned (Ptrofs.repr delta) = delta :=
        memory_ptrofs_unsigned_repr delta ⟨hdelta, hdeltaMax⟩
      have haddrepr : Ptrofs.add ofs (Ptrofs.repr delta) =
          Ptrofs.repr (zAdd (Ptrofs.unsigned ofs)
            (Ptrofs.unsigned (Ptrofs.repr delta))) := by
        rfl
      have hadd : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) =
          zAdd (Ptrofs.unsigned ofs) delta := by
        rw [haddrepr, hdelta_repr]
        exact memory_ptrofs_unsigned_repr _ hsum
      rw [hofs, hadd]
      exact hweak

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem different_pointers_inject : different_pointers_injectStatement := by
  intro f m m' b1 ofs1 b2 ofs2 b1' delta1 b2' delta2 hinj hneq hv1 hv2 hmap1 hmap2
  have hacc1 := (valid_pointer_valid_access m b1 (Ptrofs.unsigned ofs1)).mp hv1
  have hacc2 := (valid_pointer_valid_access m b2 (Ptrofs.unsigned ofs2)).mp hv2
  have hofs1 : zLt (Ptrofs.unsigned ofs1)
      (zAdd (Ptrofs.unsigned ofs1) (size_chunk Mint8unsigned)) := by
    change intOfZ (Ptrofs.unsigned ofs1) <
      intOfZ (zAdd (Ptrofs.unsigned ofs1) (size_chunk Mint8unsigned))
    have hzadd : intOfZ (zAdd (Ptrofs.unsigned ofs1) (size_chunk Mint8unsigned)) =
        intOfZ (Ptrofs.unsigned ofs1) + intOfZ (size_chunk Mint8unsigned) := by
      change intOfZ (zOfInt (intOfZ (Ptrofs.unsigned ofs1) +
        intOfZ (size_chunk Mint8unsigned))) = _
      rw [intOfZ_zOfInt]
    rw [hzadd]
    have hsize := size_chunk_pos Mint8unsigned
    change intOfZ (size_chunk Mint8unsigned) > 0 at hsize
    omega
  have hofs2 : zLt (Ptrofs.unsigned ofs2)
      (zAdd (Ptrofs.unsigned ofs2) (size_chunk Mint8unsigned)) := by
    change intOfZ (Ptrofs.unsigned ofs2) <
      intOfZ (zAdd (Ptrofs.unsigned ofs2) (size_chunk Mint8unsigned))
    have hzadd : intOfZ (zAdd (Ptrofs.unsigned ofs2) (size_chunk Mint8unsigned)) =
        intOfZ (Ptrofs.unsigned ofs2) + intOfZ (size_chunk Mint8unsigned) := by
      change intOfZ (zOfInt (intOfZ (Ptrofs.unsigned ofs2) +
        intOfZ (size_chunk Mint8unsigned))) = _
      rw [intOfZ_zOfInt]
    rw [hzadd]
    have hsize := size_chunk_pos Mint8unsigned
    change intOfZ (size_chunk Mint8unsigned) > 0 at hsize
    omega
  have hle1 : zLe (Ptrofs.unsigned ofs1) (Ptrofs.unsigned ofs1) := by
    change intOfZ (Ptrofs.unsigned ofs1) ≤ intOfZ (Ptrofs.unsigned ofs1)
    omega
  have hle2 : zLe (Ptrofs.unsigned ofs2) (Ptrofs.unsigned ofs2) := by
    change intOfZ (Ptrofs.unsigned ofs2) ≤ intOfZ (Ptrofs.unsigned ofs2)
    omega
  have hp1cur : perm m b1 (Ptrofs.unsigned ofs1) Cur Memtype.Nonempty :=
    hacc1.1 _ ⟨hle1, hofs1⟩
  have hp2cur : perm m b2 (Ptrofs.unsigned ofs2) Cur Memtype.Nonempty :=
    hacc2.1 _ ⟨hle2, hofs2⟩
  have hp1 : perm m b1 (Ptrofs.unsigned ofs1) Max Memtype.Nonempty :=
    perm_cur_max m b1 (Ptrofs.unsigned ofs1) Memtype.Nonempty hp1cur
  have hp2 : perm m b2 (Ptrofs.unsigned ofs2) Max Memtype.Nonempty :=
    perm_cur_max m b2 (Ptrofs.unsigned ofs2) Memtype.Nonempty hp2cur
  have haddr1 := address_inject' f m m' Mint8unsigned b1 ofs1 b1' delta1
    hinj hacc1 hmap1
  have haddr2 := address_inject' f m m' Mint8unsigned b2 ofs2 b2' delta2
    hinj hacc2 hmap2
  have hno := hinj.mi_no_overlap b1 b1' delta1 b2 b2' delta2
    (Ptrofs.unsigned ofs1) (Ptrofs.unsigned ofs2) hneq hmap1 hmap2 hp1 hp2
  rw [haddr1, haddr2]
  exact hno

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem disjoint_or_equal_inject : disjoint_or_equal_injectStatement := by
  intro f m m' b1 b1' d1 b2 b2' d2 o1 o2 sz hinj hm1 hm2 hr1 hr2 hpos hno
  by_cases hb : b1 = b2
  · subst b2
    have heq := Option.some.inj (hm1.symm.trans hm2)
    cases heq
    rcases hno with hne | heq | hle | hle
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inl (congrArg (fun o => zAdd o d1) heq))
    · right; right; left
      change intOfZ (zAdd o1 sz) ≤ intOfZ o2 at hle
      change intOfZ (zAdd (zAdd o1 d1) sz) ≤ intOfZ (zAdd o2 d1)
      simp only [zAdd, ZArith.BinInt.Z.add, intOfZ_zOfInt] at hle ⊢
      omega
    · right; right; right
      change intOfZ (zAdd o2 sz) ≤ intOfZ o1 at hle
      change intOfZ (zAdd (zAdd o2 d1) sz) ≤ intOfZ (zAdd o1 d1)
      simp only [zAdd, ZArith.BinInt.Z.add, intOfZ_zOfInt] at hle ⊢
      omega
  · by_cases ht : b1' = b2'
    · subst b2'
      right; right
      by_cases hleft : zLe (zAdd (zAdd o1 d1) sz) (zAdd o2 d2)
      · exact Or.inl hleft
      by_cases hright : zLe (zAdd (zAdd o2 d2) sz) (zAdd o1 d1)
      · exact Or.inr hright
      exfalso
      let x := zOfInt (max (intOfZ o1 + intOfZ d1) (intOfZ o2 + intOfZ d2))
      have hxp : ∀ o d,
          (o = o1 ∧ d = d1) ∨ (o = o2 ∧ d = d2) →
          zLe o (zSub x d) ∧ zLt (zSub x d) (zAdd o sz) := by
        intro o d heq
        change ¬ (intOfZ (zAdd (zAdd o1 d1) sz) ≤ intOfZ (zAdd o2 d2)) at hleft
        change ¬ (intOfZ (zAdd (zAdd o2 d2) sz) ≤ intOfZ (zAdd o1 d1)) at hright
        change 0 < intOfZ sz at hpos
        change intOfZ o ≤ intOfZ (zSub x d) ∧
          intOfZ (zSub x d) < intOfZ (zAdd o sz)
        simp only [x, zSub, zAdd, ZArith.BinInt.Z.sub, ZArith.BinInt.Z.add,
          intOfZ_zOfInt] at hleft hright ⊢
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hneq := hinj.mi_no_overlap b1 b1' d1 b2 b1' d2
        (zSub x d1) (zSub x d2) hb hm1 hm2
        (hr1 _ (hxp o1 d1 (Or.inl ⟨rfl, rfl⟩)))
        (hr2 _ (hxp o2 d2 (Or.inr ⟨rfl, rfl⟩)))
      rcases hneq with hneq | hneq
      · exact hneq rfl
      · apply hneq
        apply intOfZ_injective
        simp only [zSub, zAdd, ZArith.BinInt.Z.sub, ZArith.BinInt.Z.add, intOfZ_zOfInt]
        omega
    · exact Or.inl ht

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem aligned_area_inject : aligned_area_injectStatement := by
  intro f m m' b ofs al sz b' delta hinj hal hpos hdiv hrange hof hmap
  have hbound : zLe al sz := by
    obtain ⟨k, hk⟩ := hdiv
    have hk' := congrArg intOfZ hk
    change 0 < intOfZ sz at hpos
    change intOfZ al ≤ intOfZ sz
    simp only [ZArith.BinInt.Z.mul, intOfZ_zOfInt] at hk'
    rcases hal with rfl | rfl | rfl | rfl
    · change intOfZ sz = 1 * intOfZ k at hk'
      change 1 ≤ intOfZ sz
      omega
    · change intOfZ sz = 2 * intOfZ k at hk'
      change 2 ≤ intOfZ sz
      omega
    · change intOfZ sz = 4 * intOfZ k at hk'
      change 4 ≤ intOfZ sz
      omega
    · change intOfZ sz = 8 * intOfZ k at hk'
      change 8 ≤ intOfZ sz
      omega
  have hchunk : ∃ chunk, al = align_chunk chunk ∧ al = size_chunk chunk := by
    rcases hal with rfl | rfl | rfl | rfl
    · exact ⟨Mint8unsigned, rfl, rfl⟩
    · exact ⟨Mint16unsigned, rfl, rfl⟩
    · exact ⟨Mint32, rfl, rfl⟩
    · exact ⟨Mint64, rfl, rfl⟩
  obtain ⟨chunk, halign, hsize⟩ := hchunk
  have hd : zDivide al delta := by
    rw [halign]
    apply hinj.mi_inj.mi_align b b' delta chunk ofs Nonempty hmap
    intro i hi
    apply Mem.perm_cur_max m b i Nonempty
    apply hrange i
    rw [← hsize] at hi
    change intOfZ ofs ≤ intOfZ i ∧ intOfZ i < intOfZ (zAdd ofs al) at hi
    change intOfZ al ≤ intOfZ sz at hbound
    change intOfZ ofs ≤ intOfZ i ∧ intOfZ i < intOfZ (zAdd ofs sz)
    simp only [zAdd, ZArith.BinInt.Z.add, intOfZ_zOfInt] at hi ⊢
    omega
  exact ZArith.BinInt.Z.divide_add_r al ofs delta hof hd

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem load_inject : load_injectStatement := by
  intro f m1 m2 chunk b1 ofs b2 delta v1 hinj hload hf
  exact load_inj f m1 m2 chunk b1 ofs b2 delta v1 hinj.mi_inj hload hf

theorem loadv_inject : loadv_injectStatement := by
  intro f m1 m2 chunk a1 a2 v1 hinj hload haddr
  cases a1 with
  | Vptr b1 ofs1 =>
      cases a2 with
      | Vptr b2 ofs2 =>
          unfold loadv at hload ⊢
          cases haddr with
          | inject_ptr _ _ _ _ delta hmap hofs =>
              have hvalid : valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Readable :=
                load_valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) v1 hload
              have hvalidN : valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Nonempty :=
                valid_access_implies m1 chunk b1 (Ptrofs.unsigned ofs1) Readable Nonempty
                  hvalid (perm_any_N Readable)
              have hadd : Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
                  zAdd (Ptrofs.unsigned ofs1) delta :=
                address_inject' f m1 m2 chunk b1 ofs1 b2 delta hinj hvalidN hmap
              rcases load_inj f m1 m2 chunk b1 (Ptrofs.unsigned ofs1) b2 delta v1
                  hinj.mi_inj hload hmap with ⟨v2, hload2, hv2⟩
              refine ⟨v2, ?_, hv2⟩
              simpa only [loadv, hofs, hadd] using hload2
      | Vundef => cases haddr
      | Vint i => cases haddr
      | Vlong i => cases haddr
      | Vfloat x => cases haddr
      | Vsingle x => cases haddr
  | Vundef => cases haddr; simp [loadv] at hload
  | Vint i => cases haddr; simp [loadv] at hload
  | Vlong i => cases haddr; simp [loadv] at hload
  | Vfloat x => cases haddr; simp [loadv] at hload
  | Vsingle x => cases haddr; simp [loadv] at hload

theorem loadbytes_inject : loadbytes_injectStatement := by
  intro f m1 m2 b1 ofs len b2 delta bytes1 hinj hload hf
  exact loadbytes_inj f m1 m2 len b1 ofs b2 delta bytes1 hinj.mi_inj hload hf

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem store_mapped_inject_transport
    (f : meminj) (chunk : memory_chunk)
    (m1 m2 n1 n2 : mem) (b1 b2 : block) (ofs1 ofs2 : Z) (v1 v2 : val)
    (hinj : inject f m1 m2)
    (hstore1 : store chunk m1 b1 ofs1 v1 = some n1)
    (hstore2 : store chunk m2 b2 ofs2 v2 = some n2)
    (hmem : mem_inj f n1 n2) : inject f n1 n2 := by
  have hp1 := perm_store_1 chunk m1 b1 ofs1 v1 n1 hstore1
  have hp2 := perm_store_2 chunk m1 b1 ofs1 v1 n1 hstore1
  have hq2 := perm_store_2 chunk m2 b2 ofs2 v2 n2 hstore2
  constructor
  · exact hmem
  · intro b hb
    apply hinj.mi_freeblocks b
    intro hv
    exact hb (store_valid_block_1 chunk m1 b1 ofs1 v1 n1 hstore1 b hv)
  · intro b b' delta hmap
    exact store_valid_block_1 chunk m2 b2 ofs2 v2 n2 hstore2 b'
      (hinj.mi_mappedblocks b b' delta hmap)
  · intro b b' delta c c' delta' ofs ofs' hne hmap hmap' hp hq
    exact hinj.mi_no_overlap b b' delta c c' delta' ofs ofs' hne hmap hmap'
      (hp2 b ofs Max Nonempty hp) (hp2 c ofs' Max Nonempty hq)
  · intro b b' delta ofs hmap hp
    apply hinj.mi_representable b b' delta ofs hmap
    exact hp.elim (fun h => Or.inl (hp2 _ _ _ _ h))
      (fun h => Or.inr (hp2 _ _ _ _ h))
  · intro b ofs b' delta k p hmap hp
    obtain hp' | hn := hinj.mi_perm_inv b ofs b' delta k p hmap (hq2 _ _ _ _ hp)
    · exact Or.inl (hp1 _ _ _ _ hp')
    · exact Or.inr (fun h => hn (hp2 _ _ _ _ h))

theorem store_mapped_inject : store_mapped_injectStatement := by
  intro f chunk m1 b1 ofs v1 n1 m2 b2 delta v2 hinj hstore hf hv
  rcases store_mapped_inj f chunk m1 b1 ofs v1 n1 m2 b2 delta v2
      hinj.mi_inj hstore hinj.mi_no_overlap hf hv with ⟨n2, hstore2, hmem⟩
  refine ⟨n2, hstore2, ?_⟩
  exact store_mapped_inject_transport f chunk m1 m2 n1 n2 b1 b2 ofs
    (zAdd ofs delta) v1 v2 hinj hstore hstore2 hmem

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem store_unmapped_inject : store_unmapped_injectStatement := by
  intro f chunk m1 b1 ofs v1 n1 m2 hinj hstore hf
  have hp1 := perm_store_1 chunk m1 b1 ofs v1 n1 hstore
  have hp2 := perm_store_2 chunk m1 b1 ofs v1 n1 hstore
  constructor
  · exact store_unmapped_inj f chunk m1 b1 ofs v1 n1 m2 hinj.mi_inj hstore hf
  · intro b hb
    apply hinj.mi_freeblocks b
    intro hv
    exact hb (store_valid_block_1 chunk m1 b1 ofs v1 n1 hstore b hv)
  · intro b b' delta hmap
    exact hinj.mi_mappedblocks b b' delta hmap
  · intro b b' delta c c' delta' ofs' ofs'' hne hmap hmap' hp hq
    exact hinj.mi_no_overlap b b' delta c c' delta' ofs' ofs'' hne hmap hmap'
      (hp2 b ofs' Max Nonempty hp) (hp2 c ofs'' Max Nonempty hq)
  · intro b b' delta ofs' hmap hp
    apply hinj.mi_representable b b' delta ofs' hmap
    exact hp.elim (fun h => Or.inl (hp2 _ _ _ _ h))
      (fun h => Or.inr (hp2 _ _ _ _ h))
  · intro b ofs' b' delta k p hmap hp
    obtain hp' | hn := hinj.mi_perm_inv b ofs' b' delta k p hmap hp
    · exact Or.inl (hp1 _ _ _ _ hp')
    · exact Or.inr (fun h => hn (hp2 _ _ _ _ h))

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem storebytes_empty_inject : storebytes_empty_injectStatement := by
  intro f m1 b1 ofs1 m1' m2 b2 ofs2 m2' hinj hstore1 hstore2
  have hp1 := perm_storebytes_1 m1 b1 ofs1 [] m1' hstore1
  have hp2 := perm_storebytes_2 m1 b1 ofs1 [] m1' hstore1
  have hq2 := perm_storebytes_2 m2 b2 ofs2 [] m2' hstore2
  constructor
  · exact storebytes_empty_inj f m1 b1 ofs1 m1' m2 b2 ofs2 m2'
      hinj.mi_inj hstore1 hstore2
  · intro b hb
    apply hinj.mi_freeblocks b
    intro hv
    exact hb (storebytes_valid_block_1 m1 b1 ofs1 [] m1' hstore1 b hv)
  · intro b b' delta hmap
    exact storebytes_valid_block_1 m2 b2 ofs2 [] m2' hstore2 b'
      (hinj.mi_mappedblocks b b' delta hmap)
  · intro b b' delta c c' delta' ofs ofs' hne hmap hmap' hp hq
    exact hinj.mi_no_overlap b b' delta c c' delta' ofs ofs' hne hmap hmap'
      (hp2 b ofs Max Nonempty hp) (hp2 c ofs' Max Nonempty hq)
  · intro b b' delta ofs hmap hp
    apply hinj.mi_representable b b' delta ofs hmap
    exact hp.elim (fun h => Or.inl (hp2 _ _ _ _ h))
      (fun h => Or.inr (hp2 _ _ _ _ h))
  · intro b ofs b' delta k p hmap hp
    obtain hp' | hn := hinj.mi_perm_inv b ofs b' delta k p hmap (hq2 _ _ _ _ hp)
    · exact Or.inl (hp1 _ _ _ _ hp')
    · exact Or.inr (fun h => hn (hp2 _ _ _ _ h))

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

theorem storev_mapped_inject : storev_mapped_injectStatement := by
  intro f chunk m1 a1 v1 n1 m2 a2 v2 hinj hstore haddr hv
  cases a1 with
  | Vptr b1 ofs1 =>
      cases a2 with
      | Vptr b2 ofs2 =>
          unfold storev at hstore ⊢
          cases haddr with
          | inject_ptr _ _ _ _ delta hmap hofs =>
              have hvalid : valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Writable :=
                store_valid_access_3 chunk m1 b1 (Ptrofs.unsigned ofs1) v1 n1 hstore
              have hvalidN : valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Nonempty :=
                valid_access_implies m1 chunk b1 (Ptrofs.unsigned ofs1) Writable Nonempty
                  hvalid (perm_any_N Writable)
              have hadd : Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) =
                  zAdd (Ptrofs.unsigned ofs1) delta :=
                address_inject' f m1 m2 chunk b1 ofs1 b2 delta hinj hvalidN hmap
              rcases store_mapped_inject f chunk m1 b1 (Ptrofs.unsigned ofs1) v1 n1
                  m2 b2 delta v2 hinj hstore hmap hv with ⟨n2, hstore2, hinj2⟩
              refine ⟨n2, ?_, hinj2⟩
              simpa only [hofs, hadd] using hstore2
      | Vundef => cases haddr
      | Vint i => cases haddr
      | Vlong i => cases haddr
      | Vfloat x => cases haddr
      | Vsingle x => cases haddr
  | Vundef => cases haddr <;> simp [storev] at hstore
  | Vint i => cases haddr <;> simp [storev] at hstore
  | Vlong i => cases haddr <;> simp [storev] at hstore
  | Vfloat x => cases haddr <;> simp [storev] at hstore
  | Vsingle x => cases haddr <;> simp [storev] at hstore

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem storebytes_mapped_inject_transport
    (f : meminj) (m1 m2 n1 n2 : mem)
    (b1 b2 : block) (ofs1 ofs2 : Z) (bytes1 bytes2 : List memval)
    (hinj : inject f m1 m2)
    (hstore1 : storebytes m1 b1 ofs1 bytes1 = some n1)
    (hstore2 : storebytes m2 b2 ofs2 bytes2 = some n2)
    (hmem : mem_inj f n1 n2) : inject f n1 n2 := by
  have hp1 := perm_storebytes_1 m1 b1 ofs1 bytes1 n1 hstore1
  have hp2 := perm_storebytes_2 m1 b1 ofs1 bytes1 n1 hstore1
  have hq2 := perm_storebytes_2 m2 b2 ofs2 bytes2 n2 hstore2
  constructor
  · exact hmem
  · intro b hb
    apply hinj.mi_freeblocks b
    intro hv
    exact hb (storebytes_valid_block_1 m1 b1 ofs1 bytes1 n1 hstore1 b hv)
  · intro b b' delta hmap
    exact storebytes_valid_block_1 m2 b2 ofs2 bytes2 n2 hstore2 b'
      (hinj.mi_mappedblocks b b' delta hmap)
  · intro b b' delta c c' delta' ofs ofs' hne hmap hmap' hp hq
    exact hinj.mi_no_overlap b b' delta c c' delta' ofs ofs' hne hmap hmap'
      (hp2 b ofs Max Nonempty hp) (hp2 c ofs' Max Nonempty hq)
  · intro b b' delta ofs hmap hp
    apply hinj.mi_representable b b' delta ofs hmap
    exact hp.elim (fun h => Or.inl (hp2 _ _ _ _ h))
      (fun h => Or.inr (hp2 _ _ _ _ h))
  · intro b ofs b' delta k p hmap hp
    obtain hp' | hn := hinj.mi_perm_inv b ofs b' delta k p hmap (hq2 _ _ _ _ hp)
    · exact Or.inl (hp1 _ _ _ _ hp')
    · exact Or.inr (fun h => hn (hp2 _ _ _ _ h))

theorem storebytes_mapped_inject : storebytes_mapped_injectStatement := by
  intro f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2 hinj hstore hf hlist
  rcases storebytes_mapped_inj f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2
      hinj.mi_inj hstore hinj.mi_no_overlap hf hlist with ⟨n2, hstore2, hmem⟩
  refine ⟨n2, hstore2, ?_⟩
  exact storebytes_mapped_inject_transport f m1 m2 n1 n2 b1 b2 ofs
    (zAdd ofs delta) bytes1 bytes2 hinj hstore hstore2 hmem

end Mem

end CompCert4Lean.Common.Memory


namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

namespace Mem

private theorem scc085_pmap_get_set_same {A : Type} (i : positive) (x : A)
    (m : PMap.t A) : PMap.get i (PMap.set i x m) = x := by
  change (match PTree.get i (PTree.set i x m.2) with
    | some y => y | none => m.1) = x
  rw [PTree.gsspec_proof]
  cases hpeq : peq i i with
  | left h => simp [hpeq]
  | right h => exact False.elim (h rfl)

private theorem scc085_pmap_get_set_other {A : Type} (i j : positive) (x : A)
    (m : PMap.t A) (h : i ≠ j) : PMap.get i (PMap.set j x m) = PMap.get i m := by
  change (match PTree.get i (PTree.set j x m.2) with
    | some y => y | none => m.1) =
    (match PTree.get i m.2 with | some y => y | none => m.1)
  rw [PTree.gsspec_proof]
  cases hpeq : peq i j with
  | left hij => exact False.elim (h hij)
  | right hne => simp [hpeq]

private theorem scc085_free_range_perm (m : mem) (b : positive) (lo hi : Z)
    (m' : mem) (hfree : Mem.free m b lo hi = some m') :
    Mem.range_perm m b lo hi Cur Freeable := by
  unfold Mem.free at hfree
  cases hr : Mem.range_perm_dec m b lo hi Cur Freeable with
  | left hp =>
      simp [hr] at hfree
      cases hfree
      exact hp
  | right hn =>
      simp [hr] at hfree
      cases hfree.1

private theorem scc085_perm_of_free (m m' : mem) (b : positive) (lo hi : Z)
    (hfree : Mem.free m b lo hi = some m') :
    ∀ b' ofs (k : perm_kind) (p : permission),
      Mem.perm m' b' ofs k p → Mem.perm m b' ofs k p := by
  intro b' ofs k p hp
  unfold Mem.free at hfree
  split at hfree
  next hcond =>
    injection hfree with hm'
    subst m'
    unfold Mem.perm at hp ⊢
    by_cases hb : b' = b
    · subst b'
      change Mem.perm_order' ((PMap.get b (PMap.set b
        (fun (ofs : Z) (k : perm_kind) => _) m.mem_access)) ofs k) p at hp
      rw [scc085_pmap_get_set_same] at hp
      split at hp
      · change False at hp
        exact False.elim hp
      · exact hp
    · dsimp [Mem.unchecked_free] at hp
      change Mem.perm_order' ((PMap.get b' (PMap.set b
        (fun (ofs : Z) (k : perm_kind) => _) m.mem_access)) ofs k) p at hp
      rw [scc085_pmap_get_set_other _ _ _ _ hb] at hp
      exact hp
  next hcond => cases hfree

private theorem scc085_perm_free_1 (m m' : mem) (b : positive) (lo hi : Z)
    (hfree : Mem.free m b lo hi = some m') :
    ∀ b' ofs (k : perm_kind) (p : permission),
      (b' ≠ b ∨ zLt ofs lo ∨ zLe hi ofs) →
      Mem.perm m b' ofs k p → Mem.perm m' b' ofs k p := by
  intro b' ofs k p hout hp
  unfold Mem.free at hfree
  split at hfree
  next hcond =>
    injection hfree with hm'
    rw [← hm']
    unfold Mem.perm at hp ⊢
    dsimp [Mem.unchecked_free] at ⊢
    by_cases hb : b' = b
    · subst b'
      change Mem.perm_order' ((PMap.get b m.mem_access) ofs k) p at hp
      change Mem.perm_order'
        ((PMap.get b (PMap.set b
          (fun (ofs : Z) (k : perm_kind) => _) m.mem_access)) ofs k) p
      rw [scc085_pmap_get_set_same]
      split
      · rename_i hin
        exfalso
        rcases hout with hne | hlt | hge
        · exact hne rfl
        · change (ZArith.BinInt.Z.leb lo ofs && ZArith.BinInt.Z.ltb ofs hi) = true at hin
          have hin' := Bool.and_eq_true_iff.mp hin
          have hlo' : intOfZ lo ≤ intOfZ ofs := by
            simpa [ZArith.BinInt.Z.leb] using hin'.1
          change intOfZ ofs < intOfZ lo at hlt
          omega
        · change (ZArith.BinInt.Z.leb lo ofs && ZArith.BinInt.Z.ltb ofs hi) = true at hin
          have hin' := Bool.and_eq_true_iff.mp hin
          have hhi' : intOfZ ofs < intOfZ hi := by
            simpa [ZArith.BinInt.Z.ltb] using hin'.2
          change intOfZ hi ≤ intOfZ ofs at hge
          omega
      · exact hp
    · change Mem.perm_order' (PMap.get b' m.mem_access ofs k) p at hp
      change Mem.perm_order'
        ((PMap.get b' (PMap.set b
          (fun (ofs : Z) (k : perm_kind) => _) m.mem_access)) ofs k) p
      rw [scc085_pmap_get_set_other _ _ _ _ hb]
      exact hp
  next hcond => cases hfree

private theorem scc085_perm_free_2 (m m' : mem) (b : positive) (lo hi : Z)
    (hfree : Mem.free m b lo hi = some m') :
    ∀ ofs (k : perm_kind) (p : permission),
      zLe lo ofs → zLt ofs hi → ¬ Mem.perm m' b ofs k p := by
  intro ofs k p hlo hhi hp
  unfold Mem.free at hfree
  split at hfree
  next hcond =>
    injection hfree with hm'
    rw [← hm'] at hp
    unfold Mem.perm at hp
    dsimp [Mem.unchecked_free] at hp
    change Mem.perm_order'
      ((PMap.get b (PMap.set b
        (fun (ofs : Z) (k : perm_kind) => _) m.mem_access)) ofs k) p at hp
    rw [scc085_pmap_get_set_same] at hp
    split at hp
    · exact hp
    · rename_i hnot
      exfalso
      apply hnot
      change (ZArith.BinInt.Z.leb lo ofs && ZArith.BinInt.Z.ltb ofs hi) = true
      have hlo' : intOfZ lo ≤ intOfZ ofs := by exact hlo
      have hhi' : intOfZ ofs < intOfZ hi := by exact hhi
      simp [ZArith.BinInt.Z.leb, ZArith.BinInt.Z.ltb, hlo', hhi']
  next hcond => cases hfree

private theorem scc085_outside_interval (x lo hi : Z) :
    ¬ (zLe lo x ∧ zLt x hi) → zLt x lo ∨ zLe hi x := by
  intro h
  by_cases hlt : zLt x lo
  · exact Or.inl hlt
  by_cases hge : zLe hi x
  · exact Or.inr hge
  exfalso
  apply h
  constructor
  · change intOfZ lo ≤ intOfZ x
    change ¬ intOfZ x < intOfZ lo at hlt
    change ¬ intOfZ hi ≤ intOfZ x at hge
    omega
  · change intOfZ x < intOfZ hi
    change ¬ intOfZ hi ≤ intOfZ x at hge
    omega

private theorem scc085_nextblock_free (m : mem) (b : positive) (lo hi : Z)
    (m' : mem) (hfree : Mem.free m b lo hi = some m') :
    m'.nextblock = m.nextblock := by
  unfold Mem.free at hfree
  split at hfree
  next hcond =>
    injection hfree with hm'
    subst m'
    rfl
  next hcond => cases hfree

private theorem scc085_free_contents (m m' : mem) (b : positive) (lo hi : Z)
    (hfree : Mem.free m b lo hi = some m') :
    m'.mem_contents = m.mem_contents := by
  unfold Mem.free at hfree
  split at hfree
  next hcond =>
    injection hfree with hm'
    subst m'
    rfl
  next hcond => cases hfree
private theorem scc085_free_right_inject (f : meminj) (m tm tm' : mem)
    (b : positive) (lo hi : Z)
    (hinj : Mem.inject f m tm)
    (hfree : Mem.free tm b lo hi = some tm')
    (hside : ∀ b1 delta ofs (k : perm_kind) (p : permission),
      f b1 = some (b, delta) →
      Mem.perm m b1 ofs k p →
      zLe lo (zAdd ofs delta) ∧ zLt (zAdd ofs delta) hi → False) :
    Mem.inject f m tm' := by
  have hnext := scc085_nextblock_free tm b lo hi tm' hfree
  have hcont := scc085_free_contents tm tm' b lo hi hfree
  refine {
    mi_inj := ?_,
    mi_freeblocks := hinj.mi_freeblocks,
    mi_mappedblocks := ?_,
    mi_no_overlap := hinj.mi_no_overlap,
    mi_representable := hinj.mi_representable,
    mi_perm_inv := ?_ }
  · refine { mi_perm := ?_, mi_align := hinj.mi_inj.mi_align, mi_memval := ?_ }
    · intro b1 b2 delta ofs k p hmap hp
      apply scc085_perm_free_1 tm tm' b lo hi hfree b2
        (zAdd ofs delta) k p
      · by_cases hb : b2 = b
        · subst b2
          by_cases hinside : zLe lo (zAdd ofs delta) ∧ zLt (zAdd ofs delta) hi
          · exact False.elim (hside b1 delta ofs k p hmap hp hinside)
          · rcases scc085_outside_interval (zAdd ofs delta) lo hi hinside with hlt | hge
            · exact Or.inr (Or.inl hlt)
            · exact Or.inr (Or.inr hge)
        · exact Or.inl hb
      · exact hinj.mi_inj.mi_perm b1 b2 delta ofs k p hmap hp
    · intro b1 ofs b2 delta hmap hp
      have hmv := hinj.mi_inj.mi_memval b1 ofs b2 delta hmap hp
      simpa [hcont] using hmv
  · intro b1 b2 delta hmap
    have hv := hinj.mi_mappedblocks b1 b2 delta hmap
    change Plt b2 tm'.nextblock
    rw [hnext]
    exact hv
  · intro b1 ofs b2 delta k p hmap hp2
    exact hinj.mi_perm_inv b1 ofs b2 delta k p hmap
      (scc085_perm_of_free tm tm' b lo hi hfree b2 (zAdd ofs delta) k p hp2)
theorem free_right_inject : free_right_injectStatement := by
  intro f m1 m2 b lo hi m2' hinj hfree hside
  exact scc085_free_right_inject f m1 m2 m2' b lo hi hinj hfree hside

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem perm_free_list : perm_free_listStatement := by
  intro l
  induction l with
  | nil =>
      intro m m' b ofs k p hfree hp
      simp [free_list] at hfree
      cases hfree
      exact ⟨hp, by simp⟩
  | cons a l ih =>
      intro m m' b ofs k p hfree hp
      rcases a with ⟨b1, ⟨lo1, hi1⟩⟩
      simp only [free_list] at hfree
      cases hstep : free m b1 lo1 hi1 with
      | none => simp [hstep] at hfree
      | some m1 =>
          simp [hstep] at hfree
          have hi := ih m1 m' b ofs k p hfree hp
          refine ⟨perm_free_3 m b1 lo1 hi1 m1 hstep b ofs k p hi.1, ?_⟩
          intro lo hi' hmem hinside
          rcases List.mem_cons.mp hmem with heq | hrest
          · cases heq
            exact (perm_free_2 m _ _ _ m1 hstep ofs k p hinside hi.1)
          · exact hi.2 lo hi' hrest hinside

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

private theorem scc083_free_left_inject (f : meminj) (m1 m2 : mem)
    (b : positive) (lo hi : Z) (m1' : mem)
    (hinj : inject f m1 m2)
    (hfree : free m1 b lo hi = some m1') :
    inject f m1' m2 := by
  have hnext := nextblock_free m1 b lo hi m1' hfree
  refine {
    mi_inj := free_left_inj f m1 m2 b lo hi m1' hinj.mi_inj hfree,
    mi_freeblocks := ?_,
    mi_mappedblocks := hinj.mi_mappedblocks,
    mi_no_overlap := ?_,
    mi_representable := ?_,
    mi_perm_inv := ?_ }
  · intro b' hvalid
    apply hinj.mi_freeblocks b'
    intro hvalid0
    apply hvalid
    change Plt b' m1'.nextblock
    rw [hnext]
    exact hvalid0
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne hmap1 hmap2 hp1 hp2
    apply hinj.mi_no_overlap b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne hmap1 hmap2
    · exact perm_free_3 m1 b lo hi m1' hfree b1 ofs1 Max Nonempty hp1
    · exact perm_free_3 m1 b lo hi m1' hfree b2 ofs2 Max Nonempty hp2
  · intro b1 b2 delta ofs hmap hperm
    apply hinj.mi_representable b1 b2 delta ofs hmap
    rcases hperm with h | h
    · left
      exact perm_free_3 m1 b lo hi m1' hfree b1
        (CompCert4Lean.Lib.Integers.Ptrofs.unsigned ofs) Max Nonempty h
    · right
      exact perm_free_3 m1 b lo hi m1' hfree b1
        (zSub (CompCert4Lean.Lib.Integers.Ptrofs.unsigned ofs) z1) Max Nonempty h
  · intro b1 ofs b2 delta k p hmap hp2
    rcases hinj.mi_perm_inv b1 ofs b2 delta k p hmap hp2 with hp1 | hnone
    · by_cases hb : b1 = b
      · subst b1
        by_cases hinside : zLe lo ofs ∧ zLt ofs hi
        · right
          intro hp1'
          exact (perm_free_2 m1 b lo hi m1' hfree ofs Max Nonempty hinside) hp1'
        · left
          apply perm_free_1 m1 b lo hi m1' hfree b ofs k p
          · rcases scc085_outside_interval ofs lo hi hinside with hlt | hge
            · exact Or.inr (Or.inl hlt)
            · exact Or.inr (Or.inr hge)
          · exact hp1
      · left
        apply perm_free_1 m1 b lo hi m1' hfree b1 ofs k p
        · exact Or.inl hb
        · exact hp1
    · right
      intro hp1'
      exact hnone (perm_free_3 m1 b lo hi m1' hfree b1 ofs Max Nonempty hp1')

private theorem scc083_free_list_left_inject (f : meminj) (m2 : mem)
    (l : List (positive × (Z × Z))) (m1 m1' : mem)
    (hinj : inject f m1 m2)
    (hfree : free_list m1 l = some m1') :
    inject f m1' m2 := by
  induction l generalizing m1 with
  | nil =>
      simp [free_list] at hfree
      cases hfree
      exact hinj
  | cons a l ih =>
      rcases a with ⟨b1, ⟨lo1, hi1⟩⟩
      simp only [free_list] at hfree
      cases hstep : free m1 b1 lo1 hi1 with
      | none => simp [hstep] at hfree
      | some m11 =>
          simp [hstep] at hfree
          exact ih m11 (scc083_free_left_inject f m1 m2 b1 lo1 hi1 m11 hinj hstep) hfree

theorem free_inject : free_injectStatement := by
  intro f m1 l m1' m2 b lo hi m2' hinj hlist hfree hside
  apply free_right_inject f m1' m2 b lo hi m2'
  · exact scc083_free_list_left_inject f m2 l m1 m1' hinj hlist
  · exact hfree
  · intro b1 delta ofs k p hmap hp hinside
    have hperm := perm_free_list l m1 m1' b1 ofs k p hlist hp
    rcases hperm with ⟨hp1, houtside⟩
    rcases hside b1 delta ofs k p hmap hp1 hinside with
      ⟨lo1, hi1, hmem, hlo1, hhi1⟩
    exact houtside lo1 hi1 hmem ⟨hlo1, hhi1⟩

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem free_parallel_inject : free_parallel_injectStatement := by
  intro f m1 m2 b lo hi m1' b' delta hinj hfree hmap
  have hsrc : range_perm m1 b lo hi Cur Freeable :=
    free_range_perm m1 b lo hi m1' hfree
  have hdst : range_perm m2 b' (zAdd lo delta) (zAdd hi delta) Cur Freeable :=
    range_perm_inject f m1 m2 b b' delta lo hi Cur Freeable hmap hinj hsrc
  obtain ⟨m2', hfree2⟩ :=
    range_perm_free m2 b' (zAdd lo delta) (zAdd hi delta) hdst
  refine ⟨m2', hfree2, ?_⟩
  apply free_inject f m1 [(b, lo, hi)] m1' m2 b'
    (zAdd lo delta) (zAdd hi delta) m2'
  · exact hinj
  · simp only [free_list]
    rw [hfree]
  · exact hfree2
  · intro b1 delta1 ofs k p hmap1 hp hinside
    by_cases hb : b1 = b
    · subst b1
      have hpair : (b', delta) = (b', delta1) := Option.some.inj (hmap.symm.trans hmap1)
      cases hpair
      refine ⟨lo, hi, ?_, ?_⟩
      · exact List.mem_cons_self
      · rcases hinside with ⟨hlower, hupper⟩
        constructor
        · change intOfZ lo ≤ intOfZ ofs
          change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta) at hlower
          simp only [intOfZ_zadd_mem] at hlower
          omega
        · change intOfZ ofs < intOfZ hi
          change intOfZ (zAdd ofs delta) < intOfZ (zAdd hi delta) at hupper
          simp only [intOfZ_zadd_mem] at hupper
          omega
    · exfalso
      have hzadd (x y : Z) : intOfZ (zAdd x y) = intOfZ x + intOfZ y := by
        change intOfZ (zOfInt (intOfZ x + intOfZ y)) = _
        rw [intOfZ_zOfInt]
      have hzsub (x y : Z) : intOfZ (zSub x y) = intOfZ x - intOfZ y := by
        change intOfZ (zOfInt (intOfZ x - intOfZ y)) = _
        rw [intOfZ_zOfInt]
      let ofs0 := zSub (zAdd ofs delta1) delta
      have hsrcBounds : zLe lo ofs0 ∧ zLt ofs0 hi := by
        dsimp [ofs0]
        rcases hinside with ⟨hlower, hupper⟩
        change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs delta1) at hlower
        change intOfZ (zAdd ofs delta1) < intOfZ (zAdd hi delta) at hupper
        rw [hzadd lo delta, hzadd ofs delta1] at hlower
        rw [hzadd ofs delta1, hzadd hi delta] at hupper
        constructor
        · change intOfZ lo ≤ intOfZ (zSub (zAdd ofs delta1) delta)
          rw [hzsub, hzadd]
          omega
        · change intOfZ (zSub (zAdd ofs delta1) delta) < intOfZ hi
          rw [hzsub, hzadd]
          omega
      have hpq : perm m1 b1 ofs Max Memtype.Nonempty :=
        perm_implies m1 b1 ofs Max p Memtype.Nonempty
          (perm_max m1 b1 ofs k p hp) (perm_any_N p)
      have hpq' : perm m1 b ofs0 Max Memtype.Nonempty :=
        perm_implies m1 b ofs0 Max Freeable Memtype.Nonempty
          (perm_cur_max m1 b ofs0 Freeable (hsrc ofs0 hsrcBounds))
          (perm_any_N Freeable)
      have hcontra := hinj.mi_no_overlap b1 b' delta1 b b' delta ofs ofs0
        hb hmap1 hmap hpq hpq'
      rcases hcontra with hne | hne
      · exact (hne rfl).elim
      · apply hne
        dsimp [ofs0]
        apply intOfZ_injective
        rw [hzadd (zSub (zAdd ofs delta1) delta) delta,
          hzsub (zAdd ofs delta1) delta, hzadd ofs delta1]
        omega

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem flat_inj_no_overlap : flat_inj_no_overlapStatement := by
  intro thr m b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hneq hmap1 hmap2 hp1 hp2
  unfold flat_inj at hmap1 hmap2
  cases hplt1 : plt b1 thr with
  | right hn1 =>
      simp [hplt1] at hmap1
  | left hb1 =>
      simp [hplt1] at hmap1
      cases hplt2 : plt b2 thr with
      | right hn2 =>
          simp [hplt2] at hmap2
      | left hb2 =>
          simp [hplt2] at hmap2
          rcases hmap1 with ⟨rfl, rfl⟩
          rcases hmap2 with ⟨rfl, rfl⟩
          exact Or.inl hneq

end Mem

end CompCert4Lean.Common.Memory
namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Integers

namespace Mem

private theorem scc083_flat_inj_some
    (thr b b' : positive) (delta : Z)
    (hmap : flat_inj thr b = some (b', delta)) :
    b = b' ∧ (.Z0 : Z) = delta ∧ Plt b thr := by
  unfold flat_inj at hmap
  cases hplt : plt b thr with
  | left hb =>
      rw [hplt] at hmap
      have hpairs : (b, (.Z0 : Z)) = (b', delta) := Option.some.inj hmap
      exact ⟨congrArg Prod.fst hpairs, congrArg Prod.snd hpairs, hb⟩
  | right hn => simp [hplt] at hmap

private theorem scc083_zadd_zero (a : Z) :
    ZArith.BinInt.Z.add a (.Z0 : Z) = a := by
  exact ZArith.BinInt.Z.add_0_r a

private theorem scc083_ptrofs_unsigned_range (ofs : Ptrofs.int) :
    ZArith.BinInt.Z.le (.Z0 : Z) (Ptrofs.unsigned ofs) ∧
      ZArith.BinInt.Z.le (Ptrofs.unsigned ofs) Ptrofs.max_unsigned := by
  constructor
  · have h := ofs.intrange.1
    change (-1 : Int) < intOfZ ofs.intval at h
    change (0 : Int) ≤ intOfZ ofs.intval
    omega
  · have h := ofs.intrange.2
    change intOfZ ofs.intval < intOfZ Ptrofs.modulus at h
    change intOfZ ofs.intval ≤
      intOfZ (ZArith.BinInt.Z.sub Ptrofs.modulus (.Zpos .xH))
    simp only [ZArith.BinInt.Z.sub, intOfZ_zOfInt]
    change intOfZ ofs.intval ≤ intOfZ Ptrofs.modulus - 1
    omega

theorem neutral_inject : neutral_injectStatement := by
  intro m hneutral
  refine {
    mi_inj := hneutral
    mi_freeblocks := ?_
    mi_mappedblocks := ?_
    mi_no_overlap := ?_
    mi_representable := ?_
    mi_perm_inv := ?_ }
  · intro b hinvalid
    unfold flat_inj
    cases hplt : plt b m.nextblock with
    | left hb => exact False.elim (hinvalid hb)
    | right _ => rfl
  · intro b b' delta hmap
    rcases scc083_flat_inj_some m.nextblock b b' delta hmap with
      ⟨rfl, rfl, hb⟩
    exact hb
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne hmap1 hmap2 _ _
    rcases scc083_flat_inj_some m.nextblock b1 b1' delta1 hmap1 with
      ⟨rfl, rfl, _⟩
    rcases scc083_flat_inj_some m.nextblock b2 b2' delta2 hmap2 with
      ⟨rfl, rfl, _⟩
    exact Or.inl hne
  · intro b b' delta ofs hmap _
    rcases scc083_flat_inj_some m.nextblock b b' delta hmap with
      ⟨rfl, rfl, _⟩
    have hzero : ZArith.BinInt.Z.le (.Z0 : Z) .Z0 := by
      change (0 : Int) ≤ 0
      omega
    change ZArith.BinInt.Z.le (.Z0 : Z) .Z0 ∧
      ZArith.BinInt.Z.le (.Z0 : Z)
        (ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (.Z0 : Z)) ∧
      ZArith.BinInt.Z.le
        (ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (.Z0 : Z))
        Ptrofs.max_unsigned
    rw [scc083_zadd_zero]
    exact And.intro hzero (scc083_ptrofs_unsigned_range ofs)
  · intro b ofs b' delta k p hmap hperm
    rcases scc083_flat_inj_some m.nextblock b b' delta hmap with
      ⟨rfl, rfl, _⟩
    left
    change Mem.perm m b ofs k p
    change Mem.perm m b (ZArith.BinInt.Z.add ofs (.Z0 : Z)) k p at hperm
    rw [scc083_zadd_zero] at hperm
    exact hperm

end Mem

end CompCert4Lean.Common.Memory


namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

namespace Mem

private theorem scc083_store_compatible
    (chunk chunk' : memory_chunk) (m1 : mem) (b : block) (ofs : Z) (v : val) (m2 : mem)
    (hsize : size_chunk chunk' = size_chunk chunk)
    (htype : type_of_chunk chunk' = type_of_chunk chunk)
    (halign : zLe (align_chunk chunk') (align_chunk chunk))
    (hstore : store chunk m1 b ofs v = some m2) :
    store chunk' m1 b ofs v = some m2 := by
  cases chunk <;> cases chunk' <;>
    simp [type_of_chunk, size_chunk, align_chunk,
      ZArith.BinInt.Z.of_nat, intOfZ, zLe,
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.le] at hsize htype halign ⊢
  all_goals
    try (have hh := congrArg intOfZ hsize; simp only [intOfZ_zOfInt] at hh; omega)
  all_goals
    first
    | exact hstore
    | simpa only [store_bool_unsigned_8 m1 b ofs v, store_signed_unsigned_8 m1 b ofs v] using hstore
    | simpa only [store_signed_unsigned_16 m1 b ofs v] using hstore

theorem load_store_similar_2 : load_store_similar_2Statement := by
  intro chunk m1 b ofs v m2 hstore chunk' hsize halign htype
  have hstore' := scc083_store_compatible chunk chunk' m1 b ofs v m2 hsize htype halign hstore
  exact load_store_same chunk' m1 b ofs v m2 hstore'

end Mem

end CompCert4Lean.Common.Memory


namespace CompCert4Lean.Common.Memory.Mem

theorem alloc_right_inject : alloc_right_injectStatement := by
  intro f m1 m2 lo hi b2 m2' hinj halloc
  refine {
    mi_inj := alloc_right_inj f m1 m2 lo hi b2 m2' hinj.mi_inj halloc
    mi_freeblocks := hinj.mi_freeblocks
    mi_mappedblocks := ?_
    mi_no_overlap := hinj.mi_no_overlap
    mi_representable := hinj.mi_representable
    mi_perm_inv := ?_ }
  · intro b b' delta hmap
    exact valid_block_alloc m2 lo hi m2' b2 halloc b'
      (hinj.mi_mappedblocks b b' delta hmap)
  · intro b ofs b' delta k p hmap hperm
    have hne : b' ≠ b2 := by
      intro heq
      apply fresh_block_alloc m2 lo hi m2' b2 halloc
      rw [← heq]
      exact hinj.mi_mappedblocks b b' delta hmap
    exact hinj.mi_perm_inv b ofs b' delta k p hmap
      (perm_alloc_4 m2 lo hi m2' b2 halloc b' _ k p hperm hne)

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

namespace Mem

theorem alloc_left_unmapped_inject : alloc_left_unmapped_injectStatement := by
  intro f m1 m2 lo hi m1' b1 hinj halloc
  have hf : f b1 = none := hinj.mi_freeblocks b1
    (fresh_block_alloc m1 lo hi m1' b1 halloc)
  let f' : meminj := fun b =>
    match eq_block b b1 with
    | .left _ => none
    | .right _ => f b
  have hf'eq : ∀ b, b = b1 → f' b = none := by
    intro b hb
    subst b
    dsimp [f']
    cases heq : eq_block b1 b1 with
    | left _ => rfl
    | right hne => exact False.elim (hne rfl)
  have hf'neq : ∀ b, b ≠ b1 → f' b = f b := by
    intro b hb
    dsimp [f']
    cases heq : eq_block b b1 with
    | left heq' => exact False.elim (hb heq')
    | right _ => rfl
  have hf'none : f' b1 = none := hf'eq b1 rfl
  have hincr : inject_incr f f' := by
    intro b b' delta hmap
    by_cases hb : b = b1
    · subst b
      rw [hf] at hmap
      cases hmap
    · rw [hf'neq b hb]
      exact hmap
  have hmap_old : ∀ b b' delta,
      f' b = some (b', delta) → f b = some (b', delta) := by
    intro b b' delta hmap
    by_cases hb : b = b1
    · subst b
      rw [hf'none] at hmap
      cases hmap
    · rw [hf'neq b hb] at hmap
      exact hmap
  have hmem : mem_inj f' m1 m2 := by
    refine { mi_perm := ?_, mi_align := ?_, mi_memval := ?_ }
    · intro b b' delta ofs k p hmap hperm
      exact hinj.mi_inj.mi_perm b b' delta ofs k p
        (hmap_old b b' delta hmap) hperm
    · intro b b' delta chunk ofs p hmap hrange
      exact hinj.mi_inj.mi_align b b' delta chunk ofs p
        (hmap_old b b' delta hmap) hrange
    · intro b ofs b' delta hmap hperm
      have hmv := hinj.mi_inj.mi_memval b ofs b' delta
        (hmap_old b b' delta hmap) hperm
      exact memval_inject_incr f f' _ _ hmv hincr
  have hinj' : inject f' m1' m2 := by
    refine {
      mi_inj := alloc_left_unmapped_inj f' m1 m2 lo hi m1' b1 hmem halloc hf'none
      mi_freeblocks := ?_
      mi_mappedblocks := ?_
      mi_no_overlap := ?_
      mi_representable := ?_
      mi_perm_inv := ?_ }
    · intro b hvalid
      by_cases hb : b = b1
      · subst b
        exact hf'none
      · have hbad : ¬ valid_block m1 b := by
          intro hold
          exact hvalid (valid_block_alloc m1 lo hi m1' b1 halloc b hold)
        rw [hf'neq b hb]
        exact hinj.mi_freeblocks b hbad
    · intro b b' delta hmap
      exact hinj.mi_mappedblocks b b' delta (hmap_old b b' delta hmap)
    · intro b1' b1'' delta1 b2 b2' delta2 ofs1 ofs2 hne hmap1 hmap2 hp1 hp2
      have hb1 : b1' ≠ b1 := by
        intro heq
        subst b1'
        rw [hf'none] at hmap1
        cases hmap1
      have hb2 : b2 ≠ b1 := by
        intro heq
        subst b2
        rw [hf'none] at hmap2
        cases hmap2
      exact hinj.mi_no_overlap b1' b1'' delta1 b2 b2' delta2 ofs1 ofs2 hne
        (hmap_old b1' b1'' delta1 hmap1) (hmap_old b2 b2' delta2 hmap2)
        (perm_alloc_4 m1 lo hi m1' b1 halloc b1' ofs1 Max Memtype.Nonempty hp1 hb1)
        (perm_alloc_4 m1 lo hi m1' b1 halloc b2 ofs2 Max Memtype.Nonempty hp2 hb2)
    · intro b b' delta ofs hmap hperm
      have hb : b ≠ b1 := by
        intro heq
        subst b
        rw [hf'none] at hmap
        cases hmap
      apply hinj.mi_representable b b' delta ofs (hmap_old b b' delta hmap)
      rcases hperm with h | h
      · left
        exact perm_alloc_4 m1 lo hi m1' b1 halloc b
          (CompCert4Lean.Lib.Integers.Ptrofs.unsigned ofs)
          Max Memtype.Nonempty h hb
      · right
        exact perm_alloc_4 m1 lo hi m1' b1 halloc b
          (zSub (CompCert4Lean.Lib.Integers.Ptrofs.unsigned ofs) z1)
          Max Memtype.Nonempty h hb
    · intro b ofs b' delta k p hmap hperm
      have hmap0 := hmap_old b b' delta hmap
      have hb : b ≠ b1 := by
        intro heq
        subst b
        rw [hf'none] at hmap
        cases hmap
      rcases hinj.mi_perm_inv b ofs b' delta k p hmap0 hperm with h | h
      · exact Or.inl (perm_alloc_1 m1 lo hi m1' b1 halloc b ofs k p h)
      · right
        intro hnew
        apply h
        exact perm_alloc_4 m1 lo hi m1' b1 halloc b ofs Max Memtype.Nonempty hnew hb
  refine ⟨f', hinj', hincr, hf'none, ?_⟩
  intro b hb
  by_cases h : b = b1
  · exact False.elim (hb h)
  · rw [hf'neq b h]

end Mem

end CompCert4Lean.Common.Memory
namespace CompCert4Lean.Common.Memory

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Integers

namespace Mem

theorem alloc_left_mapped_inject : alloc_left_mapped_injectStatement := by
  intro f m1 m2 lo hi m1' b1 b2 delta hinj halloc hvalid hdelta hperm htarget haligned hno
  have hf : f b1 = none := hinj.mi_freeblocks b1
    (fresh_block_alloc m1 lo hi m1' b1 halloc)
  let f' : meminj := fun b =>
    match eq_block b b1 with
    | .left _ => some (b2, delta)
    | .right _ => f b
  have hf'new : f' b1 = some (b2, delta) := by
    dsimp [f']
    cases heq : eq_block b1 b1 with
    | left _ => rfl
    | right hne => exact False.elim (hne rfl)
  have hf'neq : ∀ b, b ≠ b1 → f' b = f b := by
    intro b hb
    dsimp [f']
    cases heq : eq_block b b1 with
    | left heq' => exact False.elim (hb heq')
    | right _ => rfl
  have hincr : inject_incr f f' := by
    intro b b' d hmap
    by_cases hb : b = b1
    · subst b
      rw [hf] at hmap
      cases hmap
    · rw [hf'neq b hb]
      exact hmap
  have hmap_old : ∀ b b' d, b ≠ b1 →
      f' b = some (b', d) → f b = some (b', d) := by
    intro b b' d hb hmap
    rw [hf'neq b hb] at hmap
    exact hmap
  have hmem : mem_inj f' m1 m2 := by
    refine { mi_perm := ?_, mi_align := ?_, mi_memval := ?_ }
    · intro b b' d ofs k p hmap hp
      cases heq : eq_block b b1 with
      | left hbeq =>
          have hvb := perm_valid_block m1 b ofs k p hp
          exact (fresh_block_alloc m1 lo hi m1' b1 halloc
            (by simpa [hbeq] using hvb)).elim
      | right hneq =>
          apply hinj.mi_inj.mi_perm b b' d ofs k p (hmap_old b b' d hneq hmap)
          exact hp
    · intro b b' d chunk ofs p hmap hrange
      cases heq : eq_block b b1 with
      | left hbeq =>
          have hvb := perm_valid_block m1 b ofs Max p (hrange ofs
            ⟨by change intOfZ ofs ≤ intOfZ ofs; omega, by
              have hs := size_chunk_pos chunk
              change intOfZ ofs < intOfZ (zAdd ofs (size_chunk chunk))
              rw [intOfZ_zadd_mem]
              change (0 : Int) < intOfZ (size_chunk chunk) at hs
              omega⟩)
          exact (fresh_block_alloc m1 lo hi m1' b1 halloc
            (by simpa [hbeq] using hvb)).elim
      | right hneq =>
          apply hinj.mi_inj.mi_align b b' d chunk ofs p (hmap_old b b' d hneq hmap)
          exact hrange
    · intro b ofs b' d hmap hp
      cases heq : eq_block b b1 with
      | left hbeq =>
          have hvb := perm_valid_block m1 b ofs Cur Readable hp
          exact (fresh_block_alloc m1 lo hi m1' b1 halloc
            (by simpa [hbeq] using hvb)).elim
      | right hneq =>
          exact memval_inject_incr f f' _ _
            (hinj.mi_inj.mi_memval b ofs b' d (hmap_old b b' d hneq hmap) hp) hincr
  have hinj' : inject f' m1' m2 := by
    refine {
      mi_inj := alloc_left_mapped_inj f' m1 m2 lo hi m1' b1 b2 delta
        hmem halloc hvalid haligned htarget hf'new
      mi_freeblocks := ?_
      mi_mappedblocks := ?_
      mi_no_overlap := ?_
      mi_representable := ?_
      mi_perm_inv := ?_ }
    · intro b hnot
      by_cases hb : b = b1
      · subst b
        apply False.elim
        apply hnot
        exact valid_new_block m1 lo hi m1' b1 halloc
      · rw [hf'neq b hb]
        apply hinj.mi_freeblocks b
        intro hvb
        apply hnot
        exact valid_block_alloc m1 lo hi m1' b1 halloc b hvb
    · intro b b' d hmap
      cases heq : eq_block b b1 with
      | left hbeq =>
          subst b
          have hp : (b', d) = (b2, delta) :=
            Option.some.inj (hmap.symm.trans hf'new)
          cases hp
          exact hvalid
      | right hneq => exact hinj.mi_mappedblocks b b' d (hmap_old b b' d hneq hmap)
    · intro x x' d y y' d' ofs ofs' hne hmapx hmapy hpx hpy
      by_cases hx : x = b1
      · subst x
        have hp : (x', d) = (b2, delta) := Option.some.inj (hmapx.symm.trans hf'new)
        cases hp
        by_cases hy : y = b1
        · subst y
          have hp' : (y', d') = (b2, delta) := Option.some.inj (hmapy.symm.trans hf'new)
          cases hp'
          exact False.elim (hne rfl)
        · have hpy0 := perm_alloc_4 m1 lo hi m1' b1 halloc y ofs' Max Memtype.Nonempty hpy hy
          have hofs := perm_alloc_3 m1 lo hi m1' b1 halloc ofs Max Memtype.Nonempty hpx
          have hm := hmap_old y y' d' hy hmapy
          by_cases hdst : y' = b2
          · subst y'
            apply Or.inr
            intro heq
            apply hno y d' ofs' Max Memtype.Nonempty hm hpy0
            constructor
            · change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs' d')
              have hh := congrArg intOfZ heq
              simp only [intOfZ_zadd_mem] at hh
              change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi at hofs
              simp only [intOfZ_zadd_mem]
              omega
            · change intOfZ (zAdd ofs' d') < intOfZ (zAdd hi delta)
              have hh := congrArg intOfZ heq
              simp only [intOfZ_zadd_mem] at hh
              change intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi at hofs
              simp only [intOfZ_zadd_mem]
              omega
          · exact Or.inl (fun h => hdst h.symm)
      · have hpx0 := perm_alloc_4 m1 lo hi m1' b1 halloc x ofs Max Memtype.Nonempty hpx hx
        by_cases hy : y = b1
        · subst y
          have hp : (y', d') = (b2, delta) := Option.some.inj (hmapy.symm.trans hf'new)
          cases hp
          have hofs := perm_alloc_3 m1 lo hi m1' b1 halloc ofs' Max Memtype.Nonempty hpy
          have hm := hmap_old x x' d hx hmapx
          by_cases hdst : x' = b2
          · subst x'
            apply Or.inr
            intro heq
            apply hno x d ofs Max Memtype.Nonempty hm hpx0
            constructor
            · change intOfZ (zAdd lo delta) ≤ intOfZ (zAdd ofs d)
              have hh := congrArg intOfZ heq
              simp only [intOfZ_zadd_mem] at hh
              change intOfZ lo ≤ intOfZ ofs' ∧ intOfZ ofs' < intOfZ hi at hofs
              simp only [intOfZ_zadd_mem]
              omega
            · change intOfZ (zAdd ofs d) < intOfZ (zAdd hi delta)
              have hh := congrArg intOfZ heq
              simp only [intOfZ_zadd_mem] at hh
              change intOfZ lo ≤ intOfZ ofs' ∧ intOfZ ofs' < intOfZ hi at hofs
              simp only [intOfZ_zadd_mem]
              omega
          · exact Or.inl hdst
        · exact hinj.mi_no_overlap x x' d y y' d' ofs ofs' hne
            (hmap_old x x' d hx hmapx) (hmap_old y y' d' hy hmapy) hpx0
            (perm_alloc_4 m1 lo hi m1' b1 halloc y ofs' Max Memtype.Nonempty hpy hy)
    · intro b b' d ofs hmap hp
      by_cases hb : b = b1
      · subst b
        have hpair : (b', d) = (b2, delta) := Option.some.inj (hmap.symm.trans hf'new)
        cases hpair
        have hu := scc083_ptrofs_unsigned_range ofs
        refine ⟨hdelta.1, ?_, ?_⟩
        · have hu0 := hu.1
          have hd0 := hdelta.1
          change (0 : Int) ≤ intOfZ (Ptrofs.unsigned ofs) at hu0
          change (0 : Int) ≤ intOfZ delta at hd0
          change (0 : Int) ≤ intOfZ (zAdd (Ptrofs.unsigned ofs) delta)
          rw [intOfZ_zadd_mem]
          omega
        · by_cases hd : delta = z0
          · have huMax := hu.2
            change intOfZ (Ptrofs.unsigned ofs) ≤ intOfZ Ptrofs.max_unsigned at huMax
            change intOfZ (zAdd (Ptrofs.unsigned ofs) delta) ≤ intOfZ Ptrofs.max_unsigned
            rw [hd, intOfZ_zadd_mem]
            change intOfZ (Ptrofs.unsigned ofs) + 0 ≤ intOfZ Ptrofs.max_unsigned
            omega
          · rcases hp with hp | hp
            · have hr := perm_alloc_3 m1 lo hi m1' b1 halloc
                (Ptrofs.unsigned ofs) Max Memtype.Nonempty hp
              have ht := htarget (Ptrofs.unsigned ofs) Max Memtype.Nonempty hr
              have hbounds := ((hperm _ Max Memtype.Nonempty ht).resolve_left hd).2
              change intOfZ (zAdd (Ptrofs.unsigned ofs) delta) ≤ intOfZ Ptrofs.max_unsigned
              change intOfZ (zAdd (Ptrofs.unsigned ofs) delta) < intOfZ Ptrofs.max_unsigned at hbounds
              omega
            · have hr := perm_alloc_3 m1 lo hi m1' b1 halloc
                (zSub (Ptrofs.unsigned ofs) z1) Max Memtype.Nonempty hp
              have ht := htarget (zSub (Ptrofs.unsigned ofs) z1) Max Memtype.Nonempty hr
              have hbounds := ((hperm _ Max Memtype.Nonempty ht).resolve_left hd).2
              change intOfZ (zAdd (Ptrofs.unsigned ofs) delta) ≤ intOfZ Ptrofs.max_unsigned
              change intOfZ (zAdd (zSub (Ptrofs.unsigned ofs) z1) delta) <
                intOfZ Ptrofs.max_unsigned at hbounds
              simp only [intOfZ_zadd_mem, ZArith.BinInt.Z.sub, intOfZ_zOfInt] at hbounds ⊢
              change intOfZ (Ptrofs.unsigned ofs) - 1 + intOfZ delta <
                intOfZ Ptrofs.max_unsigned at hbounds
              omega
      · apply hinj.mi_representable b b' d ofs (hmap_old b b' d hb hmap)
        rcases hp with hp | hp
        · exact Or.inl (perm_alloc_4 m1 lo hi m1' b1 halloc b
            (Ptrofs.unsigned ofs) Max Memtype.Nonempty hp hb)
        · exact Or.inr (perm_alloc_4 m1 lo hi m1' b1 halloc b
            (zSub (Ptrofs.unsigned ofs) z1) Max Memtype.Nonempty hp hb)
    · intro b ofs b' d k p hmap hp
      by_cases hb : b = b1
      · subst b
        have hpair : (b', d) = (b2, delta) := Option.some.inj (hmap.symm.trans hf'new)
        cases hpair
        by_cases hr : zLe lo ofs ∧ zLt ofs hi
        · exact Or.inl (perm_implies m1' b1 ofs k Freeable p
            (perm_alloc_2 m1 lo hi m1' b1 halloc ofs k hr) (perm_F_any p))
        · right
          intro hs
          apply hr
          exact perm_alloc_3 m1 lo hi m1' b1 halloc ofs Max Memtype.Nonempty hs
      · rcases hinj.mi_perm_inv b ofs b' d k p
          (hmap_old b b' d hb hmap) hp with hp | hp
        · exact Or.inl (perm_alloc_1 m1 lo hi m1' b1 halloc b ofs k p hp)
        · exact Or.inr (fun hs => hp (perm_alloc_4 m1 lo hi m1' b1 halloc
            b ofs Max Memtype.Nonempty hs hb))
  refine ⟨f', hinj', hincr, hf'new, ?_⟩
  intro b hb
  exact hf'neq b hb

end Mem

end CompCert4Lean.Common.Memory

namespace CompCert4Lean.Common.Memory.Mem

theorem unchanged_on_refl : unchanged_on_reflStatement := by
  intro predicate memory
  refine ⟨CompCert4Lean.Lib.Coqlib.Ple_refl memory.nextblock, ?_, ?_⟩
  · intro address offset kind permission region valid
    exact Iff.rfl
  · intro address offset region readable
    rfl

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem perm_unchanged_on_2 : perm_unchanged_on_2Statement := by
  intro predicate before after address offset kind permission unchanged region valid allowed
  exact (unchanged.unchanged_on_perm address offset kind permission region valid).mpr allowed

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem perm_unchanged_on : perm_unchanged_onStatement := by
  intro predicate before after address offset kind permission unchanged region allowed
  exact (unchanged.unchanged_on_perm address offset kind permission region
    (perm_valid_block before address offset kind permission allowed)).mp allowed

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem valid_block_unchanged_on : valid_block_unchanged_onStatement := by
  intro predicate before after address unchanged valid
  exact CompCert4Lean.Lib.Coqlib.Plt_Ple_trans address before.nextblock after.nextblock
    valid unchanged.unchanged_on_nextblock

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem unchanged_on_trans : unchanged_on_transStatement := by
  intro predicate before middle after first second
  refine ⟨CompCert4Lean.Lib.Coqlib.Ple_trans before.nextblock middle.nextblock
    after.nextblock first.unchanged_on_nextblock second.unchanged_on_nextblock, ?_, ?_⟩
  · intro address offset kind permission region valid
    exact (first.unchanged_on_perm address offset kind permission region valid).trans
      (second.unchanged_on_perm address offset kind permission region
        (valid_block_unchanged_on predicate before middle address first valid))
  · intro address offset region readable
    exact (second.unchanged_on_contents address offset region
      (perm_unchanged_on predicate before middle address offset _ _ first region readable)).trans
        (first.unchanged_on_contents address offset region readable)

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem unchanged_on_implies : unchanged_on_impliesStatement := by
  intro original restricted before after unchanged inclusion
  refine ⟨unchanged.unchanged_on_nextblock, ?_, ?_⟩
  · intro address offset kind permission region valid
    exact unchanged.unchanged_on_perm address offset kind permission
      (inclusion address offset region valid) valid
  · intro address offset region readable
    exact unchanged.unchanged_on_contents address offset
      (inclusion address offset region (perm_valid_block before address offset _ _ readable))
      readable

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem store_inject_neutral : store_inject_neutralStatement := by
  intro chunk before address offset value after threshold stored neutral below injectedValue
  have mapping : flat_inj threshold address = some (address, z0) := by
    unfold flat_inj
    cases CompCert4Lean.Lib.Coqlib.plt address threshold with
    | left valid => rfl
    | right invalid => exact False.elim (invalid below)
  obtain ⟨resultMemory, repeated, injectedMemory⟩ :=
    store_mapped_inj (flat_inj threshold) chunk before address offset value after before
      address z0 value neutral stored (flat_inj_no_overlap threshold before) mapping injectedValue
  have repeatedAtOffset : store chunk before address offset value = some resultMemory := by
    simpa only [zAdd, z0, scc083_zadd_zero] using repeated
  have same : resultMemory = after := Option.some.inj (repeatedAtOffset.symm.trans stored)
  simpa only [inject_neutral, same] using injectedMemory

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem drop_inject_neutral : drop_inject_neutralStatement := by
  intro before address lower upper permission after threshold dropped neutral below
  have mapping : flat_inj threshold address = some (address, z0) := by
    unfold flat_inj
    cases CompCert4Lean.Lib.Coqlib.plt address threshold with
    | left valid => rfl
    | right invalid => exact False.elim (invalid below)
  obtain ⟨resultMemory, repeated, injectedMemory⟩ :=
    drop_mapped_inj (flat_inj threshold) before before address address z0 lower upper
      permission after neutral dropped (flat_inj_no_overlap threshold before) mapping
  have repeatedAtBounds : drop_perm before address lower upper permission = some resultMemory := by
    simpa only [zAdd, z0, scc083_zadd_zero] using repeated
  have same : resultMemory = after := Option.some.inj (repeatedAtBounds.symm.trans dropped)
  simpa only [inject_neutral, same] using injectedMemory

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq

theorem empty_inject_neutral : empty_inject_neutralStatement := by
  intro threshold
  constructor
  · intro source target delta offset kind permission mapping allowed
    change positive at source target
    unfold perm empty at allowed
    rw [pmapGetInit] at allowed
    exact False.elim allowed
  · intro source target delta chunk offset permission mapping accessible
    obtain ⟨rfl, rfl, below⟩ := scc083_flat_inj_some threshold source target delta mapping
    refine ⟨.Z0, ?_⟩
    apply intOfZ_injective
    change 0 = intOfZ (zOfInt (intOfZ (CompCert4Lean.Common.Memdata.align_chunk chunk) * 0))
    rw [intOfZ_zOfInt]
    simp
  · intro source offset target delta mapping readable
    change positive at source target
    unfold perm empty at readable
    rw [pmapGetInit] at readable
    exact False.elim readable

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib

theorem alloc_inject_neutral : alloc_inject_neutralStatement := by
  intro threshold before lower upper address after allocated neutral below
  change mem_inj (flat_inj threshold) after after
  have rightInjection := alloc_right_inj (flat_inj threshold) before before lower upper
    address after neutral allocated
  refine alloc_left_mapped_inj (flat_inj threshold) before after lower upper after address
    address z0 rightInjection allocated
    (valid_new_block before lower upper after address allocated) ?_ ?_ ?_
  · intro chunk bounded
    refine ⟨.Z0, ?_⟩
    apply intOfZ_injective
    change 0 = intOfZ (zOfInt (intOfZ (align_chunk chunk) * 0))
    rw [intOfZ_zOfInt]
    simp
  · intro offset kind permission bounds
    have allowed := perm_implies after address offset kind Freeable permission
      (perm_alloc_2 before lower upper after address allocated offset kind bounds)
      (perm_F_any permission)
    simpa only [zAdd, z0, scc083_zadd_zero] using allowed
  · have addressBelow : Plt address threshold := by
      rw [alloc_result before lower upper after address allocated]
      exact below
    unfold flat_inj
    cases plt address threshold with
    | left valid => rfl
    | right invalid => exact False.elim (invalid addressBelow)

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

theorem storebytes_unchanged_on : storebytes_unchanged_onStatement := by
  intro predicate before address offset bytes after stored excluded
  constructor
  · rw [nextblock_storebytes before address offset bytes after stored]
    exact Ple_refl before.nextblock
  · intro readAddress readOffset kind permission region valid
    exact ⟨perm_storebytes_1 before address offset bytes after stored readAddress readOffset kind permission,
      perm_storebytes_2 before address offset bytes after stored readAddress readOffset kind permission⟩
  · intro readAddress readOffset region readable
    rw [storebytes_mem_contents before address offset bytes after stored]
    by_cases same : readAddress = address
    · subst readAddress
      rw [pmapGetSetSame]
      apply setN_other bytes (PMap.get address before.mem_contents) offset readOffset
      intro candidate bounds identical
      subst candidate
      exact excluded readOffset bounds region
    · rw [pmapGetSetOther _ _ _ _ same]

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Common.Memdata

theorem store_unchanged_on : store_unchanged_onStatement := by
  intro predicate chunk before address offset value after stored excluded
  apply storebytes_unchanged_on predicate before address offset (encode_val chunk value) after
    (store_storebytes before address offset chunk value after stored)
  intro candidate bounds
  apply excluded candidate
  simpa only [encode_val_length chunk value, ← size_chunk_conv chunk] using bounds

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Lib.Coqlib

theorem free_unchanged_on : free_unchanged_onStatement := by
  intro predicate before address lower upper after freed excluded
  constructor
  · rw [nextblock_free before address lower upper after freed]
    exact Ple_refl before.nextblock
  · intro readAddress readOffset kind permission region valid
    constructor
    · intro allowed
      obtain affected | preserved :=
        perm_free_inv before address lower upper after freed readAddress readOffset kind permission allowed
      · have regionAtAddress : predicate address readOffset := by
          simpa only [affected.1] using region
        exact False.elim (excluded readOffset affected.2 regionAtAddress)
      · exact preserved
    · exact perm_free_3 before address lower upper after freed readAddress readOffset kind permission
  · intro readAddress readOffset region readable
    rw [free_result before address lower upper after freed]
    rfl

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib

theorem drop_perm_unchanged_on : drop_perm_unchanged_onStatement := by
  intro predicate before address lower upper permission after dropped excluded
  constructor
  · rw [nextblock_drop before address lower upper permission after dropped]
    exact Ple_refl before.nextblock
  · intro readAddress readOffset kind requested region valid
    constructor
    · apply perm_drop_3 before address lower upper permission after dropped
        readAddress readOffset kind requested
      by_cases same : readAddress = address
      · subst readAddress
        right
        have outside : ¬ (zLe lower readOffset ∧ zLt readOffset upper) :=
          fun bounds => excluded readOffset bounds region
        change ¬ (intOfZ lower ≤ intOfZ readOffset ∧ intOfZ readOffset < intOfZ upper) at outside
        change intOfZ readOffset < intOfZ lower ∨ intOfZ upper ≤ intOfZ readOffset
        omega
      · exact Or.inl same
    · exact perm_drop_4 before address lower upper permission after dropped
        readAddress readOffset kind requested
  · intro readAddress readOffset region readable
    unfold drop_perm at dropped
    cases decision : range_perm_dec before address lower upper Cur Freeable with
    | right invalid => simp [decision] at dropped
    | left allowed =>
        simp [decision] at dropped
        cases dropped
        rfl

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

theorem alloc_unchanged_on : alloc_unchanged_onStatement := by
  intro predicate before lower upper after address allocated
  constructor
  · rw [nextblock_alloc before lower upper after address allocated]
    exact Ple_succ before.nextblock
  · intro readAddress readOffset kind permission region valid
    constructor
    · exact perm_alloc_1 before lower upper after address allocated readAddress readOffset kind permission
    · intro allowed
      apply perm_alloc_4 before lower upper after address allocated readAddress readOffset kind permission allowed
      intro same
      apply fresh_block_alloc before lower upper after address allocated
      simpa only [same] using valid
  · intro readAddress readOffset region readable
    have distinct : readAddress ≠ before.nextblock :=
      Plt_ne readAddress before.nextblock (perm_valid_block before readAddress readOffset Cur Readable readable)
    have allocation := allocated
    simp [alloc] at allocation
    obtain ⟨rfl, rfl⟩ := allocation
    change ZMap.get readOffset
      (PMap.get readAddress (PMap.set before.nextblock (ZMap.init Undef) before.mem_contents)) = _
    rw [pmapGetSetOther _ _ _ _ distinct]

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

theorem loadbytes_unchanged_on_1 : loadbytes_unchanged_on_1Statement := by
  intro predicate before after address offset length unchanged valid region
  by_cases emptyRange : zLe length z0
  · rw [loadbytes_empty after address offset length emptyRange,
      loadbytes_empty before address offset length emptyRange]
  · have nonnegative : 0 ≤ intOfZ length := by
      change ¬ intOfZ length ≤ 0 at emptyRange
      omega
    have natLength : zOfNat (zToNat length) = length := by
      apply intOfZ_injective
      change intOfZ (zOfInt (Int.ofNat (Int.toNat (intOfZ length)))) = intOfZ length
      rw [intOfZ_zOfInt]
      exact Int.toNat_of_nonneg nonnegative
    have accessEquivalent :
        range_perm before address offset (zAdd offset length) Cur Readable ↔
        range_perm after address offset (zAdd offset length) Cur Readable := by
      constructor
      · intro accessible candidate bounds
        exact (unchanged.unchanged_on_perm address candidate Cur Readable
          (region candidate bounds) valid).mp (accessible candidate bounds)
      · intro accessible candidate bounds
        exact (unchanged.unchanged_on_perm address candidate Cur Readable
          (region candidate bounds) valid).mpr (accessible candidate bounds)
    unfold loadbytes
    cases first : range_perm_dec before address offset (zAdd offset length) Cur Readable with
    | left accessible =>
        cases second : range_perm_dec after address offset (zAdd offset length) Cur Readable with
        | left preserved =>
            simp [boolOfSumbool, first, second]
            apply getN_exten (PMap.get address after.mem_contents)
              (PMap.get address before.mem_contents) (zToNat length) offset
            intro candidate bounds
            rw [natLength] at bounds
            exact unchanged.unchanged_on_contents address candidate
              (region candidate bounds) (accessible candidate bounds)
        | right unavailable => exact False.elim (unavailable (accessEquivalent.mp accessible))
    | right unavailable =>
        cases second : range_perm_dec after address offset (zAdd offset length) Cur Readable with
        | left accessible => exact False.elim (unavailable (accessEquivalent.mpr accessible))
        | right missing => simp [boolOfSumbool, first, second]

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memtype

theorem loadbytes_unchanged_on : loadbytes_unchanged_onStatement := by
  intro predicate before after address offset length bytes unchanged region loaded
  by_cases emptyRange : zLe length z0
  · exact (loadbytes_empty after address offset length emptyRange).trans
      ((loadbytes_empty before address offset length emptyRange).symm.trans loaded)
  · have firstOffset : zLe offset offset ∧ zLt offset (zAdd offset length) := by
      change ¬ intOfZ length ≤ 0 at emptyRange
      constructor
      · exact Int.le_refl _
      · change intOfZ offset < intOfZ (zOfInt (intOfZ offset + intOfZ length))
        rw [intOfZ_zOfInt]
        omega
    have readable := loadbytes_range_perm before address offset length bytes loaded offset firstOffset
    have valid := perm_valid_block before address offset Cur Readable readable
    rw [loadbytes_unchanged_on_1 predicate before after address offset length unchanged valid region]
    exact loaded

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

theorem load_unchanged_on_1 : load_unchanged_on_1Statement := by
  intro predicate before after chunk address offset unchanged valid region
  have accessEquivalent : valid_access before chunk address offset Readable ↔
      valid_access after chunk address offset Readable := by
    constructor
    · intro accessible
      refine ⟨?_, accessible.2⟩
      intro candidate bounds
      exact (unchanged.unchanged_on_perm address candidate Cur Readable
        (region candidate bounds) valid).mp (accessible.1 candidate bounds)
    · intro accessible
      refine ⟨?_, accessible.2⟩
      intro candidate bounds
      exact (unchanged.unchanged_on_perm address candidate Cur Readable
        (region candidate bounds) valid).mpr (accessible.1 candidate bounds)
  unfold load
  cases first : valid_access_dec before chunk address offset Readable with
  | left accessible =>
      cases second : valid_access_dec after chunk address offset Readable with
      | left preserved =>
          simp [boolOfSumbool, first, second]
          apply congrArg (decode_val chunk)
          apply getN_exten (PMap.get address after.mem_contents)
            (PMap.get address before.mem_contents) (size_chunk_nat chunk) offset
          intro candidate bounds
          have inside : zLe offset candidate ∧ zLt candidate (zAdd offset (size_chunk chunk)) := by
            simpa only [← size_chunk_conv chunk] using bounds
          exact unchanged.unchanged_on_contents address candidate
            (region candidate inside) (accessible.1 candidate inside)
      | right unavailable => exact False.elim (unavailable (accessEquivalent.mp accessible))
  | right unavailable =>
      cases second : valid_access_dec after chunk address offset Readable with
      | left accessible => exact False.elim (unavailable (accessEquivalent.mpr accessible))
      | right missing => simp [boolOfSumbool, first, second]

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Common.Memdata

theorem load_unchanged_on : load_unchanged_onStatement := by
  intro predicate before after chunk address offset value unchanged region loaded
  obtain ⟨bytes, loadedBytes, decoded⟩ := load_loadbytes chunk before address offset value loaded
  have preserved := loadbytes_unchanged_on predicate before after address offset
    (size_chunk chunk) bytes unchanged region loadedBytes
  rw [decoded]
  exact loadbytes_load chunk after address offset bytes preserved
    (load_valid_access before chunk address offset value loaded).2

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Common.Memtype

theorem free_left_inject : free_left_injectStatement := by
  intro injection before target freedBlock lower upper after related freed
  refine {
    mi_inj := free_left_inj injection before target freedBlock lower upper after related.mi_inj freed
    mi_freeblocks := ?_
    mi_mappedblocks := related.mi_mappedblocks
    mi_no_overlap := ?_
    mi_representable := ?_
    mi_perm_inv := ?_ }
  · intro source invalid
    apply related.mi_freeblocks source
    simpa only [valid_block, nextblock_free before freedBlock lower upper after freed] using invalid
  · intro source mapped delta other mappedOther otherDelta offset otherOffset distinct mapping otherMapping
      accessible otherAccessible
    exact related.mi_no_overlap source mapped delta other mappedOther otherDelta offset otherOffset
      distinct mapping otherMapping
      (perm_free_3 before freedBlock lower upper after freed source offset Max Memtype.Nonempty accessible)
      (perm_free_3 before freedBlock lower upper after freed other otherOffset Max Memtype.Nonempty otherAccessible)
  · intro source mapped delta offset mapping accessible
    apply related.mi_representable source mapped delta offset mapping
    obtain current | previous := accessible
    · exact Or.inl (perm_free_3 before freedBlock lower upper after freed source _ _ _ current)
    · exact Or.inr (perm_free_3 before freedBlock lower upper after freed source _ _ _ previous)
  · intro source offset mapped delta kind permission mapping accessible
    obtain allowed | unavailable := related.mi_perm_inv source offset mapped delta kind permission mapping accessible
    · obtain affected | preserved :=
        perm_free_inv before freedBlock lower upper after freed source offset kind permission allowed
      · right
        intro remaining
        apply perm_free_2 before freedBlock lower upper after freed offset Max Memtype.Nonempty affected.2
        simpa only [affected.1] using remaining
      · exact Or.inl preserved
    · right
      intro remaining
      exact unavailable (perm_free_3 before freedBlock lower upper after freed source _ _ _ remaining)

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

theorem free_list_left_inject : free_list_left_injectStatement := by
  intro injection target ranges
  induction ranges with
  | nil =>
      intro before after related freed
      simp only [free_list, Option.some.injEq] at freed
      subst after
      exact related
  | cons entry rest inductionHypothesis =>
      intro before after related freed
      obtain ⟨address, lower, upper⟩ := entry
      simp only [free_list] at freed
      cases decision : free before address lower upper with
      | none => simp [decision] at freed
      | some middle =>
          simp only [decision] at freed
          exact inductionHypothesis middle after
            (free_left_inject injection before target address lower upper middle related decision) freed

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers

theorem alloc_parallel_inject : alloc_parallel_injectStatement := by
  intro injection before target lower upper after sourceBlock targetLower targetUpper
    related allocated lowerBound upperBound
  cases targetAllocated : alloc target targetLower targetUpper with
  | mk targetAfter targetBlock =>
      have rightInjection := alloc_right_inject injection before target targetLower targetUpper
        targetBlock targetAfter related targetAllocated
      have zeroBounds : zLe z0 z0 ∧ zLe z0 Ptrofs.max_unsigned := by
        change (0 : Int) ≤ 0 ∧ (0 : Int) ≤ intOfZ Ptrofs.max_unsigned
        decide
      have targetPermissions : ∀ offset kind permission,
          zLe lower offset ∧ zLt offset upper →
          perm targetAfter targetBlock (zAdd offset z0) kind permission := by
        intro offset kind permission bounds
        have largerBounds : zLe targetLower offset ∧ zLt offset targetUpper := by
          change intOfZ targetLower ≤ intOfZ lower at lowerBound
          change intOfZ upper ≤ intOfZ targetUpper at upperBound
          change intOfZ lower ≤ intOfZ offset ∧ intOfZ offset < intOfZ upper at bounds
          change intOfZ targetLower ≤ intOfZ offset ∧ intOfZ offset < intOfZ targetUpper
          omega
        have allowed := perm_implies targetAfter targetBlock offset kind Freeable permission
          (perm_alloc_2 target targetLower targetUpper targetAfter targetBlock targetAllocated
            offset kind largerBounds) (perm_F_any permission)
        simpa only [zAdd, z0, scc083_zadd_zero] using allowed
      have aligned : inj_offset_aligned z0 (zSub upper lower) := by
        intro chunk bounded
        refine ⟨.Z0, ?_⟩
        apply intOfZ_injective
        change 0 = intOfZ (zOfInt (intOfZ (align_chunk chunk) * 0))
        rw [intOfZ_zOfInt]
        simp
      have collisionImpossible : ∀ candidate delta offset kind permission,
          injection candidate = some (targetBlock, delta) →
          perm before candidate offset kind permission →
          zLe (zAdd lower z0) (zAdd offset delta) ∧
            zLt (zAdd offset delta) (zAdd upper z0) → False := by
        intro candidate delta offset kind permission mapping accessible bounds
        exact fresh_block_alloc target targetLower targetUpper targetAfter targetBlock targetAllocated
          (related.mi_mappedblocks candidate targetBlock delta mapping)
      obtain ⟨extended, adjusted, monotone, newMapping, preserved⟩ :=
        alloc_left_mapped_inject injection before targetAfter lower upper after sourceBlock
          targetBlock z0 rightInjection allocated
          (valid_new_block target targetLower targetUpper targetAfter targetBlock targetAllocated)
          zeroBounds (fun offset kind permission accessible => Or.inl rfl)
          targetPermissions aligned collisionImpossible
      exact ⟨extended, targetAfter, targetBlock, rfl, adjusted, monotone, newMapping, preserved⟩

end CompCert4Lean.Common.Memory.Mem

namespace CompCert4Lean.Common.Memory.Mem

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype

set_option maxHeartbeats 4000000 in
private theorem memory_manual_decode_equal_size
    (value : val) (storedChunk loadedChunk : memory_chunk)
    (sameSize : size_chunk loadedChunk = size_chunk storedChunk) :
    decode_encode_val value storedChunk loadedChunk
      (decode_val loadedChunk (encode_val storedChunk value)) := by
  have numericSize := congrArg intOfZ sameSize
  cases storedChunk <;> cases loadedChunk <;>
    simp [size_chunk, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt] at numericSize
  all_goals cases value <;> simp only [decode_encode_val]
  all_goals try exact True.intro
  all_goals try exact load_store_same_decode_id _ _
  all_goals try rfl
  case Mbool.Mint8signed.Vint integer | Mint8unsigned.Mint8signed.Vint integer =>
    simpa only [encode_val, Val.load_result] using (load_store_same_decode_id (Vint integer) Mint8signed)
  case Mbool.Mint8unsigned.Vint integer | Mint8signed.Mint8unsigned.Vint integer =>
    simpa only [encode_val, Val.load_result] using (load_store_same_decode_id (Vint integer) Mint8unsigned)
  case Mint8signed.Mbool.Vint integer | Mint8unsigned.Mbool.Vint integer =>
    simpa only [encode_val, Val.load_result] using (load_store_same_decode_id (Vint integer) Mbool)
  case Mint16signed.Mint16unsigned.Vint integer =>
    simpa only [encode_val, Val.load_result] using (load_store_same_decode_id (Vint integer) Mint16unsigned)
  case Mint16unsigned.Mint16signed.Vint integer =>
    simpa only [encode_val, Val.load_result] using (load_store_same_decode_id (Vint integer) Mint16signed)
  case Mint32.Mfloat32.Vint integer =>
    simp only [encode_val, decode_val, load_store_same_proj_bytes]
    exact congrArg (fun word => Vsingle (CompCert4Lean.Lib.Floats.Float32.of_bits word))
      (load_store_same_decode_int32 integer)
  case Mint64.Mfloat64.Vlong integer =>
    simp only [encode_val, decode_val, load_store_same_proj_bytes]
    exact congrArg (fun word => Vfloat (CompCert4Lean.Lib.Floats.Float.of_bits word))
      (load_store_same_decode_int64 integer)
  case Mfloat32.Mint32.Vsingle floating =>
    simp only [encode_val, decode_val, load_store_same_proj_bytes]
    exact congrArg Vint (load_store_same_decode_int32 (CompCert4Lean.Lib.Floats.Float32.to_bits floating))
  case Mfloat64.Mint64.Vfloat floating =>
    simp only [encode_val, decode_val, load_store_same_proj_bytes]
    exact congrArg Vlong (load_store_same_decode_int64 (CompCert4Lean.Lib.Floats.Float.to_bits floating))
  case Mint64.Many64.Vptr address offset =>
    simpa only [encode_val, CompCert4Lean.X86_64.Archi.ptr64, if_true, Val.load_result] using
      (load_store_same_frag Many64 (Vptr address offset) Q64 rfl (Or.inr rfl))
  case Many64.Mint64.Vptr address offset =>
    simpa only [encode_val, CompCert4Lean.X86_64.Archi.ptr64, if_true, Val.load_result] using
      (load_store_same_ptr64 address offset)
  case Many64.Mint64.Vint integer =>
    change decode_val Mint64 (inj_value Q64 (Vint integer)) = Vundef
    have noBytes : proj_bytes (inj_value Q64 (Vint integer)) = none := rfl
    simp only [decode_val, noBytes, CompCert4Lean.X86_64.Archi.ptr64, if_true,
      load_store_same_proj_value_inj, Val.load_result]
  case Many64.Mint64.Vsingle floating =>
    change decode_val Mint64 (inj_value Q64 (Vsingle floating)) = Vundef
    have noBytes : proj_bytes (inj_value Q64 (Vsingle floating)) = none := rfl
    simp only [decode_val, noBytes, CompCert4Lean.X86_64.Archi.ptr64, if_true,
      load_store_same_proj_value_inj, Val.load_result]

theorem load_store_similar : load_store_similarStatement := by
  intro chunk before address offset value after stored loadedChunk sameSize alignment
  have sourceAccess := store_valid_access_3 chunk before address offset value after stored
  have compatible := valid_access_compat before chunk loadedChunk address offset Writable
    sameSize.symm alignment sourceAccess
  have loadedBytes := loadbytes_store_same chunk before address offset value after stored
  have targetBytes : loadbytes after address offset (size_chunk loadedChunk) =
      some (encode_val chunk value) := by
    simpa only [sameSize] using loadedBytes
  exact ⟨decode_val loadedChunk (encode_val chunk value),
    loadbytes_load loadedChunk after address offset (encode_val chunk value) targetBytes compatible.2,
    memory_manual_decode_equal_size value chunk loadedChunk sameSize⟩

end CompCert4Lean.Common.Memory.Mem
