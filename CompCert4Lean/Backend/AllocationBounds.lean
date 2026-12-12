import CompCert4Lean.Backend.AllocationTransfer
import CompCert4Lean.Backend.KildallWF

/-!
# Termination of the allocation analysis

Project work, not a translation: the finite equation universe, the potential
on analysis results, and the fuel-free `analyze` built on
`KildallWF.Backward.fixpoint_allnodes`. The checker that consumes `analyze` is
in `Backend/Allocation.lean`.
-/

namespace CompCert4Lean.Backend.Allocation

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Logic.Support
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Kildall
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op

private abbrev CompilerConfig := CompCert4Lean.Config.CompilerConfig
private abbrev regenv := CompCert4Lean.Backend.RTLtyping.regenv
private instance : DecidableEq mreg := mregDecEq
private instance : DecidableEq slot := slotDecEq
private instance : DecidableEq loc := locDecEq

/-! ## Finite equation universe and fuel-free analysis

Every equation `transfer` can introduce mentions a register and a location
occurring in the block shapes (moves, builtin argument locations, call and
tail-call argument locations). `shapesBound` records the largest register
and the largest absolute stack offset among them. Equations within these
bounds form the finite set `eqUniverse`; the analysis lattice restricted to it
has finite height, which gives `analyze` a well-founded termination measure.

`transfer_bounded` shows `transfer` maps bounded equation sets to bounded
ones, so every value the analysis stores stays in the universe. The bound is
a proof-only invariant: no runtime check is added. -/

def locOfsBound : loc → Nat
  | .R _ => 0
  | .S _ ofs _ => (intOfZ ofs).natAbs

def regsBound (rs : List reg) : Nat :=
  rs.foldl (fun m r => max m (posToNat r)) 0

def locsBound (ls : List loc) : Nat :=
  ls.foldl (fun m l => max m (locOfsBound l)) 0

def movesLocs : moves → List loc
  | [] => []
  | .MV src dst :: mv => src :: dst :: movesLocs mv
  | _ :: mv => movesLocs mv

def rpairLocs : List (rpair loc) → List loc
  | [] => []
  | .One l :: ps => l :: rpairLocs ps
  | .Twolong hi lo :: ps => hi :: lo :: rpairLocs ps

def rosRegs : Sum reg ident → List reg
  | .inl r => [r]
  | .inr _ => []

def shapeRegs : block_shape → List reg
  | BSnop .. => []
  | BSmove src dst .. => [src, dst]
  | BSmakelong src1 src2 dst .. => [src1, src2, dst]
  | BSlowlong src dst .. => [src, dst]
  | BShighlong src dst .. => [src, dst]
  | BSop _ args res .. => res :: args
  | BSopdead _ args res .. => res :: args
  | BSload _ _ args dst .. => dst :: args
  | BSloaddead _ _ args dst .. => dst :: args
  | BSload2 _ _ args dst .. => dst :: args
  | BSload2_1 _ args dst .. => dst :: args
  | BSload2_2 _ _ args dst .. => dst :: args
  | BSstore _ _ args src .. => src :: args
  | BSstore2 _ _ args src .. => src :: args
  | BScall _ ros args res .. => res :: args ++ rosRegs ros
  | BStailcall _ ros args .. => args ++ rosRegs ros
  | BSbuiltin _ args res .. => params_of_builtin_args args ++ params_of_builtin_res res
  | BScond _ args .. => args
  | BSjumptable arg .. => [arg]
  | BSreturn arg _ => arg.toList

def shapeLocs (cfg : CompilerConfig) : block_shape → List loc
  | BSnop mv _ | BSmove _ _ mv _ | BSmakelong _ _ _ mv _ | BSlowlong _ _ mv _
  | BShighlong _ _ mv _ | BSopdead _ _ _ mv _ | BSloaddead _ _ _ _ mv _
  | BSstore _ _ _ _ mv _ _ _ | BScond _ _ mv _ _ _ | BSjumptable _ mv _ _
  | BSreturn _ mv => movesLocs mv
  | BSop _ _ _ mv1 _ _ mv2 _ | BSload _ _ _ _ mv1 _ _ mv2 _
  | BSload2_1 _ _ _ mv1 _ _ mv2 _ | BSload2_2 _ _ _ _ mv1 _ _ mv2 _
  | BSstore2 _ _ _ _ mv1 _ _ mv2 _ _ _ => movesLocs mv1 ++ movesLocs mv2
  | BSload2 _ _ _ _ mv1 _ _ mv2 _ _ mv3 _ =>
      movesLocs mv1 ++ movesLocs mv2 ++ movesLocs mv3
  | BScall sg _ _ _ mv1 _ mv2 _ =>
      movesLocs mv1 ++ movesLocs mv2 ++
        rpairLocs (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg)
  | BStailcall sg _ _ mv1 _ =>
      movesLocs mv1 ++ rpairLocs (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg)
  | BSbuiltin _ _ _ mv1 args' _ mv2 _ =>
      movesLocs mv1 ++ movesLocs mv2 ++ params_of_builtin_args args'

/-- (largest register, largest absolute stack offset) over all block shapes. -/
def shapesBound (cfg : CompilerConfig) (bsh : PTree.t block_shape) : Nat × Nat :=
  PTree.fold (fun acc _ bs =>
      (max acc.1 (regsBound (shapeRegs bs)), max acc.2 (locsBound (shapeLocs cfg bs))))
    bsh (0, 0)

def boundedEq (B : Nat × Nat) (q : equation) : Bool :=
  decide (posToNat q.ereg ≤ B.1) && decide (locOfsBound q.eloc ≤ B.2)

/-! ### The universe and the lattice-height lemma -/

def universeRegs (R : Nat) : List reg :=
  (List.range R).map (fun i => posOfNat (i + 1))

def allSlots : List slot := [Local, Incoming, Outgoing]

def allTyps : List typ := [Tint, Tfloat, Tlong, Tsingle, Tany32, Tany64]

def universeLocs (M : Nat) : List loc :=
  all_mregs.map R ++
    allSlots.flatMap (fun sl => (List.range (2 * M + 1)).flatMap (fun (i : Nat) =>
      allTyps.map (fun ty => S sl (zOfInt ((i : Int) - (M : Int))) ty)))

/-- All equations within bound `B`. Proof-only; never computed. -/
def eqUniverse (B : Nat × Nat) : List equation :=
  [Full, Low, High].flatMap (fun k => (universeRegs B.1).flatMap (fun r =>
    (universeLocs B.2).map (fun l => { ekind := k, ereg := r, eloc := l })))

theorem mem_universeRegs {R : Nat} {r : reg} (h : posToNat r ≤ R) :
    r ∈ universeRegs R := by
  unfold universeRegs
  refine List.mem_map.mpr ⟨posToNat r - 1, ?_, ?_⟩
  · have := posToNat_positive r
    simp only [List.mem_range]
    omega
  · have hp := posToNat_positive r
    have : posToNat r - 1 + 1 = posToNat r := by omega
    rw [this]; exact posOfNat_posToNat r

theorem mem_universeLocs {M : Nat} {l : loc} (h : locOfsBound l ≤ M) :
    l ∈ universeLocs M := by
  unfold universeLocs
  cases l with
  | R r =>
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨r, CompCert4Lean.X86.Machregs.all_mregs_complete r, rfl⟩)
  | S sl ofs ty =>
      apply List.mem_append_right
      simp only [locOfsBound] at h
      refine List.mem_flatMap.mpr ⟨sl, by cases sl <;> simp [allSlots], ?_⟩
      refine List.mem_flatMap.mpr ⟨(intOfZ ofs + M).toNat, ?_, ?_⟩
      · simp only [List.mem_range]
        omega
      · refine List.mem_map.mpr ⟨ty, by cases ty <;> simp [allTyps], ?_⟩
        have : (((intOfZ ofs + M).toNat : Nat) : Int) - (M : Int) = intOfZ ofs := by
          omega
        rw [this, zOfInt_intOfZ]

theorem mem_universe {B : Nat × Nat} {q : equation} (h : boundedEq B q = true) :
    q ∈ eqUniverse B := by
  unfold boundedEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, r, l⟩ := q
  unfold eqUniverse
  refine List.mem_flatMap.mpr ⟨k, by cases k <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨r, mem_universeRegs h.1, ?_⟩
  exact List.mem_map.mpr ⟨l, mem_universeLocs h.2, rfl⟩

private theorem countP_lt_countP {α : Type} (p p' : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p' x = true → p x = true) →
      ∀ x ∈ l, p x = true → p' x = false → l.countP p' < l.countP p := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
      intro hle x hx hpx hpx'
      have hle' : ∀ z ∈ l, p' z = true → p z = true :=
        fun z hz => hle z (List.mem_cons_of_mem _ hz)
      have hmono : l.countP p' ≤ l.countP p :=
        List.countP_mono_left (fun z hz hz' => hle' z hz hz')
      have hy := hle y List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.countP_cons, hpx, hpx']
        simp
        omega
      · have := ih hle' x hx hpx hpx'
        simp only [List.countP_cons]
        cases hy' : p' y <;> cases hy'' : p y <;> simp_all <;> omega

/-- Potential of a node value: decreases along every strict increase of
bounded equation sets, and from absent to present. This is the
lattice-height lemma for the analysis lattice restricted to `eqUniverse B`. -/
def eqsPot (B : Nat × Nat) : Option (res eqs) → Nat
  | none => (eqUniverse B).length + 2
  | some (Error _) => 0
  | some (OK e) => 1 + (eqUniverse B).countP (fun (q : equation) => !EqSet.mem q (eqs1 e))

theorem eqsPot_some_lt_none (B : Nat × Nat) (v : res eqs) :
    eqsPot B (some v) < eqsPot B none := by
  cases v with
  | Error _ => simp [eqsPot]
  | OK e =>
      show 1 + (eqUniverse B).countP (fun (q : equation) => !EqSet.mem q (eqs1 e)) <
        (eqUniverse B).length + 2
      have h : List.countP (α := equation) (fun (q : equation) => !EqSet.mem q (eqs1 e)) (eqUniverse B) ≤
          List.length (α := equation) (eqUniverse B) := List.countP_le_length
      omega

theorem eqsPot_grow (B : Nat × Nat) (old out : res eqs)
    (hout : ∀ e, out = OK e → ∀ q, EqSet.In q (eqs1 e) → boundedEq B q = true)
    (hbeq : analysisBeq old (analysisLub old out) = false) :
    eqsPot B (some (analysisLub old out)) < eqsPot B (some old) := by
  cases old with
  | Error m => cases out <;> simp [analysisLub, analysisBeq] at hbeq
  | OK a =>
      cases out with
      | Error m => simp [analysisLub, eqsPot]; omega
      | OK b =>
          have hb := hout b rfl
          simp only [analysisLub, analysisBeq] at hbeq ⊢
          simp only [eqsPot]
          have hne : ¬ EqSet.Equal (eqs1 a) (EqSet.union (eqs1 a) (eqs1 b)) := by
            intro heq
            have := EqSet.equal_1 _ _ heq
            simp_all
          have hex : ∃ q, EqSet.In q (eqs1 b) ∧ ¬ EqSet.In q (eqs1 a) := by
            apply Classical.byContradiction
            intro hnone
            apply hne
            intro q
            constructor
            · exact EqSet.union_2 _ _ q
            · intro hq
              rcases EqSet.union_1 _ _ q hq with hq | hq
              · exact hq
              · exact Classical.byContradiction (fun hna => hnone ⟨q, hq, hna⟩)
          obtain ⟨q, hqb, hqa⟩ := hex
          have hmem : q ∈ eqUniverse B := mem_universe (hb q hqb)
          have hlt := countP_lt_countP
            (fun (q : equation) => !EqSet.mem q (eqs1 a))
            (fun (q : equation) => !EqSet.mem q (EqSet.union (eqs1 a) (eqs1 b)))
            (eqUniverse B)
            (by
              intro x _ hx
              cases hxa : EqSet.mem x (eqs1 a) with
              | false => rfl
              | true =>
                  have := EqSet.mem_1 (EqSet.union (eqs1 a) (eqs1 b)) x
                    (EqSet.union_2 (eqs1 a) (eqs1 b) x (EqSet.mem_2 (eqs1 a) x hxa))
                  simp [this] at hx)
            q hmem
            (by
              cases hqm : EqSet.mem q (eqs1 a) with
              | false => rfl
              | true => exact absurd (EqSet.mem_2 (eqs1 a) q hqm) hqa)
            (by
              have := EqSet.mem_1 (EqSet.union (eqs1 a) (eqs1 b)) q
                (EqSet.union_3 (eqs1 a) (eqs1 b) q hqb)
              have h2 : EqSet.mem q (EqSet.union (eqs1 a) (eqs1 b)) = true := this
              simp [h2])
          omega

def Bounded (B : Nat × Nat) (e : eqs) : Prop :=
  ∀ q, EqSet.In q (eqs1 e) → boundedEq B q = true

def RegOK (B : Nat × Nat) (r : reg) : Prop := posToNat r ≤ B.1
def LocOK (B : Nat × Nat) (l : loc) : Prop := locOfsBound l ≤ B.2

theorem locOK_R (B : Nat × Nat) (m : mreg) : LocOK B (R m) := by
  simp [LocOK, locOfsBound]

theorem boundedEq_mk {B : Nat × Nat} {k : equation_kind} {r : reg} {l : loc}
    (hr : RegOK B r) (hl : LocOK B l) :
    boundedEq B { ekind := k, ereg := r, eloc := l } = true := by
  simp [boundedEq, RegOK, LocOK] at *
  exact ⟨hr, hl⟩

theorem boundedEq_reg {B : Nat × Nat} {q : equation} (h : boundedEq B q = true) :
    RegOK B q.ereg := by
  simp [boundedEq] at h; exact h.1

theorem boundedEq_loc {B : Nat × Nat} {q : equation} (h : boundedEq B q = true) :
    LocOK B q.eloc := by
  simp [boundedEq] at h; exact h.2

/-! ## Basic operations -/

theorem bounded_empty (B : Nat × Nat) : Bounded B empty_eqs := by
  intro q hq
  exact False.elim (EqSet.empty_1 q hq)

theorem bounded_add {B : Nat × Nat} {e : eqs} {q : equation}
    (he : Bounded B e) (hq : boundedEq B q = true) : Bounded B (add_equation q e) := by
  intro q' hq'
  by_cases h : q = q'
  · subst h; exact hq
  · exact he q' (EqSet.add_3 (eqs1 e) q q' h hq')

theorem bounded_remove {B : Nat × Nat} {e : eqs} {q : equation}
    (he : Bounded B e) : Bounded B (remove_equation q e) := by
  intro q' hq'
  exact he q' (EqSet.remove_3 (eqs1 e) q q' hq')

private theorem inA_of_mem {α : Type} {x : α} (l : List α) (h : x ∈ l) :
    CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList.InA Eq x l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList.InA.cons_hd _ _ rfl
      · exact CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList.InA.cons_tl _ _ (ih h)

/-- Folds over a set whose step preserves boundedness preserve boundedness. -/
theorem bounded_fold {B : Nat × Nat} (s : EqSet.t) (f : EqSet.elt → eqs → eqs)
    (hf : ∀ x a, EqSet.In x s → Bounded B a → Bounded B (f x a))
    (i : eqs) (hi : Bounded B i) : Bounded B (EqSet.fold f s i) := by
  have h1 : EqSet.fold f s i = List.foldl (fun a e => f e a) i (EqSet.elements s) :=
    EqSet.fold_1 s eqs i f
  rw [h1]; clear h1
  have hmem : ∀ x ∈ EqSet.elements s, EqSet.In x s :=
    fun x hx => EqSet.elements_2 s x (inA_of_mem _ hx)
  generalize EqSet.elements s = l at hmem
  induction l generalizing i with
  | nil => exact hi
  | cons x l ih =>
      simp only [List.foldl_cons]
      exact ih _ (hf x i (hmem x (by simp)) hi) (fun y hy => hmem y (by simp [hy]))

/-- Option-valued folds over `EqSet2` (as in `subst_loc*`). -/
theorem bounded_fold2 {B : Nat × Nat} (s : EqSet2.t)
    (g : EqSet2.elt → Option eqs → Option eqs) (hnone : ∀ x, g x none = none)
    (hf : ∀ x a a', EqSet2.In x s → Bounded B a → g x (some a) = some a' → Bounded B a')
    (i r : eqs) (hi : Bounded B i) (h : EqSet2.fold g s (some i) = some r) :
    Bounded B r := by
  have h1 : EqSet2.fold g s (some i) =
      List.foldl (fun a e => g e a) (some i) (EqSet2.elements s) :=
    EqSet2.fold_1 s (Option eqs) (some i) g
  rw [h1] at h; clear h1
  have hmem : ∀ x ∈ EqSet2.elements s, EqSet2.In x s :=
    fun x hx => EqSet2.elements_2 s x (inA_of_mem _ hx)
  generalize EqSet2.elements s = l at hmem h
  have hnil : ∀ l : List EqSet2.elt, List.foldl (fun a e => g e a) none l = none := by
    intro l; induction l with
    | nil => rfl
    | cons x _ ih' => simp only [List.foldl_cons, hnone]; exact ih'
  induction l generalizing i with
  | nil => simp at h; subst h; exact hi
  | cons x l ih =>
      simp only [List.foldl_cons] at h
      cases hfx : g x (some i) with
      | none => rw [hfx, hnil] at h; cases h
      | some a =>
          rw [hfx] at h
          exact ih a (hf x i a (hmem x (by simp)) hi hfx)
            (fun y hy => hmem y (by simp [hy])) h

private theorem in_eb_reg (r : reg) (s : EqSet.t) (x : EqSet.elt)
    (h : EqSet.In x (EqSet.elements_between (select_reg_l r) (select_reg_h r) s)) :
    EqSet.In x s :=
  CompCert4Lean.Lib.FSetAVLplus.Make.In_raw_elements_between_1 _ _ _ x s.this h

private theorem in_eb_loc (l : loc) (e : eqs) (x : EqSet2.elt)
    (h : EqSet2.In x (EqSet2.elements_between (select_loc_l l) (select_loc_h l) (eqs2 e))) :
    EqSet.In x (eqs1 e) :=
  (e.eqs_same x).mp
    (CompCert4Lean.Lib.FSetAVLplus.Make.In_raw_elements_between_1 _ _ _ x (eqs2 e).this h)

theorem bounded_subst_reg {B : Nat × Nat} {r1 r2 : reg} {e : eqs}
    (he : Bounded B e) (hr2 : RegOK B r2) : Bounded B (subst_reg r1 r2 e) := by
  unfold subst_reg
  apply bounded_fold _ _ _ e he
  intro x a hx ha
  apply bounded_add (bounded_remove ha)
  exact boundedEq_mk hr2 (boundedEq_loc (he x (in_eb_reg r1 _ x hx)))

theorem bounded_subst_reg_kind {B : Nat × Nat} {r1 r2 : reg} {k1 k2 : equation_kind}
    {e : eqs} (he : Bounded B e) (hr2 : RegOK B r2) :
    Bounded B (subst_reg_kind r1 k1 r2 k2 e) := by
  unfold subst_reg_kind
  apply bounded_fold _ _ _ e he
  intro x a hx ha
  split
  · apply bounded_add (bounded_remove ha)
    exact boundedEq_mk hr2 (boundedEq_loc (he x (in_eb_reg r1 _ x hx)))
  · exact ha

theorem bounded_subst_loc {B : Nat × Nat} {l1 l2 : loc} {e e' : eqs}
    (he : Bounded B e) (hl2 : LocOK B l2) (h : subst_loc l1 l2 e = some e') :
    Bounded B e' := by
  unfold subst_loc at h
  refine bounded_fold2 _ _ (fun _ => rfl) ?_ e e' he h
  intro x a a' hx ha hfx
  simp only at hfx
  split at hfx
  · cases hfx
    exact bounded_add (bounded_remove ha)
      (boundedEq_mk (boundedEq_reg (he x (in_eb_loc l1 e x hx))) hl2)
  · cases hfx

theorem bounded_subst_loc_part {B : Nat × Nat} {l1 l2 : loc} {k : equation_kind}
    {e e' : eqs} (he : Bounded B e) (hl2 : LocOK B l2)
    (h : subst_loc_part l1 l2 k e = some e') : Bounded B e' := by
  unfold subst_loc_part at h
  refine bounded_fold2 _ _ (fun _ => rfl) ?_ e e' he h
  intro x a a' hx ha hfx
  simp only at hfx
  split at hfx
  · split at hfx
    · cases hfx
      exact bounded_add (bounded_remove ha)
        (boundedEq_mk (boundedEq_reg (he x (in_eb_loc l1 e x hx))) hl2)
    · cases hfx
  · cases hfx

theorem bounded_subst_loc_pair {B : Nat × Nat} {l1 l2 l2' : loc}
    {e e' : eqs} (he : Bounded B e) (hl2 : LocOK B l2) (hl2' : LocOK B l2')
    (h : subst_loc_pair l1 l2 l2' e = some e') : Bounded B e' := by
  unfold subst_loc_pair at h
  refine bounded_fold2 _ _ (fun _ => rfl) ?_ e e' he h
  intro x a a' hx ha hfx
  simp only at hfx
  have hr := boundedEq_reg (he x (in_eb_loc l1 e x hx))
  split at hfx
  · split at hfx
    · cases hfx
      exact bounded_add (bounded_add (bounded_remove ha) (boundedEq_mk hr hl2'))
        (boundedEq_mk hr hl2)
    · cases hfx
  · cases hfx

/-! ## Equation-adding helpers -/

theorem bounded_track_moves {B : Nat × Nat} (env) :
    ∀ (mv : moves) (e e' : eqs), Bounded B e → (∀ l ∈ movesLocs mv, LocOK B l) →
      track_moves env mv e = some e' → Bounded B e'
  | [], e, e', he, _, h => by simp [track_moves] at h; subst h; exact he
  | .MV src dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      cases h1 : track_moves env mv e with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h; simp only at h
          have hb1 := bounded_track_moves env mv e e1 he
            (fun l hl' => hl l (by simp [movesLocs, hl'])) h1
          split at h <;> first
            | cases h
            | exact bounded_subst_loc hb1 (hl src (by simp [movesLocs])) h
  | .MVmakelong src1 src2 dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      split at h
      · cases h
      · cases h1 : track_moves env mv e with
        | none => rw [h1] at h; cases h
        | some e1 =>
            rw [h1] at h; simp only at h
            have hb1 := bounded_track_moves env mv e e1 he
              (fun l hl' => hl l (by simp [movesLocs, hl'])) h1
            split at h <;> first
              | cases h
              | exact bounded_subst_loc_pair hb1 (locOK_R B _) (locOK_R B _) h
  | .MVlowlong src dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      split at h
      · cases h
      · cases h1 : track_moves env mv e with
        | none => rw [h1] at h; cases h
        | some e1 =>
            rw [h1] at h
            exact bounded_subst_loc_part (bounded_track_moves env mv e e1 he
              (fun l hl' => hl l (by simp [movesLocs, hl'])) h1) (locOK_R B _) h
  | .MVhighlong src dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      split at h
      · cases h
      · cases h1 : track_moves env mv e with
        | none => rw [h1] at h; cases h
        | some e1 =>
            rw [h1] at h
            exact bounded_subst_loc_part (bounded_track_moves env mv e e1 he
              (fun l hl' => hl l (by simp [movesLocs, hl'])) h1) (locOK_R B _) h

theorem bounded_add_equations {B : Nat × Nat} :
    ∀ (rs : List reg) (ms : List mreg) (e e' : eqs), Bounded B e →
      (∀ r ∈ rs, RegOK B r) → add_equations rs ms e = some e' → Bounded B e'
  | [], [], e, e', he, _, h => by simp [add_equations] at h; subst h; exact he
  | r :: rs, m :: ms, e, e', he, hr, h => by
      simp only [add_equations] at h
      exact bounded_add_equations rs ms _ e'
        (bounded_add he (boundedEq_mk (hr r (by simp)) (locOK_R B m)))
        (fun r' h' => hr r' (by simp [h'])) h
  | [], _ :: _, _, _, _, _, h => by simp [add_equations] at h
  | _ :: _, [], _, _, _, _, h => by simp [add_equations] at h

theorem bounded_add_equations_args {B : Nat × Nat} :
    ∀ (rs : List reg) (tys : List typ) (ls : List (rpair loc)) (e e' : eqs),
      Bounded B e → (∀ r ∈ rs, RegOK B r) → (∀ l ∈ rpairLocs ls, LocOK B l) →
      add_equations_args rs tys ls e = some e' → Bounded B e'
  | [], [], [], e, e', he, _, _, h => by simp [add_equations_args] at h; subst h; exact he
  | r :: rs, _ :: tys, .One l :: ls, e, e', he, hr, hl, h => by
      simp only [add_equations_args] at h
      exact bounded_add_equations_args rs tys ls _ e'
        (bounded_add he (boundedEq_mk (hr r (by simp)) (hl l (by simp [rpairLocs]))))
        (fun r' h' => hr r' (by simp [h'])) (fun l' h' => hl l' (by simp [rpairLocs, h'])) h
  | r :: rs, ty :: tys, .Twolong hi lo :: ls, e, e', he, hr, hl, h => by
      cases ty <;> simp only [add_equations_args] at h
      all_goals first
        | (split at h
           · cases h
           · exact bounded_add_equations_args rs tys ls _ e'
               (bounded_add (bounded_add he (boundedEq_mk (hr r (by simp))
                 (hl hi (by simp [rpairLocs])))) (boundedEq_mk (hr r (by simp))
                 (hl lo (by simp [rpairLocs]))))
               (fun r' h' => hr r' (by simp [h']))
               (fun l' h' => hl l' (by simp [rpairLocs, h'])) h)
        | cases h
  | [], [], _ :: _, _, _, _, _, _, h => by simp [add_equations_args] at h
  | [], _ :: _, _, _, _, _, _, _, h => by
      cases ‹List (rpair loc)› <;> simp [add_equations_args] at h
  | _ :: _, [], _, _, _, _, _, _, h => by
      cases ‹List (rpair loc)› <;> simp [add_equations_args] at h
  | _ :: _, _ :: _, [], _, _, _, _, _, h => by simp [add_equations_args] at h

theorem bounded_add_equations_res {B : Nat × Nat} {r : reg} {ty : typ} {p : rpair mreg}
    {e e' : eqs} (he : Bounded B e) (hr : RegOK B r)
    (h : add_equations_res r ty p e = some e') : Bounded B e' := by
  unfold add_equations_res at h
  split at h
  · cases h; exact bounded_add he (boundedEq_mk hr (locOK_R B _))
  · split at h
    · cases h
    · cases h
      exact bounded_add (bounded_add he (boundedEq_mk hr (locOK_R B _)))
        (boundedEq_mk hr (locOK_R B _))
  · cases h

theorem bounded_remove_equations_res {B : Nat × Nat} {r : reg} {p : rpair mreg}
    {e e' : eqs} (he : Bounded B e)
    (h : remove_equations_res r p e = some e') : Bounded B e' := by
  unfold remove_equations_res at h
  split at h
  · cases h; exact bounded_remove he
  · split at h
    · cases h
    · cases h; exact bounded_remove (bounded_remove he)

theorem bounded_add_equation_ros {B : Nat × Nat} {ros : Sum reg ident}
    {ros' : Sum mreg ident} {e e' : eqs} (he : Bounded B e)
    (hr : ∀ r ∈ rosRegs ros, RegOK B r)
    (h : add_equation_ros ros ros' e = some e') : Bounded B e' := by
  unfold add_equation_ros at h
  split at h
  · cases h; exact bounded_add he (boundedEq_mk (hr _ (by simp [rosRegs])) (locOK_R B _))
  · split at h
    · cases h; exact he
    · cases h
  · cases h

theorem bounded_add_equations_builtin_arg {B : Nat × Nat} (env) :
    ∀ (a : builtin_arg reg) (a' : builtin_arg loc) (e e' : eqs), Bounded B e →
      (∀ r ∈ params_of_builtin_arg a, RegOK B r) →
      (∀ l ∈ params_of_builtin_arg a', LocOK B l) →
      add_equations_builtin_arg env a a' e = some e' → Bounded B e' := by
  intro a
  induction a with
  | BA r =>
      intro a' e e' he hr hl h
      cases a' with
      | BA l =>
          simp only [add_equations_builtin_arg] at h; cases h
          exact bounded_add he (boundedEq_mk (hr r (by simp [params_of_builtin_arg]))
            (hl l (by simp [params_of_builtin_arg])))
      | BA_splitlong hi lo =>
          cases hi <;> cases lo <;> simp only [add_equations_builtin_arg] at h
          all_goals first
            | cases h
            | (split at h
               · cases h
                 exact bounded_add (bounded_add he
                   (boundedEq_mk (hr r (by simp [params_of_builtin_arg]))
                     (hl _ (by simp [params_of_builtin_arg]))))
                   (boundedEq_mk (hr r (by simp [params_of_builtin_arg]))
                     (hl _ (by simp [params_of_builtin_arg])))
               · cases h)
      | _ => simp [add_equations_builtin_arg] at h
  | BA_splitlong hi lo ihhi ihlo =>
      intro a' e e' he hr hl h
      cases a' with
      | BA_splitlong hi' lo' =>
          simp only [add_equations_builtin_arg] at h
          cases h1 : add_equations_builtin_arg env hi hi' e with
          | none => rw [h1] at h; cases h
          | some e1 =>
              rw [h1] at h; simp only at h
              exact ihlo lo' e1 e'
                (ihhi hi' e e1 he (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                  (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h1)
                (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h
      | _ => simp [add_equations_builtin_arg] at h
  | BA_addptr a1 a2 ih1 ih2 =>
      intro a' e e' he hr hl h
      cases a' with
      | BA_addptr a1' a2' =>
          simp only [add_equations_builtin_arg] at h
          cases h1 : add_equations_builtin_arg env a1 a1' e with
          | none => rw [h1] at h; cases h
          | some e1 =>
              rw [h1] at h; simp only at h
              exact ih2 a2' e1 e'
                (ih1 a1' e e1 he (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                  (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h1)
                (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h
      | _ => simp [add_equations_builtin_arg] at h
  | _ =>
      intro a' e e' he _ _ h
      cases a' <;> simp only [add_equations_builtin_arg] at h
      all_goals first
        | cases h
        | (split at h
           · cases h; exact he
           · cases h)

theorem params_of_builtin_args_cons {A : Type} (a : builtin_arg A) (al : List (builtin_arg A)) :
    params_of_builtin_args (a :: al) = params_of_builtin_arg a ++ params_of_builtin_args al := rfl

theorem bounded_add_equations_builtin_args {B : Nat × Nat} (env) :
    ∀ (args : List (builtin_arg reg)) (args' : List (builtin_arg loc)) (e e' : eqs),
      Bounded B e → (∀ r ∈ params_of_builtin_args args, RegOK B r) →
      (∀ l ∈ params_of_builtin_args args', LocOK B l) →
      add_equations_builtin_args env args args' e = some e' → Bounded B e'
  | [], [], e, e', he, _, _, h => by
      simp [add_equations_builtin_args] at h; subst h; exact he
  | a :: args, a' :: args', e, e', he, hr, hl, h => by
      simp only [add_equations_builtin_args] at h
      cases h1 : add_equations_builtin_arg env a a' e with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h; simp only at h
          exact bounded_add_equations_builtin_args env args args' e1 e'
            (bounded_add_equations_builtin_arg env a a' e e1 he
              (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
              (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h1)
            (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
            (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h
  | [], _ :: _, _, _, _, _, _, h => by simp [add_equations_builtin_args] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [add_equations_builtin_args] at h

theorem bounded_add_equations_debug_args {B : Nat × Nat} (env) :
    ∀ (args : List (builtin_arg reg)) (args' : List (builtin_arg loc)) (e e' : eqs),
      Bounded B e → (∀ r ∈ params_of_builtin_args args, RegOK B r) →
      (∀ l ∈ params_of_builtin_args args', LocOK B l) →
      add_equations_debug_args env args args' e = some e' → Bounded B e'
  | _, [], e, e', he, _, _, h => by
      cases ‹List (builtin_arg reg)› <;> simp [add_equations_debug_args] at h <;>
        (subst h; exact he)
  | a :: args, a' :: rest, e, e', he, hr, hl, h => by
      simp only [add_equations_debug_args] at h
      cases h1 : add_equations_builtin_arg env a a' e with
      | none =>
          rw [h1] at h; simp only at h
          exact bounded_add_equations_debug_args env args (a' :: rest) e e' he
            (fun r h' => hr r (by simp [params_of_builtin_args_cons, h'])) hl h
      | some e1 =>
          rw [h1] at h; simp only at h
          exact bounded_add_equations_debug_args env args rest e1 e'
            (bounded_add_equations_builtin_arg env a a' e e1 he
              (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
              (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h1)
            (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
            (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h
  | [], _ :: _, _, _, _, _, _, h => by simp [add_equations_debug_args] at h

theorem bounded_remove_equations_builtin_res {B : Nat × Nat} {env} {res : builtin_res reg}
    {res' : builtin_res mreg} {e e' : eqs} (he : Bounded B e)
    (h : remove_equations_builtin_res env res res' e = some e') : Bounded B e' := by
  unfold remove_equations_builtin_res at h
  split at h
  · cases h; exact bounded_remove he
  · split at h
    · cases h
    · cases h; exact bounded_remove (bounded_remove he)
  · cases h; exact he
  · cases h

theorem bounded_transfer_use_def {B : Nat × Nat} {args : List reg} {res : reg}
    {args' : List mreg} {res' : mreg} {undefs : List mreg} {e e' : eqs}
    (he : Bounded B e) (hr : ∀ r ∈ args, RegOK B r)
    (h : transfer_use_def args res args' res' undefs e = some e') : Bounded B e' := by
  unfold transfer_use_def at h
  simp only at h
  split at h
  · exact bounded_add_equations args args' _ e' (bounded_remove he) hr h
  · cases h

/-! ## `transfer` preserves the universe -/

set_option hygiene false in
local macro "rok" : term => `(fun r hr' => hR r (by simp [shapeRegs, hr']))
set_option hygiene false in
local macro "lok" : term => `(fun l hl' => hL l (by simp [shapeLocs, hl']))
set_option hygiene false in
local macro "rk1" : term => `(hR _ (by simp [shapeRegs]))

theorem bounded_transfer_aux {B : Nat × Nat} (cfg : CompilerConfig) (f : RTL.function)
    (env) (sh : block_shape) (e e' : eqs) (he : Bounded B e)
    (hR : ∀ r ∈ shapeRegs sh, RegOK B r) (hL : ∀ l ∈ shapeLocs cfg sh, LocOK B l)
    (h : transfer_aux cfg f env sh e = some e') : Bounded B e' := by
  cases sh with
  | BSnop mv _ =>
      exact bounded_track_moves env mv e e' he lok h
  | BSmove src dst mv _ =>
      exact bounded_track_moves env mv _ e' (bounded_subst_reg he rk1) lok h
  | BSmakelong src1 src2 dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e'
          (bounded_subst_reg_kind (bounded_subst_reg_kind he rk1) rk1) lok h
      · cases h
  | BSlowlong src dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e' (bounded_subst_reg_kind he rk1) lok h
      · cases h
  | BShighlong src dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e' (bounded_subst_reg_kind he rk1) lok h
      · cases h
  | BSop op args res mv1 args' res' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : transfer_use_def args res args' res' (destroyed_by_op op) e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              exact bounded_track_moves env mv1 e2 e' (bounded_transfer_use_def b1 rok h2) lok h
  | BSopdead _ _ res mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv e e' he lok h
      · cases h
  | BSload chunk addr args dst mv1 args' dst' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : transfer_use_def args dst args' dst' (destroyed_by_load chunk addr) e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              exact bounded_track_moves env mv1 e2 e' (bounded_transfer_use_def b1 rok h2) lok h
  | BSload2 addr addr' args dst mv1 args1' dst1' mv2 args2' dst2' mv3 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv3 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv3 e e1 he lok h1
          split at h
          · cases h3 : add_equations args args2' (remove_equation
                { ekind := kind_second_word, ereg := dst, eloc := R dst2' } e1) with
            | none => simp [h3] at h
            | some e3 =>
                simp only [h3] at h
                have b3 := bounded_add_equations args args2' _ e3 (bounded_remove b1) rok h3
                cases h4 : track_moves env mv2 e3 with
                | none => simp [h4] at h
                | some e4 =>
                    simp only [h4] at h
                    have b4 := bounded_track_moves env mv2 e3 e4 b3 lok h4
                    split at h
                    · cases h6 : add_equations args args1' (remove_equation
                          { ekind := kind_first_word, ereg := dst, eloc := R dst1' } e4) with
                      | none => simp [h6] at h
                      | some e6 =>
                          simp only [h6] at h
                          exact bounded_track_moves env mv1 e6 e'
                            (bounded_add_equations args args1' _ e6 (bounded_remove b4) rok h6)
                            lok h
                    · cases h
          · cases h
  | BSload2_1 addr args dst mv1 args' dst' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          split at h
          · cases h3 : add_equations args args' (remove_equation
                { ekind := kind_first_word, ereg := dst, eloc := R dst' } e1) with
            | none => simp [h3] at h
            | some e3 =>
                simp only [h3] at h
                exact bounded_track_moves env mv1 e3 e'
                  (bounded_add_equations args args' _ e3 (bounded_remove b1) rok h3) lok h
          · cases h
  | BSload2_2 addr addr' args dst mv1 args' dst' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          split at h
          · cases h3 : add_equations args args' (remove_equation
                { ekind := kind_second_word, ereg := dst, eloc := R dst' } e1) with
            | none => simp [h3] at h
            | some e3 =>
                simp only [h3] at h
                exact bounded_track_moves env mv1 e3 e'
                  (bounded_add_equations args args' _ e3 (bounded_remove b1) rok h3) lok h
          · cases h
  | BSloaddead _ _ _ dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv e e' he lok h
      · cases h
  | BSstore chunk addr args src mv args' src' _ =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equations (src :: args) (src' :: args') e with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            exact bounded_track_moves env mv e1 e'
              (bounded_add_equations _ _ e e1 he rok h1) lok h
      · cases h
  | BSstore2 addr addr' args src mv1 args1' src1' mv2 args2' src2' _ =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equations args args2'
            (add_equation { ekind := kind_second_word, ereg := src, eloc := R src2' } e) with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            have b1 := bounded_add_equations args args2' _ e1
              (bounded_add he (boundedEq_mk rk1 (locOK_R B _))) rok h1
            cases h2 : track_moves env mv2 e1 with
            | none => simp [h2] at h
            | some e2 =>
                simp only [h2] at h
                have b2 := bounded_track_moves env mv2 e1 e2 b1 lok h2
                split at h
                · cases h3 : add_equations args args1'
                      (add_equation { ekind := kind_first_word, ereg := src, eloc := R src1' } e2) with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      exact bounded_track_moves env mv1 e3 e'
                        (bounded_add_equations args args1' _ e3
                          (bounded_add b2 (boundedEq_mk rk1 (locOK_R B _))) rok h3) lok h
                · cases h
      · cases h
  | BScall sg ros args res mv1 ros' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : remove_equations_res res (CompCert4Lean.X86.Conventions1.loc_result sg) e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              have b2 := bounded_remove_equations_res b1 h2
              split at h
              · cases h3 : add_equation_ros ros ros' e2 with
                | none => simp [h3] at h
                | some e3 =>
                    simp only [h3] at h
                    have b3 := bounded_add_equation_ros b2 rok h3
                    cases h4 : add_equations_args args (proj_sig_args sg)
                        (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg) e3 with
                    | none => simp [h4] at h
                    | some e4 =>
                        simp only [h4] at h
                        exact bounded_track_moves env mv1 e4 e'
                          (bounded_add_equations_args _ _ _ e3 e4 b3 rok lok h4) lok h
              · cases h
  | BStailcall sg ros args mv1 ros' =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equation_ros ros ros' empty_eqs with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            have b1 := bounded_add_equation_ros (bounded_empty B) rok h1
            cases h2 : add_equations_args args (proj_sig_args sg)
                (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg) e1 with
            | none => simp [h2] at h
            | some e2 =>
                simp only [h2] at h
                exact bounded_track_moves env mv1 e2 e'
                  (bounded_add_equations_args _ _ _ e1 e2 b1 rok lok h2) lok h
      · cases h
  | BSbuiltin ef args res mv1 args' res' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : remove_equations_builtin_res env res res' e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              have b2 := bounded_remove_equations_builtin_res b1 h2
              split at h
              · split at h
                · cases h3 : add_equations_debug_args env args args' e2 with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      exact bounded_track_moves env mv1 e3 e'
                        (bounded_add_equations_debug_args env args args' e2 e3 b2 rok lok h3)
                        lok h
                · cases h3 : add_equations_builtin_args env args args' e2 with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      exact bounded_track_moves env mv1 e3 e'
                        (bounded_add_equations_builtin_args env args args' e2 e3 b2 rok lok h3)
                        lok h
              · cases h
  | BScond cond args mv args' _ _ =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equations args args' e with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            exact bounded_track_moves env mv e1 e'
              (bounded_add_equations args args' e e1 he rok h1) lok h
      · cases h
  | BSjumptable arg mv arg' _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e'
          (bounded_add he (boundedEq_mk rk1 (locOK_R B _))) lok h
      · cases h
  | BSreturn arg mv =>
      cases arg with
      | none =>
          simp only [transfer_aux] at h
          exact bounded_track_moves env mv _ e' (bounded_empty B) lok h
      | some a =>
          simp only [transfer_aux] at h
          cases h1 : add_equations_res a (proj_sig_res f.fn_sig)
              (CompCert4Lean.X86.Conventions1.loc_result f.fn_sig) empty_eqs with
          | none => simp [h1] at h
          | some e1 =>
              simp only [h1] at h
              exact bounded_track_moves env mv e1 e'
                (bounded_add_equations_res (bounded_empty B) rk1 h1) lok h


/-! ## Every shape lies within `shapesBound` -/

private theorem foldl_max_ge {α : Type} (g : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init ≤ l.foldl (fun m y => max m (g y)) init ∧
        ∀ x ∈ l, g x ≤ l.foldl (fun m y => max m (g y)) init := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons y l ih =>
      intro init
      simp only [List.foldl_cons]
      have h := ih (max init (g y))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right _ _) h.1
      · exact h.2 x hx

theorem regsBound_ge {rs : List reg} {r : reg} (h : r ∈ rs) : posToNat r ≤ regsBound rs :=
  (foldl_max_ge (fun r : reg => posToNat r) rs 0).2 r h

theorem locsBound_ge {ls : List loc} {l : loc} (h : l ∈ ls) : locOfsBound l ≤ locsBound ls :=
  (foldl_max_ge locOfsBound ls 0).2 l h

private theorem shapesFold_ge (cfg : CompilerConfig) :
    ∀ (L : List (positive × block_shape)) (init : Nat × Nat),
      let g := fun (acc : Nat × Nat) (p : positive × block_shape) =>
        (max acc.1 (regsBound (shapeRegs p.2)), max acc.2 (locsBound (shapeLocs cfg p.2)))
      (init.1 ≤ (L.foldl g init).1 ∧ init.2 ≤ (L.foldl g init).2) ∧
        ∀ p ∈ L, regsBound (shapeRegs p.2) ≤ (L.foldl g init).1 ∧
          locsBound (shapeLocs cfg p.2) ≤ (L.foldl g init).2 := by
  intro L
  induction L with
  | nil => intro init; simp
  | cons y L ih =>
      intro init
      simp only [List.foldl_cons]
      have h := ih (max init.1 (regsBound (shapeRegs y.2)),
        max init.2 (locsBound (shapeLocs cfg y.2)))
      simp only at h
      refine ⟨⟨Nat.le_trans (Nat.le_max_left _ _) h.1.1,
        Nat.le_trans (Nat.le_max_left _ _) h.1.2⟩, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Nat.le_trans (Nat.le_max_right _ _) h.1.1,
          Nat.le_trans (Nat.le_max_right _ _) h.1.2⟩
      · exact h.2 p hp

theorem shapesBound_spec (cfg : CompilerConfig) (bsh : PTree.t block_shape)
    (pc : positive) (sh : block_shape) (h : PTree.get pc bsh = some sh) :
    (∀ r ∈ shapeRegs sh, RegOK (shapesBound cfg bsh) r) ∧
      (∀ l ∈ shapeLocs cfg sh, LocOK (shapesBound cfg bsh) l) := by
  have hmem := PTree.elements_correct_proof bsh pc h
  have hfold : shapesBound cfg bsh = (PTree.elements bsh).foldl
      (fun (acc : Nat × Nat) (p : positive × block_shape) =>
        (max acc.1 (regsBound (shapeRegs p.2)), max acc.2 (locsBound (shapeLocs cfg p.2))))
      (0, 0) := by
    unfold shapesBound
    exact PTree.fold_spec_proof _ _ bsh
  have hge := (shapesFold_ge cfg (PTree.elements bsh) (0, 0)).2 (pc, sh) hmem
  rw [← hfold] at hge
  exact ⟨fun r hr => Nat.le_trans (regsBound_ge hr) hge.1,
    fun l hl => Nat.le_trans (locsBound_ge hl) hge.2⟩

/-- The finite-universe lemma: `transfer` preserves boundedness by
`shapesBound`. -/
theorem transfer_bounded (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) (pc : positive) (e e' : eqs)
    (he : Bounded (shapesBound cfg bsh) e)
    (h : transfer cfg f env bsh pc (OK e) = OK e') :
    Bounded (shapesBound cfg bsh) e' := by
  unfold transfer at h
  cases hsh : PTree.get pc bsh with
  | none => rw [hsh] at h; cases h
  | some sh =>
      rw [hsh] at h
      simp only at h
      cases ht : transfer_aux cfg f env sh e with
      | none => rw [ht] at h; cases h
      | some e2 =>
          rw [ht] at h
          injection h with h
          subst h
          have hb := shapesBound_spec cfg bsh pc sh hsh
          exact bounded_transfer_aux cfg f env sh e e2 he hb.1 hb.2 ht

/-- Analysis values stay bounded (or become `Error`). -/
def AnalysisInv (B : Nat × Nat) (x : res eqs) : Prop :=
  ∀ e, x = OK e → Bounded B e

theorem analysisInv_lub (B : Nat × Nat) (x y : res eqs)
    (hx : AnalysisInv B x) (hy : AnalysisInv B y) : AnalysisInv B (analysisLub x y) := by
  intro e he
  cases x with
  | Error _ => simp [analysisLub] at he
  | OK a =>
      cases y with
      | Error _ => simp [analysisLub] at he
      | OK b =>
          simp only [analysisLub] at he
          injection he with he
          subst he
          intro q hq
          rcases EqSet.union_1 _ _ q hq with hq | hq
          · exact hx a rfl q hq
          · exact hy b rfl q hq

theorem analysisInv_transfer (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) (pc : positive) (x : res eqs)
    (hx : AnalysisInv (shapesBound cfg bsh) x) :
    AnalysisInv (shapesBound cfg bsh) (transfer cfg f env bsh pc x) := by
  intro e' he'
  cases x with
  | Error _ => simp [transfer] at he'
  | OK e => exact transfer_bounded cfg f env bsh pc e e' (hx e rfl) he'

def analysisPotential (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) :
    KildallWF.Potential DS.L (transfer cfg f env bsh) where
  Inv := AnalysisInv (shapesBound cfg bsh)
  inv_bot := by
    intro e he
    change OK empty_eqs = OK e at he
    cases he
    exact bounded_empty _
  inv_lub := analysisInv_lub (shapesBound cfg bsh)
  inv_transf := analysisInv_transfer cfg f env bsh
  pot := eqsPot (shapesBound cfg bsh)
  fresh := fun _ _ _ => eqsPot_some_lt_none _ _
  grow := fun n x old hx _ hbeq =>
    eqsPot_grow _ old _ (analysisInv_transfer cfg f env bsh n x hx) hbeq

/-- Fuel-free backward analysis: the same `Kildall` step iterated by
well-founded recursion. Always returns `some`; the `Option` is kept for
interface stability with `check_function` and its proof. -/
def analyze (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) : Option (PMap.t (res eqs)) :=
  some (KildallWF.Backward.fixpoint_allnodes DS.L NodeSetBackward
    bsh successors_block_shape (transfer cfg f env bsh)
    (analysisPotential cfg f env bsh) KildallWF.nodeSetBackwardSize)

theorem analyze_isSome (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) : (analyze cfg f env bsh).isSome = true := rfl

end CompCert4Lean.Backend.Allocation
