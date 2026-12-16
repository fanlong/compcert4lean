import CompCert4Lean.Allocator.Complete.EntryMoves
import CompCert4Lean.Backend.AllocationMonotone

/-!
# Tracking equations through emitted moves (completeness plan §5.6–5.8)

Completeness facts about the validator's move tracking (`track_moves`): when `subst_loc`,
`can_undef_except` and `loc_type_compat` succeed, and what equations result. A move list is
tracked equation by equation: each equation follows its location backwards through the moves
(`post`), and each step must be valid for it (`Traj`). `parmoveTrack` proves
`EntryMoves.ParmoveTrack`: for the parallel move sequentialiser this is an induction over
`parallelMoves` with the invariant `Inv` on pending moves and the trackable equations `GoodP`.
-/

namespace CompCert4Lean.Allocator.Complete.ParMoves

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs

/-! ## The validator's primitives -/

theorem loc_unconstrained_ok (l : loc) (e : eqs)
    (h : ∀ q, EqSet.In q e.eqs1 → Loc.diff l q.eloc) : loc_unconstrained l e = true := by
  unfold loc_unconstrained
  cases hm : EqSet2.mem_between (select_loc_l l) (select_loc_h l) e.eqs2
  · rfl
  · obtain ⟨q, hq, hl, hh⟩ := Lib.FSetAVLplus.Make.mem_between_1 _ _ _ _ hm
    have hd := h q ((AllocationComplete.mem2_iff q e).1 hq)
    rcases (Allocproof.select_loc_charact l q).2 hd with h' | h'
    · rw [hl] at h'; cases h'
    · rw [hh] at h'; cases h'

theorem can_undef_except_ok (l : loc) (e : eqs) :
    ∀ ml : List mreg, (∀ m ∈ ml, l = .R m ∨ ∀ q, EqSet.In q e.eqs1 → Loc.diff (.R m) q.eloc) →
      can_undef_except l ml e = true
  | [], _ => rfl
  | m :: ms, h => by
      simp only [can_undef_except, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨?_, can_undef_except_ok l e ms fun m' hm' => h m' (List.mem_cons_of_mem _ hm')⟩
      rcases h m List.mem_cons_self with h1 | h1
      · exact .inl h1
      · exact .inr (loc_unconstrained_ok _ e h1)

theorem loc_type_compat_ok (env : RTLtyping.regenv) (l : loc) (e : eqs)
    (h : ∀ q, EqSet.In q e.eqs1 →
      Loc.diff l q.eloc ∨ subtype (sel_type q.ekind (env q.ereg)) (Loc.type l) = true) :
    loc_type_compat env l e = true := by
  unfold loc_type_compat
  rw [EqSet2.for_all_between_iff_proof _ _ _ (by intro q₁ q₂ hq; subst q₂; rfl)
    (Allocproof.select_loc_l_monotone l) (Allocproof.select_loc_h_monotone l)]
  intro q hq hl hh
  rcases h q ((AllocationComplete.mem2_iff q e).1 hq) with hd | ht
  · rcases (Allocproof.select_loc_charact l q).2 hd with h' | h'
    · rw [hl] at h'; cases h'
    · rw [hh] at h'; cases h'
  · exact ht

/-- Where `subst_loc l1 l2` moves an equation's location. -/
def ren (l1 l2 l : loc) : loc := if l = l1 then l2 else l

/-- `subst_loc l1 l2` succeeds when every equation is exactly at `l1` or away from it, and moves
the equations at `l1` to `l2`. -/
theorem subst_loc_ok (l1 l2 : loc) (e : eqs)
    (h : ∀ q, EqSet.In q e.eqs1 → q.eloc = l1 ∨ Loc.diff l1 q.eloc) :
    ∃ e', subst_loc l1 l2 e = some e' ∧ ∀ q', EqSet.In q' e'.eqs1 → ∃ q, EqSet.In q e.eqs1 ∧
      q'.ekind = q.ekind ∧ q'.ereg = q.ereg ∧ q'.eloc = ren l1 l2 q.eloc := by
  let elt : EqSet2.t := EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e.eqs2
  have helt : ∀ x, EqSet2.In x elt ↔
      EqSet2.In x e.eqs2 ∧ select_loc_l l1 x = true ∧ select_loc_h l1 x = true :=
    fun x => EqSet2.elements_between_iff_proof (select_loc_l l1) (select_loc_h l1)
      (Allocproof.select_loc_l_monotone l1) (Allocproof.select_loc_h_monotone l1) x e.eqs2
  have hat : ∀ x, EqSet2.In x elt → x.eloc = l1 := by
    intro x hx
    obtain ⟨hx, hl, hh⟩ := (helt x).1 hx
    rcases h x ((AllocationComplete.mem2_iff x e).1 hx) with h1 | h1
    · exact h1
    · rcases (Allocproof.select_loc_charact l1 x).2 h1 with h' | h'
      · rw [hl] at h'; cases h'
      · rw [hh] at h'; cases h'
  let Inv : EqSet2.t → eqs → Prop := fun s a => ∀ q', EqSet.In q' a.eqs1 →
    (EqSet.In q' e.eqs1 ∧ ¬ EqSet2.In q' s) ∨
      ∃ q, EqSet2.In q s ∧ q' = { q with eloc := l2 }
  let g : EqSet2.elt → Option eqs → Option eqs := fun q out =>
    match out with
    | none => none
    | some current =>
        if decide (l1 = q.eloc) then
          some (add_equation { q with eloc := l2 } (remove_equation q current))
        else none
  let Q := fun (s : EqSet2.t) (oa : Option eqs) =>
    {_h : (∃ a, oa = some a ∧ ((∀ x, EqSet2.In x s → EqSet2.In x elt) → Inv s a)) ∨
      ¬ (∀ x, EqSet2.In x s → EqSet2.In x elt) // True}
  have hQ := Allocproof.ESP2.fold_rec_proof (A := Option eqs) (P := Q) (f := g)
    (i := some e) (s := elt)
    (by
      intro s' hs'
      exact ⟨.inl ⟨e, rfl, fun _ q' hq' => .inl ⟨hq', hs' q'⟩⟩, trivial⟩)
    (by
      intro x oa s' s'' hx hnot hadd hPa
      refine ⟨?_, trivial⟩
      by_cases hsub : ∀ y, EqSet2.In y s'' → EqSet2.In y elt
      · left
        have hsub' : ∀ y, EqSet2.In y s' → EqSet2.In y elt :=
          fun y hy => hsub y ((hadd y).2 (.inr hy))
        rcases hPa.1 with ⟨a, rfl, hinv⟩ | hn
        · have hinv := hinv hsub'
          have hxl : l1 = x.eloc := (hat x hx).symm
          refine ⟨_, by simp only [g, hxl, decide_true, ↓reduceIte]; rfl, fun _ q' hq' => ?_⟩
          by_cases hqx : q' = { x with eloc := l2 }
          · exact .inr ⟨x, (hadd x).2 (.inl rfl), hqx⟩
          · have hq'' : EqSet.In q' (remove_equation x a).eqs1 :=
              EqSet.add_3 _ _ _ (fun h => hqx h.symm) hq'
            have hne : ¬ q' = x := fun h' =>
              EqSet.remove_1 a.eqs1 x q' h'.symm hq''
            rcases hinv q' (EqSet.remove_3 _ _ _ hq'') with ⟨h1, h2⟩ | ⟨q, hq, rfl⟩
            · refine .inl ⟨h1, fun h3 => ?_⟩
              rcases (hadd q').1 h3 with h4 | h4
              · exact hne h4.symm
              · exact h2 h4
            · exact .inr ⟨q, (hadd q).2 (.inr hq), rfl⟩
        · exact absurd hsub' hn
      · exact .inr hsub)
  have hfold : EqSet2.fold g elt (some e) = subst_loc l1 l2 e := rfl
  rcases hQ.1 with ⟨a, ha, hinv⟩ | hn
  · refine ⟨a, hfold ▸ ha, fun q' hq' => ?_⟩
    rcases hinv (fun _ h => h) q' hq' with ⟨h1, h2⟩ | ⟨q, hq, rfl⟩
    · refine ⟨q', h1, rfl, rfl, ?_⟩
      have hne : q'.eloc ≠ l1 := by
        intro he
        apply h2
        refine (helt q').2 ⟨(AllocationComplete.mem2_iff q' e).2 h1, ?_⟩
        have hnd : ¬ Loc.diff l1 q'.eloc := by
          rw [he]; exact fun hd => Loc.same_not_diff l1 hd
        cases hl : select_loc_l l1 q'
        · exact absurd ((Allocproof.select_loc_charact l1 q').1 (.inl hl)) hnd
        cases hh : select_loc_h l1 q'
        · exact absurd ((Allocproof.select_loc_charact l1 q').1 (.inr hh)) hnd
        exact ⟨rfl, rfl⟩
      simp [ren, hne]
    · refine ⟨q, (AllocationComplete.mem2_iff q e).1 ((helt q).1 hq).1, rfl, rfl, ?_⟩
      simp [ren, hat q hq]
  · exact absurd (fun _ h => h) hn

/-! ## Moves, one equation at a time -/

/-- A move `s → d`, tracked backwards, is valid for an equation of type `t` at `l`: the equation
sits exactly at `d` (with a type a stack `d` can hold) or away from it, and avoids the registers
the move destroys. -/
def StepOK (s d : loc) (t : typ) (l : loc) : Prop :=
  ((l = d ∧ ∀ sl o ty, d = .S sl o ty → subtype t ty = true) ∨ Loc.diff d l) ∧
    ∀ m ∈ destroyed_by_move s d, d = .R m ∨ Loc.diff (.R m) l

/-- Where tracking backwards through `mv` moves a location. -/
def post : List move → loc → loc
  | [], l => l
  | .MV s d :: mv, l => ren d s (post mv l)
  | _ :: mv, l => post mv l

/-- Every step of `mv` is valid for an equation of type `t` at `l`. -/
def Traj : List move → typ → loc → Prop
  | [], _, _ => True
  | .MV s d :: mv, t, l => Traj mv t l ∧ StepOK s d t (post mv l)
  | _ :: _, _, _ => False

theorem track_ok (env : RTLtyping.regenv) : ∀ (mv : List move) (E : eqs),
    (∀ m ∈ mv, ∃ s d, m = .MV s d) →
    (∀ q, EqSet.In q E.eqs1 → Traj mv (sel_type q.ekind (env q.ereg)) q.eloc) →
    ∃ M, track_moves env mv E = some M ∧ ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧
      q'.ekind = q.ekind ∧ q'.ereg = q.ereg ∧ q'.eloc = post mv q.eloc
  | [], E, _, _ => ⟨E, rfl, fun q' hq' => ⟨q', hq', rfl, rfl, rfl⟩⟩
  | .MV s d :: mv, E, hmv, h => by
      obtain ⟨e1, he1, hm⟩ := track_ok env mv E (fun m hm => hmv m (List.mem_cons_of_mem _ hm))
        fun q hq => (h q hq).1
      have hstep : ∀ q', EqSet.In q' e1.eqs1 →
          StepOK s d (sel_type q'.ekind (env q'.ereg)) q'.eloc := by
        intro q' hq'
        obtain ⟨q, hq, hk, hr, hl⟩ := hm q' hq'
        rw [hk, hr, hl]; exact (h q hq).2
      have hcan : can_undef_except d (destroyed_by_move s d) e1 = true :=
        can_undef_except_ok d e1 _ fun m hm' => by
          by_cases hd : d = .R m
          · exact .inl hd
          · exact .inr fun q' hq' => ((hstep q' hq').2 m hm').resolve_left hd
      have hwt : well_typed_move env d e1 = true := by
        unfold well_typed_move
        split
        · rfl
        · rename_i sl o ty
          refine loc_type_compat_ok env _ e1 fun q' hq' => ?_
          rcases (hstep q' hq').1 with ⟨_, ht⟩ | hd
          · exact .inr (ht sl o ty rfl)
          · exact .inl hd
      obtain ⟨M, hM, hM'⟩ := subst_loc_ok d s e1 fun q' hq' =>
        ((hstep q' hq').1.imp_left fun h => h.1)
      refine ⟨M, ?_, fun q' hq' => ?_⟩
      · simp only [track_moves, he1, hcan, hwt, Bool.and_self, ↓reduceIte, hM]
      · obtain ⟨q1, hq1, hk, hr, hl⟩ := hM' q' hq'
        obtain ⟨q, hq, hk', hr', hl'⟩ := hm q1 hq1
        exact ⟨q, hq, hk.trans hk', hr.trans hr', by rw [hl, hl']; rfl⟩
  | .MVmakelong .. :: _, _, hmv, _ => by
      obtain ⟨_, _, h⟩ := hmv _ List.mem_cons_self; cases h
  | .MVlowlong .. :: _, _, hmv, _ => by
      obtain ⟨_, _, h⟩ := hmv _ List.mem_cons_self; cases h
  | .MVhighlong .. :: _, _, hmv, _ => by
      obtain ⟨_, _, h⟩ := hmv _ List.mem_cons_self; cases h

theorem post_append : ∀ (mv1 mv2 : List move) (l : loc),
    post (mv1 ++ mv2) l = post mv1 (post mv2 l)
  | [], _, _ => rfl
  | .MV s d :: mv, mv2, l => by simp only [List.cons_append, post, post_append mv mv2 l]
  | .MVmakelong .. :: mv, mv2, l => by simp only [List.cons_append, post, post_append mv mv2 l]
  | .MVlowlong .. :: mv, mv2, l => by simp only [List.cons_append, post, post_append mv mv2 l]
  | .MVhighlong .. :: mv, mv2, l => by simp only [List.cons_append, post, post_append mv mv2 l]

/-! ## Emitted code and its moves -/

/-- `code` is read by `extract_moves_ext` as the moves `mv`, in execution order. -/
def Ext (code : List LTL.instruction) (mv : List move) : Prop :=
  ∀ (accu : List move) (rest : List LTL.instruction),
    extract_moves_ext accu (code ++ rest) = extract_moves_ext (mv.reverse ++ accu) rest

theorem Ext.nil : Ext [] [] := fun _ _ => rfl

theorem Ext.append {c1 c2 : List LTL.instruction} {m1 m2 : List move} (h1 : Ext c1 m1)
    (h2 : Ext c2 m2) : Ext (c1 ++ c2) (m1 ++ m2) := fun accu rest => by
  rw [List.append_assoc, h1, h2, List.reverse_append, List.append_assoc]

theorem Ext.getstack (sl o ty d) : Ext [.Lgetstack sl o ty d] [.MV (.S sl o ty) (.R d)] :=
  fun _ _ => by simp [extract_moves_ext]

theorem Ext.setstack (s sl o ty) : Ext [.Lsetstack s sl o ty] [.MV (.R s) (.S sl o ty)] :=
  fun _ _ => by simp [extract_moves_ext]

theorem Ext.omove (s d) : Ext [.Lop .Omove [s] d] [.MV (.R s) (.R d)] :=
  fun _ _ => by simp [extract_moves_ext, classify_operation]

def AllMV (mv : List move) : Prop := ∀ m ∈ mv, ∃ s d, m = .MV s d

theorem traj_append (t : typ) : ∀ (m1 m2 : List move) (l : loc),
    Traj (m1 ++ m2) t l ↔ Traj m2 t l ∧ Traj m1 t (post m2 l)
  | [], m2, l => by simp [Traj]
  | .MV s d :: m1, m2, l => by
      simp only [List.cons_append, Traj, traj_append t m1 m2 l, post_append, and_assoc]
  | .MVmakelong .. :: m1, m2, l => by simp [Traj]
  | .MVlowlong .. :: m1, m2, l => by simp [Traj]
  | .MVhighlong .. :: m1, m2, l => by simp [Traj]

theorem locEqual_eq {a b : loc} : locEqual a b = true ↔ a = b := by
  unfold locEqual
  cases Loc.eq a b <;> simp_all

theorem emitMove_spec {s d : loc} {c : List LTL.instruction} (h : emitMove s d = .ok c) :
    (s = d ∧ c = []) ∨ Ext c [.MV s d] := by
  unfold emitMove at h
  split at h
  · rename_i he; cases h; exact .inl ⟨locEqual_eq.mp he, rfl⟩
  · right
    split at h <;> cases h
    · exact Ext.omove _ _
    · exact Ext.setstack _ _ _ _
    · exact Ext.getstack _ _ _ _

theorem emitParallelCopy_spec {s d : loc} {it ft : mreg} {c : List LTL.instruction}
    (h : emitParallelCopy s d it ft = .ok c) :
    (s = d ∧ c = []) ∨ ((∀ sl o ty sl' o' ty', ¬ (s = .S sl o ty ∧ d = .S sl' o' ty')) ∧
      Ext c [.MV s d]) ∨
    ((∃ sl o ty sl' o' ty', s = .S sl o ty ∧ d = .S sl' o' ty') ∧
      Ext c [.MV s (.R (copyTemp s d it ft)), .MV (.R (copyTemp s d it ft)) d]) := by
  unfold emitParallelCopy at h
  split at h
  · rename_i he; cases h; exact .inl ⟨locEqual_eq.mp he, rfl⟩
  next hne =>
    split at h
    · cases h
      refine .inr (.inr ⟨⟨_, _, _, _, _, _, rfl, rfl⟩, ?_⟩)
      exact (Ext.getstack _ _ _ _).append (Ext.setstack _ _ _ _)
    · rename_i hns
      rcases emitMove_spec h with ⟨he, _⟩ | he
      · exact absurd (locEqual_eq.mpr he) hne
      · exact .inr (.inl ⟨fun sl o ty sl' o' ty' ⟨h1, h2⟩ => hns sl o ty sl' o' ty' h1 h2, he⟩)

/-! ## Pending moves -/

abbrev Mv := List (loc × loc)

/-- The source a pending parallel move stores into `l`. -/
def parPreP (P : Mv) (l : loc) : loc :=
  match P.find? (fun p => locEqual p.2 l) with
  | some p => p.1
  | none => l

/-- Pending destinations are pairwise disjoint. -/
def DistinctD (P : Mv) : Prop := P.Pairwise fun a b => Loc.diff a.2 b.2

theorem DistinctD.get {P : Mv} (h : DistinctD P) {i k : Nat} (hi : i < P.length)
    (hk : k < P.length) (hne : i ≠ k) : Loc.diff P[i].2 P[k].2 := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp i k hi hk hlt
  · exact Loc.diff_sym _ _ (hp k i hk hi hlt)

theorem DistinctD.sub {P Q : Mv} (h : DistinctD P) (hs : Q.Sublist P) : DistinctD Q :=
  List.Pairwise.sublist hs h

theorem diff_ne {a b : loc} (h : Loc.diff a b) : a ≠ b := fun he => by
  subst he; exact Loc.same_not_diff a h

theorem parPreP_none {P : Mv} {l : loc} (h : ∀ p ∈ P, Loc.diff l p.2) : parPreP P l = l := by
  unfold parPreP
  rw [(List.find?_eq_none.mpr fun p hp he => diff_ne (h p hp) (locEqual_eq.mp he).symm)]

theorem parPreP_get {P : Mv} (hd : DistinctD P) (i : Nat) (hi : i < P.length) :
    parPreP P P[i].2 = P[i].1 := by
  unfold parPreP
  cases hf : P.find? (fun p => locEqual p.2 P[i].2) with
  | none => exact absurd (locEqual_eq.mpr rfl) (List.find?_eq_none.mp hf _ (List.getElem_mem hi))
  | some p =>
      obtain ⟨hp, k, hk, rfl, -⟩ := List.find?_eq_some_iff_getElem.mp hf
      by_cases hki : k = i
      · subst hki; rfl
      · exact absurd (locEqual_eq.mp hp) (diff_ne (hd.get hk hi hki))

theorem mem_iff_get {P : Mv} {p : loc × loc} : p ∈ P ↔ ∃ i, ∃ h : i < P.length, P[i] = p :=
  List.mem_iff_getElem

theorem parPreP_mem {P : Mv} (hd : DistinctD P) {p : loc × loc} (hp : p ∈ P) :
    parPreP P p.2 = p.1 := by
  obtain ⟨i, hi, rfl⟩ := mem_iff_get.mp hp
  exact parPreP_get hd i hi

/-! ## No ready move with an incoming source -/

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ a ∈ l1, a ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hn, hs => by
      have ha := hs a List.mem_cons_self
      have hn' := List.nodup_cons.mp hn
      have := nodup_length_le (l2 := l2.erase a) hn'.2 fun b hb =>
        (List.mem_erase_of_ne (fun (he : b = a) => hn'.1 (he ▸ hb))).mpr (hs b (List.mem_cons_of_mem _ hb))
      rw [List.length_erase_of_mem ha] at this
      have : 0 < l2.length := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

def IsReg (l : loc) : Bool := match l with | .R _ => true | _ => false

/-- The entry's shape: sources are registers or incoming slots, destinations registers or
local slots. -/
def ShapeP (P : Mv) : Prop :=
  ∀ p ∈ P, ((∃ m, p.1 = .R m) ∨ ∃ o t, p.1 = .S .Incoming o t) ∧
    ((∃ m, p.2 = .R m) ∨ ∃ o t, p.2 = .S .Local o t)

def IncP (P : Mv) : Prop := ∃ p ∈ P, ∃ o t, p.1 = .S .Incoming o t

theorem ready_of_inc {P : Mv} (hd : DistinctD P) (hs : ShapeP P) (hi : IncP P)
    (hn : ∀ p ∈ P, ∃ q ∈ P, ¬ Loc.diff p.2 q.1) : False := by
  have hreg : ∀ p ∈ P, p.2 ∈ (P.map Prod.fst).filter IsReg := by
    intro p hp
    obtain ⟨q, hq, hov⟩ := hn p hp
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · rcases (hs p hp).2 with ⟨m, hm⟩ | ⟨o, t, ho⟩ <;> rcases (hs q hq).1 with ⟨m', hm'⟩ | ⟨o', t', ho'⟩
      · rw [hm]; rw [hm', hm] at hov
        have : m = m' := Classical.byContradiction fun hne => hov hne
        subst this; exact List.mem_map.mpr ⟨q, hq, hm'⟩
      · rw [hm, ho'] at hov; exact absurd trivial hov
      · rw [ho, hm'] at hov; exact absurd trivial hov
      · rw [ho, ho'] at hov; exact absurd (.inl (by simp)) hov
    · rcases (hs p hp).2 with ⟨m, hm⟩ | ⟨o, t, ho⟩
      · rw [hm]; rfl
      · rcases (hs q hq).1 with ⟨m', hm'⟩ | ⟨o', t', ho'⟩
        · rw [ho, hm'] at hov; exact absurd trivial hov
        · rw [ho, ho'] at hov; exact absurd (.inl (by simp)) hov
  have hnd : (P.map Prod.snd).Nodup :=
    (List.pairwise_map.mpr hd).imp fun h => diff_ne h
  have h1 := nodup_length_le hnd fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hreg p hp
  obtain ⟨p, hp, o, t, ho⟩ := hi
  have h2 : ((P.map Prod.fst).filter IsReg).length < (P.map Prod.fst).length :=
    List.length_filter_lt_length_iff_exists.mpr
      ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, by rw [ho]; simp [IsReg]⟩
  simp only [List.length_map] at h1 h2
  omega


/-! ## Scratch locations -/


/-- `l` is away from every local slot at or above word `n`. -/
def BelowSlot (n : Nat) (l : loc) : Prop :=
  ∀ ofs ty, (n : Int) ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs → Loc.diff l (.S .Local ofs ty)

theorem BelowSlot.mono {n n' : Nat} {l : loc} (h : BelowSlot n l) (hn : n ≤ n') : BelowSlot n' l :=
  fun ofs ty ho => h ofs ty (by omega)

theorem intOfZ_ofNat (f : Nat) : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat f) = (f : Int) := by
  simp only [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat, CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]; rfl

/-- The local slot at word `f` is away from anything below `f`. -/
theorem diff_saved {n f : Nat} {l : loc} (h : BelowSlot n l) (hf : n ≤ f) (ty : typ) :
    Loc.diff l (.S .Local (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat f) ty) :=
  h _ ty (by rw [intOfZ_ofNat]; omega)

theorem saved_below (f : Nat) : BelowSlot (f + 2) (.S .Local (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat f) .Tany64) := by
  intro ofs ty ho
  right; left
  change CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat f) (Locations.typesize .Tany64)) ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs
  simp only [CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add, CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt, intOfZ_ofNat]
  have : CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ (Locations.typesize .Tany64) = 2 := rfl
  omega

theorem subtype_any64 (t : typ) : subtype t .Tany64 = true := by cases t <;> rfl

/-- What a move may destroy. -/
theorem destroyed_cases {s d : loc} {m : mreg} (h : m ∈ destroyed_by_move s d) :
    (m = AX ∧ ∃ o t, s = .S .Incoming o t) ∨ (m = FP0 ∧ ∃ sl o ty, d = .S sl o ty) := by
  unfold destroyed_by_move at h
  split at h
  · rename_i sl o t
    cases sl <;> simp [LTL.destroyed_by_getstack, temp_for_parent_frame] at h
    exact .inl ⟨h, _, _, rfl⟩
  · rename_i ty _
    cases ty <;> simp [destroyed_by_setstack] at h <;> exact .inr ⟨h, _, _, _, rfl⟩
  · simp [destroyed_by_op] at h

def TyL (t : typ) (l : loc) : Prop := ∀ sl o ty, l = .S sl o ty → subtype t ty = true

theorem TyL.reg (t : typ) (m : mreg) : TyL t (.R m) := fun _ _ _ h => by cases h

/-- A step `s → d` at location `x`, from the location facts it needs. -/
theorem stepOK_of {s d : loc} {t : typ} {x : loc} (h1 : (x = d ∧ TyL t d) ∨ Loc.diff d x)
    (hax : (∃ o ty, s = .S .Incoming o ty) → d = .R AX ∨ Loc.diff (.R AX) x)
    (hfp : (∃ sl o ty, d = .S sl o ty) → Loc.diff (.R FP0) x) : StepOK s d t x := by
  refine ⟨h1.imp_left fun ⟨h, ht⟩ => ⟨h, ht⟩, fun m hm => ?_⟩
  rcases destroyed_cases hm with ⟨rfl, hs⟩ | ⟨rfl, hd⟩
  · exact hax hs
  · exact .inr (hfp hd)

/-! ## The invariant of `parallelMoves` -/

structure Inv (it ft : mreg) (P : Mv) (n : Nat) : Prop where
  dist : DistinctD P
  safe : ∀ p ∈ P, Loc.diff p.2 (.R it) ∧ Loc.diff p.2 (.R ft)
  fp0 : ∀ p ∈ P, Loc.diff p.1 (.R FP0) ∧ Loc.diff p.2 (.R FP0)
  below : ∀ p ∈ P, BelowSlot n p.1 ∧ BelowSlot n p.2
  inc : IncP P → ShapeP P ∧ ∀ p ∈ P, Loc.diff p.1 (.R AX) ∧ Loc.diff p.2 (.R AX) ∧
    Loc.diff p.1 (.R it) ∧ Loc.diff p.1 (.R ft)
  cit : machineClass it = 0
  cft : machineClass ft = 1
  ftfp : ft ≠ FP0

/-- What an equation away from every destination avoids. -/
def Scr (it ft : mreg) (P : Mv) (n : Nat) (l : loc) : Prop :=
  Loc.diff l (.R it) ∧ Loc.diff l (.R ft) ∧ Loc.diff l (.R FP0) ∧ BelowSlot n l ∧
    (IncP P → Loc.diff l (.R AX))

/-- An equation of type `t` at `l` that the pending moves can be tracked through. -/
def GoodP (it ft : mreg) (P : Mv) (n : Nat) (t : typ) (l : loc) : Prop :=
  (∃ p ∈ P, l = p.2 ∧ TyL t p.2 ∧ TyL t p.1) ∨ ((∀ p ∈ P, Loc.diff l p.2) ∧ Scr it ft P n l)

/-- What the code emitted for the pending moves does. -/
def Concl (it ft : mreg) (P : Mv) (n : Nat) (c : List LTL.instruction) : Prop :=
  ∃ mv, Ext c mv ∧ AllMV mv ∧ ∀ t l, GoodP it ft P n t l →
    Traj mv t l ∧ post mv l = parPreP P l

theorem AllMV.append {m1 m2 : List move} (h1 : AllMV m1) (h2 : AllMV m2) : AllMV (m1 ++ m2) :=
  fun m hm => (List.mem_append.mp hm).elim (h1 m) (h2 m)

/-- One step of `parallelMoves`: moves `mvc` take the pending moves `P` to `P'`. -/
theorem Concl.step {it ft : mreg} {P P' : Mv} {n n' : Nat} {cc c : List LTL.instruction}
    {mvc : List move} (hc : Ext cc mvc) (hmv : AllMV mvc)
    (hstep : ∀ t l, GoodP it ft P n t l → GoodP it ft P' n' t l ∧
      Traj mvc t (parPreP P' l) ∧ post mvc (parPreP P' l) = parPreP P l)
    (h : Concl it ft P' n' c) : Concl it ft P n (cc ++ c) := by
  obtain ⟨mvr, hr, hmr, hk⟩ := h
  refine ⟨mvc ++ mvr, hc.append hr, hmv.append hmr, fun t l hg => ?_⟩
  obtain ⟨hg', ht, hp⟩ := hstep t l hg
  obtain ⟨ht', hp'⟩ := hk t l hg'
  rw [traj_append, post_append, hp']
  exact ⟨⟨ht', ht⟩, hp⟩

theorem mv_one (s d : loc) : AllMV [.MV s d] := fun m hm => by
  simp only [List.mem_singleton] at hm; exact ⟨s, d, hm⟩

theorem mv_two (s d s' d' : loc) : AllMV [.MV s d, .MV s' d'] := fun m hm => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨s, d, rfl⟩
  · exact ⟨s', d', rfl⟩

theorem traj_one (s d : loc) (t : typ) (x : loc) : Traj [.MV s d] t x ↔ StepOK s d t x := by
  simp [Traj, post]

theorem traj_two (s d s' d' : loc) (t : typ) (x : loc) :
    Traj [.MV s d, .MV s' d'] t x ↔ StepOK s' d' t x ∧ StepOK s d t (ren d' s' x) := by
  simp [Traj, post]

/-! ## The moves of one step -/

def IncL (s : loc) : Prop := ∃ o ty, s = .S .Incoming o ty

theorem diff_reg_slot (m : mreg) (sl o ty) : Loc.diff (.R m) (.S sl o ty) := trivial

theorem ren_ne' {a b x : loc} (h : x ≠ a) : ren a b x = x := by simp [ren, h]

theorem one_at {s d : loc} {t : typ} (ht : TyL t d)
    (hax : IncL s → d = .R AX ∨ Loc.diff (.R AX) d) :
    Traj [.MV s d] t d ∧ post [.MV s d] d = s := by
  refine ⟨(traj_one _ _ _ _).mpr (stepOK_of (.inl ⟨rfl, ht⟩) hax ?_), by simp [post, ren]⟩
  rintro ⟨sl, o, ty, rfl⟩; trivial

theorem one_away {s d : loc} {t : typ} {x : loc} (hd : Loc.diff d x)
    (hax : IncL s → Loc.diff (.R AX) x) (hfp : Loc.diff (.R FP0) x) :
    Traj [.MV s d] t x ∧ post [.MV s d] x = x := by
  refine ⟨(traj_one _ _ _ _).mpr (stepOK_of (.inr hd) (fun h => .inr (hax h)) fun _ => hfp), ?_⟩
  simp [post, ren, (diff_ne hd).symm]

theorem two_at {s d : loc} {T : mreg} {t : typ} (ht : TyL t d) (hd : ∃ sl o ty, d = .S sl o ty) :
    Traj [.MV s (.R T), .MV (.R T) d] t d ∧ post [.MV s (.R T), .MV (.R T) d] d = s := by
  obtain ⟨sl, o, ty, rfl⟩ := hd
  refine ⟨(traj_two _ _ _ _ _ _).mpr ⟨stepOK_of (.inl ⟨rfl, ht⟩) (fun ⟨_, _, h⟩ => by cases h)
    fun _ => trivial, ?_⟩, by simp [post, ren]⟩
  simp only [ren]
  refine stepOK_of (.inl ⟨rfl, TyL.reg _ _⟩) (fun _ => ?_) fun ⟨_, _, _, h⟩ => by cases h
  by_cases h : T = AX
  · exact .inl (h ▸ rfl)
  · exact .inr fun e => h e.symm

theorem two_away {s d : loc} {T : mreg} {t : typ} {x : loc} (hd : Loc.diff d x)
    (hT : Loc.diff (.R T) x) (hax : IncL s → Loc.diff (.R AX) x) (hfp : Loc.diff (.R FP0) x) :
    Traj [.MV s (.R T), .MV (.R T) d] t x ∧ post [.MV s (.R T), .MV (.R T) d] x = x := by
  have h1 : ren d (.R T) x = x := by simp [ren, (diff_ne hd).symm]
  refine ⟨(traj_two _ _ _ _ _ _).mpr ⟨stepOK_of (.inr hd) (fun ⟨_, _, h⟩ => by cases h)
    fun _ => hfp, ?_⟩, ?_⟩
  · rw [h1]; exact stepOK_of (.inr hT) (fun h => .inr (hax h)) fun ⟨_, _, _, h⟩ => by cases h
  · simp only [post]; rw [h1]; exact ren_ne' (diff_ne hT).symm

/-- The save of the temporary `T` into the fresh slot `sv`. -/
theorem save_at {T : mreg} {sv : loc} {t : typ} (hsv : ∃ o, sv = .S .Local o .Tany64) :
    Traj [.MV (.R T) sv] t sv ∧ post [.MV (.R T) sv] sv = .R T := by
  obtain ⟨o, rfl⟩ := hsv
  exact one_at (fun _ _ _ h => by cases h; exact subtype_any64 t) fun ⟨_, _, h⟩ => by cases h

theorem save_away {T : mreg} {sv : loc} {t : typ} {x : loc} (hd : Loc.diff sv x)
    (hfp : Loc.diff (.R FP0) x) : Traj [.MV (.R T) sv] t x ∧ post [.MV (.R T) sv] x = x :=
  one_away hd (fun ⟨_, _, h⟩ => by cases h) hfp

/-- A step's moves `m1` then `m2` (`m1 ++ m2`), from what each does. -/
theorem seq_ok {m1 m2 : List move} {t : typ} {x y z : loc}
    (h2 : Traj m2 t x ∧ post m2 x = y) (h1 : Traj m1 t y ∧ post m1 y = z) :
    Traj (m1 ++ m2) t x ∧ post (m1 ++ m2) x = z := by
  rw [traj_append, post_append, h2.2]; exact ⟨⟨h2.1, h1.1⟩, h1.2⟩

/-! ## Replacing sources -/

theorem repl_eq (a b : loc) (P : Mv) :
    replaceMoveSources a b P = P.map fun p => (ren a b p.1, p.2) := by
  unfold replaceMoveSources
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨o, d⟩ := p
  by_cases h : o = a
  · simp [ren, h, locEqual_eq.mpr rfl]
  · have : locEqual o a = false := Bool.eq_false_iff.mpr fun e => h (locEqual_eq.mp e)
    simp [ren, h, this]

theorem DistinctD.repl {P : Mv} (h : DistinctD P) (a b : loc) :
    DistinctD (replaceMoveSources a b P) := by
  rw [repl_eq]; exact List.pairwise_map.mpr h

theorem mem_repl {P : Mv} {p : loc × loc} (hp : p ∈ P) (a b : loc) :
    (ren a b p.1, p.2) ∈ replaceMoveSources a b P := by
  rw [repl_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem mem_repl_inv {P : Mv} {q : loc × loc} {a b : loc} (hq : q ∈ replaceMoveSources a b P) :
    ∃ p ∈ P, q = (ren a b p.1, p.2) := by
  rw [repl_eq] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ⟨p, hp, rfl⟩

theorem ren_ne {a b x : loc} (h : x ≠ a) : ren a b x = x := by simp [ren, h]
theorem ren_self (a b : loc) : ren a b a = b := by simp [ren]

/-! ## The four steps -/

section Steps
variable {it ft : mreg}

/-- The hypothesis `Concl.step` needs. -/
def StepH (it ft : mreg) (P P' : Mv) (n n' : Nat) (mvc : List move) : Prop :=
  ∀ t l, GoodP it ft P n t l → GoodP it ft P' n' t l ∧
    Traj mvc t (parPreP P' l) ∧ post mvc (parPreP P' l) = parPreP P l

theorem diff_of_ne_reg {T : mreg} {x : loc} (h : x ≠ .R T) : Loc.diff (.R T) x := by
  cases x with
  | R m => exact fun e => h (e ▸ rfl)
  | S => trivial

theorem temp_ne_fp0 {P : Mv} {n : Nat} (hI : Inv it ft P n) {T : mreg} (hT : T = it ∨ T = ft) :
    T ≠ FP0 := by
  rcases hT with rfl | rfl
  · intro h; have := hI.cit; rw [h] at this; exact absurd this (by decide)
  · exact hI.ftfp

theorem IncP.mono {P Q : Mv} (h : ∀ q ∈ Q, q ∈ P) : IncP Q → IncP P :=
  fun ⟨q, hq, ho⟩ => ⟨q, h q hq, ho⟩

theorem Inv.sub {P Q : Mv} {n : Nat} (hI : Inv it ft P n) (hs : Q.Sublist P) : Inv it ft Q n where
  dist := hI.dist.sub hs
  safe := fun q hq => hI.safe q (hs.subset hq)
  fp0 := fun q hq => hI.fp0 q (hs.subset hq)
  below := fun q hq => hI.below q (hs.subset hq)
  inc := fun hq =>
    let h := hI.inc (IncP.mono (fun q hq => hs.subset hq) hq)
    ⟨fun q hq => h.1 q (hs.subset hq), fun q hq => h.2 q (hs.subset hq)⟩
  cit := hI.cit
  cft := hI.cft
  ftfp := hI.ftfp

theorem step_ready {P : Mv} {n : Nat} (hI : Inv it ft P n) {i : Nat} (hi : i < P.length)
    (hready : ∀ p ∈ P, Loc.diff P[i].2 p.1) {T : mreg} (hT : T = it ∨ T = ft) {mvc : List move}
    (hm : (P[i].1 = P[i].2 ∧ mvc = []) ∨ mvc = [.MV P[i].1 P[i].2] ∨
      ((∃ sl o ty, P[i].2 = .S sl o ty) ∧ (∀ p ∈ P.eraseIdx i, p.1 ≠ .R T) ∧
        mvc = [.MV P[i].1 (.R T), .MV (.R T) P[i].2])) :
    StepH it ft P (P.eraseIdx i) n n mvc := by
  have hsub : ∀ q ∈ P.eraseIdx i, q ∈ P := fun q hq => (List.eraseIdx_sublist P i).subset hq
  have hE : ∀ q ∈ P.eraseIdx i, Loc.diff q.2 P[i].2 := by
    intro q hq
    obtain ⟨k, hk, hki, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hq
    exact hI.dist.get hk hi hki
  have hdE : DistinctD (P.eraseIdx i) := hI.dist.sub (List.eraseIdx_sublist P i)
  have hmem : P[i] ∈ P := List.getElem_mem hi
  intro t l hg
  rcases hg with ⟨p, hp, rfl, ht2, ht1⟩ | ⟨hall, hscr⟩
  · obtain ⟨k, hk, rfl⟩ := mem_iff_get.mp hp
    by_cases hki : k = i
    · subst hki
      have hax : IncP P → Loc.diff (.R AX) P[k].2 := fun h =>
        Loc.diff_sym _ _ ((hI.inc h).2 _ hmem).2.1
      refine ⟨.inr ⟨fun q hq => Loc.diff_sym _ _ (hE q hq),
        (hI.safe _ hmem).1, (hI.safe _ hmem).2, (hI.fp0 _ hmem).2, (hI.below _ hmem).2,
        fun h => Loc.diff_sym _ _ (hax (IncP.mono hsub h))⟩, ?_⟩
      rw [parPreP_none (fun q hq => Loc.diff_sym _ _ (hE q hq)), parPreP_get hI.dist k hk]
      rcases hm with ⟨he, rfl⟩ | rfl | ⟨hd, -, rfl⟩
      · exact ⟨trivial, he.symm⟩
      · exact one_at ht2 fun h => .inr (hax ⟨_, hmem, h⟩)
      · exact two_at ht2 hd
    · have hpE : P[k] ∈ P.eraseIdx i := List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, hki, rfl⟩
      refine ⟨.inl ⟨P[k], hpE, rfl, ht2, ht1⟩, ?_⟩
      rw [parPreP_get hI.dist k hk, parPreP_mem hdE hpE]
      have hax : IncL P[i].1 → Loc.diff (.R AX) P[k].1 := fun h =>
        Loc.diff_sym _ _ ((hI.inc ⟨_, hmem, h⟩).2 _ hp).1
      have hfp := Loc.diff_sym _ _ (hI.fp0 _ hp).1
      rcases hm with ⟨_, rfl⟩ | rfl | ⟨_, hne, rfl⟩
      · exact ⟨trivial, rfl⟩
      · exact one_away (hready _ hp) hax hfp
      · exact two_away (hready _ hp) (diff_of_ne_reg (hne _ hpE)) hax hfp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hscr
    refine ⟨.inr ⟨fun q hq => hall q (hsub q hq), h1, h2, h3, h4,
      fun h => h5 (IncP.mono hsub h)⟩, ?_⟩
    rw [parPreP_none hall, parPreP_none fun q hq => hall q (hsub q hq)]
    have hax : IncL P[i].1 → Loc.diff (.R AX) l := fun h => Loc.diff_sym _ _ (h5 ⟨_, hmem, h⟩)
    have hfp := Loc.diff_sym _ _ h3
    have hd := Loc.diff_sym _ _ (hall _ hmem)
    rcases hm with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩
    · exact ⟨trivial, rfl⟩
    · exact one_away hd hax hfp
    · refine two_away hd ?_ hax hfp
      rcases hT with rfl | rfl
      · exact Loc.diff_sym _ _ h1
      · exact Loc.diff_sym _ _ h2

end Steps

section Steps2
variable {it ft : mreg}

theorem IncP.repl {Q : Mv} {a b : loc} (hb : ¬ IncL b) (h : IncP (replaceMoveSources a b Q)) :
    IncP Q := by
  obtain ⟨q, hq, o, t, ho⟩ := h
  obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq
  refine ⟨p, hp, ?_⟩
  by_cases hpa : p.1 = a
  · simp only [hpa, ren_self] at ho; exact absurd ⟨o, t, ho⟩ hb
  · simp only [ren_ne hpa] at ho; exact ⟨o, t, ho⟩

theorem not_incL_reg (m : mreg) : ¬ IncL (.R m) := fun ⟨_, _, h⟩ => by cases h
theorem not_incL_local (o ty) : ¬ IncL (.S .Local o ty) := fun ⟨_, _, h⟩ => by cases h

/-- Pending moves with their sources replaced keep the invariant. -/
theorem Inv.repl {P : Mv} {n n' : Nat} (hI : Inv it ft P n) (hn : n ≤ n') {a b : loc}
    (hb : ¬ IncL b) (hbf : Loc.diff b (.R FP0)) (hbs : BelowSlot n' b) (hnoinc : ¬ IncP P) :
    Inv it ft (replaceMoveSources a b P) n' where
  dist := hI.dist.repl a b
  safe := fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq; exact hI.safe p hp
  fp0 := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq
    refine ⟨?_, (hI.fp0 p hp).2⟩
    by_cases h : p.1 = a
    · simp only [h, ren_self]; exact hbf
    · simp only [ren_ne h]; exact (hI.fp0 p hp).1
  below := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq
    refine ⟨?_, (hI.below p hp).2.mono hn⟩
    by_cases h : p.1 = a
    · simp only [h, ren_self]; exact hbs
    · simp only [ren_ne h]; exact (hI.below p hp).1.mono hn
  inc := fun h => absurd (IncP.repl hb h) hnoinc
  cit := hI.cit
  cft := hI.cft
  ftfp := hI.ftfp

theorem TyL.local_any64 (t : typ) (o) : TyL t (.S .Local o .Tany64) :=
  fun _ _ _ h => by cases h; exact subtype_any64 t

theorem reg_diff_fp0 {P : Mv} {n : Nat} (hI : Inv it ft P n) {T : mreg} (hT : T = it ∨ T = ft) :
    Loc.diff (.R T) (.R FP0) := temp_ne_fp0 hI hT

/-- A cycle break: `s0 → T`, with `T` free. -/
theorem step_cycle {P : Mv} {n : Nat} (hI : Inv it ft P n) (hnoinc : ¬ IncP P) {s0 : loc}
    (hs0 : ∃ q ∈ P, q.1 = s0)
    {T : mreg} (hT : T = it ∨ T = ft) (hfree : ∀ p ∈ P, p.1 ≠ .R T) :
    StepH it ft P (replaceMoveSources s0 (.R T) P) n n [.MV s0 (.R T)] ∧
      Inv it ft (replaceMoveSources s0 (.R T) P) n := by
  refine ⟨?_, hI.repl (Nat.le_refl _) (not_incL_reg T) (reg_diff_fp0 hI hT) (fun _ _ _ => trivial)
    hnoinc⟩
  have hax : ∀ x, IncL s0 → Loc.diff (.R AX) x := fun x h => absurd
    (let ⟨q, hq, he⟩ := hs0; ⟨q, hq, he ▸ h⟩) hnoinc
  intro t l hg
  rcases hg with ⟨p, hp, rfl, ht2, ht1⟩ | ⟨hall, hscr⟩
  · have hp' := mem_repl hp s0 (.R T)
    refine ⟨.inl ⟨_, hp', rfl, ht2, ?_⟩, ?_⟩
    · by_cases h : p.1 = s0
      · simp only [h, ren_self]; exact TyL.reg _ _
      · simp only [ren_ne h]; exact ht1
    · rw [parPreP_mem (hI.dist.repl _ _) hp', parPreP_mem hI.dist hp]
      by_cases h : p.1 = s0
      · simp only [h, ren_self]
        exact one_at (TyL.reg _ _) fun h' => .inr (hax _ h')
      · simp only [ren_ne h]
        exact one_away (diff_of_ne_reg (hfree p hp)) (hax _)
          (Loc.diff_sym _ _ (hI.fp0 p hp).1)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hscr
    have hall' : ∀ q ∈ replaceMoveSources s0 (.R T) P, Loc.diff l q.2 := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq; exact hall p hp
    refine ⟨.inr ⟨hall', h1, h2, h3, h4, fun h => absurd (IncP.repl (not_incL_reg T) h) hnoinc⟩,
      ?_⟩
    rw [parPreP_none hall, parPreP_none hall']
    refine one_away ?_ (hax _) (Loc.diff_sym _ _ h3)
    rcases hT with rfl | rfl
    · exact Loc.diff_sym _ _ h1
    · exact Loc.diff_sym _ _ h2

end Steps2

section Steps3
variable {it ft : mreg}

abbrev savedAt (f : Nat) : loc :=
  .S .Local (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat f) .Tany64

theorem savedAt_diff {n f : Nat} {l : loc} (h : BelowSlot n l) (hf : n ≤ f) :
    Loc.diff (savedAt f) l := Loc.diff_sym _ _ (diff_saved h hf _)

theorem save_at' {T : mreg} {t : typ} (f : Nat) :
    Traj [.MV (.R T) (savedAt f)] t (savedAt f) ∧ post [.MV (.R T) (savedAt f)] (savedAt f) = .R T :=
  save_at ⟨_, rfl⟩

/-- A cycle break that first saves the temporary `T` at `savedAt f`. -/
theorem step_cycle_save {P : Mv} {n : Nat} (hI : Inv it ft P n) (hnoinc : ¬ IncP P) {s0 : loc}
    (hs0 : ∃ q ∈ P, q.1 = s0) {T : mreg} (hT : T = it ∨ T = ft) (hs0T : s0 ≠ .R T)
    {f : Nat} (hf : n ≤ f) :
    StepH it ft P (replaceMoveSources s0 (.R T) (replaceMoveSources (.R T) (savedAt f) P)) n
      (f + 2) ([.MV (.R T) (savedAt f)] ++ [.MV s0 (.R T)]) ∧
      Inv it ft (replaceMoveSources s0 (.R T) (replaceMoveSources (.R T) (savedAt f) P)) (f + 2) := by
  have hI1 := hI.repl (a := .R T) (Nat.le_trans hf (Nat.le_add_right _ _)) (not_incL_local _ _)
    trivial (saved_below f) hnoinc
  have hnoinc1 : ¬ IncP (replaceMoveSources (.R T) (savedAt f) P) := fun h =>
    hnoinc (IncP.repl (not_incL_local _ _) h)
  refine ⟨?_, hI1.repl (Nat.le_refl _) (not_incL_reg T) (reg_diff_fp0 hI hT)
    (fun _ _ _ => trivial) hnoinc1⟩
  have hax : ∀ x, IncL s0 → Loc.diff (.R AX) x := fun x h => absurd
    (let ⟨q, hq, he⟩ := hs0; ⟨q, hq, he ▸ h⟩) hnoinc
  have hs0b : BelowSlot n s0 := let ⟨q, hq, he⟩ := hs0; he ▸ (hI.below q hq).1
  have hsv0 : savedAt f ≠ s0 := fun e => diff_ne (savedAt_diff hs0b hf) (e ▸ rfl)
  intro t l hg
  rcases hg with ⟨p, hp, rfl, ht2, ht1⟩ | ⟨hall, hscr⟩
  · have hp' := mem_repl (mem_repl hp (.R T) (savedAt f)) s0 (.R T)
    have hd' : DistinctD (replaceMoveSources s0 (.R T) (replaceMoveSources (.R T) (savedAt f) P)) :=
      (hI.dist.repl _ _).repl _ _
    have hfp := Loc.diff_sym _ _ (hI.fp0 p hp).1
    rw [parPreP_mem hd' hp', parPreP_mem hI.dist hp]
    by_cases h1 : p.1 = s0
    · have hr : ren s0 (.R T) (ren (.R T) (savedAt f) p.1) = .R T := by
        rw [h1, ren_ne hs0T, ren_self]
      refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only; rw [hr]; exact TyL.reg _ _⟩, ?_⟩
      simp only; rw [hr]
      refine seq_ok (one_at (TyL.reg _ _) fun h => .inr (hax _ h)) ?_
      rw [← h1] at hsv0 ⊢
      exact save_away (savedAt_diff (hI.below p hp).1 hf) hfp
    · by_cases h2 : p.1 = .R T
      · have hr : ren s0 (.R T) (ren (.R T) (savedAt f) p.1) = savedAt f := by
          rw [h2, ren_self, ren_ne hsv0]
        refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only; rw [hr]; exact TyL.local_any64 _ _⟩, ?_⟩
        simp only; rw [hr, h2]
        exact seq_ok (one_away trivial (hax _) trivial) (save_at' f)
      · have hr : ren s0 (.R T) (ren (.R T) (savedAt f) p.1) = p.1 := by
          rw [ren_ne h2, ren_ne h1]
        refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only; rw [hr]; exact ht1⟩, ?_⟩
        simp only; rw [hr]
        exact seq_ok (one_away (diff_of_ne_reg h2) (hax _) hfp)
          (save_away (savedAt_diff (hI.below p hp).1 hf) hfp)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hscr
    have hall' : ∀ q ∈ replaceMoveSources s0 (.R T) (replaceMoveSources (.R T) (savedAt f) P),
        Loc.diff l q.2 := fun q hq => by
      obtain ⟨p1, hp1, rfl⟩ := mem_repl_inv hq
      obtain ⟨p, hp, rfl⟩ := mem_repl_inv hp1
      exact hall p hp
    refine ⟨.inr ⟨hall', h1, h2, h3, h4.mono (Nat.le_trans hf (Nat.le_add_right _ _)),
      fun h => absurd (IncP.repl (not_incL_local _ _) (IncP.repl (not_incL_reg T) h)) hnoinc⟩, ?_⟩
    rw [parPreP_none hall, parPreP_none hall']
    have hfp := Loc.diff_sym _ _ h3
    have hTl : Loc.diff (.R T) l := by
      rcases hT with rfl | rfl
      · exact Loc.diff_sym _ _ h1
      · exact Loc.diff_sym _ _ h2
    exact seq_ok (one_away hTl (hax _) hfp) (save_away (savedAt_diff h4 hf) hfp)

/-- A ready stack-to-stack copy that first saves the temporary `T` at `savedAt f`. -/
theorem step_ready_save {P : Mv} {n : Nat} (hI : Inv it ft P n) {i : Nat} (hi : i < P.length)
    (hready : ∀ p ∈ P, Loc.diff P[i].2 p.1) {T : mreg} (hT : T = it ∨ T = ft)
    (hd : ∃ sl o ty, P[i].2 = .S sl o ty) (hs : ∃ sl o ty, P[i].1 = .S sl o ty)
    (hused : ∃ q ∈ P.eraseIdx i, q.1 = .R T) {f : Nat} (hf : n ≤ f) :
    StepH it ft P (replaceMoveSources (.R T) (savedAt f) (P.eraseIdx i)) n (f + 2)
      ([.MV (.R T) (savedAt f)] ++ [.MV P[i].1 (.R T), .MV (.R T) P[i].2]) ∧
      Inv it ft (replaceMoveSources (.R T) (savedAt f) (P.eraseIdx i)) (f + 2) := by
  have hsub : ∀ q ∈ P.eraseIdx i, q ∈ P := fun q hq => (List.eraseIdx_sublist P i).subset hq
  have hnoinc : ¬ IncP P := fun h => by
    obtain ⟨q, hq, he⟩ := hused
    have := ((hI.inc h).2 q (hsub q hq))
    rcases hT with rfl | rfl
    · exact Loc.same_not_diff _ (he ▸ this.2.2.1)
    · exact Loc.same_not_diff _ (he ▸ this.2.2.2)
  have hIE := hI.sub (List.eraseIdx_sublist P i)
  have hnoincE : ¬ IncP (P.eraseIdx i) := fun h => hnoinc (IncP.mono hsub h)
  refine ⟨?_, hIE.repl (Nat.le_trans hf (Nat.le_add_right _ _)) (not_incL_local _ _) trivial
    (saved_below f) hnoincE⟩
  have hE : ∀ q ∈ P.eraseIdx i, Loc.diff q.2 P[i].2 := by
    intro q hq
    obtain ⟨k, hk, hki, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hq
    exact hI.dist.get hk hi hki
  have hmem : P[i] ∈ P := List.getElem_mem hi
  have hax : ∀ x, IncL P[i].1 → Loc.diff (.R AX) x := fun x h => absurd ⟨_, hmem, h⟩ hnoinc
  have hdP' : DistinctD (replaceMoveSources (.R T) (savedAt f) (P.eraseIdx i)) :=
    (hI.dist.sub (List.eraseIdx_sublist P i)).repl _ _
  have hall'E : ∀ l, (∀ q ∈ P.eraseIdx i, Loc.diff l q.2) →
      ∀ q ∈ replaceMoveSources (.R T) (savedAt f) (P.eraseIdx i), Loc.diff l q.2 :=
    fun l h q hq => by obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq; exact h p hp
  have hnoinc' : ¬ IncP (replaceMoveSources (.R T) (savedAt f) (P.eraseIdx i)) := fun h =>
    hnoincE (IncP.repl (not_incL_local _ _) h)
  intro t l hg
  rcases hg with ⟨p, hp, rfl, ht2, ht1⟩ | ⟨hall, hscr⟩
  · obtain ⟨k, hk, rfl⟩ := mem_iff_get.mp hp
    by_cases hki : k = i
    · subst hki
      have hallE : ∀ q ∈ P.eraseIdx k, Loc.diff P[k].2 q.2 := fun q hq => Loc.diff_sym _ _ (hE q hq)
      refine ⟨.inr ⟨hall'E _ hallE, (hI.safe _ hmem).1, (hI.safe _ hmem).2, (hI.fp0 _ hmem).2,
        (hI.below _ hmem).2.mono (Nat.le_trans hf (Nat.le_add_right _ _)),
        fun h => absurd h hnoinc'⟩, ?_⟩
      rw [parPreP_none (hall'E _ hallE), parPreP_get hI.dist k hk]
      exact seq_ok (two_at ht2 hd)
        (save_away (savedAt_diff (hI.below _ hmem).1 hf) (Loc.diff_sym _ _ (hI.fp0 _ hmem).1))
    · have hpE : P[k] ∈ P.eraseIdx i := List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, hki, rfl⟩
      have hp' := mem_repl hpE (.R T) (savedAt f)
      rw [parPreP_get hI.dist k hk, parPreP_mem hdP' hp']
      have hfp := Loc.diff_sym _ _ (hI.fp0 _ hp).1
      by_cases h2 : P[k].1 = .R T
      · refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only [h2, ren_self]; exact TyL.local_any64 _ _⟩, ?_⟩
        simp only [h2, ren_self]
        exact seq_ok (two_away (Loc.diff_sym _ _ (savedAt_diff (hI.below _ hmem).2 hf)) trivial
          (hax _) trivial) (save_at' f)
      · refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only [ren_ne h2]; exact ht1⟩, ?_⟩
        simp only [ren_ne h2]
        exact seq_ok (two_away (hready _ hp) (diff_of_ne_reg h2) (hax _) hfp)
          (save_away (savedAt_diff (hI.below _ hp).1 hf) hfp)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hscr
    have hallE : ∀ q ∈ P.eraseIdx i, Loc.diff l q.2 := fun q hq => hall q (hsub q hq)
    refine ⟨.inr ⟨hall'E _ hallE, h1, h2, h3, h4.mono (Nat.le_trans hf (Nat.le_add_right _ _)),
      fun h => absurd h hnoinc'⟩, ?_⟩
    rw [parPreP_none hall, parPreP_none (hall'E _ hallE)]
    have hfp := Loc.diff_sym _ _ h3
    have hTl : Loc.diff (.R T) l := by
      rcases hT with rfl | rfl
      · exact Loc.diff_sym _ _ h1
      · exact Loc.diff_sym _ _ h2
    exact seq_ok (two_away (Loc.diff_sym _ _ (hall _ hmem)) hTl (hax _) hfp)
      (save_away (savedAt_diff h4 hf) hfp)

/-- Saving a pending source `T` at `savedAt f`. -/
theorem step_save {P : Mv} {n : Nat} (hI : Inv it ft P n) (hnoinc : ¬ IncP P) {T : mreg}
    {f : Nat} (hf : n ≤ f) :
    StepH it ft P (replaceMoveSources (.R T) (savedAt f) P) n (f + 2) [.MV (.R T) (savedAt f)] ∧
      Inv it ft (replaceMoveSources (.R T) (savedAt f) P) (f + 2) := by
  refine ⟨?_, hI.repl (Nat.le_trans hf (Nat.le_add_right _ _)) (not_incL_local _ _) trivial
    (saved_below f) hnoinc⟩
  have hd' : DistinctD (replaceMoveSources (.R T) (savedAt f) P) := hI.dist.repl _ _
  intro t l hg
  rcases hg with ⟨p, hp, rfl, ht2, ht1⟩ | ⟨hall, hscr⟩
  · have hp' := mem_repl hp (.R T) (savedAt f)
    have hfp := Loc.diff_sym _ _ (hI.fp0 p hp).1
    rw [parPreP_mem hd' hp', parPreP_mem hI.dist hp]
    by_cases h2 : p.1 = .R T
    · refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only [h2, ren_self]; exact TyL.local_any64 _ _⟩, ?_⟩
      simp only [h2, ren_self]
      exact save_at' f
    · refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only [ren_ne h2]; exact ht1⟩, ?_⟩
      simp only [ren_ne h2]
      exact save_away (savedAt_diff (hI.below p hp).1 hf) hfp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hscr
    have hall' : ∀ q ∈ replaceMoveSources (.R T) (savedAt f) P, Loc.diff l q.2 := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq; exact hall p hp
    refine ⟨.inr ⟨hall', h1, h2, h3, h4.mono (Nat.le_trans hf (Nat.le_add_right _ _)),
      fun h => absurd (IncP.repl (not_incL_local _ _) h) hnoinc⟩, ?_⟩
    rw [parPreP_none hall, parPreP_none hall']
    exact save_away (savedAt_diff h4 hf) (Loc.diff_sym _ _ h3)

/-- A cycle break at the slot `s0`: copied through the free temporary `T` to `savedAt f`. -/
theorem step_cycle_slot {P : Mv} {n : Nat} (hI : Inv it ft P n) (hnoinc : ¬ IncP P) {s0 : loc}
    (hs0 : ∃ q ∈ P, q.1 = s0) {T : mreg} (hT : T = it ∨ T = ft)
    (hfree : ∀ p ∈ P, p.1 ≠ .R T) {f : Nat} (hf : n ≤ f) :
    StepH it ft P (replaceMoveSources s0 (savedAt f) P) n (f + 2)
      [.MV s0 (.R T), .MV (.R T) (savedAt f)] ∧
      Inv it ft (replaceMoveSources s0 (savedAt f) P) (f + 2) := by
  refine ⟨?_, hI.repl (Nat.le_trans hf (Nat.le_add_right _ _)) (not_incL_local _ _) trivial
    (saved_below f) hnoinc⟩
  have hax : ∀ x, IncL s0 → Loc.diff (.R AX) x := fun x h => absurd
    (let ⟨q, hq, he⟩ := hs0; ⟨q, hq, he ▸ h⟩) hnoinc
  have hd' : DistinctD (replaceMoveSources s0 (savedAt f) P) := hI.dist.repl _ _
  intro t l hg
  rcases hg with ⟨p, hp, rfl, ht2, ht1⟩ | ⟨hall, hscr⟩
  · have hp' := mem_repl hp s0 (savedAt f)
    have hfp := Loc.diff_sym _ _ (hI.fp0 p hp).1
    rw [parPreP_mem hd' hp', parPreP_mem hI.dist hp]
    by_cases h1 : p.1 = s0
    · refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only [h1, ren_self]; exact TyL.local_any64 _ _⟩, ?_⟩
      simp only [h1, ren_self]
      exact two_at (TyL.local_any64 _ _) ⟨_, _, _, rfl⟩
    · refine ⟨.inl ⟨_, hp', rfl, ht2, by simp only [ren_ne h1]; exact ht1⟩, ?_⟩
      simp only [ren_ne h1]
      exact two_away (savedAt_diff (hI.below p hp).1 hf) (diff_of_ne_reg (hfree p hp)) (hax _) hfp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hscr
    have hall' : ∀ q ∈ replaceMoveSources s0 (savedAt f) P, Loc.diff l q.2 := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_repl_inv hq; exact hall p hp
    refine ⟨.inr ⟨hall', h1, h2, h3, h4.mono (Nat.le_trans hf (Nat.le_add_right _ _)),
      fun h => absurd (IncP.repl (not_incL_local _ _) h) hnoinc⟩, ?_⟩
    rw [parPreP_none hall, parPreP_none hall']
    have hTl : Loc.diff (.R T) l := by
      rcases hT with rfl | rfl
      · exact Loc.diff_sym _ _ h1
      · exact Loc.diff_sym _ _ h2
    exact two_away (savedAt_diff h4 hf) hTl (hax _) (Loc.diff_sym _ _ h3)

/-- The cycle break at a `Tany64` slot (`anySaveCode`). -/
theorem step_any {P : Mv} {n : Nat} (hI : Inv it ft P n) (hnoinc : ¬ IncP P) {s0 : loc}
    (hs0 : ∃ q ∈ P, q.1 = s0) (hsl : ∃ sl o ty, s0 = .S sl o ty) :
    Inv it ft (anyPending it s0 P n) (anyNext it P n) ∧
      ∀ c, Concl it ft (anyPending it s0 P n) (anyNext it P n) c →
        Concl it ft P n (anySaveCode it s0 P n ++ c) := by
  obtain ⟨sl, o, ty, rfl⟩ := hsl
  have hf := (freshSlot_ge P n).1
  unfold anyPending anyNext anySaveCode anySlot
  by_cases hu : anyUsed it P = true
  · simp only [hu, ite_true]
    obtain ⟨hA, hIA⟩ := step_save hI hnoinc (T := it) hf
    have hnoinc1 : ¬ IncP (replaceMoveSources (.R it) (savedAt (freshSlot P n)) P) := fun h =>
      hnoinc (IncP.repl (not_incL_local _ _) h)
    have hs1 : ∃ q ∈ replaceMoveSources (.R it) (savedAt (freshSlot P n)) P,
        q.1 = .S sl o ty := by
      obtain ⟨q, hq, he⟩ := hs0
      exact ⟨_, mem_repl hq _ _, by simp only; rw [he, ren_ne (by intro h; cases h)]⟩
    have hfree1 : ∀ p ∈ replaceMoveSources (.R it) (savedAt (freshSlot P n)) P, p.1 ≠ .R it := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_repl_inv hp
      by_cases h : q.1 = .R it
      · simp only [h, ren_self]; intro h'; cases h'
      · simp only [ren_ne h]; exact h
    obtain ⟨hB, hIB⟩ := step_cycle_slot hIA hnoinc1 hs1 (.inl rfl) hfree1 (Nat.le_refl _)
    refine ⟨hIB, fun c hc => ?_⟩
    rw [List.append_assoc]
    exact Concl.step (Ext.setstack _ _ _ _) (mv_one _ _) hA
      (Concl.step ((Ext.getstack _ _ _ _).append (Ext.setstack _ _ _ _)) (mv_two _ _ _ _) hB hc)
  · have hu' : anyUsed it P = false := by simpa using hu
    simp only [hu', Bool.false_eq_true, ite_false, Nat.add_zero, List.nil_append]
    have hfree : ∀ p ∈ P, p.1 ≠ .R it := fun p hp hpe => hu (List.any_eq_true.mpr
      ⟨p, hp, by simp only; exact locEqual_eq.mpr hpe⟩)
    obtain ⟨hB, hIB⟩ := step_cycle_slot hI hnoinc hs0 (.inl rfl) hfree hf
    exact ⟨hIB, fun c hc =>
      Concl.step ((Ext.getstack _ _ _ _).append (Ext.setstack _ _ _ _)) (mv_two _ _ _ _) hB hc⟩

end Steps3
/-! ## The sequentialiser -/

theorem concl_nil (it ft : mreg) (n : Nat) : Concl it ft [] n [] := by
  refine ⟨[], Ext.nil, ?_, fun t l hg => ⟨trivial, ?_⟩⟩
  · intro m hm; cases hm
  rcases hg with ⟨p, hp, _⟩ | _
  · cases hp
  · rfl

theorem dite_cases' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} {x : α}
    (h : dite c a b = x) : (∃ hc, a hc = x) ∨ (∃ hc, b hc = x) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rw [dif_pos hc] at h; exact h⟩
  · exact .inr ⟨hc, by rw [dif_neg hc] at h; exact h⟩

theorem both_slots {a b : loc}
    (h : (match a, b with | .S _ _ _, .S _ _ _ => true | _, _ => false) = true) :
    (∃ sl o ty, a = .S sl o ty) ∧ ∃ sl o ty, b = .S sl o ty := by
  cases a <;> cases b <;> simp_all

theorem temp_cases (s : loc) (it ft : mreg) :
    (if locationClass s == 0 then it else ft) = it ∨ (if locationClass s == 0 then it else ft) = ft := by
  split
  · exact .inl rfl
  · exact .inr rfl

theorem copyTemp_cases (s d : loc) (it ft : mreg) :
    copyTemp s d it ft = it ∨ copyTemp s d it ft = ft := by
  unfold copyTemp
  dsimp only
  split <;> split <;> simp

theorem parallelMoves_ok (it ft : mreg) (P : Mv) (n : Nat) (code : List LTL.instruction)
    (hsafe : MovesSafe it ft P) (hI : Inv it ft P n) (code' : List LTL.instruction) (n' : Nat)
    (h : parallelMoves it ft P n code hsafe = .ok (code', n')) :
    ∃ c, code' = code ++ c ∧ Concl it ft P n c := by
  rw [parallelMoves] at h
  split at h
  · rename_i hempty
    cases h
    have : P = [] := List.isEmpty_iff.mp hempty
    subst this
    exact ⟨[], (List.append_nil _).symm, concl_nil it ft n⟩
  rename_i hempty
  split at h
  · rename_i index hready
    dsimp only at h
    have hi : index < P.length := (List.findIdx?_eq_some_iff_getElem.mp hready).1
    have hrd : ∀ p ∈ P, Loc.diff P[index].2 p.1 := by
      obtain ⟨_, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hready
      intro p hp'
      exact (locDisjoint_iff _ _).mp (List.all_eq_true.mp hp p hp')
    rcases dite_cases' h with ⟨hsave, h⟩ | ⟨hsave, h⟩
    · split at h
      · cases h
      · rename_i preceding hpre
        split at h
        · cases h
        · rename_i copy hcopy
          obtain ⟨hst2, hany⟩ := Bool.and_eq_true _ _ ▸ hsave
          obtain ⟨hs, hd⟩ := both_slots hst2
          obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hany
          have hused : ∃ q ∈ P.eraseIdx index, q.1 = .R (copyTemp P[index].1 P[index].2 it ft) :=
            ⟨q, hq, locEqual_eq.mp hqe⟩
          have hf := (freshSlot_ge (P.eraseIdx index) n).1
          obtain ⟨hstep, hI'⟩ := step_ready_save hI hi hrd (copyTemp_cases _ _ it ft) hd hs hused hf
          have hpre' : Ext preceding [.MV (.R (copyTemp P[index].1 P[index].2 it ft))
              (savedAt (freshSlot (P.eraseIdx index) n))] := by
            rcases emitMove_spec hpre with ⟨he, _⟩ | he
            · cases he
            · exact he
          have hcopy' : Ext copy [.MV P[index].1 (.R (copyTemp P[index].1 P[index].2 it ft)),
              .MV (.R (copyTemp P[index].1 P[index].2 it ft)) P[index].2] := by
            rcases emitParallelCopy_spec hcopy with ⟨he, _⟩ | ⟨hn, _⟩ | ⟨_, he⟩
            · exact absurd he.symm (diff_ne (hrd _ (List.getElem_mem hi)))
            · obtain ⟨a1, a2, a3, hs'⟩ := hs; obtain ⟨b1, b2, b3, hd'⟩ := hd
              exact absurd ⟨hs', hd'⟩ (hn a1 a2 a3 b1 b2 b3)
            · exact he
          have hdec : Prod.Lex (· < ·) (· < ·)
              (blockingCount (replaceMoveSources (.R (copyTemp P[index].1 P[index].2 it ft))
                (savedAt (freshSlot (P.eraseIdx index) n)) (P.eraseIdx index)),
                (replaceMoveSources (.R (copyTemp P[index].1 P[index].2 it ft))
                (savedAt (freshSlot (P.eraseIdx index) n)) (P.eraseIdx index)).length)
              (blockingCount P, P.length) := by
            apply lex_of_le_of_lt
            · exact Nat.le_trans (blockingCount_replace_le _ _ _ (fresh_not_blocking _ _ _
                (freshSlot_ge _ _).2)) (blockingCount_eraseIdx_le _ _)
            · simp only [replaceMoveSources, List.length_map, List.length_eraseIdx_of_lt hi]
              omega
          obtain ⟨c', rfl, hc'⟩ := parallelMoves_ok it ft _ _ _ _ hI' code' n' h
          refine ⟨preceding ++ copy ++ c', by simp only [List.append_assoc], ?_⟩
          exact Concl.step (hpre'.append hcopy') ((mv_one _ _).append (mv_two _ _ _ _)) hstep hc'
    · split at h
      · cases h
      · rename_i copy hcopy
        obtain ⟨mvc, hext, hallmv, hm⟩ : ∃ mvc, Ext copy mvc ∧ AllMV mvc ∧
            ((P[index].1 = P[index].2 ∧ mvc = []) ∨ mvc = [.MV P[index].1 P[index].2] ∨
              ((∃ sl o ty, P[index].2 = .S sl o ty) ∧
                (∀ p ∈ P.eraseIdx index,
                  p.1 ≠ .R (copyTemp P[index].1 P[index].2 it ft)) ∧
                mvc = [.MV P[index].1 (.R (copyTemp P[index].1 P[index].2 it ft)),
                  .MV (.R (copyTemp P[index].1 P[index].2 it ft)) P[index].2])) := by
          rcases emitParallelCopy_spec hcopy with ⟨he, rfl⟩ | ⟨_, he⟩ | ⟨⟨a1, a2, a3, b1, b2, b3, hs', hd'⟩, he⟩
          · exact ⟨[], Ext.nil, (fun _ h => absurd h List.not_mem_nil), .inl ⟨he, rfl⟩⟩
          · exact ⟨_, he, mv_one _ _, .inr (.inl rfl)⟩
          · refine ⟨_, he, mv_two _ _ _ _, .inr (.inr ⟨⟨b1, b2, b3, hd'⟩, fun p hp hpe => hsave ?_, rfl⟩)⟩
            rw [Bool.and_eq_true]
            refine ⟨by rw [hs', hd'], List.any_eq_true.mpr ⟨p, hp, locEqual_eq.mpr hpe⟩⟩
        have hstep := step_ready hI hi hrd (copyTemp_cases _ _ it ft) hm
        have hdec : Prod.Lex (· < ·) (· < ·) (blockingCount (P.eraseIdx index), (P.eraseIdx index).length)
            (blockingCount P, P.length) := by
          apply lex_of_le_of_lt
          · exact blockingCount_eraseIdx_le _ _
          · simp only [List.length_eraseIdx_of_lt hi]; omega
        obtain ⟨c', rfl, hc'⟩ := parallelMoves_ok it ft _ _ _ _ (hI.sub (List.eraseIdx_sublist P index))
          code' n' h
        refine ⟨copy ++ c', by simp only [List.append_assoc], ?_⟩
        exact Concl.step hext hallmv hstep hc'
  · rename_i hready
    have hn : ∀ p ∈ P, ∃ q ∈ P, ¬ Loc.diff p.2 q.1 := by
      intro p hp
      have := List.findIdx?_eq_none_iff.mp hready p hp
      obtain ⟨q, hq, hd⟩ := List.all_eq_false.mp this
      exact ⟨q, hq, fun h' => hd ((locDisjoint_iff _ _).mpr h')⟩
    have hnoinc : ¬ IncP P := fun hinc => ready_of_inc hI.dist (hI.inc hinc).1 hinc hn
    split at h
    · rename_i hpick
      exact (blocking_of_not_ready P (by simpa using hempty) hready hpick).elim
    · rename_i s0 sd hpick
      have hmem := List.mem_of_find?_eq_some hpick
      have hblocks : blocksMoves P s0 = true := by simpa using List.find?_some hpick
      have hs0 : ∃ q ∈ P, q.1 = s0 := ⟨_, hmem, rfl⟩
      dsimp only at h
      rcases dite_cases' h with ⟨hany, h⟩ | ⟨hany, h⟩
      rotate_left
      · have hsl : ∃ sl o ty, s0 = .S sl o ty := by
          cases s0 with
          | R _ => simp [isAny64Slot] at hany
          | S sl o ty => exact ⟨sl, o, ty, rfl⟩
        obtain ⟨hI', hstep⟩ := step_any hI hnoinc hs0 hsl
        have hdec : Prod.Lex (· < ·) (· < ·)
            (blockingCount (anyPending it s0 P n), (anyPending it s0 P n).length)
            (blockingCount P, P.length) :=
          Prod.Lex.left _ _ (anyPending_lt _ _ _ _ _ hmem hblocks (by simpa using hany))
        obtain ⟨c', rfl, hc'⟩ := parallelMoves_ok it ft _ _ _ _ hI' code' n' h
        exact ⟨_, by simp only [List.append_assoc], hstep _ hc'⟩
      have hT := cycleTemp_cases s0 it ft
      have hs0T : s0 ≠ .R (cycleTemp s0 it ft) := fun he =>
        absurd (locEqual_eq.mpr he) (by rw [locEqual_temp_false _ _ _ hsafe _ hblocks _ hT]; simp)
      try dsimp only at h
      rcases dite_cases' h with ⟨hused, h⟩ | ⟨hused, h⟩
      · split at h
        · cases h
        · rename_i spill hspill
          split at h
          · cases h
          · rename_i copy hcopy
            have hf := (freshSlot_ge P n).1
            obtain ⟨hstep, hI'⟩ := step_cycle_save hI hnoinc hs0 hT hs0T hf
            have hspill' : Ext spill [.MV (.R (cycleTemp s0 it ft))
                (savedAt (freshSlot P n))] := by
              rcases emitMove_spec hspill with ⟨he, _⟩ | he
              · cases he
              · exact he
            have hcopy' : Ext copy [.MV s0 (.R (cycleTemp s0 it ft))] := by
              rcases emitMove_spec hcopy with ⟨he, _⟩ | he
              · exact absurd he hs0T
              · exact he
            have hdec : Prod.Lex (· < ·) (· < ·)
                (blockingCount (replaceMoveSources s0 (.R (cycleTemp s0 it ft))
                  (replaceMoveSources (.R (cycleTemp s0 it ft))
                    (savedAt (freshSlot P n)) P)),
                  (replaceMoveSources s0 (.R (cycleTemp s0 it ft))
                  (replaceMoveSources (.R (cycleTemp s0 it ft))
                    (savedAt (freshSlot P n)) P)).length)
                (blockingCount P, P.length) :=
              Prod.Lex.left _ _ (cycle_saved_lt _ _ _ hsafe _ _ hmem hblocks _ hT _
                (freshSlot_ge _ _).2 _)
            obtain ⟨c', rfl, hc'⟩ := parallelMoves_ok it ft _ _ _ _ hI' code' n' h
            refine ⟨spill ++ copy ++ c', by simp only [List.append_assoc], ?_⟩
            exact Concl.step (hspill'.append hcopy') ((mv_one _ _).append (mv_one _ _)) hstep hc'
      · split at h
        · cases h
        · rename_i copy hcopy
          have hfree : ∀ p ∈ P, p.1 ≠ .R (cycleTemp s0 it ft) :=
            fun p hp hpe => hused (List.any_eq_true.mpr ⟨p, hp, locEqual_eq.mpr hpe⟩)
          obtain ⟨hstep, hI'⟩ := step_cycle hI hnoinc hs0 hT hfree
          have hcopy' : Ext copy [.MV s0 (.R (cycleTemp s0 it ft))] := by
            rcases emitMove_spec hcopy with ⟨he, _⟩ | he
            · exact absurd he hs0T
            · exact he
          have hdec : Prod.Lex (· < ·) (· < ·)
              (blockingCount (replaceMoveSources s0 (.R (cycleTemp s0 it ft)) P),
                (replaceMoveSources s0 (.R (cycleTemp s0 it ft)) P).length)
              (blockingCount P, P.length) :=
            Prod.Lex.left _ _ (cycle_lt _ _ _ hsafe _ _ hmem hblocks _ hT)
          obtain ⟨c', rfl, hc'⟩ := parallelMoves_ok it ft _ _ _ _ hI' code' n' h
          refine ⟨copy ++ c', by simp only [List.append_assoc], ?_⟩
          exact Concl.step hcopy' (mv_one _ _) hstep hc'
termination_by (blockingCount P, P.length)
decreasing_by all_goals assumption

/-! ## The parallel move of `resolveParallelMoves` -/

/-- The moves `resolveParallelMoves` sequentialises. -/
def initMoves (srcs dsts : List loc) : Mv :=
  (srcs.zip dsts).filter fun x => !locEqual x.1 x.2

theorem initMoves_mem {srcs dsts : List loc} {p : loc × loc} (hp : p ∈ initMoves srcs dsts) :
    ∃ k, ∃ (hk : k < dsts.length) (hs : k < srcs.length), p = (srcs[k], dsts[k]) ∧ p.1 ≠ p.2 := by
  obtain ⟨hz, hne⟩ := List.mem_filter.mp hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  simp only [List.length_zip] at hk
  refine ⟨k, by omega, by omega, by simp, fun he => ?_⟩
  simp only [Bool.not_eq_true'] at hne
  rw [locEqual_eq.mpr he] at hne; cases hne

theorem initMoves_get {srcs dsts : List loc} {k : Nat} (hk : k < dsts.length)
    (hs : k < srcs.length) (hne : srcs[k] ≠ dsts[k]) : (srcs[k], dsts[k]) ∈ initMoves srcs dsts := by
  refine List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩, ?_⟩
  have : locEqual srcs[k] dsts[k] = false := Bool.eq_false_iff.mpr fun e => hne (locEqual_eq.mp e)
  simp [this]

theorem initMoves_distinct {srcs dsts : List loc} (hlen : srcs.length = dsts.length)
    (hpw : dsts.Pairwise Loc.diff) : DistinctD (initMoves srcs dsts) := by
  refine List.Pairwise.sublist List.filter_sublist ?_
  have : (srcs.zip dsts).map Prod.snd = dsts := List.map_snd_zip (by omega)
  rw [← this] at hpw
  exact List.pairwise_map.mp hpw

theorem dsts_diff {dsts : List loc} (hpw : dsts.Pairwise Loc.diff) {i k : Nat}
    (hi : i < dsts.length) (hk : k < dsts.length) (hne : i ≠ k) : Loc.diff dsts[i] dsts[k] := by
  have hp := List.pairwise_iff_getElem.mp hpw
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp i k hi hk hlt
  · exact Loc.diff_sym _ _ (hp k i hk hi hlt)

theorem parPreP_init {srcs dsts : List loc} (hlen : srcs.length = dsts.length)
    (hpw : dsts.Pairwise Loc.diff) (l : loc) :
    parPreP (initMoves srcs dsts) l = EntryMoves.parPre srcs dsts l := by
  have hd := initMoves_distinct hlen hpw
  unfold EntryMoves.parPre
  split
  · rename_i i hi
    obtain ⟨hil, hli, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have hl : dsts[i] = l := locEqual_eq.mp hli
    have his : i < srcs.length := by omega
    rw [List.getElem?_eq_getElem his, Option.getD_some]
    by_cases hne : srcs[i] = dsts[i]
    · rw [parPreP_none, ← hl, hne]
      intro p hp
      obtain ⟨k, hk, hks, rfl, hpne⟩ := initMoves_mem hp
      by_cases hki : k = i
      · subst hki; exact absurd hne hpne
      · rw [← hl]; exact dsts_diff hpw hil hk (Ne.symm hki)
    · rw [← hl]; exact parPreP_mem hd (initMoves_get hil his hne)
  · rename_i hn
    unfold parPreP
    rw [(List.find?_eq_none.mpr fun p hp he => ?_)]
    obtain ⟨k, hk, hks, rfl, -⟩ := initMoves_mem hp
    rw [List.findIdx?_eq_none_iff.mp hn _ (List.getElem_mem hk)] at he; cases he

/-- `EntryMoves.ParSafe` with `AX` avoided only when a source is an incoming slot (the only
case in which the emitted code destroys `AX`). -/
def ParSafeW (env : RTLtyping.regenv) (srcs dsts : List loc) (it ft : mreg) (slot : Nat)
    (E : eqs) : Prop :=
  ∀ q, EqSet.In q E.eqs1 →
    (∃ i, ∃ (h : i < dsts.length) (hs : i < srcs.length), q.eloc = dsts[i] ∧
        subtype (sel_type q.ekind (env q.ereg)) (Loc.type dsts[i]) = true ∧
        subtype (sel_type q.ekind (env q.ereg)) (Loc.type srcs[i]) = true) ∨
      ((∀ d ∈ dsts, Loc.diff q.eloc d) ∧ Loc.diff q.eloc (.R it) ∧ Loc.diff q.eloc (.R ft) ∧
        Loc.diff q.eloc (.R FP0) ∧
        (∀ ofs ty, (slot : Int) ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs →
          Loc.diff q.eloc (.S .Local ofs ty)) ∧
        ((∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs) → Loc.diff q.eloc (.R AX)))

theorem ParSafeW.of {env : RTLtyping.regenv} {srcs dsts : List loc} {it ft : mreg} {slot : Nat}
    {E : eqs} (h : EntryMoves.ParSafe env srcs dsts it ft slot E) :
    ParSafeW env srcs dsts it ft slot E := fun q hq => by
  rcases h q hq with h | ⟨hall, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · exact .inr ⟨hall, h1, h2, h4, h5, fun _ => h3⟩

/-- `TracksAs` for `ParSafeW` sets, with the moves' `Ext` form. -/
def TracksAsW (env : RTLtyping.regenv) (srcs dsts : List loc) (it ft : mreg) (slot : Nat)
    (code : List LTL.instruction) : Prop :=
  ∃ mv : List move, Ext code mv ∧ AllMV mv ∧
    ∀ E, ParSafeW env srcs dsts it ft slot E → ∃ M, track_moves env mv E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = EntryMoves.parPre srcs dsts q.eloc

theorem resolve_okW {env : RTLtyping.regenv} {srcs dsts : List loc} {it ft : mreg} {slot : Nat}
    {code : List LTL.instruction} {slot' : Nat}
    (hpw : dsts.Pairwise Loc.diff)
    (hfp : (∀ l ∈ srcs ++ dsts, Loc.diff l (.R FP0)) ∧ ft ≠ FP0)
    (hbelow : ∀ l ∈ srcs ++ dsts, ∀ ofs ty,
      (slot : Int) ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs →
        Loc.diff l (.S .Local ofs ty))
    (hinc : (∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs) →
      (∀ s ∈ srcs, Loc.diff s (.R AX) ∧ ((∃ m, s = .R m) ∨ ∃ ofs ty, s = .S .Incoming ofs ty)) ∧
      (∀ d ∈ dsts, Loc.diff d (.R AX) ∧ ((∃ m, d = .R m) ∨ ∃ ofs ty, d = .S .Local ofs ty)))
    (h : resolveParallelMoves srcs dsts it ft slot = .ok (code, slot')) :
    TracksAsW env srcs dsts it ft slot code := by
  unfold resolveParallelMoves at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i hlen
    split at h
    · rename_i hcls
      rcases dite_cases' h with ⟨hdis, h⟩ | ⟨_, h⟩
      · have hlen' : srcs.length = dsts.length := by simpa using hlen
        have hc : machineClass it = 0 ∧ machineClass ft = 1 := by simpa using hcls
        have hdj : ∀ l ∈ srcs ++ dsts, Loc.diff l (.R it) ∧ Loc.diff l (.R ft) := fun l hl => by
          have := List.all_eq_true.mp hdis l hl
          rw [Bool.and_eq_true] at this
          exact ⟨(locDisjoint_iff _ _).mp this.1, (locDisjoint_iff _ _).mp this.2⟩
        have hsm : ∀ p ∈ initMoves srcs dsts, p.1 ∈ srcs ++ dsts ∧ p.2 ∈ srcs ++ dsts := by
          intro p hp
          obtain ⟨k, hk, hks, rfl, -⟩ := initMoves_mem hp
          exact ⟨List.mem_append_left _ (List.getElem_mem hks),
            List.mem_append_right _ (List.getElem_mem hk)⟩
        have hsrc : ∀ p ∈ initMoves srcs dsts, p.1 ∈ srcs ∧ p.2 ∈ dsts := by
          intro p hp
          obtain ⟨k, hk, hks, rfl, -⟩ := initMoves_mem hp
          exact ⟨List.getElem_mem hks, List.getElem_mem hk⟩
        have hIncP : IncP (initMoves srcs dsts) → ∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs :=
          fun ⟨p, hp, o, t, ho⟩ => ⟨o, t, ho ▸ (hsrc p hp).1⟩
        have hI : Inv it ft (initMoves srcs dsts) slot :=
          { dist := initMoves_distinct hlen' hpw
            safe := fun p hp => hdj _ (hsm p hp).2
            fp0 := fun p hp => ⟨hfp.1 _ (hsm p hp).1, hfp.1 _ (hsm p hp).2⟩
            below := fun p hp => ⟨hbelow _ (hsm p hp).1, hbelow _ (hsm p hp).2⟩
            inc := fun hi =>
              let h' := hinc (hIncP hi)
              ⟨fun p hp => ⟨(h'.1 _ (hsrc p hp).1).2, (h'.2 _ (hsrc p hp).2).2⟩,
                fun p hp => ⟨(h'.1 _ (hsrc p hp).1).1, (h'.2 _ (hsrc p hp).2).1,
                  (hdj _ (hsm p hp).1).1, (hdj _ (hsm p hp).1).2⟩⟩
            cit := hc.1
            cft := hc.2
            ftfp := hfp.2 }
        obtain ⟨c, hcode, mv, hext, hallmv, hk⟩ := parallelMoves_ok it ft _ _ _ _ hI _ _ h
        rw [List.nil_append] at hcode
        subst hcode
        have good : ∀ E, ParSafeW env srcs dsts it ft slot E → ∀ q, EqSet.In q E.eqs1 →
            GoodP it ft (initMoves srcs dsts) slot (sel_type q.ekind (env q.ereg)) q.eloc := by
          intro E hE q hq
          rcases hE q hq with ⟨i, hi, his, heq, ht1, ht2⟩ | ⟨hall, h1, h2, h4, h5, h3⟩
          · have hmi : dsts[i] ∈ srcs ++ dsts := List.mem_append_right _ (List.getElem_mem hi)
            by_cases hne : srcs[i] = dsts[i]
            · refine .inr ⟨fun p hp => ?_, ?_⟩
              · obtain ⟨k, hk, hks, rfl, hpne⟩ := initMoves_mem hp
                by_cases hki : k = i
                · subst hki; exact absurd hne hpne
                · rw [heq]; exact dsts_diff hpw hi hk (Ne.symm hki)
              · rw [heq]
                exact ⟨(hdj _ hmi).1, (hdj _ hmi).2, hfp.1 _ hmi, hbelow _ hmi,
                  fun hi' => ((hinc (hIncP hi')).2 _ (List.getElem_mem hi)).1⟩
            · refine .inl ⟨_, initMoves_get hi his hne, heq, ?_, ?_⟩
              · intro sl o ty he; simp only at he; rw [he] at ht1; exact ht1
              · intro sl o ty he; simp only at he; rw [he] at ht2; exact ht2
          · exact .inr ⟨fun p hp => hall _ (hsrc p hp).2, h1, h2, h4, h5, fun hi' => h3 (hIncP hi')⟩
        refine ⟨mv, hext, hallmv, fun E hE => ?_⟩
        obtain ⟨M, hM, hM'⟩ := track_ok env mv E hallmv fun q hq => (hk _ _ (good E hE q hq)).1
        refine ⟨M, hM, fun q' hq' => ?_⟩
        obtain ⟨q, hq, hk1, hr, hl⟩ := hM' q' hq'
        exact ⟨q, hq, hr, hk1, by rw [hl, (hk _ _ (good E hE q hq)).2, parPreP_init hlen' hpw]⟩
      · cases h
    · cases h
  · cases h

theorem resolve_ok {env : RTLtyping.regenv} {srcs dsts : List loc} {it ft : mreg} {slot : Nat}
    {code : List LTL.instruction} {slot' : Nat}
    (hpw : dsts.Pairwise Loc.diff)
    (hfp : (∀ l ∈ srcs ++ dsts, Loc.diff l (.R FP0)) ∧ ft ≠ FP0)
    (hbelow : ∀ l ∈ srcs ++ dsts, ∀ ofs ty,
      (slot : Int) ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ ofs →
        Loc.diff l (.S .Local ofs ty))
    (hinc : (∃ ofs ty, loc.S .Incoming ofs ty ∈ srcs) →
      (∀ s ∈ srcs, Loc.diff s (.R AX) ∧ ((∃ m, s = .R m) ∨ ∃ ofs ty, s = .S .Incoming ofs ty)) ∧
      (∀ d ∈ dsts, Loc.diff d (.R AX) ∧ ((∃ m, d = .R m) ∨ ∃ ofs ty, d = .S .Local ofs ty)))
    (h : resolveParallelMoves srcs dsts it ft slot = .ok (code, slot')) :
    EntryMoves.TracksAs env srcs dsts it ft slot code := by
  obtain ⟨mv, hext, -, hk⟩ := resolve_okW (env := env) hpw hfp hbelow hinc h
  exact ⟨mv, hext, fun E hE => hk E (ParSafeW.of hE)⟩

theorem reg_eq_or_diff (m : mreg) (d : loc) : d = .R m ∨ Loc.diff (.R m) d := by
  cases d with
  | R m' => by_cases h : m' = m
            · exact .inl (h ▸ rfl)
            · exact .inr fun e => h e.symm
  | S => exact .inr trivial

/-- Tracking the single move `d := s` through a `MoveSafe` set. -/
theorem track_one {env : RTLtyping.regenv} {s d : loc} (E : eqs) (hE : EntryMoves.MoveSafe env s d E) :
    ∃ M, track_moves env [.MV s d] E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = if q.eloc = d then s else q.eloc := by
  have hst : ∀ q, EqSet.In q E.eqs1 → Traj [.MV s d] (sel_type q.ekind (env q.ereg)) q.eloc := by
    intro q hq
    refine (traj_one _ _ _ _).mpr ⟨?_, fun m _ => ?_⟩
    · rcases hE q hq with ⟨heq, ht, _⟩ | ⟨hd, _⟩
      · refine .inl ⟨heq, fun sl o ty he => ?_⟩
        rw [he] at ht; exact ht
      · exact .inr (Loc.diff_sym _ _ hd)
    · rcases hE q hq with ⟨heq, _⟩ | ⟨_, hm⟩
      · rw [heq]; exact reg_eq_or_diff m d
      · exact .inr (Loc.diff_sym _ _ (hm m ‹_›))
  obtain ⟨M, hM, hM'⟩ := track_ok env _ E (mv_one s d) hst
  refine ⟨M, hM, fun q' hq' => ?_⟩
  obtain ⟨q, hq, hk, hr, hl⟩ := hM' q' hq'
  exact ⟨q, hq, hr, hk, by rw [hl]; rfl⟩

theorem emitMove_tracks {env : RTLtyping.regenv} {s d : loc} {code : List LTL.instruction}
    (h : emitMove s d = .ok code) : EntryMoves.MoveTracks env s d code := by
  rcases emitMove_spec h with ⟨rfl, rfl⟩ | hext
  · refine ⟨[], fun _ _ => rfl, fun E _ => ⟨E, rfl, fun q' hq' => ⟨q', hq', rfl, rfl, ?_⟩⟩⟩
    split <;> simp_all
  · exact ⟨_, hext, fun E hE => track_one E hE⟩

/-- **The shared emitted-move lemma** (`EntryMoves.ParmoveTrack`). -/
theorem parmoveTrack : EntryMoves.ParmoveTrack :=
  ⟨fun _ _ _ _ _ _ _ _ hpw hfp hbelow hinc h => resolve_ok hpw hfp hbelow hinc h,
    fun _ _ _ _ h => emitMove_tracks h⟩

end CompCert4Lean.Allocator.Complete.ParMoves
