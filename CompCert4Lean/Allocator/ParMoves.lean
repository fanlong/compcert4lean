import CompCert4Lean.Allocator.EntryMoves
import CompCert4Lean.Backend.AllocationMonotone

/-!
# Tracking equations through emitted moves (completeness plan §5.6–5.8)

Completeness facts about the validator's move tracking (`track_moves`): when `subst_loc`,
`can_undef_except` and `loc_type_compat` succeed, and what equations result. A move list is
tracked equation by equation: each equation follows its location backwards through the moves
(`post`), and each step must be valid for it (`Traj`).
-/

namespace CompCert4Lean.Allocator.ParMoves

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

end CompCert4Lean.Allocator.ParMoves
