import CompCert4Lean.Allocator.Complete.ShapeKeys
import CompCert4Lean.Allocator.Complete.ParMoves

/-!
# Emitted moves track key bounds (`ShapeKeys.MoveStepFacts`)

`moveStepFacts` proves `ShapeKeys.MoveStepFacts`: the moves emitted for an XTL move, reload,
spill or parallel move turn an equation set below the key map after the instruction into one
below the key map before it, given the coloring side conditions `ShapeKeys.MoveSide`.

* `SM`, `sm_of_ext`, `extracts_of_ext`: emitted move code (`ParMoves.Ext`) is a run of single
  moves, so `extract_moves` and `extract_moves_ext` both read it as its moves (`ExtractsAs`).
* `move_core`: a single move, from `ParMoves.track_one`.
* `parmove_core`: a parallel move, from `ParMoves.resolve_okW`.
-/

namespace CompCert4Lean.Allocator.Complete.MoveStep
open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.Locations
open CompCert4Lean.Allocator.Complete.ParMoves CompCert4Lean.Allocator.Complete.ShapeKeys
open CompCert4Lean.Allocator.Complete.BudgetAnnotation CompCert4Lean.Allocator.Complete.AnnotationEdges
open CompCert4Lean.Allocator.Complete.LivenessSound (mem_addUses mem_setRemove mem_insert' mem_erase' contains_iff)
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs

/-- Code made only of single moves, read as the moves `mv`. -/
inductive SM : List LTL.instruction → List move → Prop
  | nil : SM [] []
  | gs {c mv} (sl o ty d) : SM c mv → SM (.Lgetstack sl o ty d :: c) (.MV (.S sl o ty) (.R d) :: mv)
  | ss {c mv} (s sl o ty) : SM c mv → SM (.Lsetstack s sl o ty :: c) (.MV (.R s) (.S sl o ty) :: mv)
  | op {c mv} (res arg) : SM c mv →
      SM (.Lop .Omove [arg] res :: c) (.MV (.R arg) (.R res) :: mv)

def kindArg {A : Type} {op : X86.Op.operation} {args : List A} : operation_kind op args → Option A
  | .operation_Omove a => some a
  | _ => none

def kindLong {A : Type} {op : X86.Op.operation} {args : List A} : operation_kind op args → Bool
  | .operation_other .. => false
  | .operation_Omove _ => false
  | _ => true

theorem classify_move {A : Type} {op : X86.Op.operation} {args : List A} {arg : A}
    (h : kindArg (classify_operation op args) = some arg) : op = .Omove ∧ args = [arg] := by
  revert h
  unfold classify_operation
  split <;> simp [kindArg]

theorem SM.extracts {c : List LTL.instruction} {mv : List move} (h : SM c mv) :
    ShapeKeys.ExtractsAs c mv := by
  induction h with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | gs sl o ty d _ ih =>
      intro accu rest
      obtain ⟨h1, h2⟩ := ih (.MV (.S sl o ty) (.R d) :: accu) rest
      exact ⟨by simpa [extract_moves] using h1, by simpa [extract_moves_ext] using h2⟩
  | ss s sl o ty _ ih =>
      intro accu rest
      obtain ⟨h1, h2⟩ := ih (.MV (.R s) (.S sl o ty) :: accu) rest
      exact ⟨by simpa [extract_moves] using h1, by simpa [extract_moves_ext] using h2⟩
  | op res arg _ ih =>
      intro accu rest
      obtain ⟨h1, h2⟩ := ih (.MV (.R arg) (.R res) :: accu) rest
      exact ⟨by simpa [extract_moves, X86.Op.is_move_operation] using h1,
        by simpa [extract_moves_ext, classify_operation] using h2⟩

theorem sm_of_ext : ∀ (c : List LTL.instruction) (accu L : List move),
    extract_moves_ext accu (List.append c [LTL.Lreturn]) = (L, [LTL.Lreturn]) → AllMV L →
      ∃ mv, SM c mv ∧ L = accu.reverse ++ mv
  | [], accu, L, h, _ => by
      simp only [List.append, extract_moves_ext, Prod.mk.injEq] at h
      exact ⟨[], .nil, by simp [(Prod.mk.inj h).1]⟩
  | x :: c, accu, L, h, hL => by
      cases x with
      | Lgetstack sl o ty d =>
          simp [extract_moves_ext] at h
          obtain ⟨mv, hs, rfl⟩ := sm_of_ext c _ L h hL
          exact ⟨.MV (.S sl o ty) (.R d) :: mv, .gs sl o ty d hs, by simp⟩
      | Lsetstack s sl o ty =>
          simp [extract_moves_ext] at h
          obtain ⟨mv, hs, rfl⟩ := sm_of_ext c _ L h hL
          exact ⟨.MV (.R s) (.S sl o ty) :: mv, .ss s sl o ty hs, by simp⟩
      | Lop op args res =>
          simp [extract_moves_ext] at h
          split at h
          · rename_i a _ _ _
            obtain ⟨mv, hs, rfl⟩ := sm_of_ext c _ _ h hL
            exact ⟨.MV (.R a) (.R res) :: mv, .op res a hs, by simp⟩
          all_goals first
            | (obtain ⟨mv, -, rfl⟩ := sm_of_ext c _ _ h hL
               obtain ⟨s, d, hsd⟩ := hL _ (List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self))
               cases hsd)
            | exact absurd (congrArg (fun p => p.2.length) h) (by simp)
      | _ =>
          simp [extract_moves_ext] at h
          all_goals exact absurd (congrArg (fun p => p.2.length) h) (by simp)

theorem extracts_of_ext {c : List LTL.instruction} {mv : List move} (h : Ext c mv)
    (hm : AllMV mv) : ExtractsAs c mv := by
  have h1 : extract_moves_ext [] (List.append c [LTL.Lreturn]) = (mv, [LTL.Lreturn]) := by
    have := h [] [LTL.Lreturn]
    simp only [List.append_nil] at this
    erw [this]; simp [extract_moves_ext]; rfl
  obtain ⟨mv', hs, rfl⟩ := sm_of_ext c [] mv h1 hm
  simpa using hs.extracts

theorem locOf_some {c : Coloring} {x : Nat} {l : loc} (h : c.locations[x]? = some l) :
    ColoringSound.locOf c x = l := by
  simp [ColoringSound.locOf, h]

theorem allocatedLocation_some' {c : Coloring} {x : Nat} {l : loc}
    (h : allocatedLocation c x = .ok l) : c.locations[x]? = some l ∧ ColoringSound.locOf c x = l := by
  unfold allocatedLocation at h
  split at h
  · rename_i l' hl; cases h; exact ⟨hl, locOf_some hl⟩
  · cases h

theorem eqOf_ext {q : equation} {key : Nat} {l : loc} (h1 : q.ekind = .Full)
    (h2 : q.ereg = PArith.BinPos.Pos.of_nat key) (h3 : q.eloc = l) : q = eqOf key l := by
  cases q; simp_all [eqOf]

/-- The single-move case. -/
theorem move_core (env : regenv) (t : Trace) (s d : Nat) (ls ld : loc)
    (hls : t.coloring.locations[s]? = some ls) (hld : t.coloring.locations[d]? = some ld)
    (mv : List move) (hmv : ∀ E, EntryMoves.MoveSafe env ls ld E → ∃ M, track_moves env mv E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = if q.eloc = ld then ls else q.eloc)
    (L' L : IndexSet) (hLz : ∀ z ∈ L', z ≠ d → z ∈ L) (hLs : d ∈ L' → s ∈ L)
    (K K' : Nat → List Nat) (hflow : ∀ z ∈ L', ∀ k ∈ K' z, k ∈ K (if z = d then s else z))
    (hfit' : TypeFit env t K' L') (hfit : TypeFit env t K L)
    (hside : ∀ z ∈ L', z ≠ d →
        (z = s ∧ ColoringSound.locOf t.coloring s = ColoringSound.locOf t.coloring d) ∨
        (Loc.diff (ColoringSound.locOf t.coloring z) (ColoringSound.locOf t.coloring d) ∧
          ∀ m ∈ destroyed_by_move (ColoringSound.locOf t.coloring s)
              (ColoringSound.locOf t.coloring d),
            Loc.diff (ColoringSound.locOf t.coloring z) (.R m)))
    (e : eqs) (he : Below t K' L' e) : ∃ e', track_moves env mv e = some e' ∧ Below t K L e' := by
  have hlos := locOf_some hls
  have hlod := locOf_some hld
  rw [hlos, hlod] at hside
  -- the source's type, for keys flowing from `d` or from `s` itself
  have hsrc : ∀ k ∈ K s, s ∈ L → subtype (env (PArith.BinPos.Pos.of_nat k)) (Loc.type ls) = true :=
    fun k hk hs => hfit s hs ls hls k hk
  obtain ⟨M, hM, hM'⟩ := hmv e (fun q hq => by
    obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := he q hq
    by_cases hzd : z = d
    · subst hzd
      rw [hld] at hl; cases hl
      have hk := hflow _ hz key hkey
      simp only [ite_true] at hk
      exact .inl ⟨rfl, hfit' _ hz _ hld key hkey, hsrc key hk (hLs hz)⟩
    · have hk := hflow _ hz key hkey
      simp only [hzd, ite_false] at hk
      rcases hside z hz hzd with ⟨rfl, heq⟩ | ⟨hdiff, hdes⟩
      · rw [hls] at hl; cases hl
        refine .inl ⟨heq, ?_, hsrc key hk (hLz _ hz hzd)⟩
        rw [← heq]; exact hfit' _ hz _ hls key hkey
      · rw [locOf_some hl] at hdiff hdes
        exact .inr ⟨hdiff, hdes⟩)
  refine ⟨M, hM, fun q' hq' => ?_⟩
  obtain ⟨q, hq, hr, hk, hl⟩ := hM' q' hq'
  obtain ⟨z, hz, l, hlz, key, hkey, rfl⟩ := he q hq
  simp only [eqOf] at hr hk hl
  have hfl := hflow _ hz key hkey
  by_cases hzl : l = ld
  · simp only [hzl, ite_true] at hl
    refine ⟨s, ?_, ls, hls, key, ?_, eqOf_ext hk hr hl⟩
    · by_cases hzd : z = d
      · subst hzd; exact hLs hz
      · rcases hside z hz hzd with ⟨rfl, _⟩ | ⟨hdiff, _⟩
        · exact hLz _ hz hzd
        · rw [locOf_some hlz, hzl] at hdiff; exact absurd rfl (diff_ne hdiff)
    · by_cases hzd : z = d
      · subst hzd; simpa using hfl
      · rcases hside z hz hzd with ⟨rfl, _⟩ | ⟨hdiff, _⟩
        · simpa [hzd] using hfl
        · rw [locOf_some hlz, hzl] at hdiff; exact absurd rfl (diff_ne hdiff)
  · simp only [hzl, ite_false] at hl
    have hzd : z ≠ d := fun h => by subst h; rw [hld] at hlz; cases hlz; exact hzl rfl
    exact ⟨z, hLz _ hz hzd, l, hlz, key, by simpa [hzd] using hfl, eqOf_ext hk hr hl⟩

theorem resolve_len {srcs dsts : List loc} {it ft : mreg} {slot : Nat} {r}
    (h : resolveParallelMoves srcs dsts it ft slot = .ok r) : srcs.length = dsts.length := by
  unfold resolveParallelMoves at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i hlen; simpa using hlen
  · cases h

theorem mapM_loc {c : Coloring} : ∀ {xs : List Nat} {ls : List loc},
    xs.mapM (allocatedLocation c) = .ok ls →
      (∀ x ∈ xs, c.locations[x]? = some (ColoringSound.locOf c x)) ∧ ls = xs.map (ColoringSound.locOf c)
  | [], ls, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | x :: xs, ls, h => by
      rw [List.mapM_cons] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      rename_i l hl
      split at h
      · cases h
      rename_i ls' hls'
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := allocatedLocation_some' hl
      obtain ⟨h3, h4⟩ := mapM_loc hls'
      refine ⟨fun y hy => ?_, by simp [h2, h4]⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [h1, h2]
      · exact h3 y hy

theorem allocatedRegister_some {c : Coloring} {x : Nat} {r : mreg}
    (h : allocatedRegister c x = .ok r) : ColoringSound.locOf c x = .R r := by
  unfold allocatedRegister at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i l hl
  obtain ⟨-, h2⟩ := allocatedLocation_some' hl
  split at h
  · cases h; rw [h2]
  · cases h

theorem parPre_at {srcs dsts : List loc} (hpw : dsts.Pairwise Loc.diff) {j : Nat}
    (hj : j < dsts.length) (hjs : j < srcs.length) :
    EntryMoves.parPre srcs dsts dsts[j] = srcs[j] := by
  unfold EntryMoves.parPre
  have : dsts.findIdx? (fun d => locEqual d dsts[j]) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, locEqual_eq.mpr rfl, fun i hij => ?_⟩
    have hd := List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij
    simpa [locEqual_eq] using diff_ne hd
  rw [this]; simp [hjs]

theorem parPre_away {srcs dsts : List loc} {l : loc} (h : ∀ d ∈ dsts, Loc.diff l d) :
    EntryMoves.parPre srcs dsts l = l := by
  unfold EntryMoves.parPre
  have : dsts.findIdx? (fun d => locEqual d l) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro d hd
    have : d ≠ l := fun he => diff_ne (h d hd) he.symm
    cases hc : locEqual d l
    · rfl
    · exact absurd (locEqual_eq.mp hc) this
  rw [this]

theorem findIdx_mem {ds : List Nat} {z : Nat} (hz : z ∈ ds) :
    ∃ j, ∃ hj : j < ds.length, ds.findIdx? (· == z) = some j ∧ ds[j] = z := by
  have hs : (ds.findIdx? (· == z)).isSome := by
    rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr ⟨z, hz, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  exact ⟨j, hlt, hj, by simpa using hp⟩

theorem findIdx_not_mem {ds : List Nat} {z : Nat} (hz : z ∉ ds) : ds.findIdx? (· == z) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro d hd
  have : d ≠ z := fun h => hz (h ▸ hd)
  simpa using this

/-- The parallel-move case. -/
theorem parmove_core (env : regenv) (t : Trace) (ss ds : List Nat) (it ft : Nat) (rit rft : mreg)
    (slot : Nat) (hss : ∀ x ∈ ss, t.coloring.locations[x]? = some (ColoringSound.locOf t.coloring x))
    (hlen : ss.length = ds.length)
    (hit : ColoringSound.locOf t.coloring it = .R rit) (hft : ColoringSound.locOf t.coloring ft = .R rft)
    (mv : List move)
    (hmv : ∀ E, ParSafeW env (ss.map (ColoringSound.locOf t.coloring))
        (ds.map (ColoringSound.locOf t.coloring)) rit rft slot E →
      ∃ M, track_moves env mv E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = EntryMoves.parPre (ss.map (ColoringSound.locOf t.coloring))
          (ds.map (ColoringSound.locOf t.coloring)) q.eloc)
    (L' : IndexSet) (K K' : Nat → List Nat)
    (hflow : KeyFlow (.parmove ss ds it ft) K K' L')
    (hfit' : TypeFit env t K' L') (hfit : TypeFit env t K (addUses ss (setRemove ds L')))
    (hside : MoveSide t (.parmove ss ds it ft) L' slot)
    (e : eqs) (he : Below t K' L' e) :
    ∃ e', track_moves env mv e = some e' ∧ Below t K (addUses ss (setRemove ds L')) e' := by
  obtain ⟨hpw, -, -, -, -, haway⟩ := hside
  have hpw' : (ds.map (ColoringSound.locOf t.coloring)).Pairwise Loc.diff := hpw
  have hinL_s : ∀ j (hj : j < ss.length), ss[j] ∈ addUses ss (setRemove ds L') :=
    fun j hj => (mem_addUses _ _ _).mpr (.inr (List.getElem_mem hj))
  have hinL_z : ∀ z ∈ L', z ∉ ds → z ∈ addUses ss (setRemove ds L') :=
    fun z hz hzd => (mem_addUses _ _ _).mpr (.inl ((mem_setRemove _ _ _).mpr ⟨hz, hzd⟩))
  -- keys of a destination come from its source
  have hdst : ∀ z ∈ L', z ∈ ds → ∃ j, ∃ hj : j < ds.length, ∃ hjs : j < ss.length, ds[j] = z ∧
      ∀ k ∈ K' z, k ∈ K ss[j] := by
    intro z hz hzd
    obtain ⟨j, hj, hf, hdj⟩ := findIdx_mem hzd
    have hjs : j < ss.length := hlen ▸ hj
    refine ⟨j, hj, hjs, hdj, fun k hk => ?_⟩
    have := hflow z hz k hk
    simp only [flowSrc, hf] at this
    simpa [List.getElem?_eq_getElem hjs] using this
  have hsrc : ∀ z ∈ L', z ∉ ds → ∀ k ∈ K' z, k ∈ K z := by
    intro z hz hzd k hk
    have := hflow z hz k hk
    simpa [flowSrc, findIdx_not_mem hzd] using this
  obtain ⟨M, hM, hM'⟩ := hmv e (fun q hq => by
    obtain ⟨z, hz, l, hl, key, hkey, rfl⟩ := he q hq
    have hlz := locOf_some hl
    by_cases hzd : z ∈ ds
    · obtain ⟨j, hj, hjs, hdj, hK⟩ := hdst z hz hzd
      refine .inl ⟨j, by simpa using hj, by simpa using hjs, ?_, ?_, ?_⟩
      · simp [eqOf, hdj, hlz]
      · simp only [List.getElem_map, hdj, hlz]
        exact hfit' z hz l hl key hkey
      · simp only [List.getElem_map]
        exact hfit _ (hinL_s j hjs) _ (hss _ (List.getElem_mem hjs)) key (hK key hkey)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := haway z hz hzd
      simp only [eqOf]
      rw [hlz] at h1 h2 h3 h4 h5 h6
      rw [hit] at h2; rw [hft] at h3
      exact .inr ⟨h1, h2, h3, h4, h5, h6⟩)
  refine ⟨M, hM, fun q' hq' => ?_⟩
  obtain ⟨q, hq, hr, hk, hl⟩ := hM' q' hq'
  obtain ⟨z, hz, l, hlz, key, hkey, rfl⟩ := he q hq
  simp only [eqOf] at hr hk hl
  have hlo := locOf_some hlz
  by_cases hzd : z ∈ ds
  · obtain ⟨j, hj, hjs, hdj, hK⟩ := hdst z hz hzd
    have hat : l = (ds.map (ColoringSound.locOf t.coloring))[j]'(by simpa using hj) := by
      simp [hdj, hlo]
    rw [hat, parPre_at hpw' (by simpa using hj) (by simpa using hjs)] at hl
    simp only [List.getElem_map] at hl
    exact ⟨ss[j], hinL_s j hjs, _, hss _ (List.getElem_mem hjs), key, hK key hkey, eqOf_ext hk hr hl⟩
  · obtain ⟨h1, -⟩ := haway z hz hzd
    rw [hlo] at h1
    rw [parPre_away h1] at hl
    exact ⟨z, hinL_z z hz hzd, l, hlz, key, hsrc z hz hzd key hkey, eqOf_ext hk hr hl⟩

/-- The moves of a single emitted move, from either `emitMove` outcome. -/
theorem emitMove_moves {s d : loc} {c : List LTL.instruction} (h : emitMove s d = .ok c) :
    ∃ mv, ExtractsAs c mv ∧ ∀ (env : regenv) E, EntryMoves.MoveSafe env s d E →
      ∃ M, track_moves env mv E = some M ∧
      ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = if q.eloc = d then s else q.eloc := by
  rcases emitMove_spec h with ⟨rfl, rfl⟩ | hext
  · refine ⟨[], SM.nil.extracts, fun _ E _ => ⟨E, rfl, fun q' hq' => ⟨q', hq', rfl, rfl, ?_⟩⟩⟩
    split <;> simp_all
  · exact ⟨_, extracts_of_ext hext (mv_one s d), fun _ E hE => track_one E hE⟩

theorem move_like (env : regenv) (t : Trace) (s d : Nat) (slot c slot')
    (h : emitInstruction t.coloring (.move s d) slot = .ok (c, slot') ∨
      emitInstruction t.coloring (.reload s d) slot = .ok (c, slot') ∨
      emitInstruction t.coloring (.spill s d) slot = .ok (c, slot'))
    (L' L : IndexSet) (hLz : ∀ z ∈ L', z ≠ d → z ∈ L) (hLs : d ∈ L' → s ∈ L)
    (hside : ∀ z ∈ L', z ≠ d →
        (z = s ∧ ColoringSound.locOf t.coloring s = ColoringSound.locOf t.coloring d) ∨
        (Loc.diff (ColoringSound.locOf t.coloring z) (ColoringSound.locOf t.coloring d) ∧
          ∀ m ∈ destroyed_by_move (ColoringSound.locOf t.coloring s)
              (ColoringSound.locOf t.coloring d),
            Loc.diff (ColoringSound.locOf t.coloring z) (.R m))) :
    ∃ mv, ExtractsAs c mv ∧ ∀ (K K' : Nat → List Nat) (e : eqs),
      (∀ z ∈ L', ∀ k ∈ K' z, k ∈ K (if z = d then s else z)) →
      TypeFit env t K' L' → TypeFit env t K L → Below t K' L' e →
      ∃ e', track_moves env mv e = some e' ∧ Below t K L e' := by
  have h' : ∃ ls ld, allocatedLocation t.coloring s = .ok ls ∧
      allocatedLocation t.coloring d = .ok ld ∧ emitMove ls ld = .ok c := by
    rcases h with h | h | h <;>
    · simp only [emitInstruction, bind, Except.bind] at h
      split at h; · cases h
      rename_i ls hls
      split at h; · cases h
      rename_i ld hld
      split at h; · cases h
      rename_i c' hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨ls, ld, hls, hld, hc⟩
  obtain ⟨ls, ld, hls, hld, hc⟩ := h'
  obtain ⟨mv, hext, hmv⟩ := emitMove_moves hc
  refine ⟨mv, hext, fun K K' e hflow hfit' hfit he => ?_⟩
  exact move_core env t s d ls ld (allocatedLocation_some' hls).1 (allocatedLocation_some' hld).1 mv
    (hmv env) L' L hLz hLs K K' hflow hfit' hfit hside e he

theorem liveBefore_move_mem (_f : XFunction) (s d : Nat) (L' : IndexSet) {c : Bool}
    (L : IndexSet) (hL : L = if L'.contains d || c then (L'.erase d).insert s else L') :
    (∀ z ∈ L', z ≠ d → z ∈ L) ∧ (d ∈ L' → s ∈ L) := by
  subst hL
  split
  · exact ⟨fun z hz hzd => mem_insert'.mpr (.inr (mem_erase'.mpr ⟨hzd, hz⟩)),
      fun _ => mem_insert'.mpr (.inl rfl)⟩
  · rename_i hc
    refine ⟨fun z hz _ => hz, fun hd => absurd ?_ hc⟩
    simp [contains_iff.mpr hd]

/-- **`ShapeKeys.MoveStepFacts`**: the moves emitted for a move, reload, spill or parallel move
track a set below the key map after it to one below the key map before it. -/
theorem moveStepFacts (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) : MoveStepFacts cfg context f := by
  intro t _ env i b _ _ pre x post _ htok slot c slot' _ hemit hside
  generalize post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}) = L' at hside ⊢
  cases x with
  | move s d =>
      obtain ⟨hLz, hLs⟩ := liveBefore_move_mem t.function s d L' _ rfl
      obtain ⟨mv, hext, hk⟩ := move_like env t s d slot c slot' (.inl hemit) L' _ hLz hLs hside
      exact ⟨mv, hext, fun K K' e hflow => hk K K' e (fun z hz k hk' => by
        simpa [flowSrc] using hflow z hz k hk')⟩
  | reload s d =>
      obtain ⟨hLz, hLs⟩ := liveBefore_move_mem t.function s d L' _ rfl
      obtain ⟨mv, hext, hk⟩ := move_like env t s d slot c slot' (.inr (.inl hemit)) L' _ hLz hLs hside
      exact ⟨mv, hext, fun K K' e hflow => hk K K' e (fun z hz k hk' => by
        simpa [flowSrc] using hflow z hz k hk')⟩
  | spill s d =>
      obtain ⟨hLz, hLs⟩ := liveBefore_move_mem t.function s d L' _ rfl
      obtain ⟨mv, hext, hk⟩ := move_like env t s d slot c slot' (.inr (.inr hemit)) L' _ hLz hLs hside
      exact ⟨mv, hext, fun K K' e hflow => hk K K' e (fun z hz k hk' => by
        simpa [flowSrc] using hflow z hz k hk')⟩
  | parmove ss ds it ft =>
      simp only [emitInstruction, bind, Except.bind] at hemit
      split at hemit; · cases hemit
      rename_i srcs hsrcs
      split at hemit; · cases hemit
      rename_i dsts hdsts
      split at hemit; · cases hemit
      rename_i rit hrit
      split at hemit; · cases hemit
      rename_i rft hrft
      obtain ⟨hss, rfl⟩ := mapM_loc hsrcs
      obtain ⟨-, rfl⟩ := mapM_loc hdsts
      have hit := allocatedRegister_some hrit
      have hft := allocatedRegister_some hrft
      have hlen : ss.length = ds.length := by simpa using resolve_len hemit
      have hside' := hside
      obtain ⟨hpw, hfp, hftfp, hbelow, hinc, _⟩ := hside'
      have hrft : rft ≠ FP0 := fun he => hftfp (by rw [hft, he])
      obtain ⟨mv, hext, hall, hmv⟩ := resolve_okW (env := env) hpw ⟨hfp, hrft⟩ hbelow hinc hemit
      refine ⟨mv, extracts_of_ext hext hall, fun K K' e hflow hfit' hfit he => ?_⟩
      exact parmove_core env t ss ds it ft rit rft slot hss hlen hit hft mv hmv L' K K' hflow hfit'
        hfit hside e he
  | _ => simp [ShapeMatching.xtok] at htok

end CompCert4Lean.Allocator.Complete.MoveStep
