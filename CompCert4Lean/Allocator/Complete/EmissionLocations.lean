import CompCert4Lean.Allocator.Complete.ShapeMatching

/-!
# Locations in emitted LTL code

`emitLTL` only writes the colours of the variables an XTL instruction mentions
(`xrefs`), local stack slots chosen by parallel-move sequentialisation, and the
two parallel-move temporaries (which are themselves mentioned variables).

* `emitInstruction_locs`: a property `Q` of locations that holds of every local
  slot and of the colour of every mentioned variable holds of every location of
  the emitted instructions (`emittedLocations`).
* `emitLTL_forall`: any per-instruction property of `emitInstruction` lifts to
  every block of the emitted function.
* `emitLTL_locs`: the two combined.
-/

namespace CompCert4Lean.Allocator.Complete.EmissionLocations

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.Lib.Maps

/-- The XTL variables an instruction mentions. -/
def xrefs : XInstruction → List Nat
  | .move s d | .reload s d | .spill s d => [s, d]
  | .parmove ss ds t1 t2 => ss ++ ds ++ [t1, t2]
  | .op _ args d | .load _ _ args d | .store _ _ args d => d :: args
  | .call _ t args res => (match t with | .inl v => [v] | .inr _ => []) ++ args ++ res
  | .tailcall _ t args => (match t with | .inl v => [v] | .inr _ => []) ++ args
  | .builtin _ args res => params_of_builtin_args args ++ params_of_builtin_res res
  | .branch _ => []
  | .cond _ args _ _ => args
  | .jumptable a _ => [a]
  | .ret args => args

/-- Every location of an emitted instruction satisfies `Q`. -/
def LocsQ (Q : loc → Prop) (i : LTL.instruction) : Prop := ∀ l ∈ emittedLocations i, Q l

/-- `Q` holds of the colouring of every variable in `vs`. -/
def ColQ (Q : loc → Prop) (col : Coloring) (vs : List Nat) : Prop :=
  ∀ v ∈ vs, ∀ l, col.locations[v]? = some l → Q l

theorem allocatedLocation_some {col : Coloring} {v : Nat} {l : loc}
    (h : allocatedLocation col v = .ok l) : col.locations[v]? = some l := by
  unfold allocatedLocation at h
  split at h
  · next l' hl => cases h; exact hl
  · cases h

theorem allocatedRegister_some {col : Coloring} {v : Nat} {r : mreg}
    (h : allocatedRegister col v = .ok r) : col.locations[v]? = some (.R r) := by
  unfold allocatedRegister at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · cases h; exact allocatedLocation_some hl
    · cases h

theorem mapM_mem {α β : Type} {f : α → Except String β} {R : α → β → Prop}
    (hf : ∀ a b, f a = .ok b → R a b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | [], l', h, b, hb => by
      simp [List.mapM_nil, pure, Except.pure] at h; subst h; cases hb
  | a :: l, l', h, b, hb => by
      simp only [List.mapM_cons, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i b0 hb0
        split at h
        · cases h
        · rename_i l'' hl
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨a, List.mem_cons_self, hf _ _ hb0⟩
          · obtain ⟨a', ha', hr⟩ := mapM_mem hf hl b hb
            exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

theorem emitMove_locs (Q : loc → Prop) {a b : loc} {c : List LTL.instruction} (ha : Q a) (hb : Q b)
    (h : emitMove a b = .ok c) : ∀ i ∈ c, LocsQ Q i := by
  unfold emitMove at h
  split at h
  · cases h; intro i hi; cases hi
  · split at h <;> cases h <;> intro i hi <;> simp at hi <;> subst hi <;>
      intro l hl <;> simp [emittedLocations] at hl <;> rcases hl with rfl | rfl <;> assumption

theorem emitParallelCopy_locs (Q : loc → Prop) {a b : loc} {t1 t2 : mreg} {c : List LTL.instruction}
    (ha : Q a) (hb : Q b) (h1 : Q (.R t1)) (h2 : Q (.R t2))
    (h : emitParallelCopy a b t1 t2 = .ok c) : ∀ i ∈ c, LocsQ Q i := by
  unfold emitParallelCopy at h
  split at h
  · cases h; intro i hi; cases hi
  · split at h
    · cases h
      have ht : ∀ (p : Prop) [Decidable p], Q (.R (if p then t1 else t2)) := by
        intro p _; split <;> assumption
      intro i hi l hl
      simp at hi
      rcases hi with rfl | rfl <;> simp [emittedLocations] at hl <;> rcases hl with rfl | rfl <;>
        first | assumption | exact ht _
    · exact emitMove_locs Q ha hb h

/-- `Q` holds of both ends of every pending move. -/
def MovesQ (Q : loc → Prop) (moves : List (loc × loc)) : Prop := ∀ m ∈ moves, Q m.1 ∧ Q m.2

theorem movesQ_replace {Q : loc → Prop} {src rep : loc} {moves : List (loc × loc)}
    (hm : MovesQ Q moves) (hr : Q rep) : MovesQ Q (replaceMoveSources src rep moves) := by
  intro m hmem
  simp only [replaceMoveSources, List.mem_map] at hmem
  obtain ⟨⟨o, d⟩, ho, rfl⟩ := hmem
  have := hm _ ho
  refine ⟨?_, this.2⟩
  simp only
  split
  · exact hr
  · exact this.1

theorem movesQ_sub {Q : loc → Prop} {moves moves' : List (loc × loc)} (hm : MovesQ Q moves)
    (hs : ∀ m ∈ moves', m ∈ moves) : MovesQ Q moves' := fun m h => hm m (hs m h)

theorem q_temp {Q : loc → Prop} {t1 t2 : mreg} (h1 : Q (.R t1)) (h2 : Q (.R t2)) (p : Prop)
    [Decidable p] : Q (.R (if p then t1 else t2)) := by
  split <;> assumption

theorem q_dtemp {Q : loc → Prop} {t1 t2 : mreg} (h1 : Q (.R t1)) (h2 : Q (.R t2)) (p : Prop)
    [Decidable p] : Q (.R (if _ : p then t1 else t2)) := by
  split <;> assumption

theorem q_cycle {Q : loc → Prop} {t1 t2 : mreg} (h1 : Q (.R t1)) (h2 : Q (.R t2)) (s : loc) :
    Q (.R (cycleTemp s t1 t2)) := by
  rcases cycleTemp_cases s t1 t2 with h | h <;> rw [h] <;> assumption

theorem emitMove_locs' (Q : loc → Prop) {a b : loc} {c : List LTL.instruction}
    (h : emitMove a b = .ok c) (ha : Q a) (hb : Q b) : ∀ i ∈ c, LocsQ Q i :=
  emitMove_locs Q ha hb h

theorem emitParallelCopy_locs' (Q : loc → Prop) {a b : loc} {t1 t2 : mreg} {c : List LTL.instruction}
    (h : emitParallelCopy a b t1 t2 = .ok c) (ha : Q a) (hb : Q b) (h1 : Q (.R t1)) (h2 : Q (.R t2)) :
    ∀ i ∈ c, LocsQ Q i :=
  emitParallelCopy_locs Q ha hb h1 h2 h

theorem movesQ_anyPending {Q : loc → Prop} (hS : ∀ ofs ty, Q (S Local ofs ty)) {t : mreg}
    {s : loc} {moves : List (loc × loc)} {n : Nat} (hm : MovesQ Q moves) :
    MovesQ Q (anyPending t s moves n) := by
  unfold anyPending
  refine movesQ_replace ?_ (hS _ _)
  split
  · exact movesQ_replace hm (hS _ _)
  · exact hm

theorem anySaveCode_locs {Q : loc → Prop} (hS : ∀ ofs ty, Q (S Local ofs ty)) {t : mreg}
    {s : loc} {moves : List (loc × loc)} {n : Nat} (ht : Q (.R t)) (hs : Q s) :
    ∀ i ∈ anySaveCode t s moves n, LocsQ Q i := by
  intro i hi
  unfold anySaveCode at hi
  simp only [List.mem_append] at hi
  rcases hi with hi | hi
  · split at hi
    · simp only [List.mem_singleton] at hi; subst hi
      intro l hl; simp [emittedLocations] at hl; rcases hl with rfl | rfl
      · exact ht
      · exact hS _ _
    · cases hi
  · split at hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> intro l hl <;> simp [emittedLocations] at hl <;>
        rcases hl with rfl | rfl
      · exact ht
      · exact hs
      · exact ht
      · exact hS _ _
    · cases hi

theorem parallelMoves_locs (Q : loc → Prop) (hS : ∀ ofs ty, Q (S Local ofs ty)) (t1 t2 : mreg)
    (h1 : Q (.R t1)) (h2 : Q (.R t2)) (moves : List (loc × loc)) (n : Nat)
    (code : List LTL.instruction) (hs : MovesSafe t1 t2 moves) (r : List LTL.instruction × Nat)
    (hm : MovesQ Q moves) (hc : ∀ i ∈ code, LocsQ Q i) :
    parallelMoves t1 t2 moves n code hs = .ok r → ∀ i ∈ r.1, LocsQ Q i := by
  fun_induction parallelMoves t1 t2 moves n code hs generalizing r
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (cases h; exact hc)
    | skip
  case case4 =>
    rename_i ih
    refine ih r ?_ ?_ h
    · exact movesQ_replace (movesQ_sub hm fun _ h => List.mem_of_mem_eraseIdx h) (hS _ _)
    · intro i hi
      simp only [List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · exact hc i hi
      · exact emitMove_locs' Q (by assumption) (q_dtemp h1 h2 _) (hS _ _) i hi
      · exact emitParallelCopy_locs' Q (by assumption) (hm _ (List.getElem_mem _)).1
          (hm _ (List.getElem_mem _)).2 h1 h2 i hi
  case case6 =>
    rename_i ih
    refine ih r (movesQ_sub hm fun _ h => List.mem_of_mem_eraseIdx h) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · exact hc i hi
    · exact emitParallelCopy_locs' Q (by assumption) (hm _ (List.getElem_mem _)).1
        (hm _ (List.getElem_mem _)).2 h1 h2 i hi
  case case9 =>
    rename_i ih
    have hsrc := (hm _ (List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)).1
    refine ih r (movesQ_replace (movesQ_replace hm (hS _ _)) (q_cycle h1 h2 _)) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hc i hi
    · exact emitMove_locs' Q (by assumption) (q_cycle h1 h2 _) (hS _ _) i hi
    · exact emitMove_locs' Q (by assumption) hsrc (q_cycle h1 h2 _) i hi
  case case11 =>
    rename_i ih
    have hsrc := (hm _ (List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)).1
    refine ih r (movesQ_replace hm (q_cycle h1 h2 _)) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · exact hc i hi
    · exact emitMove_locs' Q (by assumption) hsrc (q_cycle h1 h2 _) i hi
  case case12 =>
    rename_i ih
    have hsrc := (hm _ (List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)).1
    refine ih r (movesQ_anyPending hS hm) ?_ h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · exact hc i hi
    · exact anySaveCode_locs hS h1 hsrc i hi

theorem resolveParallelMoves_locs (Q : loc → Prop) (hS : ∀ ofs ty, Q (S Local ofs ty))
    {ss ds : List loc} {t1 t2 : mreg} {n : Nat} {r}
    (hss : ∀ l ∈ ss, Q l) (hds : ∀ l ∈ ds, Q l) (h1 : Q (.R t1)) (h2 : Q (.R t2))
    (h : resolveParallelMoves ss ds t1 t2 n = .ok r) : ∀ i ∈ r.1, LocsQ Q i := by
  have hm : ∀ m ∈ ss.zip ds, Q m.1 ∧ Q m.2 := fun m hm =>
    ⟨hss _ (List.of_mem_zip hm).1, hds _ (List.of_mem_zip hm).2⟩
  unfold resolveParallelMoves at h
  by_cases hd : ((ss ++ ds).all fun location => locDisjoint location (R t1) && locDisjoint location (R t2)) = true
  · rw [dite_eq_left_of_eq_true (eq_true hd)] at h
    simp only at h
    split at h
    · split at h
      · exact parallelMoves_locs Q hS t1 t2 h1 h2 _ _ _ _ _
          (fun m hmem => hm m (List.mem_filter.mp hmem).1) (fun x hx => by simp at hx) h
      · cases h
    · cases h
  · rw [dite_eq_right_of_eq_false (eq_false hd)] at h
    simp only at h
    split at h
    · split at h <;> cases h
    · cases h

theorem allocatedRegister_q {Q : loc → Prop} {col : Coloring} {v : Nat} {r : mreg}
    (hq : ∀ l, col.locations[v]? = some l → Q l) (h : allocatedRegister col v = .ok r) : Q (.R r) :=
  hq _ (allocatedRegister_some h)

theorem allocatedLocation_q {Q : loc → Prop} {col : Coloring} {v : Nat} {l : loc}
    (hq : ∀ l, col.locations[v]? = some l → Q l) (h : allocatedLocation col v = .ok l) : Q l :=
  hq _ (allocatedLocation_some h)

theorem mapM_q {α β : Type} {f : α → Except String β} {P : α → Prop} {T : β → Prop}
    (hf : ∀ a b, P a → f a = .ok b → T b) {l : List α} {l' : List β}
    (hp : ∀ a ∈ l, P a) (h : l.mapM f = .ok l') : ∀ b ∈ l', T b := by
  intro b hb
  obtain ⟨a, ha, hr⟩ := mapM_mem (R := fun a b => P a → T b) (fun a b h hp => hf a b hp h) h b hb
  exact hr (hp a ha)

theorem builtinArg_q {Q : loc → Prop} {col : Coloring} :
    ∀ {a : builtin_arg Nat} {b : builtin_arg loc},
      ColQ Q col (params_of_builtin_arg a) → allocatedBuiltinArg col a = .ok b →
      ∀ l ∈ params_of_builtin_arg b, Q l
  | .BA v, b, hq, h => by
      simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · cases h; rename_i l hl
        intro l' hl'; simp [params_of_builtin_arg] at hl'; subst hl'
        exact allocatedLocation_q (hq v (by simp [params_of_builtin_arg])) hl
  | .BA_splitlong x y, b, hq, h => by
      simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; rename_i _ _ hx _ _ hy
          intro l hl; simp only [params_of_builtin_arg, List.mem_append] at hl
          rcases hl with hl | hl
          · exact builtinArg_q (fun v hv => hq v (by simp [params_of_builtin_arg, hv])) hx l hl
          · exact builtinArg_q (fun v hv => hq v (by simp [params_of_builtin_arg, hv])) hy l hl
  | .BA_addptr x y, b, hq, h => by
      simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; rename_i _ _ hx _ _ hy
          intro l hl; simp only [params_of_builtin_arg, List.mem_append] at hl
          rcases hl with hl | hl
          · exact builtinArg_q (fun v hv => hq v (by simp [params_of_builtin_arg, hv])) hx l hl
          · exact builtinArg_q (fun v hv => hq v (by simp [params_of_builtin_arg, hv])) hy l hl
  | .BA_int _, b, _, h | .BA_long _, b, _, h | .BA_float _, b, _, h | .BA_single _, b, _, h
  | .BA_loadstack .., b, _, h | .BA_addrstack _, b, _, h | .BA_loadglobal .., b, _, h
  | .BA_addrglobal .., b, _, h => by
      simp only [allocatedBuiltinArg, pure, Except.pure] at h; cases h
      intro l hl; simp [params_of_builtin_arg] at hl

theorem builtinRes_q {Q : loc → Prop} {col : Coloring} :
    ∀ {a : builtin_res Nat} {b : builtin_res mreg},
      ColQ Q col (params_of_builtin_res a) → allocatedBuiltinResult col a = .ok b →
      ∀ r ∈ params_of_builtin_res b, Q (.R r)
  | .BR v, b, hq, h => by
      simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · cases h; rename_i r hr
        intro r' hr'; simp [params_of_builtin_res] at hr'; subst hr'
        exact allocatedRegister_q (hq v (by simp [params_of_builtin_res])) hr
  | .BR_none, b, _, h => by
      simp only [allocatedBuiltinResult, pure, Except.pure] at h; cases h
      intro l hl; simp [params_of_builtin_res] at hl
  | .BR_splitlong x y, b, hq, h => by
      simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; rename_i _ _ hx _ _ hy
          intro l hl; simp only [params_of_builtin_res, List.mem_append] at hl
          rcases hl with hl | hl
          · exact builtinRes_q (fun v hv => hq v (by simp [params_of_builtin_res, hv])) hx l hl
          · exact builtinRes_q (fun v hv => hq v (by simp [params_of_builtin_res, hv])) hy l hl

theorem colQ_sub {Q : loc → Prop} {col : Coloring} {vs ws : List Nat} (h : ColQ Q col vs)
    (hs : ∀ v ∈ ws, v ∈ vs) : ColQ Q col ws := fun v hv => h v (hs v hv)

theorem regsQ {Q : loc → Prop} {col : Coloring} {args : List Nat} {rs : List mreg}
    (hq : ColQ Q col args) (h : args.mapM (allocatedRegister col) = .ok rs) : ∀ r ∈ rs, Q (.R r) :=
  mapM_q (P := fun v => v ∈ args) (fun a _ ha hb => allocatedRegister_q (hq a ha) hb) (fun _ h => h) h

theorem locsQ_one {Q : loc → Prop} {i : LTL.instruction} (h : ∀ l ∈ emittedLocations i, Q l) :
    ∀ j ∈ [i], LocsQ Q j := by
  intro j hj; simp at hj; subst hj; exact h

theorem regs_cons_q {Q : loc → Prop} {r : mreg} {rs : List mreg} (hr : Q (.R r))
    (hrs : ∀ r ∈ rs, Q (.R r)) : ∀ l ∈ (r :: rs).map loc.R, Q l := by
  intro l hl
  simp only [List.map_cons, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨r', hr', rfl⟩
  · exact hr
  · exact hrs r' hr'

theorem regs_q {Q : loc → Prop} {rs : List mreg}
    (hrs : ∀ r ∈ rs, Q (.R r)) : ∀ l ∈ rs.map loc.R, Q l := by
  intro l hl
  simp only [List.mem_map] at hl
  obtain ⟨r', hr', rfl⟩ := hl
  exact hrs r' hr'

theorem builtinArgs_q {Q : loc → Prop} {col : Coloring} :
    ∀ {as : List (builtin_arg Nat)} {bs : List (builtin_arg loc)},
      ColQ Q col (params_of_builtin_args as) → as.mapM (allocatedBuiltinArg col) = .ok bs →
      ∀ l ∈ params_of_builtin_args bs, Q l := by
  intro as
  induction as with
  | nil =>
      intro bs _ h
      simp [List.mapM_nil, pure, Except.pure] at h; subst h
      intro l hl; simp [params_of_builtin_args] at hl
  | cons a as ih =>
      intro bs hq h
      simp only [List.mapM_cons, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i b hb
        split at h
        · cases h
        · rename_i bs' hbs
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          intro l hl
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hl hq
          rcases hl with hl | hl
          · exact builtinArg_q (fun v hv => hq v (List.mem_append_left _ hv)) hb l hl
          · exact ih (fun v hv => hq v (List.mem_append_right _ hv)) hbs l hl

theorem target_q {Q : loc → Prop} {col : Coloring} {t : Sum Nat ident} {t' : Sum mreg ident}
    (hq : ColQ Q col (match t with | .inl v => [v] | .inr _ => []))
    (h : allocatedTarget col t = .ok t') : ∀ r, t' = .inl r → Q (.R r) := by
  cases t with
  | inl v =>
      simp only [allocatedTarget, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · cases h; rename_i r hr
        intro r' hr'; cases hr'
        exact allocatedRegister_q (hq v (by simp)) hr
  | inr s =>
      simp only [allocatedTarget, pure, Except.pure] at h; cases h
      intro r hr; cases hr

theorem aloc_q {Q : loc → Prop} {col : Coloring} {v : Nat} {l : loc} {vs : List Nat}
    (h : allocatedLocation col v = .ok l) (hq : ColQ Q col vs) (hv : v ∈ vs) : Q l :=
  allocatedLocation_q (hq v hv) h

theorem areg_q {Q : loc → Prop} {col : Coloring} {v : Nat} {r : mreg} {vs : List Nat}
    (h : allocatedRegister col v = .ok r) (hq : ColQ Q col vs) (hv : v ∈ vs) : Q (.R r) :=
  allocatedRegister_q (hq v hv) h

theorem emitInstruction_locs (Q : loc → Prop) (hS : ∀ ofs ty, Q (S Local ofs ty))
    (col : Coloring) (x : XInstruction) (n : Nat) {code n'}
    (hcol : ColQ Q col (xrefs x))
    (h : emitInstruction col x n = .ok (code, n')) : ∀ i ∈ code, LocsQ Q i := by
  cases x with
  | parmove ss ds t1 t2 =>
      simp only [emitInstruction, bind, Except.bind] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      rename_i hss _ _ hds _ _ ht1 _ _ ht2
      simp only [xrefs] at hcol
      refine resolveParallelMoves_locs Q hS ?_ ?_ ?_ ?_ h
      · exact mapM_q (P := fun v => v ∈ ss) (fun a b ha hb => allocatedLocation_q (hcol a (by simp [ha])) hb)
          (fun _ h => h) hss
      · exact mapM_q (P := fun v => v ∈ ds) (fun a b ha hb => allocatedLocation_q (hcol a (by simp [ha])) hb)
          (fun _ h => h) hds
      · exact allocatedRegister_q (hcol t1 (by simp)) ht1
      · exact allocatedRegister_q (hcol t2 (by simp)) ht2
  | _ =>
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h)
      all_goals try (cases h; done)
      all_goals try (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at *; done)
      all_goals (cases h; simp only [xrefs] at hcol)
      all_goals first
        | exact emitMove_locs' Q ‹_› (aloc_q ‹allocatedLocation col _ = _› hcol (by simp))
            (aloc_q ‹allocatedLocation col _ = _› hcol (by simp))
        | (have hd' := areg_q ‹allocatedRegister col _ = _› hcol (by simp)
           have ha' := regsQ (colQ_sub hcol (fun v hv => List.mem_cons_of_mem _ hv))
             ‹List.mapM (allocatedRegister col) _ = _›
           intro i hi
           rcases List.mem_append.mp hi with hi | hi
           · exact emitMove_locs' Q ‹emitMove _ _ = _› (ha' _ (by simp)) hd' i hi
           · refine locsQ_one ?_ i hi
             simp only [emittedLocations]
             refine regs_cons_q hd' (fun r hr => ?_)
             rcases List.mem_cons.mp hr with rfl | hr
             · exact hd'
             · exact ha' r (List.mem_cons_of_mem _ hr))
        | (refine locsQ_one ?_
           simp only [emittedLocations]
           exact regs_cons_q (areg_q ‹allocatedRegister col _ = _› hcol (by simp))
             (regsQ (colQ_sub hcol (fun v hv => List.mem_cons_of_mem _ hv))
               ‹List.mapM (allocatedRegister col) _ = _›))
        | (refine locsQ_one ?_
           simp only [emittedLocations]
           exact regs_q (regsQ hcol ‹List.mapM (allocatedRegister col) _ = _›))
        | (refine locsQ_one ?_
           simp only [emittedLocations]
           intro l hl; simp only [List.mem_singleton] at hl; subst hl
           exact areg_q ‹allocatedRegister col _ = _› hcol (by simp))
        | (refine locsQ_one ?_
           simp only [emittedLocations]
           intro l hl; simp at hl; done)
        | (rename_i t' ht
           have hq := target_q (colQ_sub hcol fun v hv => by
             first
               | exact List.mem_append_left _ (List.mem_append_left _ hv)
               | exact List.mem_append_left _ hv) ht
           refine locsQ_one ?_
           cases t' with
           | inl r =>
               intro l hl; simp only [emittedLocations, List.mem_singleton] at hl; subst hl
               exact hq r rfl
           | inr _ => intro l hl; simp [emittedLocations] at hl)
        | (refine locsQ_one ?_
           intro l hl
           simp only [emittedLocations, List.mem_append, List.mem_map] at hl
           rcases hl with hl | ⟨a, ha, rfl⟩
           · exact builtinArgs_q (colQ_sub hcol fun v hv => List.mem_append_left _ hv) ‹_› l hl
           · exact builtinRes_q (colQ_sub hcol fun v hv => List.mem_append_right _ hv) ‹_› a ha)

/-! ## The emission loop -/

/-- A per-instruction property of `emitInstruction` lifts to every emitted
block. -/
theorem emitLTL_forall (X : XFunction) (col : Coloring) (Rx : XInstruction → Prop)
    (Rl : LTL.instruction → Prop)
    (hstep : ∀ x n code n', Rx x → emitInstruction col x n = .ok (code, n') → ∀ i ∈ code, Rl i)
    (hX : ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, Rx x)
    {tf : LTL.function} {r : Nat × Nat} (h : emitLTL X col = .ok (tf, r)) :
    ∀ pc (L : List LTL.instruction), PTree.get pc tf.fn_code = some L → ∀ i ∈ L, Rl i := by
  unfold emitLTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i st hst
  have hinv := forIn_array_inv (fun pre (st : PTree.t (List LTL.instruction) × Nat × Nat) =>
      (∀ b ∈ pre, ∀ x ∈ b.instructions, Rx x) →
      ∀ pc (L : List LTL.instruction), PTree.get pc st.1 = some L → ∀ i ∈ L, Rl i) _ ?_ _ _ _ ?_ hst
  · try simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact hinv hX
    · cases h
  · intro pre blk st r hp hr
    try simp only [bind, Except.bind] at hr
    split at hr
    · cases hr
    rename_i st' hst'
    have hin := forIn_list_inv (fun pre (st : Nat × Nat × List LTL.instruction) =>
        (∀ x ∈ pre, Rx x) → ∀ i ∈ st.2.2, Rl i) _ ?_ blk.instructions []
        (st.2.1, st.2.2, []) _ (fun _ i hi => nomatch hi) hst'
    · simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      refine ⟨_, rfl, ?_⟩
      intro hpre pc L hL
      dsimp only at hL
      by_cases hpc : pc = blk.source
      · subst hpc
        erw [PTree.gss] at hL
        cases hL
        exact hin (fun x hx => hpre blk (by simp) x (by simpa using hx))
      · erw [PTree.gso _ _ hpc] at hL
        exact hp (fun b hb => hpre b (List.mem_append_left _ hb)) pc L hL
    · intro pre x st r hp hr
      try simp only [bind, Except.bind] at hr
      split at hr
      · cases hr
      rename_i em hem
      obtain ⟨emitted, after⟩ := em
      obtain ⟨rm, rfl⟩ : ∃ rm, r = .yield (after, rm, st.2.2 ++ emitted) := by
        try simp only at hr
        split at hr <;> (try split at hr) <;>
          simp only [pure, Except.pure, Except.ok.injEq] at hr <;> exact ⟨_, hr.symm⟩
      refine ⟨_, rfl, ?_⟩
      intro hsub i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hp (fun y hy => hsub y (List.mem_append_left _ hy)) i hi
      · exact hstep x _ _ _ (hsub x (by simp)) hem i hi
  · intro _ pc L h
    rw [show PTree.get pc (PTree.empty (List LTL.instruction)) = none from PTree.gempty _ pc] at h
    cases h

/-- **Emitted locations.** If `Q` holds of every local stack slot and of the
colour of every variable an XTL instruction mentions, it holds of every
location in the emitted LTL code. -/
theorem emitLTL_locs (X : XFunction) (col : Coloring) (Q : loc → Prop)
    (hS : ∀ ofs ty, Q (S Local ofs ty))
    (hX : ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, ColQ Q col (xrefs x))
    {tf : LTL.function} {r : Nat × Nat} (h : emitLTL X col = .ok (tf, r)) :
    ∀ pc (L : List LTL.instruction), PTree.get pc tf.fn_code = some L →
      ∀ i ∈ L, ∀ l ∈ emittedLocations i, Q l :=
  emitLTL_forall X col (fun x => ColQ Q col (xrefs x)) (LocsQ Q)
    (fun x n _ _ hx he => emitInstruction_locs Q hS col x n hx he) hX h

end CompCert4Lean.Allocator.Complete.EmissionLocations
