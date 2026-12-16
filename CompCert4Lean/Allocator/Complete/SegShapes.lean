import CompCert4Lean.Allocator.Complete.SpillWindows

/-!
# Shapes of spill code: reload and save chains

Exact run specifications for the helpers `spillInstruction` uses: `reloadValue` (`RL1`), a
`mapM` of it (`RLs`), `saveValue` (`SV`), `reloadBuiltin` and its `mapM` (`RB`, `RBs`) and
`saveBuiltin` (`SB`). Each relates the state before to the state after, with the emitted code,
the fresh temporaries and the equations explicit.
-/

namespace CompCert4Lean.Allocator.Complete.SegShapes

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open Common.AST

variable (spilled : IndexSet)

/-- One `reloadValue v` from `s0` to `s1` returning `v'`: unspilled (nothing happens), reused (an
equation of `v` names `v'`), or fresh (a new temporary `v'` is reloaded and remembered). -/
def RL1 (s0 : SpillState) (v v' : Nat) (s1 : SpillState) : Prop :=
  (spilled.contains v = false ∧ v' = v ∧ s1 = s0) ∨
  (spilled.contains v = true ∧ (∃ e ∈ s0.equations, e.value = v ∧ e.temporary = v') ∧
    s1 = { s0 with reloadsReused := s0.reloadsReused + 1 }) ∨
  (spilled.contains v = true ∧ ∃ info, s0.variables[v]? = some info ∧ v' = s0.variables.size ∧
    s1 = { s0 with variables := s0.variables.push { type := info.type }
                   code := s0.code.push (.reload v v')
                   equations := { value := v, temporary := v' } :: s0.equations })

/-- A chain of `reloadValue`s. -/
inductive RLs : SpillState → List Nat → List Nat → SpillState → Prop
  | nil (s : SpillState) : RLs s [] [] s
  | cons {s0 s1 s2 : SpillState} {v v' : Nat} {vs vs' : List Nat} :
      RL1 spilled s0 v v' s1 → RLs s1 vs vs' s2 → RLs s0 (v :: vs) (v' :: vs') s2

/-- One `saveValue v` from `s0` to `s1` returning `(v', after)`: equations of `v` are killed; if
`v` is spilled, a new temporary `v'` is remembered and `after` spills it to `v`. -/
def SV (s0 : SpillState) (v : Nat) (r : Nat × List XInstruction) (s1 : SpillState) : Prop :=
  (spilled.contains v = false ∧ r = (v, []) ∧
    s1 = { s0 with equations := killEquation v s0.equations }) ∨
  (spilled.contains v = true ∧ ∃ info, s0.variables[v]? = some info ∧
    r = (s0.variables.size, [.spill s0.variables.size v]) ∧
    s1 = { s0 with variables := s0.variables.push { type := info.type }
                   equations := { value := v, temporary := s0.variables.size } ::
                     killEquation v s0.equations })

/-- A `reloadBuiltin` of one argument. -/
def RB : SpillState → builtin_arg Nat → builtin_arg Nat → SpillState → Prop
  | s0, .BA v, a', s1 => ∃ v', a' = .BA v' ∧ RL1 spilled s0 v v' s1
  | s0, .BA_splitlong hi lo, a', s2 => ∃ hi' lo' s1, a' = .BA_splitlong hi' lo' ∧
      RB s0 hi hi' s1 ∧ RB s1 lo lo' s2
  | s0, .BA_addptr hi lo, a', s2 => ∃ hi' lo' s1, a' = .BA_addptr hi' lo' ∧
      RB s0 hi hi' s1 ∧ RB s1 lo lo' s2
  | s0, a, a', s1 => a' = a ∧ s1 = s0

/-- A chain of `reloadBuiltin`s. -/
inductive RBs : SpillState → List (builtin_arg Nat) → List (builtin_arg Nat) → SpillState → Prop
  | nil (s : SpillState) : RBs s [] [] s
  | cons {s0 s1 s2 : SpillState} {a a' : builtin_arg Nat} {as as' : List (builtin_arg Nat)} :
      RB spilled s0 a a' s1 → RBs s1 as as' s2 → RBs s0 (a :: as) (a' :: as') s2

/-- A `saveBuiltin` of a result. -/
def SB : SpillState → builtin_res Nat → builtin_res Nat × List XInstruction → SpillState → Prop
  | s0, .BR v, r, s1 => ∃ v' after, r = (.BR v', after) ∧ SV spilled s0 v (v', after) s1
  | s0, .BR_none, r, s1 => r = (.BR_none, []) ∧ s1 = s0
  | s0, .BR_splitlong hi lo, r, s2 => ∃ hi' lo' c1 c2 s1, r = (.BR_splitlong hi' lo', c1 ++ c2) ∧
      SB s0 hi (hi', c1) s1 ∧ SB s1 lo (lo', c2) s2

/-! ## The run specifications -/

theorem run_pure' {α : Type} {a b : α} {s s' : SpillState}
    (h : (pure a : SpillM α).run s = .ok (b, s')) : b = a ∧ s' = s := by
  have h' : (Except.ok (a, s) : Except String (α × SpillState)) = .ok (b, s') := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1.symm, h'.2.symm⟩

theorem reloadValue_rl1 {s0 s1 : SpillState} {v v' : Nat}
    (h : (reloadValue spilled v).run s0 = .ok (v', s1)) : RL1 spilled s0 v v' s1 := by
  unfold reloadValue at h
  by_cases hc : spilled.contains v = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨st, s1', hg, h⟩ := SpillWindows.run_bind h
    simp only [StateT.run_get, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    split at h
    · next e he =>
      obtain ⟨u, s2, hm, h⟩ := SpillWindows.run_bind h
      simp only [StateT.run_modify, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := run_pure' h
      have hm := List.mem_of_find?_eq_some he
      have hp := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact .inr (.inl ⟨hc, ⟨e, hm, hp.1, rfl⟩, rfl⟩)
    · obtain ⟨t, s2, ht, h⟩ := SpillWindows.run_bind h
      obtain ⟨info, hinfo, rfl, rfl⟩ := Provenance.spillTemporary_run v s0 t s2 ht
      obtain ⟨u, s3, he, h⟩ := SpillWindows.run_bind h
      simp only [emitSpill, StateT.run_modify, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      obtain ⟨u, s4, hr, h⟩ := SpillWindows.run_bind h
      simp only [rememberValue, StateT.run_modify, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .inr (.inr ⟨hc, info, hinfo, rfl, rfl⟩)
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := run_pure' h
    exact .inl ⟨hc, rfl, rfl⟩

theorem reloads_rls : ∀ {vs vs' : List Nat} {s0 s1 : SpillState},
    (vs.mapM (reloadValue spilled)).run s0 = .ok (vs', s1) → RLs spilled s0 vs vs' s1
  | [], vs', s0, s1, h => by
      simp only [List.mapM_nil] at h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .nil _
  | v :: vs, vs', s0, s1, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨v', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨ws, s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .cons (reloadValue_rl1 spilled h1) (reloads_rls h2)

theorem saveValue_sv {s0 s1 : SpillState} {v : Nat} {r : Nat × List XInstruction}
    (h : (saveValue spilled v).run s0 = .ok (r, s1)) : SV spilled s0 v r s1 := by
  unfold saveValue at h
  obtain ⟨u, s2, hk, h⟩ := SpillWindows.run_bind h
  simp only [killValue, StateT.run_modify, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  by_cases hc : spilled.contains v = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨t, s3, ht, h⟩ := SpillWindows.run_bind h
    obtain ⟨info, hinfo, rfl, rfl⟩ := Provenance.spillTemporary_run v _ t s3 ht
    obtain ⟨u, s4, hr, h⟩ := SpillWindows.run_bind h
    simp only [rememberValue, StateT.run_modify, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := run_pure' h
    exact .inr ⟨hc, info, hinfo, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := run_pure' h
    exact .inl ⟨hc, rfl, rfl⟩

theorem reloadBuiltin_rb : ∀ {a a' : builtin_arg Nat} {s0 s1 : SpillState},
    (reloadBuiltin spilled a).run s0 = .ok (a', s1) → RB spilled s0 a a' s1
  | .BA v, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨v', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨v', rfl, reloadValue_rl1 spilled h1⟩
  | .BA_splitlong hi lo, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨hi', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨lo', s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨hi', lo', sm, rfl, reloadBuiltin_rb h1, reloadBuiltin_rb h2⟩
  | .BA_addptr hi lo, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨hi', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨lo', s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨hi', lo', sm, rfl, reloadBuiltin_rb h1, reloadBuiltin_rb h2⟩
  | .BA_int _, a', s0, s1, h | .BA_long _, a', s0, s1, h | .BA_float _, a', s0, s1, h
  | .BA_single _, a', s0, s1, h | .BA_loadstack _ _, a', s0, s1, h
  | .BA_addrstack _, a', s0, s1, h | .BA_loadglobal _ _ _, a', s0, s1, h
  | .BA_addrglobal _ _, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨rfl, rfl⟩

theorem reloadBuiltins_rbs : ∀ {as as' : List (builtin_arg Nat)} {s0 s1 : SpillState},
    (as.mapM (reloadBuiltin spilled)).run s0 = .ok (as', s1) → RBs spilled s0 as as' s1
  | [], as', s0, s1, h => by
      simp only [List.mapM_nil] at h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .nil _
  | a :: as, as', s0, s1, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨a', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨bs, s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .cons (reloadBuiltin_rb spilled h1) (reloadBuiltins_rbs h2)

theorem saveBuiltin_sb : ∀ {res : builtin_res Nat} {r : builtin_res Nat × List XInstruction}
    {s0 s1 : SpillState}, (saveBuiltin spilled res).run s0 = .ok (r, s1) → SB spilled s0 res r s1
  | .BR v, r, s0, s1, h => by
      simp only [saveBuiltin] at h
      obtain ⟨⟨v', after⟩, sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨v', after, rfl, saveValue_sv spilled h1⟩
  | .BR_none, r, s0, s1, h => by
      simp only [saveBuiltin] at h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨rfl, rfl⟩
  | .BR_splitlong hi lo, r, s0, s1, h => by
      simp only [saveBuiltin] at h
      obtain ⟨⟨hi', c1⟩, sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨⟨lo', c2⟩, s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact ⟨hi', lo', c1, c2, sm, rfl, saveBuiltin_sb h1, saveBuiltin_sb h2⟩

/-! ## Summaries -/

/-- What a reload chain does, in aggregate: it appends reloads of fresh temporaries, pushes their
equations, and each result is the unspilled value itself, an existing equation's temporary, or
fresh. -/
structure RLsSum (s0 : SpillState) (vs vs' : List Nat) (s1 : SpillState) : Prop where
  code : ∃ c, s1.code.toList = s0.code.toList ++ c ∧ ∀ ins ∈ c, ∃ v t, ins = .reload v t ∧
    v ∈ vs ∧ spilled.contains v = true ∧ s0.variables.size ≤ t ∧ t < s1.variables.size ∧ t ∈ vs'
  size : s0.variables.size ≤ s1.variables.size
  pre : ∀ i < s0.variables.size, s1.variables[i]? = s0.variables[i]?
  eqs : ∃ N, s1.equations = N ++ s0.equations ∧ ∀ e ∈ N, e.age = 0 ∧
    s0.variables.size ≤ e.temporary ∧ e.temporary < s1.variables.size
  length : vs'.length = vs.length
  res : ∀ v' ∈ vs', (v' ∈ vs ∧ spilled.contains v' = false) ∨
    v' ∈ s0.equations.map (·.temporary) ∨
    (s0.variables.size ≤ v' ∧ v' < s1.variables.size)
  /-- Every variable the chain creates is one of its results. -/
  fresh : ∀ x, s0.variables.size ≤ x → x < s1.variables.size → x ∈ vs'

theorem rls_sum : ∀ {s0 s1 : SpillState} {vs vs' : List Nat}, RLs spilled s0 vs vs' s1 →
    RLsSum spilled s0 vs vs' s1
  | _, _, _, _, .nil s => ⟨⟨[], by simp, by simp⟩, Nat.le_refl _, fun _ _ => rfl,
      ⟨[], by simp, by simp⟩, rfl, by simp, fun _ h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
  | s0, s2, v :: vs, v' :: vs', .cons (s1 := s1) h1 hr => by
      have ih := rls_sum hr
      obtain ⟨c, hc, hci⟩ := ih.code
      obtain ⟨N, hN, hNi⟩ := ih.eqs
      -- facts about the first step
      have step : s0.variables.size ≤ s1.variables.size ∧
          (∀ i < s0.variables.size, s1.variables[i]? = s0.variables[i]?) ∧
          (∃ c1, s1.code.toList = s0.code.toList ++ c1 ∧ ∀ ins ∈ c1, ins = .reload v v' ∧
            spilled.contains v = true ∧ s0.variables.size ≤ v' ∧ v' < s1.variables.size) ∧
          (∃ N1, s1.equations = N1 ++ s0.equations ∧ ∀ e ∈ N1, e.age = 0 ∧
            s0.variables.size ≤ e.temporary ∧ e.temporary < s1.variables.size) ∧
          ((v' = v ∧ spilled.contains v' = false) ∨ v' ∈ s0.equations.map (·.temporary) ∨
            (s0.variables.size ≤ v' ∧ v' < s1.variables.size)) ∧
          (∀ x, s0.variables.size ≤ x → x < s1.variables.size → x = v') := by
        rcases h1 with ⟨hsp, rfl, rfl⟩ | ⟨hsp, ⟨e, he, -, rfl⟩, rfl⟩ | ⟨hsp, info, -, rfl, rfl⟩
        · exact ⟨Nat.le_refl _, fun _ _ => rfl, ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩,
            .inl ⟨rfl, hsp⟩, fun _ h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
        · exact ⟨Nat.le_refl _, fun _ _ => rfl, ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩,
            .inr (.inl (List.mem_map_of_mem he)), fun _ h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
        · refine ⟨by simp, fun i hi => by simp [Array.getElem?_push, show i ≠ s0.variables.size by omega],
            ⟨[.reload v s0.variables.size], by simp, fun ins hi => ?_⟩,
            ⟨[{ value := v, temporary := s0.variables.size }], by simp, by simp⟩,
            .inr (.inr ⟨Nat.le_refl _, by simp⟩), fun x h1 h2 => by simp at h2; omega⟩
          simp only [List.mem_singleton] at hi; subst hi
          exact ⟨rfl, hsp, Nat.le_refl _, by simp⟩
      obtain ⟨hs1, hp1, ⟨c1, hc1, hc1i⟩, ⟨N1, hN1, hN1i⟩, hv', hf1⟩ := step
      refine ⟨⟨c1 ++ c, by rw [hc, hc1, List.append_assoc], fun ins hi => ?_⟩,
        Nat.le_trans hs1 ih.size, fun i hi => (ih.pre i (by omega)).trans (hp1 i hi),
        ⟨N ++ N1, by rw [hN, hN1, List.append_assoc], fun e he => ?_⟩, by simp [ih.length],
        fun w hw => ?_, fun x h1 h2 => ?_⟩
      · rcases List.mem_append.1 hi with hi | hi
        · obtain ⟨rfl, hsp, h0, h1'⟩ := hc1i ins hi
          exact ⟨v, v', rfl, List.mem_cons_self, hsp, h0, Nat.lt_of_lt_of_le h1' ih.size,
            List.mem_cons_self⟩
        · obtain ⟨x, t, rfl, hx, hsp, h0, h1', ht⟩ := hci ins hi
          exact ⟨x, t, rfl, List.mem_cons_of_mem _ hx, hsp, Nat.le_trans hs1 h0, h1',
            List.mem_cons_of_mem _ ht⟩
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨h0, h1', h2⟩ := hNi e he
          exact ⟨h0, Nat.le_trans hs1 h1', h2⟩
        · obtain ⟨h0, h1', h2⟩ := hN1i e he
          exact ⟨h0, h1', Nat.lt_of_lt_of_le h2 ih.size⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · rcases hv' with ⟨rfl, hsp⟩ | h | ⟨h0, h1'⟩
          · exact .inl ⟨List.mem_cons_self, hsp⟩
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨h0, Nat.lt_of_lt_of_le h1' ih.size⟩)
        · rcases ih.res w hw with ⟨hx, hsp⟩ | hx | ⟨h0, h1'⟩
          · exact .inl ⟨List.mem_cons_of_mem _ hx, hsp⟩
          · rw [hN1, List.map_append, List.mem_append] at hx
            rcases hx with hx | hx
            · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
              obtain ⟨-, h0, h1'⟩ := hN1i e he
              exact .inr (.inr ⟨h0, Nat.lt_of_lt_of_le h1' ih.size⟩)
            · exact .inr (.inl hx)
          · exact .inr (.inr ⟨Nat.le_trans hs1 h0, h1'⟩)

      · by_cases hx : x < s1.variables.size
        · exact List.mem_cons.2 (.inl (hf1 x h1 hx))
        · exact List.mem_cons_of_mem _ (ih.fresh x (Nat.le_of_not_lt hx) h2)

end CompCert4Lean.Allocator.Complete.SegShapes
