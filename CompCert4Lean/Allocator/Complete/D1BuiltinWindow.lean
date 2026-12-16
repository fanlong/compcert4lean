import CompCert4Lean.Allocator.Complete.SegShapes
import CompCert4Lean.Allocator.Complete.SpillExpansion

set_option autoImplicit false

/-!
# The spill window of a builtin

`builtin_window` and `annot_window` give the exact run of `spillInstruction` on a builtin: trim
(and, around inline assembly and memcpy, clear) the equations, reload the operands (`RBs`, and
`RLs` on `params_of_builtin_args`), save the results (`SB`), emit the builtin and the saves.
`RLsF` sharpens `RLs` with the matched equation being `find?`'s first match; along it reloads are
functional in the value (`reload_functional`), and in a non-clearing window with a simple result
the fresh reload temporaries are counted by the age-`0` equations at the end (`fresh_pushed`).
`builtin_fresh` and `annot_fresh` list the window's fresh variables, reloads and saves.
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean.Allocator.Complete SegShapes
open Common.AST

/-- The body of `spillInstruction` for a builtin that needs registers. -/
def regBody (spilled : IndexSet) (external : external_function) (arguments : List (builtin_arg Nat))
    (result : builtin_res Nat) : SpillM Unit := do
      if clearsAroundBuiltin external then
        modify fun state => { state with equations := [] }
      let arguments ← arguments.mapM (reloadBuiltin spilled)
      let (result, after) ← saveBuiltin spilled result
      emitSpill (.builtin external arguments result)
      after.forM emitSpill
      if clearsAroundBuiltin external then
        modify fun state => { state with equations := [] }

/-- A debug builtin first drops the equations of its arguments. -/
def annotKill (external : external_function) (arguments : List (builtin_arg Nat)) : SpillM Unit :=
  match external with
  | .EF_debug .. => (params_of_builtin_args arguments).forM killValue
  | _ => pure ()

/-- The body of `spillInstruction` for an annotation or debug builtin. -/
def annotBody (spilled : IndexSet) (external : external_function) (arguments : List (builtin_arg Nat))
    (result : builtin_res Nat) : SpillM Unit := do
      annotKill external arguments
      let (result, after) ← saveBuiltin spilled result
      emitSpill (.builtin external arguments result)
      after.forM emitSpill

theorem spill_reg (spilled : IndexSet) (maxAge : Nat) {ext : external_function}
    (args : List (builtin_arg Nat)) (res : builtin_res Nat) (hn : builtinNeedsRegisters ext = true) :
    spillInstruction spilled maxAge (.builtin ext args res) =
      (do modify fun state => { state with equations := trimEquations 3 maxAge state.equations }
          regBody spilled ext args res) := by
  cases ext <;> first | rfl | simp [builtinNeedsRegisters] at hn

theorem spill_annot (spilled : IndexSet) (maxAge : Nat) {ext : external_function}
    (args : List (builtin_arg Nat)) (res : builtin_res Nat) (hn : builtinNeedsRegisters ext = false) :
    spillInstruction spilled maxAge (.builtin ext args res) =
      (do modify fun state => { state with equations := trimEquations 3 maxAge state.equations }
          annotBody spilled ext args res) := by
  cases ext <;> first | rfl | simp [builtinNeedsRegisters] at hn


theorem run_modify' {f : SpillState → SpillState} {s s' : SpillState} {u : PUnit}
    (h : (modify f : SpillM PUnit).run s = .ok (u, s')) : s' = f s := by
  have h' : (Except.ok (PUnit.unit, f s) : Except String (PUnit × SpillState)) = .ok (u, s') := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  exact h'.2.symm

/-- What follows the leading clear in `regBody`. -/
def restBody (spilled : IndexSet) (external : external_function) (arguments : List (builtin_arg Nat))
    (result : builtin_res Nat) : SpillM Unit := do
      let arguments ← arguments.mapM (reloadBuiltin spilled)
      let (result, after) ← saveBuiltin spilled result
      emitSpill (.builtin external arguments result)
      after.forM emitSpill
      if clearsAroundBuiltin external then
        modify fun state => { state with equations := [] }

theorem regBody_eq (spilled : IndexSet) (ext : external_function) (args : List (builtin_arg Nat))
    (res : builtin_res Nat) :
    regBody spilled ext args res = if clearsAroundBuiltin ext then
      ((modify fun state => { state with equations := [] }) >>= fun _ => restBody spilled ext args res)
      else restBody spilled ext args res := by
  unfold regBody restBody
  split <;> rfl

theorem run_forM_emit : ∀ (l : List XInstruction) {s s' : SpillState},
    (l.forM emitSpill).run s = .ok ((), s') →
    s'.variables = s.variables ∧ s'.equations = s.equations ∧ s'.code.toList = s.code.toList ++ l
  | [], s, s', h => by
      obtain ⟨-, rfl⟩ := run_pure' (a := PUnit.unit) h
      simp
  | a :: l, s, s', h => by
      obtain ⟨s1, h1, h2⟩ := SpillWindows.run_forM_cons h
      have e1 := run_modify' h1
      obtain ⟨f1, f2, f3⟩ := run_forM_emit l h2
      subst e1
      refine ⟨f1, f2, ?_⟩
      rw [f3]; simp


/-! ## Reload chains with the matched equation -/

/-- The equation test `reloadValue` reuses with. -/
def pred (V : Array Variable) (v : Nat) (e : Equation) : Bool :=
  e.value == v && reuseClass V e.temporary == reuseClass V v

/-- `RL1` sharpened: the reused equation is the first match, and a fresh reload found none. -/
def RL1F (spilled : IndexSet) (s0 : SpillState) (v v' : Nat) (s1 : SpillState) : Prop :=
  (spilled.contains v = false ∧ v' = v ∧ s1 = s0) ∨
  (spilled.contains v = true ∧
    (∃ e, s0.equations.find? (pred s0.variables v) = some e ∧ e.temporary = v') ∧
    s1 = { s0 with reloadsReused := s0.reloadsReused + 1 }) ∨
  (spilled.contains v = true ∧ s0.equations.find? (pred s0.variables v) = none ∧
    ∃ info, s0.variables[v]? = some info ∧ v' = s0.variables.size ∧
    s1 = { s0 with variables := s0.variables.push { type := info.type }
                   code := s0.code.push (.reload v v')
                   equations := { value := v, temporary := v' } :: s0.equations })

/-- A chain of `reloadValue`s, with `RL1F` steps. -/
inductive RLsF (spilled : IndexSet) : SpillState → List Nat → List Nat → SpillState → Prop
  | nil (s : SpillState) : RLsF spilled s [] [] s
  | cons {s0 s1 s2 : SpillState} {v v' : Nat} {vs vs' : List Nat} :
      RL1F spilled s0 v v' s1 → RLsF spilled s1 vs vs' s2 → RLsF spilled s0 (v :: vs) (v' :: vs') s2

theorem reloadValue_rl1f {spilled : IndexSet} {s0 s1 : SpillState} {v v' : Nat}
    (h : (reloadValue spilled v).run s0 = .ok (v', s1)) : RL1F spilled s0 v v' s1 := by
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
      exact .inr (.inl ⟨hc, ⟨e, he, rfl⟩, rfl⟩)
    · next hnone =>
      have hf : s0.equations.find? (pred s0.variables v) = none := by
        cases hx : s0.equations.find? (pred s0.variables v) with
        | none => rfl
        | some e => exact absurd hx (hnone e)
      obtain ⟨t, s2, ht, h⟩ := SpillWindows.run_bind h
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
      exact .inr (.inr ⟨hc, hf, info, hinfo, rfl, rfl⟩)
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := run_pure' h
    exact .inl ⟨hc, rfl, rfl⟩

theorem RL1F.rl1 {spilled : IndexSet} {s0 s1 : SpillState} {v v' : Nat}
    (h : RL1F spilled s0 v v' s1) : RL1 spilled s0 v v' s1 := by
  rcases h with h | ⟨hc, ⟨e, he, rfl⟩, rfl⟩ | ⟨hc, -, h⟩
  · exact .inl h
  · have hp := List.find?_some he
    simp only [pred, Bool.and_eq_true, beq_iff_eq] at hp
    exact .inr (.inl ⟨hc, ⟨e, List.mem_of_find?_eq_some he, hp.1, rfl⟩, rfl⟩)
  · exact .inr (.inr ⟨hc, h⟩)

theorem RLsF.rls {spilled : IndexSet} : ∀ {s0 s1 : SpillState} {vs vs' : List Nat},
    RLsF spilled s0 vs vs' s1 → RLs spilled s0 vs vs' s1
  | _, _, _, _, .nil s => .nil s
  | _, _, _, _, .cons h1 hr => .cons h1.rl1 hr.rls

theorem RLsF.append {spilled : IndexSet} : ∀ {s0 s1 s2 : SpillState} {xs xs' ys ys' : List Nat},
    RLsF spilled s0 xs xs' s1 → RLsF spilled s1 ys ys' s2 →
    RLsF spilled s0 (xs ++ ys) (xs' ++ ys') s2
  | _, _, _, _, _, _, _, .nil _, h => h
  | _, _, _, _, _, _, _, .cons h1 hr, h => .cons h1 (RLsF.append hr h)

theorem rls_append {spilled : IndexSet} : ∀ {s0 s1 s2 : SpillState} {xs xs' ys ys' : List Nat},
    RLs spilled s0 xs xs' s1 → RLs spilled s1 ys ys' s2 →
    RLs spilled s0 (xs ++ ys) (xs' ++ ys') s2
  | _, _, _, _, _, _, _, .nil _, h => h
  | _, _, _, _, _, _, _, .cons h1 hr, h => .cons h1 (rls_append hr h)

theorem params_cons (a : builtin_arg Nat) (as : List (builtin_arg Nat)) :
    params_of_builtin_args (a :: as) = params_of_builtin_arg a ++ params_of_builtin_args as := rfl

theorem reloadBuiltin_rlsf {spilled : IndexSet} : ∀ {a a' : builtin_arg Nat} {s0 s1 : SpillState},
    (reloadBuiltin spilled a).run s0 = .ok (a', s1) →
    RLsF spilled s0 (params_of_builtin_arg a) (params_of_builtin_arg a') s1
  | .BA v, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨v', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .cons (reloadValue_rl1f h1) (.nil _)
  | .BA_splitlong hi lo, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨hi', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨lo', s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact (reloadBuiltin_rlsf h1).append (reloadBuiltin_rlsf h2)
  | .BA_addptr hi lo, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨hi', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨lo', s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact (reloadBuiltin_rlsf h1).append (reloadBuiltin_rlsf h2)
  | .BA_int _, a', s0, s1, h | .BA_long _, a', s0, s1, h | .BA_float _, a', s0, s1, h
  | .BA_single _, a', s0, s1, h | .BA_loadstack _ _, a', s0, s1, h
  | .BA_addrstack _, a', s0, s1, h | .BA_loadglobal _ _ _, a', s0, s1, h
  | .BA_addrglobal _ _, a', s0, s1, h => by
      simp only [reloadBuiltin] at h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .nil _

theorem reloadBuiltins_rlsf {spilled : IndexSet} :
    ∀ {as as' : List (builtin_arg Nat)} {s0 s1 : SpillState},
    (as.mapM (reloadBuiltin spilled)).run s0 = .ok (as', s1) →
    RLsF spilled s0 (params_of_builtin_args as) (params_of_builtin_args as') s1
  | [], as', s0, s1, h => by
      simp only [List.mapM_nil] at h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      exact .nil _
  | a :: as, as', s0, s1, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨a', sm, h1, h⟩ := SpillWindows.run_bind h
      obtain ⟨bs, s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure' h
      rw [params_cons, params_cons]
      exact (reloadBuiltin_rlsf h1).append (reloadBuiltins_rlsf h2)

/-- **`RB` gives a reload chain on the operands.** -/
theorem rb_rls {spilled : IndexSet} : ∀ {a a' : builtin_arg Nat} {s0 s1 : SpillState},
    RB spilled s0 a a' s1 →
    RLs spilled s0 (params_of_builtin_arg a) (params_of_builtin_arg a') s1
  | .BA v, a', s0, s1, h => by
      obtain ⟨v', rfl, h⟩ := h
      exact .cons h (.nil _)
  | .BA_splitlong hi lo, a', s0, s2, h => by
      obtain ⟨hi', lo', s1, rfl, h1, h2⟩ := h
      exact rls_append (rb_rls h1) (rb_rls h2)
  | .BA_addptr hi lo, a', s0, s2, h => by
      obtain ⟨hi', lo', s1, rfl, h1, h2⟩ := h
      exact rls_append (rb_rls h1) (rb_rls h2)
  | .BA_int _, a', s0, s1, h | .BA_long _, a', s0, s1, h | .BA_float _, a', s0, s1, h
  | .BA_single _, a', s0, s1, h | .BA_loadstack _ _, a', s0, s1, h
  | .BA_addrstack _, a', s0, s1, h | .BA_loadglobal _ _ _, a', s0, s1, h
  | .BA_addrglobal _ _, a', s0, s1, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact .nil _

theorem rbs_rls {spilled : IndexSet} : ∀ {as as' : List (builtin_arg Nat)} {s0 s1 : SpillState},
    RBs spilled s0 as as' s1 →
    RLs spilled s0 (params_of_builtin_args as) (params_of_builtin_args as') s1
  | _, _, _, _, .nil s => .nil s
  | _, _, _, _, .cons h1 hr => by
      rw [params_cons, params_cons]
      exact rls_append (rb_rls h1) (rbs_rls hr)

/-! ## Saves of a builtin result -/

theorem sb_facts {spilled : IndexSet} : ∀ {res : builtin_res Nat}
    {r : builtin_res Nat × List XInstruction} {s1 s2 : SpillState}, SB spilled s1 res r s2 →
    s2.code = s1.code ∧ s1.variables.size ≤ s2.variables.size ∧
    (∀ t, s1.variables.size ≤ t → t < s2.variables.size → t ∈ params_of_builtin_res r.1) ∧
    (∀ ins ∈ r.2, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res r.1 ∧
      s1.variables.size ≤ t ∧ v ∈ params_of_builtin_res res ∧ spilled.contains v = true)
  | .BR v, r, s1, s2, h => by
      obtain ⟨v', after, rfl, h⟩ := h
      rcases h with ⟨hc, hr, rfl⟩ | ⟨hc, info, hi, hr, rfl⟩
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨rfl, Nat.le_refl _, fun t h1 h2 => absurd h2 (by simp; omega), by simp⟩
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨rfl, by simp, fun t h1 h2 => ?_, ?_⟩
        · simp only [Array.size_push] at h2
          simp only [params_of_builtin_res, List.mem_singleton]; omega
        · intro ins hins
          simp only [List.mem_singleton] at hins
          exact ⟨_, _, hins, by simp [params_of_builtin_res], Nat.le_refl _,
            by simp [params_of_builtin_res], hc⟩
  | .BR_none, r, s1, s2, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Nat.le_refl _, fun t h1 h2 => absurd h2 (by omega), by simp⟩
  | .BR_splitlong hi lo, r, s0, s2, h => by
      obtain ⟨hi', lo', c1, c2, s1, rfl, h1, h2⟩ := h
      obtain ⟨a1, b1, c1', d1⟩ := sb_facts h1
      obtain ⟨a2, b2, c2', d2⟩ := sb_facts h2
      refine ⟨a2.trans a1, Nat.le_trans b1 b2, fun t ht1 ht2 => ?_, fun ins hins => ?_⟩
      · simp only [params_of_builtin_res, List.mem_append]
        by_cases ht : t < s1.variables.size
        · exact .inl (c1' t ht1 ht)
        · exact .inr (c2' t (by omega) ht2)
      · simp only [List.mem_append] at hins
        rcases hins with hins | hins
        · obtain ⟨t, v, e, h1, h2, h3, h4⟩ := d1 ins hins
          exact ⟨t, v, e, by simp [params_of_builtin_res, h1], h2,
            by simp [params_of_builtin_res, h3], h4⟩
        · obtain ⟨t, v, e, h1, h2, h3, h4⟩ := d2 ins hins
          exact ⟨t, v, e, by simp [params_of_builtin_res, h1], by omega,
            by simp [params_of_builtin_res, h3], h4⟩

/-! ## The windows -/

/-- **Window of a register builtin.** -/
theorem builtin_window {spilled : IndexSet} {maxAge : Nat} {ext : external_function}
    {args : List (builtin_arg Nat)} {res : builtin_res Nat} {s s' : SpillState}
    (hn : builtinNeedsRegisters ext = true)
    (h : (spillInstruction spilled maxAge (.builtin ext args res)).run s = .ok ((), s')) :
    ∃ (s0 s1 s2 : SpillState) (args' : List (builtin_arg Nat)) (res' : builtin_res Nat)
      (after : List XInstruction),
      s0.variables = s.variables ∧ s0.code = s.code ∧
      s0.equations = (if clearsAroundBuiltin ext then [] else trimEquations 3 maxAge s.equations) ∧
      SegShapes.RBs spilled s0 args args' s1 ∧
      SegShapes.RLs spilled s0 (params_of_builtin_args args) (params_of_builtin_args args') s1 ∧
      SegShapes.SB spilled s1 res (res', after) s2 ∧ s2.code = s1.code ∧
      s'.variables = s2.variables ∧
      s'.equations = (if clearsAroundBuiltin ext then [] else s2.equations) ∧
      s'.code.toList = s1.code.toList ++ .builtin ext args' res' :: after ∧
      RLsF spilled s0 (params_of_builtin_args args) (params_of_builtin_args args') s1 := by
  rw [spill_reg spilled maxAge args res hn] at h
  obtain ⟨_, sa, h1, h⟩ := SpillWindows.run_bind h
  have e1 := run_modify' h1
  rw [regBody_eq] at h
  obtain ⟨s0, hs0, h⟩ : ∃ s0, s0 = (if clearsAroundBuiltin ext then { sa with equations := [] }
      else sa) ∧ (restBody spilled ext args res).run s0 = .ok ((), s') := by
    split at h
    · next hc =>
      obtain ⟨_, sb, h2, h⟩ := SpillWindows.run_bind h
      have e2 := run_modify' h2
      exact ⟨sb, by simp only [hc, ↓reduceIte, e2], h⟩
    · next hc => exact ⟨sa, by simp only [hc, Bool.false_eq_true, ↓reduceIte], h⟩
  unfold restBody at h
  obtain ⟨args', s1, hr, h⟩ := SpillWindows.run_bind h
  obtain ⟨⟨res', after⟩, s2, hs, h⟩ := SpillWindows.run_bind h
  obtain ⟨_, s3, he, h⟩ := SpillWindows.run_bind h
  have e3 := run_modify' he
  obtain ⟨_, s4, hf, h⟩ := SpillWindows.run_bind h
  obtain ⟨f1, f2, f3⟩ := run_forM_emit after hf
  have hfin : s' = if clearsAroundBuiltin ext then { s4 with equations := [] } else s4 := by
    split at h
    · next hc => simp only [hc, ↓reduceIte]; exact run_modify' h
    · next hc => simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact (run_pure' h).2
  have hsb := saveBuiltin_sb spilled hs
  obtain ⟨c2, -, -, -⟩ := sb_facts hsb
  have hrbs := reloadBuiltins_rbs spilled hr
  refine ⟨s0, s1, s2, args', res', after, ?_, ?_, ?_, hrbs, rbs_rls hrbs, hsb, c2, ?_, ?_, ?_,
    reloadBuiltins_rlsf hr⟩
  · by_cases hc : clearsAroundBuiltin ext = true <;> simp [hs0, e1, hc]
  · by_cases hc : clearsAroundBuiltin ext = true <;> simp [hs0, e1, hc]
  · by_cases hc : clearsAroundBuiltin ext = true <;> simp [hs0, e1, hc]
  · by_cases hc : clearsAroundBuiltin ext = true <;> simp [hfin, hc, f1, e3]
  · by_cases hc : clearsAroundBuiltin ext = true <;> simp [hfin, hc, f2, e3]
  · have : s'.code = s4.code := by
      by_cases hc : clearsAroundBuiltin ext = true <;> simp [hfin, hc]
    rw [this, f3, e3, ← c2]; simp

theorem run_forM_kill : ∀ (l : List Nat) {s s' : SpillState},
    (l.forM killValue : SpillM PUnit).run s = .ok ((), s') →
      s'.variables = s.variables ∧ s'.code = s.code
  | [], s, s', h => by
      obtain ⟨-, rfl⟩ := run_pure' (a := PUnit.unit) h; exact ⟨rfl, rfl⟩
  | v :: l, s, s', h => by
      simp only [List.forM] at h
      obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
      have e1 := run_modify' h1
      obtain ⟨a, b⟩ := run_forM_kill l h
      subst e1
      exact ⟨a, b⟩

/-- **Window of an annotation or debug builtin.** -/
theorem annot_window {spilled : IndexSet} {maxAge : Nat} {ext : external_function}
    {args : List (builtin_arg Nat)} {res : builtin_res Nat} {s s' : SpillState}
    (hn : builtinNeedsRegisters ext = false)
    (h : (spillInstruction spilled maxAge (.builtin ext args res)).run s = .ok ((), s')) :
    ∃ (s0 s2 : SpillState) (res' : builtin_res Nat) (after : List XInstruction),
      s0.variables = s.variables ∧ s0.code = s.code ∧
      SegShapes.SB spilled s0 res (res', after) s2 ∧ s2.code = s0.code ∧
      s'.variables = s2.variables ∧ s'.equations = s2.equations ∧
      s'.code.toList = s0.code.toList ++ .builtin ext args res' :: after := by
  rw [spill_annot spilled maxAge args res hn] at h
  obtain ⟨_, sa, h1, h⟩ := SpillWindows.run_bind h
  have e1 := run_modify' h1
  unfold annotBody at h
  obtain ⟨_, s0, hk, h⟩ := SpillWindows.run_bind h
  have hk' : s0.variables = sa.variables ∧ s0.code = sa.code := by
    unfold annotKill at hk
    split at hk
    · exact run_forM_kill _ hk
    · obtain ⟨-, rfl⟩ := run_pure' hk; exact ⟨rfl, rfl⟩
  obtain ⟨⟨res', after⟩, s2, hs, h⟩ := SpillWindows.run_bind h
  obtain ⟨_, s3, he, h⟩ := SpillWindows.run_bind h
  have e3 := run_modify' he
  obtain ⟨f1, f2, f3⟩ := run_forM_emit after h
  have hsb := saveBuiltin_sb spilled hs
  obtain ⟨c2, -, -, -⟩ := sb_facts hsb
  refine ⟨s0, s2, res', after, by simp [hk'.1, e1], by simp [hk'.2, e1], hsb, c2,
    by simp [f1, e3], by simp [f2, e3], ?_⟩
  rw [f3, e3, ← c2]; simp


/-! ## Reloads are functional in the value -/

theorem reuseClass_push (V : Array Variable) (x : Variable) {i : Nat} (hi : i < V.size) :
    reuseClass (V.push x) i = reuseClass V i := by
  simp [reuseClass, Array.getElem?_push, Nat.ne_of_lt hi]

theorem reuseClass_unfixed {V : Array Variable} {v : Nat} {x : Variable} (hx : V[v]? = some x)
    (hf : ∀ m, x.fixed ≠ some (.R m)) : reuseClass V v = registerClass x.type := by
  unfold reuseClass
  rw [hx]
  simp only [Option.getD_some]
  try split
  all_goals first | rfl | (next m h => exact absurd h (hf m))

theorem find?_congr {p q : Equation → Bool} : ∀ {l : List Equation},
    (∀ e ∈ l, p e = q e) → l.find? p = l.find? q
  | [], _ => rfl
  | e :: l, h => by
      simp only [List.find?_cons, h e List.mem_cons_self]
      rw [find?_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem pred_push (V : Array Variable) (x : Variable) {u : Nat} {e : Equation}
    (he : e.temporary < V.size) (hu : u < V.size) : pred (V.push x) u e = pred V u e := by
  simp only [pred, reuseClass_push V x he, reuseClass_push V x hu]

/-- Equation temporaries are variables. -/
def TempsIn (s : SpillState) : Prop := ∀ e ∈ s.equations, e.temporary < s.variables.size

/-- The hypotheses on the reloaded values: variables, and spilled ones not register-fixed. -/
def ValsOK (spilled : IndexSet) (s : SpillState) (vs : List Nat) : Prop :=
  ∀ v ∈ vs, v < s.variables.size ∧ (spilled.contains v = true →
    ∃ x, s.variables[v]? = some x ∧ ∀ m, x.fixed ≠ some (.R m))

/-- One reload step, summarised. -/
theorem rl1f_step {spilled : IndexSet} {s0 s1 : SpillState} {v v' : Nat}
    (h : RL1F spilled s0 v v' s1) (hinv : TempsIn s0) (hv : v < s0.variables.size)
    (hx : spilled.contains v = true → ∃ x, s0.variables[v]? = some x ∧ ∀ m, x.fixed ≠ some (.R m)) :
    s0.variables.size ≤ s1.variables.size ∧
    (∀ i < s0.variables.size, s1.variables[i]? = s0.variables[i]?) ∧ TempsIn s1 ∧
    (∀ u e, u < s0.variables.size → s0.equations.find? (pred s0.variables u) = some e →
      s1.equations.find? (pred s1.variables u) = some e) ∧
    ((s1.equations = s0.equations ∧ s1.variables.size = s0.variables.size) ∨
      (spilled.contains v = true ∧ s0.equations.find? (pred s0.variables v) = none ∧
        v' = s0.variables.size ∧ s1.variables.size = s0.variables.size + 1 ∧
        s1.equations = { value := v, temporary := s0.variables.size } :: s0.equations)) ∧
    (spilled.contains v = true → ∃ e, s1.equations.find? (pred s1.variables v) = some e ∧
      e.temporary = v') ∧
    (spilled.contains v = false → v' = v) := by
  rcases h with ⟨hc, rfl, rfl⟩ | ⟨hc, ⟨e, he, rfl⟩, rfl⟩ | ⟨hc, hnone, info, hinfo, rfl, rfl⟩
  · refine ⟨Nat.le_refl _, fun _ _ => rfl, hinv, fun _ _ _ h => h, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro h; rw [hc] at h; cases h
    · intro _; rfl
  · refine ⟨Nat.le_refl _, fun _ _ => rfl, hinv, fun _ _ _ h => h, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · exact fun _ => ⟨e, he, rfl⟩
    · intro h; rw [hc] at h; cases h
  · have hpre : ∀ i < s0.variables.size,
        (s0.variables.push { type := info.type })[i]? = s0.variables[i]? := fun i hi => by
      simp [Array.getElem?_push, Nat.ne_of_lt hi]
    refine ⟨by simp, hpre, fun e he => ?_, fun u e hu hf => ?_, .inr ⟨hc, hnone, rfl, by simp, rfl⟩,
      fun _ => ⟨{ value := v, temporary := s0.variables.size }, ?_, rfl⟩,
      fun h => by rw [hc] at h; cases h⟩
    · simp only [List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · have := hinv e he; simp; omega
    · have huv : u ≠ v := by
        rintro rfl; rw [hnone] at hf; cases hf
      simp only [List.find?_cons]
      have : pred (s0.variables.push { type := info.type }) u
          { value := v, temporary := s0.variables.size } = false := by
        simp [pred, Ne.symm huv]
      rw [this]
      dsimp only
      rw [← hf]
      exact find?_congr fun e he => pred_push _ _ (hinv e he) hu
    · simp only [List.find?_cons]
      obtain ⟨x, hx', hfx⟩ := hx hc
      rw [hinfo] at hx'; cases hx'
      have : pred (s0.variables.push { type := info.type }) v
          { value := v, temporary := s0.variables.size } = true := by
        simp only [pred, beq_self_eq_true, Bool.true_and, beq_iff_eq]
        rw [reuseClass_push _ _ hv, reuseClass_unfixed hinfo hfx]
        simp [reuseClass]
      rw [this]

/-- What a sharpened reload chain does. -/
structure FSum (spilled : IndexSet) (s0 : SpillState) (vs vs' : List Nat) (s1 : SpillState) :
    Prop where
  size : s0.variables.size ≤ s1.variables.size
  pre : ∀ i < s0.variables.size, s1.variables[i]? = s0.variables[i]?
  inv : TempsIn s1
  eqs : ∃ N, s1.equations = N ++ s0.equations ∧ (N.map (·.value)).Nodup ∧
    (∀ e ∈ N, e.age = 0 ∧ e.value ∈ vs ∧ spilled.contains e.value = true ∧
      s0.variables.size ≤ e.temporary ∧ s0.equations.find? (pred s0.variables e.value) = none) ∧
    (∀ t, s0.variables.size ≤ t → t < s1.variables.size → t ∈ N.map (·.temporary))
  persist : ∀ u e, u < s0.variables.size → s0.equations.find? (pred s0.variables u) = some e →
    s1.equations.find? (pred s1.variables u) = some e
  final : ∀ (i v w : Nat), vs[i]? = some v → vs'[i]? = some w → spilled.contains v = true →
    ∃ e, s1.equations.find? (pred s1.variables v) = some e ∧ e.temporary = w
  unsp : ∀ (i v w : Nat), vs[i]? = some v → vs'[i]? = some w → spilled.contains v = false → w = v

theorem fsum {spilled : IndexSet} : ∀ {s0 s1 : SpillState} {vs vs' : List Nat},
    RLsF spilled s0 vs vs' s1 → TempsIn s0 → ValsOK spilled s0 vs → FSum spilled s0 vs vs' s1
  | _, _, _, _, .nil s, hinv, _ => ⟨Nat.le_refl _, fun _ _ => rfl, hinv,
      ⟨[], by simp, by simp, by simp, fun t h1 h2 => absurd h2 (by omega)⟩,
      fun _ _ _ h => h, fun i v w _ h => by simp at h, fun i v w _ h => by simp at h⟩
  | s0, s1, v :: vs, v' :: vs', .cons (s1 := sm) h1 hr, hinv, hok => by
      obtain ⟨hv, hx⟩ := hok v List.mem_cons_self
      obtain ⟨st1, st2, st3, st4, st5, st6, st7⟩ := rl1f_step h1 hinv hv hx
      have hok' : ValsOK spilled sm vs := fun u hu => by
        obtain ⟨a, b⟩ := hok u (List.mem_cons_of_mem _ hu)
        refine ⟨Nat.lt_of_lt_of_le a st1, fun hc => ?_⟩
        rw [st2 u a]; exact b hc
      have ih := fsum hr st3 hok'
      obtain ⟨N, hN, hnd, hNi, hNr⟩ := ih.eqs
      refine ⟨Nat.le_trans st1 ih.size, fun i hi => (ih.pre i (by omega)).trans (st2 i hi), ih.inv,
        ?_, fun u e hu hf => ih.persist u e (by omega) (st4 u e hu hf), ?_, ?_⟩
      · -- the pushed equations
        have hNi' : ∀ e ∈ N, e.age = 0 ∧ e.value ∈ v :: vs ∧ spilled.contains e.value = true ∧
            s0.variables.size ≤ e.temporary ∧
            s0.equations.find? (pred s0.variables e.value) = none := fun e he => by
          obtain ⟨a, b, c, d, f⟩ := hNi e he
          refine ⟨a, List.mem_cons_of_mem _ b, c, by omega, ?_⟩
          cases hg : s0.equations.find? (pred s0.variables e.value) with
          | none => rfl
          | some g =>
              rw [st4 _ g (hok _ (List.mem_cons_of_mem _ b)).1 hg] at f; cases f
        rcases st5 with ⟨he, hs⟩ | ⟨hc, hnone, rfl, hs, he⟩
        · refine ⟨N, by rw [hN, he], hnd, hNi', fun t h1 h2 => hNr t (by omega) h2⟩
        · refine ⟨N ++ [{ value := v, temporary := s0.variables.size }], by rw [hN, he]; simp,
            ?_, fun e he => ?_, fun t h1 h2 => ?_⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨hnd, by simp, ?_⟩
            intro a ha b hb
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            subst hb
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
            intro hev
            obtain ⟨g, hg, -⟩ := st6 hc
            have := (hNi e he).2.2.2.2
            rw [hev, hg] at this; cases this
          · rcases List.mem_append.1 he with he | he
            · exact hNi' e he
            · simp only [List.mem_singleton] at he; subst he
              exact ⟨rfl, List.mem_cons_self, hc, Nat.le_refl _, hnone⟩
          · rw [List.map_append, List.mem_append]
            by_cases ht : t < sm.variables.size
            · exact .inr (by simp; omega)
            · exact .inl (hNr t (by omega) h2)
      · intro i u w hi hw hc
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hw
            subst hi hw
            obtain ⟨e, he, hte⟩ := st6 hc
            exact ⟨e, ih.persist _ e (by omega) he, hte⟩
        | succ i =>
            simp only [List.getElem?_cons_succ] at hi hw
            exact ih.final i u w hi hw hc
      · intro i u w hi hw hc
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hw
            subst hi hw
            exact st7 hc
        | succ i =>
            simp only [List.getElem?_cons_succ] at hi hw
            exact ih.unsp i u w hi hw hc

/-- **Reloads are functional in the value.** Along a sharpened reload chain whose start has its
equation temporaries among its variables and whose values are variables, the spilled ones not
register-fixed, equal values are reloaded to equal results. -/
theorem reload_functional {spilled : IndexSet} {s0 s1 : SpillState} {vs vs' : List Nat}
    (h : RLsF spilled s0 vs vs' s1) (hinv : ∀ e ∈ s0.equations, e.temporary < s0.variables.size)
    (hvs : ∀ v ∈ vs, v < s0.variables.size ∧ (spilled.contains v = true →
      ∃ x, s0.variables[v]? = some x ∧ ∀ m, x.fixed ≠ some (.R m))) :
    ∀ (i k v w w' : Nat), vs[i]? = some v → vs[k]? = some v → vs'[i]? = some w → vs'[k]? = some w' →
      w = w' := by
  have F := fsum h hinv hvs
  intro i k v w w' hi hk hw hw'
  cases hc : spilled.contains v
  · rw [F.unsp i v w hi hw hc, F.unsp k v w' hk hw' hc]
  · obtain ⟨e, he, rfl⟩ := F.final i v w hi hw hc
    obtain ⟨e', he', rfl⟩ := F.final k v w' hk hw' hc
    rw [he] at he'; cases he'; rfl


/-! ## Fresh reloads are counted by the pushed equations -/

theorem pushed_len {N : List Equation} (E : List Equation) (hN : ∀ e ∈ N, e.age = 0) :
    N.length ≤ (SpillExpansion.pushed (N ++ E)).length := by
  unfold SpillExpansion.pushed
  rw [List.filter_append, List.filter_eq_self.2 (fun e he => by simp [hN e he]), List.length_append]
  exact Nat.le_add_right _ _

theorem filter_value_len (x : Nat) : ∀ (l : List Equation), (l.map (·.value)).Nodup →
    l.length ≤ (l.filter fun e => e.value != x).length + 1
  | [], _ => by simp
  | a :: l, h => by
      rw [List.map_cons, List.nodup_cons] at h
      by_cases ha : a.value = x
      · have : l.filter (fun e => e.value != x) = l := List.filter_eq_self.2 fun e he => by
          have : e.value ≠ x := fun hex => h.1 (ha ▸ hex ▸ List.mem_map_of_mem he)
          simpa using this
        simp [ha, this]
      · have := filter_value_len x l h.2
        simp [ha]
        omega

/-- **Fresh reloads are counted by the pushed equations.** In a non-clearing register builtin's
window (the conjuncts of `builtin_window`) with a simple result, the fresh reload temporaries are
at most as many as the age-`0` equations at its end. -/
theorem fresh_pushed {spilled : IndexSet} {maxAge : Nat} {ext : external_function}
    {s s0 s1 s2 s' : SpillState} {args args' : List (builtin_arg Nat)}
    {res res' : builtin_res Nat} {after : List XInstruction}
    (hc : clearsAroundBuiltin ext = false)
    (hv0 : s0.variables = s.variables)
    (he0 : s0.equations =
      (if clearsAroundBuiltin ext then [] else trimEquations 3 maxAge s.equations))
    (hrl : RLsF spilled s0 (params_of_builtin_args args) (params_of_builtin_args args') s1)
    (hsb : SB spilled s1 res (res', after) s2)
    (he' : s'.equations = (if clearsAroundBuiltin ext then [] else s2.equations))
    (hres : res = .BR_none ∨ ∃ x, res = .BR x ∧ x < s.variables.size)
    (hinv : ∀ e ∈ s.equations, e.temporary < s.variables.size)
    (hargs : ∀ v ∈ params_of_builtin_args args, v < s.variables.size ∧
      (spilled.contains v = true → ∃ x, s.variables[v]? = some x ∧ ∀ m, x.fixed ≠ some (.R m))) :
    ∃ P : List Nat, (∀ t ∈ params_of_builtin_args args', s0.variables.size ≤ t → t ∈ P) ∧
      P.length ≤ (SpillExpansion.pushed s'.equations).length := by
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at he0 he'
  have hinv0 : TempsIn s0 := fun e he => by
    rw [he0] at he
    obtain ⟨o, ho, -, ht⟩ := SpillExpansion.trimEquations_sublist 3 maxAge s.equations e he
    rw [hv0, ht]; exact hinv o ho
  have hok : ValsOK spilled s0 (params_of_builtin_args args) := by
    unfold ValsOK; rw [hv0]; exact hargs
  have F := fsum hrl hinv0 hok
  obtain ⟨N, hN, hnd, hNi, -⟩ := F.eqs
  have hlen := (rls_sum spilled hrl.rls).length
  refine ⟨N.map (·.temporary), fun t ht hst => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
    have hi' : i < (params_of_builtin_args args).length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    have hv := List.getElem?_eq_getElem hi'
    have hvs := (hok _ (List.getElem_mem hi')).1
    cases hsp : spilled.contains (params_of_builtin_args args)[i]
    · have := F.unsp i _ t hv hi hsp
      omega
    · obtain ⟨e, he, rfl⟩ := F.final i _ t hv hi hsp
      have hm := List.mem_of_find?_eq_some he
      rw [hN, List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_map_of_mem hm
      · have h5 : e.temporary < s0.variables.size := hinv0 e hm
        omega
  · have hage : ∀ e ∈ N, e.age = 0 := fun e he => (hNi e he).1
    rw [List.length_map, he']
    rcases hres with rfl | ⟨x, rfl, hx⟩
    · obtain ⟨-, rfl⟩ := hsb
      rw [hN]; exact pushed_len _ hage
    · obtain ⟨v', after', hr, hsv⟩ := hsb
      have hkill : killEquation x N = N.filter fun e => e.value != x := by
        unfold killEquation
        refine List.filter_congr fun e he => ?_
        have : e.temporary ≠ x := by
          have h6 := (hNi e he).2.2.2.1
          have h7 : s0.variables.size = s.variables.size := by rw [hv0]
          omega
        simp [this]
      rcases hsv with ⟨hsp, -, rfl⟩ | ⟨hsp, info, -, -, rfl⟩
      · have hkN : killEquation x N = N := by
          rw [hkill]
          refine List.filter_eq_self.2 fun e he => ?_
          have : e.value ≠ x := fun h => by
            have := (hNi e he).2.2.1; rw [h, hsp] at this; cases this
          simpa using this
        show N.length ≤ (SpillExpansion.pushed (killEquation x s1.equations)).length
        have : killEquation x s1.equations = N ++ killEquation x s0.equations := by
          rw [hN]; unfold killEquation; rw [List.filter_append]; exact congrArg (· ++ _) hkN
        rw [this]; exact pushed_len _ hage
      · show N.length ≤ (SpillExpansion.pushed
          ({ value := x, temporary := s1.variables.size } :: killEquation x s1.equations)).length
        have : killEquation x s1.equations = killEquation x N ++ killEquation x s0.equations := by
          rw [hN]; unfold killEquation; rw [List.filter_append]
        rw [this]
        have h1 : SpillExpansion.pushed ({ value := x, temporary := s1.variables.size } ::
            (killEquation x N ++ killEquation x s0.equations)) =
            { value := x, temporary := s1.variables.size } ::
              SpillExpansion.pushed (killEquation x N ++ killEquation x s0.equations) := by
          simp [SpillExpansion.pushed]
        rw [h1, List.length_cons]
        have h2 := pushed_len (killEquation x s0.equations) (N := killEquation x N)
          (fun e he => hage e (List.mem_filter.1 he).1)
        have h3 := filter_value_len x N hnd
        rw [← hkill] at h3
        omega

/-! ## The fresh variables of a window -/

theorem rls_fresh {spilled : IndexSet} : ∀ {s0 s1 : SpillState} {vs vs' : List Nat},
    RLs spilled s0 vs vs' s1 →
    ∀ t, s0.variables.size ≤ t → t < s1.variables.size → t ∈ vs'
  | _, _, _, _, .nil _ => fun t h1 h2 => absurd h2 (by omega)
  | s0, s2, _, _, .cons (s1 := s1) h1 hr => fun t ht1 ht2 => by
      by_cases ht : t < s1.variables.size
      · rcases h1 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, info, -, rfl, rfl⟩
        · omega
        · simp at ht; omega
        · simp at ht
          have : t = s0.variables.size := by omega
          subst this; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (rls_fresh hr t (by omega) ht2)

/-- **Fresh variables, reloads and saves of a register builtin's window** (the conjuncts of
`builtin_window`). -/
theorem builtin_fresh {spilled : IndexSet} {s s0 s1 s2 s' : SpillState}
    {args args' : List (builtin_arg Nat)} {res res' : builtin_res Nat} {after : List XInstruction}
    (hv0 : s0.variables = s.variables) (hc0 : s0.code = s.code)
    (hrl : RLs spilled s0 (params_of_builtin_args args) (params_of_builtin_args args') s1)
    (hsb : SB spilled s1 res (res', after) s2) (hv' : s'.variables = s2.variables) :
    (∀ x, s.variables.size ≤ x → x < s'.variables.size →
      x ∈ params_of_builtin_args args' ∨ x ∈ params_of_builtin_res res') ∧
    (∀ ins ∈ s1.code.toList.drop s.code.toList.length, ∃ v t, ins = .reload v t ∧
      v ∈ params_of_builtin_args args ∧ spilled.contains v = true ∧ s.variables.size ≤ t ∧
      t ∈ params_of_builtin_args args') ∧
    (∀ ins ∈ after, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res res' ∧
      s1.variables.size ≤ t ∧ v ∈ params_of_builtin_res res ∧ spilled.contains v = true) := by
  obtain ⟨-, -, hsbf, hsba⟩ := sb_facts hsb
  have S := rls_sum spilled hrl
  refine ⟨fun x h1 h2 => ?_, fun ins hins => ?_, hsba⟩
  · rw [hv'] at h2
    by_cases hx : x < s1.variables.size
    · exact .inl (rls_fresh hrl x (by rw [hv0]; exact h1) hx)
    · exact .inr (hsbf x (by omega) h2)
  · obtain ⟨c, hc, hci⟩ := S.code
    rw [hc, ← hc0, List.drop_left] at hins
    obtain ⟨v, t, rfl, hv, hsp, ht0, -, ht⟩ := hci ins hins
    exact ⟨v, t, rfl, hv, hsp, by rw [← hv0]; exact ht0, ht⟩

/-- **Fresh variables and saves of an annotation or debug builtin's window** (the conjuncts of
`annot_window`). -/
theorem annot_fresh {spilled : IndexSet} {s s0 s2 s' : SpillState}
    {res res' : builtin_res Nat} {after : List XInstruction}
    (hv0 : s0.variables = s.variables) (hsb : SB spilled s0 res (res', after) s2)
    (hv' : s'.variables = s2.variables) :
    (∀ x, s.variables.size ≤ x → x < s'.variables.size → x ∈ params_of_builtin_res res') ∧
    (∀ ins ∈ after, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res res' ∧
      s.variables.size ≤ t ∧ v ∈ params_of_builtin_res res ∧ spilled.contains v = true) := by
  obtain ⟨-, -, hsbf, hsba⟩ := sb_facts hsb
  rw [hv0] at hsbf hsba
  exact ⟨fun x h1 h2 => hsbf x h1 (hv' ▸ h2), hsba⟩

end CompCert4Lean.Allocator.Complete.D1Builtin
