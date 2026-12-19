import CompCert4Lean.Allocator.Complete.KeyTypesMoves
import CompCert4Lean.Allocator.Complete.KeyTypesMovesProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof

/-!
# `EndTypedAll` from `MovesTyped`

Every non-root variable's holds value type (`KeyTypesStart.holdsTypes`) stays within its own type
through every block of the final round, given that the initial XTL's moves are typed
(`KeyTypesMoves.MovesTyped`). Dead-code elimination keeps a subset of the moves. A spill round
reloads into, and spills from, fresh temporaries of the value's own type. Its reload equations
relate a spilled value to a temporary of a larger own type.
-/

namespace CompCert4Lean.Allocator.Complete.KeyTypesEnd

open CompCert4Lean.Backend CompCert4Lean.Backend.Locations CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation KeyTypesStart KeyTypesMoves KeyTypesProof
open CompCert4Lean.Config (CompilerConfig)

/-! ## The invariant on value types -/

section Step
variable (origin : Array (List Nat)) (X : XFunction)

/-- Every non-root's value type is within its own type. -/
def PT (vh : Nat → typ) : Prop :=
  ∀ z, isRoot origin z = false → subtype (vh z) (variableInfo X z).type = true

/-- The value types after `xs` from own types. -/
def vhOf (xs : List XInstruction) : Nat → typ :=
  xs.foldl (vhStep origin X) fun z => (variableInfo X z).type

variable {origin X}

theorem pt_own : PT origin X fun z => (variableInfo X z).type := fun _ _ => subtype_refl _

theorem srcT_le {vh : Nat → typ} (h : PT origin X vh) (s : Nat) :
    subtype (srcT origin X vh s) (variableInfo X s).type = true := by
  unfold srcT; split
  · exact subtype_refl _
  · rename_i hs; exact h s (by simpa using hs)

theorem pt_setT {vh : Nat → typ} (h : PT origin X vh) {d : Nat} {ty : typ}
    (hd : isRoot origin d = false → subtype ty (variableInfo X d).type = true) :
    PT origin X (setT vh d ty) := by
  intro z hz
  unfold setT; split
  · subst z; exact hd hz
  · exact h z hz

theorem pt_setT_own {vh : Nat → typ} (h : PT origin X vh) (d : Nat) :
    PT origin X (setT vh d (variableInfo X d).type) := pt_setT h fun _ => subtype_refl _

theorem pt_setOwn_fold {vh : Nat → typ} (h : PT origin X vh) :
    ∀ ds : List Nat, PT origin X (ds.foldl (fun vh d => setT vh d (variableInfo X d).type) vh)
  | [] => h
  | d :: ds => pt_setOwn_fold (pt_setT_own h d) ds

/-- A move into `d` from `s` keeps `PT` when `d` is a root or `s`'s own type fits `d`'s. -/
def MoveFits (origin : Array (List Nat)) (X : XFunction) (s d : Nat) : Prop :=
  isRoot origin d = false → subtype (variableInfo X s).type (variableInfo X d).type = true

/-- The instructions whose `vhStep` keeps `PT`. -/
def Fits (origin : Array (List Nat)) (X : XFunction) : XInstruction → Prop
  | .move s d | .reload s d => MoveFits origin X s d
  | .spill T v => isRoot origin v = true → isRoot origin T = false →
      subtype (variableInfo X v).type (variableInfo X T).type = true
  | .parmove ss ds _ _ => ∀ p ∈ ss.zip ds, MoveFits origin X p.1 p.2
  | _ => True

theorem pt_parmove {vh0 : Nat → typ} (h0 : PT origin X vh0) :
    ∀ (ps : List (Nat × Nat)) {vh : Nat → typ}, PT origin X vh →
      (∀ p ∈ ps, MoveFits origin X p.1 p.2) →
      PT origin X ((ps.map fun p => (p.2, srcT origin X vh0 p.1)).foldl
        (fun vh (d, ty) => setT vh d ty) vh)
  | [], _, h, _ => h
  | p :: ps, vh, h, hp => by
      simp only [List.map_cons, List.foldl_cons]
      refine pt_parmove h0 ps (pt_setT h fun hd => ?_) fun q hq => hp q (List.mem_cons_of_mem _ hq)
      exact subtype_trans (srcT_le h0 p.1) (hp p List.mem_cons_self hd)

theorem zip_map_right {α β γ : Type} (f : α → γ) :
    ∀ (ds : List β) (ss : List α), ds.zip (ss.map f) = (ss.zip ds).map fun p => (p.2, f p.1)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | d :: ds, s :: ss => by simp [zip_map_right f ds ss]

theorem pt_step {vh : Nat → typ} (h : PT origin X vh) {x : XInstruction} (hx : Fits origin X x) :
    PT origin X (vhStep origin X vh x) := by
  cases x with
  | move s d | reload s d =>
      exact pt_setT h fun hd => subtype_trans (srcT_le h s) (hx hd)
  | spill T v =>
      simp only [vhStep]
      have h1 := pt_setT_own h v
      refine pt_setT h1 fun hT => ?_
      split
      · rename_i hv
        refine joinT_le (h1 T hT) (hx hv hT)
      · exact h1 T hT
  | parmove ss ds _ _ =>
      simp only [vhStep]
      rw [zip_map_right]
      exact pt_parmove h _ h hx
  | op _ _ d | load _ _ _ d => exact pt_setT_own h d
  | call _ _ _ rs => exact pt_setOwn_fold h rs
  | builtin _ _ res => exact pt_setOwn_fold h _
  | store | tailcall | branch | cond | jumptable | ret => exact h

theorem pt_fold {vh : Nat → typ} (h : PT origin X vh) :
    ∀ xs : List XInstruction, (∀ x ∈ xs, Fits origin X x) → PT origin X (xs.foldl (vhStep origin X) vh)
  | [], _ => h
  | x :: xs, hx => pt_fold (pt_step h (hx x List.mem_cons_self)) xs
      fun y hy => hx y (List.mem_cons_of_mem _ hy)

/-- A move into `d` followed by a definition of `d`: the move's value never shows. -/
theorem pt_move_def {vh : Nat → typ} (h : PT origin X vh) {s d : Nat} {y : XInstruction}
    (hy : y = .op o as d ∨ y = .load c a as d) :
    PT origin X (vhStep origin X (vhStep origin X vh (.move s d)) y) := by
  rcases hy with rfl | rfl <;>
  · intro z hz
    simp only [vhStep, setT]
    split
    · subst z; exact subtype_refl _
    · exact h z hz

end Step

/-! ## Spill-round building blocks -/

section Runs

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_bind run_pure run_modify run_emit run_kill run_remember run_get_bind
  run_set_bind run_forM_emit run_forM_kill run_map forM_run_cons)
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix Prefix.refl Prefix.trans Prefix.push)

/-- Own type in `X`. -/
abbrev ty (X : XFunction) (z : Nat) : typ := (variableInfo X z).type

theorem run_spillTemp {v : Nat} {s s' : SpillState} {T : Nat}
    (h : (spillTemporary v).run s = .ok (T, s')) :
    ∃ info : Variable, s.variables[v]? = some info ∧ T = s.variables.size ∧
      s' = { s with variables := s.variables.push { type := info.type } } := by
  unfold spillTemporary at h
  rw [run_get_bind] at h
  cases hv : s.variables[v]? with
  | none =>
      simp only [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | some info =>
      simp only [hv] at h
      rw [run_set_bind] at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨info, rfl, rfl, rfl⟩

/-- What `reloadValue` does, with the spilled flag and the fresh temporary's type. -/
theorem run_reloadT {sp : IndexSet} {v : Nat} {s s' : SpillState} {u : Nat}
    (h : (reloadValue sp v).run s = .ok (u, s')) :
    (sp.contains v = false ∧ u = v ∧ s' = s) ∨
    (sp.contains v = true ∧ (∃ e ∈ s.equations, e.value = v ∧ u = e.temporary) ∧
      s'.code = s.code ∧ s'.equations = s.equations ∧ s'.variables = s.variables) ∨
    (sp.contains v = true ∧ ∃ info : Variable, s.variables[v]? = some info ∧
      u = s.variables.size ∧ s'.variables = s.variables.push { type := info.type } ∧
      s'.code = s.code.push (.reload v u) ∧
      s'.equations = { value := v, temporary := u } :: s.equations) := by
  unfold reloadValue at h
  by_cases hc : sp.contains v
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rw [run_get_bind] at h
    cases hf : s.equations.find? (fun equation => equation.value == v &&
        reuseClass s.variables equation.temporary == reuseClass s.variables v) with
    | some e =>
        simp only [hf] at h
        obtain ⟨_, s2, h2, h3⟩ := run_bind h
        have := run_modify h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        subst this
        have hm := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact .inr (.inl ⟨hc, ⟨e, hm, hp.1, rfl⟩, rfl, rfl, rfl⟩)
    | none =>
        simp only [hf] at h
        obtain ⟨T, s2, h2, h⟩ := run_bind h
        obtain ⟨info, hv, rfl, rfl⟩ := run_spillTemp h2
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_remember h4; subst this
        obtain ⟨rfl, rfl⟩ := run_pure h
        exact .inr (.inr ⟨hc, info, hv, rfl, rfl, rfl, rfl⟩)
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact .inl ⟨Bool.eq_false_iff.2 hc, rfl, rfl⟩

/-- A fresh temporary pushed with `v`'s type has `v`'s own type in any extension. -/
theorem fresh_ty {X : XFunction} {vs : Array Variable} {v : Nat} {info : Variable}
    (hv : vs[v]? = some info) (hP : Prefix (vs.push { type := info.type }) X.variables) :
    ty X vs.size = ty X v := by
  have hlt : v < vs.size := (Array.getElem?_eq_some_iff.1 hv).1
  unfold ty variableInfo
  rw [hP.2 _ (by simp), hP.2 _ (by simp; omega), Array.getElem?_push, Array.getElem?_push]
  simp [hv, Nat.ne_of_lt hlt]

variable (sp : IndexSet) (X : XFunction)

/-- Reload instructions into temporaries from `lo` on, each of its value's own type. -/
def Reloads (lo : Nat) (R : List XInstruction) : Prop :=
  ∀ y ∈ R, ∃ a w, y = .reload a w ∧ sp.contains a = true ∧ lo ≤ w ∧ ty X a = ty X w

/-- Equations of `s'` are those of `s` or fresh ones, from `lo` on, of the value's own type. -/
def EqsFrom (lo hi : Nat) (E E' : List Equation) : Prop :=
  ∀ e ∈ E', e ∈ E ∨ (sp.contains e.value = true ∧ lo ≤ e.temporary ∧ e.temporary < hi ∧
    ty X e.value = ty X e.temporary)

variable {sp X}

theorem reloads_mono {lo lo' : Nat} {R : List XInstruction} (h : Reloads sp X lo R) (hl : lo' ≤ lo) :
    Reloads sp X lo' R := fun y hy => by
  obtain ⟨a, w, h1, h2, h3, h4⟩ := h y hy; exact ⟨a, w, h1, h2, Nat.le_trans hl h3, h4⟩

theorem eqsFrom_trans {lo1 lo2 hi1 hi2 : Nat} {E1 E2 E3 : List Equation}
    (h1 : EqsFrom sp X lo1 hi1 E1 E2) (h2 : EqsFrom sp X lo2 hi2 E2 E3) (hl : lo1 ≤ lo2)
    (hh : hi1 ≤ hi2) : EqsFrom sp X lo1 hi2 E1 E3 := by
  intro e he
  rcases h2 e he with he | ⟨a, b, c, d⟩
  · rcases h1 e he with he | ⟨a, b, c, d⟩
    · exact .inl he
    · exact .inr ⟨a, b, Nat.lt_of_lt_of_le c hh, d⟩
  · exact .inr ⟨a, Nat.le_trans hl b, c, d⟩

theorem eqsFrom_refl (lo hi : Nat) (E : List Equation) : EqsFrom sp X lo hi E E :=
  fun _ he => .inl he

/-- **`reloadValue`**: the variables grow, the code gains reloads, the equations gain fresh ones,
and the operand is the value (unspilled), an equation's temporary, or a fresh temporary. -/
theorem reload_t {v u : Nat} {s s' : SpillState} (h : (reloadValue sp v).run s = .ok (u, s'))
    (hX : Prefix s'.variables X.variables) :
    Prefix s.variables s'.variables ∧
    (∃ R, s'.code.toList = s.code.toList ++ R ∧ Reloads sp X s.variables.size R) ∧
    EqsFrom sp X s.variables.size s'.variables.size s.equations s'.equations ∧
    ((sp.contains v = false ∧ u = v) ∨
      (sp.contains v = true ∧ ((∃ e ∈ s.equations, e.value = v ∧ u = e.temporary) ∨
        (s.variables.size ≤ u ∧ u < s'.variables.size ∧ ty X v = ty X u)))) := by
  rcases run_reloadT h with ⟨hc, rfl, rfl⟩ | ⟨hc, he, hcode, heq, hv⟩ |
      ⟨hc, info, hv, rfl, hvars, hcode, heq⟩
  · exact ⟨Prefix.refl _, ⟨[], by simp, fun _ h => nomatch h⟩, eqsFrom_refl _ _ _, .inl ⟨hc, rfl⟩⟩
  · refine ⟨by rw [hv]; exact Prefix.refl _, ⟨[], by simp [hcode], fun _ h => nomatch h⟩,
      by rw [heq]; exact eqsFrom_refl _ _ _, .inr ⟨hc, .inl he⟩⟩
  · have hP : Prefix (s.variables.push { type := info.type }) X.variables := hvars ▸ hX
    have hty := fresh_ty hv hP
    refine ⟨hvars ▸ Prefix.push _ _, ⟨[.reload v s.variables.size], by simp [hcode], ?_⟩, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_singleton] at hy; subst hy
      exact ⟨v, _, rfl, hc, Nat.le_refl _, hty.symm⟩
    · intro e he
      rw [heq, List.mem_cons] at he
      rcases he with rfl | he
      · exact .inr ⟨hc, Nat.le_refl _, by rw [hvars]; simp, hty.symm⟩
      · exact .inl he
    · exact .inr ⟨hc, .inr ⟨Nat.le_refl _, by rw [hvars]; simp, hty.symm⟩⟩

/-- **`mapM reloadValue`**, as `reload_t`. -/
theorem reloads_t : ∀ (vs : List Nat) {us : List Nat} {s s' : SpillState},
    (vs.mapM (reloadValue sp)).run s = .ok (us, s') → Prefix s'.variables X.variables →
    Prefix s.variables s'.variables ∧
    (∃ R, s'.code.toList = s.code.toList ++ R ∧ Reloads sp X s.variables.size R) ∧
    EqsFrom sp X s.variables.size s'.variables.size s.equations s'.equations
  | [], us, s, s', h, _ => by
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨Prefix.refl _, ⟨[], by simp, fun _ h => nomatch h⟩, eqsFrom_refl _ _ _⟩
  | v :: vs, us, s, s', h, hX => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨p2, ⟨R2, c2, r2⟩, e2⟩ := reloads_t vs h2 hX
      obtain ⟨p1, ⟨R1, c1, r1⟩, e1, -⟩ := reload_t h1 (p2.trans hX)
      refine ⟨p1.trans p2, ⟨R1 ++ R2, by rw [c2, c1, List.append_assoc], ?_⟩,
        eqsFrom_trans e1 e2 p1.1 p2.1⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact r1 y hy
      · exact reloads_mono r2 p1.1 y hy

/-- **`reloadBuiltin`**, as `reloads_t`. -/
theorem reloadBuiltin_t : ∀ (a : builtin_arg Nat) {a' : builtin_arg Nat} {s s' : SpillState},
    (reloadBuiltin sp a).run s = .ok (a', s') → Prefix s'.variables X.variables →
    Prefix s.variables s'.variables ∧
    (∃ R, s'.code.toList = s.code.toList ++ R ∧ Reloads sp X s.variables.size R) ∧
    EqsFrom sp X s.variables.size s'.variables.size s.equations s'.equations
  | .BA x, a', s, s', h, hX => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a, b, c, -⟩ := reload_t h1 hX
      exact ⟨a, b, c⟩
  | .BA_splitlong hi lo, a', s, s', h, hX | .BA_addptr hi lo, a', s, s', h, hX => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨p2, ⟨R2, c2, r2⟩, e2⟩ := reloadBuiltin_t lo h2 hX
      obtain ⟨p1, ⟨R1, c1, r1⟩, e1⟩ := reloadBuiltin_t hi h1 (p2.trans hX)
      refine ⟨p1.trans p2, ⟨R1 ++ R2, by rw [c2, c1, List.append_assoc], ?_⟩,
        eqsFrom_trans e1 e2 p1.1 p2.1⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact r1 y hy
      · exact reloads_mono r2 p1.1 y hy
  | .BA_int _, a', s, s', h, _ | .BA_long _, a', s, s', h, _
  | .BA_float _, a', s, s', h, _ | .BA_single _, a', s, s', h, _
  | .BA_loadstack _ _, a', s, s', h, _ | .BA_addrstack _, a', s, s', h, _
  | .BA_loadglobal _ _ _, a', s, s', h, _ | .BA_addrglobal _ _, a', s, s', h, _ => by
      unfold reloadBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨Prefix.refl _, ⟨[], by simp, fun _ h => nomatch h⟩, eqsFrom_refl _ _ _⟩

theorem reloadBuiltins_t : ∀ (as : List (builtin_arg Nat)) {as' : List (builtin_arg Nat)}
    {s s' : SpillState},
    (as.mapM (reloadBuiltin sp)).run s = .ok (as', s') → Prefix s'.variables X.variables →
    Prefix s.variables s'.variables ∧
    (∃ R, s'.code.toList = s.code.toList ++ R ∧ Reloads sp X s.variables.size R) ∧
    EqsFrom sp X s.variables.size s'.variables.size s.equations s'.equations
  | [], as', s, s', h, _ => by
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨Prefix.refl _, ⟨[], by simp, fun _ h => nomatch h⟩, eqsFrom_refl _ _ _⟩
  | a :: as, as', s, s', h, hX => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨p2, ⟨R2, c2, r2⟩, e2⟩ := reloadBuiltins_t as h2 hX
      obtain ⟨p1, ⟨R1, c1, r1⟩, e1⟩ := reloadBuiltin_t a h1 (p2.trans hX)
      refine ⟨p1.trans p2, ⟨R1 ++ R2, by rw [c2, c1, List.append_assoc], ?_⟩,
        eqsFrom_trans e1 e2 p1.1 p2.1⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact r1 y hy
      · exact reloads_mono r2 p1.1 y hy

/-- Spills from temporaries of the value's own type. -/
def Spills (X : XFunction) (A : List XInstruction) : Prop :=
  ∀ y ∈ A, ∃ T v, y = .spill T v ∧ ty X T = ty X v

/-- **`saveValue`**: the code is unchanged; the result is the value (unspilled) or a fresh
temporary of its type, spilled after. -/
theorem saveValue_t {v : Nat} {s s' : SpillState} {r : Nat × List XInstruction}
    (h : (saveValue sp v).run s = .ok (r, s')) (hX : Prefix s'.variables X.variables) :
    Prefix s.variables s'.variables ∧ s'.code = s.code ∧ Spills X r.2 ∧
    EqsFrom sp X s.variables.size s'.variables.size (killEquation v s.equations) s'.equations ∧
    (r.2 = [] ∨ ∃ T, r = (T, [.spill T v])) := by
  unfold saveValue at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have := run_kill h1; subst this
  by_cases hc : sp.contains v
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨T, s2, h2, h⟩ := run_bind h
    obtain ⟨info, hv, rfl, rfl⟩ := run_spillTemp h2
    obtain ⟨_, s3, h3, h⟩ := run_bind h
    have := run_remember h3; subst this
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hty := fresh_ty hv hX
    refine ⟨Prefix.push _ _, rfl, ?_, ?_, .inr ⟨_, rfl⟩⟩
    · intro y hy
      simp only [List.mem_singleton] at hy; subst hy
      exact ⟨_, _, rfl, hty⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact .inr ⟨hc, Nat.le_refl _, by simp, hty.symm⟩
      · exact .inl he
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨Prefix.refl _, rfl, ?_, eqsFrom_refl _ _ _, Or.inl rfl⟩
    intro y hy; cases hy

end Runs

/-! ## Chunks of rewritten code -/

section Chunks
variable {origin : Array (List Nat)} {X : XFunction}

/-- Code whose value-type steps keep `PT`. -/
def ChunkOK (origin : Array (List Nat)) (X : XFunction) (c : List XInstruction) : Prop :=
  ∀ vh, PT origin X vh → PT origin X (c.foldl (vhStep origin X) vh)

theorem chunk_nil : ChunkOK origin X [] := fun _ h => h

theorem chunk_append {c d : List XInstruction} (hc : ChunkOK origin X c) (hd : ChunkOK origin X d) :
    ChunkOK origin X (c ++ d) := fun vh h => by rw [List.foldl_append]; exact hd _ (hc vh h)

theorem chunk_fits {c : List XInstruction} (h : ∀ y ∈ c, Fits origin X y) : ChunkOK origin X c :=
  fun _ hv => pt_fold hv c h

theorem chunk_one {y : XInstruction} (h : Fits origin X y) : ChunkOK origin X [y] :=
  chunk_fits fun _ hy => by simp only [List.mem_singleton] at hy; subst hy; exact h

/-- Value types within own types except at `d`. -/
def PTx (origin : Array (List Nat)) (X : XFunction) (d : Nat) (vh : Nat → typ) : Prop :=
  ∀ z, z ≠ d → isRoot origin z = false → subtype (vh z) (variableInfo X z).type = true

theorem ptx_reloads {d : Nat} :
    ∀ (R : List XInstruction) {vh : Nat → typ}, PTx origin X d vh →
      (∀ r ∈ R, ∃ v w, r = .reload v w ∧ w ≠ d ∧ v ≠ d ∧ MoveFits origin X v w) →
      PTx origin X d (R.foldl (vhStep origin X) vh)
  | [], _, h, _ => h
  | r :: Rs, vh, h, hR => by
      obtain ⟨v, w, rfl, hw, hv, hf⟩ := hR r List.mem_cons_self
      refine ptx_reloads Rs ?_ fun r hr => hR r (List.mem_cons_of_mem _ hr)
      intro z hz hzr
      simp only [vhStep, setT]
      split
      · subst z
        refine subtype_trans ?_ (hf hzr)
        unfold srcT; split
        · exact subtype_refl _
        · rename_i hvr; exact h v hv (by simpa using hvr)
      · exact h z hz hzr

/-- **A two-address window**: a copy into `d`, reloads elsewhere, then `d`'s definition. -/
theorem chunk_window {m y : XInstruction} {a d : Nat} {R : List XInstruction}
    (hm : m = .move a d ∨ m = .reload a d)
    (hR : ∀ r ∈ R, ∃ v w, r = .reload v w ∧ w ≠ d ∧ v ≠ d ∧ MoveFits origin X v w)
    (hy : ∃ o as, y = .op o as d) : ChunkOK origin X (m :: R ++ [y]) := by
  intro vh h
  obtain ⟨o, as, rfl⟩ := hy
  simp only [List.cons_append, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : PTx origin X d (vhStep origin X vh m) := by
    intro z hz hzr
    rcases hm with rfl | rfl <;>
    · simp only [vhStep, setT, hz, ite_false]; exact h z hzr
  have h2 := ptx_reloads R h1 hR
  intro z hzr
  simp only [vhStep, setT]
  split
  · subst z; exact subtype_refl _
  · rename_i hz; exact h2 z hz hzr

end Chunks

/-! ## Typed reload equations -/

section Eqs

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_bind run_pure run_modify run_emit run_kill
  run_remember run_forM_emit run_forM_kill run_map forM_run_cons mem_killEquation)
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix Prefix.refl Prefix.trans Prefix.push)

variable (sp : IndexSet) (X : XFunction) (N : Nat)

/-- An equation relating a spilled value to a temporary from `N` on, below `hi`, of a larger own
type. -/
def EqE (hi : Nat) (e : Equation) : Prop :=
  sp.contains e.value = true ∧ N ≤ e.temporary ∧ e.temporary < hi ∧
    subtype (ty X e.value) (ty X e.temporary) = true

/-- Every equation of `s` is typed. -/
def EqT (s : SpillState) : Prop := N ≤ s.variables.size ∧ ∀ e ∈ s.equations, EqE sp X N s.variables.size e

variable {sp X N}

theorem eqE_mono {hi hi' : Nat} {e : Equation} (h : EqE sp X N hi e) (hh : hi ≤ hi') :
    EqE sp X N hi' e := ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2.1 hh, h.2.2.2⟩

theorem eqT_of {s : SpillState} {vs : Array Variable} {E : List Equation} (hE : EqT sp X N s)
    (hv : s.variables.size ≤ vs.size)
    (h : ∀ e ∈ E, e ∈ s.equations ∨ EqE sp X N vs.size e) :
    N ≤ vs.size ∧ ∀ e ∈ E, EqE sp X N vs.size e :=
  ⟨Nat.le_trans hE.1 hv, fun e he => (h e he).elim (fun he => eqE_mono (hE.2 e he) hv) id⟩

theorem eqT_from {s : SpillState} {vs : Array Variable} {E : List Equation} (hE : EqT sp X N s)
    (hv : s.variables.size ≤ vs.size) (h : EqsFrom sp X s.variables.size vs.size s.equations E) :
    N ≤ vs.size ∧ ∀ e ∈ E, EqE sp X N vs.size e :=
  eqT_of hE hv fun e he => (h e he).imp id fun ⟨a, b, c, d⟩ =>
    ⟨a, Nat.le_trans hE.1 b, c, d ▸ subtype_refl _⟩

theorem eqT_kill {hi v : Nat} {E : List Equation} (h : ∀ e ∈ E, EqE sp X N hi e) :
    ∀ e ∈ killEquation v E, EqE sp X N hi e := fun e he => h e (mem_killEquation he).1

theorem eqsFrom_kill {lo hi v : Nat} {E E' : List Equation}
    (h : EqsFrom sp X lo hi (killEquation v E) E') : EqsFrom sp X lo hi E E' := fun e he =>
  (h e he).imp (fun he => (mem_killEquation he).1) id

/-- **`saveBuiltin`**, as `saveValue_t`. -/
theorem saveBuiltin_t : ∀ (a : builtin_res Nat) {s s' : SpillState} {r : builtin_res Nat × List XInstruction},
    (saveBuiltin sp a).run s = .ok (r, s') → Prefix s'.variables X.variables →
    Prefix s.variables s'.variables ∧ s'.code = s.code ∧ Spills X r.2 ∧
    EqsFrom sp X s.variables.size s'.variables.size s.equations s'.equations
  | .BR x, s, s', r, h, hX => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a, b, c, d, -⟩ := saveValue_t h1 hX
      exact ⟨a, b, c, eqsFrom_kill d⟩
  | .BR_none, s, s', r, h, _ => by
      unfold saveBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      refine ⟨Prefix.refl _, rfl, ?_, eqsFrom_refl _ _ _⟩
      intro y hy; cases hy
  | .BR_splitlong hi lo, s, s', r, h, hX => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := run_bind h
      obtain ⟨q, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a2, b2, c2, d2⟩ := saveBuiltin_t lo h2 hX
      obtain ⟨a1, b1, c1, d1⟩ := saveBuiltin_t hi h1 (a2.trans hX)
      refine ⟨a1.trans a2, b2.trans b1, fun y hy => ?_, eqsFrom_trans d1 d2 a1.1 a2.1⟩
      exact (List.mem_append.1 hy).elim (c1 y) (c2 y)

end Eqs

/-! ## One spill-round instruction -/

section Call

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_bind run_pure run_modify run_emit run_kill
  run_remember run_forM_kill run_map forM_run_cons mem_killEquation)
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix Prefix.refl Prefix.trans Prefix.push)

theorem trim_mem : ∀ (count maxAge : Nat) (eqs : List Equation),
    ∀ e ∈ trimEquations count maxAge eqs, ∃ e' ∈ eqs, e.value = e'.value ∧ e.temporary = e'.temporary
  | 0, _, _ => by simp [trimEquations]
  | _ + 1, _, [] => by simp [trimEquations]
  | count + 1, maxAge, eq :: rest => by
      intro e he
      simp only [trimEquations] at he
      split at he
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨eq, by simp, rfl, rfl⟩
        · obtain ⟨e', he', ht⟩ := trim_mem count maxAge rest e he
          exact ⟨e', by simp [he'], ht⟩
      · simp at he

theorem run_forM_emitE : ∀ (l : List XInstruction) {s s' : SpillState} {u : PUnit},
    (l.forM emitSpill).run s = .ok (u, s') →
    s'.code.toList = s.code.toList ++ l ∧ s'.variables = s.variables ∧ s'.equations = s.equations
  | [], s, s', u, h => by
      obtain ⟨-, rfl⟩ := run_pure h
      simp
  | x :: l, s, s', u, h => by
      change ((emitSpill x) >>= fun _ => l.forM emitSpill).run s = _ at h
      obtain ⟨_, s1, h1, h⟩ := run_bind h
      have := run_emit h1; subst this
      obtain ⟨h2, h3, h4⟩ := run_forM_emitE l h
      exact ⟨by rw [h2]; simp, h3, h4⟩

variable {origin : Array (List Nat)} {sp : IndexSet} {X : XFunction} {N : Nat}

/-- The round's facts over a block: fresh variables are not roots, and spilled variables are
original and not fixed to registers. -/
structure Ctx (origin : Array (List Nat)) (sp : IndexSet) (X : XFunction) (N : Nat) : Prop where
  nr : ∀ w, N ≤ w → isRoot origin w = false
  sp : ∀ v, sp.contains v = true → v < N ∧ ¬ FixedReg X v

theorem fits_kept {a d : Nat} (h : MoveTyped origin X a d) : MoveFits origin X a d := by
  intro hd
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]; exact subtype_refl _
  · rw [h]; exact subtype_any64 _
  · rw [h] at hd; cases hd

theorem moveTyped_spilled (C : Ctx origin sp X N) {a d : Nat} (h : MoveTyped origin X a d)
    (ha : sp.contains a = true) (hd : sp.contains d = true) : ty X a = ty X d := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (C.sp d hd).2
  · exact absurd h (C.sp a ha).2

theorem fits_reloads {lo : Nat} {Rs : List XInstruction} (h : Reloads sp X lo Rs) :
    ∀ y ∈ Rs, Fits origin X y := by
  intro y hy
  obtain ⟨a, w, rfl, -, -, he⟩ := h y hy
  intro _
  simp only [ty] at he; rw [he]; exact subtype_refl _

theorem fits_spills {A : List XInstruction} (h : Spills X A) : ∀ y ∈ A, Fits origin X y := by
  intro y hy
  obtain ⟨T, v, rfl, he⟩ := h y hy
  intro _ _
  simp only [ty] at he; rw [he]; exact subtype_refl _

theorem fits_spill {T v : Nat} (h : subtype (ty X v) (ty X T) = true) : Fits origin X (.spill T v) :=
  fun _ _ => h

/-- What one rewritten instruction keeps. -/
def Res (origin : Array (List Nat)) (sp : IndexSet) (X : XFunction) (N : Nat) (s s' : SpillState) : Prop :=
  Prefix s.variables s'.variables ∧
    (∃ c, s'.code.toList = s.code.toList ++ c ∧ ChunkOK origin X c) ∧ EqT sp X N s'

theorem chunk_reloads {lo : Nat} {Rs : List XInstruction} (h : Reloads sp X lo Rs) :
    ChunkOK origin X Rs := chunk_fits (fits_reloads h)

theorem eqT_vars {s : SpillState} {vs : Array Variable} {E : List Equation} (hE : EqT sp X N s)
    (hv : s.variables.size ≤ vs.size) (h : ∀ e ∈ E, e ∈ s.equations) :
    EqT sp X N { s with variables := vs, equations := E } :=
  eqT_of hE hv fun e he => .inl (h e he)

/-- The general shape: operands reloaded, an instruction, then the results' spills. -/
theorem spill_gen {args : List Nat} {r : Nat} {mk : List Nat → Nat → XInstruction}
    (hmk : ∀ us d, Fits origin X (mk us d)) {s1 s' : SpillState} (hE : EqT sp X N s1)
    (h : ((do
      let arguments ← args.mapM (reloadValue sp)
      let (result, after) ← saveValue sp r
      emitSpill (mk arguments result)
      after.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s1 s' := by
  obtain ⟨us, s2, h2, h⟩ := run_bind h
  obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
  obtain ⟨_, s4, h4, h⟩ := run_bind h
  have := run_emit h4; subst this
  obtain ⟨c5, v5, e5⟩ := run_forM_emitE after h
  rw [v5] at hX
  obtain ⟨p3, hc3, sp3, eq3, -⟩ := saveValue_t h3 hX
  obtain ⟨p2, ⟨Rs, c2, r2⟩, eq2⟩ := reloads_t args h2 (p3.trans hX)
  refine ⟨by rw [v5]; exact p2.trans p3, ⟨Rs ++ mk us r' :: after, ?_, ?_⟩, ?_⟩
  · rw [c5]; dsimp only; rw [Array.toList_push, hc3, c2]; simp
  · exact chunk_append (chunk_reloads r2) (chunk_fits fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hmk _ _
      · exact fits_spills sp3 y hy)
  · have hE2 := eqT_from hE p2.1 eq2
    have hE3 := eqT_from (s := s2) hE2 p3.1 (eqsFrom_kill eq3)
    exact ⟨by rw [v5]; exact hE3.1, fun e he => by rw [v5]; exact hE3.2 e (by rw [e5] at he; exact he)⟩

/-- The sizes of `EqT`'s states: a state's own equations are typed below its size. -/
theorem eqT_congr {s s' : SpillState} (h : EqT sp X N s) (hv : s'.variables = s.variables)
    (he : s'.equations = s.equations) : EqT sp X N s' :=
  ⟨hv ▸ h.1, fun e h' => hv ▸ h.2 e (he ▸ h')⟩

theorem eqT_clear (s : SpillState) (hN : N ≤ s.variables.size) :
    EqT sp X N { s with equations := [] } := ⟨hN, fun _ h => nomatch h⟩

/-- The tail of a builtin's rewriting: the builtin, its results' spills, perhaps a clear. -/
theorem builtin_tail {s3 s' : SpillState} {b : XInstruction} {after : List XInstruction}
    {c : Bool} (hb : Fits origin X b) (hsp : Spills X after)
    (h : ((do
      emitSpill b
      after.forM emitSpill
      if c then modify fun state => { state with equations := [] } : SpillM Unit)).run s3 = .ok ((), s')) :
    s'.variables = s3.variables ∧
    (s'.code.toList = s3.code.toList ++ b :: after) ∧ ChunkOK origin X (b :: after) ∧
      (EqT sp X N s3 → EqT sp X N s') := by
  obtain ⟨_, s4, h4, h⟩ := run_bind h
  have := run_emit h4; subst this
  obtain ⟨_, s5, h5, h⟩ := run_bind h
  obtain ⟨c5, v5, e5⟩ := run_forM_emitE after h5
  have hc : ChunkOK origin X (b :: after) := chunk_fits fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hb
    · exact fits_spills hsp y hy
  split at h
  · have := run_modify h; subst this
    exact ⟨v5, by simp [c5], hc, fun hE3 => eqT_clear _ (eqT_congr hE3 v5 e5).1⟩
  · obtain ⟨-, rfl⟩ := run_pure h
    exact ⟨v5, by simp [c5], hc, fun hE3 => eqT_congr hE3 v5 e5⟩

theorem builtin_annot {s1 s' : SpillState} {ext : external_function} {args : List (builtin_arg Nat)}
    {r : builtin_res Nat} (hE1 : EqT sp X N s1)
    (h : ((do
      let x ← saveBuiltin sp r
      emitSpill (.builtin ext args x.1)
      x.2.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s1 s' := by
  obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
  obtain ⟨_, s4, h4, h⟩ := run_bind h
  have := run_emit h4; subst this
  obtain ⟨c5, v5, e5⟩ := run_forM_emitE after h
  rw [v5] at hX
  obtain ⟨p3, hc3, sp3, eq3⟩ := saveBuiltin_t r h3 hX
  have hE3 := eqT_from hE1 p3.1 eq3
  refine ⟨by rw [v5]; exact p3, ⟨.builtin ext args r' :: after, ?_, chunk_fits fun y hy => ?_⟩,
    eqT_congr hE3 v5 e5⟩
  · rw [c5]; dsimp only; rw [Array.toList_push, hc3]; simp
  · rcases List.mem_cons.1 hy with rfl | hy
    · trivial
    · exact fits_spills sp3 y hy

/-- A debug annotation first kills its arguments' equations. -/
theorem builtin_debug {s1 s' : SpillState} {ext : external_function} {args : List (builtin_arg Nat)}
    {r : builtin_res Nat} (hE1 : EqT sp X N s1)
    (h : ((do
      (params_of_builtin_args args).forM killValue
      let x ← saveBuiltin sp r
      emitSpill (.builtin ext args x.1)
      x.2.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s1 s' := by
  obtain ⟨_, s2, h2, h⟩ := run_bind h
  obtain ⟨hc, hv, he⟩ := run_forM_kill _ h2
  have hE2 : EqT sp X N s2 := ⟨by rw [hv]; exact hE1.1, fun e h => by rw [hv]; exact hE1.2 e (he e h).1⟩
  obtain ⟨p, ⟨c, hc', hch⟩, hE⟩ := builtin_annot (origin := origin) hE2 h hX
  exact ⟨by rw [← hv]; exact p, ⟨c, by rw [hc', hc], hch⟩, hE⟩

theorem builtin_rest {s0 s' : SpillState} {ext : external_function} {args : List (builtin_arg Nat)}
    {r : builtin_res Nat} {c : Bool} (hE0 : EqT sp X N s0)
    (h : ((do
      let arguments ← args.mapM (reloadBuiltin sp)
      let x ← saveBuiltin sp r
      emitSpill (.builtin ext arguments x.1)
      x.2.forM emitSpill
      if c then modify fun state => { state with equations := [] } : SpillM Unit)).run s0 = .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s0 s' := by
  obtain ⟨us, s2, h2, h⟩ := run_bind h
  obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
  obtain ⟨v4, c4, ch4, hE4⟩ := builtin_tail (origin := origin) (X := X) (sp := sp) (N := N)
    (b := .builtin ext us r') (after := after) trivial
    (fun y hy => by
      have : Prefix s3.variables X.variables := by
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_emit h4; subst this
        obtain ⟨_, s5, h5, h⟩ := run_bind h
        obtain ⟨-, v5, -⟩ := run_forM_emitE after h5
        split at h
        · have := run_modify h; subst this; exact v5 ▸ hX
        · obtain ⟨-, rfl⟩ := run_pure h; exact v5 ▸ hX
      exact (saveBuiltin_t r h3 this).2.2.1 y hy) h
  rw [v4] at hX
  obtain ⟨p3, hc3, -, eq3⟩ := saveBuiltin_t r h3 hX
  obtain ⟨p2, ⟨R2, c2, r2⟩, eq2⟩ := reloadBuiltins_t args h2 (p3.trans hX)
  have hE2 := eqT_from hE0 p2.1 eq2
  have hE3 := eqT_from hE2 p3.1 eq3
  refine ⟨by rw [v4]; exact p2.trans p3, ⟨R2 ++ .builtin ext us r' :: after, ?_,
    chunk_append (chunk_reloads r2) ch4⟩, hE4 hE3⟩
  rw [c4, hc3, c2]; simp

theorem builtin_gen {s1 s' : SpillState} {ext : external_function} {args : List (builtin_arg Nat)}
    {r : builtin_res Nat} {c : Bool} (hE1 : EqT sp X N s1)
    (h : (if c = true then (do
        modify fun state => { state with equations := [] }
        let arguments ← args.mapM (reloadBuiltin sp)
        let x ← saveBuiltin sp r
        emitSpill (.builtin ext arguments x.1)
        x.2.forM emitSpill
        if c then modify fun state => { state with equations := [] } : SpillM Unit)
      else (do
        let arguments ← args.mapM (reloadBuiltin sp)
        let x ← saveBuiltin sp r
        emitSpill (.builtin ext arguments x.1)
        x.2.forM emitSpill
        if c then modify fun state => { state with equations := [] } : SpillM Unit)).run s1 =
      .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s1 s' := by
  cases c
  · exact builtin_rest (c := false) hE1 h hX
  · obtain ⟨_, s0, h0, h⟩ := run_bind h
    have := run_modify h0; subst this
    exact builtin_rest (c := true) (s0 := { s1 with equations := [] }) (eqT_clear _ hE1.1) h hX

/-- **One spill-round instruction** extends the variables, appends code that keeps `PT`, and keeps
the reload equations typed. -/
theorem spill_t (C : Ctx origin sp X N) {age : Nat} {x : XInstruction}
    (hx : MovesOK origin X x) (hxN : ∀ z ∈ Allocator.Complete.instrVars x, z < N) {s s' : SpillState}
    (hE : EqT sp X N s) (h : (spillInstruction sp age x).run s = .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s s' := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hE1 : EqT sp X N s1 := by
    subst hs1
    refine ⟨hE.1, fun e he => ?_⟩
    obtain ⟨e', he', hv, ht⟩ := trim_mem _ _ _ e he
    obtain ⟨a, b, c, d⟩ := hE.2 e' he'
    exact ⟨hv ▸ a, ht ▸ b, ht ▸ c, hv ▸ ht ▸ d⟩
  suffices hR : Res origin sp X N s1 s' by
    subst hs1; exact hR
  clear h1 hs1 hE
  cases x with
  | move a d =>
      dsimp only at h
      simp only [MovesOK] at hx
      split at h
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        have := run_modify h2; subst this
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_modify h; subst this
        exact ⟨Prefix.refl _, ⟨[.move a d], by simp, chunk_one (fits_kept hx)⟩,
          eqT_clear _ hE1.1⟩
      split at h
      · rename_i hboth
        simp only [Bool.and_eq_true] at hboth
        obtain ⟨u, s2, h2, h⟩ := run_bind h
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_kill h4; subst this
        have := run_remember h; subst this
        obtain ⟨p2, ⟨Rs, c2, r2⟩, e2, hu⟩ := reload_t h2 hX
        have hE2 := eqT_from hE1 p2.1 e2
        have hu' : N ≤ u ∧ u < s2.variables.size ∧ subtype (ty X a) (ty X u) = true := by
          rcases hu with ⟨hc, -⟩ | ⟨-, ⟨e, he, rfl, rfl⟩ | ⟨h1, h2, h3⟩⟩
          · rw [hboth.1] at hc; cases hc
          · obtain ⟨-, b, c, d⟩ := hE1.2 e he
            exact ⟨b, Nat.lt_of_lt_of_le c p2.1, d⟩
          · exact ⟨Nat.le_trans hE1.1 h1, h2, h3 ▸ subtype_refl _⟩
        have hty := moveTyped_spilled C hx hboth.1 hboth.2
        have hd : subtype (ty X d) (ty X u) = true := hty ▸ hu'.2.2
        refine ⟨p2, ⟨Rs ++ [.spill u d], by simp [c2], chunk_append (chunk_reloads r2)
          (chunk_one (fits_spill hd))⟩, hE2.1, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hboth.2, hu'.1, hu'.2.1, hd⟩
        · exact hE2.2 e (mem_killEquation he).1
      · obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_kill h; subst this
        exact ⟨Prefix.refl _, ⟨[.move a d], by simp, chunk_one (fits_kept hx)⟩,
          hE1.1, fun e he => hE1.2 e (mem_killEquation he).1⟩
  | parmove ss ds it ft =>
      dsimp only at h
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      obtain ⟨hc4, hv4, he4⟩ := run_forM_kill ds h
      refine ⟨by rw [hv4]; exact Prefix.refl _, ⟨[.parmove ss ds it ft], by simp [hc4],
        chunk_one fun p hp => fits_kept (hx p hp)⟩, by rw [hv4]; exact hE1.1,
        fun e he => by rw [hv4]; exact hE1.2 e (he4 e he).1⟩
  | reload a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | spill a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | op o args r =>
      dsimp only at h
      have hrN : r < N := hxN r (by simp [Allocator.Complete.instrVars])
      have gen := spill_gen (origin := origin) (s' := s') (args := args) (r := r)
        (mk := fun us d => .op o us d) (fun _ _ => trivial) hE1
      cases hta : twoAddress o
      · simp only [hta] at h
        exact gen h hX
      cases args with
      | nil => simp only [hta] at h; exact gen h hX
      | cons first rest =>
          simp only [hta] at h
          cases hcr : sp.contains r <;> cases hcf : sp.contains first <;>
            simp only [hcr, hcf] at h
          · -- neither spilled
            obtain ⟨us, s2, h2, h⟩ := run_bind h
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_kill h; subst this
            obtain ⟨p2, ⟨Rs, c2, r2⟩, e2⟩ := reloads_t rest h2 hX
            have hE2 := eqT_from hE1 p2.1 e2
            exact ⟨p2, ⟨Rs ++ [.op o (first :: us) r], by simp [c2],
              chunk_append (chunk_reloads r2) (chunk_one (y := .op o (first :: us) r) trivial)⟩,
              hE2.1, fun e he => hE2.2 e (mem_killEquation he).1⟩
          · -- the first operand spilled, the result not
            obtain ⟨_, s2, h2, h⟩ := run_bind h
            have := run_kill h2; subst this
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            have := run_kill h; subst this
            obtain ⟨p5, ⟨Rs, c5, r5⟩, e5⟩ := reloads_t rest h5 hX
            refine ⟨p5, ⟨.move first r :: Rs ++ [.op o (r :: us) r], by simp [c5], ?_⟩,
              Nat.le_trans hE1.1 p5.1, fun e he => ?_⟩
            · refine chunk_window (.inl rfl) (fun y hy => ?_) ⟨_, _, rfl⟩
              obtain ⟨v, w, rfl, hv, hw, he⟩ := r5 y hy
              refine ⟨v, w, rfl, ?_, ?_, fun _ => by simp only [ty] at he; rw [he]; exact subtype_refl _⟩
              · have := hE1.1; simp at hw; omega
              · intro hvr; subst hvr; rw [hv] at hcr; cases hcr
            · obtain ⟨he, -, htr⟩ := mem_killEquation he
              rcases e5 e he with he | ⟨a, b, c, d⟩
              · simp only [List.mem_cons] at he
                rcases he with rfl | he
                · exact absurd rfl htr
                · exact eqE_mono (hE1.2 e (mem_killEquation he).1) p5.1
              · exact ⟨a, Nat.le_trans hE1.1 b, c, d ▸ subtype_refl _⟩
          · -- the result spilled, the first operand not
            obtain ⟨T, s2, h2, h⟩ := run_bind h
            obtain ⟨info, hinfo, rfl, rfl⟩ := run_spillTemp h2
            obtain ⟨us, s3, h3, h⟩ := run_bind h
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            obtain ⟨_, s5, h5, h⟩ := run_bind h
            have := run_emit h5; subst this
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            obtain ⟨_, s7, h7, h⟩ := run_bind h
            have := run_kill h7; subst this
            have := run_remember h; subst this
            obtain ⟨p3, ⟨Rs, c3, r3⟩, e3⟩ := reloads_t rest h3 hX
            have hty := fresh_ty hinfo (p3.trans hX)
            have hE2 : EqT sp X N { s1 with variables := s1.variables.push { type := info.type } } :=
              eqT_vars hE1 (by simp) fun e he => he
            have hE3 := eqT_from hE2 p3.1 e3
            have hT : subtype (ty X r) (ty X s1.variables.size) = true := hty ▸ subtype_refl _
            refine ⟨(Prefix.push _ _).trans p3, ⟨Rs ++ [.move first s1.variables.size,
              .op o (s1.variables.size :: us) s1.variables.size, .spill s1.variables.size r],
              by simp [c3], ?_⟩, hE3.1, fun e he => ?_⟩
            · refine chunk_append (chunk_reloads r3) ?_
              have hw := chunk_window (origin := origin) (X := X) (R := [])
                (m := .move first s1.variables.size) (y := .op o (s1.variables.size :: us) s1.variables.size)
                (.inl rfl) (fun _ h => nomatch h) ⟨_, _, rfl⟩
              exact chunk_append (c := [_, _]) hw (chunk_one (fits_spill hT))
            · rcases List.mem_cons.1 he with rfl | he
              · exact ⟨hcr, hE1.1, Nat.lt_of_lt_of_le (by simp) p3.1, hT⟩
              · exact hE3.2 e (mem_killEquation he).1
          · -- both spilled
            obtain ⟨T, s2, h2, h⟩ := run_bind h
            obtain ⟨info, hinfo, rfl, rfl⟩ := run_spillTemp h2
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            obtain ⟨_, s7, h7, h⟩ := run_bind h
            have := run_emit h7; subst this
            obtain ⟨_, s8, h8, h⟩ := run_bind h
            have := run_kill h8; subst this
            obtain ⟨_, s9, h9, h⟩ := run_bind h
            have := run_kill h9; subst this
            have := run_remember h; subst this
            obtain ⟨p5, ⟨Rs, c5, r5⟩, e5⟩ := reloads_t rest h5 hX
            have hty := fresh_ty hinfo (p5.trans hX)
            have hT : subtype (ty X r) (ty X s1.variables.size) = true := hty ▸ subtype_refl _
            refine ⟨(Prefix.push _ _).trans p5, ⟨.reload first s1.variables.size :: Rs ++
              [.op o (s1.variables.size :: us) s1.variables.size, .spill s1.variables.size r],
              by simp [c5], ?_⟩, Nat.le_trans hE1.1 (Nat.le_trans (by simp) p5.1), fun e he => ?_⟩
            · have hw := chunk_window (origin := origin) (X := X) (R := Rs)
                (m := .reload first s1.variables.size)
                (y := .op o (s1.variables.size :: us) s1.variables.size)
                (.inr rfl) (fun y hy => ?_) ⟨_, _, rfl⟩
              · have := chunk_append (c := .reload first s1.variables.size :: Rs ++
                  [.op o (s1.variables.size :: us) s1.variables.size]) hw (chunk_one (fits_spill hT))
                simpa using this
              · obtain ⟨v, w, rfl, hv, hw, he⟩ := r5 y hy
                refine ⟨v, w, rfl, ?_, ?_, fun _ => by simp only [ty] at he; rw [he]; exact subtype_refl _⟩
                · simp at hw; omega
                · have := (C.sp v hv).1; have := hE1.1; omega
            · rcases List.mem_cons.1 he with rfl | he
              · exact ⟨hcr, hE1.1, Nat.lt_of_lt_of_le (by simp) p5.1, hT⟩
              · obtain ⟨he, -, htT⟩ := mem_killEquation he
                obtain ⟨he, -, -⟩ := mem_killEquation he
                rcases e5 e he with he | ⟨a, b, c, d⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | he
                  · exact absurd rfl htT
                  · exact eqE_mono (hE1.2 e he) (Nat.le_trans (by simp) p5.1)
                · exact ⟨a, Nat.le_trans (Nat.le_trans hE1.1 (by simp)) b, c, d ▸ subtype_refl _⟩
  | load c a args r =>
      dsimp only at h
      exact spill_gen (args := args) (r := r) (mk := fun us d => .load c a us d)
        (fun _ _ => trivial) hE1 h hX
  | store c a args src =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨u, s3, h3, h⟩ := run_bind h
      have := run_emit h; subst this
      obtain ⟨p3, ⟨R3, c3, r3⟩, e3, -⟩ := reload_t h3 hX
      obtain ⟨p2, ⟨R2, c2, r2⟩, e2⟩ := reloads_t args h2 (p3.trans hX)
      have hE3 := eqT_from (eqT_from hE1 p2.1 e2) p3.1 e3
      exact ⟨p2.trans p3, ⟨R2 ++ R3 ++ [.store c a us u], by simp [c3, c2],
        chunk_append (chunk_append (chunk_reloads r2) (chunk_reloads r3))
          (chunk_one (y := .store c a us u) trivial)⟩, hE3⟩
  | call sg tgt args res =>
      have hT : ∃ tgt' s2, Prefix s1.variables s2.variables ∧
          (Prefix s2.variables X.variables → ∃ Rs, s2.code.toList = s1.code.toList ++ Rs ∧
            ChunkOK origin X Rs) ∧
          (((emitSpill (.call sg tgt' args res)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            refine ⟨Sum.inl u, s2, ?_, fun hP => ?_, h⟩
            · exact (reload_t h2' (X := { X with variables := s2.variables }) (Prefix.refl _)).1
            · obtain ⟨-, ⟨Rs, c2, r2⟩, -⟩ := reload_t h2' hP
              exact ⟨Rs, c2, chunk_reloads r2⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, Prefix.refl _, fun _ => ⟨[], by simp, chunk_nil⟩, h⟩
      obtain ⟨tgt', s2, p2, hc2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      obtain ⟨Rs, c2, r2⟩ := hc2 hX
      exact ⟨p2, ⟨Rs ++ [.call sg tgt' args res], by simp [c2],
        chunk_append r2 (chunk_one (y := .call sg tgt' args res) trivial)⟩,
        eqT_clear _ (Nat.le_trans hE1.1 p2.1)⟩
  | tailcall sg tgt args =>
      have hT : ∃ tgt' s2, Prefix s1.variables s2.variables ∧
          (Prefix s2.variables X.variables → ∃ Rs, s2.code.toList = s1.code.toList ++ Rs ∧
            ChunkOK origin X Rs) ∧
          (((emitSpill (.tailcall sg tgt' args)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            refine ⟨Sum.inl u, s2, ?_, fun hP => ?_, h⟩
            · exact (reload_t h2' (X := { X with variables := s2.variables }) (Prefix.refl _)).1
            · obtain ⟨-, ⟨Rs, c2, r2⟩, -⟩ := reload_t h2' hP
              exact ⟨Rs, c2, chunk_reloads r2⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, Prefix.refl _, fun _ => ⟨[], by simp, chunk_nil⟩, h⟩
      obtain ⟨tgt', s2, p2, hc2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      obtain ⟨Rs, c2, r2⟩ := hc2 hX
      exact ⟨p2, ⟨Rs ++ [.tailcall sg tgt' args], by simp [c2],
        chunk_append r2 (chunk_one (y := .tailcall sg tgt' args) trivial)⟩,
        eqT_clear _ (Nat.le_trans hE1.1 p2.1)⟩
  | cond c args t1 t2 =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      have := run_emit h; subst this
      obtain ⟨p2, ⟨R2, c2, r2⟩, e2⟩ := reloads_t args h2 hX
      exact ⟨p2, ⟨R2 ++ [.cond c us t1 t2], by simp [c2],
        chunk_append (chunk_reloads r2) (chunk_one (y := .cond c us t1 t2) trivial)⟩,
        eqT_from hE1 p2.1 e2⟩
  | jumptable a tbl =>
      dsimp only at h
      obtain ⟨u, s2, h2, h⟩ := run_bind h
      have := run_emit h; subst this
      obtain ⟨p2, ⟨R2, c2, r2⟩, e2, -⟩ := reload_t h2 hX
      exact ⟨p2, ⟨R2 ++ [.jumptable u tbl], by simp [c2],
        chunk_append (chunk_reloads r2) (chunk_one (y := .jumptable u tbl) trivial)⟩,
        eqT_from hE1 p2.1 e2⟩
  | ret args =>
      dsimp only at h
      obtain ⟨_, s2, h2, h⟩ := run_bind h
      have := run_emit h2; subst this
      have := run_modify h; subst this
      exact ⟨Prefix.refl _, ⟨[.ret args], by simp, chunk_one (y := .ret args) trivial⟩,
        eqT_clear _ hE1.1⟩
  | branch t =>
      dsimp only at h
      have := run_emit h; subst this
      exact ⟨Prefix.refl _, ⟨[.branch t], by simp, chunk_one (y := .branch t) trivial⟩,
        hE1.1, hE1.2⟩
  | builtin e args r =>
      cases e
      all_goals dsimp only at h
      all_goals first
        | exact builtin_gen hE1 h hX
        | exact builtin_annot hE1 h hX
        | exact builtin_debug hE1 h hX


end Call

/-! ## Blocks -/

section Blocks

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_pure forM_run_cons)
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix Prefix.refl Prefix.trans Prefix.push Prefix.of_ext)

variable {origin : Array (List Nat)} {sp : IndexSet} {X : XFunction} {N : Nat}

/-- A spill-round block only extends the variables. -/
theorem spillBlock_grow {age : Nat} {b : Bool} (l : List XInstruction) {s s' : SpillState}
    {u : PUnit} (h : (l.forM (spillStep sp age b)).run s = .ok (u, s')) :
    Prefix s.variables s'.variables :=
  Prefix.of_ext (XTLFixed.pres_unfold.mp
    (XTLFixed.pres_forM _ (fun _ => XTLFixed.pres_spillStep (fun _ h => h)
      (XTLFixed.pres_spillInstruction s.variables sp age _)) l) s
    (XTLFixed.Ext.refl _) u s' h)

/-- **One spill-round step**, as `spill_t`: an isolating step clears the equations around it. -/
theorem spillStep_t (C : Ctx origin sp X N) {age : Nat} {b : Bool} {x : XInstruction}
    (hx : MovesOK origin X x) (hxN : ∀ z ∈ Allocator.Complete.instrVars x, z < N) {s s' : SpillState}
    (hE : EqT sp X N s) (h : (spillStep sp age b x).run s = .ok ((), s'))
    (hX : Prefix s'.variables X.variables) : Res origin sp X N s s' := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have hE0 : EqT sp X N (SpillStep.clearIf b s) := by
    cases b
    · exact hE
    · exact eqT_clear _ hE.1
  obtain ⟨q, ⟨c, hc, hk⟩, hE1⟩ := spill_t C hx hxN hE0 h1 (by simpa using hX)
  refine ⟨by simpa using q, ⟨c, by simpa using hc, hk⟩, ?_⟩
  cases b
  · exact hE1
  · exact eqT_clear _ hE1.1

/-- **A spill-round block**, as `spill_t`. -/
theorem spillBlock_t (C : Ctx origin sp X N) {age : Nat} {b : Bool} :
    ∀ (l : List XInstruction) {s s' : SpillState},
      (∀ x ∈ l, MovesOK origin X x ∧ ∀ z ∈ instrVars x, z < N) → EqT sp X N s →
      (l.forM (spillStep sp age b)).run s = .ok ((), s') →
      Prefix s'.variables X.variables → Res origin sp X N s s'
  | [], s, s', _, hE, h, _ => by
      obtain ⟨-, rfl⟩ := run_pure h
      exact ⟨Prefix.refl _, ⟨[], by simp, chunk_nil⟩, hE⟩
  | x :: l, s, s', hl, hE, h, hX => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      have p1 := spillBlock_grow l h
      obtain ⟨q1, ⟨c1, e1, k1⟩, hE1⟩ := spillStep_t C (hl x List.mem_cons_self).1
        (hl x List.mem_cons_self).2 hE h1 (p1.trans hX)
      obtain ⟨q2, ⟨c2, e2, k2⟩, hE2⟩ := spillBlock_t C l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        hE1 h hX
      exact ⟨q1.trans q2, ⟨c1 ++ c2, by rw [e2, e1, List.append_assoc], chunk_append k1 k2⟩, hE2⟩

/-- `EndTyped` of a block whose code keeps `PT` from own types. -/
theorem endTyped_of_chunk {b : XBlock} (h : ChunkOK origin X b.instructions) :
    EndTyped origin X b := by
  intro z hz
  have := h _ pt_own z hz
  unfold holdsTypes
  rw [List.take_length]
  exact this

end Blocks

/-! ## Dead-code elimination keeps typed moves -/

section DCE

variable {origin : Array (List Nat)} {X : XFunction}

theorem zip_map_fst_snd : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | p :: l => by simp [zip_map_fst_snd l]

theorem movesOK_elim (F : XFunction) {x : XInstruction} (A : IndexSet) (hx : MovesOK origin X x)
    {y : XInstruction} (hy : y ∈ eliminateInstruction F x A) : MovesOK origin X y := by
  cases x with
  | move a b =>
      simp only [eliminateInstruction] at hy
      split at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hx
      · cases hy
  | parmove ss ds it ft =>
      rcases SpillPreserve.eliminateInstruction_cases F _ A y hy with rfl | he |
          ⟨ss', ds', it', ft', heq, hc⟩
      · exact hx
      · cases y <;> simp [SpillPreserve.erase] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact hx
      · cases heq
        rcases hc with ⟨s, d, hm, rfl⟩ | ⟨pairs, hsub, rfl⟩
        · exact hx _ hm
        · intro p hp
          rw [zip_map_fst_snd] at hp
          exact hx p (hsub.subset hp)
  | _ =>
      rcases SpillPreserve.eliminateInstruction_cases F _ A y hy with rfl | he |
          ⟨ss', ds', it', ft', heq, -⟩
      · exact hx
      · cases y <;> simp_all [SpillPreserve.erase, MovesOK]
      · cases heq

end DCE

/-! ## The spilled set -/

section Rounds

open CompCert4Lean.Allocator.Complete.XTLFixed (ex_bind_eq_ok)

/-- The spilled variables are original and not fixed to machine registers. -/
def SpillOK (original : XFunction) (sp : IndexSet) : Prop :=
  ∀ v, sp.contains v = true → v < original.variables.size ∧ ¬ FixedReg original v

theorem spillOK_union {original : XFunction} {sp needed : IndexSet} {g : XFunction} {c : Coloring}
    (hsp : SpillOK original sp) (hstack : Provenance.StackSet c needed)
    (hfix : ∀ x l, (variableInfo g x).fixed = some l → c.locations[x]? = some l)
    (hext : XTLFixed.Ext original.variables g.variables)
    (hbound : (needed.toList.any fun index => index >= original.variables.size) = false) :
    SpillOK original (setUnion sp needed) := by
  intro v hv
  rw [contains_setUnion, Bool.or_eq_true] at hv
  rcases hv with hv | hv
  · exact hsp v hv
  · have hmem : v ∈ needed := Std.TreeSet.mem_iff_contains.2 hv
    have hlt : v < original.variables.size := by
      have := List.any_eq_false.1 hbound v (Std.TreeSet.mem_toList.2 hmem)
      simpa using this
    refine ⟨hlt, fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨sl, pos, ty, hs⟩ := hstack v hmem
    have hg : variableInfo g v = variableInfo original v := by
      unfold variableInfo; rw [hext.2.1 v hlt]
    rw [← hg] at hm
    rw [hfix v _ hm] at hs
    cases hs

theorem roundsTrace_spilled {cfg : CompilerConfig} {context : AllocationContext}
    {original : XFunction} :
    ∀ round spilled g L c tg, SpillOK original spilled →
      roundsTrace cfg context original round spilled = .ok (g, L, c, tg) →
      g = original ∨ ∃ sp rd n, SpillOK original sp ∧ insertSpills original sp rd = .ok (g, n)
  | round, spilled, g, L, c, tg, hsp, h => by
      unfold roundsTrace at h
      dsimp only at h
      split at h
      all_goals
        obtain ⟨⟨g', n⟩, hg, h⟩ := ex_bind_eq_ok h
        have hg' : (g' = original ∨ insertSpills original spilled round = .ok (g', n)) := by
          first
          | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
             exact .inl hg.1.symm)
          | exact .inr hg
        have hext : XTLFixed.Ext original.variables g'.variables := by
          rcases hg' with rfl | hg'
          · exact XTLFixed.Ext.refl _
          · exact XTLFixed.insertSpills_ext hg'
        obtain ⟨L', hL', h⟩ := ex_bind_eq_ok h
        obtain ⟨c', hc', h⟩ := ex_bind_eq_ok h
        obtain ⟨needed, hn, h⟩ := ex_bind_eq_ok h
        split at h
        · obtain ⟨⟨x, a, b⟩, hx, h⟩ := ex_bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rcases hg' with rfl | hg'
          · exact .inl rfl
          · exact .inr ⟨_, _, _, hsp, hg'⟩
        · split at h
          · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h
          · rename_i hany
            split at h
            · refine roundsTrace_spilled _ _ g L c tg ?_ h
              exact spillOK_union hsp (Provenance.neededSpills_stack _ _ _ hn)
                (BuiltinFacts.findColoring_fixed cfg context _ _ _ hc') hext (by simpa using hany)
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

/-- The trace's final function: the dead-code-free initial XTL or a spill round of it over an
admissible spilled set. -/
theorem trace_spilled {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) :
    t.function = (eliminateDeadCode t.initial t.initialLiveness).1 ∨
      ∃ sp rd n, SpillOK (eliminateDeadCode t.initial t.initialLiveness).1 sp ∧
        insertSpills (eliminateDeadCode t.initial t.initialLiveness).1 sp rd = .ok (t.function, n) := by
  unfold allocateTrace at ht
  dsimp only at ht
  split at ht
  · obtain ⟨_, _, h⟩ := ex_bind_eq_ok ht
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨⟨g, L, c, tg⟩, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact roundsTrace_spilled _ _ _ _ _ _ (fun v hv => by simp at hv) hr
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok ht; cases h

end Rounds

/-! ## Assembly -/

section Assembly

open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix Prefix.refl Prefix.trans Prefix.of_ext)

theorem vinfo_prefix {V V' : Array Variable} (h : Prefix V V') {z : Nat} (hz : z < V.size) :
    (V'[z]?.getD { type := .Tint }) = (V[z]?.getD { type := .Tint }) := by rw [h.2 z hz]

theorem movesOK_congr {origin : Array (List Nat)} {X X' : XFunction} {x : XInstruction}
    (h : ∀ z ∈ instrVars x, variableInfo X z = variableInfo X' z) (hx : MovesOK origin X x) :
    MovesOK origin X' x := by
  have mt : ∀ a d, variableInfo X a = variableInfo X' a → variableInfo X d = variableInfo X' d →
      MoveTyped origin X a d → MoveTyped origin X' a d := by
    intro a d ha hd hm
    unfold MoveTyped FixedReg at *
    rw [← ha, ← hd]; exact hm
  cases x with
  | move a d => exact mt a d (h a (by simp [instrVars])) (h d (by simp [instrVars])) hx
  | parmove ss ds it ft =>
      intro p hp
      exact mt _ _ (h _ (by simp [instrVars, (List.of_mem_zip hp).1]))
        (h _ (by simp [instrVars, (List.of_mem_zip hp).2])) (hx p hp)
  | _ => trivial

theorem fits_of_moves {origin : Array (List Nat)} {X : XFunction} {x : XInstruction}
    (hx : MovesOK origin X x) (hns : isSpillCode x = false) : Fits origin X x := by
  cases x with
  | move a d => exact fits_kept hx
  | parmove ss ds it ft => exact fun p hp => fits_kept (hx p hp)
  | reload | spill => cases hns
  | _ => trivial

theorem eqE_congr {sp : IndexSet} {N hi : Nat} {X X' : XFunction} {e : Equation}
    (h : ∀ z < hi, ty X z = ty X' z) (hv : e.value < hi) (he : EqE sp X N hi e) :
    EqE sp X' N hi e := by
  obtain ⟨a, b, c, d⟩ := he
  exact ⟨a, b, c, by rw [← h _ hv, ← h _ c]; exact d⟩

open SpillLiveness TraceConflicts XTLFixed EntryPremises EntryBlockProof EntryLayoutProof in
/-- Range roots are initial variables. -/
theorem root_lt {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (ho : rangeOrigins t = .ok origin) {z : Nat}
    (hz : isRoot origin z = true) : z < t.initial.variables.size := by
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial ht
  obtain ⟨R, P, I, entry, locations, code0, hsplit, hfind, hbsize, hentry0, hblocksI, hlast0, hRV,
    hloclen, hlocs, hdlen, hshape, htemps, hpre⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, -⟩ := hsplit
  subst hR
  subst hP
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  cases hzo : origin[z]? with
  | none => simp [isRoot, hzo] at hz
  | some l =>
      rcases EntryObligation.origin_sound ho z l hzo with rfl | ⟨k', rfl, m, hm, i, hi, hroot⟩
      · simp [isRoot, hzo] at hz
      · subst hroot
        obtain ⟨hlt, -⟩ := root_unfixed hown (rangeOf_owner hown hgood hm hi)
        exact Nat.lt_of_lt_of_le hlt hRV

open SpillLiveness TraceConflicts in
/-- **`EndTypedAll` from `MovesTyped`.** -/
theorem endTypedAll_of (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (hM : MovesTyped cfg context f) : EndTypedAll cfg context f := by
  intro t origin ht ho i b hb
  obtain ⟨types, htypes, hinit, -, -⟩ := trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f types hwt) hinit
  obtain ⟨hwf1, hno1, hvars1, -, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  let X1 := (eliminateDeadCode t.initial t.initialLiveness).1
  let N := X1.variables.size
  have hnr : ∀ w, N ≤ w → isRoot origin w = false := by
    intro w hw
    cases hr : isRoot origin w
    · rfl
    · have := root_lt ht ho hr
      have h2 : N = t.initial.variables.size := congrArg Array.size hvars1
      omega
  have hmov : ∀ (k : Nat) (b : XBlock), X1.blocks[k]? = some b → ∀ x ∈ b.instructions,
      MovesOK origin t.function x :=
    SpillPreserve.eliminateDeadCode_preserves t.initial t.initialLiveness
      (fun _ y => MovesOK origin t.function y)
      (fun k b hb x hx A y hy => movesOK_elim _ A (hM t origin ht ho k b hb x hx) hy)
  have hvar : ∀ (k : Nat) (b : XBlock), X1.blocks[k]? = some b → ∀ x ∈ b.instructions,
      ∀ z ∈ instrVars x, z < N := by
    intro k b hb x hx z hz
    exact ((hwf1.2 b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb))).2 x hx).1 z hz
  rcases trace_spilled ht with hg | ⟨sp, rd, n, hsp, hs⟩
  · have hb1 : X1.blocks[i]? = some b := by rw [hg] at hb; exact hb
    refine endTyped_of_chunk (chunk_fits fun x hx => fits_of_moves (hmov i b hb1 x hx) ?_)
    exact hno1 b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb1)) x hx
  · have hext := XTLFixed.insertSpills_ext hs
    have hpred1 : LivenessSound.PredWF X1 :=
      LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
    let VX : Array Variable → XFunction := fun V => { X1 with variables := V }
    let S : SpillState → Prop := fun s => N ≤ s.variables.size ∧ Prefix X1.variables s.variables
    let I : List Equation → Holds → Array Variable → Prop := fun E _ V =>
      ∀ e ∈ E, e.value < V.size ∧ EqE sp (VX V) N V.size e
    -- Facts over any extension of the original variables.
    have hctx : ∀ X : XFunction, Prefix X1.variables X.variables → Ctx origin sp X N := by
      intro X hX
      refine ⟨hnr, fun v hv => ⟨(hsp v hv).1, fun hf => (hsp v hv).2 ?_⟩⟩
      unfold FixedReg variableInfo at hf ⊢
      rwa [vinfo_prefix hX (hsp v hv).1] at hf
    have hmovX : ∀ X : XFunction, Prefix X1.variables X.variables → ∀ (k : Nat) (b : XBlock),
        X1.blocks[k]? = some b → ∀ x ∈ b.instructions, MovesOK origin X x ∧ ∀ z ∈ instrVars x, z < N := by
      intro X hX k b hb x hx
      refine ⟨movesOK_congr (fun z hz => ?_) (hmov k b hb x hx), hvar k b hb x hx⟩
      unfold variableInfo
      have hz' := hvar k b hb x hx z hz
      rw [vinfo_prefix hX hz', vinfo_prefix (Prefix.of_ext hext) hz']
    have hty : ∀ {V V' : Array Variable} (X' : XFunction), Prefix V V' → X'.variables = V' →
        ∀ z < V.size, ty (VX V) z = ty X' z := by
      intro V V' X' hp hX' z hz
      simp only [ty, variableInfo, VX, hX']
      rw [vinfo_prefix hp hz]
    have hconv : ∀ {s : SpillState} (X' : XFunction), S s → I s.equations {} s.variables →
        Prefix s.variables X'.variables → EqT sp X' N s := by
      intro s X' hS hI hp
      exact ⟨hS.1, fun e he => eqE_congr (hty X' hp rfl) (hI e he).1 (hI e he).2⟩
    obtain ⟨fin, hgv, -, hruns⟩ := SpillTraversal.insertSpills_runs (step := fun H _ => H)
      (close := fun _ H => H) (I := I) (S := S) (R := fun s s' => Prefix s.variables s'.variables)
      rd hpred1 (fun _ _ e he => nomatch he) (fun s E hs => hs) (fun s => Prefix.refl _)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ => Prefix.refl _)
      (fun s s' E H hR hI e he => ⟨Nat.lt_of_lt_of_le (hI e he).1 hR.1,
        eqE_mono (eqE_congr (hty (VX s'.variables) hR rfl) (hI e he).1 (hI e he).2) hR.1⟩)
      (fun index block hblock s0 s1 H hS0 hc0 hI0 hrun => by
        have p01 := spillBlock_grow block.instructions hrun
        have hS1 : S s1 := ⟨Nat.le_trans hS0.1 p01.1, hS0.2.trans p01⟩
        have hP1 : Prefix X1.variables (VX s1.variables).variables := hS1.2
        obtain ⟨-, -, hE1⟩ := spillBlock_t (hctx _ hP1) block.instructions
          (hmovX _ hP1 index block hblock) (hconv (VX s1.variables) hS0 hI0 p01) hrun (Prefix.refl _)
        exact ⟨hS1, p01, fun e he => ⟨Nat.lt_of_lt_of_le (hsp e.value (hE1.2 e he).1).1 hS1.1,
          hE1.2 e he⟩⟩)
      ⟨Nat.le_refl _, Prefix.refl _⟩ hs
    obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc0, hE, hrun, hins, hinc, hR1⟩ :=
      hruns i b hb
    rw [hb] at hb'; cases hb'
    have hX1 : Prefix s1.variables t.function.variables := by rw [hgv]; exact hR1
    have p01 := spillBlock_grow b0.instructions hrun
    have hE0 : EqT sp t.function N s0 := by
      refine ⟨hS0.1, fun e he => ?_⟩
      rw [hE] at he
      rcases hinc with rfl | ⟨hI, -⟩
      · cases he
      · exact eqE_congr (hty t.function (p01.trans hX1) rfl) (hI e he).1 (hI e he).2
    obtain ⟨-, ⟨c, hcode, hchunk⟩, -⟩ := spillBlock_t (hctx _ (Prefix.of_ext hext))
      b0.instructions (hmovX _ (Prefix.of_ext hext) i b0 hb0) hE0 hrun hX1
    refine endTyped_of_chunk ?_
    rw [hins, hcode, hc0]
    simpa using hchunk

end Assembly

/-- **`EndTypedAll`**, unconditionally. -/
theorem endTypedAll (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    EndTypedAll cfg context f :=
  endTypedAll_of cfg context f (KeyTypesMovesProof.movesTyped cfg context f)

end CompCert4Lean.Allocator.Complete.KeyTypesEnd
