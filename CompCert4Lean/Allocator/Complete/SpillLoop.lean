import CompCert4Lean.Allocator.Complete.SpillProvenance

/-!
# The outer spill loop makes progress (plan §4.6)

`allocationRounds` recurses on `original.variables.size - spilled.size`. A retry needs the
accumulated set to grow and to stay inside the original variables; otherwise the loop stops with
`noProgressError`. This file shows that, over a spill-ready original function, every retry
passes that test (`allocationRounds_retry`):

* `neededSpills` only requests original variables (`round_registers`: fresh spill temporaries
  always get machine registers), so the union stays inside the original variables;
* at least one request is not spilled yet (`neededSpills_progress`).

The requests are not disjoint from `spilled`: a stack-to-stack move requests both endpoints, and
`spillInstruction` re-emits a move with one spilled endpoint. What spill insertion does ensure
(`insertSpills_clean`) is that no operand that needs a machine register is spilled and no move
has both endpoints spilled. A request then comes either from an operand, which is not spilled, or
from a move, one of whose endpoints is not spilled.

None of this depends on the age limit of reload equations, so the round-based schedule (age 3,
1 and then 0) needs no separate argument.
-/

namespace CompCert4Lean.Allocator.Complete.SpillLoop

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Provenance
open Common.AST Backend.Locations

/-! ## Spill code never puts a spilled variable where a register is required -/

section Clean

variable (spilled : IndexSet)

/-- `x` is not spilled. -/
def Unsp (x : Nat) : Prop := spilled.contains x = false

/-- No operand of `ins` that needs a machine register is spilled, and a move has at most one
spilled endpoint. -/
def Clean (ins : XInstruction) : Prop :=
  (∀ x ∈ requiresRegister ins, Unsp spilled x) ∧
    ∀ s d, ins = .move s d → Unsp spilled s ∨ Unsp spilled d

theorem clean_of_requires {ins : XInstruction} (h : ∀ x ∈ requiresRegister ins, Unsp spilled x)
    (hm : ∀ s d, ins ≠ .move s d) : Clean spilled ins :=
  ⟨h, fun s d e => absurd e (hm s d)⟩

theorem clean_nil {ins : XInstruction} (h : requiresRegister ins = [])
    (hm : ∀ s d, ins ≠ .move s d) : Clean spilled ins :=
  clean_of_requires spilled (by simp [h]) hm

/-- Invariant of spill insertion: the variable table extends the original one (`n` variables),
emitted code is clean and reload equations name unspilled temporaries. -/
structure CInv (n : Nat) (s : SpillState) : Prop where
  grow : n ≤ s.variables.size
  code : ∀ i ∈ s.code.toList, Clean spilled i
  eqs : ∀ e ∈ s.equations, Unsp spilled e.temporary

variable {n : Nat} (hsp : ∀ x, spilled.contains x = true → x < n)

theorem Hoare.intro {α : Type} {P : SpillState → Prop} {F : Prop} {m : SpillM α}
    {Q : α → SpillState → Prop} (h : F → Hoare P m Q) : Hoare (fun s => P s ∧ F) m Q :=
  fun s hs a s' hr => h hs.2 s hs.1 a s' hr

theorem emit_spec (i : XInstruction) (hi : Clean spilled i) :
    Hoare (CInv spilled n) (emitSpill i) (fun _ => CInv spilled n) :=
  Hoare.modify _ fun s h => ⟨h.grow, fun j hj => by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact h.code j hj
    · exact hi, h.eqs⟩

theorem kill_spec (v : Nat) : Hoare (CInv spilled n) (killValue v) (fun _ => CInv spilled n) :=
  Hoare.modify _ fun _ h => ⟨h.grow, h.code, fun e he => h.eqs e (List.mem_filter.mp he).1⟩

theorem remember_spec (v t : Nat) (ht : Unsp spilled t) :
    Hoare (CInv spilled n) (rememberValue v t) (fun _ => CInv spilled n) :=
  Hoare.modify _ fun s h => ⟨h.grow, h.code, fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ht
    · exact h.eqs e he⟩

theorem clear_spec :
    Hoare (CInv spilled n) (modify fun state => { state with equations := [] } : SpillM Unit)
      (fun _ => CInv spilled n) :=
  Hoare.modify _ fun _ h => ⟨h.grow, h.code, by simp⟩

include hsp

theorem spillTemporary_unsp (v : Nat) :
    Hoare (CInv spilled n) (spillTemporary v) (fun r s => CInv spilled n s ∧ Unsp spilled r) := by
  intro s h r s' hr
  obtain ⟨info, _, rfl, rfl⟩ := spillTemporary_run v s r s' hr
  refine ⟨⟨by simp; have := h.grow; omega, h.code, h.eqs⟩, ?_⟩
  unfold Unsp
  cases hc : spilled.contains s.variables.size
  · rfl
  · have := hsp _ hc; have := h.grow; omega

theorem reload_unsp (v : Nat) :
    Hoare (CInv spilled n) (reloadValue spilled v)
      (fun r s => CInv spilled n s ∧ Unsp spilled r) := by
  unfold reloadValue
  split
  · next hc => exact Hoare.pure v fun s h => ⟨h, by simpa [Unsp] using hc⟩
  · refine Hoare.bind (Q := fun st s => CInv spilled n s ∧ st = s)
      (Hoare.get fun s h => ⟨h, rfl⟩) fun st => ?_
    split
    · next eq heq =>
      refine Hoare.seq (Q := fun s => CInv spilled n s ∧ Unsp spilled eq.temporary)
        (Hoare.modify _ fun s h => ⟨⟨h.1.grow, h.1.code, h.1.eqs⟩, ?_⟩)
        (Hoare.pure _ fun s h => h)
      obtain ⟨h1, rfl⟩ := h
      exact h1.eqs eq (List.mem_of_find?_eq_some heq)
    · refine Hoare.bind (Hoare.mono (spillTemporary_unsp spilled hsp v) (fun s h => h.1)
        (fun _ _ h => h)) fun t => Hoare.intro fun ht => ?_
      refine Hoare.seq (emit_spec spilled _ (clean_nil spilled rfl (by intro _ _ h; cases h))) ?_
      exact Hoare.seq (remember_spec spilled v t ht) (Hoare.pure _ fun s h => ⟨h, ht⟩)

theorem reloads_unsp (l : List Nat) :
    Hoare (CInv spilled n) (l.mapM (reloadValue spilled))
      (fun rs s => CInv spilled n s ∧ ∀ r ∈ rs, Unsp spilled r) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => ⟨h, by simp⟩
  | cons x rest ih =>
      simp only [List.mapM_cons]
      refine Hoare.bind (reload_unsp spilled hsp x) fun r => Hoare.intro fun hr => ?_
      refine Hoare.bind ih fun rs => Hoare.intro fun hrs => Hoare.pure _ fun s h => ⟨h, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hr
      · exact hrs y hy

theorem save_unsp (v : Nat) :
    Hoare (CInv spilled n) (saveValue spilled v)
      (fun r s => CInv spilled n s ∧ Unsp spilled r.1 ∧ ∀ i ∈ r.2, Clean spilled i) := by
  unfold saveValue
  refine Hoare.bind (kill_spec spilled v) fun _ => ?_
  split
  · next hc => exact Hoare.pure _ fun s h => ⟨h, by simpa [Unsp] using hc, by simp⟩
  · refine Hoare.bind (spillTemporary_unsp spilled hsp v) fun t => Hoare.intro fun ht => ?_
    refine Hoare.seq (remember_spec spilled v t ht) (Hoare.pure _ fun s h => ⟨h, ht, ?_⟩)
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact clean_nil spilled rfl (by intro _ _ h; cases h)

theorem reloadBuiltin_unsp :
    ∀ a : builtin_arg Nat, Hoare (CInv spilled n) (reloadBuiltin spilled a)
      (fun r s => CInv spilled n s ∧ ∀ x ∈ params_of_builtin_arg r, Unsp spilled x)
  | .BA v => by
      simp only [reloadBuiltin]
      exact Hoare.bind (reload_unsp spilled hsp v) fun r => Hoare.intro fun hr =>
        Hoare.pure _ fun s h => ⟨h, by simp [params_of_builtin_arg, hr]⟩
  | .BA_splitlong hi lo => by
      simp only [reloadBuiltin]
      refine Hoare.bind (reloadBuiltin_unsp hi) fun r1 => Hoare.intro fun h1 => ?_
      refine Hoare.bind (reloadBuiltin_unsp lo) fun r2 => Hoare.intro fun h2 =>
        Hoare.pure _ fun s h => ⟨h, ?_⟩
      intro x hx
      simp only [params_of_builtin_arg, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
  | .BA_addptr hi lo => by
      simp only [reloadBuiltin]
      refine Hoare.bind (reloadBuiltin_unsp hi) fun r1 => Hoare.intro fun h1 => ?_
      refine Hoare.bind (reloadBuiltin_unsp lo) fun r2 => Hoare.intro fun h2 =>
        Hoare.pure _ fun s h => ⟨h, ?_⟩
      intro x hx
      simp only [params_of_builtin_arg, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      simp only [reloadBuiltin]; exact Hoare.pure _ fun s h => ⟨h, by simp [params_of_builtin_arg]⟩

theorem reloadBuiltins_unsp (l : List (builtin_arg Nat)) :
    Hoare (CInv spilled n) (l.mapM (reloadBuiltin spilled))
      (fun rs s => CInv spilled n s ∧ ∀ x ∈ params_of_builtin_args rs, Unsp spilled x) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => ⟨h, by simp [params_of_builtin_args]⟩
  | cons a rest ih =>
      simp only [List.mapM_cons]
      refine Hoare.bind (reloadBuiltin_unsp spilled hsp a) fun r => Hoare.intro fun hr => ?_
      refine Hoare.bind ih fun rs => Hoare.intro fun hrs => Hoare.pure _ fun s h => ⟨h, ?_⟩
      intro x hx
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hr x hx
      · exact hrs x hx

theorem saveBuiltin_unsp :
    ∀ r : builtin_res Nat, Hoare (CInv spilled n) (saveBuiltin spilled r)
      (fun r s => CInv spilled n s ∧ (∀ x ∈ params_of_builtin_res r.1, Unsp spilled x) ∧
        ∀ i ∈ r.2, Clean spilled i)
  | .BR v => by
      simp only [saveBuiltin]
      exact Hoare.bind (save_unsp spilled hsp v) fun r => Hoare.intro fun hr =>
        Hoare.pure _ fun s h => ⟨h, by simp [params_of_builtin_res, hr.1], hr.2⟩
  | .BR_none => by
      simp only [saveBuiltin]
      exact Hoare.pure _ fun s h => ⟨h, by simp [params_of_builtin_res], by simp⟩
  | .BR_splitlong hi lo => by
      simp only [saveBuiltin]
      refine Hoare.bind (saveBuiltin_unsp hi) fun r1 => Hoare.intro fun h1 => ?_
      refine Hoare.bind (saveBuiltin_unsp lo) fun r2 => Hoare.intro fun h2 =>
        Hoare.pure _ fun s h => ⟨h, ?_, ?_⟩
      · intro x hx
        simp only [params_of_builtin_res, List.mem_append] at hx
        rcases hx with hx | hx
        · exact h1.1 x hx
        · exact h2.1 x hx
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact h1.2 i hi
        · exact h2.2 i hi

omit hsp in
theorem emits_spec (after : List XInstruction) (h : ∀ i ∈ after, Clean spilled i) :
    Hoare (CInv spilled n) (after.forM emitSpill) (fun _ => CInv spilled n) := by
  induction after with
  | nil => exact Hoare.pure _ fun s h => h
  | cons i rest ih =>
      simp only [List.forM]
      exact Hoare.bind (emit_spec spilled i (h i (by simp))) fun _ =>
        ih (fun j hj => h j (by simp [hj]))

omit hsp in
theorem kills_spec (l : List Nat) :
    Hoare (CInv spilled n) (l.forM killValue) (fun _ => CInv spilled n) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => h
  | cons x rest ih =>
      simp only [List.forM]
      exact Hoare.bind (kill_spec spilled x) fun _ => ih

omit hsp in
theorem requiresRegister_builtin (ef : external_function) (args : List (builtin_arg Nat))
    (res : builtin_res Nat) :
    ∀ x ∈ requiresRegister (.builtin ef args res),
      x ∈ params_of_builtin_args args ++ params_of_builtin_res res := by
  intro x hx
  cases ef <;> simp_all [requiresRegister]

theorem spillInstruction_clean (maxAge : Nat) (ins : XInstruction) :
    Hoare (CInv spilled n) (spillInstruction spilled maxAge ins) (fun _ => CInv spilled n) := by
  unfold spillInstruction
  refine Hoare.bind (Q := fun _ s => CInv spilled n s) (Hoare.modify _ fun s h =>
    ⟨h.grow, h.code, fun e he => by
      obtain ⟨e', he', ht⟩ := trimEquations_mem _ _ _ e he
      unfold Unsp; rw [ht]; exact h.eqs e' he'⟩) fun _ => ?_
  have nomove : ∀ {i : XInstruction}, (∀ s d, i ≠ .move s d) → requiresRegister i = [] →
      Clean spilled i := fun hm h => clean_nil spilled h hm
  split
  · -- move
    next src dst =>
    split
    · next hc =>
      refine Hoare.seq (clear_spec spilled) (Hoare.seq (emit_spec spilled _
        ⟨by simp [requiresRegister], fun s d he => ?_⟩) (clear_spec spilled))
      cases he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact .inr hc.2
    split
    · refine Hoare.bind (reload_unsp spilled hsp src) fun t => Hoare.intro fun ht => ?_
      refine Hoare.seq (emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)) ?_
      exact Hoare.seq (kill_spec spilled dst) (remember_spec spilled dst t ht)
    · next hc =>
      refine Hoare.seq (emit_spec spilled _ ⟨by simp [requiresRegister], ?_⟩) (kill_spec spilled dst)
      intro s d he
      cases he
      unfold Unsp
      cases h1 : spilled.contains src <;> cases h2 : spilled.contains dst <;> simp_all
  · exact Hoare.throw _
  · exact Hoare.throw _
  · -- parmove
    exact Hoare.seq (emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)) (kills_spec spilled _)
  · -- op
    next operation arguments result =>
    split
    · next first rest htwo =>
      split
      · next h1 h2 =>
        refine Hoare.bind (reloads_unsp spilled hsp rest) fun rs => Hoare.intro fun hrs => ?_
        refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h)))
          (kill_spec spilled result)
        intro x hx
        simp only [requiresRegister, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact h1
        · exact h2
        · exact hrs x hx
      · next h1 h2 =>
        refine Hoare.bind (spillTemporary_unsp spilled hsp result) fun t => Hoare.intro fun ht => ?_
        refine Hoare.bind (reloads_unsp spilled hsp rest) fun rs => Hoare.intro fun hrs => ?_
        refine Hoare.seq (emit_spec spilled _ ⟨by simp [requiresRegister], fun s d he => by
          cases he; exact .inl h2⟩) ?_
        refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h))) ?_
        · intro x hx
          simp only [requiresRegister, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ht
          · exact ht
          · exact hrs x hx
        refine Hoare.seq (emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)) ?_
        exact Hoare.seq (kill_spec spilled result) (remember_spec spilled result t ht)
      · next h1 h2 =>
        refine Hoare.seq (kill_spec spilled result) ?_
        refine Hoare.seq (remember_spec spilled first result h1) ?_
        refine Hoare.seq (emit_spec spilled _ ⟨by simp [requiresRegister], fun s d he => by
          cases he; exact .inr h1⟩) ?_
        refine Hoare.bind (reloads_unsp spilled hsp rest) fun rs => Hoare.intro fun hrs => ?_
        refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h)))
          (kill_spec spilled result)
        intro x hx
        simp only [requiresRegister, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact h1
        · exact h1
        · exact hrs x hx
      · refine Hoare.bind (spillTemporary_unsp spilled hsp result) fun t => Hoare.intro fun ht => ?_
        refine Hoare.seq (remember_spec spilled first t ht) ?_
        refine Hoare.seq (emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)) ?_
        refine Hoare.bind (reloads_unsp spilled hsp rest) fun rs => Hoare.intro fun hrs => ?_
        refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h))) ?_
        · intro x hx
          simp only [requiresRegister, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ht
          · exact ht
          · exact hrs x hx
        refine Hoare.seq (emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)) ?_
        refine Hoare.seq (kill_spec spilled result) ?_
        exact Hoare.seq (kill_spec spilled t) (remember_spec spilled result t ht)
    · refine Hoare.bind (reloads_unsp spilled hsp _) fun rs => Hoare.intro fun hrs => ?_
      refine Hoare.bind (save_unsp spilled hsp result) fun r => Hoare.intro fun hr => ?_
      obtain ⟨r, after⟩ := r
      refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h)))
        (emits_spec spilled after hr.2)
      intro x hx
      simp only [requiresRegister, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hr.1
      · exact hrs x hx
  · -- load
    refine Hoare.bind (reloads_unsp spilled hsp _) fun rs => Hoare.intro fun hrs => ?_
    refine Hoare.bind (save_unsp spilled hsp _) fun r => Hoare.intro fun hr => ?_
    obtain ⟨r, after⟩ := r
    refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h)))
      (emits_spec spilled after hr.2)
    intro x hx
    simp only [requiresRegister, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr.1
    · exact hrs x hx
  · -- store
    refine Hoare.bind (reloads_unsp spilled hsp _) fun rs => Hoare.intro fun hrs => ?_
    refine Hoare.bind (reload_unsp spilled hsp _) fun r => Hoare.intro fun hr => ?_
    refine emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h))
    intro x hx
    simp only [requiresRegister, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact hrs x hx
  · -- call
    refine Hoare.seq (clear_spec spilled) ?_
    split
    · refine Hoare.bind (Q := fun t s => CInv spilled n s ∧ ∀ x ∈ targetUses t, Unsp spilled x)
        (Hoare.map _ (Hoare.mono (reload_unsp spilled hsp _) (fun s h => h)
          (fun r s h => ⟨h.1, by simp [targetUses, h.2]⟩))) fun t => Hoare.intro fun ht => ?_
      exact Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ht (by intro _ _ h; cases h)))
        (clear_spec spilled)
    · refine Hoare.bind (Q := fun t s => CInv spilled n s ∧ ∀ x ∈ targetUses t, Unsp spilled x)
        (Hoare.pure _ fun s h => ⟨h, by simp [targetUses]⟩) fun t => Hoare.intro fun ht => ?_
      exact Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ht (by intro _ _ h; cases h)))
        (clear_spec spilled)
  · -- tailcall
    refine Hoare.seq (clear_spec spilled) ?_
    split
    · refine Hoare.bind (Q := fun t s => CInv spilled n s ∧ ∀ x ∈ targetUses t, Unsp spilled x)
        (Hoare.map _ (Hoare.mono (reload_unsp spilled hsp _) (fun s h => h)
          (fun r s h => ⟨h.1, by simp [targetUses, h.2]⟩))) fun t => Hoare.intro fun ht => ?_
      exact Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ht (by intro _ _ h; cases h)))
        (clear_spec spilled)
    · refine Hoare.bind (Q := fun t s => CInv spilled n s ∧ ∀ x ∈ targetUses t, Unsp spilled x)
        (Hoare.pure _ fun s h => ⟨h, by simp [targetUses]⟩) fun t => Hoare.intro fun ht => ?_
      exact Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ht (by intro _ _ h; cases h)))
        (clear_spec spilled)
  · refine Hoare.bind (saveBuiltin_unsp spilled hsp _) fun r => Hoare.intro fun hr => ?_
    obtain ⟨r, after⟩ := r
    refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h)))
      (emits_spec spilled after hr.2)
    intro x hx
    simp only [requiresRegister] at hx
    exact hr.1 x hx
  · refine Hoare.bind (kills_spec spilled _) fun _ => ?_
    refine Hoare.bind (saveBuiltin_unsp spilled hsp _) fun r => Hoare.intro fun hr => ?_
    obtain ⟨r, after⟩ := r
    refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h)))
      (emits_spec spilled after hr.2)
    intro x hx
    simp only [requiresRegister] at hx
    exact hr.1 x hx
  · -- builtin
    next external arguments result _ _ =>
    dsimp only
    split
    refine Hoare.bind (clear_spec spilled) fun _ => ?_
    all_goals
      refine Hoare.bind (reloadBuiltins_unsp spilled hsp _) fun rs => Hoare.intro fun hrs => ?_
      refine Hoare.bind (saveBuiltin_unsp spilled hsp _) fun r => Hoare.intro fun hr => ?_
      obtain ⟨r, after⟩ := r
      refine Hoare.seq (emit_spec spilled _ (clean_of_requires spilled ?_ (by intro _ _ h; cases h))) ?_
      · intro x hx
        rcases List.mem_append.mp (requiresRegister_builtin _ _ _ x hx) with hx | hx
        · exact hrs x hx
        · exact hr.1 x hx
      refine Hoare.seq (emits_spec spilled after hr.2) ?_
      first
        | exact clear_spec spilled
        | exact Hoare.pure _ fun s h => h
        | split <;> first | exact clear_spec spilled | exact Hoare.pure _ fun s h => h
  · refine Hoare.bind (reloads_unsp spilled hsp _) fun rs => Hoare.intro fun hrs =>
      emit_spec spilled _ (clean_of_requires spilled hrs (by intro _ _ h; cases h))
  · refine Hoare.bind (reload_unsp spilled hsp _) fun r => Hoare.intro fun hr =>
      emit_spec spilled _ (clean_of_requires spilled (by simp [requiresRegister, hr])
        (by intro _ _ h; cases h))
  · exact Hoare.seq (emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)) (clear_spec spilled)
  · exact emit_spec spilled _ (nomove (by intro _ _ h; cases h) rfl)

theorem forM_spillInstruction_clean (maxAge : Nat) (l : List XInstruction) :
    Hoare (CInv spilled n) (l.forM (spillInstruction spilled maxAge)) (fun _ => CInv spilled n) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => h
  | cons ins rest ih =>
      simp only [List.forM]
      exact Hoare.bind (spillInstruction_clean spilled hsp maxAge ins) fun _ => ih

theorem forM_spillStep_clean (maxAge : Nat) (b : Bool) (l : List XInstruction) :
    Hoare (CInv spilled n) (l.forM (spillStep spilled maxAge b)) (fun _ => CInv spilled n) :=
  Hoare.forM_spillStep (fun _ h => ⟨h.grow, h.code, by simp⟩) l fun x _ =>
    spillInstruction_clean spilled hsp maxAge x

end Clean


/-! ## The traversal rewrites every block -/

section Traversal

variable (orig : XFunction) (spilled : IndexSet) (maxAge : Nat)
  (hsp : ∀ x, spilled.contains x = true → x < orig.variables.size)
include hsp

/-- Every visited block of `blocks` is clean. -/
def DoneClean (visited : IndexSet) (blocks : Array XBlock) : Prop :=
  ∀ j, visited.contains j = true → ∀ blk, blocks[j]? = some blk →
    ∀ ins ∈ blk.instructions, Clean spilled ins

theorem spillTraversal_clean :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (st : SpillState), blocks.size = orig.blocks.size →
      orig.variables.size ≤ st.variables.size → DoneClean spilled visited blocks →
      (∀ j < orig.blocks.size, visited.contains j = true ∨ ∃ q ∈ pending, q.1 = j) →
      (∀ q ∈ pending, ∀ e ∈ q.2, Unsp spilled e.temporary) →
      ∀ r, spillTraversal orig spilled maxAge pending visited blocks st = .ok r →
        r.1.size = orig.blocks.size ∧ ∀ j < orig.blocks.size, ∀ blk, r.1[j]? = some blk →
          ∀ ins ∈ blk.instructions, Clean spilled ins := by
  intro pending visited blocks st
  induction pending, visited, blocks, st using spillTraversal.induct orig with
  | case1 visited blocks st =>
      intro hsize _ hdone hcov _ r hr
      rw [spillTraversal] at hr; cases hr
      refine ⟨hsize, fun j hj blk hblk => hdone j ?_ blk hblk⟩
      rcases hcov j hj with h | ⟨q, hq, _⟩
      · exact h
      · cases hq
  | case2 visited blocks st index eqs pending hvis ih =>
      intro hsize hgrow hdone hcov hp r hr
      rw [spillTraversal, dite_eq_left hvis] at hr
      refine ih hsize hgrow hdone ?_ (fun q hq => hp q (by simp [hq])) r hr
      intro j hj
      rcases hcov j hj with h | ⟨q, hq, hqj⟩
      · exact .inl h
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact .inl (by simpa [← hqj] using hvis)
        · exact .inr ⟨q, hq, hqj⟩
  | case3 visited blocks st index eqs pending hvis hnone =>
      intro _ _ _ _ _ r hr
      rw [spillTraversal, dite_eq_right hvis] at hr
      split at hr
      · simp [throw, throwThe, MonadExceptOf.throw] at hr
      · next heq => rw [hnone] at heq; cases heq
  | case4 visited blocks st index eqs pending hvis block hblock ih =>
      intro hsize hgrow hdone hcov hp r hr
      rw [spillTraversal, dite_eq_right hvis] at hr
      split at hr
      · next heq => rw [hblock] at heq; cases heq
      · next block' heq =>
        rw [hblock] at heq; cases heq
        dsimp only at hr
        obtain ⟨⟨u, st1⟩, h1, h2⟩ := Colorability.except_bind_ok hr
        have hinv := forM_spillStep_clean spilled hsp maxAge _ block.instructions
          { st with equations := eqs, code := #[] }
          ⟨hgrow, by simp, fun e he => hp (index, eqs) (by simp) e he⟩ () st1 h1
        have hilt : index < blocks.size := by
          rw [hsize]; exact (Array.getElem?_eq_some_iff.mp hblock).1
        have hset : ∀ j, (blocks.set! index { block with instructions := st1.code.toList })[j]? =
            if j = index then some { block with instructions := st1.code.toList } else blocks[j]? := by
          intro j
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          by_cases hj : index = j
          · subst hj; simp [hilt]
          · simp [hj, Ne.symm hj]
        have key := ih st1
        simp only [dite_eq_ite] at key
        erw [filterMap_attach_val block.successors (fun succ => match orig.blocks[succ]? with
          | some next => if (next.predecessors.length == 1) = true then some (succ, st1.equations)
            else none
          | none => none)] at key
        refine key (by simp [hsize]) hinv.grow ?_ ?_ ?_ r h2
        · intro j hj blk hblk
          rw [hset] at hblk
          split at hblk
          · cases hblk; exact hinv.code
          · next hne =>
            exact hdone j (by simpa [Measures.contains_insert, Ne.symm hne] using hj) blk hblk
        · intro j hj
          by_cases hji : j = index
          · subst hji; exact .inl (by simp)
          · rcases hcov j hj with h | ⟨q, hq, hqj⟩
            · exact .inl (by simp [h])
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact absurd hqj.symm hji
              · exact .inr ⟨q, List.mem_append_right _ hq, hqj⟩
        · intro q hq e he
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨succ, _, hq⟩ := List.mem_filterMap.mp hq
            revert hq
            split
            · split
              · intro hq; cases hq; exact hinv.eqs e he
              · intro hq; cases hq
            · intro hq; cases hq
          · exact hp q (by simp [hq]) e he

/-- **Spill insertion is clean.** In the function `insertSpills` builds, no operand that needs a
machine register is spilled and no move has two spilled endpoints. -/
theorem insertSpills_clean (round : Nat) (f : XFunction) (reused : Nat)
    (h : insertSpills orig spilled round = .ok (f, reused)) :
    ∀ blk ∈ f.blocks.toList, ∀ ins ∈ blk.instructions, Clean spilled ins := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  obtain ⟨hsize, hclean⟩ := spillTraversal_clean orig spilled _ hsp _ {} orig.blocks
    { variables := orig.variables } rfl (Nat.le_refl _) (fun j hj => by simp at hj)
    (fun j hj => .inr ⟨(j, []), by simp [hj], rfl⟩)
    (by intro q hq e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; simp at he) _ h1
  intro blk hblk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hblk
  rw [Array.getElem?_toList] at hj
  have hlt : j < orig.blocks.size := by
    rw [← hsize]; exact (Array.getElem?_eq_some_iff.mp hj).1
  exact hclean j hlt blk hj

end Traversal

/-! ## Spill requests -/

theorem forIn_ok_inv_mem {α σ ε : Type} (P : σ → Prop) (g : α → σ → Except ε (ForInStep σ))
    (hdone : ∀ x s s', g x s ≠ .ok (.done s')) :
    ∀ (l : List α), (∀ x ∈ l, ∀ s s', P s → g x s = .ok (.yield s') → P s') →
      ∀ (s s' : σ), P s → forIn l s g = .ok s' → P s'
  | [], _, s, s', hP, h => by simp at h; cases h; exact hP
  | x :: rest, hstep, s, s', hP, h => by
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e => rw [hg] at h; cases h
      | ok step =>
          rw [hg] at h
          cases step with
          | done s'' => exact (hdone x s s'' hg).elim
          | yield s'' =>
              exact forIn_ok_inv_mem P g hdone rest (fun y hy => hstep y (by simp [hy]))
                s'' s' (hstep x (by simp) s s'' hP hg) h

/-- A property of index sets that survives each insertion `neededSpills` makes holds of its
result. -/
theorem neededSpills_inv (P : IndexSet → Prop) (function : XFunction) (coloring : Coloring)
    (needed : IndexSet) (h : neededSpills function coloring = .ok needed) (h0 : P {})
    (hreq : ∀ blk ∈ function.blocks.toList, ∀ ins ∈ blk.instructions, ∀ x ∈ requiresRegister ins,
      ∀ r, P r → P (r.insert x))
    (hmove : ∀ blk ∈ function.blocks.toList, ∀ s d, XInstruction.move s d ∈ blk.instructions →
      ∀ r, P r → P ((r.insert s).insert d)) : P needed := by
  unfold neededSpills at h
  obtain ⟨s, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure] at h2
  cases h2
  rw [← Array.forIn_toList] at h1
  refine forIn_ok_inv_mem P _ ?_ _ ?_ _ _ h0 h1
  · intro block result result' hstep
    obtain ⟨r1, _, h4⟩ := Colorability.except_bind_ok hstep
    simp [pure, Except.pure] at h4
  intro block hblock result result' hres hstep
  obtain ⟨r1, h3, h4⟩ := Colorability.except_bind_ok hstep
  simp only [pure, Except.pure] at h4
  cases h4
  refine forIn_ok_inv_mem P _ ?_ _ ?_ _ _ hres h3
  · intro instruction result result' hstep
    obtain ⟨r2, _, h6⟩ := Colorability.except_bind_ok hstep
    revert h6
    cases instruction
    all_goals
      intro h6
      first
      | (obtain ⟨_, _, h8⟩ := Colorability.except_bind_ok h6
         first
         | (obtain ⟨_, _, h9⟩ := Colorability.except_bind_ok h8
            first
            | (revert h9; split <;> (try split) <;> simp [pure, Except.pure])
            | simp [pure, Except.pure] at h9)
         | simp [pure, Except.pure] at h8)
      | simp [pure, Except.pure] at h6
  intro instruction hins result result' hres hstep
  obtain ⟨r2, h5, h6⟩ := Colorability.except_bind_ok hstep
  have hr2 : P r2 := by
    refine forIn_ok_inv_mem P _ ?_ _ ?_ _ _ hres h5
    · intro index result result' hstep
      obtain ⟨l, _, h8⟩ := Colorability.except_bind_ok hstep
      revert h8
      split <;> simp [pure, Except.pure]
    · intro index hindex result result' hres hstep
      obtain ⟨l, _, h8⟩ := Colorability.except_bind_ok hstep
      revert h8
      split
      · intro h8
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h8
        subst h8
        exact hreq block hblock instruction hins index hindex result hres
      · intro h8
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h8
        subst h8
        exact hres
  revert h6
  cases instruction
  case move source destination =>
    intro h6
    obtain ⟨l1, _, h8⟩ := Colorability.except_bind_ok h6
    obtain ⟨l2, _, h10⟩ := Colorability.except_bind_ok h8
    revert h10
    split
    · split
      · intro h10
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h10
        subst h10
        exact hmove block hblock source destination hins r2 hr2
      · intro h10
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h10
        subst h10; exact hr2
    · intro h10
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h10
      subst h10; exact hr2
  all_goals
    intro h6
    first
    | (obtain ⟨_, _, h8⟩ := Colorability.except_bind_ok h6
       first
       | (obtain ⟨_, _, h9⟩ := Colorability.except_bind_ok h8
          simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h9
          subst h9; exact hr2)
       | (simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h8
          subst h8; exact hr2))
    | (simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h6
       subst h6; exact hr2)

/-- **Progress.** If every instruction is clean, a nonempty request set contains a variable that
is not spilled yet. -/
theorem neededSpills_progress (spilled : IndexSet) (function : XFunction) (coloring : Coloring)
    (needed : IndexSet) (h : neededSpills function coloring = .ok needed)
    (hclean : ∀ blk ∈ function.blocks.toList, ∀ ins ∈ blk.instructions, Clean spilled ins)
    (hne : needed.isEmpty = false) : ∃ v ∈ needed, spilled.contains v = false := by
  let P : IndexSet → Prop := fun r =>
    ∀ v ∈ r, spilled.contains v = true → ∃ w ∈ r, spilled.contains w = false
  have hP : P needed := by
    refine neededSpills_inv P function coloring needed h (by intro v hv; simp at hv) ?_ ?_
    · intro blk hblk ins hins x hx r _ v _ _
      exact ⟨x, Std.TreeSet.mem_insert_self, (hclean blk hblk ins hins).1 x hx⟩
    · intro blk hblk s d hins r _ v _ _
      rcases (hclean blk hblk _ hins).2 s d rfl with hs | hd
      · exact ⟨s, Std.TreeSet.mem_insert.mpr (.inr Std.TreeSet.mem_insert_self), hs⟩
      · exact ⟨d, Std.TreeSet.mem_insert_self, hd⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∈ needed := by
    cases hl : needed.toList with
    | nil => rw [← Std.TreeSet.isEmpty_toList, hl] at hne; cases hne
    | cons v _ => exact ⟨v, Std.TreeSet.mem_toList.mp (by rw [hl]; simp)⟩
  cases hc : spilled.contains v
  · exact ⟨v, hv, hc⟩
  · exact hP v hv hc

/-! ## Sizes of index sets -/

theorem nodup_toList (A : IndexSet) : A.toList.Nodup :=
  Std.TreeSet.distinct_toList.imp fun h e => h (by subst e; exact Nat.compare_eq_eq.mpr rfl)

theorem size_le_of_subset {A B : IndexSet} (h : ∀ x, x ∈ A → x ∈ B) : A.size ≤ B.size := by
  rw [← Std.TreeSet.length_toList, ← Std.TreeSet.length_toList]
  exact (nodup_toList A).length_le_of_subset fun x hx =>
    Std.TreeSet.mem_toList.mpr (h x (Std.TreeSet.mem_toList.mp hx))

theorem size_le_of_lt {A : IndexSet} {n : Nat} (h : ∀ x, x ∈ A → x < n) : A.size ≤ n := by
  rw [← Std.TreeSet.length_toList]
  have := (nodup_toList A).length_le_of_subset (l₂ := List.range n) fun x hx =>
    List.mem_range.mpr (h x (Std.TreeSet.mem_toList.mp hx))
  simpa using this

theorem size_lt_union {A B : IndexSet} {v : Nat} (hv : v ∈ B) (hA : A.contains v = false) :
    A.size < (setUnion A B).size := by
  have h1 : (A.insert v).size = A.size + 1 := by rw [Std.TreeSet.size_insert, hA]; rfl
  have h2 : (A.insert v).size ≤ (setUnion A B).size := by
    apply size_le_of_subset
    intro x hx
    unfold setUnion
    rcases Std.TreeSet.mem_insert.mp hx with hx | hx
    · have : v = x := Nat.compare_eq_eq.mp hx
      subst this; exact Std.TreeSet.mem_union_of_right hv
    · exact Std.TreeSet.mem_union_of_left hx
  omega

/-! ## The loop -/

/-- The loop invariant of `allocationRounds`: `spilled` holds original variables only, and is
empty in round 0 (which colors `original` itself). -/
def RoundInv (original : XFunction) (round : Nat) (spilled : IndexSet) : Prop :=
  (∀ x, spilled.contains x = true → x < original.variables.size) ∧
    (round = 0 → ∀ x, spilled.contains x = false)

/-- `allocate` starts the loop in a state satisfying the invariant. -/
theorem roundInv_start (original : XFunction) : RoundInv original 0 {} :=
  ⟨fun x h => by simp at h, fun _ x => by simp⟩

/-- **§4.6.** Over a spill-ready original function, a round that requests spills passes the
progress test: some request is not spilled yet, every request is an original variable, the
invariant holds for the next round, and the loop continues with the enlarged set. So
`noProgressError` (and "spill temporary could not be allocated") is unreachable, and the loop
runs at most `original.variables.size + 1` rounds. -/
theorem allocationRounds_retry (cfg : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (dead round : Nat) (spilled : IndexSet) (function : XFunction)
    (reused : Nat) (liveness : Liveness) (coloring : Coloring) (needed : IndexSet)
    (hready : SpillReady original) (hinv : RoundInv original round spilled)
    (h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat)))
    (h2 : analyzeLiveness function = .ok liveness)
    (h3 : findColoring cfg context function liveness = .ok coloring)
    (h4 : neededSpills function coloring = .ok needed) (hne : needed.isEmpty = false) :
    (∃ v ∈ needed, spilled.contains v = false) ∧
      (∀ v ∈ needed, v < original.variables.size) ∧
      RoundInv original (round + 1) (setUnion spilled needed) ∧
      allocationRounds cfg context original dead round spilled =
        allocationRounds cfg context original dead (round + 1) (setUnion spilled needed) := by
  obtain ⟨hsp, hzero⟩ := hinv
  obtain ⟨hfresh, _⟩ := round_registers cfg context original spilled round function reused
    liveness coloring hready h1 h3
  have hany := neededSpills_no_fresh function coloring needed _ h4 hfresh
  have hlt : ∀ v ∈ needed, v < original.variables.size := by
    intro v hv
    have := List.any_eq_false.mp hany v (Std.TreeSet.mem_toList.mpr hv)
    simpa using this
  have hclean : ∀ blk ∈ function.blocks.toList, ∀ ins ∈ blk.instructions, Clean spilled ins := by
    by_cases hr : (round == 0) = true
    · simp only [hr, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      have hempty := hzero (by simpa using hr)
      exact fun _ _ _ _ => ⟨fun x _ => hempty x, fun s _ _ => .inl (hempty s)⟩
    · simp only [hr, Bool.false_eq_true, ite_false] at h1
      exact insertSpills_clean original spilled hsp round function reused h1
  obtain ⟨v, hv, hvs⟩ := neededSpills_progress spilled function coloring needed h4 hclean hne
  have hunion : ∀ x, (setUnion spilled needed).contains x = true → x < original.variables.size := by
    intro x hx
    change (spilled ∪ needed).contains x = true at hx
    rw [Std.TreeSet.contains_union, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact hsp x hx
    · exact hlt x (Std.TreeSet.mem_iff_contains.mpr hx)
  refine ⟨⟨v, hv, hvs⟩, hlt, ⟨hunion, fun h => absurd h (Nat.succ_ne_zero _)⟩, ?_⟩
  rw [(round_spills cfg context original dead round spilled function reused liveness coloring
    hready h1 h2 h3).2 needed h4 hne]
  rw [ite_eq_left ⟨size_lt_union hv hvs,
    size_le_of_lt fun x hx => hunion x (Std.TreeSet.mem_iff_contains.mp hx)⟩]

end CompCert4Lean.Allocator.Complete.SpillLoop
