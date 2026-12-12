import CompCert4Lean.Allocator.SpillExpansion

set_option autoImplicit false

/-!
# Fresh variables a segment defines

`spillInstruction_wb`: the fresh variables that one original instruction's expansion defines
were created by that expansion. Its fresh equation temporaries exist: they are below the
variable count. Together with the visit order (`SpillOrder`), this places every fresh
variable's definitions in the one window that created it.
-/

namespace CompCert4Lean.Allocator.SpillDefs

open CompCert4Lean.Allocator SpillExpansion BudgetAnnotation
open Common.AST

section
variable (V0 W : Nat) (C : List XInstruction)

/-- The window invariant: code after `C`; at least `W` variables; fresh equation temporaries
exist; fresh variables the emitted code defines, and those in `P`, were created since `W`. -/
structure WB (P : List Nat) (s : SpillState) : Prop where
  code : C <+: s.code.toList
  size : W ≤ s.variables.size
  eqs : ∀ e ∈ s.equations, V0 ≤ e.temporary → e.temporary < s.variables.size
  defs : ∀ x ∈ defsL (segOf C s), V0 ≤ x → W ≤ x ∧ x < s.variables.size
  pend : ∀ x ∈ P, V0 ≤ x → W ≤ x ∧ x < s.variables.size

variable {V0 W C}

theorem WB.mono {P P' : List Nat} {s : SpillState} (h : WB V0 W C P s) (hP : ∀ x ∈ P', x ∈ P) :
    WB V0 W C P' s :=
  ⟨h.code, h.size, h.eqs, h.defs, fun x hx => h.pend x (hP x hx)⟩

theorem WB.emit {P : List Nat} {s : SpillState} (h : WB V0 W C P s) (ins : XInstruction)
    (hd : ∀ x ∈ xtlDefs ins, V0 ≤ x → x ∈ P ∨ x < V0) :
    WB V0 W C P { s with code := s.code.push ins } := by
  refine ⟨?_, h.size, h.eqs, fun x hx hV => ?_, h.pend⟩
  · obtain ⟨t, ht⟩ := h.code; exact ⟨t ++ [ins], by simp [← ht]⟩
  · rw [segOf_push h.code] at hx
    simp only [defsL, List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hx
    rcases hx with hx | hx
    · exact h.defs x hx hV
    · rcases hd x hx hV with hp | hp
      · exact h.pend x hp hV
      · omega

theorem WB.kill {P : List Nat} {s : SpillState} (h : WB V0 W C P s) (v : Nat) :
    WB V0 W C P { s with equations := killEquation v s.equations } :=
  ⟨h.code, h.size, fun e he => h.eqs e (List.mem_filter.1 he).1, h.defs, h.pend⟩

theorem WB.clear {P : List Nat} {s : SpillState} (h : WB V0 W C P s) :
    WB V0 W C P { s with equations := [] } :=
  ⟨h.code, h.size, by simp, h.defs, h.pend⟩

theorem WB.trim {P : List Nat} {s : SpillState} (h : WB V0 W C P s) (n m : Nat) :
    WB V0 W C P { s with equations := trimEquations n m s.equations } := by
  refine ⟨h.code, h.size, fun e he hV => ?_, h.defs, h.pend⟩
  obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist n m _ e he
  rw [ht] at hV ⊢; exact h.eqs o ho hV

theorem WB.remember {P : List Nat} {s : SpillState} (h : WB V0 W C P s) (v t : Nat)
    (ht : V0 ≤ t → t < s.variables.size) :
    WB V0 W C P { s with equations := { value := v, temporary := t } :: s.equations } := by
  refine ⟨h.code, h.size, fun e he => ?_, h.defs, h.pend⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact ht
  · exact h.eqs e he

theorem WB.reused {P : List Nat} {s : SpillState} (h : WB V0 W C P s) :
    WB V0 W C P { s with reloadsReused := s.reloadsReused + 1 } :=
  ⟨h.code, h.size, h.eqs, h.defs, h.pend⟩

theorem WB.temp_lt {P : List Nat} {s : SpillState} (h : WB V0 W C P s) {x : Nat} (hx : x ∈ P)
    (hV : V0 ≤ x) : x < s.variables.size := (h.pend x hx hV).2

/-! ### Hoare steps -/

theorem emit_wb (P : List Nat) (ins : XInstruction)
    (hd : ∀ x ∈ xtlDefs ins, V0 ≤ x → x ∈ P ∨ x < V0) :
    Provenance.Hoare (WB V0 W C P) (emitSpill ins) (fun _ => WB V0 W C P) :=
  Provenance.Hoare.modify _ fun _ h => h.emit ins hd

theorem kill_wb (P : List Nat) (v : Nat) :
    Provenance.Hoare (WB V0 W C P) (killValue v) (fun _ => WB V0 W C P) :=
  Provenance.Hoare.modify _ fun _ h => h.kill v

theorem forM_kill_wb (P : List Nat) :
    ∀ vs : List Nat, Provenance.Hoare (WB V0 W C P) (vs.forM killValue) (fun _ => WB V0 W C P)
  | [] => Provenance.Hoare.pure _ fun _ h => h
  | v :: rest => by
      simp only [List.forM]
      exact Provenance.Hoare.bind (kill_wb P v) fun _ => forM_kill_wb P rest

theorem forM_emit_wb (P : List Nat) :
    ∀ code : List XInstruction, (∀ ins ∈ code, ∀ x ∈ xtlDefs ins, V0 ≤ x → x ∈ P ∨ x < V0) →
      Provenance.Hoare (WB V0 W C P) (code.forM emitSpill) (fun _ => WB V0 W C P)
  | [], _ => Provenance.Hoare.pure _ fun _ h => h
  | ins :: rest, hc => by
      simp only [List.forM]
      exact Provenance.Hoare.bind (emit_wb P ins (hc ins (by simp))) fun _ =>
        forM_emit_wb P rest fun i hi => hc i (by simp [hi])

theorem clear_wb (P : List Nat) :
    Provenance.Hoare (WB V0 W C P) (modify fun state => { state with equations := [] } : SpillM Unit)
      (fun _ => WB V0 W C P) :=
  Provenance.Hoare.modify _ fun _ h => h.clear

theorem spillTemporary_wb (P : List Nat) (v : Nat) :
    Provenance.Hoare (WB V0 W C P) (spillTemporary v) (fun t => WB V0 W C (t :: P)) := by
  intro s h t s' hr
  obtain ⟨info, _, rfl, rfl⟩ := Provenance.spillTemporary_run v s t s' hr
  have hs := h.size
  refine ⟨h.code, by simp; omega, fun e he hV => by have := h.eqs e he hV; simp; omega,
    fun x hx hV => by have := h.defs x hx hV; simp; omega, fun x hx hV => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · simp; omega
  · have := h.pend x hx hV; simp; omega

theorem reloadValue_wb (spilled : IndexSet) (P : List Nat) (v : Nat) :
    Provenance.Hoare (WB V0 W C P) (reloadValue spilled v) (fun _ => WB V0 W C P) := by
  unfold reloadValue
  split
  · exact Provenance.Hoare.pure _ fun _ h => h
  · refine Provenance.Hoare.bind (Q := fun st s => WB V0 W C P s ∧ st = s)
      (Provenance.Hoare.get fun s h => ⟨h, rfl⟩) fun st => ?_
    split
    · exact Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s ⟨h, _⟩ => h.reused)
        (Provenance.Hoare.pure _ fun _ h => h)
    · refine Provenance.Hoare.bind (Provenance.Hoare.mono (spillTemporary_wb P v)
        (fun s h => h.1) (fun _ _ h => h)) fun t => ?_
      refine Provenance.Hoare.seq (emit_wb (t :: P) _ fun x hx _ => .inl (by
        simp [xtlDefs] at hx; simp [hx])) ?_
      refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
        h.remember v t fun hV => h.temp_lt (List.mem_cons_self ..) hV) ?_
      exact Provenance.Hoare.pure _ fun _ h => h.mono fun x hx => List.mem_cons_of_mem _ hx

theorem reloads_wb (spilled : IndexSet) (P : List Nat) :
    ∀ vs : List Nat, Provenance.Hoare (WB V0 W C P) (vs.mapM (reloadValue spilled))
      (fun _ => WB V0 W C P)
  | [] => Provenance.Hoare.pure _ fun _ h => h
  | v :: rest => by
      rw [List.mapM_cons]
      refine Provenance.Hoare.bind (reloadValue_wb spilled P v) fun _ => ?_
      exact Provenance.Hoare.bind (reloads_wb spilled P rest) fun _ =>
        Provenance.Hoare.pure _ fun _ h => h

theorem reloadBuiltin_wb (spilled : IndexSet) (P : List Nat) :
    ∀ a : builtin_arg Nat, Provenance.Hoare (WB V0 W C P) (reloadBuiltin spilled a)
      (fun _ => WB V0 W C P)
  | .BA v => by
      unfold reloadBuiltin
      exact Provenance.Hoare.bind (reloadValue_wb spilled P v) fun _ =>
        Provenance.Hoare.pure _ fun _ h => h
  | .BA_splitlong a b | .BA_addptr a b => by
      unfold reloadBuiltin
      refine Provenance.Hoare.bind (reloadBuiltin_wb spilled P a) fun _ => ?_
      exact Provenance.Hoare.bind (reloadBuiltin_wb spilled P b) fun _ =>
        Provenance.Hoare.pure _ fun _ h => h
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin
      exact Provenance.Hoare.pure _ fun _ h => h

theorem reloadBuiltins_wb (spilled : IndexSet) (P : List Nat) :
    ∀ as : List (builtin_arg Nat), Provenance.Hoare (WB V0 W C P) (as.mapM (reloadBuiltin spilled))
      (fun _ => WB V0 W C P)
  | [] => Provenance.Hoare.pure _ fun _ h => h
  | a :: rest => by
      rw [List.mapM_cons]
      refine Provenance.Hoare.bind (reloadBuiltin_wb spilled P a) fun _ => ?_
      exact Provenance.Hoare.bind (reloadBuiltins_wb spilled P rest) fun _ =>
        Provenance.Hoare.pure _ fun _ h => h

/-- The save code defines only original variables. -/
def AfterOK (V0 : Nat) (after : List XInstruction) : Prop :=
  ∀ ins ∈ after, ∀ x ∈ xtlDefs ins, x < V0

theorem saveValue_wb (spilled : IndexSet) (P : List Nat) (v : Nat) (hv : v < V0) :
    Provenance.Hoare (WB V0 W C P) (saveValue spilled v)
      (fun r s => WB V0 W C (r.1 :: P) s ∧ AfterOK V0 r.2) := by
  unfold saveValue
  refine Provenance.Hoare.bind (kill_wb P v) fun _ => ?_
  split
  · exact Provenance.Hoare.pure _ fun s h => ⟨⟨h.code, h.size, h.eqs, h.defs, fun x hx hV => by
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h.pend x hx hV⟩, by simp [AfterOK]⟩
  · refine Provenance.Hoare.bind (spillTemporary_wb P v) fun t => ?_
    refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
      h.remember v t fun hV => h.temp_lt (List.mem_cons_self ..) hV) ?_
    exact Provenance.Hoare.pure _ fun s h => ⟨h, by simp [AfterOK, xtlDefs, hv]⟩

theorem saveBuiltin_wb (spilled : IndexSet) :
    ∀ (res : builtin_res Nat) (P : List Nat), (∀ x ∈ params_of_builtin_res res, x < V0) →
      Provenance.Hoare (WB V0 W C P) (saveBuiltin spilled res)
        (fun r s => WB V0 W C (params_of_builtin_res r.1 ++ P) s ∧ AfterOK V0 r.2)
  | .BR v, P, hv => by
      unfold saveBuiltin
      refine Provenance.Hoare.bind (saveValue_wb spilled P v
        (hv v (by simp [params_of_builtin_res]))) fun r => ?_
      exact Provenance.Hoare.pure _ fun s ⟨h, ha⟩ => ⟨by simpa [params_of_builtin_res] using h, ha⟩
  | .BR_none, P, _ => by
      unfold saveBuiltin
      exact Provenance.Hoare.pure _ fun s h => ⟨by simpa [params_of_builtin_res] using h,
        by simp [AfterOK]⟩
  | .BR_splitlong hi lo, P, hv => by
      unfold saveBuiltin
      refine Provenance.Hoare.bind (saveBuiltin_wb spilled hi P
        (fun x hx => hv x (by simp [params_of_builtin_res, hx]))) fun r1 => ?_
      obtain ⟨h1, c1⟩ := r1
      refine Provenance.Hoare.bind (Q := fun r2 s =>
          WB V0 W C (params_of_builtin_res r2.1 ++ (params_of_builtin_res h1 ++ P)) s ∧
            AfterOK V0 r2.2 ∧ AfterOK V0 c1)
        (fun s ⟨h, hb⟩ r2 s' hr =>
          let ⟨a, b⟩ := saveBuiltin_wb spilled lo _ (fun x hx => hv x
            (by simp [params_of_builtin_res, hx])) s h r2 s' hr; ⟨a, b, hb⟩) fun r2 => ?_
      obtain ⟨l1, c2⟩ := r2
      refine Provenance.Hoare.pure _ fun s ⟨h, hb2, hb1⟩ => ⟨h.mono fun x hx => by
        simp only [params_of_builtin_res, List.mem_append] at hx ⊢; grind, ?_⟩
      intro ins hins
      rcases List.mem_append.1 hins with hi' | hi'
      · exact hb1 ins hi'
      · exact hb2 ins hi'

theorem reloadValue_lt (spilled : IndexSet) (P : List Nat) (v : Nat) (hv : v < V0) :
    Provenance.Hoare (WB V0 W C P) (reloadValue spilled v)
      (fun r s => WB V0 W C P s ∧ (V0 ≤ r → r < s.variables.size)) := by
  unfold reloadValue
  split
  · exact Provenance.Hoare.pure _ fun _ h => ⟨h, fun hV => by omega⟩
  · refine Provenance.Hoare.bind (Q := fun st s => WB V0 W C P s ∧ st = s)
      (Provenance.Hoare.get fun s h => ⟨h, rfl⟩) fun st => ?_
    split
    · next eq heq =>
      refine Provenance.Hoare.seq (Q := fun s => WB V0 W C P s ∧
          (V0 ≤ eq.temporary → eq.temporary < s.variables.size))
        (Provenance.Hoare.modify _ fun s ⟨h, hst⟩ => by
          subst hst
          exact ⟨h.reused, h.eqs eq (List.mem_of_find?_eq_some heq)⟩)
        (Provenance.Hoare.pure _ fun _ h => h)
    · refine Provenance.Hoare.bind (Provenance.Hoare.mono (spillTemporary_wb P v)
        (fun s h => h.1) (fun _ _ h => h)) fun t => ?_
      refine Provenance.Hoare.seq (emit_wb (t :: P) _ fun x hx _ => .inl (by
        simp [xtlDefs] at hx; simp [hx])) ?_
      refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
        h.remember v t fun hV => h.temp_lt (List.mem_cons_self ..) hV) ?_
      exact Provenance.Hoare.pure _ fun _ h => ⟨h.mono fun x hx => List.mem_cons_of_mem _ hx,
        fun hV => h.temp_lt (List.mem_cons_self ..) hV⟩

theorem WB.init (s : SpillState) (hc : C = s.code.toList) (hw : W ≤ s.variables.size)
    (he : ∀ e ∈ s.equations, V0 ≤ e.temporary → e.temporary < s.variables.size) :
    WB V0 W C [] s := by
  have hseg : segOf C s = [] := by simp [segOf, hc]
  exact ⟨⟨[], by simp [hc]⟩, hw, he, by rw [hseg]; simp [defsL], by simp⟩

theorem save_tail0 (P : List Nat) (ins : XInstruction) (after : List XInstruction)
    (hdef : ∀ x ∈ xtlDefs ins, V0 ≤ x → x ∈ P ∨ x < V0) :
    Provenance.Hoare (fun s => WB V0 W C P s ∧ AfterOK V0 after)
      (do emitSpill ins; after.forM emitSpill) (fun _ => WB V0 W C []) := by
  intro s ⟨h, ha⟩
  exact Provenance.Hoare.seq (emit_wb P ins hdef) (Provenance.Hoare.mono (forM_emit_wb P after
    (fun i hi x hx _ => .inr (ha i hi x hx))) (fun _ h => h) (fun _ _ h => h.mono (by simp))) s h

theorem save_tail (P : List Nat) (ins : XInstruction) (after : List XInstruction)
    (hdef : ∀ x ∈ xtlDefs ins, V0 ≤ x → x ∈ P ∨ x < V0) {k : SpillM Unit}
    (hk : Provenance.Hoare (WB V0 W C []) k (fun _ => WB V0 W C [])) :
    Provenance.Hoare (fun s => WB V0 W C P s ∧ AfterOK V0 after)
      (do emitSpill ins; after.forM emitSpill; k) (fun _ => WB V0 W C []) := by
  intro s ⟨h, ha⟩
  exact Provenance.Hoare.seq (emit_wb P ins hdef) (Provenance.Hoare.seq
    (Provenance.Hoare.mono (forM_emit_wb P after (fun i hi x hx _ => .inr (ha i hi x hx)))
      (fun _ h => h) (fun _ _ h => h.mono (by simp))) hk) s h

/-- **The definitions of one expansion.** Every fresh variable that `J`'s expansion defines was
created by it, and fresh equation temporaries stay below the variable count. -/
theorem spillInstruction_wb (spilled : IndexSet) (maxAge : Nat) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) (s0 : SpillState) (hC : C = s0.code.toList)
    (hW : W = s0.variables.size)
    (hE : ∀ e ∈ s0.equations, V0 ≤ e.temporary → e.temporary < s0.variables.size) :
    Provenance.Hoare (· = s0) (spillInstruction spilled maxAge J) (fun _ => WB V0 W C []) := by
  have st0 : WB V0 W C [] s0 := WB.init s0 hC (by omega) hE
  have hv : ∀ {x}, x ∈ instrVars J → x < V0 := fun h => hJ _ h
  unfold spillInstruction
  refine Provenance.Hoare.bind
    (Q := fun _ s => WB V0 W C [] s)
    (Provenance.Hoare.modify _ fun s h => by subst h; exact st0.trim 3 maxAge) fun _ => ?_
  cases J with
  | move src dst =>
      dsimp only
      have hd : dst < V0 := hv (by simp [instrVars])
      split
      · refine Provenance.Hoare.bind (reloadValue_lt spilled [] src (hv (by simp [instrVars])))
          fun t => ?_
        refine Provenance.Hoare.seq (Q := fun s => WB V0 W C [] s ∧ (V0 ≤ t → t < s.variables.size))
          (Provenance.Hoare.modify _ fun s ⟨h, ht⟩ =>
            ⟨h.emit _ fun x hx _ => .inr (by simp [xtlDefs] at hx; subst hx; omega), ht⟩) ?_
        refine Provenance.Hoare.seq (Q := fun s => WB V0 W C [] s ∧ (V0 ≤ t → t < s.variables.size))
          (Provenance.Hoare.modify _ fun s ⟨h, ht⟩ => ⟨h.kill dst, ht⟩) ?_
        exact Provenance.Hoare.modify _ fun s ⟨h, ht⟩ => h.remember dst t ht
      · exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (by
          simp [xtlDefs] at hx; omega)) (kill_wb [] dst)
  | reload _ _ => exact Provenance.Hoare.throw _
  | spill _ _ => exact Provenance.Hoare.throw _
  | parmove srcs dsts it ft =>
      dsimp only
      exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (hv (by
        simp [xtlDefs] at hx; simp [instrVars, hx]))) (forM_kill_wb [] dsts)
  | ret args =>
      dsimp only
      exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx) (clear_wb [])
  | branch node =>
      dsimp only
      exact emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx
  | cond c args t f =>
      dsimp only
      exact Provenance.Hoare.bind (reloads_wb spilled [] args) fun _ =>
        emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx
  | jumptable a ts =>
      dsimp only
      exact Provenance.Hoare.bind (reloadValue_wb spilled [] a) fun _ =>
        emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx
  | store ch ad args src =>
      dsimp only
      refine Provenance.Hoare.bind (reloads_wb spilled [] args) fun _ => ?_
      exact Provenance.Hoare.bind (reloadValue_wb spilled [] src) fun _ =>
        emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx
  | load ch ad args d =>
      dsimp only
      refine Provenance.Hoare.bind (reloads_wb spilled [] args) fun rs => ?_
      refine Provenance.Hoare.bind (saveValue_wb spilled [] d (hv (by simp [instrVars]))) fun r => ?_
      obtain ⟨r, after⟩ := r
      exact save_tail0 [r] _ after fun x hx _ => .inl (by simpa [xtlDefs] using hx)
  | op operation args result =>
      dsimp only
      have hres : result < V0 := hv (by simp [instrVars])
      split
      · next first rest htwo =>
        have hfirst : first < V0 := hv (by simp [instrVars])
        split
        · refine Provenance.Hoare.bind (reloads_wb spilled [] rest) fun rs => ?_
          exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (by
            simp [xtlDefs] at hx; omega)) (kill_wb [] result)
        · refine Provenance.Hoare.bind (spillTemporary_wb [] result) fun t => ?_
          refine Provenance.Hoare.bind (reloads_wb spilled [t] rest) fun rs => ?_
          refine Provenance.Hoare.seq (emit_wb [t] _ fun x hx _ => .inl (by
            simp [xtlDefs] at hx; simp [hx])) ?_
          refine Provenance.Hoare.seq (emit_wb [t] _ fun x hx _ => .inl (by
            simp [xtlDefs] at hx; simp [hx])) ?_
          refine Provenance.Hoare.seq (emit_wb [t] _ fun x hx _ => .inr (by
            simp [xtlDefs] at hx; omega)) ?_
          refine Provenance.Hoare.seq (kill_wb [t] result) ?_
          exact Provenance.Hoare.modify _ fun s h =>
            (h.remember result t fun hV => h.temp_lt (List.mem_cons_self ..) hV).mono (by simp)
        · refine Provenance.Hoare.seq (kill_wb [] result) ?_
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
            h.remember first result fun hV => by omega) ?_
          refine Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (by
            simp [xtlDefs] at hx; omega)) ?_
          refine Provenance.Hoare.bind (reloads_wb spilled [] rest) fun rs => ?_
          exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (by
            simp [xtlDefs] at hx; omega)) (kill_wb [] result)
        · refine Provenance.Hoare.bind (spillTemporary_wb [] result) fun t => ?_
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
            h.remember first t fun hV => h.temp_lt (List.mem_cons_self ..) hV) ?_
          refine Provenance.Hoare.seq (emit_wb [t] _ fun x hx _ => .inl (by
            simp [xtlDefs] at hx; simp [hx])) ?_
          refine Provenance.Hoare.bind (reloads_wb spilled [t] rest) fun rs => ?_
          refine Provenance.Hoare.seq (emit_wb [t] _ fun x hx _ => .inl (by
            simp [xtlDefs] at hx; simp [hx])) ?_
          refine Provenance.Hoare.seq (emit_wb [t] _ fun x hx _ => .inr (by
            simp [xtlDefs] at hx; omega)) ?_
          refine Provenance.Hoare.seq (kill_wb [t] result) ?_
          refine Provenance.Hoare.seq (kill_wb [t] t) ?_
          exact Provenance.Hoare.modify _ fun s h =>
            (h.remember result t fun hV => h.temp_lt (List.mem_cons_self ..) hV).mono (by simp)
      · refine Provenance.Hoare.bind (reloads_wb spilled [] _) fun rs => ?_
        refine Provenance.Hoare.bind (saveValue_wb spilled [] result hres) fun r => ?_
        obtain ⟨r, after⟩ := r
        exact save_tail0 [r] _ after fun x hx _ => .inl (by simpa [xtlDefs] using hx)
  | call sg tgt args res =>
      dsimp only
      have hr : ∀ x ∈ res, x < V0 := fun x hx => hv (by simp [instrVars, hx])
      refine Provenance.Hoare.seq (clear_wb []) ?_
      cases tgt with
      | inl v =>
          dsimp only
          refine Provenance.Hoare.bind (Q := fun _ => WB V0 W C [])
            (Provenance.Hoare.map (Q := fun _ => WB V0 W C []) _ (reloadValue_wb spilled [] v))
            fun _ => ?_
          exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (hr x (by
            simpa [xtlDefs] using hx))) (clear_wb [])
      | inr sym =>
          dsimp only
          simp only [pure_bind]
          exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => .inr (hr x (by
            simpa [xtlDefs] using hx))) (clear_wb [])
  | tailcall sg tgt args =>
      dsimp only
      refine Provenance.Hoare.seq (clear_wb []) ?_
      cases tgt with
      | inl v =>
          dsimp only
          refine Provenance.Hoare.bind (Q := fun _ => WB V0 W C [])
            (Provenance.Hoare.map (Q := fun _ => WB V0 W C []) _ (reloadValue_wb spilled [] v))
            fun _ => ?_
          exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx)
            (clear_wb [])
      | inr sym =>
          dsimp only
          simp only [pure_bind]
          exact Provenance.Hoare.seq (emit_wb [] _ fun x hx _ => by simp [xtlDefs] at hx)
            (clear_wb [])
  | builtin ef args res =>
      have hres : ∀ x ∈ params_of_builtin_res res, x < V0 := fun x hx =>
        hv (by simp [instrVars, hx])
      cases ef
      all_goals dsimp only
      case EF_annot | EF_debug =>
          refine Provenance.Hoare.bind (saveBuiltin_wb spilled res [] hres) fun r => ?_
          obtain ⟨r1, after⟩ := r
          exact save_tail0 _ _ after fun x hx _ => .inl (by simpa [xtlDefs] using hx)
      case EF_inline_asm =>
          refine Provenance.Hoare.seq (clear_wb []) ?_
          refine Provenance.Hoare.bind (reloadBuiltins_wb spilled [] args) fun as' => ?_
          refine Provenance.Hoare.bind (saveBuiltin_wb spilled res [] hres) fun r => ?_
          obtain ⟨r1, after⟩ := r
          exact save_tail _ _ after (fun x hx _ => .inl (by simpa [xtlDefs] using hx)) (clear_wb [])
      all_goals
          refine Provenance.Hoare.bind (reloadBuiltins_wb spilled [] args) fun as' => ?_
          refine Provenance.Hoare.bind (saveBuiltin_wb spilled res [] hres) fun r => ?_
          obtain ⟨r1, after⟩ := r
          exact save_tail _ _ after (fun x hx _ => .inl (by simpa [xtlDefs] using hx))
            (Provenance.Hoare.pure _ fun _ h => h)

end

end CompCert4Lean.Allocator.SpillDefs
