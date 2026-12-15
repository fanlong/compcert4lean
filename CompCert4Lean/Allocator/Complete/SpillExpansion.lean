import CompCert4Lean.Allocator.Complete.SpillLiveness
import CompCert4Lean.Allocator.Complete.LiveLeast
import CompCert4Lean.Allocator.Complete.DegenerateProof
import CompCert4Lean.Allocator.Complete.SpillProvenance
import CompCert4Lean.Allocator.Complete.SpillWindows
import CompCert4Lean.Allocator.Complete.LivenessRounds

set_option autoImplicit false

/-!
# Expansions of a spill round and the equation temporaries live at their cut points (D3)

A spill round `F = insertSpills O spilled round` rewrites each instruction `J` of a block of `O`
into its **expansion** `seg`, the code `spillInstruction spilled maxAge J` emits. A rewritten
block is `Fpre ++ seg ++ Fpost`, where `Fpre` and `Fpost` are the codes of the instructions
before and after `J` (`Expansion`, `insertSpills_expansion`).

**D3.** A *fresh* variable (index at least `O.variables.size`: a spill temporary of this
round) that is live at the cut before `J` is the temporary of a *visible* equation of `J`
(`vis`): an equation of the incoming list after `trimEquations 3`, or none when `J` begins by
clearing the equations (calls, tailcalls, inline assembly). So at most 3 fresh variables are live
at any cut. The run lemma `spillInstruction_ft` tracks, along `J`'s run, that every fresh
variable `seg` reads, and every fresh equation temporary at the end, is visible or defined
earlier in `seg` (`UsesOK`). Liveness is inductive (`LiveLeast`), so a live variable has a path
to a use. Equations reach a block only from its single predecessor's end
(`insertSpills_incoming`).
-/

namespace CompCert4Lean.Allocator.Complete.SpillExpansion

open Common.AST
open CompCert4Lean.Allocator.Complete LivenessSound BudgetAnnotation SpillLiveness

/-! ## Visible and pushed equations -/

/-- `J`'s expansion begins by clearing the equations. -/
def clearsFirst : XInstruction → Bool
  | .call .. | .tailcall .. | .builtin (.EF_inline_asm ..) _ _ | .builtin (.EF_memcpy ..) _ _ => true
  | _ => false

/-- The equations `J`'s expansion can reuse: the trimmed incoming list, or none. -/
def vis (maxAge : Nat) (J : XInstruction) (E : List Equation) : List Equation :=
  if clearsFirst J then [] else trimEquations 3 maxAge E

/-- The equations an expansion pushed: `trimEquations` ages every equation it keeps, so these are
the ones of age `0`. -/
def pushed (E : List Equation) : List Equation := E.filter (·.age == 0)

theorem vis_length_le (maxAge : Nat) (J : XInstruction) (E : List Equation) :
    (vis maxAge J E).length ≤ 3 := by
  unfold vis; split
  · simp
  · exact DegenerateProof.trimEquations_length_le 3 maxAge E

theorem trimEquations_age (count maxAge : Nat) (E : List Equation) :
    ∀ e ∈ trimEquations count maxAge E, 1 ≤ e.age := by
  induction count generalizing E with
  | zero => simp [trimEquations]
  | succ count ih =>
      cases E with
      | nil => simp [trimEquations]
      | cons e rest =>
          simp only [trimEquations]
          split
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · simp
            · exact ih rest x hx
          · simp

theorem trimEquations_sublist (count maxAge : Nat) (E : List Equation) :
    ∀ e ∈ trimEquations count maxAge E, ∃ o ∈ E, e.value = o.value ∧ e.temporary = o.temporary :=
  fun e he => by
    obtain ⟨o, ho, hv, ht⟩ := trimEquations_mem count maxAge E e he
    exact ⟨o, ho, hv, ht⟩

theorem vis_sub (maxAge : Nat) (J : XInstruction) (E : List Equation) :
    ∀ e ∈ vis maxAge J E, ∃ o ∈ E, e.temporary = o.temporary := by
  unfold vis; split
  · simp
  · intro e he
    obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist 3 maxAge E e he
    exact ⟨o, ho, ht⟩

/-! ## Fresh uses of a segment -/

/-- The variables a code list defines. -/
def defsL (code : List XInstruction) : List Nat := code.flatMap xtlDefs

/-- The variables a code list mentions. -/
def varsL (code : List XInstruction) : List Nat := code.flatMap instrVars

section UsesOK

variable (V0 : Nat) (vis : Nat → Prop)

/-- Every fresh variable an instruction of `code` reads is visible, in `D`, or defined earlier in
`code`. -/
def UsesOK : List Nat → List XInstruction → Prop
  | _, [] => True
  | D, ins :: rest =>
      (∀ x ∈ instructionUses ins, V0 ≤ x → vis x ∨ x ∈ D) ∧ UsesOK (D ++ xtlDefs ins) rest

variable {V0 vis}

theorem usesOK_snoc : ∀ (D : List Nat) (code : List XInstruction) (ins : XInstruction),
    UsesOK V0 vis D code → (∀ x ∈ instructionUses ins, V0 ≤ x → vis x ∨ x ∈ D ++ defsL code) →
      UsesOK V0 vis D (code ++ [ins])
  | D, [], ins, _, h => ⟨by simpa [defsL] using h, trivial⟩
  | D, i :: rest, ins, ⟨h1, h2⟩, h =>
      ⟨h1, usesOK_snoc (D ++ xtlDefs i) rest ins h2 (by simpa [defsL] using h)⟩

theorem usesOK_mono : ∀ {vis' : Nat → Prop} (D D' : List Nat) (code : List XInstruction),
    (∀ x, vis x → vis' x) → (∀ x ∈ D, x ∈ D') → UsesOK V0 vis D code → UsesOK V0 vis' D' code
  | _, _, _, [], _, _, _ => trivial
  | _, D, D', i :: rest, hv, hD, ⟨h1, h2⟩ =>
      ⟨fun x hx hV => (h1 x hx hV).imp (hv x) (hD x),
        usesOK_mono _ _ rest hv (fun x hx => by
          rcases List.mem_append.1 hx with h | h
          · exact List.mem_append_left _ (hD x h)
          · exact List.mem_append_right _ h) h2⟩

theorem xtlDefs_kill (ins : XInstruction) : ∀ x ∈ xtlDefs ins, LKill ins x := by
  intro x hx
  cases ins <;> simp_all [xtlDefs, LKill]

theorem lUse_uses (ins : XInstruction) (x : Nat) (h : LUse ins x) : x ∈ instructionUses ins := by
  cases ins with
  | builtin e args res => cases e <;> simp_all [LUse]
  | _ => simpa [LUse] using h

/-- **Backward through a segment.** If the fresh variables live at the end of `code` are visible
or defined in `D ++ code`, those live at its start are visible or in `D`. -/
theorem usesOK_live (f : XFunction) :
    ∀ (D : List Nat) (code : List XInstruction) (S : IndexSet), UsesOK V0 vis D code →
      (∀ x ∈ S, V0 ≤ x → vis x ∨ x ∈ D ++ defsL code) →
      ∀ x ∈ code.foldr (liveBefore f) S, V0 ≤ x → vis x ∨ x ∈ D
  | D, [], S, _, hS, x, hx, hV => by simpa [defsL] using hS x hx hV
  | D, ins :: rest, S, ⟨h1, h2⟩, hS, x, hx, hV => by
      rw [List.foldr_cons] at hx
      rcases liveBefore_upper f ins _ x hx with ⟨hx, hk⟩ | hu
      · have := usesOK_live f (D ++ xtlDefs ins) rest S h2
          (fun y hy hV => by simpa [defsL, List.append_assoc] using hS y hy hV) x hx hV
        rcases this with h | h
        · exact .inl h
        · rcases List.mem_append.1 h with h | h
          · exact .inr h
          · exact absurd (xtlDefs_kill ins x h) hk
      · exact h1 x (lUse_uses ins x hu) hV

end UsesOK

/-! ## Tracking a run of `spillInstruction` -/

section Run

variable (V0 W : Nat) (E0 : List Equation) (vis : Nat → Prop) (C : List XInstruction)

/-- The code emitted after `C`. -/
def segOf (s : SpillState) : List XInstruction := s.code.toList.drop C.length

/-- A fresh variable is visible, defined by the emitted code, or allowed. -/
def GoodT (allow : List Nat) (s : SpillState) (x : Nat) : Prop :=
  V0 ≤ x → vis x ∨ x ∈ defsL (segOf C s) ∨ x ∈ allow

/-- The run invariant: the code after `C` reads only visible or earlier-defined fresh variables;
the equations are pushed ones (age `0`, fresh temporaries new or mentioned by the emitted code)
followed by a sublist of `E0`; equation temporaries are good up to `allow`; and the values in `R`
are good. -/
structure FT (allow R : List Nat) (s : SpillState) : Prop where
  code : C <+: s.code.toList
  uses : UsesOK V0 vis [] (segOf C s)
  split : ∃ N K, s.equations = N ++ K ∧ K.Sublist E0 ∧
    ∀ e ∈ N, e.age = 0 ∧ (V0 ≤ e.temporary → W ≤ e.temporary ∨ e.temporary ∈ varsL (segOf C s))
  eqs : ∀ e ∈ s.equations, GoodT V0 vis C allow s e.temporary
  res : ∀ x ∈ R, GoodT V0 vis C [] s x
  size : W ≤ s.variables.size

variable {V0 W E0 vis C}

theorem segOf_push {s : SpillState} (h : C <+: s.code.toList) (ins : XInstruction) :
    segOf C { s with code := s.code.push ins } = segOf C s ++ [ins] := by
  obtain ⟨t, ht⟩ := h
  simp [segOf, ← ht]

theorem goodT_push {allow : List Nat} {s : SpillState} (h : C <+: s.code.toList) (ins : XInstruction)
    {x : Nat} (hx : GoodT V0 vis C allow s x) :
    GoodT V0 vis C allow { s with code := s.code.push ins } x := by
  intro hV
  rw [segOf_push h]
  rcases hx hV with h | h | h
  · exact .inl h
  · exact .inr (.inl (by simp [defsL] at h ⊢; grind))
  · exact .inr (.inr h)

theorem FT.mono {allow allow' R R' : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s)
    (ha : ∀ x ∈ allow, x ∈ allow') (hR : ∀ x ∈ R', x ∈ R) : FT V0 W E0 vis C allow' R' s :=
  ⟨h.code, h.uses, h.split, fun e he hV => (h.eqs e he hV).imp id (Or.imp id (ha _)),
    fun x hx => h.res x (hR x hx), h.size⟩

/-- Discharge allowed temporaries once they are good values. -/
theorem FT.discharge {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s)
    (ha : ∀ x ∈ allow, x ∈ R) : FT V0 W E0 vis C [] R s :=
  ⟨h.code, h.uses, h.split, fun e he hV => by
    rcases h.eqs e he hV with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact h.res _ (ha _ h') hV, h.res, h.size⟩

/-- A defined (or visible) variable becomes a good value. -/
theorem FT.addR {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s) {x : Nat}
    (hx : x ∈ defsL (segOf C s)) : FT V0 W E0 vis C allow (x :: R) s :=
  ⟨h.code, h.uses, h.split, h.eqs, fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact fun _ => .inr (.inl hx)
    · exact h.res y hy, h.size⟩

/-! ### State steps -/

theorem FT.emit {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s)
    (ins : XInstruction)
    (hu : ∀ x ∈ instructionUses ins, V0 ≤ x → x ∈ R ∨ vis x ∨ x ∈ defsL (segOf C s)) :
    FT V0 W E0 vis C allow R { s with code := s.code.push ins } := by
  have hc := h.code
  refine ⟨?_, ?_, ?_, fun e he => goodT_push hc ins (h.eqs e he),
    fun x hx => goodT_push hc ins (h.res x hx), h.size⟩
  · obtain ⟨t, ht⟩ := hc; exact ⟨t ++ [ins], by simp [← ht]⟩
  · rw [segOf_push hc]
    refine usesOK_snoc _ _ _ h.uses fun x hx hV => ?_
    rcases hu x hx hV with hr | hv | hd
    · rcases h.res x hr hV with h | h | h
      · exact .inl h
      · exact .inr (by simpa using h)
      · simp at h
    · exact .inl hv
    · exact .inr (by simpa using hd)
  · obtain ⟨N, K, hE, hK, hN⟩ := h.split
    refine ⟨N, K, hE, hK, fun e he => ⟨(hN e he).1, fun hV => ?_⟩⟩
    rw [segOf_push hc]
    rcases (hN e he).2 hV with h | h
    · exact .inl h
    · exact .inr (by simp [varsL] at h ⊢; grind)

theorem FT.kill {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s) (v : Nat) :
    FT V0 W E0 vis C allow R { s with equations := killEquation v s.equations } := by
  refine ⟨h.code, h.uses, ?_, fun e he => h.eqs e (List.mem_filter.1 he).1, h.res, h.size⟩
  obtain ⟨N, K, hE, hK, hN⟩ := h.split
  refine ⟨killEquation v N, killEquation v K, ?_, List.Sublist.trans (List.filter_sublist) hK,
    fun e he => hN e (List.mem_filter.1 he).1⟩
  simp [killEquation, hE, List.filter_append]

theorem FT.clear {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s) :
    FT V0 W E0 vis C allow R { s with equations := [] } :=
  ⟨h.code, h.uses, ⟨[], [], rfl, List.nil_sublist _, by simp⟩, by simp, h.res, h.size⟩

theorem FT.remember {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s)
    (v t : Nat) (ht : GoodT V0 vis C allow s t) (hw : V0 ≤ t → W ≤ t ∨ t ∈ varsL (segOf C s)) :
    FT V0 W E0 vis C allow R
      { s with equations := { value := v, temporary := t } :: s.equations } := by
  refine ⟨h.code, h.uses, ?_, fun e he => ?_, h.res, h.size⟩
  · obtain ⟨N, K, hE, hK, hN⟩ := h.split
    refine ⟨{ value := v, temporary := t } :: N, K, by simp [hE], hK, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, hw⟩
    · exact hN e he
  · rcases List.mem_cons.1 he with rfl | he
    · exact ht
    · exact h.eqs e he

/-! ### Hoare steps -/

theorem emit_ft (allow R : List Nat) (ins : XInstruction) :
    Provenance.Hoare (fun s => FT V0 W E0 vis C allow R s ∧
        ∀ x ∈ instructionUses ins, V0 ≤ x → x ∈ R ∨ vis x ∨ x ∈ defsL (segOf C s))
      (emitSpill ins) (fun _ => FT V0 W E0 vis C allow R) :=
  Provenance.Hoare.modify _ fun _ ⟨h, hu⟩ => h.emit ins hu

theorem kill_ft (allow R : List Nat) (v : Nat) :
    Provenance.Hoare (FT V0 W E0 vis C allow R) (killValue v) (fun _ => FT V0 W E0 vis C allow R) :=
  Provenance.Hoare.modify _ fun _ h => h.kill v

theorem clear_ft (allow R : List Nat) :
    Provenance.Hoare (FT V0 W E0 vis C allow R)
      (modify fun state => { state with equations := [] } : SpillM Unit)
      (fun _ => FT V0 W E0 vis C allow R) :=
  Provenance.Hoare.modify _ fun _ h => h.clear

theorem remember_ft (allow R : List Nat) (v t : Nat) :
    Provenance.Hoare (fun s => FT V0 W E0 vis C allow R s ∧ GoodT V0 vis C allow s t ∧
        (V0 ≤ t → W ≤ t ∨ t ∈ varsL (segOf C s)))
      (rememberValue v t) (fun _ => FT V0 W E0 vis C allow R) :=
  Provenance.Hoare.modify _ fun _ ⟨h, ht, hw⟩ => h.remember v t ht hw

theorem spillTemporary_ft (allow R : List Nat) (v : Nat) :
    Provenance.Hoare (FT V0 W E0 vis C allow R) (spillTemporary v)
      (fun t s => FT V0 W E0 vis C allow R s ∧ W ≤ t) := by
  intro s h t s' hr
  obtain ⟨info, _, rfl, rfl⟩ := Provenance.spillTemporary_run v s t s' hr
  exact ⟨⟨h.code, h.uses, h.split, h.eqs, h.res, by have := h.size; simp; omega⟩, h.size⟩

/-- `reloadValue` of an original value returns it, a good equation temporary, or a temporary it
defines. -/
theorem reloadValue_ft (spilled : IndexSet) (R : List Nat) (v : Nat) (hv : v < V0) :
    Provenance.Hoare (FT V0 W E0 vis C [] R) (reloadValue spilled v)
      (fun r => FT V0 W E0 vis C [] (r :: R)) := by
  unfold reloadValue
  split
  · exact Provenance.Hoare.pure v fun s h => ⟨h.code, h.uses, h.split, h.eqs, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact fun hV => absurd hV (by omega)
      · exact h.res x hx, h.size⟩
  · refine Provenance.Hoare.bind (Q := fun st s => FT V0 W E0 vis C [] R s ∧ st = s)
      (Provenance.Hoare.get fun s h => ⟨h, rfl⟩) fun st => ?_
    split
    · next eq heq =>
      refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (eq.temporary :: R) s)
        (Provenance.Hoare.modify _ fun s ⟨h, hst⟩ => ?_) (Provenance.Hoare.pure _ fun s h => h)
      subst hst
      have hg := h.eqs eq (List.mem_of_find?_eq_some heq)
      exact ⟨h.code, h.uses, h.split, h.eqs, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hg
        · exact h.res x hx, h.size⟩
    · refine Provenance.Hoare.bind (Provenance.Hoare.mono (spillTemporary_ft [] R v)
        (fun s h => h.1) (fun _ _ h => h)) fun t => ?_
      refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] R s ∧ W ≤ t ∧
          t ∈ defsL (segOf C s))
        (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.emit _ fun x hx hV => by
          simp [instructionUses] at hx; omega, hw, by
            rw [segOf_push h.code]; simp [defsL, xtlDefs]⟩) ?_
      refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] R s ∧ t ∈ defsL (segOf C s))
        (Provenance.Hoare.modify _ fun s ⟨h, hw, hd⟩ =>
          ⟨h.remember v t (fun _ => .inr (.inl hd)) (fun _ => .inl hw), hd⟩)
        (Provenance.Hoare.pure _ fun s ⟨h, hd⟩ =>
          ⟨h.code, h.uses, h.split, h.eqs, fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact fun _ => .inr (.inl hd)
            · exact h.res x hx, h.size⟩)

theorem reloads_ft (spilled : IndexSet) :
    ∀ (vs : List Nat) (R : List Nat), (∀ v ∈ vs, v < V0) →
      Provenance.Hoare (FT V0 W E0 vis C [] R) (vs.mapM (reloadValue spilled))
        (fun rs => FT V0 W E0 vis C [] (rs ++ R))
  | [], R, _ => Provenance.Hoare.pure _ fun s h => h
  | v :: rest, R, hv => by
      rw [List.mapM_cons]
      refine Provenance.Hoare.bind (reloadValue_ft spilled R v (hv v (by simp))) fun r => ?_
      refine Provenance.Hoare.bind (reloads_ft spilled rest (r :: R)
        (fun x hx => hv x (by simp [hx]))) fun rs => ?_
      exact Provenance.Hoare.pure _ fun s h => h.mono (by simp) fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; grind

theorem reloadBuiltin_ft (spilled : IndexSet) :
    ∀ (a : builtin_arg Nat) (R : List Nat), (∀ v ∈ params_of_builtin_arg a, v < V0) →
      Provenance.Hoare (FT V0 W E0 vis C [] R) (reloadBuiltin spilled a)
        (fun a' => FT V0 W E0 vis C [] (params_of_builtin_arg a' ++ R))
  | .BA v, R, hv => by
      unfold reloadBuiltin
      exact Provenance.Hoare.bind (reloadValue_ft spilled R v (hv v (by simp [params_of_builtin_arg])))
        fun r => Provenance.Hoare.pure _ fun s h => by simpa [params_of_builtin_arg] using h
  | .BA_splitlong a b, R, hv | .BA_addptr a b, R, hv => by
      unfold reloadBuiltin
      refine Provenance.Hoare.bind (reloadBuiltin_ft spilled a R
        (fun x hx => hv x (by simp [params_of_builtin_arg, hx]))) fun a' => ?_
      refine Provenance.Hoare.bind (reloadBuiltin_ft spilled b _
        (fun x hx => hv x (by simp [params_of_builtin_arg, hx]))) fun b' => ?_
      exact Provenance.Hoare.pure _ fun s h => h.mono (by simp) fun x hx => by
        simp only [params_of_builtin_arg, List.mem_append] at hx ⊢; grind
  | .BA_int _, R, _ | .BA_long _, R, _ | .BA_float _, R, _ | .BA_single _, R, _
  | .BA_loadstack _ _, R, _ | .BA_addrstack _, R, _ | .BA_loadglobal _ _ _, R, _
  | .BA_addrglobal _ _, R, _ => by
      unfold reloadBuiltin
      exact Provenance.Hoare.pure _ fun s h => by simpa [params_of_builtin_arg] using h

theorem reloadBuiltins_ft (spilled : IndexSet) :
    ∀ (as : List (builtin_arg Nat)) (R : List Nat), (∀ v ∈ params_of_builtin_args as, v < V0) →
      Provenance.Hoare (FT V0 W E0 vis C [] R) (as.mapM (reloadBuiltin spilled))
        (fun as' => FT V0 W E0 vis C [] (params_of_builtin_args as' ++ R))
  | [], R, _ => Provenance.Hoare.pure _ fun s h => by simpa [params_of_builtin_args] using h
  | a :: rest, R, hv => by
      rw [List.mapM_cons]
      refine Provenance.Hoare.bind (reloadBuiltin_ft spilled a R
        (fun x hx => hv x (by simp [params_of_builtin_args, hx]))) fun a' => ?_
      refine Provenance.Hoare.bind (reloadBuiltins_ft spilled rest _
        (fun x hx => hv x (by simp only [params_of_builtin_args, List.foldr_cons,
          List.mem_append] at hx ⊢; exact .inr hx))) fun rs => ?_
      exact Provenance.Hoare.pure _ fun s h => h.mono (by simp) fun x hx => by
        simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hx ⊢; grind

/-- What saving a result produces: the value itself, or a new temporary spilled after. -/
def SaveOK (W : Nat) (v : Nat) (r : Nat × List XInstruction) : Prop :=
  (r.1 = v ∧ r.2 = []) ∨ (W ≤ r.1 ∧ r.2 = [.spill r.1 v])

theorem saveValue_ft (spilled : IndexSet) (allow R : List Nat) (v : Nat) :
    Provenance.Hoare (FT V0 W E0 vis C allow R) (saveValue spilled v)
      (fun r s => FT V0 W E0 vis C (r.1 :: allow) R s ∧ SaveOK W v r) := by
  unfold saveValue
  refine Provenance.Hoare.bind (kill_ft allow R v) fun _ => ?_
  split
  · exact Provenance.Hoare.pure _ fun s h => ⟨h.mono (fun x hx => List.mem_cons_of_mem _ hx) (by simp), .inl ⟨rfl, rfl⟩⟩
  · refine Provenance.Hoare.bind (spillTemporary_ft allow R v) fun t => ?_
    refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C (t :: allow) R s ∧ W ≤ t)
      (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ =>
        ⟨(h.mono (allow' := t :: allow) (fun x hx => List.mem_cons_of_mem _ hx) (by simp)).remember v t
          (fun _ => .inr (.inr (by simp))) (fun _ => .inl hw), hw⟩) ?_
    exact Provenance.Hoare.pure _ fun s ⟨h, hw⟩ => ⟨h, .inr ⟨hw, rfl⟩⟩

/-- What saving a builtin result produces. -/
def SaveBOK (W : Nat) (res : builtin_res Nat) (r : builtin_res Nat × List XInstruction) : Prop :=
  ∀ ins ∈ r.2, ∃ t v, ins = .spill t v ∧ W ≤ t ∧ t ∈ params_of_builtin_res r.1 ∧
    v ∈ params_of_builtin_res res

theorem saveBuiltin_ft (spilled : IndexSet) :
    ∀ (res : builtin_res Nat) (allow R : List Nat),
      Provenance.Hoare (FT V0 W E0 vis C allow R) (saveBuiltin spilled res)
        (fun r s => FT V0 W E0 vis C (params_of_builtin_res r.1 ++ allow) R s ∧ SaveBOK W res r)
  | .BR v, allow, R => by
      unfold saveBuiltin
      refine Provenance.Hoare.bind (saveValue_ft spilled allow R v) fun r => ?_
      refine Provenance.Hoare.pure _ fun s ⟨h, hr⟩ => ⟨by simpa [params_of_builtin_res] using h, ?_⟩
      intro ins hins
      rcases hr with ⟨_, h2⟩ | ⟨h1, h2⟩
      · simp [h2] at hins
      · simp only [h2, List.mem_singleton] at hins
        exact ⟨_, _, hins, h1, by simp [params_of_builtin_res], by simp [params_of_builtin_res]⟩
  | .BR_none, allow, R => by
      unfold saveBuiltin
      exact Provenance.Hoare.pure _ fun s h => ⟨by simpa [params_of_builtin_res] using h,
        fun _ hi => by simp at hi⟩
  | .BR_splitlong hi lo, allow, R => by
      unfold saveBuiltin
      refine Provenance.Hoare.bind (saveBuiltin_ft spilled hi allow R) fun r1 => ?_
      obtain ⟨h1, c1⟩ := r1
      refine Provenance.Hoare.bind (Q := fun r2 s =>
          FT V0 W E0 vis C (params_of_builtin_res r2.1 ++ (params_of_builtin_res h1 ++ allow)) R s ∧
            SaveBOK W lo r2 ∧ SaveBOK W hi (h1, c1))
        (fun s ⟨h, hb⟩ r2 s' hr =>
          let ⟨a, b⟩ := saveBuiltin_ft spilled lo _ R s h r2 s' hr; ⟨a, b, hb⟩) fun r2 => ?_
      obtain ⟨l1, c2⟩ := r2
      refine Provenance.Hoare.pure _ fun s ⟨h, hb2, hb1⟩ => ⟨h.mono (fun x hx => by
        simp only [params_of_builtin_res, List.mem_append] at hx ⊢; grind) (by simp), ?_⟩
      intro ins hins
      rcases List.mem_append.1 hins with hi' | hi'
      · obtain ⟨t, v, e, hw, ht, hv⟩ := hb1 ins hi'
        exact ⟨t, v, e, hw, by simp [params_of_builtin_res, ht], by simp [params_of_builtin_res, hv]⟩
      · obtain ⟨t, v, e, hw, ht, hv⟩ := hb2 ins hi'
        exact ⟨t, v, e, hw, by simp [params_of_builtin_res, ht], by simp [params_of_builtin_res, hv]⟩

theorem forM_emit_ft (allow R : List Nat) :
    ∀ (code : List XInstruction),
      Provenance.Hoare (fun s => FT V0 W E0 vis C allow R s ∧
          ∀ ins ∈ code, ∀ x ∈ instructionUses ins, V0 ≤ x → x ∈ R ∨ vis x ∨ x ∈ defsL (segOf C s))
        (code.forM emitSpill) (fun _ => FT V0 W E0 vis C allow R)
  | [] => Provenance.Hoare.pure _ fun s h => h.1
  | ins :: rest => by
      simp only [List.forM]
      refine Provenance.Hoare.bind (Q := fun _ s => FT V0 W E0 vis C allow R s ∧
          ∀ ins ∈ rest, ∀ x ∈ instructionUses ins, V0 ≤ x → x ∈ R ∨ vis x ∨ x ∈ defsL (segOf C s))
        (Provenance.Hoare.modify _ fun s ⟨h, hu⟩ => ⟨h.emit ins (hu ins (by simp)), fun i hi x hx hV => by
          rcases hu i (by simp [hi]) x hx hV with h' | h' | h'
          · exact .inl h'
          · exact .inr (.inl h')
          · exact .inr (.inr (by rw [segOf_push h.code]; simp [defsL] at h' ⊢; grind))⟩)
        fun _ => forM_emit_ft allow R rest

theorem forM_kill_ft (allow R : List Nat) :
    ∀ (vs : List Nat), Provenance.Hoare (FT V0 W E0 vis C allow R) (vs.forM killValue)
      (fun _ => FT V0 W E0 vis C allow R)
  | [] => Provenance.Hoare.pure _ fun s h => h
  | v :: rest => by
      simp only [List.forM]
      exact Provenance.Hoare.bind (kill_ft allow R v) fun _ => forM_kill_ft allow R rest

theorem defs_push {s : SpillState} (h : C <+: s.code.toList) (ins : XInstruction) {x : Nat}
    (hx : x ∈ defsL (segOf C s)) : x ∈ defsL (segOf C { s with code := s.code.push ins }) := by
  rw [segOf_push h]; simp [defsL] at hx ⊢; grind

theorem defs_push_self {s : SpillState} (h : C <+: s.code.toList) (ins : XInstruction) {x : Nat}
    (hx : x ∈ xtlDefs ins) : x ∈ defsL (segOf C { s with code := s.code.push ins }) := by
  rw [segOf_push h]; simp [defsL]; exact .inr hx

/-- The start of a run: nothing emitted after `C`, and equations from `E0` that are visible. -/
theorem FT.init (s : SpillState) (hc : C = s.code.toList) (hw : W ≤ s.variables.size)
    (hK : s.equations.Sublist E0) (hv : ∀ e ∈ s.equations, V0 ≤ e.temporary → vis e.temporary) :
    FT V0 W E0 vis C [] [] s := by
  have hseg : segOf C s = [] := by simp [segOf, hc]
  refine ⟨⟨[], by simp [hc]⟩, by rw [hseg]; trivial, ⟨[], s.equations, by simp, hK, by simp⟩,
    fun e he hV => .inl (hv e he hV), by simp, hw⟩

/-- Emit an instruction defining a saved result, then the save code, and forget the allowance. -/
theorem saved_tail {v : Nat} {R : List Nat} {r : Nat} {after : List XInstruction}
    (ins : XInstruction) (hdef : r ∈ xtlDefs ins)
    (hu : ∀ x ∈ instructionUses ins, V0 ≤ x → x ∈ R) :
    Provenance.Hoare (fun s => FT V0 W E0 vis C [r] R s ∧ SaveOK W v (r, after))
      (do emitSpill ins; after.forM emitSpill) (fun _ => FT V0 W E0 vis C [] []) := by
  refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [r] (r :: R) s ∧ SaveOK W v (r, after))
    (Provenance.Hoare.modify _ fun s ⟨h, hs⟩ => ⟨(h.emit ins fun x hx hV => .inl (hu x hx hV)).addR
      (defs_push_self h.code ins hdef), hs⟩) ?_
  refine Provenance.Hoare.mono (forM_emit_ft [r] (r :: R) after) (fun s ⟨h, hs⟩ => ⟨h, fun i hi x hx hV => by
      simp only [SaveOK] at hs
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
      · simp [h2] at hi
      · simp only [h2, List.mem_singleton] at hi; subst hi
        simp only [instructionUses, List.mem_singleton] at hx; subst hx
        exact .inl (by simp)⟩) fun _ s h => (h.discharge (by simp)).mono (by simp) (by simp)

theorem FT.addRs {allow R : List Nat} {s : SpillState} (h : FT V0 W E0 vis C allow R s)
    {L : List Nat} (hL : ∀ x ∈ L, x ∈ defsL (segOf C s)) : FT V0 W E0 vis C allow (L ++ R) s :=
  ⟨h.code, h.uses, h.split, h.eqs, fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact fun _ => .inr (.inl (hL y hy))
    · exact h.res y hy, h.size⟩

/-- Emit a builtin with saved results, then the save code, forget the allowance, and continue. -/
theorem builtin_tail {res : builtin_res Nat} {R : List Nat} (ef : external_function)
    (args' : List (builtin_arg Nat)) (r1 : builtin_res Nat) (after : List XInstruction)
    (hu : ∀ x ∈ params_of_builtin_args args', V0 ≤ x → x ∈ R) {k : SpillM Unit}
    (hk : Provenance.Hoare (FT V0 W E0 vis C [] []) k (fun _ => FT V0 W E0 vis C [] [])) :
    Provenance.Hoare (fun s => FT V0 W E0 vis C (params_of_builtin_res r1 ++ []) R s ∧
        SaveBOK W res (r1, after))
      (do emitSpill (.builtin ef args' r1); after.forM emitSpill; k) (fun _ => FT V0 W E0 vis C [] []) := by
  refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C (params_of_builtin_res r1 ++ [])
      (params_of_builtin_res r1 ++ R) s ∧ SaveBOK W res (r1, after))
    (Provenance.Hoare.modify _ fun s ⟨h, hs⟩ => ⟨(h.emit _ fun x hx hV => .inl (hu x
      (by simpa [instructionUses] using hx) hV)).addRs fun x hx =>
        defs_push_self h.code _ (by simpa [xtlDefs] using hx), hs⟩) ?_
  refine Provenance.Hoare.seq (Provenance.Hoare.mono (forM_emit_ft _ _ after) (fun s ⟨h, hs⟩ => ⟨h, fun i hi x hx hV => by
      obtain ⟨t, v, rfl, _, ht, _⟩ := hs i hi
      simp only [instructionUses, List.mem_singleton] at hx; subst hx
      exact .inl (List.mem_append_left _ ht)⟩) fun _ s h =>
    (h.discharge (fun x hx => List.mem_append_left _ (by simpa using hx))).mono (by simp) (by simp)) hk

/-- Emit a builtin with saved results, then the save code, forget the allowance, and continue. -/
theorem builtin_tail0 {res : builtin_res Nat} {R : List Nat} (ef : external_function)
    (args' : List (builtin_arg Nat)) (r1 : builtin_res Nat) (after : List XInstruction)
    (hu : ∀ x ∈ params_of_builtin_args args', V0 ≤ x → x ∈ R) :
    Provenance.Hoare (fun s => FT V0 W E0 vis C (params_of_builtin_res r1 ++ []) R s ∧
        SaveBOK W res (r1, after))
      (do emitSpill (.builtin ef args' r1); after.forM emitSpill) (fun _ => FT V0 W E0 vis C [] []) := by
  refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C (params_of_builtin_res r1 ++ [])
      (params_of_builtin_res r1 ++ R) s ∧ SaveBOK W res (r1, after))
    (Provenance.Hoare.modify _ fun s ⟨h, hs⟩ => ⟨(h.emit _ fun x hx hV => .inl (hu x
      (by simpa [instructionUses] using hx) hV)).addRs fun x hx =>
        defs_push_self h.code _ (by simpa [xtlDefs] using hx), hs⟩) ?_
  exact (Provenance.Hoare.mono (forM_emit_ft _ _ after) (fun s ⟨h, hs⟩ => ⟨h, fun i hi x hx hV => by
      obtain ⟨t, v, rfl, _, ht, _⟩ := hs i hi
      simp only [instructionUses, List.mem_singleton] at hx; subst hx
      exact .inl (List.mem_append_left _ ht)⟩) fun _ s h =>
    (h.discharge (fun x hx => List.mem_append_left _ (by simpa using hx))).mono (by simp) (by simp))

/-- **The run of one instruction.** Fresh variables the expansion reads, and fresh equation
temporaries at its end, are visible or defined earlier in the expansion. -/
theorem spillInstruction_ft (spilled : IndexSet) (maxAge : Nat) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) (s0 : SpillState) (hC : C = s0.code.toList)
    (hW : W = s0.variables.size) (hE0 : E0 = trimEquations 3 maxAge s0.equations)
    (hvis : ∀ x, vis x ↔ x ∈ (SpillExpansion.vis maxAge J s0.equations).map (·.temporary)) :
    Provenance.Hoare (· = s0) (spillInstruction spilled maxAge J)
      (fun _ => FT V0 W E0 vis C [] []) := by
  -- the state after the leading trim
  have start : clearsFirst J = false → ∀ s : SpillState,
      s = { s0 with equations := trimEquations 3 maxAge s0.equations } → FT V0 W E0 vis C [] [] s := by
    intro hcl s hs
    subst hs
    refine FT.init _ hC (by simp [hW]) (by simp [hE0]) fun e he _ => (hvis _).2 ?_
    simp only [SpillExpansion.vis, hcl, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_map_of_mem he
  have startClear : ∀ s : SpillState, s.code = s0.code → s.variables = s0.variables →
      s.equations = [] → FT V0 W E0 vis C [] [] s := by
    intro s hc hv he
    exact FT.init _ (by rw [hC, hc]) (by rw [hW, hv]; exact Nat.le_refl _) (by simp [he]) (by simp [he])
  have hv : ∀ {x}, x ∈ instrVars J → ¬ V0 ≤ x := fun h => by have := hJ _ h; omega
  unfold spillInstruction
  refine Provenance.Hoare.bind
    (Q := fun _ s => s = { s0 with equations := trimEquations 3 maxAge s0.equations })
    (Provenance.Hoare.modify _ fun s h => by subst h; rfl) fun _ => ?_
  cases J with
  | move src dst =>
      dsimp only
      have st := start rfl
      have hs : ¬ V0 ≤ src := hv (by simp [instrVars])
      have hd : ¬ V0 ≤ dst := hv (by simp [instrVars])
      refine Provenance.Hoare.mono ?_ st (fun _ _ h => h)
      split
      · exact Provenance.Hoare.seq (clear_ft [] []) (Provenance.Hoare.seq
          (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
            simp [instructionUses] at hx; omega) (clear_ft [] []))
      split
      · refine Provenance.Hoare.bind (reloadValue_ft spilled [] src (hJ src (by simp [instrVars]))) fun t => ?_
        refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] [t] s ∧
            t ∈ varsL (segOf C s))
          (Provenance.Hoare.modify _ fun s h => ⟨h.emit _ fun x hx hV => by
            simp [instructionUses] at hx; exact .inl (by simp [hx]), by
              rw [segOf_push h.code]; simp [varsL, instrVars]⟩) ?_
        refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] [t] s ∧
            t ∈ varsL (segOf C s)) (Provenance.Hoare.modify _ fun s ⟨h, ht⟩ => ⟨h.kill dst, ht⟩) ?_
        exact Provenance.Hoare.modify _ fun s ⟨h, ht⟩ =>
          (h.remember dst t (fun hV => by
            rcases h.res t (by simp) hV with h | h | h
            · exact .inl h
            · exact .inr (.inl h)
            · simp at h) (fun _ => .inr ht)).mono (by simp) (by simp)
      · refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
          simp [instructionUses] at hx; omega) (kill_ft [] [] dst)
  | reload _ _ => exact Provenance.Hoare.throw _
  | spill _ _ => exact Provenance.Hoare.throw _
  | parmove srcs dsts it ft =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV =>
        absurd hV (hv (by simp [instrVars, instructionUses] at hx ⊢; grind)))
        (forM_kill_ft [] [] dsts)
  | ret args =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      exact Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV =>
        absurd hV (hv (by simpa [instrVars, instructionUses] using hx))) (clear_ft [] [])
  | branch node =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      exact Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx _ => by simp [instructionUses] at hx
  | cond c args t f =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      refine Provenance.Hoare.bind (reloads_ft spilled args []
        (fun x hx => hJ x (by simpa [instrVars] using hx))) fun rs => ?_
      exact Provenance.Hoare.modify _ fun s h => (h.emit _ fun x hx _ => .inl (by
        simpa [instructionUses] using hx)).mono (by simp) (by simp)
  | jumptable a ts =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      refine Provenance.Hoare.bind (reloadValue_ft spilled [] a (hJ a (by simp [instrVars])))
        fun r => ?_
      exact Provenance.Hoare.modify _ fun s h => (h.emit _ fun x hx _ => .inl (by
        simpa [instructionUses] using hx)).mono (by simp) (by simp)
  | store ch ad args src =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      refine Provenance.Hoare.bind (reloads_ft spilled args []
        (fun x hx => hJ x (by simp [instrVars, hx]))) fun rs => ?_
      refine Provenance.Hoare.bind (reloadValue_ft spilled _ src (hJ src (by simp [instrVars])))
        fun r => ?_
      exact Provenance.Hoare.modify _ fun s h => (h.emit _ fun x hx _ => .inl (by
        simp [instructionUses] at hx ⊢; grind)).mono (by simp) (by simp)
  | load ch ad args d =>
      dsimp only
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      refine Provenance.Hoare.bind (reloads_ft spilled args []
        (fun x hx => hJ x (by simp [instrVars, hx]))) fun rs => ?_
      refine Provenance.Hoare.bind (saveValue_ft spilled [] _ d) fun r => ?_
      obtain ⟨r, after⟩ := r
      exact saved_tail (.load ch ad rs r) (by simp [xtlDefs])
        (fun x hx _ => by simpa [instructionUses] using hx)
  | op operation args result =>
      dsimp only
      have hres : ¬ V0 ≤ result := hv (by simp [instrVars])
      have hargs : ∀ x ∈ args, x < V0 := fun x hx => hJ x (by simp [instrVars, hx])
      refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
      split
      · next first rest htwo =>
        have hfirst : ¬ V0 ≤ first := hv (by simp [instrVars])
        have hrest : ∀ x ∈ rest, x < V0 := fun x hx => hJ x (by simp [instrVars, hx])
        split
        · -- neither spilled
          refine Provenance.Hoare.bind (reloads_ft spilled rest [] hrest) fun rs => ?_
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
            (h.emit _ fun x hx hV => by
              simp only [instructionUses, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact absurd hV hfirst
              · exact .inl (by simp [hx])).mono (allow' := []) (by simp) (by simp)) (kill_ft [] [] result)
        · -- result spilled
          refine Provenance.Hoare.bind (spillTemporary_ft [] [] result) fun t => ?_
          refine Provenance.Hoare.bind (Q := fun rs s => FT V0 W E0 vis C [] rs s ∧ W ≤ t)
            (fun s ⟨h, hw⟩ rs s' hr => ⟨by simpa using reloads_ft spilled rest [] hrest s h rs s' hr, hw⟩)
            fun rs => ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (t :: rs) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨(h.emit _ fun x hx hV => by
              simp [instructionUses] at hx; subst hx; exact absurd hV hfirst).addR
              (defs_push_self h.code _ (by simp [xtlDefs])), hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (t :: rs) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.emit _ fun x hx hV => by
              simp only [instructionUses, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact .inl (by simp)
              · exact .inl (by simp [hx]), hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (t :: rs) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.emit _ fun x hx hV => by
              simp only [instructionUses, List.mem_singleton] at hx
              subst hx; exact .inl (by simp), hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (t :: rs) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.kill result, hw⟩) ?_
          exact Provenance.Hoare.modify _ fun s ⟨h, hw⟩ =>
            (h.remember result t (fun hV => by
              rcases h.res t (by simp) hV with h' | h' | h'
              · exact .inl h'
              · exact .inr (.inl h')
              · simp at h') (fun _ => .inl hw)).mono (by simp) (by simp)
        · -- first spilled: `result` holds `first`
          refine Provenance.Hoare.seq (kill_ft [] [] result) ?_
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
            h.remember first result (fun hV => absurd hV hres) (fun hV => absurd hV hres)) ?_
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
            simp [instructionUses] at hx; subst hx; exact absurd hV hfirst) ?_
          refine Provenance.Hoare.bind (reloads_ft spilled rest [] hrest) fun rs => ?_
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h =>
            (h.emit _ fun x hx hV => by
              simp only [instructionUses, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact absurd hV hres
              · exact .inl (by simp [hx])).mono (allow' := []) (by simp) (by simp)) (kill_ft [] [] result)
        · -- both spilled
          refine Provenance.Hoare.bind (spillTemporary_ft [] [] result) fun t => ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [t] [] s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨(h.mono (allow' := [t]) (by simp) (by simp)).remember
              first t (fun _ => .inr (.inr (by simp))) (fun _ => .inl hw), hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] [t] s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ =>
              ⟨((h.emit _ fun x hx hV => by
                simp [instructionUses] at hx; subst hx; exact absurd hV hfirst).addR
                  (defs_push_self h.code _ (by simp [xtlDefs]))).discharge (by simp), hw⟩) ?_
          refine Provenance.Hoare.bind (Q := fun rs s => FT V0 W E0 vis C [] (rs ++ [t]) s ∧ W ≤ t)
            (fun s ⟨h, hw⟩ rs s' hr => ⟨reloads_ft spilled rest [t] hrest s h rs s' hr, hw⟩)
            fun rs => ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (rs ++ [t]) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.emit _ fun x hx hV => by
              simp only [instructionUses, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact .inl (by simp)
              · exact .inl (by simp [hx]), hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (rs ++ [t]) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.emit _ fun x hx hV => by
              simp only [instructionUses, List.mem_singleton] at hx
              subst hx; exact .inl (by simp), hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (rs ++ [t]) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.kill result, hw⟩) ?_
          refine Provenance.Hoare.seq (Q := fun s => FT V0 W E0 vis C [] (rs ++ [t]) s ∧ W ≤ t)
            (Provenance.Hoare.modify _ fun s ⟨h, hw⟩ => ⟨h.kill t, hw⟩) ?_
          exact Provenance.Hoare.modify _ fun s ⟨h, hw⟩ =>
            (h.remember result t (fun hV => by
              rcases h.res t (by simp) hV with h' | h' | h'
              · exact .inl h'
              · exact .inr (.inl h')
              · simp at h') (fun _ => .inl hw)).mono (by simp) (by simp)
      · -- generic
        refine Provenance.Hoare.bind (reloads_ft spilled _ [] hargs) fun rs => ?_
        refine Provenance.Hoare.bind (saveValue_ft spilled [] _ result) fun r => ?_
        obtain ⟨r, after⟩ := r
        exact saved_tail (.op operation rs r) (by simp [xtlDefs])
          (fun x hx _ => by simpa [instructionUses] using hx)
  | call sg tgt args res =>
      dsimp only
      refine Provenance.Hoare.seq (Q := FT V0 W E0 vis C [] [])
        (Provenance.Hoare.modify _ fun s h => by subst h; exact startClear _ rfl rfl rfl) ?_
      have ha : ∀ x ∈ args, ¬ V0 ≤ x := fun x hx => hv (by simp [instrVars, hx])
      cases tgt with
      | inl v =>
          dsimp only
          refine Provenance.Hoare.bind (Q := fun t s => ∃ a, t = Sum.inl a ∧ FT V0 W E0 vis C [] [a] s)
            (Provenance.Hoare.map _ (Provenance.Hoare.mono (reloadValue_ft spilled [] v
              (hJ v (by simp [instrVars, targetUses]))) (fun s h => h) fun a s h => ⟨a, rfl, h⟩))
            fun t => ?_
          intro s ⟨a, hta, h⟩ u s' hr
          subst hta
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
              simp only [instructionUses, targetUses, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact absurd hV (ha x hx)
              · exact .inl (by simp)) (clear_ft [] [a]) s h u s' hr |>.mono (by simp) (by simp)
      | inr sym =>
          dsimp only
          simp only [pure_bind]
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
              simp only [instructionUses, targetUses, List.mem_append, List.not_mem_nil, or_false] at hx
              exact absurd hV (ha x hx)) (clear_ft [] [])
  | tailcall sg tgt args =>
      dsimp only
      refine Provenance.Hoare.seq (Q := FT V0 W E0 vis C [] [])
        (Provenance.Hoare.modify _ fun s h => by subst h; exact startClear _ rfl rfl rfl) ?_
      have ha : ∀ x ∈ args, ¬ V0 ≤ x := fun x hx => hv (by simp [instrVars, hx])
      cases tgt with
      | inl v =>
          dsimp only
          refine Provenance.Hoare.bind (Q := fun t s => ∃ a, t = Sum.inl a ∧ FT V0 W E0 vis C [] [a] s)
            (Provenance.Hoare.map _ (Provenance.Hoare.mono (reloadValue_ft spilled [] v
              (hJ v (by simp [instrVars, targetUses]))) (fun s h => h) fun a s h => ⟨a, rfl, h⟩))
            fun t => ?_
          intro s ⟨a, hta, h⟩ u s' hr
          subst hta
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
              simp only [instructionUses, targetUses, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact absurd hV (ha x hx)
              · exact .inl (by simp)) (clear_ft [] [a]) s h u s' hr |>.mono (by simp) (by simp)
      | inr sym =>
          dsimp only
          simp only [pure_bind]
          refine Provenance.Hoare.seq (Provenance.Hoare.modify _ fun s h => h.emit _ fun x hx hV => by
              simp only [instructionUses, targetUses, List.mem_append, List.not_mem_nil, or_false] at hx
              exact absurd hV (ha x hx)) (clear_ft [] [])
  | builtin ef args res =>
      have hargs : ∀ x ∈ params_of_builtin_args args, x < V0 := fun x hx =>
        hJ x (by simp [instrVars, hx])
      cases ef
      all_goals dsimp only
      case EF_annot | EF_debug =>
          refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
          try refine Provenance.Hoare.bind (forM_kill_ft [] [] _) fun _ => ?_
          refine Provenance.Hoare.bind (saveBuiltin_ft spilled res [] []) fun r => ?_
          obtain ⟨r1, after⟩ := r
          exact builtin_tail0 _ args r1 after (fun x hx hV => absurd hV (Nat.not_le.2 (hargs x hx)))
      case EF_inline_asm | EF_memcpy =>
          refine Provenance.Hoare.seq (Q := FT V0 W E0 vis C [] [])
            (Provenance.Hoare.modify _ fun s h => by subst h; exact startClear _ rfl rfl rfl) ?_
          refine Provenance.Hoare.bind (reloadBuiltins_ft spilled args [] hargs) fun as' => ?_
          refine Provenance.Hoare.bind (saveBuiltin_ft spilled res [] _) fun r => ?_
          obtain ⟨r1, after⟩ := r
          exact builtin_tail _ as' r1 after (fun x hx _ => List.mem_append_left _ hx) (clear_ft [] [])
      all_goals
          refine Provenance.Hoare.mono ?_ (start rfl) (fun _ _ h => h)
          refine Provenance.Hoare.bind (reloadBuiltins_ft spilled args [] hargs) fun as' => ?_
          refine Provenance.Hoare.bind (saveBuiltin_ft spilled res [] _) fun r => ?_
          obtain ⟨r1, after⟩ := r
          exact builtin_tail _ as' r1 after (fun x hx _ => List.mem_append_left _ hx)
            (Provenance.Hoare.pure _ fun s h => h)

/-- **The run of one step.** `spillInstruction_ft` for `spillStep`, whose instruction starts from
the equations `clearIf` leaves. -/
theorem spillStep_ft (spilled : IndexSet) (maxAge : Nat) (b : Bool) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) (s0 : SpillState) (hC : C = s0.code.toList)
    (hW : W = s0.variables.size)
    (hE0 : E0 = trimEquations 3 maxAge (SpillStep.clearIf b s0).equations)
    (hvis : ∀ x, vis x ↔
      x ∈ (SpillExpansion.vis maxAge J (SpillStep.clearIf b s0).equations).map (·.temporary)) :
    Provenance.Hoare (· = s0) (spillStep spilled maxAge b J)
      (fun _ => FT V0 W E0 vis C [] []) := by
  rintro s rfl u s' hr
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run hr
  have := spillInstruction_ft spilled maxAge J hJ (SpillStep.clearIf b s) (by simpa using hC)
    (by simpa using hW) hE0 hvis _ rfl () s1 h1
  cases b
  · exact this
  · exact this.clear

end Run

/-- Clearing the equations leaves no temporary visible. -/
theorem temps_vis_clearIf (maxAge : Nat) (J : XInstruction) (b : Bool) (s : SpillState) {x : Nat}
    (h : x ∈ (vis maxAge J (SpillStep.clearIf b s).equations).map (·.temporary)) :
    x ∈ (vis maxAge J s.equations).map (·.temporary) := by
  cases b
  · exact h
  · obtain ⟨e, he, -⟩ := List.mem_map.1 h
    obtain ⟨o, ho, -⟩ := vis_sub maxAge J _ e he
    simp at ho

/-! ## Whole blocks and liveness -/

/-- The temporaries of an equation list. -/
def temps (E : List Equation) : List Nat := E.map (·.temporary)

/-- The equations a block's first expansion can reuse (all of them for an empty block). -/
def visStart (maxAge : Nat) : List XInstruction → List Equation → List Equation
  | [], E => E
  | J :: _, E => vis maxAge J E

theorem visStart_sub (maxAge : Nat) (L : List XInstruction) (E : List Equation) {x : Nat}
    (h : x ∈ temps (visStart maxAge L E)) : x ∈ temps E := by
  cases L with
  | nil => exact h
  | cons J _ =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      obtain ⟨o, ho, ht⟩ := vis_sub maxAge J E e he
      exact List.mem_map.2 ⟨o, ho, ht.symm⟩

theorem drop_prefix_append {a b c : List XInstruction} (hab : a <+: b) (hbc : b <+: c) :
    c.drop a.length = b.drop a.length ++ c.drop b.length := by
  obtain ⟨u, rfl⟩ := hab
  obtain ⟨w, rfl⟩ := hbc
  simp

/-- **Backward through a block's rewriting.** If the fresh variables live at the end are
equation temporaries of the final state, those live at the start are visible to the first
expansion. The rewritten code only grows. -/
theorem block_fresh (f : XFunction) (spilled : IndexSet) (maxAge V0 : Nat) (b : Bool) :
    ∀ (L : List XInstruction) (t0 t1 : SpillState), (∀ J ∈ L, ∀ x ∈ instrVars J, x < V0) →
      (L.forM (spillStep spilled maxAge b)).run t0 = .ok ((), t1) →
      t0.code.toList <+: t1.code.toList ∧
      ∀ S : IndexSet, (∀ x ∈ S, V0 ≤ x → x ∈ temps t1.equations) →
        ∀ x ∈ (t1.code.toList.drop t0.code.toList.length).foldr (liveBefore f) S, V0 ≤ x →
          x ∈ temps (visStart maxAge L t0.equations)
  | [], t0, t1, _, h => by
      have h' : (pure () : SpillM Unit).run t0 = .ok ((), t1) := h
      simp only [Pure.pure] at h'
      obtain ⟨-, rfl⟩ := h'
      refine ⟨List.prefix_refl _, fun S hS x hx hV => ?_⟩
      simp only [List.drop_length, List.foldr_nil] at hx
      exact hS x hx hV
  | J :: rest, t0, t1, hJ, h => by
      obtain ⟨s', hJr, hrest⟩ := SpillWindows.run_forM_cons h
      have hF := spillStep_ft (V0 := V0) (W := t0.variables.size)
        (E0 := trimEquations 3 maxAge (SpillStep.clearIf b t0).equations)
        (vis := fun x => x ∈ temps (vis maxAge J (SpillStep.clearIf b t0).equations))
        (C := t0.code.toList) spilled maxAge b J
        (hJ J (List.mem_cons_self ..)) t0 rfl rfl rfl (fun _ => Iff.rfl) t0 rfl () s' hJr
      obtain ⟨hp, ih⟩ := block_fresh f spilled maxAge V0 b rest s' t1
        (fun J' hJ' => hJ J' (List.mem_cons_of_mem _ hJ')) hrest
      refine ⟨hF.code.trans hp, fun S hS x hx hV => ?_⟩
      rw [drop_prefix_append hF.code hp, List.foldr_append] at hx
      have := usesOK_live f [] _ _ hF.uses (fun y hy hVy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 (visStart_sub maxAge rest _ (ih S hS y hy hVy))
        rcases hF.eqs e he hVy with h | h | h
        · exact .inl h
        · exact .inr (by simpa using h)
        · simp at h) x hx hV
      rcases this with h | h
      · exact temps_vis_clearIf maxAge J b t0 h
      · simp at h

/-- A spill round's record of block runs, as `SpillWindows.insertSpills_expansion` gives it. -/
def Rec (O F : XFunction) (spilled : IndexSet) (maxAge : Nat) (rec : Nat → SpillState × SpillState) :
    Prop :=
  ∀ j b, F.blocks[j]? = some b →
    SpillIncoming.Ran O F spilled maxAge j (rec j) ∧
    ((rec j).1.equations = [] ∨
      (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
        (∃ b', F.blocks[p]? = some b') ∧ (rec j).1.equations = (rec p).2.equations))

/-- The original instructions mention only original variables. -/
def OrigVars (O : XFunction) : Prop :=
  ∀ (j : Nat) (b0 : XBlock), O.blocks[j]? = some b0 → ∀ J ∈ b0.instructions, ∀ x ∈ instrVars J, x < O.variables.size

theorem successors_eq {F O : XFunction} (hcfg : SameCFG F.blocks O.blocks) {j : Nat}
    {b b0 : XBlock} (hb : F.blocks[j]? = some b) (hb0 : O.blocks[j]? = some b0) :
    b.successors = b0.successors := by
  have := hcfg j
  rw [hb, hb0] at this
  simp only [Option.map_some, Option.some.injEq, blockShape, Prod.mk.injEq] at this
  exact this.2.1

theorem single_pred {O : XFunction} {j p q : Nat} {bj : XBlock} (hj : O.blocks[j]? = some bj)
    (hs : SpillTraversal.Single O j) (hp : p ∈ bj.predecessors) (hq : q ∈ bj.predecessors) : p = q := by
  simp only [SpillTraversal.Single, hj, Option.map_some, Option.getD_some, beq_iff_eq] at hs
  match h : bj.predecessors, hs with
  | [a], _ => rw [h] at hp hq; simp at hp hq; rw [hp, hq]

theorem temps_trim (count maxAge : Nat) (E : List Equation) {x : Nat}
    (h : x ∈ temps (trimEquations count maxAge E)) : x ∈ temps E := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist count maxAge E e he
  exact List.mem_map.2 ⟨o, ho, ht.symm⟩

theorem temps_vis_trim (maxAge : Nat) (J : XInstruction) (E : List Equation) {x : Nat}
    (h : x ∈ temps (vis maxAge J E)) : x ∈ temps (trimEquations 3 maxAge E) := by
  unfold vis at h; split at h
  · simp [temps] at h
  · exact h

/-- `block_fresh`, bounded by the trimmed equations at both ends. -/
theorem block_fresh_trim (f : XFunction) (spilled : IndexSet) (maxAge V0 : Nat) (b : Bool)
    (L : List XInstruction) (t0 t1 : SpillState) (hL : ∀ J ∈ L, ∀ x ∈ instrVars J, x < V0)
    (h : (L.forM (spillStep spilled maxAge b)).run t0 = .ok ((), t1)) (S : IndexSet)
    (hS : ∀ x ∈ S, V0 ≤ x → x ∈ temps (trimEquations 3 maxAge t1.equations)) :
    ∀ x ∈ (t1.code.toList.drop t0.code.toList.length).foldr (liveBefore f) S, V0 ≤ x →
      x ∈ temps (trimEquations 3 maxAge t0.equations) := by
  cases L with
  | nil =>
      have h' : (pure () : SpillM Unit).run t0 = .ok ((), t1) := h
      simp only [Pure.pure] at h'
      obtain ⟨-, rfl⟩ := h'
      intro x hx hV
      simp only [List.drop_length, List.foldr_nil] at hx
      exact hS x hx hV
  | cons J rest =>
      intro x hx hV
      exact temps_vis_trim maxAge J _ ((block_fresh f spilled maxAge V0 b (J :: rest) t0 t1 hL h).2 S
        (fun y hy hVy => temps_trim 3 maxAge _ (hS y hy hVy)) x hx hV)

/-- The equations entering a successor of block `i` are none or those `i` ends with. -/
theorem succ_eqs {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O)
    (hcfg : SameCFG F.blocks O.blocks) {i j : Nat} {b b0 : XBlock} (hb : F.blocks[i]? = some b)
    (hb0 : O.blocks[i]? = some b0) (hj : j ∈ b.successors) {c : XBlock} (hc : F.blocks[j]? = some c) :
    (rec j).1.equations = [] ∨ (rec j).1.equations = (rec i).2.equations := by
  rcases (hrec j c hc).2 with h0 | ⟨hsing, p, bp, hbp, hjp, -, heq⟩
  · exact .inl h0
  · obtain ⟨c0, -, hc0, -⟩ := (hrec j c hc).1
    have hi : i ∈ c0.predecessors := hpred i b0 hb0 j
      (by rw [← successors_eq hcfg hb hb0]; exact hj) c0 hc0
    have hp : p ∈ c0.predecessors := hpred p bp hbp j hjp c0 hc0
    rw [single_pred hc0 hsing hp hi] at heq
    exact .inr heq

/-- **Fresh liveness at block starts.** In a spill round, a fresh variable live at the start of
a block is a temporary of the block's trimmed incoming equations. -/
theorem live_fresh {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O)
    (hcfg : SameCFG F.blocks O.blocks) (hO : OrigVars O) {i v : Nat}
    (hlive : LiveLeast.LiveB F i v) (hV : O.variables.size ≤ v) :
    v ∈ temps (trimEquations 3 maxAge (rec i).1.equations) := by
  induction hlive with
  | step i b hb S succ hsucc hS v hv ih =>
      obtain ⟨⟨b0, b', hb0, hb', hc, hrun, hcode, -⟩, -⟩ := hrec i b hb
      rw [hb] at hb'; cases hb'
      have hS' : ∀ w ∈ S, O.variables.size ≤ w →
          w ∈ temps (trimEquations 3 maxAge (rec i).2.equations) := by
        intro w hw hVw
        have hmem := ih w hw hVw
        obtain ⟨c, hc⟩ : ∃ c, F.blocks[succ w]? = some c := by
          cases hS w hw with
          | step _ c hc => exact ⟨c, hc⟩
        rcases succ_eqs hrec hpred hcfg hb hb0 (hsucc w hw) hc with h0 | h0
        · rw [h0] at hmem; simp [temps, trimEquations] at hmem
        · rw [← h0]; exact hmem
      have := block_fresh_trim F spilled maxAge O.variables.size _ b0.instructions (rec i).1 (rec i).2
        (hO i b0 hb0) hrun S hS' v
      simp only [hc, Array.toList_empty, List.length_nil, List.drop_zero, ← hcode] at this
      exact this hv hV

/-- Fresh variables live out of a block are temporaries of its trimmed final equations. -/
theorem live_after {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O)
    (hcfg : SameCFG F.blocks O.blocks) (hO : OrigVars O) {i v : Nat}
    (hlive : LiveLeast.LiveA F i v) (hV : O.variables.size ≤ v) :
    v ∈ temps (trimEquations 3 maxAge (rec i).2.equations) := by
  obtain ⟨b, hb, j, hj, hl⟩ := hlive
  have hmem := live_fresh hrec hpred hcfg hO hl hV
  obtain ⟨c, hc⟩ : ∃ c, F.blocks[j]? = some c := by
    cases hl with
    | step _ c hc => exact ⟨c, hc⟩
  obtain ⟨⟨b0, -, hb0, -⟩, -⟩ := hrec i b hb
  rcases succ_eqs hrec hpred hcfg hb hb0 hj hc with h0 | h0
  · rw [h0] at hmem; simp [temps, trimEquations] at hmem
  · rw [← h0]; exact hmem

/-! ## The cuts around one original instruction -/

/-- In an `Expansion` reached by the recorded run, the rest of the block runs from `s'` to the
block's final state, whose code is the whole rewritten block. -/
theorem expansion_rest {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) {j : Nat}
    {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
    {s s' : SpillState} (hx : SpillWindows.Expansion O F spilled maxAge j pre J rest Fpre seg Fpost s s')
    (hpre : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run (rec j).1 = .ok ((), s)) :
    ((J :: rest).forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run s =
      .ok ((), (rec j).2) ∧
    (rest.forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run s' = .ok ((), (rec j).2) ∧
    (rec j).2.code.toList = Fpre ++ seg ++ Fpost := by
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  obtain ⟨b, hb, hbi⟩ := hx.block
  obtain ⟨⟨b0', b', hb0', hb', -, hrun, hcode, -⟩, -⟩ := hrec j b hb
  rw [hb0] at hb0'; cases hb0'
  rw [hb] at hb'; cases hb'
  rw [hsplit, ← SpillStep.blockTouches_eq hb0] at hrun
  obtain ⟨sm, h1, h2⟩ := SpillWindows.run_forM_append pre (J :: rest) hrun
  rw [hpre] at h1; cases h1
  obtain ⟨s'', h3, h4⟩ := SpillWindows.run_forM_cons h2
  rw [hx.run] at h3; cases h3
  exact ⟨h2, h4, by rw [← hcode, hbi]⟩

/-- **D3 before `J`.** Fresh variables live at the cut before `J`'s segment are temporaries of
the equations `J`'s expansion can reuse: at most three (`vis_length_le`), none if `J` clears
first. -/
theorem d3_before {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O)
    (hcfg : SameCFG F.blocks O.blocks) (hO : OrigVars O) {j : Nat}
    {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
    {s s' : SpillState} (hx : SpillWindows.Expansion O F spilled maxAge j pre J rest Fpre seg Fpost s s')
    (hpre : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run (rec j).1 = .ok ((), s))
    (S : IndexSet) (hS : ∀ x ∈ S, O.variables.size ≤ x → LiveLeast.LiveA F j x) :
    ∀ x ∈ (seg ++ Fpost).foldr (liveBefore F) S, O.variables.size ≤ x →
      x ∈ temps (vis maxAge J s.equations) := by
  obtain ⟨h1, -, hcode⟩ := expansion_rest hrec hx hpre
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hL : ∀ J' ∈ J :: rest, ∀ x ∈ instrVars J', x < O.variables.size := fun J' hJ' =>
    hO j b0 hb0 J' (by rw [hsplit]; exact List.mem_append_right _ hJ')
  intro x hx' hV
  have := (block_fresh F spilled maxAge O.variables.size _ (J :: rest) s (rec j).2 hL h1).2 S
    (fun y hy hVy => temps_trim 3 maxAge _ (live_after hrec hpred hcfg hO (hS y hy hVy) hVy)) x
  rw [hcode, hx.code.1, List.append_assoc, List.drop_left] at this
  exact this hx' hV

/-- **D3 after `J`.** Fresh variables live at the cut after `J`'s segment are temporaries of
the trimmed equations `J`'s expansion ends with. -/
theorem d3_after {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O)
    (hcfg : SameCFG F.blocks O.blocks) (hO : OrigVars O) {j : Nat}
    {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
    {s s' : SpillState} (hx : SpillWindows.Expansion O F spilled maxAge j pre J rest Fpre seg Fpost s s')
    (hpre : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run (rec j).1 = .ok ((), s))
    (S : IndexSet) (hS : ∀ x ∈ S, O.variables.size ≤ x → LiveLeast.LiveA F j x) :
    ∀ x ∈ Fpost.foldr (liveBefore F) S, O.variables.size ≤ x →
      x ∈ temps (trimEquations 3 maxAge s'.equations) := by
  obtain ⟨-, h2, hcode⟩ := expansion_rest hrec hx hpre
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hL : ∀ J' ∈ rest, ∀ x ∈ instrVars J', x < O.variables.size := fun J' hJ' =>
    hO j b0 hb0 J' (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hJ'))
  intro x hx' hV
  have := block_fresh_trim F spilled maxAge O.variables.size _ rest s' (rec j).2 hL h2 S
    (fun y hy hVy => live_after hrec hpred hcfg hO (hS y hy hVy) hVy) x
  rw [hcode, hx.code.2, List.drop_left] at this
  exact this hx' hV

theorem temps_trim_split (maxAge : Nat) (K : List Equation) :
    ∀ (N : List Equation) (count : Nat) {x : Nat}, x ∈ temps (trimEquations count maxAge (N ++ K)) →
      x ∈ temps N ∨ x ∈ temps (K.take (count - N.length))
  | [], count, x, h => by
      refine .inr ?_
      simp only [List.length_nil, Nat.sub_zero]
      rw [List.nil_append] at h
      induction count generalizing K with
      | zero => simp [trimEquations, temps] at h
      | succ count ih =>
          cases K with
          | nil => simp [trimEquations, temps] at h
          | cons e K =>
              simp only [trimEquations] at h
              split at h
              · simp only [temps, List.map_cons, List.mem_cons, List.take_succ_cons] at h ⊢
                rcases h with h | h
                · exact .inl h
                · exact .inr (ih K h)
              · simp [temps] at h
  | e :: N, 0, x, h => by simp [trimEquations, temps] at h
  | e :: N, count + 1, x, h => by
      simp only [List.cons_append, trimEquations] at h
      split at h
      · simp only [temps, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact .inl (by simp [temps, h])
        · rcases temps_trim_split maxAge K N count h with h | h
          · exact .inl (by simp [temps] at h ⊢; exact .inr h)
          · exact .inr (by simpa using h)
      · simp [temps] at h

/-- **D3 at the end of `J`'s segment.** Of the fresh variables live after the segment, those
older than it and not mentioned in it are temporaries of at most `3 - |pushed|` of the older
equations it ends with. -/
theorem d3_end {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    {rec : Nat → SpillState × SpillState} (hrec : Rec O F spilled maxAge rec) (hpred : PredWF O)
    (hcfg : SameCFG F.blocks O.blocks) (hO : OrigVars O) {j : Nat}
    {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
    {s s' : SpillState} (hx : SpillWindows.Expansion O F spilled maxAge j pre J rest Fpre seg Fpost s s')
    (hpre : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run (rec j).1 = .ok ((), s))
    (S : IndexSet) (hS : ∀ x ∈ S, O.variables.size ≤ x → LiveLeast.LiveA F j x) :
    ∀ x ∈ Fpost.foldr (liveBefore F) S, O.variables.size ≤ x → x < s.variables.size →
      x ∉ varsL seg →
      x ∈ temps ((s'.equations.filter (1 ≤ ·.age)).take (3 - (pushed s'.equations).length)) := by
  intro x hx' hV hW hseg
  have hmem := d3_after hrec hpred hcfg hO hx hpre S hS x hx' hV
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hF := spillStep_ft (V0 := O.variables.size) (W := s.variables.size)
    (E0 := trimEquations 3 maxAge (SpillStep.clearIf (SpillStep.blockTouches O j) s).equations)
    (vis := fun x => x ∈ temps (vis maxAge J
      (SpillStep.clearIf (SpillStep.blockTouches O j) s).equations))
    (C := s.code.toList) spilled maxAge _ J
    (hO j b0 hb0 J (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)))
    s rfl rfl rfl (fun _ => Iff.rfl) s rfl () s' hx.run
  obtain ⟨N, K, hE, hK, hN⟩ := hF.split
  have hseg' : segOf s.code.toList s' = seg := by
    simp only [segOf, hx.code.1, hx.code.2, List.drop_left]
  have hKage : ∀ e ∈ K, 1 ≤ e.age := fun e he => trimEquations_age 3 maxAge _ e (hK.subset he)
  have hpush : pushed s'.equations = N := by
    rw [hE, pushed, List.filter_append, List.filter_eq_self.2 (fun e he => by simp [(hN e he).1]),
      List.filter_eq_nil_iff.2 (fun e he => by have := hKage e he; simp; omega), List.append_nil]
  have hold : s'.equations.filter (1 ≤ ·.age) = K := by
    rw [hE, List.filter_append, List.filter_eq_nil_iff.2 (fun e he => by simp [(hN e he).1]),
      List.filter_eq_self.2 (fun e he => by simpa using hKage e he), List.nil_append]
  rw [hpush, hold]
  rw [hE] at hmem
  rcases temps_trim_split maxAge K N 3 hmem with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    rcases (hN e he).2 hV with h' | h'
    · omega
    · rw [hseg'] at h'; exact absurd h' hseg
  · exact h

end CompCert4Lean.Allocator.Complete.SpillExpansion
