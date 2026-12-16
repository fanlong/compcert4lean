import CompCert4Lean.Allocator.Complete.KeyTypesStart
import CompCert4Lean.Allocator.Complete.OperandChainsProof
import CompCert4Lean.Allocator.Complete.KeyTypesEnd
import CompCert4Lean.Allocator.Complete.StartChainsProof

set_option autoImplicit false

/-!
# Proof of `KeyTypesStart.SlotFlowAll`

A move into a slot-coloured variable carries a value its own type holds.

The value types `vt` of a block follow `KeyTypesProof.vtStep`. Along the block we keep a bound
`M` on them (`Good`): a variable not fixed to a machine register has value type within its own
type, and a machine register's value type is within the bound the block's moves and core gave it
(`mStep`). An instruction is typed for `M` (`TyOK`) when every variable it writes, other than a
machine register, receives a value within its own type. Then every flow into a slot fits
(`good_step`).
-/

namespace CompCert4Lean.Allocator.Complete.SlotFlowProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof KeyTypesProof
open CompCert4Lean.Config (CompilerConfig)

/-! ## Value types and their bound -/

section Abstract

variable (env : RTLtyping.regenv) (X : XFunction) (sv : Nat → Bool) (ins : RTL.instruction)

/-- A variable's own type. -/
def own (z : Nat) : typ := (variableInfo X z).type

/-- `z` is fixed to a machine register. -/
def mach (z : Nat) : Bool :=
  match (variableInfo X z).fixed with
  | some (.R _) => true
  | _ => false

/-- The value types after the code `c`. -/
def vt (c : List XInstruction) : Nat → typ := c.foldl (vtStep env X sv ins) (own X)

/-- The type the RTL result gives `z`. -/
def keyT (z : Nat) : typ :=
  match resKey ins with
  | some r => env r
  | none => own X z

/-- Every flow of `y` into a slot fits the slot variable's type, from value types `T`. -/
def FlowAt (T : Nat → typ) (y : XInstruction) : Prop :=
  ∀ z, sv z = true → keyDest y ≠ some z → subtype (T (flowSrc y z)) (own X z) = true

/-- Every flow of `c` into a slot fits. -/
def Flow (c : List XInstruction) : Prop :=
  ∀ p (hp : p < c.length), FlowAt X sv (vt env X sv ins (c.take p)) c[p]

/-- The value types `T` are within the bound `M`. -/
def Fit (M T : Nat → typ) : Prop := ∀ w, subtype (T w) (M w) = true

/-- The flows of `c` fit and its value types are within `M`. -/
def Good (M : Nat → typ) (c : List XInstruction) : Prop :=
  Flow env X sv ins c ∧ Fit M (vt env X sv ins c)

/-- The bound of a variable not fixed to a machine register is its own type. -/
def MOwn (M : Nat → typ) : Prop := ∀ w, mach X w = false → M w = own X w

/-- What `y` gives `w`, bounded by `M`. -/
def tgt (M : Nat → typ) (y : XInstruction) (w : Nat) : typ :=
  if keyDest y = some w then keyT env X ins w else M (flowSrc y w)

/-- The bound after `y`. -/
def mStep (M : Nat → typ) (y : XInstruction) : Nat → typ := fun w =>
  if mach X w = true then tgt env X ins M y w else M w

/-- `y` gives each variable not fixed to a machine register a value within its own type. -/
def TyOK (M : Nat → typ) (y : XInstruction) : Prop :=
  ∀ w, mach X w = false → subtype (tgt env X ins M y w) (own X w) = true

/-- `y` defines nothing without a key except through moves. -/
def NoOther (y : XInstruction) : Prop := ∀ w, keyDest y ≠ some w → otherDef y w = false

/-- Code typed from the bound `M`. -/
def TypedL : (Nat → typ) → List XInstruction → Prop
  | _, [] => True
  | M, y :: L => TyOK env X ins M y ∧ NoOther y ∧ TypedL (mStep env X ins M y) L

variable {env X sv ins}

theorem vt_snoc (c : List XInstruction) (y : XInstruction) :
    vt env X sv ins (c ++ [y]) = vtStep env X sv ins (vt env X sv ins c) y := by
  simp [vt, List.foldl_append]

theorem flow_nil : Flow env X sv ins [] := fun p hp => by simp at hp

theorem flow_snoc {c : List XInstruction} {y : XInstruction} (hc : Flow env X sv ins c)
    (hy : FlowAt X sv (vt env X sv ins c) y) : Flow env X sv ins (c ++ [y]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  rcases Nat.lt_or_ge p c.length with h | h
  · have e1 : (c ++ [y]).take p = c.take p := by rw [List.take_append_of_le_length (by omega)]
    have e2 : (c ++ [y])[p] = c[p] := List.getElem_append_left h
    rw [e1, e2]; exact hc p h
  · have hp' : p = c.length := by omega
    subst hp'
    have e1 : (c ++ [y]).take c.length = c := by simp
    rw [e1]
    simpa using hy

theorem flow_prefix {c d : List XInstruction} (h : Flow env X sv ins (c ++ d)) :
    Flow env X sv ins c := by
  intro p hp
  have := h p (by simp; omega)
  have e1 : (c ++ d).take p = c.take p := by rw [List.take_append_of_le_length (by omega)]
  rw [e1, List.getElem_append_left hp] at this
  exact this

theorem good_nil {M : Nat → typ} (hM : Fit M (own X)) : Good env X sv ins M [] :=
  ⟨flow_nil, hM⟩

theorem fit_own_of_mown {M : Nat → typ} (hM : MOwn X M) (hm : ∀ w, mach X w = true →
    subtype (own X w) (M w) = true) : Fit M (own X) := by
  intro w
  cases h : mach X w
  · rw [hM w h]; exact subtype_refl _
  · exact hm w h

/-- **The step.** A typed instruction keeps the flows fitting and the value types within the
bound. -/
theorem good_step (hsv : ∀ z, sv z = true → mach X z = false) {M : Nat → typ}
    (hM : MOwn X M) {c : List XInstruction} (hg : Good env X sv ins M c) {y : XInstruction}
    (hty : TyOK env X ins M y) (hno : NoOther y) :
    Good env X sv ins (mStep env X ins M y) (c ++ [y]) ∧ MOwn X (mStep env X ins M y) := by
  obtain ⟨hf, hfit⟩ := hg
  refine ⟨⟨flow_snoc hf fun z hz hk => ?_, fun w => ?_⟩, fun w hw => ?_⟩
  · have h1 := hfit (flowSrc y z)
    have h2 := hty z (hsv z hz)
    unfold tgt at h2
    rw [ite_eq_right hk] at h2
    exact subtype_trans h1 h2
  · rw [vt_snoc]
    unfold vtStep mStep
    by_cases hs : sv w = true
    · rw [ite_eq_left hs, ite_eq_right (by rw [hsv w hs]; simp), hM w (hsv w hs)]
      exact subtype_refl _
    rw [ite_eq_right hs]
    by_cases hk : keyDest y = some w
    · rw [ite_eq_left hk]
      cases hmw : mach X w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hM w hmw]
        have := hty w hmw
        unfold tgt at this
        rw [ite_eq_left hk] at this
        exact this
      · simp only [↓reduceIte]
        unfold tgt; rw [ite_eq_left hk]; exact subtype_refl _
    rw [ite_eq_right hk, hno w hk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := hfit (flowSrc y w)
    cases hmw : mach X w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hM w hmw]
      have := hty w hmw
      unfold tgt at this
      rw [ite_eq_right hk] at this
      exact subtype_trans h1 this
    · simp only [↓reduceIte]
      unfold tgt; rw [ite_eq_right hk]; exact h1
  · unfold mStep
    rw [hw]
    exact hM w hw

theorem good_typedL (hsv : ∀ z, sv z = true → mach X z = false) :
    ∀ (L : List XInstruction) (M : Nat → typ) (c : List XInstruction), MOwn X M →
      Good env X sv ins M c → TypedL env X ins M L → Flow env X sv ins (c ++ L)
  | [], _, c, _, hg, _ => by simpa using hg.1
  | y :: L, M, c, hM, hg, ⟨hty, hno, hL⟩ => by
      obtain ⟨hg', hM'⟩ := good_step hsv hM hg hty hno
      have := good_typedL hsv L _ _ hM' hg' hL
      simpa using this

end Abstract

/-! ## Instructions with the same flows -/

section Agree

variable {env : RTLtyping.regenv} {X : XFunction} {sv : Nat → Bool} {ins : RTL.instruction}

/-- `y'` has `y`'s destination, move sources and definitions (a rewriting of its operands). -/
def Agree (y y' : XInstruction) : Prop :=
  keyDest y' = keyDest y ∧ (∀ w, flowSrc y' w = flowSrc y w) ∧ moveLike y' = moveLike y ∧
    xtlDefs y' = xtlDefs y

theorem Agree.tgt {y y' : XInstruction} (h : Agree y y') (M : Nat → typ) :
    tgt env X ins M y' = tgt env X ins M y := by
  funext w; unfold SlotFlowProof.tgt; rw [h.1, h.2.1]

theorem Agree.mStep {y y' : XInstruction} (h : Agree y y') (M : Nat → typ) :
    mStep env X ins M y' = mStep env X ins M y := by
  funext w; unfold SlotFlowProof.mStep; rw [h.tgt]

theorem Agree.tyOK {y y' : XInstruction} (h : Agree y y') {M : Nat → typ}
    (hy : TyOK env X ins M y) : TyOK env X ins M y' := by
  intro w hw; rw [h.tgt]; exact hy w hw

theorem Agree.noOther {y y' : XInstruction} (h : Agree y y') (hy : NoOther y) : NoOther y' := by
  intro w hw
  have := hy w (by rw [← h.1]; exact hw)
  unfold otherDef at this ⊢
  rw [h.2.2.1, h.2.2.2]; exact this

theorem Agree.refl (y : XInstruction) : Agree y y := ⟨rfl, fun _ => rfl, rfl, rfl⟩

/-- A general step: flows read bounded sources, and the new bound covers what `y` gives. -/
theorem good_emit {M M' : Nat → typ} {c : List XInstruction} {y : XInstruction}
    (hg : Good env X sv ins M c) (hno : NoOther y)
    (hflow : ∀ z, sv z = true → keyDest y ≠ some z →
      subtype (M (flowSrc y z)) (own X z) = true)
    (hfit : ∀ w, sv w = false → subtype (tgt env X ins M y w) (M' w) = true)
    (hslot : ∀ w, sv w = true → subtype (own X w) (M' w) = true) :
    Good env X sv ins M' (c ++ [y]) := by
  obtain ⟨hf, hF⟩ := hg
  refine ⟨flow_snoc hf fun z hz hk => subtype_trans (hF _) (hflow z hz hk), fun w => ?_⟩
  rw [vt_snoc]
  unfold vtStep
  by_cases hs : sv w = true
  · rw [ite_eq_left hs]; exact hslot w hs
  rw [ite_eq_right hs]
  have h := hfit w (by simpa using hs)
  unfold tgt at h
  by_cases hk : keyDest y = some w
  · rw [ite_eq_left hk]; rw [ite_eq_left hk] at h; exact h
  rw [ite_eq_right hk, hno w hk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right hk] at h
  exact subtype_trans (hF _) h

end Agree

/-! ## Spill rounds -/

section Spill

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_bind run_pure run_modify run_emit run_kill
  run_remember run_get_bind run_set_bind run_map run_forM_kill run_forM_emit forM_run_cons)

variable (env : RTLtyping.regenv) (X : XFunction) (sv : Nat → Bool) (ins : RTL.instruction)
  (sp : IndexSet) (V : Nat)

/-- The invariant of a spill run within a block, for the bound `M`. -/
structure St (M : Nat → typ) (s : SpillState) : Prop where
  good : Good env X sv ins M s.code.toList
  eqs : ∀ e ∈ s.equations, subtype (M e.temporary) (own X e.value) = true
  slot : ∀ z, sv z = true → M z = own X z
  fresh : ∀ w, s.variables.size ≤ w → mach X w = false → M w = own X w
  spown : ∀ v, sp.contains v = true → M v = own X v
  size : V ≤ s.variables.size
  eqlt : ∀ e ∈ s.equations, e.temporary < s.variables.size

/-- What the end of the block's run tells about a state of it. -/
def Guard (s : SpillState) : Prop :=
  CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s.variables X.variables ∧ ∀ y ∈ s.code.toList, ∀ d, keyDest y = some d → sv d = false

/-- The run from `s` to `s'` only grew the variables and appended code. -/
def Ext (s s' : SpillState) : Prop :=
  CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s.variables s'.variables ∧ ∃ o, s'.code.toList = s.code.toList ++ o

variable {env X sv ins sp V}

theorem Ext.refl (s : SpillState) : Ext s s := ⟨CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix.refl _, [], by simp⟩

theorem Ext.trans {s1 s2 s3 : SpillState} (h1 : Ext s1 s2) (h2 : Ext s2 s3) : Ext s1 s3 := by
  obtain ⟨p1, o1, c1⟩ := h1
  obtain ⟨p2, o2, c2⟩ := h2
  exact ⟨p1.trans p2, o1 ++ o2, by rw [c2, c1, List.append_assoc]⟩

theorem Ext.of_code {s s' : SpillState} (hv : s'.variables = s.variables) (o : List XInstruction)
    (hc : s'.code.toList = s.code.toList ++ o) : Ext s s' := ⟨by rw [hv]; exact CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix.refl _, o, hc⟩

theorem Ext.guard {s s' : SpillState} (h : Ext s s') (hg : Guard X sv s') : Guard X sv s := by
  obtain ⟨p, o, hc⟩ := h
  refine ⟨p.trans hg.1, fun y hy d hd => hg.2 y (by rw [hc]; exact List.mem_append_left _ hy) d hd⟩

theorem prefix_push (v : Array Variable) (x : Variable) : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix v (v.push x) :=
  ⟨by simp, fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩

theorem own_prefix {V' : Array Variable} (h : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix V' X.variables) {w : Nat} (hw : w < V'.size) :
    own X w = (V'[w]?.getD { type := .Tint }).type := by
  unfold own variableInfo; rw [h.2 w hw]

/-- A fresh temporary has its value's type and is not a machine register. -/
theorem fresh_own {vs : Array Variable} {v : Nat} {info : Variable} (hv : vs[v]? = some info)
    (h : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix (vs.push { type := info.type }) X.variables) :
    own X vs.size = own X v ∧ mach X vs.size = false := by
  have hvlt : v < vs.size := (Array.getElem?_eq_some_iff.1 hv).1
  have e1 : X.variables[vs.size]? = some { type := info.type } := by
    rw [h.2 _ (by simp)]; simp
  have e2 : X.variables[v]? = some info := by
    rw [h.2 _ (by simp; omega)]; simp [Array.getElem?_push, Nat.ne_of_lt hvlt, hv]
  unfold own mach variableInfo; rw [e1, e2]; simp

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

/-- `reloadValue` with the spilled test and the reloaded value's entry. -/
theorem run_reload' {v : Nat} {s s' : SpillState} {u : Nat}
    (h : (reloadValue sp v).run s = .ok (u, s')) :
    (sp.contains v = false ∧ u = v ∧ s' = s) ∨
    (sp.contains v = true ∧ ∃ e ∈ s.equations, e.value = v ∧ u = e.temporary ∧ s'.code = s.code ∧
      s'.equations = s.equations ∧ s'.variables = s.variables) ∨
    (sp.contains v = true ∧ ∃ info : Variable, s.variables[v]? = some info ∧
      u = s.variables.size ∧
      s'.variables = s.variables.push { type := info.type } ∧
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
        exact .inr (.inl ⟨hc, e, hm, hp.1, rfl, rfl, rfl, rfl⟩)
    | none =>
        simp only [hf] at h
        obtain ⟨T, s2, h2, h⟩ := run_bind h
        obtain ⟨info, hinfo, rfl, rfl⟩ := run_spillTemp h2
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_remember h4; subst this
        obtain ⟨rfl, rfl⟩ := run_pure h
        exact .inr (.inr ⟨hc, info, hinfo, rfl, rfl, rfl, rfl⟩)
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact .inl ⟨Bool.eq_false_iff.mpr hc, rfl, rfl⟩

theorem tgt_mv {M : Nat → typ} {y : XInstruction} {a t : Nat}
    (hy : y = .move a t ∨ y = .reload a t ∨ y = .spill a t) (w : Nat) :
    tgt env X ins M y w = if w = t then M a else M w := by
  unfold tgt
  rcases hy with rfl | rfl | rfl <;> simp [keyDest, flowSrc] <;> split <;> rfl

theorem noOther_mv {y : XInstruction} {a t : Nat}
    (hy : y = .move a t ∨ y = .reload a t ∨ y = .spill a t) : NoOther y := by
  intro w _; rcases hy with rfl | rfl | rfl <;> rfl

/-- Emitting a move-like instruction from `a` into `t` whose bound covers `a`'s. -/
theorem good_mv {M : Nat → typ} {c : List XInstruction} {y : XInstruction} {a t : Nat}
    (hy : y = .move a t ∨ y = .reload a t ∨ y = .spill a t) (hg : Good env X sv ins M c)
    (hslot : ∀ z, sv z = true → M z = own X z) (hat : subtype (M a) (M t) = true) :
    Good env X sv ins M (c ++ [y]) := by
  refine good_emit hg (noOther_mv hy) (fun z hz hk => ?_) (fun w _ => ?_)
    (fun w hw => by rw [hslot w hw]; exact subtype_refl _)
  · have : flowSrc y z = if z = t then a else z := by
      rcases hy with rfl | rfl | rfl <;> rfl
    rw [this]
    split
    · rename_i h; subst h; rw [← hslot z hz]; exact hat
    · rw [hslot z hz]; exact subtype_refl _
  · rw [tgt_mv hy]
    split
    · rename_i h; subst h; exact hat
    · exact subtype_refl _

/-- Emitting an instruction with the flows and definitions of a typed `y`. -/
theorem good_agree {M : Nat → typ} {c : List XInstruction} {y y' : XInstruction}
    (hsv : ∀ z, sv z = true → mach X z = false) (hM : MOwn X M)
    (hg : Good env X sv ins M c) (hty : TyOK env X ins M y) (hno : NoOther y) (ha : Agree y y') :
    Good env X sv ins (mStep env X ins M y) (c ++ [y']) := by
  have := (good_step hsv hM hg (ha.tyOK hty) (ha.noOther hno)).1
  rwa [ha.mStep] at this


/-! ### Generic steps of the invariant -/

theorem good_mono {M M' : Nat → typ} {c : List XInstruction} (hg : Good env X sv ins M c)
    (h : ∀ w, subtype (M w) (M' w) = true) : Good env X sv ins M' c :=
  ⟨hg.1, fun w => subtype_trans (hg.2 w) (h w)⟩

/-- Emitting `y`, with a new bound `M'` that differs from `M` only on variables no invariant
field reads. -/
theorem St.emit {M M' : Nat → typ} {s : SpillState} {y : XInstruction}
    (hI : St env X sv ins sp V M s) (hno : NoOther y)
    (hflow : ∀ z, sv z = true → keyDest y ≠ some z →
      subtype (M (flowSrc y z)) (own X z) = true)
    (hfit : ∀ w, sv w = false → subtype (tgt env X ins M y w) (M' w) = true)
    (hM : ∀ w, M' w ≠ M w → sv w = false ∧ sp.contains w = false ∧ w < s.variables.size ∧
      ∀ e ∈ s.equations, e.temporary ≠ w) :
    St env X sv ins sp V M' { s with code := s.code.push y } := by
  have hsame : ∀ w, (sv w = true ∨ sp.contains w = true ∨ s.variables.size ≤ w ∨
      ∃ e ∈ s.equations, e.temporary = w) → M' w = M w := by
    intro w hw
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hM w hne
    rcases hw with hw | hw | hw | ⟨e, he, rfl⟩
    · rw [h1] at hw; cases hw
    · rw [h2] at hw; cases hw
    · omega
    · exact h4 e he rfl
  refine ⟨?_, fun e he => ?_, fun z hz => ?_, fun w hw hm => ?_, fun v hv => ?_, hI.size,
    hI.eqlt⟩
  · simp only [Array.toList_push]
    exact good_emit hI.good hno hflow hfit fun w hw => by
      rw [hsame w (.inl hw), hI.slot w hw]; exact subtype_refl _
  · rw [hsame _ (.inr (.inr (.inr ⟨e, he, rfl⟩)))]; exact hI.eqs e he
  · rw [hsame z (.inl hz)]; exact hI.slot z hz
  · rw [hsame w (.inr (.inr (.inl hw)))]; exact hI.fresh w hw hm
  · rw [hsame v (.inr (.inl hv))]; exact hI.spown v hv

theorem St.setEqs {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s)
    (E : List Equation) (hE : ∀ e ∈ E, subtype (M e.temporary) (own X e.value) = true ∧
      e.temporary < s.variables.size) :
    St env X sv ins sp V M { s with equations := E } :=
  ⟨hI.good, fun e he => (hE e he).1, hI.slot, hI.fresh, hI.spown, hI.size,
    fun e he => (hE e he).2⟩

theorem St.sub {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s)
    (E : List Equation) (hE : ∀ e ∈ E, ∃ e' ∈ s.equations, e.value = e'.value ∧
      e.temporary = e'.temporary) :
    St env X sv ins sp V M { s with equations := E } :=
  hI.setEqs E fun e he => by
    obtain ⟨e', he', h1, h2⟩ := hE e he
    rw [h1, h2]; exact ⟨hI.eqs e' he', hI.eqlt e' he'⟩

theorem St.kill {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s) (d : Nat) :
    St env X sv ins sp V M { s with equations := killEquation d s.equations } :=
  hI.sub _ fun e he => ⟨e, (OperandChainsProof.mem_killEquation he).1, rfl, rfl⟩

theorem St.clear {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s) :
    St env X sv ins sp V M { s with equations := [] } :=
  hI.sub _ fun e he => nomatch he

theorem St.trim {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s) (n a : Nat) :
    St env X sv ins sp V M { s with equations := trimEquations n a s.equations } :=
  hI.sub _ fun e he => KeyTypesEnd.trim_mem n a _ e he

theorem St.pushVar {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s)
    (x : Variable) : St env X sv ins sp V M { s with variables := s.variables.push x } :=
  ⟨hI.good, hI.eqs, hI.slot, fun w hw hm => hI.fresh w (by simp at hw; omega) hm, hI.spown,
    by simp; exact Nat.le_succ_of_le hI.size,
    fun e he => by have := hI.eqlt e he; simp; omega⟩

theorem St.relax {M M' : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s)
    (h : ∀ w, subtype (M w) (M' w) = true) (hslot : ∀ z, sv z = true → M' z = own X z)
    (hfresh : ∀ w, s.variables.size ≤ w → mach X w = false → M' w = own X w)
    (hsp : ∀ v, sp.contains v = true → M' v = own X v)
    (heq : ∀ e ∈ s.equations, subtype (M' e.temporary) (own X e.value) = true) :
    St env X sv ins sp V M' s :=
  ⟨good_mono hI.good h, heq, hslot, hfresh, hsp, hI.size, hI.eqlt⟩

theorem St.congr {M : Nat → typ} {s s' : SpillState} (hI : St env X sv ins sp V M s)
    (hc : s'.code = s.code) (he : s'.equations = s.equations) (hv : s'.variables = s.variables) :
    St env X sv ins sp V M s' := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hI
  exact ⟨by rw [hc]; exact a, by rw [he]; exact b, c, by rw [hv]; exact d, e,
    by rw [hv]; exact f, by rw [he, hv]; exact g⟩

theorem St.shrink {M : Nat → typ} {s s' : SpillState} (hI : St env X sv ins sp V M s)
    (hc : s'.code = s.code) (hv : s'.variables = s.variables)
    (he : ∀ e ∈ s'.equations, e ∈ s.equations) : St env X sv ins sp V M s' :=
  (hI.sub s'.equations fun e h => ⟨e, he e h, rfl, rfl⟩).congr hc rfl hv

/-- **Reloading** keeps the invariant; a spilled value is replaced by a variable whose bound fits
it. -/
theorem reload_st {M : Nat → typ} {v u : Nat} {s s' : SpillState}
    (h : (reloadValue sp v).run s = .ok (u, s'))
    (hG : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables) (hI : St env X sv ins sp V M s) :
    St env X sv ins sp V M s' ∧ Ext s s' ∧ (sp.contains v = false → u = v) ∧
      (sp.contains v = true → subtype (M u) (own X v) = true) := by
  rcases run_reload' (sp := sp) h with ⟨hc, rfl, rfl⟩ | ⟨hc, e, he, hev, rfl, hcd, heq, hvr⟩ |
      ⟨hc, info, hinfo, rfl, hvr, hcd, heq⟩
  · exact ⟨hI, Ext.refl _, fun _ => rfl, (fun h => by rw [hc] at h; cases h)⟩
  · have hext : Ext s s' := Ext.of_code hvr [] (by rw [hcd]; simp)
    refine ⟨⟨by rw [hcd]; exact hI.good, by rw [heq]; exact hI.eqs, hI.slot,
      by rw [hvr]; exact hI.fresh, hI.spown, by rw [hvr]; exact hI.size,
      by rw [heq, hvr]; exact hI.eqlt⟩, hext,
      (fun h => by rw [hc] at h; cases h), fun _ => ?_⟩
    rw [← hev]; exact hI.eqs e he
  · have hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix (s.variables.push { type := info.type }) X.variables := by
      rw [← hvr]; exact hG
    obtain ⟨ho, hm⟩ := fresh_own hinfo hP
    have hMt : M s.variables.size = own X s.variables.size := hI.fresh _ (Nat.le_refl _) hm
    have hMv : M v = own X v := hI.spown v hc
    have hext : Ext s s' := ⟨by rw [hvr]; exact prefix_push _ _, [.reload v s.variables.size],
      by rw [hcd]; simp⟩
    refine ⟨⟨?_, ?_, hI.slot, fun w hw => hI.fresh w (by rw [hvr] at hw; simp at hw; omega),
      hI.spown, by rw [hvr]; simp; exact Nat.le_succ_of_le hI.size, ?_⟩, hext,
      (fun h => by rw [hc] at h; cases h), fun _ => by rw [hMt, ho]; exact subtype_refl _⟩
    · rw [hcd, Array.toList_push]
      exact good_mv (.inr (.inl rfl)) hI.good hI.slot (by rw [hMv, hMt, ho]; exact subtype_refl _)
    · rw [heq]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp only; rw [hMt, ho]; exact subtype_refl _
      · exact hI.eqs e he
    · rw [heq, hvr]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp
      · have := hI.eqlt e he; simp; omega

theorem reload_ext {v u : Nat} {s s' : SpillState}
    (h : (reloadValue sp v).run s = .ok (u, s')) : Ext s s' := by
  rcases run_reload' (sp := sp) h with ⟨-, rfl, rfl⟩ | ⟨-, e, -, -, rfl, hcd, -, hvr⟩ |
      ⟨-, info, -, rfl, hvr, hcd, -⟩
  · exact Ext.refl _
  · exact Ext.of_code hvr [] (by rw [hcd]; simp)
  · exact ⟨by rw [hvr]; exact prefix_push _ _, [.reload v s.variables.size], by rw [hcd]; simp⟩

theorem reloads_ext :
    ∀ (vs : List Nat) {s s' : SpillState} {us : List Nat},
      (vs.mapM (reloadValue sp)).run s = .ok (us, s') → Ext s s'
  | [], s, s', us, h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact Ext.refl _
  | v :: vs, s, s', us, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reload_ext h1).trans (reloads_ext vs h2)



/-! ### Reload runs -/

/-- A fresh reload equation: its temporary is new, of its value's own type. -/
def FE (X : XFunction) (V : Nat) (e : Equation) : Prop :=
  V ≤ e.temporary ∧ own X e.temporary = own X e.value

/-- What a run of reloads does: extend the state, keep the invariant, and add fresh equations
only. -/
def RL (env : RTLtyping.regenv) (X : XFunction) (sv : Nat → Bool) (ins : RTL.instruction)
    (sp : IndexSet) (V : Nat) (s s' : SpillState) : Prop :=
  Ext s s' ∧ (CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables → (∀ M, St env X sv ins sp V M s → St env X sv ins sp V M s') ∧
    (V ≤ s.variables.size → ∀ e ∈ s'.equations, e ∈ s.equations ∨
      (FE X V e ∧ s.variables.size ≤ e.temporary)))

theorem RL.refl (s : SpillState) : RL env X sv ins sp V s s :=
  ⟨Ext.refl _, fun _ => ⟨fun _ h => h, fun _ e he => .inl he⟩⟩

theorem Ext.size {s s' : SpillState} (h : Ext s s') : s.variables.size ≤ s'.variables.size :=
  h.1.1

theorem RL.trans {s1 s2 s3 : SpillState} (h1 : RL env X sv ins sp V s1 s2)
    (h2 : RL env X sv ins sp V s2 s3) : RL env X sv ins sp V s1 s3 := by
  refine ⟨h1.1.trans h2.1, fun hG => ?_⟩
  have hG2 := h2.1.1.trans hG
  refine ⟨fun M hI => (h2.2 hG).1 M ((h1.2 hG2).1 M hI), fun hV e he => ?_⟩
  rcases (h2.2 hG).2 (Nat.le_trans hV h1.1.size) e he with he | ⟨he, hs⟩
  · exact (h1.2 hG2).2 hV e he
  · exact .inr ⟨he, Nat.le_trans h1.1.size hs⟩

theorem reload_rl {v u : Nat} {s s' : SpillState}
    (h : (reloadValue sp v).run s = .ok (u, s')) : RL env X sv ins sp V s s' := by
  refine ⟨reload_ext h, fun hG => ⟨fun M hI => (reload_st h hG hI).1, fun hV e he => ?_⟩⟩
  rcases run_reload' (sp := sp) h with ⟨-, rfl, rfl⟩ | ⟨-, e', -, -, rfl, -, heq, -⟩ |
      ⟨-, info, hinfo, rfl, hvr, -, heq⟩
  · exact .inl he
  · rw [heq] at he; exact .inl he
  · rw [heq] at he
    rcases List.mem_cons.1 he with rfl | he
    · have hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix
          (s.variables.push { type := info.type }) X.variables := by rw [← hvr]; exact hG
      exact .inr ⟨⟨hV, (fresh_own hinfo hP).1⟩, Nat.le_refl _⟩
    · exact .inl he

theorem reloads_rl :
    ∀ (vs : List Nat) {s s' : SpillState} {us : List Nat},
      (vs.mapM (reloadValue sp)).run s = .ok (us, s') → RL env X sv ins sp V s s'
  | [], s, s', us, h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact RL.refl _
  | v :: vs, s, s', us, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reload_rl h1).trans (reloads_rl vs h2)

theorem reloadBuiltin_rl :
    ∀ (a : builtin_arg Nat) {s s' : SpillState} {a' : builtin_arg Nat},
      (reloadBuiltin sp a).run s = .ok (a', s') → RL env X sv ins sp V s s'
  | .BA x, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reload_rl h1
  | .BA_splitlong hi lo, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reloadBuiltin_rl hi h1).trans (reloadBuiltin_rl lo h2)
  | .BA_addptr hi lo, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reloadBuiltin_rl hi h1).trans (reloadBuiltin_rl lo h2)
  | .BA_int _, s, s', a', h | .BA_long _, s, s', a', h
  | .BA_float _, s, s', a', h | .BA_single _, s, s', a', h
  | .BA_loadstack _ _, s, s', a', h | .BA_addrstack _, s, s', a', h
  | .BA_loadglobal _ _ _, s, s', a', h | .BA_addrglobal _ _, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact RL.refl _

theorem reloadBuiltins_rl :
    ∀ (as : List (builtin_arg Nat)) {s s' : SpillState} {as' : List (builtin_arg Nat)},
      (as.mapM (reloadBuiltin sp)).run s = .ok (as', s') → RL env X sv ins sp V s s'
  | [], s, s', as', h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact RL.refl _
  | a :: as, s, s', as', h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reloadBuiltin_rl a h1).trans (reloadBuiltins_rl as h2)

/-- Through a run of reloads, a property of the equations that fresh equations have. -/
theorem RL.apply {s s' : SpillState} (h : RL env X sv ins sp V s s') (hG : Guard X sv s')
    {M : Nat → typ} (hI : St env X sv ins sp V M s) {P : Equation → Prop}
    (hP : ∀ e, FE X V e → P e) (hE : ∀ e ∈ s.equations, P e) :
    St env X sv ins sp V M s' ∧ ∀ e ∈ s'.equations, P e := by
  refine ⟨(h.2 hG.1).1 M hI, fun e he => ?_⟩
  rcases (h.2 hG.1).2 hI.size e he with he | he
  · exact hE e he
  · exact hP e he.1

theorem ext_spill {age : Nat} {y : XInstruction} {s s' : SpillState}
    (h : (spillInstruction sp age y).run s = .ok ((), s')) : Ext s s' := by
  have h1 := (XTLFixed.pres_unfold.1 (XTLFixed.pres_spillInstruction s.variables sp age y)) s (XTLFixed.Ext.refl _) () s' h
  obtain ⟨o, ho⟩ := StartChainsProof.ext_spillInstruction sp age y s () s' h
  exact ⟨⟨h1.1, fun i hi => h1.2.1 i hi⟩, o, ho⟩

theorem ext_unfixed {age : Nat} {y : XInstruction} {s s' : SpillState}
    (h : (spillInstruction sp age y).run s = .ok ((), s')) :
    ∀ i x, s.variables.size ≤ i → s'.variables[i]? = some x → x.fixed = none :=
  ((XTLFixed.pres_unfold.1 (XTLFixed.pres_spillInstruction s.variables sp age y)) s (XTLFixed.Ext.refl _) () s' h).2.2

/-! ### Steps for one instruction -/

/-- The facts about slots, spilled variables and machine registers the spill rounds use. -/
structure Ctx (X : XFunction) (sv : Nat → Bool) (sp : IndexSet) (V : Nat) : Prop where
  hsv : ∀ z, sv z = true → mach X z = false
  hsp : ∀ z, sp.contains z = true → mach X z = false
  hspV : ∀ z, sp.contains z = true → z < V
  hmV : ∀ w, mach X w = true → w < V

/-- An equation at the boundary of an instruction: a temporary of the round, of a type within
its value's. -/
def EO (X : XFunction) (V : Nat) (e : Equation) : Prop :=
  V ≤ e.temporary ∧ subtype (own X e.temporary) (own X e.value) = true

theorem eo_of_fe {e : Equation} (h : FE X V e) : EO X V e :=
  ⟨h.1, by rw [h.2]; exact subtype_refl _⟩

theorem mOwn_mStep {M : Nat → typ} (hM : MOwn X M) (y : XInstruction) :
    MOwn X (mStep env X ins M y) := fun w hw => by
  unfold mStep; rw [hw]; exact hM w hw

theorem Ctx.not_mach {C : Ctx X sv sp V} {w : Nat} (hw : V ≤ w) : mach X w = false := by
  cases h : mach X w
  · rfl
  · have := C.hmV w h; omega

/-- **Emitting an instruction agreeing with the original one**, from a boundary state. -/
theorem St.agree (C : Ctx X sv sp V) {Mo : Nat → typ} {s : SpillState} {y y' : XInstruction}
    (hI : St env X sv ins sp V Mo s) (hMo : MOwn X Mo) (hE : ∀ e ∈ s.equations, V ≤ e.temporary)
    (hty : TyOK env X ins Mo y) (hno : NoOther y) (ha : Agree y y') :
    St env X sv ins sp V (mStep env X ins Mo y) { s with code := s.code.push y' } := by
  refine hI.emit (ha.noOther hno) (fun z hz hk => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · have h := hty z (C.hsv z hz)
    unfold tgt at h
    rw [ha.1] at hk
    rw [ite_eq_right hk] at h
    rw [ha.2.1]; exact h
  · rw [ha.tgt]
    unfold mStep
    cases hm : mach X w
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hMo w hm]; exact hty w hm
    · simp only [↓reduceIte]; exact subtype_refl _
  · have hm : mach X w = true := by
      cases hm : mach X w
      · unfold mStep at hw; rw [hm] at hw; exact absurd rfl hw
      · rfl
    have hwV := C.hmV w hm
    refine ⟨?_, ?_, Nat.lt_of_lt_of_le hwV hI.size, fun e he h => ?_⟩
    · cases h : sv w
      · rfl
      · rw [C.hsv w h] at hm; cases hm
    · cases h : sp.contains w
      · rfl
      · rw [C.hsp w h] at hm; cases hm
    · have := hE e he; omega

/-- **Closing an instruction**: relaxing to the boundary bound. -/
theorem St.fin (C : Ctx X sv sp V) {M M' : Nat → typ} {s : SpillState}
    (hI : St env X sv ins sp V M s) (hM' : MOwn X M') (hE : ∀ e ∈ s.equations, EO X V e)
    (h : ∀ w, subtype (M w) (M' w) = true) : St env X sv ins sp V M' s :=
  hI.relax h (fun z hz => hM' z (C.hsv z hz)) (fun w _ hm => hM' w hm)
    (fun v hv => hM' v (C.hsp v hv)) fun e he => by
      rw [hM' _ (C.not_mach (hE e he).1)]; exact (hE e he).2

/-- An instruction defining exactly `d`, with a key, reading no flows. -/
def KeyLike (y : XInstruction) (d : Nat) : Prop :=
  keyDest y = some d ∧ (∀ w, flowSrc y w = w) ∧ moveLike y = false ∧ xtlDefs y = [d]

theorem KeyLike.agree {y y' : XInstruction} {d : Nat} (h : KeyLike y d) (h' : KeyLike y' d) :
    Agree y y' :=
  ⟨by rw [h.1, h'.1], fun w => by rw [h.2.1, h'.2.1], by rw [h.2.2.1, h'.2.2.1],
    by rw [h.2.2.2, h'.2.2.2]⟩

theorem KeyLike.noOther {y : XInstruction} {d : Nat} (h : KeyLike y d) : NoOther y := by
  intro w hw
  unfold otherDef
  rw [h.2.2.1, h.2.2.2]
  simp only [Bool.not_false, Bool.true_and, List.contains_cons, List.contains_nil,
    Bool.or_false, beq_eq_false_iff_ne, ne_eq]
  intro e; subst e; exact hw h.1

theorem KeyLike.tgt {y : XInstruction} {d : Nat} (h : KeyLike y d) (M : Nat → typ) (w : Nat) :
    tgt env X ins M y w = if w = d then keyT env X ins w else M w := by
  unfold SlotFlowProof.tgt
  rw [h.1, h.2.1]
  by_cases hw : w = d
  · subst hw; simp
  · rw [ite_eq_right (by intro e; exact hw (Option.some.inj e).symm), ite_eq_right hw]

theorem keyT_congr {a b : Nat} (h : own X a = own X b) : keyT env X ins a = keyT env X ins b := by
  unfold keyT; split <;> simp_all

theorem guard_key {s : SpillState} {y : XInstruction} {o : List XInstruction} {d : Nat}
    (hG : Guard X sv s) (hc : s.code.toList = o) (hy : y ∈ o) (hk : keyDest y = some d) :
    sv d = false := hG.2 y (by rw [hc]; exact hy) d hk

theorem save_ext {s s2 s3 : SpillState} {mk : Nat → XInstruction} {r : Nat}
    {p : Nat × List XInstruction}
    (hs : (saveValue sp r).run s = .ok (p, s2))
    (he : (emitSpill (mk p.1) >>= fun _ => p.2.forM emitSpill).run s2 = .ok ((), s3)) :
    Ext s s3 := by
  obtain ⟨_, s4, h4, he⟩ := run_bind he
  have := run_emit h4; subst this
  obtain ⟨hc, hv⟩ := run_forM_emit _ he
  unfold saveValue at hs
  obtain ⟨_, s1, h1, hs⟩ := run_bind hs
  have := run_kill h1; subst this
  by_cases hc' : sp.contains r
  · simp only [hc', Bool.not_true, Bool.false_eq_true, ite_false] at hs
    obtain ⟨T, s5, h5, hs⟩ := run_bind hs
    obtain ⟨info, -, rfl, rfl⟩ := run_spillTemp h5
    obtain ⟨_, s6, h6, hs⟩ := run_bind hs
    have := run_remember h6; subst this
    obtain ⟨rfl, rfl⟩ := run_pure hs
    exact ⟨by rw [hv]; exact prefix_push _ _, [mk s.variables.size, .spill s.variables.size r], by rw [hc]; simp⟩
  · simp only [hc', Bool.not_false, ite_true] at hs
    obtain ⟨rfl, rfl⟩ := run_pure hs
    exact ⟨by rw [hv]; exact EntryBlockProof.Prefix.refl _, [mk r], by rw [hc]; simp⟩

/-- **Saving a key result**: `saveValue` then the instruction with the saved destination and
its spill. -/
theorem save_key (C : Ctx X sv sp V) {Mo : Nat → typ} {s s2 s3 : SpillState}
    {y : XInstruction} {mk : Nat → XInstruction} {r : Nat} {p : Nat × List XInstruction}
    (hI : St env X sv ins sp V Mo s) (hMo : MOwn X Mo) (hE : ∀ e ∈ s.equations, EO X V e)
    (hty : TyOK env X ins Mo y) (hk : KeyLike y r) (hmk : ∀ d, KeyLike (mk d) d) (hr : r < V)
    (hs : (saveValue sp r).run s = .ok (p, s2))
    (he : (emitSpill (mk p.1) >>= fun _ => p.2.forM emitSpill).run s2 = .ok ((), s3))
    (hG : Guard X sv s3) :
    St env X sv ins sp V (mStep env X ins Mo y) s3 ∧ (∀ e ∈ s3.equations, EO X V e) ∧
      Ext s s3 := by
  unfold saveValue at hs
  obtain ⟨_, s1, h1, hs⟩ := run_bind hs
  have := run_kill h1; subst this
  have hIk := hI.kill r
  have hEk : ∀ e ∈ killEquation r s.equations, EO X V e :=
    fun e he => hE e (OperandChainsProof.mem_killEquation he).1
  obtain ⟨_, s4, h4, he⟩ := run_bind he
  have := run_emit h4; subst this
  by_cases hc : sp.contains r
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at hs
    obtain ⟨T, s5, h5, hs⟩ := run_bind hs
    obtain ⟨info, hinfo, rfl, rfl⟩ := run_spillTemp h5
    dsimp only at hinfo
    obtain ⟨_, s6, h6, hs⟩ := run_bind hs
    have := run_remember h6; subst this
    obtain ⟨rfl, rfl⟩ := run_pure hs
    simp only [List.forM_cons, List.forM_nil] at he
    obtain ⟨_, s7, h7, he⟩ := run_bind he
    have := run_emit h7; subst this
    obtain ⟨-, rfl⟩ := run_pure he
    simp only [Array.toList_push] at hG
    have hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix
        (s.variables.push { type := info.type }) X.variables := hG.1
    obtain ⟨hoT, hmT⟩ := fresh_own hinfo hP
    have hTV : V ≤ s.variables.size := hI.size
    have hrT : r ≠ s.variables.size := by omega
    have hsvT : sv s.variables.size = false :=
      guard_key hG rfl (by simp) (hmk _).1
    have hrm : mach X r = false := C.hsp r hc
    have hkr : subtype (keyT env X ins r) (own X r) = true := by
      have := hty r hrm; rw [hk.tgt] at this; simpa using this
    let T := s.variables.size
    let M1 : Nat → typ := fun w => if w = T then keyT env X ins T else Mo w
    have hkT : keyT env X ins T = keyT env X ins r := keyT_congr hoT
    have e1 : M1 T = keyT env X ins T := by simp [M1]
    have e2 : M1 r = Mo r := by simp [M1, T, hrT]
    have hA := (hIk.pushVar { type := info.type }).emit (y := mk T) (M' := M1)
      (hmk T).noOther (fun z hz hkz => by rw [(hmk T).2.1, hI.slot z hz]; exact subtype_refl _)
      (fun w _ => by rw [(hmk T).tgt]; simp only [M1]; by_cases hw : w = T <;> simp [hw, subtype_refl])
      (fun w hw => by
        simp only [M1] at hw
        split at hw
        · rename_i e; subst e
          refine ⟨hsvT, ?_, by simp [T], fun e he h => ?_⟩
          · cases h : sp.contains s.variables.size
            · rfl
            · have := C.hspV _ h; omega
          · have := hI.eqlt e (OperandChainsProof.mem_killEquation he).1; omega
        · exact absurd rfl hw)
    have hB := hA.emit (y := .spill T r) (M' := M1) (noOther_mv (.inr (.inr rfl)))
      (fun z hz hkz => by
        simp only [flowSrc]
        split
        · rename_i e; subst z
          simp only [M1, ite_true]; rw [hkT]; exact hkr
        · rename_i hzr
          have hzT : z ≠ T := by intro e; subst e; rw [hsvT] at hz; cases hz
          simp only [M1, hzT, ite_false]; rw [hI.slot z hz]; exact subtype_refl _)
      (fun w _ => by
        rw [tgt_mv (.inr (.inr rfl))]
        split
        · rename_i e; subst w
          rw [e1, e2, hkT, hMo r hrm]; exact hkr
        · exact subtype_refl _)
      (fun w hw => absurd rfl hw)
    have hC := hB.setEqs ({ value := r, temporary := T } :: killEquation r s.equations)
      (fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · simp only [M1, ite_true]; rw [hkT]; exact ⟨hkr, by simp [T]⟩
        · exact ⟨hB.eqs e he, hB.eqlt e he⟩)
    have hE3 : ∀ e ∈ { value := r, temporary := T } :: killEquation r s.equations, EO X V e := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hTV, by simp only [T]; rw [hoT]; exact subtype_refl _⟩
      · exact hEk e he
    refine ⟨St.fin C (hC.congr rfl rfl rfl) (mOwn_mStep hMo y) hE3 fun w => ?_, hE3,
      ⟨prefix_push _ _, [mk T, .spill T r], by simp [T]⟩⟩
    simp only [M1]
    by_cases hwT : w = T
    · rw [ite_eq_left hwT, hwT, hkT, mOwn_mStep hMo y _ hmT, hoT]; exact hkr
    · rw [ite_eq_right hwT]
      unfold mStep
      by_cases hm : mach X w = true
      · rw [ite_eq_left hm, hk.tgt]
        have hwr : w ≠ r := by intro e; subst e; rw [hrm] at hm; cases hm
        rw [ite_eq_right hwr]; exact subtype_refl _
      · rw [ite_eq_right hm]; exact subtype_refl _
  · simp only [hc, Bool.not_false, ite_true] at hs
    obtain ⟨rfl, rfl⟩ := run_pure hs
    simp only [List.forM_nil] at he
    obtain ⟨-, rfl⟩ := run_pure he
    refine ⟨hIk.agree C hMo (fun e he => (hEk e he).1) hty hk.noOther (hk.agree (hmk r)),
      hEk, Ext.of_code rfl [mk r] (by simp)⟩

/-- The bound after an instruction that changes no machine register's bound covers `Mo`. -/
theorem le_mStep {Mo : Nat → typ} {y : XInstruction}
    (h : ∀ w, mach X w = true → tgt env X ins Mo y w = Mo w) (w : Nat) :
    subtype (Mo w) (mStep env X ins Mo y w) = true := by
  unfold mStep
  by_cases hm : mach X w = true
  · rw [ite_eq_left hm, h w hm]; exact subtype_refl _
  · rw [ite_eq_right hm]; exact subtype_refl _

/-- A bound updated at `d` covered by the key `d` receives. -/
theorem upd_le_mStep {Mo : Nat → typ} {y : XInstruction} {r : Nat} (hMo : MOwn X Mo)
    (hk : KeyLike y r) (hty : TyOK env X ins Mo y) (w : Nat) :
    subtype ((fun w => if w = r then keyT env X ins r else Mo w) w)
      (mStep env X ins Mo y w) = true := by
  simp only
  unfold mStep
  by_cases hm : mach X w = true
  · rw [ite_eq_left hm, hk.tgt]
    by_cases hw : w = r
    · subst hw; simp [subtype_refl]
    · simp [hw, subtype_refl]
  · rw [ite_eq_right hm]
    by_cases hw : w = r
    · subst hw
      have h := hty w (by simpa using hm)
      rw [hk.tgt] at h
      simp only [ite_true] at h ⊢
      rw [hMo w (by simpa using hm)]; exact h
    · simp [hw, subtype_refl]

/-- The operand a spilled value reloads into. -/
theorem reload_u {v u : Nat} {s s' : SpillState} (h : (reloadValue sp v).run s = .ok (u, s'))
    (hc : sp.contains v = true)
    (hG : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables) :
    (∃ e ∈ s.equations, e.value = v ∧ e.temporary = u) ∨
      (u = s.variables.size ∧ own X u = own X v ∧ s'.variables.size = s.variables.size + 1) := by
  rcases run_reload' (sp := sp) h with ⟨hc', -, -⟩ | ⟨-, e, he, hev, rfl, -, -, -⟩ |
      ⟨-, info, hinfo, rfl, hvr, -, -⟩
  · rw [hc] at hc'; cases hc'
  · exact .inl ⟨e, he, hev, rfl⟩
  · have hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix
        (s.variables.push { type := info.type }) X.variables := by rw [← hvr]; exact hG
    exact .inr ⟨rfl, (fresh_own hinfo hP).1, by rw [hvr]; simp⟩

/-- **Spilling from a temporary holding a key**: emit the spill and record the equation. -/
theorem fin_spillT (C : Ctx X sv sp V) {Mo M1 : Nat → typ} {sb : SpillState} {y : XInstruction}
    {r T : Nat} (hM1 : ∀ w, M1 w = if w = T then keyT env X ins T else Mo w)
    (hI : St env X sv ins sp V M1 sb)
    (hMo : MOwn X Mo) (hE : ∀ e ∈ sb.equations, EO X V e)
    (hty : TyOK env X ins Mo y) (hk : KeyLike y r) (hc : sp.contains r = true)
    (hoT : own X T = own X r) (hmT : mach X T = false) (hTV : V ≤ T)
    (hTs : T < sb.variables.size) (hsvT : sv T = false) (E' : List Equation)
    (hE' : ∀ e ∈ E', (e.value = r ∧ e.temporary = T) ∨ e ∈ sb.equations) :
    St env X sv ins sp V (mStep env X ins Mo y)
        { sb with code := sb.code.push (.spill T r), equations := E' } ∧
      ∀ e ∈ E', EO X V e := by
  have hrm : mach X r = false := C.hsp r hc
  have hrT : r ≠ T := by have := C.hspV r hc; omega
  have hkr : subtype (keyT env X ins r) (own X r) = true := by
    have := hty r hrm; rw [hk.tgt] at this; simpa using this
  have hkT : keyT env X ins T = keyT env X ins r := keyT_congr hoT
  have e1 : M1 T = keyT env X ins T := by rw [hM1]; simp
  have e2 : M1 r = Mo r := by rw [hM1]; simp [hrT]
  have hB := hI.emit (y := .spill T r) (M' := M1) (noOther_mv (.inr (.inr rfl)))
    (fun z hz hkz => by
      simp only [flowSrc]
      split
      · rename_i e; subst z
        rw [e1, hkT]; exact hkr
      · rw [hI.slot z hz]; exact subtype_refl _)
    (fun w _ => by
      rw [tgt_mv (.inr (.inr rfl))]
      split
      · rename_i e; subst w
        rw [e1, e2, hkT, hMo r hrm]; exact hkr
      · exact subtype_refl _)
    (fun w hw => absurd rfl hw)
  have hEE : ∀ e ∈ E', EO X V e := by
    intro e he
    rcases hE' e he with ⟨h1, h2⟩ | he
    · exact ⟨h2 ▸ hTV, by rw [h1, h2, hoT]; exact subtype_refl _⟩
    · exact hE e he
  have hC := hB.setEqs E' (fun e he => by
    rcases hE' e he with ⟨h1, h2⟩ | he
    · rw [h1, h2, e1, hkT]; exact ⟨hkr, by simp; omega⟩
    · exact ⟨hB.eqs e he, hB.eqlt e he⟩)
  refine ⟨St.fin C hC (mOwn_mStep hMo y) hEE fun w => ?_, hEE⟩
  rw [hM1]
  by_cases hwT : w = T
  · rw [ite_eq_left hwT, hwT, hkT, mOwn_mStep hMo y _ hmT, hoT]; exact hkr
  · rw [ite_eq_right hwT]
    unfold mStep
    by_cases hm : mach X w = true
    · rw [ite_eq_left hm, hk.tgt]
      have hwr : w ≠ r := by intro e; subst e; rw [hrm] at hm; cases hm
      rw [ite_eq_right hwr]; exact subtype_refl _
    · rw [ite_eq_right hm]; exact subtype_refl _

theorem agree_call (sg : signature) (t t' : Sum Nat ident) (args res : List Nat) :
    Agree (.call sg t args res) (.call sg t' args res) := by
  refine ⟨?_, fun _ => rfl, rfl, rfl⟩
  cases res with
  | nil => rfl
  | cons a l => cases l <;> rfl

theorem agree_tailcall (sg : signature) (t t' : Sum Nat ident) (args : List Nat) :
    Agree (.tailcall sg t args) (.tailcall sg t' args) := ⟨rfl, fun _ => rfl, rfl, rfl⟩

theorem guard_of {s s' : SpillState} (hG : Guard X sv s')
    (hv : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s.variables s'.variables)
    (o : List XInstruction) (hc : s'.code.toList = s.code.toList ++ o) : Guard X sv s :=
  Ext.guard ⟨hv, o, hc⟩ hG

theorem noOther_eqs {s : SpillState} (hE : ∀ e ∈ s.equations, EO X V e) :
    ∀ e ∈ s.equations, V ≤ e.temporary := fun e he => (hE e he).1

theorem mem_kill_intro {d : Nat} {E : List Equation} {e : Equation} (he : e ∈ E)
    (h1 : e.value ≠ d) (h2 : e.temporary ≠ d) : e ∈ killEquation d E := by
  simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨he, h1, h2⟩

/-- A builtin result `saveBuiltin` handles as one value: a register or none. -/
def SimpleR (r : builtin_res Nat) : Prop := (∃ v, r = .BR v) ∨ r = .BR_none

theorem bsave_ext {s s2 s3 : SpillState} {e : external_function} {us : List (builtin_arg Nat)}
    {res r' : builtin_res Nat} {after : List XInstruction} (hres : SimpleR res)
    (hs : (saveBuiltin sp res).run s = .ok ((r', after), s2))
    (he : (emitSpill (.builtin e us r') >>= fun _ => after.forM emitSpill).run s2 = .ok ((), s3)) :
    Ext s s3 := by
  rcases hres with ⟨v, rfl⟩ | rfl
  · unfold saveBuiltin at hs
    obtain ⟨q, s4, h4, hs⟩ := run_bind hs
    obtain ⟨hq, rfl⟩ := run_pure hs
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact save_ext (mk := fun d => .builtin e us (.BR d)) h4 he
  · unfold saveBuiltin at hs
    obtain ⟨hq, rfl⟩ := run_pure hs
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨_, s4, h4, he⟩ := run_bind he
    have := run_emit h4; subst this
    obtain ⟨-, rfl⟩ := run_pure he
    exact Ext.of_code rfl [.builtin e us .BR_none] (by simp)

theorem bsave (C : Ctx X sv sp V) {Mo : Nat → typ} {s s2 s3 : SpillState}
    {e : external_function} {args us : List (builtin_arg Nat)}
    {res r' : builtin_res Nat} {after : List XInstruction} (hres : SimpleR res)
    (hI : St env X sv ins sp V Mo s) (hMo : MOwn X Mo) (hE : ∀ e ∈ s.equations, EO X V e)
    (hty : TyOK env X ins Mo (.builtin e args res)) (hno : NoOther (.builtin e args res))
    (hdV : ∀ w ∈ xtlDefs (.builtin e args res), w < V)
    (hs : (saveBuiltin sp res).run s = .ok ((r', after), s2))
    (he : (emitSpill (.builtin e us r') >>= fun _ => after.forM emitSpill).run s2 = .ok ((), s3))
    (hG : Guard X sv s3) :
    St env X sv ins sp V (mStep env X ins Mo (.builtin e args res)) s3 ∧
      ∀ e ∈ s3.equations, EO X V e := by
  rcases hres with ⟨v, rfl⟩ | rfl
  · unfold saveBuiltin at hs
    obtain ⟨q, s4, h4, hs⟩ := run_bind hs
    obtain ⟨hq, rfl⟩ := run_pure hs
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have := save_key C hI hMo hE hty (r := v) ⟨rfl, fun _ => rfl, rfl, rfl⟩
      (mk := fun d => .builtin e us (.BR d)) (fun d => ⟨rfl, fun _ => rfl, rfl, rfl⟩)
      (hdV v (by simp [xtlDefs, params_of_builtin_res])) h4 he hG
    exact ⟨this.1, this.2.1⟩
  · unfold saveBuiltin at hs
    obtain ⟨hq, rfl⟩ := run_pure hs
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨_, s4, h4, he⟩ := run_bind he
    have := run_emit h4; subst this
    obtain ⟨-, rfl⟩ := run_pure he
    exact ⟨hI.agree C hMo (noOther_eqs hE) hty hno ⟨rfl, fun _ => rfl, rfl, rfl⟩, hE⟩

/-- **One spill-round instruction** keeps the invariant, from boundary to boundary. -/
theorem spill_st (C : Ctx X sv sp V) {Mo : Nat → typ} {age : Nat} {s s' : SpillState}
    {y : XInstruction} (hI : St env X sv ins sp V Mo s) (hMo : MOwn X Mo)
    (hE : ∀ e ∈ s.equations, EO X V e) (hty : TyOK env X ins Mo y) (hno : NoOther y)
    (hdV : ∀ w ∈ xtlDefs y, w < V) (hres : ∀ e a r, y = .builtin e a r → SimpleR r)
    (h : (spillInstruction sp age y).run s = .ok ((), s')) (hG : Guard X sv s') :
    St env X sv ins sp V (mStep env X ins Mo y) s' ∧ ∀ e ∈ s'.equations, EO X V e := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hI1 : St env X sv ins sp V Mo s1 := by subst hs1; exact hI.trim 3 age
  have hE1 : ∀ e ∈ s1.equations, EO X V e := by
    subst hs1
    intro e he
    obtain ⟨e', he', h1, h2⟩ := KeyTypesEnd.trim_mem _ _ _ e he
    exact ⟨h2 ▸ (hE e' he').1, by rw [h1, h2]; exact (hE e' he').2⟩
  clear h1 hs1 hI hE
  have hE1' := noOther_eqs hE1
  cases y with
  | move a d =>
      dsimp only at h
      split at h
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        have := run_modify h2; subst this
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_modify h; subst this
        exact ⟨(hI1.clear.agree C hMo (fun e he => nomatch he) hty hno (Agree.refl _)).clear,
          fun e he => nomatch he⟩
      split at h
      · rename_i _ hcs
        simp only [Bool.and_eq_true] at hcs
        obtain ⟨u, s2, h2, h⟩ := run_bind h
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_kill h4; subst this
        have := run_remember h; subst this
        have hG2 : Guard X sv s2 := guard_of hG (EntryBlockProof.Prefix.refl _) [.spill u d]
          (by simp)
        obtain ⟨hI2, hE2⟩ := (reload_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) h2).apply hG2 hI1
          (P := EO X V) (fun e he => eo_of_fe he) hE1
        have hma : mach X a = false := C.hsp a hcs.1
        have hmd : mach X d = false := C.hsp d hcs.2
        have hum : V ≤ u ∧ subtype (own X u) (own X a) = true ∧ u < s2.variables.size := by
          rcases reload_u h2 hcs.1 hG2.1 with ⟨e, he, hev, rfl⟩ | ⟨rfl, ho, hsz⟩
          · refine ⟨(hE1 e he).1, hev ▸ (hE1 e he).2, ?_⟩
            have := hI1.eqlt e he
            have := (reload_ext h2).size
            omega
          · exact ⟨hI1.size, by rw [ho]; exact subtype_refl _, by omega⟩
        have hMu : Mo u = own X u := hMo u (C.not_mach hum.1)
        have had : subtype (own X a) (own X d) = true := by
          have := hty d hmd
          rw [tgt_mv (.inl rfl), ite_eq_left rfl, hMo a hma] at this; exact this
        have hud : subtype (Mo u) (own X d) = true := by
          rw [hMu]; exact subtype_trans hum.2.1 had
        have hA := hI2.emit (y := .spill u d) (M' := Mo) (noOther_mv (.inr (.inr rfl)))
          (fun z hz _ => by
            simp only [flowSrc]
            split
            · rename_i e; subst z; exact hud
            · rw [hI2.slot z hz]; exact subtype_refl _)
          (fun w _ => by
            rw [tgt_mv (.inr (.inr rfl))]
            split
            · rename_i e; subst w; rw [hMo d hmd]; exact hud
            · exact subtype_refl _)
          (fun w hw => absurd rfl hw)
        have hEE : ∀ e ∈ ({ value := d, temporary := u } : Equation) ::
            killEquation d s2.equations, EO X V e := by
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact ⟨hum.1, subtype_trans hum.2.1 had⟩
          · exact hE2 e (OperandChainsProof.mem_killEquation he).1
        have hB := (hA.kill d).setEqs (({ value := d, temporary := u } : Equation) ::
            killEquation d s2.equations) (fun e he => by
          rcases List.mem_cons.1 he with rfl | he
          · exact ⟨hud, by simp; exact hum.2.2⟩
          · have he' := (OperandChainsProof.mem_killEquation he).1
            exact ⟨hI2.eqs e he', by simp; exact hI2.eqlt e he'⟩)
        refine ⟨St.fin C hB (mOwn_mStep hMo _) hEE (le_mStep fun w hw => ?_), hEE⟩
        rw [tgt_mv (.inl rfl)]
        have : w ≠ d := by intro e; subst e; rw [hmd] at hw; cases hw
        rw [ite_eq_right this]
      · obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_kill h; subst this
        exact ⟨(hI1.agree C hMo hE1' hty hno (Agree.refl _)).kill d,
          fun e he => hE1 e (OperandChainsProof.mem_killEquation he).1⟩
  | parmove ss ds it ft =>
      dsimp only at h
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      obtain ⟨hc4, hv4, he4⟩ := run_forM_kill ds h
      have hA := hI1.agree C hMo hE1' hty hno (Agree.refl _)
      exact ⟨(hA.sub s'.equations fun e he => ⟨e, (he4 e he).1, rfl, rfl⟩).congr hc4 rfl hv4,
        fun e he => hE1 e (he4 e he).1⟩
  | reload a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | spill a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | op o args r =>
      dsimp only at h
      have hr : r < V := hdV r (by simp [xtlDefs])
      have hk : KeyLike (.op o args r) r := ⟨rfl, fun _ => rfl, rfl, rfl⟩
      have rl := fun {vs : List Nat} {sa sb : SpillState} {us : List Nat}
        (hh : (vs.mapM (reloadValue sp)).run sa = .ok (us, sb)) =>
        reloads_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) vs hh
      have gen : ((do
          let arguments ← args.mapM (reloadValue sp)
          let (result, after) ← saveValue sp r
          emitSpill (.op o arguments result)
          after.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s') →
          St env X sv ins sp V (mStep env X ins Mo (.op o args r)) s' ∧
            ∀ e ∈ s'.equations, EO X V e := by
        intro h
        obtain ⟨us, s2, h2, h⟩ := run_bind h
        obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
        have hG2 := (save_ext (mk := fun d => .op o us d) h3 h).guard hG
        obtain ⟨hI2, hE2⟩ := (rl h2).apply hG2 hI1 (P := EO X V) (fun e he => eo_of_fe he) hE1
        have := save_key C hI2 hMo hE2 hty hk (mk := fun d => .op o us d)
          (fun d => ⟨rfl, fun _ => rfl, rfl, rfl⟩) hr h3 h hG
        exact ⟨this.1, this.2.1⟩
      cases hta : twoAddress o
      · simp only [hta] at h
        exact gen h
      cases args with
      | nil => simp only [hta] at h; exact gen h
      | cons first rest =>
          simp only [hta] at h
          cases hcr : sp.contains r <;> cases hcf : sp.contains first <;>
            simp only [hcr, hcf] at h
          · -- neither spilled
            obtain ⟨us, s2, h2, h⟩ := run_bind h
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_kill h; subst this
            have hG2 : Guard X sv s2 := guard_of hG (EntryBlockProof.Prefix.refl _)
              [.op o (first :: us) r] (by simp)
            obtain ⟨hI2, hE2⟩ := (rl h2).apply hG2 hI1 (P := EO X V) (fun e he => eo_of_fe he) hE1
            exact ⟨(hI2.agree C hMo (noOther_eqs hE2) hty hno
              (hk.agree ⟨rfl, fun _ => rfl, rfl, rfl⟩)).kill r,
              fun e he => hE2 e (OperandChainsProof.mem_killEquation he).1⟩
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
            have hG5 : Guard X sv s5 := guard_of hG (EntryBlockProof.Prefix.refl _)
              [.op o (r :: us) r] (by simp)
            have hrl := rl h5
            have hsvr : sv r = false := hG.2 (.op o (r :: us) r) (by simp) r rfl
            have hmf : mach X first = false := C.hsp first hcf
            have hrs : r < s1.variables.size := Nat.lt_of_lt_of_le hr hI1.size
            let M1 : Nat → typ := fun w => if w = r then Mo first else Mo w
            have hA := (hI1.kill r).emit (y := .move first r) (M' := M1)
              (noOther_mv (.inl rfl))
              (fun z hz _ => by
                have hzr : z ≠ r := by intro e; subst e; rw [hsvr] at hz; cases hz
                simp only [flowSrc, hzr, ite_false]
                rw [hI1.slot z hz]; exact subtype_refl _)
              (fun w _ => by
                rw [tgt_mv (.inl rfl)]; simp only [M1]; split <;> exact subtype_refl _)
              (fun w hw => by
                simp only [M1] at hw
                split at hw
                · rename_i e; subst e
                  exact ⟨hsvr, hcr, hrs, fun e he => (OperandChainsProof.mem_killEquation he).2.2⟩
                · exact absurd rfl hw)
            have hB := hA.setEqs ({ value := first, temporary := r } ::
                killEquation r s1.equations) (fun e he => by
              rcases List.mem_cons.1 he with rfl | he
              · simp only [M1, ite_true]; rw [hMo first hmf]; exact ⟨subtype_refl _, hrs⟩
              · exact ⟨hA.eqs e he, hA.eqlt e he⟩)
            obtain ⟨hI5, hP5⟩ := hrl.apply hG5 (hB.congr rfl rfl rfl)
              (P := fun e => e.temporary = r ∨ EO X V e) (fun e he => .inr (eo_of_fe he))
              (fun e he => by
                rcases List.mem_cons.1 he with rfl | he
                · exact .inl rfl
                · exact .inr (hE1 e (OperandChainsProof.mem_killEquation he).1))
            let M2 : Nat → typ := fun w => if w = r then keyT env X ins r else Mo w
            have hk' : KeyLike (.op o (r :: us) r) r := ⟨rfl, fun _ => rfl, rfl, rfl⟩
            have hC := (hI5.kill r).emit (y := .op o (r :: us) r) (M' := M2) hk'.noOther
              (fun z hz _ => by rw [hk'.2.1, (hI5.kill r).slot z hz]; exact subtype_refl _)
              (fun w _ => by
                rw [hk'.tgt]; simp only [M2, M1]
                by_cases hw : w = r <;> simp [hw, subtype_refl])
              (fun w hw => by
                simp only [M2, M1] at hw
                by_cases hwr : w = r
                · subst hwr
                  exact ⟨hsvr, hcr, Nat.lt_of_lt_of_le hrs hrl.1.size,
                    fun e he => (OperandChainsProof.mem_killEquation he).2.2⟩
                · simp [hwr] at hw)
            have hEE : ∀ e ∈ killEquation r s5.equations, EO X V e := by
              intro e he
              obtain ⟨he, -, h2⟩ := OperandChainsProof.mem_killEquation he
              exact (hP5 e he).resolve_left h2
            exact ⟨St.fin C (hC.congr rfl rfl rfl) (mOwn_mStep hMo _) hEE
              (upd_le_mStep hMo hk hty), hEE⟩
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
            have hrl := rl h3
            have hG3 : Guard X sv s3 := guard_of hG (EntryBlockProof.Prefix.refl _)
              [.move first s1.variables.size, .op o (s1.variables.size :: us) s1.variables.size,
                .spill s1.variables.size r] (by simp)
            have hG2 := hrl.1.guard hG3
            obtain ⟨hoT, hmT⟩ := fresh_own hinfo hG2.1
            have hTV : V ≤ s1.variables.size := hI1.size
            have hsvT : sv s1.variables.size = false :=
              hG.2 (.op o (s1.variables.size :: us) s1.variables.size) (by simp) _ rfl
            obtain ⟨hI3, hE3⟩ := hrl.apply hG3 (hI1.pushVar { type := info.type })
              (P := EO X V) (fun e he => eo_of_fe he) hE1
            have hT3 : s1.variables.size < s3.variables.size := by
              have := hrl.1.size; simp at this; omega
            have hne : ∀ e ∈ s3.equations, e.temporary ≠ s1.variables.size := by
              intro e he
              rcases (hrl.2 hG3.1).2 (by simp; omega) e he with he | ⟨-, hs⟩
              · have := hI1.eqlt e he; omega
              · simp at hs; omega
            let T := s1.variables.size
            let M1 : Nat → typ := fun w => if w = T then Mo first else Mo w
            let M2 : Nat → typ := fun w => if w = T then keyT env X ins T else Mo w
            have hTsp : sp.contains T = false := by
              cases h : sp.contains T
              · rfl
              · have := C.hspV _ h; omega
            have hA := hI3.emit (y := .move first T) (M' := M1) (noOther_mv (.inl rfl))
              (fun z hz _ => by
                have hzT : z ≠ T := by intro e; subst e; rw [hsvT] at hz; cases hz
                simp only [flowSrc, hzT, ite_false]
                rw [hI3.slot z hz]; exact subtype_refl _)
              (fun w _ => by
                rw [tgt_mv (.inl rfl)]; simp only [M1]; split <;> exact subtype_refl _)
              (fun w hw => by
                simp only [M1] at hw
                split at hw
                · rename_i e; subst e
                  exact ⟨hsvT, hTsp, hT3, hne⟩
                · exact absurd rfl hw)
            have hk' : KeyLike (.op o (T :: us) T) T := ⟨rfl, fun _ => rfl, rfl, rfl⟩
            have hB := hA.emit (y := .op o (T :: us) T) (M' := M2) hk'.noOther
              (fun z hz _ => by rw [hk'.2.1, hA.slot z hz]; exact subtype_refl _)
              (fun w _ => by
                rw [hk'.tgt]; simp only [M2, M1]
                by_cases hw : w = T <;> simp [hw, subtype_refl])
              (fun w hw => by
                simp only [M2, M1] at hw
                by_cases hwT : w = T
                · subst hwT; exact ⟨hsvT, hTsp, by simpa using hT3, hne⟩
                · simp [hwT] at hw)
            have := fin_spillT C (fun w => rfl) hB hMo hE3 hty hk hcr hoT hmT hTV
              (by simpa using hT3) hsvT
              ({ value := r, temporary := T } :: killEquation r s3.equations) (fun e he => by
                rcases List.mem_cons.1 he with rfl | he
                · exact .inl ⟨rfl, rfl⟩
                · exact .inr (OperandChainsProof.mem_killEquation he).1)
            exact ⟨this.1.congr rfl rfl rfl, this.2⟩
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
            have hrl := rl h5
            have hG5 : Guard X sv s5 := guard_of hG (EntryBlockProof.Prefix.refl _)
              [.op o (s1.variables.size :: us) s1.variables.size, .spill s1.variables.size r]
              (by simp)
            have hG4 := hrl.1.guard hG5
            obtain ⟨hoT, hmT⟩ := fresh_own hinfo hG4.1
            have hTV : V ≤ s1.variables.size := hI1.size
            have hsvT : sv s1.variables.size = false :=
              hG.2 (.op o (s1.variables.size :: us) s1.variables.size) (by simp) _ rfl
            have hmf : mach X first = false := C.hsp first hcf
            let T := s1.variables.size
            let M1 : Nat → typ := fun w => if w = T then Mo first else Mo w
            let M2 : Nat → typ := fun w => if w = T then keyT env X ins T else Mo w
            have hTsp : sp.contains T = false := by
              cases h : sp.contains T
              · rfl
              · have := C.hspV _ h; omega
            have hI2 := hI1.pushVar { type := info.type }
            have hA := hI2.emit (y := .reload first T) (M' := M1) (noOther_mv (.inr (.inl rfl)))
              (fun z hz _ => by
                have hzT : z ≠ T := by intro e; subst e; rw [hsvT] at hz; cases hz
                simp only [flowSrc, hzT, ite_false]
                rw [hI2.slot z hz]; exact subtype_refl _)
              (fun w _ => by
                rw [tgt_mv (.inr (.inl rfl))]; simp only [M1]; split <;> exact subtype_refl _)
              (fun w hw => by
                simp only [M1] at hw
                split at hw
                · rename_i e; subst e
                  exact ⟨hsvT, hTsp, by simp [T], fun e he h => by
                    have := hI1.eqlt e he; simp [T] at h; omega⟩
                · exact absurd rfl hw)
            have hB := hA.setEqs ({ value := first, temporary := T } :: s1.equations)
              (fun e he => by
                rcases List.mem_cons.1 he with rfl | he
                · simp only [M1, ite_true]; rw [hMo first hmf]
                  exact ⟨subtype_refl _, by simp [T]⟩
                · exact ⟨hA.eqs e he, hA.eqlt e he⟩)
            obtain ⟨hI5, hP5⟩ := hrl.apply hG5 (hB.congr rfl rfl rfl)
              (P := fun e => e.temporary = T ∨ EO X V e) (fun e he => .inr (eo_of_fe he))
              (fun e he => by
                rcases List.mem_cons.1 he with rfl | he
                · exact .inl rfl
                · exact .inr (hE1 e he))
            have hT5 : T < s5.variables.size := by
              have := hrl.1.size; simp [T] at this ⊢; omega
            have hk' : KeyLike (.op o (T :: us) T) T := ⟨rfl, fun _ => rfl, rfl, rfl⟩
            have hC := (hI5.kill T).emit (y := .op o (T :: us) T) (M' := M2) hk'.noOther
              (fun z hz _ => by rw [hk'.2.1, (hI5.kill T).slot z hz]; exact subtype_refl _)
              (fun w _ => by
                rw [hk'.tgt]; simp only [M2, M1]
                by_cases hw : w = T <;> simp [hw, subtype_refl])
              (fun w hw => by
                simp only [M2, M1] at hw
                by_cases hwT : w = T
                · subst hwT
                  exact ⟨hsvT, hTsp, hT5, fun e he => (OperandChainsProof.mem_killEquation he).2.2⟩
                · simp [hwT] at hw)
            have hEk : ∀ e ∈ killEquation T s5.equations, EO X V e := by
              intro e he
              obtain ⟨he, -, h2⟩ := OperandChainsProof.mem_killEquation he
              exact (hP5 e he).resolve_left h2
            have := fin_spillT C (fun w => rfl) hC hMo hEk hty hk hcr hoT hmT hTV
              hT5 hsvT
              ({ value := r, temporary := T } ::
                killEquation T (killEquation r s5.equations)) (fun e he => by
                rcases List.mem_cons.1 he with rfl | he
                · exact .inl ⟨rfl, rfl⟩
                · obtain ⟨he1, hv1, ht1⟩ := OperandChainsProof.mem_killEquation he
                  exact .inr (mem_kill_intro (OperandChainsProof.mem_killEquation he1).1 hv1 ht1))
            exact ⟨this.1.congr rfl rfl rfl, this.2⟩
  | load c a args r =>
      dsimp only at h
      have hr : r < V := hdV r (by simp [xtlDefs])
      have hk : KeyLike (.load c a args r) r := ⟨rfl, fun _ => rfl, rfl, rfl⟩
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
      have hG2 := (save_ext (mk := fun d => .load c a us d) h3 h).guard hG
      obtain ⟨hI2, hE2⟩ := (reloads_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V)
        args h2).apply hG2 hI1 (P := EO X V) (fun e he => eo_of_fe he) hE1
      have := save_key C hI2 hMo hE2 hty hk (mk := fun d => .load c a us d)
        (fun d => ⟨rfl, fun _ => rfl, rfl, rfl⟩) hr h3 h hG
      exact ⟨this.1, this.2.1⟩
  | builtin e args r =>
      have hsr := hres e args r rfl
      have rlb := fun {as : List (builtin_arg Nat)} {sa sb : SpillState}
        {as' : List (builtin_arg Nat)} (hh : (as.mapM (reloadBuiltin sp)).run sa = .ok (as', sb)) =>
        reloadBuiltins_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) as hh
      -- the save, the builtin and its spills, from the state after the reloads
      have tail : ∀ {s2 s3 s4 s5 : SpillState} {us : List (builtin_arg Nat)}
          {q : builtin_res Nat × List XInstruction},
          St env X sv ins sp V Mo s2 → (∀ e ∈ s2.equations, EO X V e) →
          (saveBuiltin sp r).run s2 = .ok (q, s3) →
          (emitSpill (.builtin e us q.1)).run s3 = .ok ((), s4) →
          (q.2.forM emitSpill).run s4 = .ok ((), s5) → Guard X sv s5 →
          St env X sv ins sp V (mStep env X ins Mo (.builtin e args r)) s5 ∧
            ∀ e ∈ s5.equations, EO X V e := by
        intro s2 s3 s4 s5 us q hI2 hE2 h3 h4 h5 hG5
        have he : (emitSpill (.builtin e us q.1) >>= fun _ => q.2.forM emitSpill).run s3 =
            .ok ((), s5) := by rw [StateT.run_bind, h4]; exact h5
        exact bsave C hsr hI2 hMo hE2 hty hno hdV h3 he hG5
      have tailE : ∀ {s2 s3 s4 s5 : SpillState} {us : List (builtin_arg Nat)}
          {q : builtin_res Nat × List XInstruction},
          (saveBuiltin sp r).run s2 = .ok (q, s3) →
          (emitSpill (.builtin e us q.1)).run s3 = .ok ((), s4) →
          (q.2.forM emitSpill).run s4 = .ok ((), s5) → Ext s2 s5 := by
        intro s2 s3 s4 s5 us q h3 h4 h5
        have he : (emitSpill (.builtin e us q.1) >>= fun _ => q.2.forM emitSpill).run s3 =
            .ok ((), s5) := by rw [StateT.run_bind, h4]; exact h5
        exact bsave_ext hsr h3 he
      cases e
      all_goals simp only [clearsAroundBuiltin, Bool.false_eq_true, ↓reduceIte] at h
      all_goals first
        | (obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           exact tail hI1 hE1 h3 h4 h hG)
        | (obtain ⟨us, s2, h2, h⟩ := run_bind h
           obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           obtain ⟨_, s5, h5, h⟩ := run_bind h
           obtain ⟨-, rfl⟩ := run_pure h
           have hG2 := (tailE h3 h4 h5).guard hG
           obtain ⟨hI2, hE2⟩ := (rlb h2).apply hG2 hI1 (P := EO X V)
             (fun e he => eo_of_fe he) hE1
           exact tail hI2 hE2 h3 h4 h5 hG)
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           obtain ⟨hc', hv', hk'⟩ := run_forM_kill _ h1'
           obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           exact tail (hI1.shrink hc' hv' fun e he => (hk' e he).1)
             (fun e he => hE1 e (hk' e he).1) h3 h4 h hG)
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           have hs := run_modify h1'
           subst hs
           obtain ⟨us, s2, h2, h⟩ := run_bind h
           obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           obtain ⟨_, s5, h5, h⟩ := run_bind h
           have := run_modify h; subst this
           have hG5 : Guard X sv s5 := guard_of hG (EntryBlockProof.Prefix.refl _) [] (by simp)
           have hG2 := (tailE h3 h4 h5).guard hG5
           obtain ⟨hI2, hE2⟩ := (rlb h2).apply hG2 hI1.clear (P := EO X V)
             (fun e he => eo_of_fe he) (fun e he => nomatch he)
           exact ⟨(tail hI2 hE2 h3 h4 h5 hG5).1.clear, fun e he => nomatch he⟩)
  | store c a args src =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨u, s3, h3, h⟩ := run_bind h
      have := run_emit h; subst this
      have hG3 : Guard X sv s3 := guard_of hG (EntryBlockProof.Prefix.refl _) [.store c a us u]
        (by simp)
      have hrl := (reloads_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) args h2).trans (reload_rl h3)
      obtain ⟨hI3, hE3⟩ := hrl.apply hG3 hI1 (P := EO X V) (fun e he => eo_of_fe he) hE1
      exact ⟨hI3.agree C hMo (noOther_eqs hE3) hty hno ⟨rfl, fun _ => rfl, rfl, rfl⟩, hE3⟩
  | call sg tgt args res =>
      have hT : ∃ tgt' s2, St env X sv ins sp V Mo s2 ∧ (∀ e ∈ s2.equations, EO X V e) ∧
          (((emitSpill (.call sg tgt' args res)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        have hI0 := hI1.clear
        have hc0 : ∀ e ∈ ({ s1 with equations := [] } : SpillState).equations, EO X V e :=
          fun e he => nomatch he
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            obtain ⟨_, s3, h3, h4⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_modify h4; subst this
            have hG2 : Guard X sv s2 := guard_of hG (EntryBlockProof.Prefix.refl _)
              [.call sg (.inl u) args res] (by simp)
            obtain ⟨hI2, hE2⟩ := (reload_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) h2').apply hG2
              hI0 (P := EO X V) (fun e he => eo_of_fe he) hc0
            exact ⟨Sum.inl u, s2, hI2, hE2, h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, hI0, hc0, h⟩
      obtain ⟨tgt', s2, hI2, hE2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact ⟨(hI2.agree (y' := .call sg tgt' args res) C hMo (noOther_eqs hE2) hty hno (agree_call ..)).clear,
        fun e he => nomatch he⟩
  | tailcall sg tgt args =>
      have hT : ∃ tgt' s2, St env X sv ins sp V Mo s2 ∧ (∀ e ∈ s2.equations, EO X V e) ∧
          (((emitSpill (.tailcall sg tgt' args)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        have hI0 := hI1.clear
        have hc0 : ∀ e ∈ ({ s1 with equations := [] } : SpillState).equations, EO X V e :=
          fun e he => nomatch he
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            obtain ⟨_, s3, h3, h4⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_modify h4; subst this
            have hG2 : Guard X sv s2 := guard_of hG (EntryBlockProof.Prefix.refl _)
              [.tailcall sg (.inl u) args] (by simp)
            obtain ⟨hI2, hE2⟩ := (reload_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) h2').apply hG2
              hI0 (P := EO X V) (fun e he => eo_of_fe he) hc0
            exact ⟨Sum.inl u, s2, hI2, hE2, h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, hI0, hc0, h⟩
      obtain ⟨tgt', s2, hI2, hE2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact ⟨(hI2.agree (y' := .tailcall sg tgt' args) C hMo (noOther_eqs hE2) hty hno (agree_tailcall ..)).clear,
        fun e he => nomatch he⟩
  | cond c args s1' s2' =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      have := run_emit h; subst this
      have hG2 : Guard X sv s2 := guard_of hG (EntryBlockProof.Prefix.refl _)
        [.cond c us s1' s2'] (by simp)
      obtain ⟨hI2, hE2⟩ := (reloads_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) args h2).apply hG2
        hI1 (P := EO X V) (fun e he => eo_of_fe he) hE1
      exact ⟨hI2.agree C hMo (noOther_eqs hE2) hty hno ⟨rfl, fun _ => rfl, rfl, rfl⟩, hE2⟩
  | jumptable a tbl =>
      dsimp only at h
      obtain ⟨u, s2, h2, h⟩ := run_bind h
      have := run_emit h; subst this
      have hG2 : Guard X sv s2 := guard_of hG (EntryBlockProof.Prefix.refl _)
        [.jumptable u tbl] (by simp)
      obtain ⟨hI2, hE2⟩ := (reload_rl (env := env) (X := X) (sv := sv) (ins := ins) (V := V) h2).apply hG2
        hI1 (P := EO X V) (fun e he => eo_of_fe he) hE1
      exact ⟨hI2.agree C hMo (noOther_eqs hE2) hty hno ⟨rfl, fun _ => rfl, rfl, rfl⟩, hE2⟩
  | ret args =>
      dsimp only at h
      obtain ⟨_, s2, h2, h⟩ := run_bind h
      have := run_emit h2; subst this
      have := run_modify h; subst this
      exact ⟨(hI1.agree C hMo hE1' hty hno (Agree.refl _)).clear, fun e he => nomatch he⟩
  | branch t =>
      dsimp only at h
      have := run_emit h; subst this
      exact ⟨hI1.agree C hMo hE1' hty hno (Agree.refl _), hE1⟩

/-! ### The equations alone, for any block -/

theorem pfx {α : Type} {m : SpillM α} (hm : ∀ v0, XTLFixed.Pres (XTLFixed.SInv v0) m)
    {s s' : SpillState} {a : α} (h : m.run s = .ok (a, s')) :
    CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s.variables s'.variables :=
  let e := XTLFixed.pres_unfold.1 (hm s.variables) s (XTLFixed.Ext.refl _) a s' h
  ⟨e.1, e.2.1⟩

theorem forM_emit_eqs : ∀ (l : List XInstruction) {s s' : SpillState} {u : PUnit},
    (l.forM emitSpill).run s = .ok (u, s') → s'.equations = s.equations
  | [], s, s', u, h => by obtain ⟨-, rfl⟩ := run_pure h; rfl
  | x :: l, s, s', u, h => by
      obtain ⟨_, s1, h1, h⟩ := run_bind h
      have := run_emit h1; subst this
      exact (forM_emit_eqs l h).trans rfl

theorem save_eqs {v : Nat} {s s2 : SpillState} {p : Nat × List XInstruction}
    (h : (saveValue sp v).run s = .ok (p, s2))
    (hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s2.variables X.variables)
    (hV : V ≤ s.variables.size) : ∀ e ∈ s2.equations, e ∈ s.equations ∨ FE X V e := by
  unfold saveValue at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have := run_kill h1; subst this
  by_cases hc : sp.contains v
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨T, s5, h5, h⟩ := run_bind h
    obtain ⟨info, hinfo, rfl, rfl⟩ := run_spillTemp h5
    obtain ⟨_, s6, h6, h⟩ := run_bind h
    have := run_remember h6; subst this
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr ⟨hV, (fresh_own hinfo hP).1⟩
    · exact .inl (OperandChainsProof.mem_killEquation he).1
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact fun e he => .inl (OperandChainsProof.mem_killEquation he).1

theorem saveB_eqs : ∀ (r : builtin_res Nat) {s s2 : SpillState}
    {p : builtin_res Nat × List XInstruction},
    (saveBuiltin sp r).run s = .ok (p, s2) →
    CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s2.variables X.variables →
    V ≤ s.variables.size → ∀ e ∈ s2.equations, e ∈ s.equations ∨ FE X V e
  | .BR v, s, s2, p, h, hP, hV => by
      unfold saveBuiltin at h
      obtain ⟨q, s4, h4, h⟩ := run_bind h
      obtain ⟨-, rfl⟩ := run_pure h
      exact save_eqs h4 hP hV
  | .BR_none, s, s2, p, h, _, _ => by
      unfold saveBuiltin at h
      obtain ⟨-, rfl⟩ := run_pure h
      exact fun e he => .inl he
  | .BR_splitlong hi lo, s, s2, p, h, hP, hV => by
      unfold saveBuiltin at h
      obtain ⟨q, s4, h4, h⟩ := run_bind h
      obtain ⟨q', s5, h5, h⟩ := run_bind h
      obtain ⟨-, rfl⟩ := run_pure h
      have p45 := pfx (XTLFixed.pres_saveBuiltin · sp lo) h5
      have e1 := saveB_eqs hi h4 (p45.trans hP) hV
      have e2 := saveB_eqs lo h5 hP (Nat.le_trans hV (pfx (XTLFixed.pres_saveBuiltin · sp hi) h4).1)
      intro e he
      rcases e2 e he with he | he
      · exact e1 e he
      · exact .inr he

/-- A typed move for the equations: a move between spilled variables keeps the type. -/
def MT (X : XFunction) (sp : IndexSet) (y : XInstruction) : Prop :=
  ∀ a d, y = .move a d → sp.contains a = true → sp.contains d = true →
    subtype (own X a) (own X d) = true

section EqsOnly

variable (X : XFunction) (sp : IndexSet) (V : Nat)

theorem reloads_eq {vs : List Nat} {s s' : SpillState} {us : List Nat}
    (h : (vs.mapM (reloadValue sp)).run s = .ok (us, s'))
    (hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables)
    (hV : V ≤ s.variables.size) :
    Ext s s' ∧ ∀ e ∈ s'.equations, e ∈ s.equations ∨ (FE X V e ∧ s.variables.size ≤ e.temporary) :=
  have r := reloads_rl (env := fun _ => .Tint) (X := X) (sv := fun _ => false)
    (ins := .Ireturn none) (V := V) vs h
  ⟨r.1, (r.2 hP).2 hV⟩

theorem reload_eq {v : Nat} {s s' : SpillState} {u : Nat}
    (h : (reloadValue sp v).run s = .ok (u, s'))
    (hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables)
    (hV : V ≤ s.variables.size) :
    Ext s s' ∧ ∀ e ∈ s'.equations, e ∈ s.equations ∨ (FE X V e ∧ s.variables.size ≤ e.temporary) :=
  have r := reload_rl (env := fun _ => .Tint) (X := X) (sv := fun _ => false)
    (ins := .Ireturn none) (V := V) h
  ⟨r.1, (r.2 hP).2 hV⟩

theorem reloadBs_eq {as : List (builtin_arg Nat)} {s s' : SpillState}
    {as' : List (builtin_arg Nat)} (h : (as.mapM (reloadBuiltin sp)).run s = .ok (as', s'))
    (hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables)
    (hV : V ≤ s.variables.size) :
    Ext s s' ∧ ∀ e ∈ s'.equations, e ∈ s.equations ∨ (FE X V e ∧ s.variables.size ≤ e.temporary) :=
  have r := reloadBuiltins_rl (env := fun _ => .Tint) (X := X) (sv := fun _ => false)
    (ins := .Ireturn none) (V := V) as h
  ⟨r.1, (r.2 hP).2 hV⟩

variable {X sp V}

theorem eo_step {E E' : List Equation} (hE : ∀ e ∈ E, EO X V e)
    (h : ∀ e ∈ E', e ∈ E ∨ FE X V e) : ∀ e ∈ E', EO X V e := fun e he =>
  (h e he).elim (hE e) eo_of_fe

theorem eo_kill {E : List Equation} {d : Nat} (hE : ∀ e ∈ E, EO X V e) :
    ∀ e ∈ killEquation d E, EO X V e := fun e he =>
  hE e (OperandChainsProof.mem_killEquation he).1

/-- **One spill-round instruction** keeps the reload equations typed, in any block. -/
theorem spill_eo {age : Nat} {s s' : SpillState} {y : XInstruction}
    (hV : V ≤ s.variables.size) (hE : ∀ e ∈ s.equations, EO X V e) (hmt : MT X sp y)
    (hP : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables)
    (h : (spillInstruction sp age y).run s = .ok ((), s')) :
    ∀ e ∈ s'.equations, EO X V e := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hV1 : V ≤ s1.variables.size := by subst hs1; exact hV
  have hE1 : ∀ e ∈ s1.equations, EO X V e := by
    subst hs1
    intro e he
    obtain ⟨e', he', h1, h2⟩ := KeyTypesEnd.trim_mem _ _ _ e he
    exact ⟨h2 ▸ (hE e' he').1, by rw [h1, h2]; exact (hE e' he').2⟩
  clear h1 hs1 hE hV
  have rq := fun {vs : List Nat} {sa sb : SpillState} {us : List Nat}
    (hh : (vs.mapM (reloadValue sp)).run sa = .ok (us, sb)) => reloads_eq X sp V hh
  have fs := fun {E E' : List Equation} (hE : ∀ e ∈ E, EO X V e)
    (h : ∀ e ∈ E', e ∈ E ∨ (FE X V e ∧ True)) => eo_step hE fun e he => (h e he).imp id And.left
  cases y with
  | move a d =>
      dsimp only at h
      split at h
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        have := run_modify h2; subst this
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_modify h; subst this
        exact fun e he => nomatch he
      split at h
      · rename_i _ hcs
        simp only [Bool.and_eq_true] at hcs
        obtain ⟨u, s2, h2, h⟩ := run_bind h
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_kill h4; subst this
        have := run_remember h; subst this
        have r2 := reload_eq X sp V h2 hP hV1
        have had := hmt a d rfl hcs.1 hcs.2
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · rcases reload_u h2 hcs.1 hP with ⟨e', he', hev, rfl⟩ | ⟨rfl, ho, -⟩
          · exact ⟨(hE1 e' he').1, subtype_trans (hev ▸ (hE1 e' he').2) had⟩
          · exact ⟨hV1, by rw [ho]; exact had⟩
        · exact eo_step hE1 (fun e he => (r2.2 e he).imp id And.left) e
            (OperandChainsProof.mem_killEquation he).1
      · obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_kill h; subst this
        exact eo_kill hE1
  | parmove ss ds it ft =>
      dsimp only at h
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      obtain ⟨-, -, he4⟩ := run_forM_kill ds h
      exact fun e he => hE1 e (he4 e he).1
  | reload a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | spill a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | op o args r =>
      dsimp only at h
      have gen : ((do
          let arguments ← args.mapM (reloadValue sp)
          let (result, after) ← saveValue sp r
          emitSpill (.op o arguments result)
          after.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s') →
          ∀ e ∈ s'.equations, EO X V e := by
        intro h
        obtain ⟨us, s2, h2, h⟩ := run_bind h
        obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_emit h4; subst this
        have he5 := forM_emit_eqs _ h
        obtain ⟨-, hv5⟩ := run_forM_emit _ h
        have hP3 : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s3.variables X.variables := by
          rw [← hv5]; exact hP
        have r2 := rq h2 ((pfx (XTLFixed.pres_saveValue · sp r) h3).trans hP3) hV1
        have e3 := save_eqs h3 hP3 (Nat.le_trans hV1 r2.1.size)
        rw [he5]
        exact eo_step (eo_step hE1 fun e he => (r2.2 e he).imp id And.left) e3
      cases hta : twoAddress o
      · simp only [hta] at h
        exact gen h
      cases args with
      | nil => simp only [hta] at h; exact gen h
      | cons first rest =>
          simp only [hta] at h
          cases hcr : sp.contains r <;> cases hcf : sp.contains first <;>
            simp only [hcr, hcf] at h
          · obtain ⟨us, s2, h2, h⟩ := run_bind h
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_kill h; subst this
            have r2 := rq h2 hP hV1
            exact eo_kill (eo_step hE1 fun e he => (r2.2 e he).imp id And.left)
          · obtain ⟨_, s2, h2, h⟩ := run_bind h
            have := run_kill h2; subst this
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            have := run_kill h; subst this
            have r5 := rq h5 hP hV1
            intro e he
            obtain ⟨he, -, ht⟩ := OperandChainsProof.mem_killEquation he
            rcases r5.2 e he with he | he
            · rcases List.mem_cons.1 he with rfl | he
              · exact absurd rfl ht
              · exact eo_kill hE1 e he
            · exact eo_of_fe he.1
          · obtain ⟨T, s2, h2, h⟩ := run_bind h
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
            have r3 := rq h3 hP (by simp; omega)
            have ho := (fresh_own hinfo (r3.1.1.trans hP)).1
            intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ⟨hV1, by rw [ho]; exact subtype_refl _⟩
            · exact eo_step hE1 (fun e he => (r3.2 e he).imp id And.left) e
                (OperandChainsProof.mem_killEquation he).1
          · obtain ⟨T, s2, h2, h⟩ := run_bind h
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
            have r5 := rq h5 hP (by simp; omega)
            have ho := (fresh_own hinfo (r5.1.1.trans hP)).1
            intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ⟨hV1, by rw [ho]; exact subtype_refl _⟩
            · obtain ⟨he, -, ht⟩ := OperandChainsProof.mem_killEquation he
              have he := (OperandChainsProof.mem_killEquation he).1
              rcases r5.2 e he with he | he
              · rcases List.mem_cons.1 he with rfl | he
                · exact absurd rfl ht
                · exact hE1 e he
              · exact eo_of_fe he.1
  | load c a args r =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
      obtain ⟨_, s4, h4, h⟩ := run_bind h
      have := run_emit h4; subst this
      have he5 := forM_emit_eqs _ h
      obtain ⟨-, hv5⟩ := run_forM_emit _ h
      have hP3 : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s3.variables X.variables := by
        rw [← hv5]; exact hP
      have r2 := rq h2 ((pfx (XTLFixed.pres_saveValue · sp r) h3).trans hP3) hV1
      have e3 := save_eqs h3 hP3 (Nat.le_trans hV1 r2.1.size)
      rw [he5]
      exact eo_step (eo_step hE1 fun e he => (r2.2 e he).imp id And.left) e3
  | store c a args src =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨u, s3, h3, h⟩ := run_bind h
      have := run_emit h; subst this
      have r3 := reload_eq X sp V h3 hP (Nat.le_trans hV1 (rq h2 (pfx (XTLFixed.pres_reloadValue · sp src) h3 |>.trans hP) hV1).1.size)
      have r2 := rq h2 ((pfx (XTLFixed.pres_reloadValue · sp src) h3).trans hP) hV1
      exact eo_step (eo_step hE1 fun e he => (r2.2 e he).imp id And.left)
        fun e he => (r3.2 e he).imp id And.left
  | call sg tgt args res =>
      cases tgt <;> dsimp only at h <;>
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_modify h; subst this
        exact fun e he => nomatch he
  | tailcall sg tgt args =>
      cases tgt <;> dsimp only at h <;>
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_modify h; subst this
        exact fun e he => nomatch he
  | cond c args s1' s2' =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      have := run_emit h; subst this
      have r2 := rq h2 hP hV1
      exact eo_step hE1 fun e he => (r2.2 e he).imp id And.left
  | jumptable a tbl =>
      dsimp only at h
      obtain ⟨u, s2, h2, h⟩ := run_bind h
      have := run_emit h; subst this
      have r2 := reload_eq X sp V h2 hP hV1
      exact eo_step hE1 fun e he => (r2.2 e he).imp id And.left
  | ret args =>
      dsimp only at h
      obtain ⟨_, s2, h2, h⟩ := run_bind h
      have := run_emit h2; subst this
      have := run_modify h; subst this
      exact fun e he => nomatch he
  | branch t =>
      dsimp only at h
      have := run_emit h; subst this
      exact hE1
  | builtin e args r =>
      have tl : ∀ {s2 s3 s4 s5 : SpillState} {us : List (builtin_arg Nat)}
          {q : builtin_res Nat × List XInstruction},
          V ≤ s2.variables.size → (∀ e ∈ s2.equations, EO X V e) →
          (saveBuiltin sp r).run s2 = .ok (q, s3) →
          (emitSpill (.builtin e us q.1)).run s3 = .ok ((), s4) →
          (q.2.forM emitSpill).run s4 = .ok ((), s5) →
          CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s5.variables X.variables →
          ∀ e ∈ s5.equations, EO X V e := by
        intro s2 s3 s4 s5 us q hV2 hE2 h3 h4 h5 hP5
        have := run_emit h4; subst this
        have he5 := forM_emit_eqs _ h5
        obtain ⟨-, hv5⟩ := run_forM_emit _ h5
        have hv : s5.variables = s3.variables := hv5
        have he : s5.equations = s3.equations := he5
        rw [he]
        exact eo_step hE2 (saveB_eqs r h3 (by rw [← hv]; exact hP5) hV2)
      have tlP : ∀ {s3 s4 s5 : SpillState} {us : List (builtin_arg Nat)}
          {q : builtin_res Nat × List XInstruction},
          (emitSpill (.builtin e us q.1)).run s3 = .ok ((), s4) →
          (q.2.forM emitSpill).run s4 = .ok ((), s5) → s5.variables = s3.variables := by
        intro s3 s4 s5 us q h4 h5
        have := run_emit h4; subst this
        exact (run_forM_emit _ h5).2
      cases e
      all_goals simp only [clearsAroundBuiltin, Bool.false_eq_true, ↓reduceIte] at h
      all_goals first
        | (obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           exact tl hV1 hE1 h3 h4 h hP)
        | (obtain ⟨us, s2, h2, h⟩ := run_bind h
           obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           obtain ⟨_, s5, h5, h⟩ := run_bind h
           obtain ⟨-, rfl⟩ := run_pure h
           have hP3 : CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s3.variables X.variables := by
             rw [← tlP h4 h5]; exact hP
           have r2 := reloadBs_eq X sp V h2 ((pfx (XTLFixed.pres_saveBuiltin · sp r) h3).trans hP3)
             hV1
           exact tl (Nat.le_trans hV1 r2.1.size)
             (eo_step hE1 fun e he => (r2.2 e he).imp id And.left) h3 h4 h5 hP)
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           obtain ⟨hc', hv', hk'⟩ := run_forM_kill _ h1'
           obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           exact tl (by rw [hv']; exact hV1) (fun e he => hE1 e (hk' e he).1) h3 h4 h hP)
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           have hs := run_modify h1'
           subst hs
           obtain ⟨us, s2, h2, h⟩ := run_bind h
           obtain ⟨q, s3, h3, h⟩ := run_bind h
           obtain ⟨_, s4, h4, h⟩ := run_bind h
           obtain ⟨_, s5, h5, h⟩ := run_bind h
           have := run_modify h; subst this
           exact fun e he => nomatch he)

end EqsOnly

/-! ### Blocks -/

open CompCert4Lean.Allocator.Complete.SpillStep (spillStep_run clearIf clearIf_code clearIf_variables
  mem_clearIf)

theorem ext_clear (b : Bool) (s : SpillState) : Ext s (clearIf b s) :=
  Ext.of_code (clearIf_variables b s) [] (by simp)

theorem ext_clear' (b : Bool) (s : SpillState) : Ext (clearIf b s) s :=
  Ext.of_code (clearIf_variables b s).symm [] (by simp)

theorem ext_step {age : Nat} {b : Bool} {y : XInstruction} {s s' : SpillState} {u : Unit}
    (h : (spillStep sp age b y).run s = .ok (u, s')) : Ext s s' := by
  obtain ⟨s1, h1, rfl⟩ := spillStep_run h
  exact ((ext_clear b s).trans (ext_spill h1)).trans (ext_clear b s1)

theorem forM_ext {age : Nat} {b : Bool} : ∀ (L : List XInstruction) {s s' : SpillState} {u : PUnit},
    (L.forM (spillStep sp age b)).run s = .ok (u, s') → Ext s s'
  | [], s, s', u, h => by obtain ⟨-, rfl⟩ := run_pure h; exact Ext.refl _
  | y :: L, s, s', u, h => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      exact (ext_step h1).trans (forM_ext L h)

theorem eo_clear {b : Bool} {s : SpillState} (hE : ∀ e ∈ s.equations, EO X V e) :
    ∀ e ∈ (clearIf b s).equations, EO X V e := fun e he => hE e (mem_clearIf he)

theorem St.clearIf {M : Nat → typ} {s : SpillState} (hI : St env X sv ins sp V M s) (b : Bool) :
    St env X sv ins sp V M (clearIf b s) := by
  cases b
  · exact hI
  · exact hI.clear

theorem spillBlock_eo {age : Nat} {b : Bool} : ∀ (L : List XInstruction) {s s' : SpillState} {u : PUnit},
    V ≤ s.variables.size → (∀ e ∈ s.equations, EO X V e) → (∀ y ∈ L, MT X sp y) →
    CompCert4Lean.Allocator.Complete.EntryBlockProof.Prefix s'.variables X.variables →
    (L.forM (spillStep sp age b)).run s = .ok (u, s') → ∀ e ∈ s'.equations, EO X V e
  | [], s, s', u, _, hE, _, _, h => by obtain ⟨-, rfl⟩ := run_pure h; exact hE
  | y :: L, s, s', u, hV, hE, hL, hP, h => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      have e1 := ext_step h1
      have e2 := forM_ext L h
      obtain ⟨s2, h2, rfl⟩ := spillStep_run h1
      have e3 := (ext_clear b s2).trans e2
      exact spillBlock_eo L (Nat.le_trans hV e1.size)
        (eo_clear (spill_eo (by simpa using hV) (eo_clear hE) (hL y List.mem_cons_self)
          (e3.1.trans hP) h2))
        (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hP h

theorem spillBlock_st (C : Ctx X sv sp V) {age : Nat} {b : Bool} :
    ∀ (L : List XInstruction) {Mo : Nat → typ} {s s' : SpillState} {u : PUnit},
      St env X sv ins sp V Mo s → MOwn X Mo → (∀ e ∈ s.equations, EO X V e) →
      TypedL env X ins Mo L → (∀ y ∈ L, ∀ w ∈ xtlDefs y, w < V) →
      (∀ y ∈ L, ∀ e a r, y = .builtin e a r → SimpleR r) →
      (L.forM (spillStep sp age b)).run s = .ok (u, s') → Guard X sv s' →
      ∃ M, St env X sv ins sp V M s'
  | [], Mo, s, s', u, hI, _, _, _, _, _, h, _ => by
      obtain ⟨-, rfl⟩ := run_pure h; exact ⟨Mo, hI⟩
  | y :: L, Mo, s, s', u, hI, hMo, hE, ⟨hty, hno, hL⟩, hdV, hres, h, hG => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      have hG1 := (forM_ext L h).guard hG
      obtain ⟨s2, h2, rfl⟩ := spillStep_run h1
      have hG2 := (ext_clear b s2).guard hG1
      obtain ⟨hI2, hE2⟩ := spill_st C (hI.clearIf b) hMo (eo_clear hE) hty hno
        (hdV y List.mem_cons_self) (hres y List.mem_cons_self) h2 hG2
      exact spillBlock_st C L (hI2.clearIf b) (mOwn_mStep hMo y) (eo_clear hE2) hL
        (fun z hz => hdV z (List.mem_cons_of_mem _ hz))
        (fun z hz => hres z (List.mem_cons_of_mem _ hz)) h hG

end Spill

end CompCert4Lean.Allocator.Complete.SlotFlowProof
