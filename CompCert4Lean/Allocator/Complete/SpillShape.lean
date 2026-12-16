import CompCert4Lean.Allocator.Complete.SpillingWF
import CompCert4Lean.Allocator.Complete.XTLBuildWF
import CompCert4Lean.Allocator.Complete.SpillStep

/-!
# Spill rounds keep the LTL emitter's shape facts

`insertSpills` copies parallel moves unchanged and rewrites two-address operations so the
result is the first operand or absent from the remaining operands: a reload or spill
temporary is fresh, and the only equation whose temporary is an original variable (the
`first → result` equation of a two-address operation with a spilled first operand) is killed
before the instruction ends.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST LTLReady

namespace SpillShape

def spillErrors : List String :=
  ["spill references an invalid variable", "spill rounds must restart from original XTL",
    "invalid block in spill traversal"]

/-- The variables extend the original ones, equation temporaries are fresh or allowed, and
the emitted code has the emitter's shape. -/
def ShapeAt (original : Array Variable) (bound : Nat) (allow : Nat → Prop) (state : SpillState) : Prop :=
  Extends original state.variables ∧
    (∀ equation ∈ state.equations, bound ≤ equation.temporary ∨ allow equation.temporary) ∧
    ∀ instruction ∈ state.code.toList, InsShapeIn state.variables instruction

/-- Instructions other than operations and parallel moves have the shape trivially. -/
def Plain : XInstruction → Prop
  | .op .. | .parmove .. => False
  | _ => True

theorem plain_shape {vars : Array Variable} {instruction : XInstruction} (h : Plain instruction) :
    InsShapeIn vars instruction := by
  cases instruction <;> first | trivial | exact h.elim

variable {original : Array Variable} {bound : Nat} {allow : Nat → Prop}

theorem ShapeAt.weaken {allow' : Nat → Prop} {state : SpillState} (h : ShapeAt original bound allow state)
    (himp : ∀ t, allow t → allow' t) : ShapeAt original bound allow' state :=
  ⟨h.1, fun e he => (h.2.1 e he).imp id (himp _), h.2.2⟩

theorem spillTemporary_shape (hb : bound ≤ original.size) (value : Nat) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun result state => ShapeAt original bound allow state ∧
      bound ≤ result) (spillTemporary value) := by
  intro state hstate
  unfold spillTemporary
  cases hv : state.variables[value]? with
  | none =>
      simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.bind, Except.pure, hv]
      show _ ∈ spillErrors; simp [spillErrors]
  | some info =>
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.bind, Except.pure, set, StateT.set, StateT.pure, hv]
    exact ⟨⟨hstate.1.trans (Extends.push _ _), hstate.2.1, fun i hi =>
      InsShapeIn.mono (hstate.2.2 i hi) (Extends.push _ _)⟩, Nat.le_trans hb hstate.1.1⟩

theorem killValue_shape (value : Nat) :
    SOutcome spillErrors (ShapeAt original bound allow)
      (fun _ state => ShapeAt original bound (fun t => allow t ∧ t ≠ value) state) (killValue value) := by
  intro state hstate
  refine ⟨hstate.1, fun e he => ?_, hstate.2.2⟩
  simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  exact (hstate.2.1 e he.1).imp id fun h => ⟨h, he.2.2⟩

theorem killValue_shape' (value : Nat) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (killValue value) :=
  SOutcome.mono (killValue_shape value) (fun _ h => h) (fun _ h => h) fun _ _ h => h.weaken fun _ h => h.1

theorem rememberValue_shape (value temporary : Nat) (h : bound ≤ temporary ∨ allow temporary) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (rememberValue value temporary) := by
  intro state hstate
  refine ⟨hstate.1, fun e he => ?_, hstate.2.2⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact hstate.2.1 e he

theorem emitSpill_shape (instruction : XInstruction) :
    SOutcome spillErrors (fun state => ShapeAt original bound allow state ∧ InsShapeIn state.variables instruction)
      (fun _ state => ShapeAt original bound allow state) (emitSpill instruction) := by
  intro state ⟨hstate, hi⟩
  refine ⟨hstate.1, hstate.2.1, fun other hother => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hother
  rcases hother with hother | rfl
  · exact hstate.2.2 other hother
  · exact hi

theorem emitPlain_shape (instruction : XInstruction) (h : Plain instruction) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (emitSpill instruction) :=
  SOutcome.mono (emitSpill_shape instruction) (fun _ hs => ⟨hs, plain_shape h⟩) (fun _ h => h)
    fun _ _ h => h

theorem trim_shape (maxAge : Nat) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (modify fun state => { state with equations := trimEquations 3 maxAge state.equations } :
        SpillM Unit) := by
  refine SOutcome.modify' fun s hs => ⟨hs.1, fun equation hequation => ?_, hs.2.2⟩
  obtain ⟨o, ho, _, htemporary⟩ := trimEquations_mem 3 maxAge s.equations equation hequation
  rw [htemporary]
  exact hs.2.1 o ho

theorem clear_shape :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (modify fun state => { state with equations := [] } : SpillM Unit) :=
  SOutcome.modify' fun _ hs => ⟨hs.1, by simp, hs.2.2⟩

/-- A reload returns the value itself when it is not spilled, and otherwise a fresh or
allowed temporary. -/
def Reloaded (bound : Nat) (allow : Nat → Prop) (spilled : IndexSet)
    (value result : Nat) : Prop :=
  (spilled.contains value = false ∧ result = value) ∨ bound ≤ result ∨ allow result

theorem reloadValue_shape (hb : bound ≤ original.size) (spilled : IndexSet) (value : Nat) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun result state => ShapeAt original bound allow state ∧
      Reloaded bound allow spilled value result) (reloadValue spilled value) := by
  unfold reloadValue
  refine SOutcome.ite (fun h => SOutcome.pure fun s hs => ⟨hs, Or.inl ⟨by simpa using h, rfl⟩⟩)
    fun _ => ?_
  refine SOutcome.get_bind fun current _ => ?_
  split
  · rename_i equation hfind
    refine SOutcome.bind (SOutcome.modify' (Q := fun _ s => ShapeAt original bound allow s ∧
      (bound ≤ equation.temporary ∨ allow equation.temporary)) fun s hs => ?_) fun _ =>
        SOutcome.pure fun _ hs => ⟨hs.1, Or.inr hs.2⟩
    obtain ⟨rfl, hs⟩ := hs
    exact ⟨⟨hs.1, hs.2.1, hs.2.2⟩, hs.2.1 equation (List.mem_of_find?_eq_some hfind)⟩
  · refine SOutcome.bind (SOutcome.mono (spillTemporary_shape hb value) (fun _ hs => hs.2)
      (fun _ h => h) fun _ _ h => h) fun temporary => ?_
    refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
    refine SOutcome.mono (P := ShapeAt original bound allow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
      fun _ _ h => h
    exact SOutcome.bind (emitPlain_shape _ trivial) fun _ =>
      SOutcome.bind (rememberValue_shape value temporary (Or.inl ht)) fun _ =>
        SOutcome.pure fun _ hs => ⟨hs, Or.inr (Or.inl ht)⟩

theorem reloadValues_shape (hb : bound ≤ original.size) (spilled : IndexSet) (values : List Nat) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun results state =>
      Pointwise (Reloaded bound allow spilled) values results ∧ ShapeAt original bound allow state)
      (values.mapM (reloadValue spilled)) :=
  SOutcome.mapM _ (fun value => SOutcome.mono (reloadValue_shape hb spilled value) (fun _ h => h)
    (fun _ h => h) fun _ _ h => ⟨h.2, h.1⟩) values

theorem saveValue_shape (hb : bound ≤ original.size) (spilled : IndexSet) (value : Nat) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun result state => ShapeAt original bound allow state ∧
      ∀ instruction ∈ result.2, Plain instruction) (saveValue spilled value) := by
  unfold saveValue
  refine SOutcome.bind (killValue_shape' value) fun _ => ?_
  refine SOutcome.ite (fun _ => SOutcome.pure fun s hs => ⟨hs, by simp⟩) fun _ => ?_
  refine SOutcome.bind (spillTemporary_shape hb value) fun temporary => ?_
  refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
  refine SOutcome.mono (P := ShapeAt original bound allow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
    fun _ _ h => h
  refine SOutcome.bind (rememberValue_shape value temporary (Or.inl ht)) fun _ =>
    SOutcome.pure fun _ hs => ⟨hs, ?_⟩
  intro instruction hi
  simp only [List.mem_singleton] at hi
  subst hi; trivial

theorem reloadBuiltin_shape (hb : bound ≤ original.size) (spilled : IndexSet) :
    ∀ (argument : builtin_arg Nat), SOutcome spillErrors (ShapeAt original bound allow)
      (fun _ state => ShapeAt original bound allow state) (reloadBuiltin spilled argument)
  | .BA value => by
      unfold reloadBuiltin
      exact SOutcome.bind (reloadValue_shape hb spilled value) fun _ => SOutcome.pure fun _ hs => hs.1
  | .BA_splitlong first second | .BA_addptr first second => by
      unfold reloadBuiltin
      exact SOutcome.bind (reloadBuiltin_shape hb spilled first) fun _ =>
        SOutcome.bind (reloadBuiltin_shape hb spilled second) fun _ => SOutcome.pure fun _ hs => hs
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin
      exact SOutcome.pure fun _ hs => hs

theorem saveBuiltin_shape (hb : bound ≤ original.size) (spilled : IndexSet) :
    ∀ (result : builtin_res Nat), SOutcome spillErrors (ShapeAt original bound allow)
      (fun output state => ShapeAt original bound allow state ∧ ∀ instruction ∈ output.2, Plain instruction)
      (saveBuiltin spilled result)
  | .BR value => by
      unfold saveBuiltin
      exact SOutcome.bind (saveValue_shape hb spilled value) fun _ => SOutcome.pure fun _ hs => hs
  | .BR_none => by
      unfold saveBuiltin
      exact SOutcome.pure fun _ hs => ⟨hs, by simp⟩
  | .BR_splitlong high low => by
      unfold saveBuiltin
      refine SOutcome.bind (saveBuiltin_shape hb spilled high) fun high' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hhigh⟩ => ?_
      refine SOutcome.mono (P := ShapeAt original bound allow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (saveBuiltin_shape hb spilled low) fun low' =>
        SOutcome.pure fun _ hs' => ⟨hs'.1, fun i hi => ?_⟩
      rcases List.mem_append.1 hi with hi | hi
      · exact hhigh i hi
      · exact hs'.2 i hi

theorem forM_plain_shape (code : List XInstruction) (h : ∀ instruction ∈ code, Plain instruction) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (code.forM emitSpill) :=
  SOutcome.forM _ code fun instruction hi => emitPlain_shape instruction (h instruction hi)

abbrev NoAllow : Nat → Prop := fun _ => False

theorem pointwise_not_mem {bound : Nat} {spilled : IndexSet} {rest rest' : List Nat}
    {result : Nat} (h : Pointwise (Reloaded bound NoAllow spilled) rest rest')
    (hresult : result < bound) (hnot : result ∉ rest) : result ∉ rest' := by
  intro hmem
  obtain ⟨x, hx, hr⟩ := h.mem result hmem
  rcases hr with ⟨_, rfl⟩ | hr | hr
  · exact hnot hx
  · omega
  · exact hr

theorem reloaded_spilled {bound : Nat} {spilled : IndexSet} {value result : Nat}
    (h : Reloaded bound NoAllow spilled value result) (hs : spilled.contains value = true) :
    bound ≤ result := by
  rcases h with ⟨h, _⟩ | h | h
  · rw [hs] at h; cases h
  · exact h
  · exact h.elim

theorem emitShaped (instruction : XInstruction) (h : ∀ vars, InsShapeIn vars instruction) :
    SOutcome spillErrors (ShapeAt original bound allow) (fun _ state => ShapeAt original bound allow state)
      (emitSpill instruction) :=
  SOutcome.mono (emitSpill_shape instruction) (fun _ hs => ⟨hs, h _⟩) (fun _ h => h) fun _ _ h => h

/-- One spilled instruction keeps the shape invariant. -/
theorem spillInstruction_shape (hb : bound ≤ original.size) (spilled : IndexSet) (maxAge : Nat) (instruction : XInstruction)
    (hwf : InstrWF bound instruction) (hshape : InsShapeIn original instruction) :
    SOutcome spillErrors (ShapeAt original bound NoAllow) (fun _ state => ShapeAt original bound NoAllow state)
      (spillInstruction spilled maxAge instruction) := by
  unfold spillInstruction
  refine SOutcome.bind (trim_shape maxAge) fun _ => ?_
  cases instruction with
  | move source destination =>
      refine SOutcome.ite (fun _ => ?_) fun _ => ?_
      · exact SOutcome.bind clear_shape fun _ =>
          SOutcome.bind (emitPlain_shape _ trivial) fun _ => clear_shape
      refine SOutcome.ite (fun hboth => ?_) fun _ => ?_
      · simp only [Bool.and_eq_true] at hboth
        refine SOutcome.bind (reloadValue_shape hb spilled source) fun temporary => ?_
        refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
        refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (emitPlain_shape _ trivial) fun _ => ?_
        refine SOutcome.bind (killValue_shape' destination) fun _ => ?_
        exact rememberValue_shape destination temporary (Or.inl (reloaded_spilled ht hboth.1))
      · exact SOutcome.bind (emitPlain_shape _ trivial) fun _ => killValue_shape' destination
  | reload | spill => exact SOutcome.throw (by simp [spillErrors])
  | parmove sources destinations integerTemp floatTemp =>
      refine SOutcome.bind (SOutcome.mono (emitSpill_shape _) (fun _ hs => ⟨hs, InsShapeIn.mono hshape hs.1⟩)
        (fun _ h => h) fun _ _ h => h) fun _ => ?_
      exact SOutcome.forM _ _ fun value _ => killValue_shape' value
  | op operation arguments result =>
      have hresult : result < bound := hwf.1 result (by simp [instrVars])
      dsimp only
      split
      · rename_i first rest htwo
        have hshape' : first = result ∨ result ∉ rest := hshape htwo
        split
        · refine SOutcome.bind (reloadValues_shape hb spilled rest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hrest', hs⟩ => ?_
          refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (emitShaped _ fun _ _ => ?_) fun _ => killValue_shape' result
          rcases hshape' with h | h
          · exact Or.inl h
          · exact Or.inr (pointwise_not_mem hrest' hresult h)
        · refine SOutcome.bind (spillTemporary_shape hb result) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
          refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (reloadValues_shape hb spilled rest) fun rest' => ?_
          refine SOutcome.bind (SOutcome.mono (emitPlain_shape _ trivial) (fun _ h => h.2)
            (fun _ h => h) fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (emitShaped _ fun _ _ => Or.inl rfl) fun _ => ?_
          refine SOutcome.bind (emitPlain_shape _ trivial) fun _ => ?_
          refine SOutcome.bind (killValue_shape' result) fun _ => ?_
          exact rememberValue_shape result temporary (Or.inl ht)
        · refine SOutcome.bind (SOutcome.mono (killValue_shape' result) (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.weaken (allow' := fun t => t = result) fun _ h => h.elim) fun _ => ?_
          refine SOutcome.bind (rememberValue_shape first result (Or.inr rfl)) fun _ => ?_
          refine SOutcome.bind (emitPlain_shape _ trivial) fun _ => ?_
          refine SOutcome.bind (reloadValues_shape hb spilled rest) fun rest' => ?_
          refine SOutcome.bind (SOutcome.mono (emitShaped _ fun _ _ => Or.inl rfl) (fun _ h => h.2)
            (fun _ h => h) fun _ _ h => h) fun _ => ?_
          exact SOutcome.mono (killValue_shape result) (fun _ h => h) (fun _ h => h)
            fun _ _ h => h.weaken fun _ h => h.2 h.1
        · refine SOutcome.bind (spillTemporary_shape hb result) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
          refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
            fun _ _ h => h
          refine SOutcome.bind (rememberValue_shape first temporary (Or.inl ht)) fun _ => ?_
          refine SOutcome.bind (emitPlain_shape _ trivial) fun _ => ?_
          refine SOutcome.bind (reloadValues_shape hb spilled rest) fun rest' => ?_
          refine SOutcome.bind (SOutcome.mono (emitShaped _ fun _ _ => Or.inl rfl) (fun _ h => h.2)
            (fun _ h => h) fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (emitPlain_shape _ trivial) fun _ => ?_
          refine SOutcome.bind (killValue_shape' result) fun _ => ?_
          refine SOutcome.bind (killValue_shape' temporary) fun _ => ?_
          exact rememberValue_shape result temporary (Or.inl ht)
      · rename_i arguments _ _ hnot
        refine SOutcome.bind (reloadValues_shape hb spilled arguments) fun arguments' => ?_
        refine SOutcome.of_forall fun s ⟨harguments', hs⟩ => ?_
        refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs) (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (saveValue_shape hb spilled result) fun saved => ?_
        refine SOutcome.of_forall fun s' ⟨hs', hafter⟩ => ?_
        refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs') (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (emitShaped _ fun _ => ?_) fun _ => forM_plain_shape _ hafter
        cases arguments' with
        | nil => trivial
        | cons a rest =>
            intro htwo
            cases arguments with
            | nil => cases harguments'
            | cons first rest₀ => exact (hnot first rest₀ htwo rfl).elim
  | load chunk address arguments destination =>
      refine SOutcome.bind (SOutcome.mono (reloadValues_shape hb spilled arguments) (fun _ h => h)
        (fun _ h => h) fun _ _ h => h.2) fun _ => ?_
      refine SOutcome.bind (saveValue_shape hb spilled destination) fun saved => ?_
      refine SOutcome.of_forall fun s' ⟨hs', hafter⟩ => ?_
      refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs') (fun _ h => h)
        fun _ _ h => h
      exact SOutcome.bind (emitPlain_shape _ trivial) fun _ => forM_plain_shape _ hafter
  | store chunk address arguments source =>
      refine SOutcome.bind (SOutcome.mono (reloadValues_shape hb spilled arguments) (fun _ h => h)
        (fun _ h => h) fun _ _ h => h.2) fun _ => ?_
      refine SOutcome.bind (SOutcome.mono (reloadValue_shape hb spilled source) (fun _ h => h)
        (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      exact emitPlain_shape _ trivial
  | call sign target arguments results =>
      have K : ∀ target', SOutcome spillErrors (ShapeAt original bound NoAllow)
          (fun _ state => ShapeAt original bound NoAllow state)
          (do emitSpill (.call sign target' arguments results)
              modify fun state => { state with equations := [] } : SpillM Unit) := fun _ =>
        SOutcome.bind (emitPlain_shape _ trivial) fun _ => clear_shape
      refine SOutcome.bind clear_shape fun _ => ?_
      cases target with
      | inl value =>
          exact SOutcome.bind (SOutcome.map (reloadValue_shape hb spilled value)
            fun _ _ h => h.1) K
      | inr symbol => exact SOutcome.bind (SOutcome.pure fun _ hs => hs) K
  | tailcall sign target arguments =>
      have K : ∀ target', SOutcome spillErrors (ShapeAt original bound NoAllow)
          (fun _ state => ShapeAt original bound NoAllow state)
          (do emitSpill (.tailcall sign target' arguments)
              modify fun state => { state with equations := [] } : SpillM Unit) := fun _ =>
        SOutcome.bind (emitPlain_shape _ trivial) fun _ => clear_shape
      refine SOutcome.bind clear_shape fun _ => ?_
      cases target with
      | inl value =>
          exact SOutcome.bind (SOutcome.map (reloadValue_shape hb spilled value)
            fun _ _ h => h.1) K
      | inr symbol => exact SOutcome.bind (SOutcome.pure fun _ hs => hs) K
  | builtin external arguments result =>
      have K : SOutcome spillErrors (ShapeAt original bound NoAllow)
          (fun _ state => ShapeAt original bound NoAllow state)
          (do
            let arguments ← arguments.mapM (reloadBuiltin spilled)
            let (result, after) ← saveBuiltin spilled result
            emitSpill (.builtin external arguments result)
            after.forM emitSpill
            if clearsAroundBuiltin external then
              modify fun state => { state with equations := [] } : SpillM Unit) := by
        refine SOutcome.bind (SOutcome.mono (SOutcome.mapM (Q := fun _ _ => True) _
          (fun argument => SOutcome.mono (reloadBuiltin_shape hb spilled argument) (fun _ h => h)
            (fun _ h => h) fun _ _ h => ⟨trivial, h⟩) arguments) (fun _ h => h) (fun _ h => h)
          fun _ _ h => h.2) fun _ => ?_
        refine SOutcome.bind (saveBuiltin_shape hb spilled result) fun saved => ?_
        refine SOutcome.of_forall fun s' ⟨hs', hafter⟩ => ?_
        refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs') (fun _ h => h)
          fun _ _ h => h
        refine SOutcome.bind (emitPlain_shape _ trivial) fun _ => ?_
        refine SOutcome.bind (forM_plain_shape _ hafter) fun _ => ?_
        split
        · exact clear_shape
        · exact SOutcome.pure fun _ hs => hs
      have K2 : SOutcome spillErrors (ShapeAt original bound NoAllow)
          (fun _ state => ShapeAt original bound NoAllow state)
          (do
            let (result, after) ← saveBuiltin spilled result
            emitSpill (.builtin external arguments result)
            after.forM emitSpill : SpillM Unit) := by
        refine SOutcome.bind (saveBuiltin_shape hb spilled result) fun saved => ?_
        refine SOutcome.of_forall fun s' ⟨hs', hafter⟩ => ?_
        refine SOutcome.mono (P := ShapeAt original bound NoAllow) ?_ (fun _ h => h ▸ hs') (fun _ h => h)
          fun _ _ h => h
        exact SOutcome.bind (emitPlain_shape _ trivial) fun _ => forM_plain_shape _ hafter
      cases external <;> first
        | exact K
        | exact K2
        | exact SOutcome.bind clear_shape fun _ => K
        | exact SOutcome.bind (SOutcome.forM _ _ fun value _ => killValue_shape' value) fun _ => K2
  | cond condition arguments ifTrue ifFalse =>
      exact SOutcome.bind (SOutcome.mono (reloadValues_shape hb spilled arguments) (fun _ h => h)
        (fun _ h => h) fun _ _ h => h.2) fun _ => emitPlain_shape _ trivial
  | jumptable argument targets =>
      exact SOutcome.bind (SOutcome.mono (reloadValue_shape hb spilled argument) (fun _ h => h)
        (fun _ h => h) fun _ _ h => h.1) fun _ => emitPlain_shape _ trivial
  | ret arguments => exact SOutcome.bind (emitPlain_shape _ trivial) fun _ => clear_shape
  | branch successor => exact emitPlain_shape _ trivial

def TravShape (original : XFunction) (pending : List (Nat × List Equation)) (blocks : Array XBlock)
    (state : SpillState) : Prop :=
  Extends original.variables state.variables ∧
    (∀ block ∈ blocks.toList, ∀ instruction ∈ block.instructions, InsShapeIn state.variables instruction) ∧
    ∀ entry ∈ pending, ∀ equation ∈ entry.2, original.variables.size ≤ equation.temporary

theorem spillTraversal_shape (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (hwf : XWellFormed original) (hshape : EmitShape original)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (h : TravShape original pending blocks state) :
    Outcome spillErrors (fun result => ∀ block ∈ result.1.toList, ∀ instruction ∈ block.instructions,
        InsShapeIn result.2.1.variables instruction)
      (spillTraversal original spilled maxAge pending visited blocks state) := by
  obtain ⟨hext, hblocks, hpending⟩ := h
  match hp : pending with
  | [] =>
      rw [spillTraversal]
      exact hblocks
  | (index, equations) :: pending =>
      rw [spillTraversal]
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte]
        exact spillTraversal_shape original spilled maxAge hwf hshape pending visited blocks state
          ⟨hext, hblocks, fun entry hentry => hpending entry (by simp [hentry])⟩
      · simp only [hvisited, Bool.false_eq_true, ↓reduceDIte]
        have hentry := hpending (index, equations) (by simp)
        split
        · exact Outcome.throw (by simp [spillErrors])
        rename_i block hblock
        have hmem : block ∈ original.blocks.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
        let start : SpillState := { state with equations, code := #[] }
        have hstart : ShapeAt state.variables original.variables.size NoAllow start :=
          ⟨Extends.refl _, fun e he => Or.inl (hentry e he), by simp [start]⟩
        have hforM : SOutcome spillErrors (ShapeAt state.variables original.variables.size NoAllow)
            (fun _ s => ShapeAt state.variables original.variables.size NoAllow s)
            (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))) :=
          SOutcome.forM _ _ fun instruction hinstruction =>
            SpillStep.soutcome_spillStep (fun _ h => ⟨h.1, by simp, h.2.2⟩) <|
            spillInstruction_shape hext.1 spilled maxAge instruction
              ((hwf.2 block hmem).2 instruction hinstruction)
              (InsShapeIn.mono (hshape block hmem instruction hinstruction) hext)
        refine Outcome.bind (hforM start hstart) fun result hresult => ?_
        obtain ⟨_, final⟩ := result
        refine spillTraversal_shape original spilled maxAge hwf hshape _ _ _ final
          ⟨hext.trans hresult.1, fun other hother => ?_, fun entry hentry' => ?_⟩
        · rcases mem_set!_toList _ _ _ _ hother with hother | rfl
          · exact fun i hi => InsShapeIn.mono (hblocks other hother i hi) hresult.1
          · exact fun i hi => hresult.2.2 i (by simpa using hi)
        · rcases List.mem_append.mp hentry' with hentry' | hentry'
          · obtain ⟨successor, _, hsuccessor⟩ := List.mem_filterMap.mp hentry'
            split at hsuccessor
            · split at hsuccessor
              · cases hsuccessor
                exact fun e he => (hresult.2.1 e he).elim id False.elim
              · cases hsuccessor
            · cases hsuccessor
          · exact hpending entry (by simp [hentry'])
termination_by (Measures.unvisited visited original.blocks.size, pending.length)
decreasing_by
  all_goals subst hp
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp ‹original.blocks[index]? = some _›).1
    · exact Bool.eq_false_iff.mpr ‹_›

theorem insertSpills_shape (original : XFunction) (spilled : IndexSet) (round : Nat)
    (hwf : XWellFormed original) (hshape : EmitShape original) :
    Outcome spillErrors (fun result => EmitShape result.1) (insertSpills original spilled round) := by
  unfold insertSpills
  refine Outcome.bind (spillTraversal_shape original spilled _ hwf hshape _ {} original.blocks
    { variables := original.variables } ⟨Extends.refl _, hshape, fun entry hentry => ?_⟩)
    fun result hresult => ?_
  · simp only [List.mem_map] at hentry
    obtain ⟨_, _, rfl⟩ := hentry
    simp
  · obtain ⟨blocks, state, _⟩ := result
    exact hresult

theorem Outcome.and_nil {α : Type} {allowed : List String} {P Q : α → Prop} {x : Except String α}
    (hp : Outcome [] P x) (hq : Outcome allowed Q x) : Outcome [] (fun a => P a ∧ Q a) x := by
  cases x with
  | ok value => exact ⟨hp, hq⟩
  | error message => exact hp

/-- Spill rounds keep the emitter's shape facts, alongside well-formedness. -/
theorem insertSpills_spec_shape (original : XFunction) (spilled : IndexSet) (round : Nat)
    (hwf : XWellFormed original) (hno : NoSpillCode original) (hshape : EmitShape original) :
    Outcome [] (fun result => (XWellFormed result.1 ∧ result.1.entry = original.entry ∧
        result.1.blocks.size = original.blocks.size ∧
        original.variables.size ≤ result.1.variables.size) ∧ EmitShape result.1)
      (insertSpills original spilled round) :=
  Outcome.and_nil (insertSpills_spec original spilled round hwf hno)
    (insertSpills_shape original spilled round hwf hshape)

end SpillShape

end CompCert4Lean.Allocator.Complete
