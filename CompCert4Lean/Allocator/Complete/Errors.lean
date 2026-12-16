/-!
# Error tracking for the allocator's monadic code

`Outcome allowed Q x` says that `x` either succeeds with a value satisfying `Q`, or fails
with a message drawn from `allowed`. `SOutcome` is the same for state-passing code. The
completeness theorems use these to show that only a known list of error messages can
escape the allocator.
-/

namespace CompCert4Lean.Allocator.Complete

universe u v

/-- `Pointwise P values results`: the lists have equal length and are related elementwise. -/
inductive Pointwise {γ : Type v} {α : Type u} (P : γ → α → Prop) : List γ → List α → Prop
  | nil : Pointwise P [] []
  | cons {value result values results} : P value result → Pointwise P values results →
      Pointwise P (value :: values) (result :: results)

theorem Pointwise.length_eq {γ : Type v} {α : Type u} {P : γ → α → Prop} :
    ∀ {values : List γ} {results : List α}, Pointwise P values results →
      results.length = values.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length_eq]

theorem Pointwise.mem {γ : Type v} {α : Type u} {P : γ → α → Prop} :
    ∀ {values : List γ} {results : List α}, Pointwise P values results →
      ∀ result ∈ results, ∃ value ∈ values, P value result
  | _, _, .nil => by simp
  | _, _, .cons h rest => by
      intro result hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨_, by simp, h⟩
      · obtain ⟨value, hv, hp⟩ := rest.mem result hmem
        exact ⟨value, by simp [hv], hp⟩

/-- `x` succeeds with a value satisfying `Q`, or fails with a message in `allowed`. -/
def Outcome {α : Type u} (allowed : List String) (Q : α → Prop) : Except String α → Prop
  | .ok value => Q value
  | .error message => message ∈ allowed

namespace Outcome

variable {α β : Type u} {allowed : List String}

theorem ok {Q : α → Prop} {value : α} (h : Q value) : Outcome allowed Q (.ok value) := h

theorem pure {Q : α → Prop} {value : α} (h : Q value) :
    Outcome allowed Q (Pure.pure value : Except String α) := h

theorem error {Q : α → Prop} {message : String} (h : message ∈ allowed) :
    Outcome allowed Q (.error message) := h

theorem throw {Q : α → Prop} {message : String} (h : message ∈ allowed) :
    Outcome allowed Q (MonadExcept.throw message : Except String α) := h

theorem mono {Q R : α → Prop} {wider : List String} {x : Except String α}
    (hx : Outcome allowed Q x) (hallowed : ∀ m ∈ allowed, m ∈ wider) (hQ : ∀ a, Q a → R a) :
    Outcome wider R x := by
  cases x with
  | ok value => exact hQ _ hx
  | error message => exact hallowed _ hx

theorem bind {P : α → Prop} {Q : β → Prop} {x : Except String α} {f : α → Except String β}
    (hx : Outcome allowed P x) (hf : ∀ a, P a → Outcome allowed Q (f a)) :
    Outcome allowed Q (x >>= f) := by
  cases x with
  | ok value => exact hf _ hx
  | error message => exact hx

theorem map {P : α → Prop} {Q : β → Prop} {x : Except String α} {f : α → β}
    (hx : Outcome allowed P x) (hf : ∀ a, P a → Q (f a)) :
    Outcome allowed Q (f <$> x) := by
  cases x with
  | ok value => exact hf _ hx
  | error message => exact hx

theorem of_ok {Q : α → Prop} {x : Except String α} {value : α} (hx : Outcome allowed Q x)
    (h : x = .ok value) : Q value := by
  subst h; exact hx

theorem of_error {Q : α → Prop} {x : Except String α} {message : String}
    (hx : Outcome allowed Q x) (h : x = .error message) : message ∈ allowed := by
  subst h; exact hx

theorem mapM {γ : Type v} {P : γ → α → Prop} (f : γ → Except String α) :
    ∀ (values : List γ), (∀ value ∈ values, Outcome allowed (P value) (f value)) →
      Outcome allowed (fun results => Pointwise P values results) (values.mapM f)
  | [], _ => Pointwise.nil
  | value :: rest, h => by
      rw [List.mapM_cons]
      refine bind (h value (by simp)) fun result hresult => ?_
      refine bind (mapM f rest fun other hother => h other (by simp [hother])) fun results hresults => ?_
      exact Pointwise.cons hresult hresults

theorem forIn {γ : Type v} (invariant : β → Prop) (f : γ → β → Except String (ForInStep β)) :
    ∀ (values : List γ) (init : β), invariant init →
      (∀ value ∈ values, ∀ state, invariant state →
        Outcome allowed (fun step => invariant step.value) (f value state)) →
      Outcome allowed invariant (ForIn.forIn values init f)
  | [], _, hinit, _ => hinit
  | value :: rest, init, hinit, h => by
      rw [List.forIn_cons]
      refine bind (h value (by simp) init hinit) fun step hstep => ?_
      cases step with
      | done result => exact hstep
      | yield result =>
          exact forIn invariant f rest result hstep fun other hother =>
            h other (by simp [hother])

end Outcome

/-- State-passing version of `Outcome`, from states satisfying `P`. -/
def SOutcome {σ α : Type u} (allowed : List String) (P : σ → Prop) (Q : α → σ → Prop)
    (x : StateT σ (Except String) α) : Prop :=
  ∀ state, P state → Outcome allowed (fun result => Q result.1 result.2) (x.run state)

namespace SOutcome

variable {σ α β : Type u} {allowed : List String}

theorem pure {P : σ → Prop} {Q : α → σ → Prop} {value : α} (h : ∀ s, P s → Q value s) :
    SOutcome allowed P Q (Pure.pure value) := fun s hs => h s hs

theorem throw {P : σ → Prop} {Q : α → σ → Prop} {message : String} (h : message ∈ allowed) :
    SOutcome allowed P Q (MonadExcept.throw message) := fun _ _ => h

theorem throwThe {P : σ → Prop} {Q : α → σ → Prop} {message : String} (h : message ∈ allowed) :
    SOutcome allowed P Q (MonadExceptOf.throw message) := fun _ _ => h

theorem get {P : σ → Prop} {Q : σ → σ → Prop} (h : ∀ s, P s → Q s s) :
    SOutcome allowed P Q (MonadState.get : StateT σ (Except String) σ) := fun s hs => h s hs

theorem set {P : σ → Prop} {Q : PUnit → σ → Prop} {value : σ} (h : ∀ s, P s → Q ⟨⟩ value) :
    SOutcome allowed P Q (MonadStateOf.set value : StateT σ (Except String) PUnit) :=
  fun s hs => h s hs

theorem modify {P : σ → Prop} {Q : PUnit → σ → Prop} {f : σ → σ} (h : ∀ s, P s → Q ⟨⟩ (f s)) :
    SOutcome allowed P Q (MonadState.modifyGet (fun s => (PUnit.unit, f s)) :
      StateT σ (Except String) PUnit) := fun s hs => h s hs

theorem modify' {P : σ → Prop} {Q : PUnit → σ → Prop} {f : σ → σ} (h : ∀ s, P s → Q ⟨⟩ (f s)) :
    SOutcome allowed P Q (_root_.modify f : StateT σ (Except String) PUnit) := fun s hs => h s hs

theorem get_bind {P : σ → Prop} {Q : β → σ → Prop} {f : σ → StateT σ (Except String) β}
    (h : ∀ s, P s → SOutcome allowed (fun s' => s' = s ∧ P s') Q (f s)) :
    SOutcome allowed P Q (MonadState.get >>= f) := fun s hs => h s hs s ⟨rfl, hs⟩

theorem of_forall {P : σ → Prop} {Q : α → σ → Prop} {x : StateT σ (Except String) α}
    (h : ∀ s, P s → SOutcome allowed (fun s' => s' = s) Q x) : SOutcome allowed P Q x :=
  fun s hs => h s hs s rfl

theorem ite {P : σ → Prop} {Q : α → σ → Prop} {c : Prop} [Decidable c]
    {x y : StateT σ (Except String) α} (hx : c → SOutcome allowed P Q x)
    (hy : ¬c → SOutcome allowed P Q y) : SOutcome allowed P Q (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem lift {P : σ → Prop} {Q : α → σ → Prop} {x : Except String α} {R : α → Prop}
    (hx : Outcome allowed R x) (h : ∀ s, P s → ∀ a, R a → Q a s) :
    SOutcome allowed P Q (StateT.lift x) := by
  intro s hs
  cases x with
  | ok value => exact h s hs value hx
  | error message => exact hx

theorem liftM {P : σ → Prop} {Q : α → σ → Prop} {x : Except String α} {R : α → Prop}
    (hx : Outcome allowed R x) (h : ∀ s, P s → ∀ a, R a → Q a s) :
    SOutcome allowed P Q (MonadLift.monadLift x : StateT σ (Except String) α) :=
  lift hx h

theorem liftT {P : σ → Prop} {Q : α → σ → Prop} {x : Except String α} {R : α → Prop}
    (hx : Outcome allowed R x) (h : ∀ s, P s → ∀ a, R a → Q a s) :
    SOutcome allowed P Q (_root_.liftM x : StateT σ (Except String) α) :=
  lift hx h

theorem bind {P : σ → Prop} {R : α → σ → Prop} {Q : β → σ → Prop}
    {x : StateT σ (Except String) α} {f : α → StateT σ (Except String) β}
    (hx : SOutcome allowed P R x) (hf : ∀ a, SOutcome allowed (R a) Q (f a)) :
    SOutcome allowed P Q (x >>= f) := by
  intro s hs
  have h := hx s hs
  show Outcome allowed _ (StateT.bind x f s)
  unfold StateT.bind
  simp only [StateT.run] at h
  cases hrun : x s with
  | ok result =>
      rw [hrun] at h
      exact hf result.1 result.2 h
  | error message =>
      rw [hrun] at h
      exact h

theorem mono {P P' : σ → Prop} {Q Q' : α → σ → Prop} {wider : List String}
    {x : StateT σ (Except String) α} (hx : SOutcome allowed P Q x) (hP : ∀ s, P' s → P s)
    (hallowed : ∀ m ∈ allowed, m ∈ wider) (hQ : ∀ a s, Q a s → Q' a s) :
    SOutcome wider P' Q' x := fun s hs =>
  (hx s (hP s hs)).mono hallowed fun _ h => hQ _ _ h

theorem forIn {γ : Type u} (invariant : β → σ → Prop)
    (f : γ → β → StateT σ (Except String) (ForInStep β)) :
    ∀ (values : List γ) (init : β),
      (∀ value ∈ values, ∀ state, SOutcome allowed (invariant state)
        (fun step => invariant step.value) (f value state)) →
      SOutcome allowed (invariant init) invariant (ForIn.forIn values init f)
  | [], _, _ => fun s hs => hs
  | value :: rest, init, h => by
      rw [List.forIn_cons]
      refine bind (h value (by simp) init) fun step => ?_
      cases step with
      | done _ => exact pure fun _ hs => hs
      | yield next =>
          exact forIn invariant f rest next fun other hother =>
            h other (by simp [hother])

theorem forIn_array {γ : Type u} (invariant : β → σ → Prop)
    (f : γ → β → StateT σ (Except String) (ForInStep β)) (values : Array γ) (init : β)
    (h : ∀ value ∈ values.toList, ∀ state, SOutcome allowed (invariant state)
      (fun step => invariant step.value) (f value state)) :
    SOutcome allowed (invariant init) invariant (ForIn.forIn values init f) := by
  rw [← Array.forIn_toList]
  exact forIn invariant f values.toList init h

theorem mapM {γ : Type u} {P : σ → Prop} {Q : γ → α → Prop} (f : γ → StateT σ (Except String) α)
    (hf : ∀ value, SOutcome allowed P (fun result s => Q value result ∧ P s) (f value)) :
    ∀ (values : List γ),
      SOutcome allowed P (fun results s => Pointwise Q values results ∧ P s) (values.mapM f)
  | [] => pure fun _ hs => ⟨Pointwise.nil, hs⟩
  | value :: rest => by
      rw [List.mapM_cons]
      refine bind (hf value) fun result => ?_
      intro s ⟨hq, hp⟩
      exact (bind (Q := fun results s => Pointwise Q (value :: rest) results ∧ P s)
        (f := fun results => Pure.pure (result :: results)) (mapM f hf rest) fun _ =>
        pure fun _ h => ⟨Pointwise.cons hq h.1, h.2⟩) s hp

theorem forM {γ : Type u} {P : σ → Prop} (f : γ → StateT σ (Except String) PUnit) :
    ∀ (values : List γ), (∀ value ∈ values, SOutcome allowed P (fun _ s => P s) (f value)) →
      SOutcome allowed P (fun _ s => P s) (values.forM f)
  | [], _ => fun _ hs => hs
  | value :: rest, h => by
      simp only [List.forM]
      exact bind (h value (by simp)) fun _ =>
        forM f rest fun other hother => h other (by simp [hother])

theorem map {P : σ → Prop} {R : α → σ → Prop} {Q : β → σ → Prop}
    {x : StateT σ (Except String) α} {f : α → β}
    (hx : SOutcome allowed P R x) (hf : ∀ a s, R a s → Q (f a) s) :
    SOutcome allowed P Q (f <$> x) := by
  intro s hs
  have h := hx s hs
  show Outcome allowed _ (StateT.map f x s)
  unfold StateT.map
  simp only [StateT.run] at h
  cases hrun : x s with
  | ok result => rw [hrun] at h; exact hf _ _ h
  | error message => rw [hrun] at h; exact h

theorem forIn'_range'_aux {β : Type u} (invariant : Nat → β → σ → Prop) :
    ∀ (count start : Nat) (values : List Nat), values = List.range' start count → ∀ (init : β)
      (f : (i : Nat) → i ∈ values → β → StateT σ (Except String) (ForInStep β)),
      (∀ i (hi : i ∈ values) b, SOutcome allowed (invariant i b)
        (fun step s => ∃ next, step = .yield next ∧ invariant (i + 1) next s) (f i hi b)) →
      SOutcome allowed (invariant start init) (invariant (start + count)) (forIn' values init f)
  | 0, start, values, hv, init, f, _ => by
      subst hv; exact fun s hs => hs
  | count + 1, start, [], hv, _, _, _ => by simp [List.range'_succ] at hv
  | count + 1, start, value :: rest, hv, init, f, h => by
      simp only [List.range'_succ, List.cons.injEq] at hv
      obtain ⟨rfl, hrest⟩ := hv
      rw [List.forIn'_cons]
      refine bind (h value List.mem_cons_self init) fun step => ?_
      intro s ⟨next, hstep, hnext⟩
      subst hstep
      have := forIn'_range'_aux invariant count (value + 1) rest hrest next _ (fun i hi b =>
        h i (List.mem_cons_of_mem _ hi) b) s hnext
      rw [show value + 1 + count = value + (count + 1) by omega] at this
      exact this

/-- A loop over `[start, start + count)` that always yields, with an index-dependent invariant. -/
theorem forIn'_range' {β : Type u} (invariant : Nat → β → σ → Prop) (count start : Nat) (init : β)
    (f : (i : Nat) → i ∈ List.range' start count → β → StateT σ (Except String) (ForInStep β))
    (h : ∀ i (hi : i ∈ List.range' start count) b, SOutcome allowed (invariant i b)
      (fun step s => ∃ next, step = .yield next ∧ invariant (i + 1) next s) (f i hi b)) :
    SOutcome allowed (invariant start init) (invariant (start + count))
      (forIn' (List.range' start count) init f) :=
  forIn'_range'_aux invariant count start _ rfl init f h

end SOutcome

end CompCert4Lean.Allocator.Complete
