import CompCert4Lean.Allocator.Complete.SpillReuse

set_option autoImplicit false

/-!
# Reload equations hold their current values' keys in the filtered holds

`SpillReuse` shows that reload-equation temporaries hold their values' keys in the *unfiltered*
holds. In the annotation's own holds (`holdsStep`), defining a range root removes its keys from
every temporary. An equation whose value is another range root of the same register then loses
its key, but that value is stale: the register's current range is the one just defined.

Here the invariant asks for the key only for equations whose value is *current*. A value is
current when it was current at the start of the block, or has been defined in the block so far,
and the code emitted so far defines no other range root with one of its keys (`Cur`). Between
emitting a definition of a root and killing its equations, that root is *pending* (`PK`).
-/

namespace CompCert4Lean.Allocator.Complete.FilteredReuse

open Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation SpillTraversal SpillShape SpillReuse

/-! ## The filtered holds step -/

section StepFacts

variable {origin : Array (List Nat)}

theorem nonroot_origin {x : Nat} (h : NonRoot origin x) : origin[x]?.getD [] = [] := by
  cases ho : origin[x]? with
  | none => rfl
  | some l =>
      cases l with
      | nil => rfl
      | cons k l => exact absurd ho (h k l)

theorem getD_holds_map (G : Holds) (f : Nat → List Nat → List Nat) (y : Nat)
    (hf : ∀ z, f z [] = []) : (G.map f).getD y [] = f y (G.getD y []) := by
  rw [Std.TreeMap.getD_map, Std.TreeMap.getD_eq_getD_getElem?]
  cases G[y]? with
  | none => simp [hf]
  | some l => rfl

/-- `setHolds` at `x` keeps the keys of another variable outside `x`'s origin. -/
theorem setHolds_keep {x y : Nat} {keys : List Nat} {G : Holds} (h : x ≠ y) {k : Nat}
    (hk : k ∈ G.getD y []) (hko : k ∉ origin[x]?.getD []) :
    k ∈ (setHolds origin x keys G).getD y [] := by
  unfold setHolds
  split
  · rename_i d hd
    rw [getD_holds_map _ _ _ (fun _ => rfl)]
    refine List.mem_filter.2 ⟨hk, ?_⟩
    rw [hd] at hko
    simpa using hko
  · rw [Std.TreeMap.getD_insert]
    split
    · next he => rw [Nat.compare_eq_eq] at he; exact absurd he h
    · exact hk

theorem setHolds_self {x : Nat} {keys : List Nat} {G : Holds} (hx : NonRoot origin x) :
    (setHolds origin x keys G).getD x [] = keys := by
  unfold setHolds
  split
  · next d hd => exact absurd hd (hx _ _)
  · rw [Std.TreeMap.getD_insert]
    split
    · rfl
    · next he => exact absurd (Nat.compare_eq_eq.2 rfl) he

/-- The variables `holdsStep` sets at `ins`: its definitions, and a spill's source. -/
def hitVars : XInstruction → List Nat
  | .spill tmp v => [v, tmp]
  | ins => xtlDefs ins

/-- No key of a variable `ins` sets. -/
def Unhit (origin : Array (List Nat)) (ins : XInstruction) (k : Nat) : Prop :=
  ∀ d ∈ hitVars ins, k ∉ origin[d]?.getD []

theorem foldl_pairs_keep (t k : Nat) :
    ∀ (l : List (Nat × List Nat)) (G : Holds), (∀ p ∈ l, p.1 ≠ t ∧ k ∉ origin[p.1]?.getD []) →
      k ∈ G.getD t [] →
      k ∈ (l.foldl (fun holds (p : Nat × List Nat) => match p with
        | (d, keys) => setHolds origin d keys holds) G).getD t []
  | [], _, _, hk => hk
  | (d, keys) :: rest, G, h, hk => by
      simp only [List.foldl_cons]
      refine foldl_pairs_keep t k rest _ (fun p hp => h p (by simp [hp])) ?_
      have := h (d, keys) (by simp)
      exact setHolds_keep this.1 hk this.2

theorem foldl_list_keep (t k : Nat) :
    ∀ (l : List Nat) (G : Holds), (∀ d ∈ l, d ≠ t ∧ k ∉ origin[d]?.getD []) →
      k ∈ G.getD t [] →
      k ∈ (l.foldl (fun holds d => setHolds origin d [] holds) G).getD t []
  | [], _, _, hk => hk
  | d :: rest, G, h, hk => by
      simp only [List.foldl_cons]
      refine foldl_list_keep t k rest _ (fun d' hd => h d' (by simp [hd])) ?_
      have := h d (by simp)
      exact setHolds_keep this.1 hk this.2

/-- A non-root keeps a key across an instruction that defines neither it nor a root with that
key. -/
theorem step_keep {t k : Nat} {G : Holds} {ins : XInstruction} (ht : NonRoot origin t)
    (hdef : t ∉ xtlDefs ins) (hun : Unhit origin ins k) (hk : k ∈ G.getD t []) :
    k ∈ (holdsStep origin G ins).getD t [] := by
  cases ins with
  | move s d | reload s d =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      exact setHolds_keep (Ne.symm hdef) hk (hun d (by simp [hitVars, xtlDefs]))
  | spill tmp v =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      simp only [holdsStep]
      have h1 := setHolds_keep (keys := []) (Ne.symm hdef) hk (hun v (by simp [hitVars]))
      by_cases htmp : tmp = t
      · subst htmp
        rw [setHolds_self ht, holdsOf_nonroot ht]
        exact List.mem_append_left _ h1
      · exact setHolds_keep htmp h1 (hun tmp (by simp [hitVars]))
  | parmove sources destinations _ _ =>
      simp only [xtlDefs] at hdef
      simp only [holdsStep]
      exact foldl_pairs_keep t k _ _ (fun p hp => ⟨fun e => hdef (e ▸ mem_zip_fst hp),
        hun p.1 (by simpa [hitVars, xtlDefs] using mem_zip_fst hp)⟩) hk
  | op _ _ d | load _ _ _ d =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      exact setHolds_keep (Ne.symm hdef) hk (hun d (by simp [hitVars, xtlDefs]))
  | call _ _ _ results =>
      simp only [xtlDefs] at hdef
      exact foldl_list_keep t k _ _ (fun d hd => ⟨fun e => hdef (e ▸ hd),
        hun d (by simpa [hitVars, xtlDefs] using hd)⟩) hk
  | builtin _ _ result =>
      simp only [xtlDefs] at hdef
      exact foldl_list_keep t k _ _ (fun d hd => ⟨fun e => hdef (e ▸ hd),
        hun d (by simpa [hitVars, xtlDefs] using hd)⟩) hk
  | store | tailcall | cond | jumptable | ret | branch => exact hk

theorem step_spill {t v : Nat} {G : Holds} (ht : NonRoot origin t) :
    ∀ k ∈ origin[v]?.getD [], k ∈ (holdsStep origin G (.spill t v)).getD t [] := by
  intro k hk
  simp only [holdsStep]
  rw [setHolds_self ht]
  by_cases hc : (holdsOf origin (setHolds origin v [] G) t).contains k = true
  · exact List.mem_append_left _ (List.contains_iff_mem.1 hc)
  · refine List.mem_append_right _ (List.mem_filter.2 ⟨origin_sub_holdsOf hk, ?_⟩)
    simpa using hc

theorem step_reload {t v : Nat} {G : Holds} (ht : NonRoot origin t) :
    ∀ k ∈ origin[v]?.getD [], k ∈ (holdsStep origin G (.reload v t)).getD t [] := by
  intro k hk
  simp only [holdsStep]
  rw [setHolds_self ht]
  exact origin_sub_holdsOf hk

end StepFacts

/-! ## The invariant inside one instruction -/

section Inv

variable (origin : Array (List Nat)) (V : Nat) (H : Holds) (B : Nat → Prop) (D : List Nat)

/-- No variable `code` sets, other than `v`, has a key of `v`. -/
def CurC (code : List XInstruction) (v : Nat) : Prop :=
  ∀ y ∈ code, ∀ d ∈ hitVars y, d ≠ v → ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD []

/-- `v` is current after `code`: current at the block start (`B`) or defined by `code`, and no
other variable `code` sets shares a key with it. -/
def Cur (code : List XInstruction) (v : Nat) : Prop :=
  (B v ∨ ∃ y ∈ code, v ∈ xtlDefs y) ∧ CurC origin code v

/-- The filtered holds after the code emitted so far, from `H`. -/
def HofF (s : SpillState) : Holds := s.code.toList.foldl (holdsStep origin) H

/-- `SpillReuse.Inv` on the filtered holds, for current values not pending a kill (`PK`). Every
equation temporary is fresh or in `Low`; every variable the code sets is fresh or in `D`. -/
def InvF (m : Nat) (Pend : List (Nat × Nat)) (PK Low : List Nat) (s : SpillState) : Prop :=
  V ≤ m ∧ m ≤ s.variables.size ∧ (∀ p ∈ Pend, V ≤ p.1 ∧ p.1 < s.variables.size) ∧
  (∀ e ∈ s.equations, V ≤ e.temporary → e.temporary < s.variables.size ∧
    (∀ p ∈ Pend, p.1 = e.temporary → p.2 = e.value) ∧
    (¬ Pends Pend e.temporary → e.value ∉ PK → Cur origin B s.code.toList e.value →
      OK origin e (HofF origin H s))) ∧
  (∀ e ∈ s.equations, V ≤ e.temporary ∨ e.temporary ∈ Low) ∧
  ∀ y ∈ s.code.toList, ∀ d ∈ hitVars y, V ≤ d ∨ d ∈ D

end Inv

section InvFacts

variable {origin : Array (List Nat)} {V : Nat} {H : Holds} {B : Nat → Prop} {D : List Nat}
  {m : Nat}
  {Pend : List (Nat × Nat)} {PK Low : List Nat}

theorem InvF.frame {s s' : SpillState} (h : InvF origin V H B D m Pend PK Low s)
    (hv : s'.variables = s.variables) (hc : s'.code = s.code)
    (he : ∀ e ∈ s'.equations, ∃ o ∈ s.equations, e.value = o.value ∧ e.temporary = o.temporary) :
    InvF origin V H B D m Pend PK Low s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hH : HofF origin H s' = HofF origin H s := by simp only [HofF, hc]
  refine ⟨h1, hv ▸ h2, fun p hp => hv ▸ h3 p hp, fun e hee hV => ?_, fun e hee => ?_,
    by rw [hc]; exact h6⟩
  · obtain ⟨o, ho, hval, htmp⟩ := he e hee
    obtain ⟨a, b, c⟩ := h4 o ho (htmp ▸ hV)
    refine ⟨hv ▸ htmp ▸ a, fun p hp ht => hval ▸ b p hp (htmp ▸ ht), fun hn hpk hcur => ?_⟩
    rw [hH]
    intro k hk
    rw [htmp]
    exact c (htmp ▸ hn) (hval ▸ hpk) (by rw [hc] at hcur; exact hval ▸ hcur) k (hval ▸ hk)
  · obtain ⟨o, ho, -, htmp⟩ := he e hee
    rw [htmp]; exact h5 o ho

theorem InvF.pend {s : SpillState} (h : InvF origin V H B D m Pend PK Low s) {t v : Nat} (ht : V ≤ t)
    (hlt : t < s.variables.size) (hab : ∀ e ∈ s.equations, e.temporary ≠ t) :
    InvF origin V H B D m ((t, v) :: Pend) PK Low s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun p hp => ?_, fun e he hV => ?_, h5⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ht, hlt⟩
    · exact h3 p hp
  · obtain ⟨a, b, c⟩ := h4 e he hV
    refine ⟨a, fun p hp hpt => ?_, fun hn => c fun ⟨p, hp, hpt⟩ => hn ⟨p, by simp [hp], hpt⟩⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact absurd hpt.symm (hab e he)
    · exact b p hp hpt

/-- Pending temporaries can be dropped once those with an equation hold their value's keys. -/
theorem InvF.unpend {s : SpillState} {P' : List (Nat × Nat)}
    (h : InvF origin V H B D m (P' ++ Pend) PK Low s)
    (hok : ∀ p ∈ P', (∃ e ∈ s.equations, e.temporary = p.1) → p.2 ∉ PK →
      Cur origin B s.code.toList p.2 →
      OK origin { value := p.2, temporary := p.1 } (HofF origin H s)) :
    InvF origin V H B D m Pend PK Low s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun p hp => h3 p (by simp [hp]), fun e he hV => ?_, h5⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  refine ⟨a, fun p hp hpt => b p (by simp [hp]) hpt, fun hn hpk hcur => ?_⟩
  by_cases hq : Pends P' e.temporary
  · obtain ⟨p, hp, hpt⟩ := hq
    have hval := b p (by simp [hp]) hpt
    intro k hk
    have := hok p hp ⟨e, he, hpt.symm⟩ (hval ▸ hpk) (hval ▸ hcur) k (by simpa [hval] using hk)
    simpa [hpt] using this
  · refine c (fun ⟨p, hp, hpt⟩ => ?_) hpk hcur
    rcases List.mem_append.1 hp with hp | hp
    · exact hq ⟨p, hp, hpt⟩
    · exact hn ⟨p, hp, hpt⟩

theorem InvF.perm {P1 P2 : List (Nat × Nat)} {s : SpillState}
    (h : InvF origin V H B D m P1 PK Low s) (hp : ∀ p, p ∈ P1 ↔ p ∈ P2) :
    InvF origin V H B D m P2 PK Low s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun p hq => h3 p ((hp p).2 hq), fun e he hV => ?_, h5⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  exact ⟨a, fun p hq hpt => b p ((hp p).2 hq) hpt,
    fun hn => c fun ⟨p, hq, hpt⟩ => hn ⟨p, (hp p).1 hq, hpt⟩⟩

theorem InvF.push {s : SpillState} (h : InvF origin V H B D m Pend PK Low s) (info : Variable) :
    InvF origin V H B D m Pend PK Low { s with variables := s.variables.push info } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, by simp; omega, fun p hp => ?_, fun e he hV => ?_, h5⟩
  · have := h3 p hp; simp; omega
  · obtain ⟨a, b, c⟩ := h4 e he hV
    exact ⟨by simp; omega, b, c⟩

/-- Pending kills of values no fresh equation has can be dropped. -/
theorem InvF.pk_drop {s : SpillState} {PK' : List Nat} (h : InvF origin V H B D m Pend PK Low s)
    (hd : ∀ e ∈ s.equations, V ≤ e.temporary → e.value ∈ PK → e.value ∈ PK') :
    InvF origin V H B D m Pend PK' Low s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun e he hV => ?_, h5⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  exact ⟨a, b, fun hn hpk => c hn fun hm => hpk (hd e he hV hm)⟩

theorem InvF.pk_mono {s : SpillState} {PK' : List Nat} (h : InvF origin V H B D m Pend PK Low s)
    (hsub : ∀ v ∈ PK, v ∈ PK') : InvF origin V H B D m Pend PK' Low s :=
  h.pk_drop fun _ _ _ hm => hsub _ hm

theorem InvF.low_drop {s : SpillState} {Low' : List Nat} (h : InvF origin V H B D m Pend PK Low s)
    (hd : ∀ e ∈ s.equations, e.temporary ∈ Low → V ≤ e.temporary ∨ e.temporary ∈ Low') :
    InvF origin V H B D m Pend PK Low' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, fun e he => ?_, h6⟩
  rcases h5 e he with h | h
  · exact .inl h
  · exact hd e he h

end InvFacts

/-! ## The spill monad's primitives -/

theorem xtlDefs_sub_hitVars (y : XInstruction) : ∀ x ∈ xtlDefs y, x ∈ hitVars y := by
  intro x hx
  cases y <;> simp_all [hitVars, xtlDefs]

/-- No equation with a fresh, non-pending temporary has value `d`. -/
def NoEq (V : Nat) (Pend : List (Nat × Nat)) (d : Nat) (E : List Equation) : Prop :=
  ∀ e ∈ E, V ≤ e.temporary → ¬ Pends Pend e.temporary → e.value ≠ d

section Prims

variable {origin : Array (List Nat)} {V : Nat} {H : Holds} {B : Nat → Prop} {D : List Nat}
  {m : Nat}
  {Pend : List (Nat × Nat)} {PK Low : List Nat}

theorem cur_push {code : List XInstruction} {y : XInstruction} {v : Nat}
    (h : Cur origin B (code ++ [y]) v) (hv : v ∉ hitVars y) :
    Cur origin B code v ∧ ∀ d ∈ hitVars y, ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD [] := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨h1.imp id fun ⟨z, hz, hvz⟩ => ⟨z, ?_, hvz⟩, fun z hz => h2 z (List.mem_append_left _ hz)⟩,
    fun d hd => h2 y (by simp) d hd fun e => hv (e ▸ hd)⟩
  rcases List.mem_append.1 hz with hz | hz
  · exact hz
  · simp only [List.mem_singleton] at hz
    subst hz
    exact absurd (xtlDefs_sub_hitVars _ _ hvz) hv

theorem trimF (maxAge : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables)
      (modify fun state => { state with equations := trimEquations 3 maxAge state.equations } :
        SpillM Unit) :=
  SOutcome.modify' fun s ⟨h, hf⟩ =>
    ⟨h.frame rfl rfl fun e he => trimEquations_mem 3 maxAge s.equations e he, hf⟩

theorem clearF (PK' Low' : List Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables)
      (fun _ s => InvF origin V H B D m Pend PK' Low' s ∧ F s.code s.variables)
      (modify fun state => { state with equations := [] } : SpillM Unit) :=
  SOutcome.modify' fun s ⟨h, hf⟩ =>
    ⟨((h.frame (s' := { s with equations := [] }) rfl rfl fun e he => by simp at he).pk_drop
      fun e he => by simp at he).low_drop fun e he => by simp at he, hf⟩

theorem killF (value : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables ∧
        ∀ e ∈ s.equations, e.value ≠ value ∧ e.temporary ≠ value) (killValue value) := by
  refine SOutcome.modify' fun s ⟨h, hf⟩ => ⟨h.frame rfl rfl fun e he => ?_, hf, fun e he => ?_⟩
  · simp only [killEquation, List.mem_filter] at he
    exact ⟨e, he.1, rfl, rfl⟩
  · simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
    exact he.2

/-- Killing a value ends its pending kill. -/
theorem kill_unpk (value : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend (value :: PK) Low s ∧ F s.code s.variables)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables ∧
        ∀ e ∈ s.equations, e.value ≠ value ∧ e.temporary ≠ value) (killValue value) :=
  SOutcome.mono (killF value F) (fun _ h => h) (fun _ h => h) fun _ _ ⟨h, hf, hk⟩ =>
    ⟨h.pk_drop fun e he _ hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · exact absurd hm (hk e he).1
      · exact hm, hf, hk⟩

theorem kill_unpk' (value : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend (value :: PK) Low s ∧ F s.code s.variables)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables) (killValue value) :=
  SOutcome.mono (kill_unpk value F) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1⟩

theorem killF' (value : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables) (killValue value) :=
  SOutcome.mono (killF value F) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1⟩

theorem rememberFe (value temporary : Nat) (F : Array XInstruction → Array Variable → Prop)
    (Fe : List Equation → Prop) (hfun : ∀ p ∈ Pend, p.1 = temporary → p.2 = value) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables ∧
        (V ≤ temporary ∨ temporary ∈ Low) ∧ (V ≤ temporary → temporary < s.variables.size ∧
          (¬ Pends Pend temporary → value ∉ PK → Cur origin B s.code.toList value →
            OK origin { value, temporary } (HofF origin H s))) ∧
        Fe ({ value, temporary } :: s.equations))
      (fun _ s => (InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables) ∧ Fe s.equations)
      (rememberValue value temporary) := by
  refine SOutcome.modify' fun s ⟨⟨h1, h2, h3, h4, h5, h6⟩, hf, hl, ht, hfe⟩ =>
    ⟨⟨⟨h1, h2, h3, fun e he hV => ?_, fun e he => ?_, h6⟩, hf⟩, hfe⟩
  · rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨a, b⟩ := ht hV
      exact ⟨a, hfun, b⟩
    · exact h4 e he hV
  · rcases List.mem_cons.1 he with rfl | he
    · exact hl
    · exact h5 e he

theorem rememberF (value temporary : Nat) (F : Array XInstruction → Array Variable → Prop)
    (hfun : ∀ p ∈ Pend, p.1 = temporary → p.2 = value) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables ∧
        (V ≤ temporary ∨ temporary ∈ Low) ∧ (V ≤ temporary → temporary < s.variables.size ∧
          (¬ Pends Pend temporary → value ∉ PK → Cur origin B s.code.toList value →
            OK origin { value, temporary } (HofF origin H s))))
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ F s.code s.variables)
      (rememberValue value temporary) :=
  SOutcome.mono (rememberFe value temporary F (fun _ => True) hfun)
    (fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, d, trivial⟩) (fun _ h => h) fun _ _ h => h.1

theorem emitF (hroot : ∀ x, V ≤ x → NonRoot origin x) (ins : XInstruction) (G : Holds)
    (Fv : Array XInstruction → Array Variable → List Equation → Prop)
    (hD : ∀ d ∈ hitVars ins, V ≤ d ∨ d ∈ D) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ HofF origin H s = G ∧
        Fv (s.code.push ins) s.variables s.equations ∧
        (∀ x ∈ xtlDefs ins, V ≤ x → Pends Pend x ∨ ∀ e ∈ s.equations, e.temporary ≠ x) ∧
        (∀ d ∈ hitVars ins, NonRoot origin d ∨ d ∈ PK ∨ NoEq V Pend d s.equations))
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ HofF origin H s = holdsStep origin G ins ∧
        Fv s.code s.variables s.equations)
      (emitSpill ins) := by
  refine SOutcome.modify' fun s ⟨⟨h1, h2, h3, h4, h5, h6⟩, hG, hFv, hdef, hhit⟩ => ?_
  have hH : HofF origin H { s with code := s.code.push ins } = holdsStep origin G ins := by
    simp only [HofF, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hG]; rfl
  refine ⟨⟨h1, h2, h3, fun e he hV => ?_, h5, fun y hy => ?hy⟩, hH, hFv⟩
  case hy =>
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact h6 y hy
    · exact hD
  obtain ⟨a, b, c⟩ := h4 e he hV
  refine ⟨a, b, fun hn hpk hcur => ?_⟩
  rw [hH]
  replace hcur : Cur origin B (s.code.toList ++ [ins]) e.value := by simpa using hcur
  by_cases hm : e.value ∈ hitVars ins
  · rcases hhit _ hm with h | h | h
    · intro k hk; rw [nonroot_origin h] at hk; cases hk
    · exact absurd h hpk
    · exact absurd rfl (h e he hV hn)
  · obtain ⟨hc1, hc2⟩ := cur_push hcur hm
    intro k hk
    have hnd : e.temporary ∉ xtlDefs ins := fun hx => by
      rcases hdef _ hx hV with hp | hab
      · exact hn hp
      · exact hab e he rfl
    exact step_keep (hroot _ hV) hnd (fun d hd hkd => hc2 d hd k hkd hk)
      (hG ▸ c hn hpk hc1 k hk)

theorem spillTemporaryF (value : Nat) (G : Holds) (E0 : List Equation) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ HofF origin H s = G ∧
        s.equations = E0)
      (fun r s => InvF origin V H B D m Pend PK Low s ∧ HofF origin H s = G ∧ s.equations = E0 ∧
        V ≤ r ∧ r < s.variables.size ∧
        (∀ e ∈ s.equations, e.temporary ≠ r) ∧ ¬ Pends Pend r) (spillTemporary value) := by
  intro state ⟨hi, hG, hE⟩
  unfold spillTemporary
  cases hv : state.variables[value]? with
  | none =>
      simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.bind, Except.pure, hv]
      show _ ∈ spillErrors; simp [spillErrors]
  | some info =>
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.bind, Except.pure, set, StateT.set, StateT.pure, hv]
    have hpush := hi.push { type := info.type }
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hi
    refine ⟨hpush, hG, hE, by omega, by simp, fun e he => ?_, fun ⟨p, hp, hpt⟩ => ?_⟩
    · by_cases hV : V ≤ e.temporary
      · have := (h4 e he hV).1; omega
      · omega
    · have := (h3 p hp).2; omega

theorem reloadValueF (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (value : Nat) :
    SOutcome spillErrors (InvF origin V H B D m Pend PK Low)
      (fun r s => InvF origin V H B D m Pend PK Low s ∧
        ((r = value ∧ spilled.contains value = false) ∨
          ((V ≤ r ∨ r ∈ Low) ∧ (V ≤ r → r < s.variables.size))))
      (reloadValue spilled value) := by
  unfold reloadValue
  refine SOutcome.ite (fun hc => SOutcome.pure fun s hs => ⟨hs, .inl ⟨rfl, by simpa using hc⟩⟩)
    fun _ => ?_
  refine SOutcome.get_bind fun current _ => ?_
  split
  · rename_i equation hfind
    refine SOutcome.bind (SOutcome.modify' (Q := fun _ s => InvF origin V H B D m Pend PK Low s ∧
      (V ≤ equation.temporary ∨ equation.temporary ∈ Low) ∧
      (V ≤ equation.temporary → equation.temporary < s.variables.size)) fun s hs => ?_) fun _ =>
        SOutcome.pure fun _ hs => ⟨hs.1, .inr hs.2⟩
    obtain ⟨rfl, hs⟩ := hs
    exact ⟨hs.frame rfl rfl fun e he => ⟨e, he, rfl, rfl⟩,
      hs.2.2.2.2.1 equation (List.mem_of_find?_eq_some hfind),
      fun hV => (hs.2.2.2.1 equation (List.mem_of_find?_eq_some hfind) hV).1⟩
  · refine SOutcome.bind (SOutcome.mono (spillTemporaryF value (HofF origin H current)
      current.equations) (fun s hs => ⟨hs.2, hs.1 ▸ rfl, hs.1 ▸ rfl⟩) (fun _ h => h)
      fun _ _ h => h) fun temporary => ?_
    refine SOutcome.of_forall fun s ⟨hs, _, _, hV, hlt, hab, hnp⟩ => ?_
    refine SOutcome.bind (SOutcome.mono
      (emitF (H := H) (m := m) (Pend := Pend) (PK := PK) (Low := Low) (B := B) (D := D) hroot (.reload value temporary)
        (HofF origin H s) (fun _ vs _ => temporary < vs.size) (fun d hd => .inl (by
          simp only [hitVars, xtlDefs, List.mem_singleton] at hd; exact hd ▸ hV)))
      (fun s' h => ?_) (fun _ h => h) fun _ _ h => h) fun _ => ?_
    · subst h
      refine ⟨hs, rfl, hlt, fun x hx _ => .inr ?_, fun d hd => .inl ?_⟩
      · simp only [xtlDefs, List.mem_singleton] at hx
        subst hx; exact hab
      · simp only [hitVars, xtlDefs, List.mem_singleton] at hd
        subst hd; exact hroot _ hV
    refine SOutcome.bind (SOutcome.mono (rememberF (H := H) (m := m) (B := B) (PK := PK) (Low := Low)
      (F := fun _ vs => temporary < vs.size)
      value temporary (fun p hp hpt => absurd ⟨p, hp, hpt⟩ hnp)) (fun s' h => ?_) (fun _ h => h)
      fun _ _ h => h) fun _ => SOutcome.pure fun _ h => ⟨h.1, .inr ⟨.inl hV, fun _ => h.2⟩⟩
    obtain ⟨hi, hH, hlt'⟩ := h
    refine ⟨hi, hlt', .inl hV, fun _ => ⟨hlt', fun _ _ _ => ?_⟩⟩
    rw [hH]
    exact step_reload (hroot _ hV)

theorem reloadValuesF (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (values : List Nat) :
    SOutcome spillErrors (InvF origin V H B D m Pend PK Low) (fun _ s => InvF origin V H B D m Pend PK Low s)
      (values.mapM (reloadValue spilled)) :=
  SOutcome.mono (SOutcome.mapM (Q := fun _ _ => True) _ (fun v => SOutcome.mono
    (reloadValueF hroot spilled v) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨trivial, h.1⟩)
    values) (fun _ h => h) (fun _ h => h) fun _ _ h => h.2

theorem reloadBuiltinF (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet) :
    ∀ (argument : builtin_arg Nat),
      SOutcome spillErrors (InvF origin V H B D m Pend PK Low) (fun _ s => InvF origin V H B D m Pend PK Low s)
        (reloadBuiltin spilled argument)
  | .BA value => by
      unfold reloadBuiltin
      exact SOutcome.bind (reloadValueF hroot spilled value) fun _ =>
        SOutcome.pure fun _ h => h.1
  | .BA_splitlong first second | .BA_addptr first second => by
      unfold reloadBuiltin
      exact SOutcome.bind (reloadBuiltinF hroot spilled first) fun _ =>
        SOutcome.bind (reloadBuiltinF hroot spilled second) fun _ => SOutcome.pure fun _ h => h
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin
      exact SOutcome.pure fun _ h => h

theorem reloadBuiltinsF (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (arguments : List (builtin_arg Nat)) :
    SOutcome spillErrors (InvF origin V H B D m Pend PK Low) (fun _ s => InvF origin V H B D m Pend PK Low s)
      (arguments.mapM (reloadBuiltin spilled)) :=
  SOutcome.mono (SOutcome.mapM (Q := fun _ _ => True) _ (fun a => SOutcome.mono
    (reloadBuiltinF hroot spilled a) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨trivial, h⟩)
    arguments) (fun _ h => h) (fun _ h => h) fun _ _ h => h.2
/-- Equations with one of `vals` as value have pending temporaries. -/
def KillP (P' : List (Nat × Nat)) (vals : List Nat) (E : List Equation) : Prop :=
  ∀ e ∈ E, e.value ∈ vals → Pends P' e.temporary

/-- Equations are old ones (`E0`) or have pending temporaries. -/
def FromP (P' : List (Nat × Nat)) (E0 E : List Equation) : Prop :=
  ∀ e ∈ E, e ∈ E0 ∨ Pends P' e.temporary

/-- A pending temporary followed by another of the same value has no equation. -/
def Ord (E : List Equation) : List (Nat × Nat) → Prop
  | [] => True
  | p :: rest => (∀ q ∈ rest, q.2 = p.2 → ∀ e ∈ E, e.temporary ≠ p.1) ∧ Ord E rest

theorem ord_append (E : List Equation) : ∀ (P1 P2 : List (Nat × Nat)), Ord E P1 → Ord E P2 →
    (∀ p ∈ P1, ∀ q ∈ P2, q.2 = p.2 → ∀ e ∈ E, e.temporary ≠ p.1) → Ord E (P1 ++ P2)
  | [], _, _, h2, _ => h2
  | p :: P1, P2, ⟨h1a, h1b⟩, h2, hx => by
      refine ⟨fun q hq hqp => ?_, ord_append E P1 P2 h1b h2 fun p' hp' => hx p' (by simp [hp'])⟩
      rcases List.mem_append.1 hq with hq | hq
      · exact h1a q hq hqp
      · exact hx p (by simp) q hq hqp

theorem ord_mono {E1 E2 : List Equation} : ∀ (P : List (Nat × Nat)), Ord E1 P →
    (∀ e ∈ E2, ∀ p ∈ P, e.temporary = p.1 → e ∈ E1) → Ord E2 P
  | [], _, _ => trivial
  | p :: P, ⟨ha, hb⟩, h => ⟨fun q hq hqp e he hep => ha q hq hqp e (h e he p (by simp) hep) hep,
      ord_mono P hb fun e he p' hp' => h e he p' (by simp [hp'])⟩

theorem ord_before {E : List Equation} {p : Nat × Nat} {R : List (Nat × Nat)} :
    ∀ (A : List (Nat × Nat)), Ord E (A ++ p :: R) → ∀ q ∈ A, p.2 = q.2 →
      ∀ e ∈ E, e.temporary ≠ q.1
  | [], _, q, hq, _ => by simp at hq
  | a :: A, ⟨ha, hb⟩, q, hq, hpq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ha p (by simp) hpq
      · exact ord_before A hb q hq hpq

theorem saveValueF (spilled : IndexSet) (value : Nat) (hv : value < V)
    (Pend : List (Nat × Nat)) (E0 : List Equation) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ s.equations = E0)
      (fun r s => ∃ P', InvF origin V H B D m (P' ++ Pend) PK Low s ∧ r.2 = spillsOf P' ∧
        NewPend V Pend P' ∧ (r.1 = value ∨ Pends P' r.1) ∧ (P' = [] ∨ P' = [(r.1, value)]) ∧
        KillP P' [value] s.equations ∧ FromP P' E0 s.equations)
      (saveValue spilled value) := by
  unfold saveValue
  refine SOutcome.bind (SOutcome.modify' (Q := fun _ s => InvF origin V H B D m Pend PK Low s ∧
    (∀ e ∈ s.equations, e ∈ E0) ∧ ∀ e ∈ s.equations, e.value ≠ value ∧ e.temporary ≠ value)
    fun s ⟨hs, hE⟩ => ?_) fun _ => ?_
  · subst hE
    refine ⟨hs.frame rfl rfl fun e he => ⟨e, (List.mem_filter.1 he).1, rfl, rfl⟩,
      fun e he => (List.mem_filter.1 he).1, fun e he => ?_⟩
    simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
    exact he.2
  refine SOutcome.ite (fun _ => SOutcome.pure fun s ⟨hs, hsub, hk⟩ =>
    ⟨[], by simpa using hs, rfl, fun _ h => by simp at h, .inl rfl, .inl rfl,
      fun e he hm => absurd (List.mem_singleton.1 hm) (hk e he).1,
      fun e he => .inl (hsub e he)⟩) fun _ => ?_
  refine SOutcome.of_forall fun s0 ⟨hs0, hsub0, hk0⟩ => ?_
  refine SOutcome.bind (SOutcome.mono (spillTemporaryF (B := B) (m := m) (Pend := Pend) (PK := PK)
    (Low := Low) value (HofF origin H s0) s0.equations)
    (fun s h => by subst h; exact ⟨hs0, rfl, rfl⟩) (fun _ h => h) fun _ _ h => h) fun temporary => ?_
  refine SOutcome.of_forall fun s ⟨hs, _, hE, hV, hlt, hab, hnp⟩ => ?_
  have hp : InvF origin V H B D m ((temporary, value) :: Pend) PK Low s := hs.pend hV hlt hab
  have hpt : Pends [(temporary, value)] temporary := ⟨_, List.mem_singleton_self _, rfl⟩
  refine SOutcome.bind (SOutcome.mono (rememberFe (H := H) (m := m) (B := B) (PK := PK) (Low := Low)
    (Pend := (temporary, value) :: Pend) (F := fun _ _ => True)
    (Fe := fun E => KillP [(temporary, value)] [value] E ∧ FromP [(temporary, value)] E0 E)
    value temporary ?_)
    (fun s' h => by
      subst h
      refine ⟨hp, trivial, .inl hV, fun _ => ⟨hlt, fun hn => absurd ⟨_, List.mem_cons_self, rfl⟩ hn⟩,
        fun e he hm => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact hpt
        · rw [hE] at he; exact absurd (List.mem_singleton.1 hm) (hk0 e he).1
      · rcases List.mem_cons.1 he with rfl | he
        · exact .inr hpt
        · rw [hE] at he; exact .inl (hsub0 e he))
    (fun _ h => h) fun _ _ h => h) fun _ => SOutcome.pure fun _ h =>
      ⟨[(temporary, value)], h.1.1, rfl, fun p hq => ?_, .inr hpt, .inr rfl, h.2.1, h.2.2⟩
  · intro p hq hpt'
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · exact absurd ⟨p, hq, hpt'⟩ hnp
  · simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨hV, hv, hnp⟩

theorem saveBuiltinF (spilled : IndexSet) :
    ∀ (result : builtin_res Nat), (∀ y ∈ params_of_builtin_res result, y < V) →
      ∀ (Pend : List (Nat × Nat)) (E0 : List Equation),
      SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ s.equations = E0)
        (fun r s => ∃ P', InvF origin V H B D m (P' ++ Pend) PK Low s ∧ r.2 = spillsOf P' ∧
          NewPend V Pend P' ∧
          (∀ y ∈ params_of_builtin_res r.1, y ∈ params_of_builtin_res result ∨ Pends P' y) ∧
          (∀ p ∈ P', p.2 ∈ params_of_builtin_res result) ∧
          KillP P' (params_of_builtin_res result) s.equations ∧ FromP P' E0 s.equations ∧
          Ord s.equations P')
        (saveBuiltin spilled result)
  | .BR value, hres, Pend, E0 => by
      unfold saveBuiltin
      have hv : value < V := hres value (by simp [params_of_builtin_res])
      refine SOutcome.bind (saveValueF spilled value hv Pend E0) fun r =>
        SOutcome.pure fun _ ⟨P', hi, hc, hn, hr, hP, hk, hf⟩ =>
          ⟨P', hi, hc, hn, fun y hy => ?_, fun p hp => ?_, hk, hf, ?_⟩
      · simp only [params_of_builtin_res, List.mem_singleton] at hy ⊢
        subst hy
        exact hr
      · rcases hP with rfl | rfl
        · simp at hp
        · simp only [List.mem_singleton] at hp; subst hp; simp [params_of_builtin_res]
      · rcases hP with rfl | hP1
        · trivial
        · rw [hP1]; exact ⟨by simp, trivial⟩
  | .BR_none, _, Pend, E0 => by
      unfold saveBuiltin
      exact SOutcome.pure fun _ ⟨hs, hE⟩ => ⟨[], by simpa using hs, rfl, fun _ h => by simp at h,
        fun y hy => by simp [params_of_builtin_res] at hy, fun _ h => by simp at h,
        fun e _ h => by simp [params_of_builtin_res] at h,
        fun e he => .inl (hE ▸ he), trivial⟩
  | .BR_splitlong high low, hres, Pend, E0 => by
      unfold saveBuiltin
      refine SOutcome.bind (saveBuiltinF spilled high
        (fun y hy => hres y (by simp [params_of_builtin_res, hy])) Pend E0) fun h' => ?_
      refine SOutcome.of_forall fun s ⟨P1, hs, hc1, hn1, hp1, hv1, hk1, hf1, ho1⟩ => ?_
      refine SOutcome.mono (P := fun s' => InvF origin V H B D m (P1 ++ Pend) PK Low s' ∧
        s'.equations = s.equations) ?_ (fun _ h => by subst h; exact ⟨hs, rfl⟩) (fun _ h => h)
        fun _ _ h => h
      refine SOutcome.bind (saveBuiltinF spilled low
        (fun y hy => hres y (by simp [params_of_builtin_res, hy])) (P1 ++ Pend) s.equations)
        fun l' => SOutcome.pure fun s' ⟨P2, hs', hc2, hn2, hp2, hv2, hk2, hf2, ho2⟩ => ?_
      -- temporaries of `P2` are not pending in `P1`
      have hnew : ∀ q ∈ P2, ∀ p ∈ P1, q.1 ≠ p.1 := fun q hq p hp hqp =>
        (hn2 q hq).2.2 ⟨p, List.mem_append_left _ hp, hqp.symm⟩
      have hval : ∀ e ∈ s'.equations, ∀ p ∈ P1, e.temporary = p.1 → e.value = p.2 := by
        intro e he p hp hep
        exact ((hs'.2.2.2.1 e he (by rw [hep]; exact (hn1 p hp).1)).2.1 p
          (by simp [hp]) hep.symm).symm
      refine ⟨P1 ++ P2, hs'.perm fun p => by simp only [List.mem_append]; grind, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · simp [hc1, hc2, spillsOf]
      · intro p hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hn1 p hq
        · obtain ⟨a, b, c⟩ := hn2 p hq
          exact ⟨a, b, fun ⟨q, hq', hqt⟩ => c ⟨q, List.mem_append_right _ hq', hqt⟩⟩
      · intro y hy
        simp only [params_of_builtin_res, List.mem_append] at hy ⊢
        rcases hy with hy | hy
        · exact (hp1 y hy).imp .inl fun ⟨q, hq, hqt⟩ => ⟨q, List.mem_append_left _ hq, hqt⟩
        · exact (hp2 y hy).imp .inr fun ⟨q, hq, hqt⟩ => ⟨q, List.mem_append_right _ hq, hqt⟩
      · intro p hp
        simp only [params_of_builtin_res, List.mem_append]
        rcases List.mem_append.1 hp with hp | hp
        · exact .inl (hv1 p hp)
        · exact .inr (hv2 p hp)
      · intro e he hm
        simp only [params_of_builtin_res, List.mem_append] at hm
        rcases hm with hm | hm
        · rcases hf2 e he with he' | ⟨q, hq, hqt⟩
          · obtain ⟨q, hq, hqt⟩ := hk1 e he' hm
            exact ⟨q, List.mem_append_left _ hq, hqt⟩
          · exact ⟨q, List.mem_append_right _ hq, hqt⟩
        · obtain ⟨q, hq, hqt⟩ := hk2 e he hm
          exact ⟨q, List.mem_append_right _ hq, hqt⟩
      · intro e he
        rcases hf2 e he with he' | ⟨q, hq, hqt⟩
        · rcases hf1 e he' with h | ⟨q, hq, hqt⟩
          · exact .inl h
          · exact .inr ⟨q, List.mem_append_left _ hq, hqt⟩
        · exact .inr ⟨q, List.mem_append_right _ hq, hqt⟩
      · refine ord_append _ P1 P2 (ord_mono P1 ho1 fun e he p hp hep => ?_) ho2 ?_
        · rcases hf2 e he with he' | ⟨q, hq, hqt⟩
          · exact he'
          · exact absurd (hqt.trans hep) (hnew q hq p hp)
        · intro p hp q hq hqp e he hep
          have hev : e.value = q.2 := (hval e he p hp hep).trans hqp.symm
          obtain ⟨q', hq', hqt'⟩ := hk2 e he (hev ▸ hv2 q hq)
          exact hnew q' hq' p hp (hqt'.trans hep)

/-- Saved temporaries with an equation hold their values' keys (when current). -/
def DoneOK (origin : Array (List Nat)) (H : Holds) (B : Nat → Prop) (PK : List Nat)
    (D : List (Nat × Nat)) (s : SpillState) : Prop :=
  ∀ p ∈ D, (∃ e ∈ s.equations, e.temporary = p.1) → p.2 ∉ PK → Cur origin B s.code.toList p.2 →
    OK origin { value := p.2, temporary := p.1 } (HofF origin H s)

theorem forM_spillsF (hroot : ∀ x, V ≤ x → NonRoot origin x) (E : List Equation) :
    ∀ (P' Done : List (Nat × Nat)), (∀ p ∈ P', V ≤ p.1 ∧ p.2 < V ∧ p.2 ∈ D) →
      (∀ p ∈ Done, V ≤ p.1 ∧ p.2 < V) → (∀ p ∈ P', NoEq V Pend p.2 E) → Ord E (Done ++ P') →
      SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ s.equations = E ∧
          DoneOK origin H B PK Done s)
        (fun _ s => InvF origin V H B D m Pend PK Low s ∧ s.equations = E ∧
          DoneOK origin H B PK (Done ++ P') s)
        ((spillsOf P').forM emitSpill)
  | [], Done, _, _, _, _ => fun s hs => ⟨hs.1, hs.2.1, fun q hq => hs.2.2 q (by simpa using hq)⟩
  | p :: rest, Done, hP, hD, hNo, hOrd => by
      simp only [spillsOf, List.map_cons, List.forM]
      have hp := hP p (by simp)
      refine SOutcome.of_forall fun s ⟨hs, hE, hok⟩ => ?_
      refine SOutcome.bind (SOutcome.mono (emitF (H := H) (m := m) (Pend := Pend) (PK := PK)
        (Low := Low) (B := B) (D := D) hroot (.spill p.1 p.2) (HofF origin H s)
        (fun c _ E' => E' = E ∧ c = s.code.push (.spill p.1 p.2)) (fun d hd => by
          simp only [hitVars, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact .inr hp.2.2
          · exact .inl hp.1))
        (fun s' h => by
          subst h
          refine ⟨hs, rfl, ⟨hE, rfl⟩, fun x hx hV => ?_, fun d hd => ?_⟩
          · simp only [xtlDefs, List.mem_singleton] at hx; have := hp.2; omega
          · simp only [hitVars, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · exact .inr (.inr (hE ▸ hNo p (by simp)))
            · exact .inl (hroot _ hp.1))
        (fun _ h => h) fun _ _ h => h) fun _ => ?_
      have := forM_spillsF hroot E rest (Done ++ [p]) (fun q hq => hP q (by simp [hq]))
        (fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact hD q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact ⟨hp.1, hp.2.1⟩)
        (fun q hq => hNo q (by simp [hq])) (by simpa using hOrd)
      refine SOutcome.mono this (fun s' ⟨hs', hH, hE', hc⟩ => ⟨hs', hE', fun q hq hex hpk hcur => ?_⟩)
        (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1, by simpa using h.2.2⟩
      rw [hH]
      replace hcur : Cur origin B (s.code.toList ++ [.spill p.1 p.2]) q.2 := by
        rw [hc] at hcur; simpa using hcur
      rcases List.mem_append.1 hq with hq | hq
      · have hq' := hD q hq
        by_cases hm : q.2 ∈ hitVars (.spill p.1 p.2)
        · simp only [hitVars, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · obtain ⟨e, he, het⟩ := hex
            exact absurd het (ord_before Done hOrd q hq h.symm e (hE' ▸ he))
          · have := hp.1; have := hq'.2; omega
        · obtain ⟨hc1, hc2⟩ := cur_push hcur hm
          intro k hk
          have hex' : ∃ e ∈ s.equations, e.temporary = q.1 := by
            obtain ⟨e, he, het⟩ := hex
            exact ⟨e, hE ▸ hE' ▸ he, het⟩
          refine step_keep (hroot _ hq'.1) ?_ (fun d hd hkd => hc2 d hd k hkd hk)
            (hok q hq hex' hpk hc1 k hk)
          simp only [xtlDefs, List.mem_singleton]
          have := hp.2; have := hq'.1; omega
      · simp only [List.mem_singleton] at hq
        subst hq
        exact step_spill (hroot _ hp.1)

theorem finish_saveF (hroot : ∀ x, V ≤ x → NonRoot origin x) (P' : List (Nat × Nat))
    (hP : NewPend V Pend P') (hPD : ∀ p ∈ P', p.2 ∈ D) (E : List Equation)
    (hNo : ∀ p ∈ P', NoEq V (P' ++ Pend) p.2 E) (hOrd : Ord E P') :
    SOutcome spillErrors (fun s => InvF origin V H B D m (P' ++ Pend) PK Low s ∧ s.equations = E)
      (fun _ s => InvF origin V H B D m Pend PK Low s) ((spillsOf P').forM emitSpill) :=
  SOutcome.mono (forM_spillsF (Pend := P' ++ Pend) hroot E P' []
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, hPD p hp⟩) (by simp) hNo (by simpa using hOrd))
    (fun s hs => ⟨hs.1, hs.2, by simp [DoneOK]⟩) (fun _ h => h)
    fun _ _ h => h.1.unpend fun p hp => h.2.2 p (by simpa using hp)

theorem emit_okF (hroot : ∀ x, V ≤ x → NonRoot origin x) (ins : XInstruction)
    (hD : ∀ d ∈ hitVars ins, V ≤ d ∨ d ∈ D) (hd : ∀ x ∈ xtlDefs ins, x < V ∨ Pends Pend x)
    (hhit : ∀ d ∈ hitVars ins, NonRoot origin d ∨ d ∈ PK) :
    SOutcome spillErrors (InvF origin V H B D m Pend PK Low) (fun _ s => InvF origin V H B D m Pend PK Low s)
      (emitSpill ins) :=
  SOutcome.of_forall fun s hs => SOutcome.mono (emitF (H := H) (m := m) (Pend := Pend) (PK := PK)
    (Low := Low) (B := B) hroot ins (HofF origin H s) (fun _ _ _ => True) hD) (fun s' h => by
      subst h
      refine ⟨hs, rfl, trivial, fun x hx hV => ?_, fun d hd => (hhit d hd).imp id .inl⟩
      rcases hd x hx with h | h
      · omega
      · exact .inl h) (fun _ h => h) fun _ _ h => h.1

theorem emit_okE (hroot : ∀ x, V ≤ x → NonRoot origin x) (ins : XInstruction)
    (hD : ∀ d ∈ hitVars ins, V ≤ d ∨ d ∈ D)
    (hd : ∀ x ∈ xtlDefs ins, x < V ∨ Pends Pend x) (E : List Equation)
    (hhit : ∀ d ∈ hitVars ins, NonRoot origin d ∨ d ∈ PK ∨ NoEq V Pend d E) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ s.equations = E)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ s.equations = E) (emitSpill ins) :=
  SOutcome.of_forall fun s ⟨hs, hE⟩ => SOutcome.mono (emitF (H := H) (m := m) (Pend := Pend)
    (PK := PK) (Low := Low) (B := B) hroot ins (HofF origin H s) (fun _ _ E' => E' = E) hD)
    (fun s' h => by
      subst h
      refine ⟨hs, rfl, hE, fun x hx hV => ?_, fun d hd => hE ▸ hhit d hd⟩
      rcases hd x hx with h | h
      · omega
      · exact .inl h) (fun _ h => h) fun _ _ h => ⟨h.1, h.2.2⟩

/-- The holds condition carried across kills and remembers after a spill of `t` into `v`. -/
def SpillOKF (origin : Array (List Nat)) (H : Holds) (v t : Nat) (c : Array XInstruction)
    (vs : Array Variable) : Prop :=
  t < vs.size ∧ OK origin { value := v, temporary := t } (c.toList.foldl (holdsStep origin) H)

/-- Emitting `spill t v` for a pending kill `v` gives `SpillOKF`. -/
theorem emit_spill_okF (hroot : ∀ x, V ≤ x → NonRoot origin x) (t v : Nat) (hv : v < V)
    (hpk : v ∈ PK) (ht : V ≤ t) (hvD : v ∈ D) :
    SOutcome spillErrors (fun s => InvF origin V H B D m Pend PK Low s ∧ t < s.variables.size)
      (fun _ s => InvF origin V H B D m Pend PK Low s ∧ SpillOKF origin H v t s.code s.variables)
      (emitSpill (.spill t v)) :=
  SOutcome.of_forall fun s ⟨hs, hlt⟩ => SOutcome.mono (emitF (H := H) (m := m) (Pend := Pend)
    (PK := PK) (Low := Low) (B := B) hroot (.spill t v) (HofF origin H s)
    (fun _ vs _ => t < vs.size) (fun d hd => by
      simp only [hitVars, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact .inr hvD
      · exact .inl ht)) (fun s' h => by
      subst h
      refine ⟨hs, rfl, hlt, fun x hx hV => ?_, fun d hd => ?_⟩
      · simp only [xtlDefs, List.mem_singleton] at hx; omega
      · simp only [hitVars, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact .inr (.inl hpk)
        · exact .inl (hroot _ ht))
    (fun _ h => h) fun _ s' ⟨hs', hH, hlt'⟩ => ⟨hs', hlt', by
      show OK origin _ (HofF origin H s')
      rw [hH]; exact step_spill (hroot _ ht)⟩

end Prims

/-! ## One instruction -/

set_option hygiene false in
/-- The variables an emitted instruction sets are fresh or the original instruction's. -/
local macro "hD_tac" : tactic => `(tactic| (intro d hd; simp only [hitVars, xtlDefs,
  List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd <;> first
  | (subst hd; exact .inl hV)
  | exact .inr (hDins _ (by simp [xtlDefs, hd]))))

section Instruction

variable {origin : Array (List Nat)} {V : Nat} {H : Holds} {B : Nat → Prop} {D : List Nat}
  {m : Nat}

theorem kills_unpk {Pend : List (Nat × Nat)} {PK Low : List Nat} :
    ∀ ds : List Nat, SOutcome spillErrors (InvF origin V H B D m Pend (ds ++ PK) Low)
      (fun _ s => InvF origin V H B D m Pend PK Low s) (ds.forM killValue)
  | [] => SOutcome.pure fun _ h => h
  | d :: ds => by
      simp only [List.forM]
      exact SOutcome.bind (SOutcome.mono (kill_unpk' (PK := ds ++ PK) d (fun _ _ => True))
        (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => kills_unpk ds

theorem InvF.empty {Pend : List (Nat × Nat)} {PK Low PK' Low' : List Nat} {s : SpillState}
    (h : InvF origin V H B D m Pend PK Low s) (hn : PK = [] ∧ Low = []) :
    InvF origin V H B D m Pend PK' Low' s := by
  obtain ⟨rfl, rfl⟩ := hn
  exact (h.pk_drop fun _ _ _ hm => by simp at hm).low_drop fun _ _ hm => by simp at hm

theorem noEq_of_kill {P' : List (Nat × Nat)} {vals : List Nat} {E : List Equation} {d : Nat}
    (hk : KillP P' vals E) (hd : d ∈ vals) : NoEq V (P' ++ []) d E := by
  intro e he _ hn hed
  obtain ⟨q, hq, hqt⟩ := hk e he (hed ▸ hd)
  exact hn ⟨q, by simp [hq], hqt⟩

theorem spillInstruction_invF (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (maxAge : Nat) (ins : XInstruction) (hdefs : ∀ x ∈ xtlDefs ins, x < V)
    (hDins : ∀ x ∈ xtlDefs ins, x ∈ D) :
    SOutcome spillErrors (InvF origin V H B D m [] [] []) (fun _ => InvF origin V H B D m [] [] [])
      (spillInstruction spilled maxAge ins) := by
  unfold spillInstruction
  refine SOutcome.bind (SOutcome.mono (trimF maxAge (fun _ _ => True))
    (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
  have low : ∀ {P : List (Nat × Nat)}, ∀ x ∈ xtlDefs ins, x < V ∨ Pends P x := fun x hx =>
    .inl (hdefs x hx)
  cases ins with
  | move source destination =>
      have hd : destination < V := hdefs _ (by simp [xtlDefs])
      refine SOutcome.mono (P := InvF origin V H B D m [] [destination] []) ?_
        (fun _ h => h.pk_mono (by simp)) (fun _ h => h) fun _ _ h => h
      refine SOutcome.ite (fun _ => ?_) fun _ => ?_
      · -- a move into a machine register other than AX, CX and DX: no equation survives it
        refine SOutcome.bind (SOutcome.mono (clearF [destination] [] (fun _ _ => True))
          (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
        refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low fun d hd => .inr (by
          simp only [hitVars, xtlDefs, List.mem_singleton] at hd; simp [hd])) fun _ => ?_
        exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
          (fun _ h => h) fun _ _ h => h.1
      refine SOutcome.ite (fun hboth => ?_) fun _ => ?_
      · simp only [Bool.and_eq_true] at hboth
        refine SOutcome.bind (reloadValueF hroot spilled source) fun temporary => ?_
        refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
        have hV : V ≤ temporary ∧ temporary < s.variables.size := by
          rcases ht with ⟨_, h⟩ | ⟨h1, h2⟩
          · rw [hboth.1] at h; cases h
          · rcases h1 with h1 | h1
            · exact ⟨h1, h2 h1⟩
            · simp at h1
        refine SOutcome.bind (SOutcome.mono (emit_spill_okF (H := H) (m := m) (B := B)
          (Pend := []) (PK := [destination]) (Low := []) hroot temporary destination hd (by simp)
          hV.1 (hDins _ (by simp [xtlDefs]))) (fun s' h => by subst h; exact ⟨hs, hV.2⟩) (fun _ h => h) fun _ _ h => h) fun _ => ?_
        refine SOutcome.bind (kill_unpk' destination (SpillOKF origin H destination temporary))
          fun _ => ?_
        exact SOutcome.mono (rememberF destination temporary
          (SpillOKF origin H destination temporary) (by simp))
          (fun _ ⟨hs, hF⟩ => ⟨hs, hF, .inl hV.1, fun _ => ⟨hF.1, fun _ _ _ => hF.2⟩⟩)
          (fun _ h => h) fun _ _ h => h.1
      · refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low fun d hd => .inr (by
          simp only [hitVars, xtlDefs, List.mem_singleton] at hd; simp [hd])) fun _ => ?_
        exact SOutcome.mono (kill_unpk' destination (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
          (fun _ h => h) fun _ _ h => h.1
  | reload | spill => exact SOutcome.throw (by simp [spillErrors])
  | parmove sources destinations integerTemp floatTemp =>
      refine SOutcome.mono (P := InvF origin V H B D m [] (destinations ++ []) []) ?_
        (fun _ h => h.pk_mono (by simp)) (fun _ h => h) fun _ _ h => h
      refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low fun d hd => .inr (by
        simp only [hitVars, xtlDefs] at hd; simp [hd])) fun _ => ?_
      exact kills_unpk destinations
  | op operation arguments result =>
      have hd : result < V := hdefs _ (by simp [xtlDefs])
      have hres : ∀ d ∈ hitVars (.op operation arguments result), d ∈ [result] := by
        intro d hd; simpa [hitVars, xtlDefs] using hd
      dsimp only
      split
      · rename_i first rest htwo
        refine SOutcome.mono (P := InvF origin V H B D m [] [result] []) ?_
          (fun _ h => h.pk_mono (by simp)) (fun _ h => h) fun _ _ h => h
        split
        · -- neither spilled
          refine SOutcome.bind (reloadValuesF hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low fun d hd => .inr (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; simp [hd])) fun _ => ?_
          exact SOutcome.mono (kill_unpk' result (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
        · -- result spilled, first not
          refine SOutcome.of_forall fun s0 hs0 => ?_
          refine SOutcome.bind (SOutcome.mono (spillTemporaryF result (HofF origin H s0)
            s0.equations) (fun s h => by subst h; exact ⟨hs0, rfl, rfl⟩) (fun _ h => h)
            fun _ _ h => h) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, _, _, hV, hlt, hab, _⟩ => ?_
          refine SOutcome.mono (P := InvF origin V H B D m [(temporary, result)] [result] []) ?_
            (fun _ h => by subst h; exact hs.pend hV hlt hab) (fun _ h => h) fun _ _ h => h
          have hpend : Pends [(temporary, result)] temporary := ⟨_, List.mem_singleton_self _, rfl⟩
          have htd : ∀ y, xtlDefs y = [temporary] → ∀ x ∈ xtlDefs y,
              x < V ∨ Pends [(temporary, result)] x := fun y hy x hx => by
            rw [hy, List.mem_singleton] at hx; exact .inr (hx ▸ hpend)
          refine SOutcome.bind (reloadValuesF hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) (htd _ rfl) fun d hd => .inl (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; subst hd; exact hroot _ hV))
            fun _ => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) (htd _ rfl) fun d hd => .inl (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; subst hd; exact hroot _ hV))
            fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (emit_spill_okF (H := H) (m := m) (B := B)
            (Pend := [(temporary, result)]) (Low := []) hroot temporary result hd (by simp) hV
            (hDins _ (by simp [xtlDefs])))
            (fun s' h => ⟨h, (h.2.2.1 _ (List.mem_singleton_self _)).2⟩) (fun _ h => h)
            fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (kill_unpk' result (SpillOKF origin H result temporary)) fun _ => ?_
          refine SOutcome.mono (rememberF result temporary
            (SpillOKF origin H result temporary) (by simp))
            (fun _ ⟨hs, hF⟩ => ⟨hs, hF, .inl hV, fun _ => ⟨hF.1, fun _ _ _ => hF.2⟩⟩)
            (fun _ h => h) fun _ _ h => ?_
          exact InvF.unpend (P' := [(temporary, result)]) h.1 fun p hp _ _ _ => by
            simp only [List.mem_singleton] at hp; subst hp; exact h.2.2
        · -- first spilled, result not
          refine SOutcome.mono (P := InvF origin V H B D m [] [result] [result]) ?_
            (fun _ h => h.low_drop (by simp)) (fun _ h => h) fun _ _ h => h
          refine SOutcome.bind (SOutcome.mono (killF' result (fun _ _ => True))
            (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (rememberF first result (fun _ _ => True)
            (by simp)) (fun _ h => ⟨h.1, trivial, .inr (by simp), fun hV => by omega⟩)
            (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low fun d hd => .inr (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; simp [hd])) fun _ => ?_
          refine SOutcome.bind (reloadValuesF hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low fun d hd => .inr (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; simp [hd])) fun _ => ?_
          exact SOutcome.mono (kill_unpk result (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1.low_drop fun e he hl => by
              simp only [List.mem_singleton] at hl; exact absurd hl (h.2.2 e he).2
        · -- both spilled
          refine SOutcome.of_forall fun s0 hs0 => ?_
          refine SOutcome.bind (SOutcome.mono (spillTemporaryF result (HofF origin H s0)
            s0.equations) (fun s h => by subst h; exact ⟨hs0, rfl, rfl⟩) (fun _ h => h)
            fun _ _ h => h) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, _, _, hV, hlt, hab, _⟩ => ?_
          refine SOutcome.mono (P := InvF origin V H B D m [(temporary, first)] [result] []) ?_
            (fun _ h => by subst h; exact hs.pend hV hlt hab) (fun _ h => h) fun _ _ h => h
          have hpend : Pends [(temporary, first)] temporary := ⟨_, List.mem_singleton_self _, rfl⟩
          have htd : ∀ y, xtlDefs y = [temporary] → ∀ x ∈ xtlDefs y,
              x < V ∨ Pends [(temporary, first)] x := fun y hy x hx => by
            rw [hy, List.mem_singleton] at hx; exact .inr (hx ▸ hpend)
          refine SOutcome.bind (SOutcome.mono (rememberF first temporary (fun _ _ => True)
            (by simp)) (fun s' h => ⟨h, trivial, .inl hV, fun _ =>
              ⟨(h.2.2.1 _ (List.mem_singleton_self _)).2, fun hn => absurd hpend hn⟩⟩)
            (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) (htd _ rfl) fun d hd => .inl (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; subst hd; exact hroot _ hV))
            fun _ => ?_
          refine SOutcome.bind (reloadValuesF hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) (htd _ rfl) fun d hd => .inl (by
            simp only [hitVars, xtlDefs, List.mem_singleton] at hd; subst hd; exact hroot _ hV))
            fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (emit_spill_okF (H := H) (m := m) (B := B)
            (Pend := [(temporary, first)]) (Low := []) hroot temporary result hd (by simp) hV
            (hDins _ (by simp [xtlDefs])))
            (fun s' h => ⟨h, (h.2.2.1 _ (List.mem_singleton_self _)).2⟩) (fun _ h => h)
            fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (kill_unpk' result (SpillOKF origin H result temporary)) fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (killF temporary (SpillOKF origin H result temporary))
            (Q' := fun _ s => InvF origin V H B D m [] [] [] s ∧ SpillOKF origin H result temporary
              s.code s.variables)
            (fun _ h => h) (fun _ h => h) fun _ _ h =>
              ⟨InvF.unpend (P' := [(temporary, first)]) h.1 fun p hp ⟨e, he, het⟩ => by
                simp only [List.mem_singleton] at hp; subst hp
                exact absurd het (h.2.2 e he).2, h.2.1⟩) fun _ => ?_
          exact SOutcome.mono (rememberF result temporary
            (SpillOKF origin H result temporary) (by simp))
            (fun _ ⟨hs, hF⟩ => ⟨hs, hF, .inl hV, fun _ => ⟨hF.1, fun _ _ _ => hF.2⟩⟩)
            (fun _ h => h) fun _ _ h => h.1
      · refine SOutcome.bind (reloadValuesF hroot spilled _) fun arguments' => ?_
        refine SOutcome.of_forall fun s1 hs1 => ?_
        refine SOutcome.bind (SOutcome.mono (saveValueF spilled result hd [] s1.equations)
          (fun _ h => by subst h; exact ⟨hs1, rfl⟩) (fun _ h => h) fun _ _ h => h) fun r => ?_
        obtain ⟨r, after⟩ := r
        refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hr, hP, hk, _⟩ => ?_
        dsimp only at hc hr ⊢
        subst hc
        refine SOutcome.mono (P := fun s' => InvF origin V H B D m (P' ++ []) [] [] s' ∧
          s'.equations = s.equations) ?_ (fun _ h => by subst h; exact ⟨hs, rfl⟩)
          (fun _ h => h) fun _ _ h => h
        have hNo : ∀ p ∈ P', NoEq V (P' ++ []) p.2 s.equations := fun p hp => by
          rcases hP with rfl | hP1
          · simp at hp
          · rw [hP1, List.mem_singleton] at hp; subst hp
            exact noEq_of_kill hk (List.mem_singleton_self _)
        refine SOutcome.bind (emit_okE hroot _ ?_ ?_ s.equations ?_) fun _ =>
          finish_saveF hroot P' hn ?_ s.equations hNo ?_
        · intro d hd'
          simp only [hitVars, xtlDefs, List.mem_singleton] at hd'
          subst hd'
          rcases hr with hr | ⟨p, hp, hpt⟩
          · exact .inr (hDins _ (by simp [xtlDefs, hr]))
          · exact .inl (hpt ▸ (hn p hp).1)
        · intro x hx
          simp only [xtlDefs, List.mem_singleton] at hx
          subst hx
          rcases hr with hr | hr
          · exact .inl (hr ▸ hd)
          · obtain ⟨p, hp, hpt⟩ := hr
            exact .inr ⟨p, List.mem_append_left _ hp, hpt⟩
        · intro d hd'
          simp only [hitVars, xtlDefs, List.mem_singleton] at hd'
          subst hd'
          rcases hr with hr | ⟨p, hp, hpt⟩
          · exact .inr (.inr (hr ▸ noEq_of_kill hk (List.mem_singleton_self _)))
          · exact .inl (hroot _ (hpt ▸ (hn p hp).1))
        · intro p hp
          rcases hP with rfl | hP1
          · simp at hp
          · rw [hP1, List.mem_singleton] at hp; subst hp
            exact hDins _ (by simp [xtlDefs])
        · rcases hP with rfl | hP1
          · trivial
          · rw [hP1]; exact ⟨by simp, trivial⟩
  | load chunk address arguments destination =>
      have hd : destination < V := hdefs _ (by simp [xtlDefs])
      refine SOutcome.bind (reloadValuesF hroot spilled arguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s1 hs1 => ?_
      refine SOutcome.bind (SOutcome.mono (saveValueF spilled destination hd [] s1.equations)
        (fun _ h => by subst h; exact ⟨hs1, rfl⟩) (fun _ h => h) fun _ _ h => h) fun r => ?_
      obtain ⟨r, after⟩ := r
      refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hr, hP, hk, _⟩ => ?_
      dsimp only at hc hr ⊢
      subst hc
      refine SOutcome.mono (P := fun s' => InvF origin V H B D m (P' ++ []) [] [] s' ∧
        s'.equations = s.equations) ?_ (fun _ h => by subst h; exact ⟨hs, rfl⟩)
        (fun _ h => h) fun _ _ h => h
      have hNo : ∀ p ∈ P', NoEq V (P' ++ []) p.2 s.equations := fun p hp => by
        rcases hP with rfl | hP1
        · simp at hp
        · rw [hP1, List.mem_singleton] at hp; subst hp
          exact noEq_of_kill hk (List.mem_singleton_self _)
      refine SOutcome.bind (emit_okE hroot _ ?_ ?_ s.equations ?_) fun _ =>
        finish_saveF hroot P' hn ?_ s.equations hNo ?_
      · intro d hd'
        simp only [hitVars, xtlDefs, List.mem_singleton] at hd'
        subst hd'
        rcases hr with hr | ⟨p, hp, hpt⟩
        · exact .inr (hDins _ (by simp [xtlDefs, hr]))
        · exact .inl (hpt ▸ (hn p hp).1)
      · intro x hx
        simp only [xtlDefs, List.mem_singleton] at hx
        subst hx
        rcases hr with hr | hr
        · exact .inl (hr ▸ hd)
        · obtain ⟨p, hp, hpt⟩ := hr
          exact .inr ⟨p, List.mem_append_left _ hp, hpt⟩
      · intro d hd'
        simp only [hitVars, xtlDefs, List.mem_singleton] at hd'
        subst hd'
        rcases hr with hr | ⟨p, hp, hpt⟩
        · exact .inr (.inr (hr ▸ noEq_of_kill hk (List.mem_singleton_self _)))
        · exact .inl (hroot _ (hpt ▸ (hn p hp).1))
      · intro p hp
        rcases hP with rfl | hP1
        · simp at hp
        · rw [hP1, List.mem_singleton] at hp; subst hp
          exact hDins _ (by simp [xtlDefs])
      · rcases hP with rfl | hP1
        · trivial
        · rw [hP1]; exact ⟨by simp, trivial⟩
  | store chunk address arguments source =>
      refine SOutcome.bind (reloadValuesF hroot spilled arguments) fun _ => ?_
      refine SOutcome.bind (reloadValueF hroot spilled source) fun _ => ?_
      exact SOutcome.mono (emit_okF hroot _ (by hD_tac) (by simp [xtlDefs]) (by simp [hitVars, xtlDefs]))
        (fun _ h => h.1) (fun _ h => h) fun _ _ h => h
  | call sign target arguments results =>
      dsimp only
      refine SOutcome.bind (SOutcome.mono (clearF results [] (fun _ _ => True))
        (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      have hhit : ∀ (t : Nat ⊕ Common.AST.ident), ∀ d ∈ hitVars (.call sign t arguments results),
          NonRoot origin d ∨ d ∈ results := fun t d hd => .inr (by simpa [hitVars, xtlDefs] using hd)
      cases target with
      | inl value =>
          refine SOutcome.bind (SOutcome.map (Q := fun _ => InvF origin V H B D m [] results [])
            (reloadValueF hroot spilled value) fun _ _ h => h.1) fun t => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low (hhit _)) fun _ => ?_
          exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
      | inr symbol =>
          refine SOutcome.bind (SOutcome.pure (Q := fun _ => InvF origin V H B D m [] results [])
            fun _ h => h) fun t => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low (hhit _)) fun _ => ?_
          exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
  | tailcall sign target arguments =>
      dsimp only
      refine SOutcome.bind (SOutcome.mono (clearF [] [] (fun _ _ => True))
        (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      cases target with
      | inl value =>
          refine SOutcome.bind (SOutcome.map (Q := fun _ => InvF origin V H B D m [] [] [])
            (reloadValueF hroot spilled value) fun _ _ h => h.1) fun t => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) (by simp [xtlDefs]) (by simp [hitVars, xtlDefs]))
            fun _ => ?_
          exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
      | inr symbol =>
          refine SOutcome.bind (SOutcome.pure (Q := fun _ => InvF origin V H B D m [] [] [])
            fun _ h => h) fun t => ?_
          refine SOutcome.bind (emit_okF hroot _ (by hD_tac) (by simp [xtlDefs]) (by simp [hitVars, xtlDefs]))
            fun _ => ?_
          exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
  | builtin external arguments result =>
      have hres : ∀ y ∈ params_of_builtin_res result, y < V := fun y hy =>
        hdefs y (by simpa [xtlDefs] using hy)
      cases external
      all_goals dsimp only
      case EF_annot | EF_debug =>
          try refine SOutcome.bind (SOutcome.mono
            (SOutcome.forM _ _ fun v _ => killF' (origin := origin) (V := V) (H := H) (B := B) (D := D)
              (m := m) (Pend := []) (PK := []) (Low := []) v (fun _ _ => True))
            (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.of_forall fun s1 hs1 => ?_
          refine SOutcome.bind (SOutcome.mono (saveBuiltinF spilled result hres [] s1.equations)
            (fun _ h => by subst h; exact ⟨hs1, rfl⟩) (fun _ h => h) fun _ _ h => h) fun r => ?_
          obtain ⟨r, after⟩ := r
          refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hp, hv, hk, _, ho⟩ => ?_
          dsimp only at hc hp ⊢
          subst hc
          refine SOutcome.mono (P := fun s' => InvF origin V H B D m (P' ++ []) [] [] s' ∧
            s'.equations = s.equations) ?_ (fun _ h => by subst h; exact ⟨hs, rfl⟩)
            (fun _ h => h) fun _ _ h => h
          refine SOutcome.bind (emit_okE hroot _ (fun d hd => ?_) (fun x hx => ?_) s.equations (fun d hd => ?_))
            fun _ => finish_saveF hroot P' hn
              (fun p hq => hDins _ (by simpa [xtlDefs] using hv p hq)) s.equations
              (fun p hq => noEq_of_kill hk (hv p hq)) ho
          · simp only [hitVars, xtlDefs] at hd
            rcases hp d hd with h | ⟨p, hq, hpt⟩
            · exact .inr (hDins _ (by simpa [xtlDefs] using h))
            · exact .inl (hpt ▸ (hn p hq).1)
          · simp only [xtlDefs] at hx
            rcases hp x hx with h | ⟨p, hq, hpt⟩
            · exact .inl (hres x h)
            · exact .inr ⟨p, List.mem_append_left _ hq, hpt⟩
          · simp only [hitVars, xtlDefs] at hd
            rcases hp d hd with h | ⟨p, hq, hpt⟩
            · exact .inr (.inr (noEq_of_kill hk h))
            · exact .inl (hroot _ (hpt ▸ (hn p hq).1))
      all_goals try
          refine SOutcome.bind (SOutcome.mono (clearF [] [] (fun _ _ => True))
            (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      all_goals
          refine SOutcome.bind (reloadBuiltinsF hroot spilled arguments) fun arguments' => ?_
          refine SOutcome.of_forall fun s1 hs1 => ?_
          refine SOutcome.bind (SOutcome.mono (saveBuiltinF spilled result hres [] s1.equations)
            (fun _ h => by subst h; exact ⟨hs1, rfl⟩) (fun _ h => h) fun _ _ h => h) fun r => ?_
          obtain ⟨r, after⟩ := r
          refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hp, hv, hk, _, ho⟩ => ?_
          dsimp only at hc hp ⊢
          subst hc
          refine SOutcome.mono (P := fun s' => InvF origin V H B D m (P' ++ []) [] [] s' ∧
            s'.equations = s.equations) ?_ (fun _ h => by subst h; exact ⟨hs, rfl⟩)
            (fun _ h => h) fun _ _ h => h
          refine SOutcome.bind (emit_okE hroot _ (fun d hd => ?_) (fun x hx => ?_) s.equations (fun d hd => ?_))
            fun _ => ?_
          · simp only [hitVars, xtlDefs] at hd
            rcases hp d hd with h | ⟨p, hq, hpt⟩
            · exact .inr (hDins _ (by simpa [xtlDefs] using h))
            · exact .inl (hpt ▸ (hn p hq).1)
          · simp only [xtlDefs] at hx
            rcases hp x hx with h | ⟨p, hq, hpt⟩
            · exact .inl (hres x h)
            · exact .inr ⟨p, List.mem_append_left _ hq, hpt⟩
          · simp only [hitVars, xtlDefs] at hd
            rcases hp d hd with h | ⟨p, hq, hpt⟩
            · exact .inr (.inr (noEq_of_kill hk h))
            · exact .inl (hroot _ (hpt ▸ (hn p hq).1))
          refine SOutcome.bind (finish_saveF hroot P' hn
            (fun p hq => hDins _ (by simpa [xtlDefs] using hv p hq)) s.equations
            (fun p hq => noEq_of_kill hk (hv p hq)) ho) fun _ => ?_
          first
            | exact SOutcome.pure fun _ h => h
            | exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
                (fun _ h => h) fun _ _ h => h.1
  | cond condition arguments ifTrue ifFalse =>
      refine SOutcome.bind (reloadValuesF hroot spilled arguments) fun _ => ?_
      exact emit_okF hroot _ (by hD_tac) (by simp [xtlDefs]) (by simp [hitVars, xtlDefs])
  | jumptable argument targets =>
      refine SOutcome.bind (reloadValueF hroot spilled argument) fun _ => ?_
      exact SOutcome.mono (emit_okF hroot _ (by hD_tac) (by simp [xtlDefs]) (by simp [hitVars, xtlDefs]))
        (fun _ h => h.1) (fun _ h => h) fun _ _ h => h
  | ret arguments =>
      refine SOutcome.bind (emit_okF hroot _ (by hD_tac) low (by simp [hitVars, xtlDefs])) fun _ => ?_
      exact SOutcome.mono (clearF [] [] (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
        (fun _ h => h) fun _ _ h => h.1
  | branch node => exact emit_okF hroot _ (by hD_tac) low (by simp [hitVars, xtlDefs])

end Instruction

/-! ## A block -/

/-- Fresh equation temporaries are variables and, for values current at the start (`B`), hold
their values' keys. -/
def ReuseF (origin : Array (List Nat)) (V : Nat) (B : Nat → Prop) (E : List Equation) (H : Holds)
    (vs : Array Variable) : Prop :=
  ∀ e ∈ E, V ≤ e.temporary ∧ e.temporary < vs.size ∧ (B e.value → OK origin e H)

theorem block_reuseF {origin : Array (List Nat)} {V : Nat} {B : Nat → Prop}
    (hroot : ∀ x, V ≤ x → NonRoot origin x)
    (spilled : IndexSet) (maxAge : Nat) (b : Bool) (xs : List XInstruction)
    (hdefs : ∀ ins ∈ xs, ∀ x ∈ xtlDefs ins, x < V) (s0 s1 : SpillState) (H : Holds)
    (hS : V ≤ s0.variables.size) (hc : s0.code = #[]) (hI : ReuseF origin V B s0.equations H s0.variables)
    (hr : (xs.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    V ≤ s1.variables.size ∧ s0.variables.size ≤ s1.variables.size ∧
      (∀ e ∈ s1.equations, V ≤ e.temporary ∧ e.temporary < s1.variables.size ∧
        (Cur origin B s1.code.toList e.value →
          OK origin e (s1.code.toList.foldl (holdsStep origin) H))) ∧
      ∀ y ∈ s1.code.toList, ∀ d ∈ hitVars y, V ≤ d ∨ ∃ x ∈ xs, d ∈ xtlDefs x := by
  have hloop := SOutcome.forM (allowed := spillErrors)
    (P := InvF origin V H B (xs.flatMap xtlDefs) s0.variables.size [] [] []) _ xs fun ins hins =>
      SpillStep.soutcome_spillStep (b := b)
        (fun _ h => ⟨h.1, h.2.1, h.2.2.1, by simp, by simp, h.2.2.2.2.2⟩) <|
      spillInstruction_invF hroot spilled maxAge ins (hdefs ins hins)
        fun x hx => List.mem_flatMap.2 ⟨ins, hins, hx⟩
  have h0 : InvF origin V H B (xs.flatMap xtlDefs) s0.variables.size [] [] [] s0 := by
    refine ⟨hS, Nat.le_refl _, by simp, fun e he hV => ?_, fun e he => .inl (hI e he).1,
      by simp [hc]⟩
    obtain ⟨_, a, b⟩ := hI e he
    refine ⟨a, by simp, fun _ _ hcur => ?_⟩
    have hB : B e.value := by
      rcases hcur.1 with h | ⟨y, hy, _⟩
      · exact h
      · simp [hc] at hy
    simpa [HofF, hc] using b hB
  have := hloop s0 h0
  rw [show (xs.forM (spillStep spilled maxAge b)).run s0 = _ from hr] at this
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := this
  refine ⟨Nat.le_trans h1 h2, h2, fun e he => ?_, fun y hy d hd =>
    (h6 y hy d hd).imp id fun h => List.mem_flatMap.1 h⟩
  have hV : V ≤ e.temporary := by
    rcases h5 e he with h | h
    · exact h
    · simp at h
  obtain ⟨a, -, c⟩ := h4 e he hV
  exact ⟨hV, a, c (fun ⟨_, hp, _⟩ => by simp at hp) (by simp)⟩

end CompCert4Lean.Allocator.Complete.FilteredReuse
