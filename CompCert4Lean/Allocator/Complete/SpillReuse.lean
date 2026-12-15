import CompCert4Lean.Allocator.Complete.SpillTraversal
import CompCert4Lean.Allocator.Complete.SpillShape
import CompCert4Lean.Allocator.Complete.SpillStep

set_option autoImplicit false

/-!
# Reload equations hold their values' keys (completeness plan, item (c1))

A spill round reuses a reload temporary while an equation `value = temporary` is live, including
across an edge into a single-predecessor block. In the final round, on the *unfiltered* holds
(`holdsStepU`: `holdsStep` without the root filter at a range root's redefinition), every fresh
equation temporary at the start of a block holds every key of its value's range root.

`insertSpills_reuse` is `SpillTraversal.insertSpills_runs` with the block invariant `Reuse`. A
block's rewriting keeps it instruction by instruction (`spillInstruction_inv`). Within one
instruction an equation may name a temporary that is about to be (re)defined (`Pend`): a saved
result's temporary between its definition and its spill, or a two-address temporary.
-/

namespace CompCert4Lean.Allocator.Complete.SpillReuse

open Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation SpillTraversal SpillShape

/-! ## The unfiltered holds step -/

section Step

variable (origin : Array (List Nat))

/-- `setHolds` without the root filter: a range root's holds are its origin, so setting them does
nothing. -/
def setHoldsU (x : Nat) (keys : List Nat) (holds : Holds) : Holds :=
  match origin[x]? with
  | some (_ :: _) => holds
  | _ => holds.insert x keys

/-- `holdsStep` over `setHoldsU`. -/
def holdsStepU (holds : Holds) : XInstruction → Holds
  | .move source destination | .reload source destination =>
      setHoldsU origin destination (holdsOf origin holds source) holds
  | .spill temporary value =>
      let holds := setHoldsU origin value [] holds
      let keys := holdsOf origin holds temporary
      let extra := (holdsOf origin holds value).filter (!keys.contains ·)
      setHoldsU origin temporary (keys ++ extra) holds
  | .parmove sources destinations _ _ =>
      let values := sources.map (holdsOf origin holds)
      (destinations.zip values).foldl (fun holds (d, keys) => setHoldsU origin d keys holds) holds
  | .op _ _ destination | .load _ _ _ destination => setHoldsU origin destination [] holds
  | .call _ _ _ results => results.foldl (fun holds d => setHoldsU origin d [] holds) holds
  | .builtin _ _ result =>
      (params_of_builtin_res result).foldl (fun holds d => setHoldsU origin d [] holds) holds
  | _ => holds

/-- `x` is not a range root. -/
def NonRoot (x : Nat) : Prop := ∀ (k : Nat) (l : List Nat), origin[x]? ≠ some (k :: l)

end Step

section StepFacts

variable {origin : Array (List Nat)}

theorem setHoldsU_ne {x y : Nat} {keys : List Nat} {G : Holds} (h : x ≠ y) :
    (setHoldsU origin x keys G).getD y [] = G.getD y [] := by
  unfold setHoldsU
  split
  · rfl
  · rw [Std.TreeMap.getD_insert]
    split
    · next he => rw [Nat.compare_eq_eq] at he; exact absurd he h
    · rfl

theorem setHoldsU_self {x : Nat} {keys : List Nat} {G : Holds} (hx : NonRoot origin x) :
    (setHoldsU origin x keys G).getD x [] = keys := by
  unfold setHoldsU
  split
  · next k l h => exact absurd h (hx _ _)
  · rw [Std.TreeMap.getD_insert]
    split
    · rfl
    · next he => exact absurd (Nat.compare_eq_eq.2 rfl) he

theorem origin_sub_holdsOf {v k : Nat} {G : Holds} (h : k ∈ origin[v]?.getD []) :
    k ∈ holdsOf origin G v := by
  unfold holdsOf
  split
  · next key rest he => rw [he] at h; exact h
  · next hn =>
      cases ho : origin[v]? with
      | none => rw [ho] at h; simp at h
      | some l =>
          rw [ho] at h
          cases l with
          | nil => simp at h
          | cons key rest => exact absurd ho (hn key rest)

theorem holdsOf_nonroot {x : Nat} {G : Holds} (hx : NonRoot origin x) :
    holdsOf origin G x = G.getD x [] := by
  unfold holdsOf
  split
  · next k l h => exact absurd h (hx _ _)
  · rfl

theorem foldl_pairs_ne (t : Nat) :
    ∀ (l : List (Nat × List Nat)) (G : Holds), (∀ p ∈ l, p.1 ≠ t) →
      (l.foldl (fun holds (p : Nat × List Nat) => match p with
        | (d, keys) => setHoldsU origin d keys holds) G).getD t [] = G.getD t []
  | [], _, _ => rfl
  | (d, keys) :: rest, G, h => by
      simp only [List.foldl_cons]
      rw [foldl_pairs_ne t rest _ fun p hp => h p (by simp [hp])]
      exact setHoldsU_ne (h (d, keys) (by simp))

theorem foldl_list_ne (t : Nat) :
    ∀ (l : List Nat) (G : Holds), t ∉ l →
      (l.foldl (fun holds d => setHoldsU origin d [] holds) G).getD t [] = G.getD t []
  | [], _, _ => rfl
  | d :: rest, G, h => by
      simp only [List.foldl_cons]
      rw [foldl_list_ne t rest _ fun hm => h (by simp [hm])]
      exact setHoldsU_ne fun e => h (by simp [e])

theorem mem_zip_fst {α β : Type} {p : α × β} : ∀ {xs : List α} {ys : List β},
    p ∈ xs.zip ys → p.1 ∈ xs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_zip_fst h)

/-- A non-root's unfiltered holds only grow across an instruction that does not define it. -/
theorem stepU_keep {t : Nat} {G : Holds} {ins : XInstruction} (ht : NonRoot origin t)
    (hdef : t ∉ xtlDefs ins) : ∀ k ∈ G.getD t [], k ∈ (holdsStepU origin G ins).getD t [] := by
  intro k hk
  cases ins with
  | move s d | reload s d =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      simp only [holdsStepU]; rw [setHoldsU_ne (Ne.symm hdef)]; exact hk
  | spill tmp v =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      simp only [holdsStepU]
      by_cases htmp : tmp = t
      · subst htmp
        rw [setHoldsU_self ht, holdsOf_nonroot ht, setHoldsU_ne (Ne.symm hdef)]
        exact List.mem_append_left _ hk
      · rw [setHoldsU_ne htmp, setHoldsU_ne (Ne.symm hdef)]; exact hk
  | parmove sources destinations _ _ =>
      simp only [xtlDefs] at hdef
      simp only [holdsStepU]
      rw [foldl_pairs_ne t _ _ fun p hp e => hdef (e ▸ mem_zip_fst hp)]
      exact hk
  | op _ _ d | load _ _ _ d =>
      simp only [xtlDefs, List.mem_singleton] at hdef
      simp only [holdsStepU]; rw [setHoldsU_ne (Ne.symm hdef)]; exact hk
  | call _ _ _ results =>
      simp only [xtlDefs] at hdef
      simp only [holdsStepU]; rw [foldl_list_ne t _ _ hdef]; exact hk
  | builtin _ _ result =>
      simp only [xtlDefs] at hdef
      simp only [holdsStepU]; rw [foldl_list_ne t _ _ hdef]; exact hk
  | store | tailcall | cond | jumptable | ret | branch => exact hk

theorem stepU_spill {t v : Nat} {G : Holds} (ht : NonRoot origin t) :
    ∀ k ∈ origin[v]?.getD [], k ∈ (holdsStepU origin G (.spill t v)).getD t [] := by
  intro k hk
  simp only [holdsStepU]
  rw [setHoldsU_self ht]
  by_cases hc : (holdsOf origin (setHoldsU origin v [] G) t).contains k = true
  · exact List.mem_append_left _ (List.contains_iff_mem.1 hc)
  · refine List.mem_append_right _ (List.mem_filter.2 ⟨origin_sub_holdsOf hk, ?_⟩)
    simpa using hc

theorem stepU_reload {t v : Nat} {G : Holds} (ht : NonRoot origin t) :
    ∀ k ∈ origin[v]?.getD [], k ∈ (holdsStepU origin G (.reload v t)).getD t [] := by
  intro k hk
  simp only [holdsStepU]
  rw [setHoldsU_self ht]
  exact origin_sub_holdsOf hk

end StepFacts

/-! ## The invariant inside one instruction -/

section Inv

variable (origin : Array (List Nat)) (V : Nat) (H : Holds)

/-- The temporary of `e` holds every key of its value (a non-root's origin is empty). -/
def OK (e : Equation) (G : Holds) : Prop :=
  ∀ k ∈ origin[e.value]?.getD [], k ∈ G.getD e.temporary []

/-- The unfiltered holds after the code emitted so far, from `H`. -/
def Hof (s : SpillState) : Holds := s.code.toList.foldl (holdsStepU origin) H

/-- `t` is a pending temporary. -/
def Pends (Pend : List (Nat × Nat)) (t : Nat) : Prop := ∃ p ∈ Pend, p.1 = t

/-- At least `m ≥ V` variables; pending temporaries `(t, v)` are fresh variables whose equations
name `v`; every other fresh equation temporary holds its value's keys. -/
def Inv (m : Nat) (Pend : List (Nat × Nat)) (s : SpillState) : Prop :=
  V ≤ m ∧ m ≤ s.variables.size ∧ (∀ p ∈ Pend, V ≤ p.1 ∧ p.1 < s.variables.size) ∧
  ∀ e ∈ s.equations, V ≤ e.temporary → e.temporary < s.variables.size ∧
    (∀ p ∈ Pend, p.1 = e.temporary → p.2 = e.value) ∧
    (¬ Pends Pend e.temporary → OK origin e (Hof origin H s))

end Inv

section InvFacts

variable {origin : Array (List Nat)} {V : Nat} {H : Holds} {m : Nat} {Pend : List (Nat × Nat)}

/-- Equations each copied (up to age) from old ones, same code and variables. -/
theorem Inv.frame {s s' : SpillState} (h : Inv origin V H m Pend s)
    (hv : s'.variables = s.variables) (hc : s'.code = s.code)
    (he : ∀ e ∈ s'.equations, ∃ o ∈ s.equations, e.value = o.value ∧ e.temporary = o.temporary) :
    Inv origin V H m Pend s' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hH : Hof origin H s' = Hof origin H s := by simp only [Hof, hc]
  refine ⟨h1, hv ▸ h2, fun p hp => hv ▸ h3 p hp, fun e hee hV => ?_⟩
  obtain ⟨o, ho, hval, htmp⟩ := he e hee
  obtain ⟨a, b, c⟩ := h4 o ho (htmp ▸ hV)
  refine ⟨hv ▸ htmp ▸ a, fun p hp ht => hval ▸ b p hp (htmp ▸ ht), fun hn => ?_⟩
  rw [hH]
  intro k hk
  rw [htmp]
  exact c (htmp ▸ hn) k (hval ▸ hk)

/-- A pending temporary with no equation can be added. -/
theorem Inv.pend {s : SpillState} (h : Inv origin V H m Pend s) {t v : Nat} (ht : V ≤ t)
    (hlt : t < s.variables.size) (hab : ∀ e ∈ s.equations, e.temporary ≠ t) :
    Inv origin V H m ((t, v) :: Pend) s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun p hp => ?_, fun e he hV => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨ht, hlt⟩
    · exact h3 p hp
  · obtain ⟨a, b, c⟩ := h4 e he hV
    refine ⟨a, fun p hp hpt => ?_, fun hn => c fun ⟨p, hp, hpt⟩ => hn ⟨p, by simp [hp], hpt⟩⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact absurd hpt.symm (hab e he)
    · exact b p hp hpt

/-- Pending temporaries whose value's keys their holds contain can be dropped. -/
theorem Inv.unpend {s : SpillState} {P' : List (Nat × Nat)} (h : Inv origin V H m (P' ++ Pend) s)
    (hok : ∀ p ∈ P', OK origin { value := p.2, temporary := p.1 } (Hof origin H s)) :
    Inv origin V H m Pend s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun p hp => h3 p (by simp [hp]), fun e he hV => ?_⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  refine ⟨a, fun p hp hpt => b p (by simp [hp]) hpt, fun hn => ?_⟩
  by_cases hq : Pends P' e.temporary
  · obtain ⟨p, hp, hpt⟩ := hq
    have hval := b p (by simp [hp]) hpt
    intro k hk
    have := hok p hp k (by simpa [hval] using hk)
    simpa [hpt] using this
  · refine c fun ⟨p, hp, hpt⟩ => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact hq ⟨p, hp, hpt⟩
    · exact hn ⟨p, hp, hpt⟩

end InvFacts

/-! ## The spill monad's primitives -/

section Prims

variable {origin : Array (List Nat)} {V : Nat} {H : Holds} {m : Nat} {Pend : List (Nat × Nat)}

theorem trim_inv (maxAge : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (fun _ s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (modify fun state => { state with equations := trimEquations 3 maxAge state.equations } :
        SpillM Unit) :=
  SOutcome.modify' fun s ⟨h, hf⟩ =>
    ⟨h.frame rfl rfl fun e he => trimEquations_mem 3 maxAge s.equations e he, hf⟩

theorem clear_inv (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (fun _ s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (modify fun state => { state with equations := [] } : SpillM Unit) :=
  SOutcome.modify' fun _ ⟨h, hf⟩ => ⟨h.frame rfl rfl (by simp), hf⟩

theorem kill_inv (value : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (fun _ s => Inv origin V H m Pend s ∧ F s.code s.variables ∧
        ∀ e ∈ s.equations, e.value ≠ value ∧ e.temporary ≠ value) (killValue value) := by
  refine SOutcome.modify' fun s ⟨h, hf⟩ => ⟨h.frame rfl rfl fun e he => ?_, hf, fun e he => ?_⟩
  · simp only [killEquation, List.mem_filter] at he
    exact ⟨e, he.1, rfl, rfl⟩
  · simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
    exact he.2

theorem kill_inv' (value : Nat) (F : Array XInstruction → Array Variable → Prop) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (fun _ s => Inv origin V H m Pend s ∧ F s.code s.variables) (killValue value) :=
  SOutcome.mono (kill_inv value F) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨h.1, h.2.1⟩

theorem remember_inv (value temporary : Nat) (F : Array XInstruction → Array Variable → Prop)
    (hfun : ∀ p ∈ Pend, p.1 = temporary → p.2 = value) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ F s.code s.variables ∧
        (V ≤ temporary → temporary < s.variables.size ∧
          (¬ Pends Pend temporary → OK origin { value, temporary } (Hof origin H s))))
      (fun _ s => Inv origin V H m Pend s ∧ F s.code s.variables)
      (rememberValue value temporary) := by
  refine SOutcome.modify' fun s ⟨⟨h1, h2, h3, h4⟩, hf, ht⟩ => ⟨⟨h1, h2, h3, fun e he hV => ?_⟩, hf⟩
  rcases List.mem_cons.1 he with rfl | he
  · obtain ⟨a, b⟩ := ht hV
    exact ⟨a, hfun, b⟩
  · exact h4 e he hV

theorem emit_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) (ins : XInstruction) (G : Holds)
    (Fv : Array Variable → Prop) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ Hof origin H s = G ∧ Fv s.variables ∧
        ∀ x ∈ xtlDefs ins, V ≤ x → Pends Pend x ∨ ∀ e ∈ s.equations, e.temporary ≠ x)
      (fun _ s => Inv origin V H m Pend s ∧ Hof origin H s = holdsStepU origin G ins ∧
        Fv s.variables)
      (emitSpill ins) := by
  refine SOutcome.modify' fun s ⟨⟨h1, h2, h3, h4⟩, hG, hFv, hdef⟩ => ?_
  have hH : Hof origin H { s with code := s.code.push ins } = holdsStepU origin G ins := by
    simp only [Hof, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hG]; rfl
  refine ⟨⟨h1, h2, h3, fun e he hV => ?_⟩, hH, hFv⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  refine ⟨a, b, fun hn => ?_⟩
  rw [hH]
  intro k hk
  have hnd : e.temporary ∉ xtlDefs ins := fun hm => by
    rcases hdef _ hm hV with hp | hab
    · exact hn hp
    · exact hab e he rfl
  exact stepU_keep (hroot _ hV) hnd k (hG ▸ c hn k hk)

theorem Inv.push {s : SpillState} (h : Inv origin V H m Pend s) (info : Variable) :
    Inv origin V H m Pend { s with variables := s.variables.push info } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by simp; omega, fun p hp => ?_, fun e he hV => ?_⟩
  · have := h3 p hp; simp; omega
  · obtain ⟨a, b, c⟩ := h4 e he hV
    exact ⟨by simp; omega, b, c⟩

theorem spillTemporary_inv (value : Nat) (G : Holds) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ Hof origin H s = G)
      (fun r s => Inv origin V H m Pend s ∧ Hof origin H s = G ∧ V ≤ r ∧ r < s.variables.size ∧
        (∀ e ∈ s.equations, e.temporary ≠ r) ∧ ¬ Pends Pend r) (spillTemporary value) := by
  intro state ⟨hi, hG⟩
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
    obtain ⟨h1, h2, h3, h4⟩ := hi
    refine ⟨hpush, hG, by omega, by simp, fun e he => ?_, fun ⟨p, hp, hpt⟩ => ?_⟩
    · by_cases hV : V ≤ e.temporary
      · have := (h4 e he hV).1; omega
      · omega
    · have := (h3 p hp).2; omega

theorem reloadValue_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (value : Nat) :
    SOutcome spillErrors (Inv origin V H m Pend)
      (fun r s => Inv origin V H m Pend s ∧
        ((r = value ∧ spilled.contains value = false) ∨ (V ≤ r → r < s.variables.size)))
      (reloadValue spilled value) := by
  unfold reloadValue
  refine SOutcome.ite (fun hc => SOutcome.pure fun s hs => ⟨hs, .inl ⟨rfl, by simpa using hc⟩⟩)
    fun _ => ?_
  refine SOutcome.get_bind fun current _ => ?_
  split
  · rename_i equation hfind
    refine SOutcome.bind (SOutcome.modify' (Q := fun _ s => Inv origin V H m Pend s ∧
      (V ≤ equation.temporary → equation.temporary < s.variables.size)) fun s hs => ?_) fun _ =>
        SOutcome.pure fun _ hs => ⟨hs.1, .inr hs.2⟩
    obtain ⟨rfl, hs⟩ := hs
    exact ⟨hs.frame rfl rfl fun e he => ⟨e, he, rfl, rfl⟩,
      fun hV => (hs.2.2.2 equation (List.mem_of_find?_eq_some hfind) hV).1⟩
  · refine SOutcome.bind (SOutcome.mono (spillTemporary_inv value (Hof origin H current))
      (fun s hs => ⟨hs.2, hs.1 ▸ rfl⟩) (fun _ h => h) fun _ _ h => h) fun temporary => ?_
    refine SOutcome.of_forall fun s ⟨hs, hG, hV, hlt, hab, hnp⟩ => ?_
    refine SOutcome.bind (SOutcome.mono
      (emit_inv (H := H) (m := m) (Pend := Pend) hroot (.reload value temporary) (Hof origin H s)
        (fun vs => temporary < vs.size))
      (fun s' h => ?_) (fun _ h => h) fun _ _ h => h) fun _ => ?_
    · subst h
      refine ⟨hs, rfl, hlt, fun x hx _ => .inr ?_⟩
      simp only [xtlDefs, List.mem_singleton] at hx
      subst hx; exact hab
    refine SOutcome.bind (SOutcome.mono (remember_inv (H := H) (m := m)
      (F := fun _ vs => temporary < vs.size)
      value temporary (fun p hp hpt => absurd ⟨p, hp, hpt⟩ hnp)) (fun s' h => ?_) (fun _ h => h)
      fun _ _ h => h) fun _ => SOutcome.pure fun _ h => ⟨h.1, .inr fun _ => h.2⟩
    obtain ⟨hi, hH, hlt'⟩ := h
    refine ⟨hi, hlt', fun _ => ⟨hlt', fun _ => ?_⟩⟩
    rw [hH]
    exact stepU_reload (hroot _ hV)

theorem reloadValues_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (values : List Nat) :
    SOutcome spillErrors (Inv origin V H m Pend) (fun _ s => Inv origin V H m Pend s)
      (values.mapM (reloadValue spilled)) :=
  SOutcome.mono (SOutcome.mapM (Q := fun _ _ => True) _ (fun v => SOutcome.mono
    (reloadValue_inv hroot spilled v) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨trivial, h.1⟩)
    values) (fun _ h => h) (fun _ h => h) fun _ _ h => h.2

theorem reloadBuiltin_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet) :
    ∀ (argument : builtin_arg Nat),
      SOutcome spillErrors (Inv origin V H m Pend) (fun _ s => Inv origin V H m Pend s)
        (reloadBuiltin spilled argument)
  | .BA value => by
      unfold reloadBuiltin
      exact SOutcome.bind (reloadValue_inv hroot spilled value) fun _ =>
        SOutcome.pure fun _ h => h.1
  | .BA_splitlong first second | .BA_addptr first second => by
      unfold reloadBuiltin
      exact SOutcome.bind (reloadBuiltin_inv hroot spilled first) fun _ =>
        SOutcome.bind (reloadBuiltin_inv hroot spilled second) fun _ => SOutcome.pure fun _ h => h
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin
      exact SOutcome.pure fun _ h => h

theorem reloadBuiltins_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (arguments : List (builtin_arg Nat)) :
    SOutcome spillErrors (Inv origin V H m Pend) (fun _ s => Inv origin V H m Pend s)
      (arguments.mapM (reloadBuiltin spilled)) :=
  SOutcome.mono (SOutcome.mapM (Q := fun _ _ => True) _ (fun a => SOutcome.mono
    (reloadBuiltin_inv hroot spilled a) (fun _ h => h) (fun _ h => h) fun _ _ h => ⟨trivial, h⟩)
    arguments) (fun _ h => h) (fun _ h => h) fun _ _ h => h.2

theorem Inv.perm {P1 P2 : List (Nat × Nat)} {s : SpillState} (h : Inv origin V H m P1 s)
    (hp : ∀ p, p ∈ P1 ↔ p ∈ P2) : Inv origin V H m P2 s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun p hq => h3 p ((hp p).2 hq), fun e he hV => ?_⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  exact ⟨a, fun p hq hpt => b p ((hp p).2 hq) hpt,
    fun hn => c fun ⟨p, hq, hpt⟩ => hn ⟨p, (hp p).1 hq, hpt⟩⟩

/-- The spill code saving results: one spill per new pending temporary. -/
def spillsOf (P' : List (Nat × Nat)) : List XInstruction := P'.map fun p => .spill p.1 p.2

/-- New pending temporaries: fresh, not already pending, for values below `V`. -/
def NewPend (V : Nat) (Pend P' : List (Nat × Nat)) : Prop :=
  ∀ p ∈ P', V ≤ p.1 ∧ p.2 < V ∧ ¬ Pends Pend p.1

theorem saveValue_inv (spilled : IndexSet) (value : Nat) (hv : value < V)
    (Pend : List (Nat × Nat)) :
    SOutcome spillErrors (Inv origin V H m Pend)
      (fun r s => ∃ P', Inv origin V H m (P' ++ Pend) s ∧ r.2 = spillsOf P' ∧
        NewPend V Pend P' ∧ (r.1 = value ∨ Pends P' r.1) ∧ (P' = [] ∨ P' = [(r.1, value)]))
      (saveValue spilled value) := by
  unfold saveValue
  refine SOutcome.bind (SOutcome.mono (kill_inv' (H := H) (m := m) (Pend := Pend) value
    (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
  refine SOutcome.ite (fun _ => SOutcome.pure fun s hs =>
    ⟨[], hs, rfl, fun _ h => by simp at h, .inl rfl, .inl rfl⟩) fun _ => ?_
  refine SOutcome.of_forall fun s0 hs0 => ?_
  refine SOutcome.bind (SOutcome.mono (spillTemporary_inv value (Hof origin H s0))
    (fun s h => ⟨h ▸ hs0, h ▸ rfl⟩) (fun _ h => h) fun _ _ h => h) fun temporary => ?_
  refine SOutcome.of_forall fun s ⟨hs, _, hV, hlt, hab, hnp⟩ => ?_
  have hp : Inv origin V H m ((temporary, value) :: Pend) s := hs.pend hV hlt hab
  refine SOutcome.bind (SOutcome.mono (remember_inv (H := H) (m := m)
    (Pend := (temporary, value) :: Pend) (F := fun _ _ => True) value temporary ?_)
    (fun s' h => h ▸ ⟨hp, trivial, fun _ => ⟨hlt, fun hn => absurd ⟨_, List.mem_cons_self, rfl⟩ hn⟩⟩)
    (fun _ h => h) fun _ _ h => h.1) fun _ => SOutcome.pure fun _ h =>
      ⟨[(temporary, value)], h, rfl, fun p hq => ?_, .inr ⟨_, List.mem_cons_self, rfl⟩, .inr rfl⟩
  · intro p hq hpt
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · exact absurd ⟨p, hq, hpt⟩ hnp
  · simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨hV, hv, hnp⟩


theorem saveBuiltin_inv (spilled : IndexSet) :
    ∀ (result : builtin_res Nat), (∀ y ∈ params_of_builtin_res result, y < V) →
      ∀ (Pend : List (Nat × Nat)),
      SOutcome spillErrors (Inv origin V H m Pend)
        (fun r s => ∃ P', Inv origin V H m (P' ++ Pend) s ∧ r.2 = spillsOf P' ∧
          NewPend V Pend P' ∧ ∀ y ∈ params_of_builtin_res r.1, y < V ∨ Pends P' y)
        (saveBuiltin spilled result)
  | .BR value, hres, Pend => by
      unfold saveBuiltin
      have hv : value < V := hres value (by simp [params_of_builtin_res])
      refine SOutcome.bind (saveValue_inv spilled value hv Pend) fun r =>
        SOutcome.pure fun _ ⟨P', hi, hc, hn, hr, _⟩ => ⟨P', hi, hc, hn, fun y hy => ?_⟩
      simp only [params_of_builtin_res, List.mem_singleton] at hy
      subst hy
      rcases hr with hr | hr
      · exact .inl (hr ▸ hv)
      · exact .inr hr
  | .BR_none, _, Pend => by
      unfold saveBuiltin
      exact SOutcome.pure fun _ hs => ⟨[], hs, rfl, fun _ h => by simp at h,
        fun y hy => by simp [params_of_builtin_res] at hy⟩
  | .BR_splitlong high low, hres, Pend => by
      unfold saveBuiltin
      refine SOutcome.bind (saveBuiltin_inv spilled high
        (fun y hy => hres y (by simp [params_of_builtin_res, hy])) Pend) fun h' => ?_
      refine SOutcome.of_forall fun s ⟨P1, hs, hc1, hn1, hp1⟩ => ?_
      refine SOutcome.mono (P := Inv origin V H m (P1 ++ Pend)) ?_ (fun _ h => h ▸ hs)
        (fun _ h => h) fun _ _ h => h
      refine SOutcome.bind (saveBuiltin_inv spilled low
        (fun y hy => hres y (by simp [params_of_builtin_res, hy])) (P1 ++ Pend)) fun l' =>
          SOutcome.pure fun _ ⟨P2, hs', hc2, hn2, hp2⟩ =>
            ⟨P1 ++ P2, hs'.perm fun p => by simp only [List.mem_append]; grind, ?_, ?_, ?_⟩
      · simp [hc1, hc2, spillsOf]
      · intro p hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hn1 p hq
        · obtain ⟨a, b, c⟩ := hn2 p hq
          exact ⟨a, b, fun ⟨q, hq', hqt⟩ => c ⟨q, List.mem_append_right _ hq', hqt⟩⟩
      · intro y hy
        simp only [params_of_builtin_res, List.mem_append] at hy
        rcases hy with hy | hy
        · exact (hp1 y hy).imp id fun ⟨q, hq, hqt⟩ => ⟨q, List.mem_append_left _ hq, hqt⟩
        · exact (hp2 y hy).imp id fun ⟨q, hq, hqt⟩ => ⟨q, List.mem_append_right _ hq, hqt⟩

/-- Emitting the spills of saved results makes each saved temporary hold its value's keys. -/
theorem forM_spills_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) :
    ∀ (P' Done : List (Nat × Nat)), (∀ p ∈ P', V ≤ p.1 ∧ p.2 < V) → (∀ p ∈ Done, V ≤ p.1) →
      SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧
          ∀ p ∈ Done, OK origin { value := p.2, temporary := p.1 } (Hof origin H s))
        (fun _ s => Inv origin V H m Pend s ∧
          ∀ p ∈ Done ++ P', OK origin { value := p.2, temporary := p.1 } (Hof origin H s))
        ((spillsOf P').forM emitSpill)
  | [], Done, _, _ => fun s hs => ⟨hs.1, fun q hq => hs.2 q (by simpa using hq)⟩
  | p :: rest, Done, hP, hD => by
      simp only [spillsOf, List.map_cons, List.forM]
      have hp := hP p (by simp)
      refine SOutcome.of_forall fun s ⟨hs, hok⟩ => ?_
      refine SOutcome.bind (SOutcome.mono (emit_inv (H := H) (m := m) (Pend := Pend) hroot
        (.spill p.1 p.2) (Hof origin H s) (fun _ => True)) (fun s' h => by
          subst h
          exact ⟨hs, rfl, trivial, fun x hx hV => by
            simp only [xtlDefs, List.mem_singleton] at hx; have := hp.2; omega⟩)
        (fun _ h => h) fun _ _ h => h) fun _ => ?_
      have := forM_spills_inv hroot rest (Done ++ [p]) (fun q hq => hP q (by simp [hq]))
        (fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact hD q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact hp.1)
      refine SOutcome.mono this (fun s' ⟨hs', hH, _⟩ => ⟨hs', fun q hq => ?_⟩) (fun _ h => h)
        fun _ _ h => ⟨h.1, by simpa using h.2⟩
      rw [hH]
      rcases List.mem_append.1 hq with hq | hq
      · have hq1 := hD q hq
        have hp2 := hp.2
        intro k hk
        exact stepU_keep (hroot _ hq1) (fun hm => by
          simp only [xtlDefs, List.mem_singleton] at hm; omega) k (hok q hq k hk)
      · simp only [List.mem_singleton] at hq; subst hq
        exact stepU_spill (hroot _ hp.1)

theorem Inv.unpend_absent {s : SpillState} {P' : List (Nat × Nat)}
    (h : Inv origin V H m (P' ++ Pend) s) (hab : ∀ e ∈ s.equations, ¬ Pends P' e.temporary) :
    Inv origin V H m Pend s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun p hp => h3 p (by simp [hp]), fun e he hV => ?_⟩
  obtain ⟨a, b, c⟩ := h4 e he hV
  refine ⟨a, fun p hp hpt => b p (by simp [hp]) hpt, fun hn => c fun ⟨p, hp, hpt⟩ => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hab e he ⟨p, hp, hpt⟩
  · exact hn ⟨p, hp, hpt⟩

theorem emit_ok (hroot : ∀ x, V ≤ x → NonRoot origin x) (ins : XInstruction)
    (hd : ∀ x ∈ xtlDefs ins, x < V ∨ Pends Pend x) :
    SOutcome spillErrors (Inv origin V H m Pend) (fun _ s => Inv origin V H m Pend s)
      (emitSpill ins) :=
  SOutcome.of_forall fun s hs => SOutcome.mono (emit_inv (H := H) (m := m) (Pend := Pend) hroot ins
    (Hof origin H s) (fun _ => True)) (fun s' h => by
      subst h
      refine ⟨hs, rfl, trivial, fun x hx hV => ?_⟩
      rcases hd x hx with h | h
      · omega
      · exact .inl h) (fun _ h => h) fun _ _ h => h.1

theorem finish_save (hroot : ∀ x, V ≤ x → NonRoot origin x) (P' : List (Nat × Nat))
    (hP : NewPend V Pend P') :
    SOutcome spillErrors (Inv origin V H m (P' ++ Pend)) (fun _ s => Inv origin V H m Pend s)
      ((spillsOf P').forM emitSpill) :=
  SOutcome.mono (forM_spills_inv (Pend := P' ++ Pend) hroot P' []
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) (by simp))
    (fun s hs => ⟨hs, by simp⟩) (fun _ h => h) fun _ _ h => h.1.unpend (by simpa using h.2)

/-- The holds condition carried across kills and remembers after a spill of `t` into `v`. -/
def SpillOK (origin : Array (List Nat)) (V : Nat) (H : Holds) (v t : Nat)
    (c : Array XInstruction) (vs : Array Variable) : Prop :=
  V ≤ t → t < vs.size ∧ OK origin { value := v, temporary := t } (c.toList.foldl (holdsStepU origin) H)

/-- Emitting `spill t v` (for `v` below `V`) gives `SpillOK`. -/
theorem emit_spill_ok (hroot : ∀ x, V ≤ x → NonRoot origin x) (t v : Nat) (hv : v < V) :
    SOutcome spillErrors (fun s => Inv origin V H m Pend s ∧ (V ≤ t → t < s.variables.size))
      (fun _ s => Inv origin V H m Pend s ∧ SpillOK origin V H v t s.code s.variables)
      (emitSpill (.spill t v)) :=
  SOutcome.of_forall fun s ⟨hs, ht⟩ => SOutcome.mono (emit_inv (H := H) (m := m) (Pend := Pend)
    hroot (.spill t v) (Hof origin H s) (fun vs => V ≤ t → t < vs.size)) (fun s' h => by
      subst h
      exact ⟨hs, rfl, ht, fun x hx hV => by simp only [xtlDefs, List.mem_singleton] at hx; omega⟩)
    (fun _ h => h) fun _ s' ⟨hs', hH, hlt⟩ => ⟨hs', fun hV => ⟨hlt hV, by
      show OK origin _ (Hof origin H s')
      rw [hH]; exact stepU_spill (hroot _ hV)⟩⟩

end Prims

/-! ## One instruction -/

section Instruction

variable {origin : Array (List Nat)} {V : Nat} {H : Holds} {m : Nat}

theorem spillInstruction_inv (hroot : ∀ x, V ≤ x → NonRoot origin x) (spilled : IndexSet)
    (maxAge : Nat) (ins : XInstruction) (hdefs : ∀ x ∈ xtlDefs ins, x < V) :
    SOutcome spillErrors (Inv origin V H m []) (fun _ => Inv origin V H m [])
      (spillInstruction spilled maxAge ins) := by
  unfold spillInstruction
  refine SOutcome.bind (SOutcome.mono (trim_inv maxAge (fun _ _ => True))
    (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
  have low : ∀ x ∈ xtlDefs ins, x < V ∨ Pends ([] : List (Nat × Nat)) x := fun x hx =>
    .inl (hdefs x hx)
  cases ins with
  | move source destination =>
      have hd : destination < V := hdefs _ (by simp [xtlDefs])
      refine SOutcome.ite (fun _ => ?_) fun _ => ?_
      · refine SOutcome.bind (SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
          (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
        refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
        exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
          (fun _ h => h) fun _ _ h => h.1
      refine SOutcome.ite (fun hboth => ?_) fun _ => ?_
      · simp only [Bool.and_eq_true] at hboth
        refine SOutcome.bind (reloadValue_inv hroot spilled source) fun temporary => ?_
        refine SOutcome.of_forall fun s ⟨hs, ht⟩ => ?_
        have ht' : V ≤ temporary → temporary < s.variables.size := by
          rcases ht with ⟨_, h⟩ | h
          · rw [hboth.1] at h; cases h
          · exact h
        refine SOutcome.bind (SOutcome.mono (emit_spill_ok (H := H) (m := m) (Pend := []) hroot
          temporary destination hd) (fun s' h => h ▸ ⟨hs, ht'⟩) (fun _ h => h) fun _ _ h => h)
          fun _ => ?_
        refine SOutcome.bind (kill_inv' destination (SpillOK origin V H destination temporary))
          fun _ => ?_
        exact SOutcome.mono (remember_inv destination temporary
          (SpillOK origin V H destination temporary) (by simp))
          (fun _ ⟨hs, hF⟩ => ⟨hs, hF, fun hV => ⟨(hF hV).1, fun _ => (hF hV).2⟩⟩)
          (fun _ h => h) fun _ _ h => h.1
      · refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
        exact SOutcome.mono (kill_inv' destination (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
          (fun _ h => h) fun _ _ h => h.1
  | reload | spill => exact SOutcome.throw (by simp [spillErrors])
  | parmove sources destinations integerTemp floatTemp =>
      refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
      exact SOutcome.forM _ _ fun value _ => SOutcome.mono (kill_inv' value (fun _ _ => True))
        (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1
  | op operation arguments result =>
      have hd : result < V := hdefs _ (by simp [xtlDefs])
      dsimp only
      split
      · rename_i first rest htwo
        split
        · -- neither spilled
          refine SOutcome.bind (reloadValues_inv hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
          exact SOutcome.mono (kill_inv' result (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
        · -- result spilled, first not
          refine SOutcome.of_forall fun s0 hs0 => ?_
          refine SOutcome.bind (SOutcome.mono (spillTemporary_inv result (Hof origin H s0))
            (fun s h => ⟨h ▸ hs0, h ▸ rfl⟩) (fun _ h => h) fun _ _ h => h) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, _, hV, hlt, hab, _⟩ => ?_
          refine SOutcome.mono (P := Inv origin V H m [(temporary, result)]) ?_
            (fun _ h => h ▸ hs.pend hV hlt hab) (fun _ h => h) fun _ _ h => h
          have hpend : Pends [(temporary, result)] temporary := ⟨_, List.mem_singleton_self _, rfl⟩
          refine SOutcome.bind (reloadValues_inv hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_ok hroot _ fun x hx => by
            simp only [xtlDefs, List.mem_singleton] at hx; exact .inr (hx ▸ hpend)) fun _ => ?_
          refine SOutcome.bind (emit_ok hroot _ fun x hx => by
            simp only [xtlDefs, List.mem_singleton] at hx; exact .inr (hx ▸ hpend)) fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (emit_spill_ok (H := H) (m := m)
            (Pend := [(temporary, result)]) hroot temporary result hd)
            (fun s' h => ⟨h, fun _ => (h.2.2.1 _ (List.mem_singleton_self _)).2⟩) (fun _ h => h)
            fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (kill_inv' result (SpillOK origin V H result temporary)) fun _ => ?_
          refine SOutcome.mono (remember_inv result temporary
            (SpillOK origin V H result temporary) (by simp))
            (fun _ ⟨hs, hF⟩ => ⟨hs, hF, fun hV => ⟨(hF hV).1, fun _ => (hF hV).2⟩⟩)
            (fun _ h => h) fun _ _ h => ?_
          exact Inv.unpend (P' := [(temporary, result)]) h.1 fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; exact (h.2 hV).2
        · -- first spilled, result not
          refine SOutcome.bind (SOutcome.mono (kill_inv' result (fun _ _ => True))
            (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (remember_inv first result (fun _ _ => True)
            (by simp)) (fun _ h => ⟨h.1, trivial, fun hV => by omega⟩) (fun _ h => h)
            fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
          refine SOutcome.bind (reloadValues_inv hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
          exact SOutcome.mono (kill_inv' result (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
        · -- both spilled
          refine SOutcome.of_forall fun s0 hs0 => ?_
          refine SOutcome.bind (SOutcome.mono (spillTemporary_inv result (Hof origin H s0))
            (fun s h => ⟨h ▸ hs0, h ▸ rfl⟩) (fun _ h => h) fun _ _ h => h) fun temporary => ?_
          refine SOutcome.of_forall fun s ⟨hs, _, hV, hlt, hab, _⟩ => ?_
          refine SOutcome.mono (P := Inv origin V H m [(temporary, first)]) ?_
            (fun _ h => h ▸ hs.pend hV hlt hab) (fun _ h => h) fun _ _ h => h
          have hpend : Pends [(temporary, first)] temporary := ⟨_, List.mem_singleton_self _, rfl⟩
          refine SOutcome.bind (SOutcome.mono (remember_inv first temporary (fun _ _ => True)
            (by simp)) (fun s' h => ⟨h, trivial, fun _ =>
              ⟨(h.2.2.1 _ (List.mem_singleton_self _)).2, fun hn => absurd hpend hn⟩⟩)
            (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.bind (emit_ok hroot _ fun x hx => by
            simp only [xtlDefs, List.mem_singleton] at hx; exact .inr (hx ▸ hpend)) fun _ => ?_
          refine SOutcome.bind (reloadValues_inv hroot spilled rest) fun rest' => ?_
          refine SOutcome.bind (emit_ok hroot _ fun x hx => by
            simp only [xtlDefs, List.mem_singleton] at hx; exact .inr (hx ▸ hpend)) fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (emit_spill_ok (H := H) (m := m)
            (Pend := [(temporary, first)]) hroot temporary result hd)
            (fun s' h => ⟨h, fun _ => (h.2.2.1 _ (List.mem_singleton_self _)).2⟩) (fun _ h => h)
            fun _ _ h => h) fun _ => ?_
          refine SOutcome.bind (kill_inv' result (SpillOK origin V H result temporary)) fun _ => ?_
          refine SOutcome.bind (SOutcome.mono (kill_inv temporary (SpillOK origin V H result temporary))
            (Q' := fun _ s => Inv origin V H m [] s ∧ SpillOK origin V H result temporary s.code
              s.variables)
            (fun _ h => h) (fun _ h => h) fun _ _ h =>
              ⟨Inv.unpend_absent (P' := [(temporary, first)]) h.1 fun e he ⟨p, hp, hpt⟩ => by
                simp only [List.mem_singleton] at hp; subst hp; exact (h.2.2 e he).2 hpt.symm,
              h.2.1⟩) fun _ => ?_
          exact SOutcome.mono (remember_inv result temporary
            (SpillOK origin V H result temporary) (by simp))
            (fun _ ⟨hs, hF⟩ => ⟨hs, hF, fun hV => ⟨(hF hV).1, fun _ => (hF hV).2⟩⟩)
            (fun _ h => h) fun _ _ h => h.1
      · refine SOutcome.bind (reloadValues_inv hroot spilled _) fun arguments' => ?_
        refine SOutcome.bind (saveValue_inv spilled result hd []) fun r => ?_
        obtain ⟨r, after⟩ := r
        refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hr, _⟩ => ?_
        dsimp only at hc hr ⊢
        subst hc
        refine SOutcome.mono (P := Inv origin V H m (P' ++ [])) ?_ (fun _ h => h ▸ hs)
          (fun _ h => h) fun _ _ h => h
        refine SOutcome.bind (emit_ok hroot _ ?_) fun _ => finish_save hroot P' hn
        intro x hx
        simp only [xtlDefs, List.mem_singleton] at hx
        subst hx
        rcases hr with hr | hr
        · exact .inl (hr ▸ hd)
        · obtain ⟨p, hp, hpt⟩ := hr
          exact .inr ⟨p, List.mem_append_left _ hp, hpt⟩
  | load chunk address arguments destination =>
      have hd : destination < V := hdefs _ (by simp [xtlDefs])
      refine SOutcome.bind (reloadValues_inv hroot spilled arguments) fun arguments' => ?_
      refine SOutcome.bind (saveValue_inv spilled destination hd []) fun r => ?_
      obtain ⟨r, after⟩ := r
      refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hr, _⟩ => ?_
      dsimp only at hc hr ⊢
      subst hc
      refine SOutcome.mono (P := Inv origin V H m (P' ++ [])) ?_ (fun _ h => h ▸ hs)
        (fun _ h => h) fun _ _ h => h
      refine SOutcome.bind (emit_ok hroot _ ?_) fun _ => finish_save hroot P' hn
      intro x hx
      simp only [xtlDefs, List.mem_singleton] at hx
      subst hx
      rcases hr with hr | hr
      · exact .inl (hr ▸ hd)
      · obtain ⟨p, hp, hpt⟩ := hr
        exact .inr ⟨p, List.mem_append_left _ hp, hpt⟩
  | store chunk address arguments source =>
      refine SOutcome.bind (reloadValues_inv hroot spilled arguments) fun _ => ?_
      refine SOutcome.bind (reloadValue_inv hroot spilled source) fun _ => ?_
      exact SOutcome.mono (emit_ok hroot _ (by simp [xtlDefs])) (fun _ h => h.1) (fun _ h => h)
        fun _ _ h => h
  | call sign target arguments results =>
      dsimp only
      refine SOutcome.bind (SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
        (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      cases target with
      | inl value =>
          refine SOutcome.bind (SOutcome.map (Q := fun _ => Inv origin V H m [])
            (reloadValue_inv hroot spilled value) fun _ _ h => h.1) fun t => ?_
          refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
          exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
      | inr symbol =>
          refine SOutcome.bind (SOutcome.pure (Q := fun _ => Inv origin V H m []) fun _ h => h)
            fun t => ?_
          refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
          exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
  | tailcall sign target arguments =>
      dsimp only
      refine SOutcome.bind (SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
        (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      cases target with
      | inl value =>
          refine SOutcome.bind (SOutcome.map (Q := fun _ => Inv origin V H m [])
            (reloadValue_inv hroot spilled value) fun _ _ h => h.1) fun t => ?_
          refine SOutcome.bind (emit_ok hroot _ (by simp [xtlDefs])) fun _ => ?_
          exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
      | inr symbol =>
          refine SOutcome.bind (SOutcome.pure (Q := fun _ => Inv origin V H m []) fun _ h => h)
            fun t => ?_
          refine SOutcome.bind (emit_ok hroot _ (by simp [xtlDefs])) fun _ => ?_
          exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1
  | builtin external arguments result =>
      have hres : ∀ y ∈ params_of_builtin_res result, y < V := fun y hy =>
        hdefs y (by simpa [xtlDefs] using hy)
      cases external
      all_goals dsimp only
      case EF_annot | EF_debug =>
          try refine SOutcome.bind (SOutcome.mono
            (SOutcome.forM _ _ fun v _ => kill_inv' (origin := origin) (V := V) (H := H) (m := m)
              (Pend := []) v (fun _ _ => True))
            (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.bind (saveBuiltin_inv spilled result hres []) fun r => ?_
          obtain ⟨r, after⟩ := r
          refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hp⟩ => ?_
          dsimp only at hc hp ⊢
          subst hc
          refine SOutcome.mono (P := Inv origin V H m (P' ++ [])) ?_ (fun _ h => h ▸ hs)
            (fun _ h => h) fun _ _ h => h
          refine SOutcome.bind (emit_ok hroot _ fun x hx => ?_) fun _ => finish_save hroot P' hn
          simp only [xtlDefs] at hx
          rcases hp x hx with h | ⟨p, hq, hpt⟩
          · exact .inl h
          · exact .inr ⟨p, List.mem_append_left _ hq, hpt⟩
      all_goals try
          refine SOutcome.bind (SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
            (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
      all_goals
          -- inline assembly first clears the equations
          try refine SOutcome.bind (SOutcome.mono (clear_inv (fun _ _ => True))
            (fun _ h => ⟨h, trivial⟩) (fun _ h => h) fun _ _ h => h.1) fun _ => ?_
          refine SOutcome.bind (reloadBuiltins_inv hroot spilled arguments) fun arguments' => ?_
          refine SOutcome.bind (saveBuiltin_inv spilled result hres []) fun r => ?_
          obtain ⟨r, after⟩ := r
          refine SOutcome.of_forall fun s ⟨P', hs, hc, hn, hp⟩ => ?_
          dsimp only at hc hp ⊢
          subst hc
          refine SOutcome.mono (P := Inv origin V H m (P' ++ [])) ?_ (fun _ h => h ▸ hs)
            (fun _ h => h) fun _ _ h => h
          refine SOutcome.bind (emit_ok hroot _ fun x hx => ?_) fun _ => ?_
          simp only [xtlDefs] at hx
          rcases hp x hx with h | ⟨p, hq, hpt⟩
          · exact .inl h
          · exact .inr ⟨p, List.mem_append_left _ hq, hpt⟩
          refine SOutcome.bind (finish_save hroot P' hn) fun _ => ?_
          first
            | exact SOutcome.pure fun _ h => h
            | exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
                (fun _ h => h) fun _ _ h => h.1
  | cond condition arguments ifTrue ifFalse =>
      refine SOutcome.bind (reloadValues_inv hroot spilled arguments) fun _ => ?_
      exact emit_ok hroot _ (by simp [xtlDefs])
  | jumptable argument targets =>
      refine SOutcome.bind (reloadValue_inv hroot spilled argument) fun _ => ?_
      exact SOutcome.mono (emit_ok hroot _ (by simp [xtlDefs])) (fun _ h => h.1) (fun _ h => h)
        fun _ _ h => h
  | ret arguments =>
      refine SOutcome.bind (emit_ok hroot _ low) fun _ => ?_
      exact SOutcome.mono (clear_inv (fun _ _ => True)) (fun _ h => ⟨h, trivial⟩)
        (fun _ h => h) fun _ _ h => h.1
  | branch node => exact emit_ok hroot _ low

end Instruction

/-! ## A block, and a whole spill round -/

/-- Fresh equation temporaries are variables and hold their values' keys. -/
def Reuse (origin : Array (List Nat)) (V : Nat) (E : List Equation) (H : Holds)
    (vs : Array Variable) : Prop :=
  ∀ e ∈ E, V ≤ e.temporary → e.temporary < vs.size ∧ OK origin e H

/-- The unfiltered holds traversal of `f`, in `holdsAtBlocks`' order, with no block-end step. -/
def shadowHolds (origin : Array (List Nat)) (f : XFunction) : Array Holds × Array Holds :=
  holdsTraversal f.blocks (holdsStepU origin) (fun _ holds => holds)
    (f.entry :: (List.range f.blocks.size).filter (fun index =>
        (f.blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false) ++
      List.range f.blocks.size) {}
    (Array.replicate f.blocks.size {}) (Array.replicate f.blocks.size {})

theorem block_reuse {origin : Array (List Nat)} {V : Nat} (hroot : ∀ x, V ≤ x → NonRoot origin x)
    (spilled : IndexSet) (maxAge : Nat) (b : Bool) (xs : List XInstruction)
    (hdefs : ∀ ins ∈ xs, ∀ x ∈ xtlDefs ins, x < V) (s0 s1 : SpillState) (H : Holds)
    (hS : V ≤ s0.variables.size) (hc : s0.code = #[]) (hI : Reuse origin V s0.equations H s0.variables)
    (hr : (xs.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    V ≤ s1.variables.size ∧ s0.variables.size ≤ s1.variables.size ∧
      Reuse origin V s1.equations (s1.code.toList.foldl (holdsStepU origin) H) s1.variables := by
  have hloop := SOutcome.forM (allowed := spillErrors)
    (P := Inv origin V H s0.variables.size []) _ xs fun ins hins =>
      SpillStep.soutcome_spillStep (b := b) (fun _ h => ⟨h.1, h.2.1, h.2.2.1, by simp⟩)
        (spillInstruction_inv hroot spilled maxAge ins (hdefs ins hins))
  have h0 : Inv origin V H s0.variables.size [] s0 := by
    refine ⟨hS, Nat.le_refl _, by simp, fun e he hV => ?_⟩
    obtain ⟨a, b⟩ := hI e he hV
    refine ⟨a, by simp, fun _ => ?_⟩
    simpa [Hof, hc] using b
  have := hloop s0 h0
  rw [show (xs.forM (spillStep spilled maxAge b)).run s0 = _ from hr] at this
  obtain ⟨h1, h2, -, h4⟩ := this
  refine ⟨Nat.le_trans h1 h2, h2, fun e he hV => ?_⟩
  obtain ⟨a, -, c⟩ := h4 e he hV
  exact ⟨a, c fun ⟨_, hp, _⟩ => by simp at hp⟩

/-- **Item (c1).** In a spill round from an original function whose instructions define only
original variables, with fresh variables not range roots: every rewritten block is the run of
`spillStep` over its original block from equations whose fresh temporaries hold their
values' keys in the unfiltered holds traversal's start of that block. -/
theorem insertSpills_reuse (origin : Array (List Nat)) {original g : XFunction}
    {spilled : IndexSet} {round n : Nat} (hpred : LivenessSound.PredWF original)
    (hdefs : ∀ (j : Nat) (b : XBlock), original.blocks[j]? = some b →
      ∀ ins ∈ b.instructions, ∀ x ∈ xtlDefs ins, x < original.variables.size)
    (hroot : ∀ x, original.variables.size ≤ x → NonRoot origin x)
    (h : insertSpills original spilled round = .ok (g, n)) :
    ∀ (j : Nat) (b : XBlock), g.blocks[j]? = some b →
      ∃ (b0 : XBlock) (s0 s1 : SpillState), original.blocks[j]? = some b0 ∧ s0.code = #[] ∧
        original.variables.size ≤ s0.variables.size ∧
        (b0.instructions.forM (spillStep spilled (roundAge round) (touchesOutside b0))).run s0 =
          .ok ((), s1) ∧
        b.instructions = s1.code.toList ∧
        Reuse origin original.variables.size s0.equations
          ((shadowHolds origin g).1[j]?.getD {}) s0.variables := by
  obtain ⟨fin, -, -, hall⟩ := insertSpills_runs (original := original) (spilled := spilled)
    (step := holdsStepU origin) (close := fun _ holds => holds)
    (I := Reuse origin original.variables.size) (S := fun s => original.variables.size ≤ s.variables.size)
    (R := fun s s' => s.variables.size ≤ s'.variables.size) round hpred
    (fun _ _ e he => by simp at he) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) (fun _ _ => Nat.le_refl _)
    (fun _ _ _ _ hR hI e he hV => let ⟨a, b⟩ := hI e he hV; ⟨Nat.lt_of_lt_of_le a hR, b⟩)
    (fun index block hblock s0 s1 H hS hc hI hr =>
      block_reuse hroot spilled _ _ block.instructions (hdefs index block hblock) s0 s1 H hS hc hI hr)
    (Nat.le_refl _) h
  intro j b hb
  obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc, hE, hr, hcode, hinc, -⟩ := hall j b hb
  rw [hb] at hb'; cases hb'
  refine ⟨b0, s0, s1, hb0, hc, hS0, hr, hcode, ?_⟩
  rcases hinc with hn | ⟨hI, -⟩
  · rw [hE, hn]; intro e he; simp at he
  · rw [hE]; exact hI

end CompCert4Lean.Allocator.Complete.SpillReuse
