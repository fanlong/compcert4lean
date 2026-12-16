import CompCert4Lean.Allocator.Complete.SpillChains

set_option autoImplicit false

/-!
# Fresh readers of a spill round are live (`SpillChains.LiveReaders`)

A spill round `F = insertSpills O spilled round` rewrites each original instruction `J` into a
window. An original variable `v` live in `O` stays *represented* in `F`: it is live in `F`, or
it is spilled and some equation `(v, u)` holds with `u` live (`Sem`). The window steps
(`step_*`) carry this backwards through each window. Inductive liveness of `O` (`LiveLeast`) then
gives it at every block boundary. Since `O` is dead-code-eliminated, every original `op`/`load`
writes a variable live in `O`. So an unspilled destination is live in `F`, and its window's
instruction that reads reload temporaries is live.
-/

namespace CompCert4Lean.Allocator.Complete.LiveReadersProof

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness ShapeWebsProof
open CompCert4Lean.Common.AST

/-! ## Representation of an original variable -/

/-- `v` is live in `A`, or spilled with an equation temporary live in `A`. -/
def Sem (spilled : IndexSet) (E : List Equation) (A : IndexSet) (v : Nat) : Prop :=
  v ∈ A ∨ (spilled.contains v = true ∧ ∃ e ∈ E, e.value = v ∧ e.temporary ∈ A)

/-- Equation temporaries are existing variables. -/
def ET (s : SpillState) : Prop := ∀ e ∈ s.equations, e.temporary < s.variables.size

section Basic
variable {spilled : IndexSet}

theorem Sem.inl {E : List Equation} {A : IndexSet} {v : Nat} (h : v ∈ A) : Sem spilled E A v :=
  Or.inl h

/-- `Sem` under a change of equations and live set. -/
theorem Sem.imp {E E' : List Equation} {A A' : IndexSet} {v : Nat} (h : Sem spilled E A v)
    (h1 : v ∈ A → Sem spilled E' A' v)
    (h2 : ∀ e ∈ E, e.value = v → e.temporary ∈ A → spilled.contains v = true →
      Sem spilled E' A' v) : Sem spilled E' A' v := by
  rcases h with h | ⟨hs, e, he, hv, ht⟩
  · exact h1 h
  · exact h2 e he hv ht hs

theorem Sem.mono {E E' : List Equation} {A A' : IndexSet} {v : Nat} (h : Sem spilled E A v)
    (hA : ∀ x, x ∈ A → x ∈ A')
    (hE : ∀ e ∈ E, e.value = v → ∃ e' ∈ E', e'.value = e.value ∧ e'.temporary = e.temporary) :
    Sem spilled E' A' v :=
  h.imp (fun h => .inl (hA _ h)) fun e he hv ht hs => by
    obtain ⟨e', he', h1, h2⟩ := hE e he hv
    exact .inr ⟨hs, e', he', h1.trans hv, h2 ▸ hA _ ht⟩

/-- A variable an instruction does not kill stays live before it. -/
theorem keep (f : XFunction) (ins : XInstruction) (A : IndexSet) (x : Nat) (hx : x ∈ A)
    (hk : ¬ LKill ins x) : x ∈ liveBefore f ins A := by
  cases ins with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove, LKill] at hk ⊢ <;> grind
  | move s d | reload s d | spill s d =>
      have hk : x ≠ d := hk
      simp only [liveBefore]
      split <;> (try simp only [mem_insert', mem_erase']) <;> grind
  | op _ args d | load _ _ args d =>
      have hk : x ≠ d := hk
      simp only [liveBefore]
      split <;> (try simp only [mem_addUses, mem_erase']) <;> grind
  | tailcall | ret => simp [LKill] at hk
  | _ =>
      simp only [liveBefore, mem_addUses, mem_setRemove, mem_insert', LKill] at hk ⊢ <;> grind

theorem foldr_keep' (f : XFunction) (A : IndexSet) (x : Nat) (hx : x ∈ A) :
    ∀ c : List XInstruction, (∀ y ∈ c, ¬ LKill y x) → x ∈ c.foldr (liveBefore f) A
  | [], _ => hx
  | y :: c, h => keep f y _ x (foldr_keep' f A x hx c fun z hz => h z (by simp [hz]))
      (h y (by simp))

/-- Membership before an instruction: carried through, or read by a live instruction. -/
theorem liveBefore_cases (f : XFunction) (ins : XInstruction) (S : IndexSet) (x : Nat)
    (h : x ∈ liveBefore f ins S) : (x ∈ S ∧ ¬ LKill ins x) ∨ (LUse ins x ∧ LiveCond f S ins) := by
  cases ins with
  | move s d | reload s d =>
      simp only [liveBefore] at h
      split at h
      · rename_i hc
        simp only [mem_insert', mem_erase'] at h
        rcases h with rfl | ⟨h1, h2⟩
        · exact .inr ⟨by simp [LUse, instructionUses], hc⟩
        · exact .inl ⟨h2, h1⟩
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        refine .inl ⟨h, fun hx => ?_⟩
        have hx : x = d := hx
        subst hx
        have := mem_iff_contains'.2 h
        rw [hc.1] at this; cases this
  | spill s d =>
      simp only [liveBefore, Bool.or_true, ↓reduceIte, mem_insert', mem_erase'] at h
      rcases h with rfl | ⟨h1, h2⟩
      · exact .inr ⟨by simp [LUse, instructionUses], trivial⟩
      · exact .inl ⟨h2, h1⟩
  | op _ args d | load _ _ args d =>
      simp only [liveBefore] at h
      split at h
      · rename_i hc
        simp only [mem_addUses, mem_erase'] at h
        rcases h with ⟨h1, h2⟩ | h
        · exact .inl ⟨h2, h1⟩
        · exact .inr ⟨by simpa [LUse, instructionUses] using h, hc⟩
      · rename_i hc
        refine .inl ⟨h, fun hx => ?_⟩
        have hx : x = d := hx
        subst hx
        exact hc (mem_iff_contains'.2 h)
  | _ =>
      rcases liveBefore_upper f _ S x h with h | h
      · exact .inl h
      · exact .inr ⟨h, trivial⟩

end Basic

/-! ## Reloads -/

section Reload
variable (f : XFunction) (spilled : IndexSet) (V0 : Nat)

/-- A run from `s` to `s'` that appends the reloads `o` of the values `l` into the results
`rs`. -/
structure RS (s s' : SpillState) (o : List XInstruction) (l rs : List Nat) : Prop where
  lt : ∀ a ∈ l, a < V0
  bound : V0 ≤ s.variables.size
  code : s'.code.toList = s.code.toList ++ o
  size : s.variables.size ≤ s'.variables.size
  et : ET s'
  eqs : ∀ e ∈ s'.equations, e ∈ s.equations ∨ s.variables.size ≤ e.temporary
  pass : ∀ (A : IndexSet) (x : Nat), x ∈ A → x < s.variables.size → x ∈ o.foldr (liveBefore f) A
  sem : ∀ (A : IndexSet) (w : Nat), w < s.variables.size → Sem spilled s'.equations A w →
    Sem spilled s.equations (o.foldr (liveBefore f) A) w
  use : ∀ A : IndexSet, (∀ r ∈ rs, r ∈ A) → ∀ a ∈ l, Sem spilled s.equations (o.foldr (liveBefore f) A) a
  res : ∀ r ∈ rs, r < s'.variables.size ∧
    (r ∈ l ∨ (∃ e ∈ s.equations, e.temporary = r) ∨ s.variables.size ≤ r)
  reads : ∀ y ∈ o, ∃ a t, y = .reload a t ∧ a ∈ l ∧ s.variables.size ≤ t

variable {f spilled V0}

theorem RS.nil {s : SpillState} (h : ET s) (hV : V0 ≤ s.variables.size) :
    RS f spilled V0 s s [] [] [] :=
  { lt := by simp, bound := hV, code := by simp, size := Nat.le_refl _, et := h, eqs := fun e he => .inl he,
    pass := fun _ _ hx _ => hx, sem := fun _ _ _ h => h, use := by simp, res := by simp,
    reads := by simp }

theorem RS.trans {s1 s2 s3 : SpillState} {o1 o2 : List XInstruction} {l1 l2 rs1 rs2 : List Nat}
    (h1 : RS f spilled V0 s1 s2 o1 l1 rs1) (h2 : RS f spilled V0 s2 s3 o2 l2 rs2) :
    RS f spilled V0 s1 s3 (o1 ++ o2) (l1 ++ l2) (rs1 ++ rs2) where
  lt := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact h1.lt a ha
    · exact h2.lt a ha
  bound := h1.bound
  code := by rw [h2.code, h1.code, List.append_assoc]
  size := Nat.le_trans h1.size h2.size
  et := h2.et
  eqs := fun e he => by
    rcases h2.eqs e he with he | he
    · exact h1.eqs e he
    · exact .inr (Nat.le_trans h1.size he)
  pass := fun A x hx hlt => by
    rw [List.foldr_append]
    exact h1.pass _ x (h2.pass A x hx (Nat.lt_of_lt_of_le hlt h1.size)) hlt
  sem := fun A w hw h => by
    rw [List.foldr_append]
    exact h1.sem _ w hw (h2.sem A w (Nat.lt_of_lt_of_le hw h1.size) h)
  use := fun A hA a ha => by
    rw [List.foldr_append]
    rcases List.mem_append.1 ha with ha | ha
    · refine h1.use _ (fun r hr => ?_) a ha
      exact h2.pass A r (hA r (by simp [hr])) (h1.res r hr).1
    · exact h1.sem _ a (Nat.lt_of_lt_of_le (h2.lt a ha) h1.bound) (h2.use A (fun r hr => hA r (by simp [hr])) a ha)
  res := fun r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨h, h'⟩ := h1.res r hr
      refine ⟨Nat.lt_of_lt_of_le h h2.size, ?_⟩
      rcases h' with h' | h' | h'
      · exact .inl (by simp [h'])
      · exact .inr (.inl h')
      · exact .inr (.inr h')
    · obtain ⟨h, h'⟩ := h2.res r hr
      refine ⟨h, ?_⟩
      rcases h' with h' | ⟨e, he, rfl⟩ | h'
      · exact .inl (by simp [h'])
      · rcases h1.eqs e he with he | he
        · exact .inr (.inl ⟨e, he, rfl⟩)
        · exact .inr (.inr he)
      · exact .inr (.inr (Nat.le_trans h1.size h'))
  reads := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨a, t, rfl, ha, ht⟩ := h1.reads y hy
      exact ⟨a, t, rfl, by simp [ha], ht⟩
    · obtain ⟨a, t, rfl, ha, ht⟩ := h2.reads y hy
      exact ⟨a, t, rfl, by simp [ha], Nat.le_trans h1.size ht⟩

/-- What reloading `v` does, with the spill status of `v`. -/
def ReloadR' (spilled : IndexSet) (v : Nat) (s : SpillState) (r : Nat) (s' : SpillState) : Prop :=
  (spilled.contains v = false ∧ r = v ∧ s' = s) ∨
  (spilled.contains v = true ∧ s'.code = s.code ∧ s'.equations = s.equations ∧
    s'.variables = s.variables ∧ ∃ e ∈ s.equations, e.value = v ∧ e.temporary = r) ∨
  (spilled.contains v = true ∧ r = s.variables.size ∧
    s'.variables.size = s.variables.size + 1 ∧ s'.code = s.code.push (.reload v r) ∧
    s'.equations = { value := v, temporary := r } :: s.equations)

theorem run_reloadValue' (spilled : IndexSet) (v : Nat) :
    Run (reloadValue spilled v) (ReloadR' spilled v) := by
  unfold reloadValue
  split
  · rename_i hn
    exact (Run.pure _).mono fun s a s' ⟨h1, h2⟩ => by
      subst h2; exact .inl ⟨by simpa using hn, h1, rfl⟩
  · rename_i hn
    have hc : spilled.contains v = true := by simpa using hn
    refine (Run.bind (R' := fun st s1 a s' => s1 = st → ReloadR' spilled v s1 a s') Run.get
      fun st => ?_).mono fun s a s' ⟨st, s1, ⟨h1, h2⟩, h⟩ => by
        subst h1 h2; exact h rfl
    split
    · rename_i e he
      refine (Run.bind (Run.modify _) fun _ => Run.pure _).mono
        fun s a s' ⟨_, s1, h1, h2, h3⟩ hs => ?_
      subst h1 h2 h3 hs
      have hm := List.mem_of_find?_eq_some he
      have hp := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact .inr (.inl ⟨hc, rfl, rfl, rfl, e, hm, hp.1, rfl⟩)
    · refine (Run.bind (run_spillTemporary v) fun t => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_rememberValue v t) fun _ => Run.pure _).mono
        fun s a s' ⟨t, s1, ⟨ht, x, h1⟩, _, s2, h2, _, s3, h3, h4, h5⟩ hs => ?_
      subst h1 h2 h3 h4 h5 hs ht
      exact .inr (.inr ⟨hc, rfl, by simp, rfl, rfl⟩)

theorem rs_reload {s s' : SpillState} {v r : Nat} (hET : ET s) (hV : V0 ≤ s.variables.size)
    (hv : v < V0) (h : (reloadValue spilled v).run s = .ok (r, s')) :
    ∃ o, RS f spilled V0 s s' o [v] [r] := by
  have hlt : ∀ a ∈ [v], a < V0 := by simpa using hv
  rcases run_reloadValue' spilled v s r s' h with ⟨hn, rfl, rfl⟩ |
    ⟨hc, hcode, heq, hvar, e, he, hev, het⟩ | ⟨hc, rfl, hsz, hcode, heq⟩
  · refine ⟨[], hlt, hV, by simp, Nat.le_refl _, hET, fun e he => .inl he, fun _ _ hx _ => hx,
      fun _ _ _ h => h, ?_, ?_, by simp⟩
    · intro A hA a ha
      simp only [List.mem_singleton] at ha; subst ha
      exact .inl (hA _ (by simp))
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by omega, .inl (by simp)⟩
  · refine ⟨[], hlt, hV, by simp [hcode], by simp [hvar],
      fun e' he' => by rw [hvar]; rw [heq] at he'; exact hET e' he',
      fun e' he' => .inl (heq ▸ he'), fun _ _ hx _ => hx,
      fun _ _ _ h => by rw [heq] at h; exact h, ?_, ?_, by simp⟩
    · intro A hA a ha
      simp only [List.mem_singleton] at ha; subst ha
      exact .inr ⟨hc, e, he, hev, het ▸ hA r (by simp)⟩
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by rw [hvar, ← het]; exact hET e he, .inr (.inl ⟨e, he, het⟩)⟩
  · refine ⟨[.reload v s.variables.size], hlt, hV, by simp [hcode], by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · intro e he; rw [heq] at he
      rcases List.mem_cons.1 he with rfl | he
      · simp [hsz]
      · have := hET e he; omega
    · intro e he; rw [heq] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact .inr (Nat.le_refl _)
      · exact .inl he
    · intro A x hx hlt
      exact keep f _ A x hx (fun h => by simp only [LKill] at h; omega)
    · intro A w hw hs
      rw [heq] at hs
      rcases hs with hs | ⟨hsp, e, he, hev, het⟩
      · exact .inl (keep f _ A w hs (fun h => by simp only [LKill] at h; omega))
      · rcases List.mem_cons.1 he with rfl | he
        · simp only at hev het; subst hev
          left
          have hcd : (A.contains s.variables.size || fixedStack f v) = true := by
            simp [mem_iff_contains'.2 het]
          simp only [List.foldr_cons, List.foldr_nil, liveBefore, hcd, ↓reduceIte]
          exact mem_insert'.2 (.inl rfl)
        · have := hET e he
          exact .inr ⟨hsp, e, he, hev, keep f _ A _ het (fun h => by simp only [LKill] at h; omega)⟩
    · intro A hA a ha
      simp only [List.mem_singleton] at ha; subst ha
      left
      have hcd : (A.contains s.variables.size || fixedStack f a) = true := by
        simp [mem_iff_contains'.2 (hA s.variables.size (by simp))]
      simp only [List.foldr_cons, List.foldr_nil, liveBefore, hcd, ↓reduceIte]
      exact mem_insert'.2 (.inl rfl)
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by omega, .inr (.inr (Nat.le_refl _))⟩
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy
      exact ⟨v, _, rfl, by simp, Nat.le_refl _⟩

theorem run_rs_reloads : ∀ l : List Nat,
    Run (l.mapM (reloadValue spilled)) (fun s rs s' => ET s → V0 ≤ s.variables.size →
      (∀ a ∈ l, a < V0) → ∃ o, RS f spilled V0 s s' o l rs)
  | [] => (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ hE hV _ => by
      subst h1 h2; exact ⟨[], RS.nil hE hV⟩
  | a :: l => by
      simp only [List.mapM_cons]
      refine (Run.bind (R := fun s r s' => (reloadValue spilled a).run s = .ok (r, s'))
        (fun s r s' h => h)
        fun r => Run.bind (run_rs_reloads l) fun _ => Run.pure _).mono
        fun s _ s' ⟨r, s1, h1, rs, s2, h2, h3⟩ hE hV hl => ?_
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨o1, r1⟩ := rs_reload hE hV (hl a (by simp)) h1
      obtain ⟨o2, r2⟩ := h2 r1.et (Nat.le_trans hV r1.size) fun x hx => hl x (by simp [hx])
      exact ⟨o1 ++ o2, by simpa using r1.trans r2⟩

theorem rs_reloads {s s' : SpillState} (hET : ET s) (hV : V0 ≤ s.variables.size)
    (l rs : List Nat) (hl : ∀ a ∈ l, a < V0)
    (h : (l.mapM (reloadValue spilled)).run s = .ok (rs, s')) : ∃ o, RS f spilled V0 s s' o l rs :=
  run_rs_reloads l s rs s' h hET hV hl

theorem run_rs_reloadBuiltin : ∀ a : builtin_arg Nat,
    Run (reloadBuiltin spilled a) (fun s a' s' => ET s → V0 ≤ s.variables.size →
      (∀ x ∈ params_of_builtin_arg a, x < V0) →
      ∃ o, RS f spilled V0 s s' o (params_of_builtin_arg a) (params_of_builtin_arg a'))
  | .BA v => by
      simp only [reloadBuiltin]
      refine (Run.bind (R := fun s r s' => (reloadValue spilled v).run s = .ok (r, s'))
        (fun s r s' h => h) fun r => Run.pure _).mono
        fun s _ s' ⟨r, s1, h1, h2⟩ hE hV hl => ?_
      obtain ⟨rfl, rfl⟩ := h2
      exact rs_reload hE hV (hl v (by simp [params_of_builtin_arg])) h1
  | .BA_splitlong hi lo => by
      simp only [reloadBuiltin]
      refine (Run.bind (run_rs_reloadBuiltin hi) fun a1 => Run.bind (run_rs_reloadBuiltin lo)
        fun a2 => Run.pure _).mono fun s _ s' ⟨a1, s1, h1, a2, s2, h2, h3⟩ hE hV hl => ?_
      obtain ⟨rfl, rfl⟩ := h3
      simp only [params_of_builtin_arg, List.mem_append] at hl ⊢
      obtain ⟨o1, r1⟩ := h1 hE hV fun x hx => hl x (.inl hx)
      obtain ⟨o2, r2⟩ := h2 r1.et (Nat.le_trans hV r1.size) fun x hx => hl x (.inr hx)
      exact ⟨_, r1.trans r2⟩
  | .BA_addptr hi lo => by
      simp only [reloadBuiltin]
      refine (Run.bind (run_rs_reloadBuiltin hi) fun a1 => Run.bind (run_rs_reloadBuiltin lo)
        fun a2 => Run.pure _).mono fun s _ s' ⟨a1, s1, h1, a2, s2, h2, h3⟩ hE hV hl => ?_
      obtain ⟨rfl, rfl⟩ := h3
      simp only [params_of_builtin_arg, List.mem_append] at hl ⊢
      obtain ⟨o1, r1⟩ := h1 hE hV fun x hx => hl x (.inl hx)
      obtain ⟨o2, r2⟩ := h2 r1.et (Nat.le_trans hV r1.size) fun x hx => hl x (.inr hx)
      exact ⟨_, r1.trans r2⟩
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      simp only [reloadBuiltin]
      exact (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ hE hV _ => by
        subst h1 h2; exact ⟨[], by simpa [params_of_builtin_arg] using RS.nil (f := f) (spilled := spilled) hE hV⟩

theorem run_rs_reloadBuiltins : ∀ l : List (builtin_arg Nat),
    Run (l.mapM (reloadBuiltin spilled)) (fun s l' s' => ET s → V0 ≤ s.variables.size →
      (∀ x ∈ params_of_builtin_args l, x < V0) →
      ∃ o, RS f spilled V0 s s' o (params_of_builtin_args l) (params_of_builtin_args l'))
  | [] => (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ hE hV _ => by
      subst h1 h2; exact ⟨[], by simpa [params_of_builtin_args] using RS.nil (f := f) (spilled := spilled) hE hV⟩
  | a :: l => by
      simp only [List.mapM_cons]
      refine (Run.bind (run_rs_reloadBuiltin (f := f) (V0 := V0) a) fun a' => Run.bind (run_rs_reloadBuiltins l)
        fun l' => Run.pure _).mono fun s _ s' ⟨a', s1, h1, l', s2, h2, h3⟩ hE hV hl => ?_
      obtain ⟨rfl, rfl⟩ := h3
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hl ⊢
      obtain ⟨o1, r1⟩ := h1 hE hV fun x hx => hl x (.inl hx)
      obtain ⟨o2, r2⟩ := h2 r1.et (Nat.le_trans hV r1.size) fun x hx => hl x (.inr hx)
      exact ⟨_, r1.trans r2⟩

/-- An original value read directly. -/
theorem RS.direct {s : SpillState} {x : Nat} (h : ET s) (hV : V0 ≤ s.variables.size) (hx : x < V0) :
    RS f spilled V0 s s [] [x] [x] :=
  { lt := by simpa using hx, bound := hV, code := by simp, size := Nat.le_refl _, et := h,
    eqs := fun e he => .inl he, pass := fun _ _ hx _ => hx, sem := fun _ _ _ h => h,
    use := fun A hA a ha => by
      simp only [List.mem_singleton] at ha; subst ha; exact .inl (hA _ (by simp)),
    res := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨by omega, .inl (by simp)⟩,
    reads := by simp }

theorem RS.noFresh {s s' : SpillState} {o : List XInstruction} {l rs : List Nat}
    (h : RS f spilled V0 s s' o l rs) : ∀ y ∈ o, ∀ x, V0 ≤ x → ¬ LUse y x := by
  intro y hy x hx hu
  obtain ⟨a, t, rfl, ha, -⟩ := h.reads y hy
  simp only [LUse, instructionUses, List.mem_singleton] at hu
  subst hu; have := h.lt _ ha; omega

end Reload

/-! ## One window -/

/-- The shape `buildXTL` gives two-address operations: the result is the first argument or not
among the others. -/
def TwoOK : XInstruction → Prop
  | .op op (first :: rest) res => twoAddress op = true → first = res ∨ res ∉ rest
  | _ => True

section Step
variable (F : XFunction) (spilled : IndexSet) (V0 : Nat)

/-- What one window guarantees: original variables represented at its end are represented at its
start, and its fresh readers are live when the original instruction is. -/
def WinOK (J : XInstruction) (s s1 : SpillState) (seg : List XInstruction) : Prop :=
  ∀ (X A : IndexSet), (∀ v < V0, v ∈ X → Sem spilled s1.equations A v) →
    (∀ v < V0, v ∈ liveBefore F J X → Sem spilled s.equations (seg.foldr (liveBefore F) A) v) ∧
    (LiveCond F X J → ∀ P y Q, seg = P ++ y :: Q → ∀ x, V0 ≤ x → LUse y x →
      LiveCond F (Q.foldr (liveBefore F) A) y)

/-- The window of `J` from `s` to `s1`. -/
def StepR (J : XInstruction) (s : SpillState) (_ : Unit) (s1 : SpillState) : Prop :=
  ET s → V0 ≤ s.variables.size → (∀ x ∈ instrVars J, x < V0) → TwoOK J →
    ET s1 ∧ s.variables.size ≤ s1.variables.size ∧
    ∃ seg, s1.code.toList = s.code.toList ++ seg ∧ WinOK F spilled V0 J s s1 seg

variable {F spilled V0}

theorem winOK_trim {J : XInstruction} {s s1 : SpillState} {seg : List XInstruction} (maxAge : Nat)
    (h : WinOK F spilled V0 J { s with equations := trimEquations 3 maxAge s.equations } s1 seg) :
    WinOK F spilled V0 J s s1 seg := fun X A hX =>
  ⟨fun v hv hl => ((h X A hX).1 v hv hl).mono (fun _ h => h) fun e he _ => by
      obtain ⟨o, ho, h1, h2⟩ := trimEquations_mem 3 maxAge s.equations e he
      exact ⟨o, ho, h1.symm, h2.symm⟩,
    (h X A hX).2⟩

/-- A live original instruction stays live when its destination is represented without an
equation of its own. -/
theorem liveCond_of_sem {J : XInstruction} {X A : IndexSet} {E : List Equation}
    (hJ : ∀ x ∈ instrVars J, x < V0)
    (hX : ∀ v < V0, v ∈ X → Sem spilled E A v) (hE : ∀ e ∈ E, ¬ LKill J e.value)
    (hc : LiveCond F X J) : LiveCond F A J := by
  have hd : ∀ d, LKill J d → d ∈ instrVars J → d ∈ X → d ∈ A := fun d hk hd hdX => by
    rcases hX d (hJ d hd) hdX with h | ⟨-, e, he, hev, -⟩
    · exact h
    · exact absurd (hev ▸ hk) (hE e he)
  cases J with
  | move s d | reload s d =>
      simp only [LiveCond, Bool.or_eq_true] at hc ⊢
      rcases hc with hc | hc
      · exact .inl (mem_iff_contains'.2 (hd d rfl (by simp [instrVars]) (mem_iff_contains'.1 hc)))
      · exact .inr hc
  | op _ _ d | load _ _ _ d =>
      simp only [LiveCond] at hc ⊢
      exact mem_iff_contains'.2 (hd d rfl (by simp [instrVars]) (mem_iff_contains'.1 hc))
  | _ => simp [LiveCond]

/-- A window that emits `J` itself. -/
theorem win_self {J : XInstruction} {s s1 : SpillState} (hJ : ∀ x ∈ instrVars J, x < V0)
    (hE : ∀ e ∈ s1.equations, ¬ LKill J e.temporary ∧ ¬ LKill J e.value ∧
      ∃ e' ∈ s.equations, e'.value = e.value ∧ e'.temporary = e.temporary) :
    WinOK F spilled V0 J s s1 [J] := by
  intro X A hX
  refine ⟨fun v hv hl => ?_, fun _ P y Q hc x hx hu => ?_⟩
  · simp only [List.foldr_cons, List.foldr_nil]
    rcases liveBefore_cases F J X v hl with ⟨hvX, hk⟩ | ⟨hu, hc⟩
    · exact (hX v hv hvX).imp (fun h => .inl (keep F J A v h hk)) fun e he hev het hs => by
        obtain ⟨k1, -, e', he', h1, h2⟩ := hE e he
        exact .inr ⟨hs, e', he', h1.trans hev, h2 ▸ keep F J A _ het k1⟩
    · exact .inl (live_exact F A J (liveCond_of_sem hJ hX (fun e he => (hE e he).2.1) hc) v (.inr hu))
  · have hy : y = J := by
      rcases P with _ | ⟨p, P⟩
      · simp only [List.nil_append, List.cons.injEq] at hc; exact hc.1.symm
      · simp at hc
    subst hy
    exact absurd (hJ x (LocalCompetitors.lUse_vars hu)) (by omega)

theorem mem_killEquation {v : Nat} {E : List Equation} {e : Equation} :
    e ∈ killEquation v E ↔ e ∈ E ∧ e.value ≠ v ∧ e.temporary ≠ v := by
  simp [killEquation, List.mem_filter, bne_iff_ne]

theorem run_killAll : ∀ ds : List Nat, Run (ds.forM killValue) (fun s _ s' =>
    s'.code = s.code ∧ s'.variables = s.variables ∧
      ∀ e ∈ s'.equations, e ∈ s.equations ∧ e.value ∉ ds ∧ e.temporary ∉ ds)
  | [] => (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by subst h; exact ⟨rfl, rfl, fun e he => ⟨he, by simp, by simp⟩⟩
  | d :: ds => by
      unfold List.forM
      refine (Run.bind (run_killValue d) fun _ => run_killAll ds).mono
        fun s _ s' ⟨_, s1, h1, h2, h3, h4⟩ => ?_
      subst h1
      refine ⟨h2, h3, fun e he => ?_⟩
      obtain ⟨he, h5, h6⟩ := h4 e he
      obtain ⟨he, h7, h8⟩ := mem_killEquation.1 he
      exact ⟨he, by simp [h5, h7], by simp [h6, h8]⟩

/-- A window of reloads and one instruction that reads their results and kills nothing. -/
theorem win_consume {J y : XInstruction} {s s' s1 : SpillState} {o : List XInstruction}
    {l rs : List Nat} (ho : RS F spilled V0 s s' o l rs) (hs1 : s1.equations = s'.equations)
    (hJ : ∀ X v, v ∈ liveBefore F J X → v ∈ X ∨ v ∈ l)
    (hy : ∀ A x, x ∈ A → x ∈ liveBefore F y A) (hyr : ∀ A, ∀ r ∈ rs, r ∈ liveBefore F y A)
    (hyc : ∀ A', LiveCond F A' y) : WinOK F spilled V0 J s s1 (o ++ [y]) := by
  intro X A hX
  refine ⟨fun v hv hl => ?_, fun _ P z Q hc x hx hu => ?_⟩
  · rw [List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rcases hJ X v hl with hvX | hvl
    · refine ho.sem _ v (Nat.lt_of_lt_of_le hv ho.bound) ?_
      rw [← hs1]
      exact (hX v hv hvX).mono (hy A) fun e he _ => ⟨e, he, rfl, rfl⟩
    · exact ho.use _ (hyr A) v hvl
  · have hz : z ∈ o ++ [y] := by rw [hc]; simp
    rcases List.mem_append.1 hz with hz | hz
    · exact absurd hu (ho.noFresh z hz x hx)
    · simp only [List.mem_singleton] at hz; subst hz; exact hyc _

theorem run_rs_target (tgt : Sum Nat ident) :
    Run (match tgt with
      | .inl value => Sum.inl <$> reloadValue spilled value
      | .inr symbol => pure (Sum.inr symbol) : SpillM (Sum Nat ident))
      (fun s t' s' => ET s → V0 ≤ s.variables.size → (∀ x ∈ targetUses tgt, x < V0) →
        ∃ o, RS F spilled V0 s s' o (targetUses tgt) (targetUses t')) := by
  cases tgt with
  | inl v =>
      refine (Run.bind (R := fun s r s' => (reloadValue spilled v).run s = .ok (r, s'))
        (fun s r s' h => h) fun r => Run.pure _).mono fun s _ s' ⟨r, s1, h1, h2, h3⟩ hE hV hl => ?_
      subst h2 h3
      exact rs_reload hE hV (hl v (by simp [targetUses])) h1
  | inr g =>
      exact (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ hE hV _ => by
        subst h1 h2; exact ⟨[], by simpa [targetUses] using RS.nil (f := F) (spilled := spilled) hE hV⟩

/-- A window around which the equations are cleared: reloads, then one instruction. -/
theorem win_cleared {J y : XInstruction} {s sc s' s1 : SpillState} {o : List XInstruction}
    {l rs : List Nat} (ho : RS F spilled V0 sc s' o l rs) (hs1 : s1.equations = [])
    (hsc : sc.equations = [])
    (hJ : ∀ X v, v < V0 → v ∈ liveBefore F J X →
      (v ∈ X ∧ ∀ A, v ∈ A → v ∈ liveBefore F y A) ∨ (∀ A, v ∈ liveBefore F y A) ∨ v ∈ l)
    (hyr : ∀ A, ∀ r ∈ rs, r ∈ liveBefore F y A) (hyc : ∀ A', LiveCond F A' y) :
    WinOK F spilled V0 J s s1 (o ++ [y]) := by
  intro X A hX
  have hsem : ∀ v, Sem spilled sc.equations (o.foldr (liveBefore F) (liveBefore F y A)) v →
      Sem spilled s.equations (o.foldr (liveBefore F) (liveBefore F y A)) v := fun v h =>
    h.mono (fun _ h => h) fun e he => by rw [hsc] at he; cases he
  refine ⟨fun v hv hl => ?_, fun _ P z Q hc x hx hu => ?_⟩
  · rw [List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    refine hsem v ?_
    rcases hJ X v hv hl with ⟨hvX, hk⟩ | hk | hvl
    · rcases hX v hv hvX with h | ⟨-, e, he, -⟩
      · exact .inl (ho.pass _ v (hk A h) (Nat.lt_of_lt_of_le hv ho.bound))
      · rw [hs1] at he; cases he
    · exact .inl (ho.pass _ v (hk A) (Nat.lt_of_lt_of_le hv ho.bound))
    · exact ho.use _ (hyr A) v hvl
  · have hz : z ∈ o ++ [y] := by rw [hc]; simp
    rcases List.mem_append.1 hz with hz | hz
    · exact absurd hu (ho.noFresh z hz x hx)
    · simp only [List.mem_singleton] at hz; subst hz; exact hyc _

theorem call_shape {sg : signature} {tgt : Sum Nat ident} {args res : List Nat}
    {m : SpillM (Sum Nat ident)}
    (hm : Run m (fun s t' s' => ET s → V0 ≤ s.variables.size → (∀ x ∈ targetUses tgt, x < V0) →
        ∃ o, RS F spilled V0 s s' o (targetUses tgt) (targetUses t'))) :
    Run (do
        modify fun state => { state with equations := [] }
        let target ← m
        emitSpill (.call sg target args res)
        modify fun state => { state with equations := [] } : SpillM Unit)
      (StepR F spilled V0 (.call sg tgt args res)) := by
  refine (Run.bind (Run.modify _) fun _ => Run.bind hm
    fun t' => Run.bind (run_emitSpill _) fun _ => Run.modify _).mono ?_
  rintro s _ s1 ⟨_, sc, hc, t', sr, hr, _, s2, h2, h3⟩ hE hV hJ _
  subst hc h2 h3
  obtain ⟨o, ho⟩ := hr (by simp [ET]) hV (fun x hx => hJ x (by simp [instrVars, hx]))
  refine ⟨by simp [ET], ho.size, o ++ [.call sg t' args res], by simp [ho.code],
    win_cleared ho rfl rfl ?_ ?_ ?_⟩
  · intro X v _ hv
    simp only [liveBefore, mem_addUses, mem_setRemove, List.mem_append] at hv
    rcases hv with ⟨hvX, hvr⟩ | hv | hv
    · exact .inl ⟨hvX, fun A h => by
        simp only [liveBefore, mem_addUses, mem_setRemove]; exact .inl ⟨h, hvr⟩⟩
    · exact .inr (.inl fun A => by
        simp only [liveBefore, mem_addUses, List.mem_append]; exact .inr (.inl hv))
    · exact .inr (.inr hv)
  · intro A r hr; simp only [liveBefore, mem_addUses, List.mem_append]; exact .inr (.inr hr)
  · intro A'; trivial

theorem tailcall_shape {sg : signature} {tgt : Sum Nat ident} {args : List Nat}
    {m : SpillM (Sum Nat ident)}
    (hm : Run m (fun s t' s' => ET s → V0 ≤ s.variables.size → (∀ x ∈ targetUses tgt, x < V0) →
        ∃ o, RS F spilled V0 s s' o (targetUses tgt) (targetUses t'))) :
    Run (do
        modify fun state => { state with equations := [] }
        let target ← m
        emitSpill (.tailcall sg target args)
        modify fun state => { state with equations := [] } : SpillM Unit)
      (StepR F spilled V0 (.tailcall sg tgt args)) := by
  refine (Run.bind (Run.modify _) fun _ => Run.bind hm
    fun t' => Run.bind (run_emitSpill _) fun _ => Run.modify _).mono ?_
  rintro s _ s1 ⟨_, sc, hc, t', sr, hr, _, s2, h2, h3⟩ hE hV hJ _
  subst hc h2 h3
  obtain ⟨o, ho⟩ := hr (by simp [ET]) hV (fun x hx => hJ x (by simp [instrVars, hx]))
  refine ⟨by simp [ET], ho.size, o ++ [.tailcall sg t' args], by simp [ho.code],
    win_cleared ho rfl rfl ?_ ?_ ?_⟩
  · intro X v _ hv
    simp only [liveBefore, mem_setOfList, List.mem_append] at hv
    rcases hv with hv | hv
    · exact .inr (.inl fun A => by
        simp only [liveBefore, mem_setOfList, List.mem_append]; exact .inl hv)
    · exact .inr (.inr hv)
  · intro A r hr; simp only [liveBefore, mem_setOfList, List.mem_append]; exact .inr hr
  · intro A'; trivial

theorem run_saveValue' (spilled : IndexSet) (v : Nat) :
    Run (saveValue spilled v) (fun s r s' => s'.code = s.code ∧
      ((spilled.contains v = false ∧ r = (v, []) ∧ s'.variables = s.variables ∧
          s'.equations = killEquation v s.equations) ∨
        (spilled.contains v = true ∧ r = (s.variables.size, [.spill s.variables.size v]) ∧
          s'.variables.size = s.variables.size + 1 ∧
          s'.equations = { value := v, temporary := s.variables.size } :: killEquation v s.equations))) := by
  unfold saveValue
  refine (Run.bind (R' := fun _ s1 r s' => s'.code = s1.code ∧
      ((spilled.contains v = false ∧ r = (v, []) ∧ s'.variables = s1.variables ∧
          s'.equations = s1.equations) ∨
        (spilled.contains v = true ∧ r = (s1.variables.size, [.spill s1.variables.size v]) ∧
          s'.variables.size = s1.variables.size + 1 ∧
          s'.equations = { value := v, temporary := s1.variables.size } :: s1.equations)))
    (run_killValue v) fun _ => ?_).mono fun s r s' ⟨_, s1, h1, h⟩ => by
    subst h1; exact h
  split
  · rename_i hn
    exact (Run.pure _).mono fun s r s' ⟨h1, h2⟩ => by
      subst h1 h2; exact ⟨rfl, .inl ⟨by simpa using hn, rfl, rfl, rfl⟩⟩
  · rename_i hn
    refine (Run.bind (run_spillTemporary v) fun t => Run.bind (run_rememberValue v t) fun _ =>
      Run.pure _).mono fun s r s' ⟨t, s1, ⟨ht, x, h1⟩, _, s2, h2, h3, h4⟩ => ?_
    subst h1 h2 h3 h4 ht
    exact ⟨rfl, .inr ⟨by simpa using hn, rfl, by simp, rfl⟩⟩

/-- An instruction shape like `op`/`load`: reads `rs`, writes `d`, live when `d` is. -/
structure DefLike (F : XFunction) (mk : List Nat → Nat → XInstruction) : Prop where
  live : ∀ rs d A, liveBefore F (mk rs d) A = if A.contains d then addUses rs (A.erase d) else A
  kill : ∀ rs d x, LKill (mk rs d) x ↔ x = d
  cond : ∀ rs d A, LiveCond F A (mk rs d) ↔ A.contains d = true
  use : ∀ rs d x, LUse (mk rs d) x ↔ x ∈ rs
  vars : ∀ rs d x, x ∈ instrVars (mk rs d) ↔ x = d ∨ x ∈ rs

theorem defLike_op (o : X86.Op.operation) : DefLike F (fun rs d => .op o rs d) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ => by simp [instrVars]⟩

theorem defLike_load (c : memory_chunk) (a : X86.Op.addressing) :
    DefLike F (fun rs d => .load c a rs d) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ => by simp [instrVars]⟩

theorem DefLike.cases {mk : List Nat → Nat → XInstruction} (h : DefLike F mk) {rs : List Nat}
    {d : Nat} {X : IndexSet} {v : Nat} (hv : v ∈ liveBefore F (mk rs d) X) :
    (v ∈ X ∧ v ≠ d) ∨ (v ∈ rs ∧ d ∈ X) := by
  rw [h.live] at hv
  split at hv
  · rename_i hc
    rcases (mem_addUses _ _ _).1 hv with hv | hv
    · exact .inl ⟨(mem_erase'.1 hv).2, (mem_erase'.1 hv).1⟩
    · exact .inr ⟨hv, mem_iff_contains'.1 hc⟩
  · rename_i hc
    exact .inl ⟨hv, fun h => hc (h ▸ mem_iff_contains'.2 hv)⟩

theorem DefLike.keep {mk : List Nat → Nat → XInstruction} (h : DefLike F mk) {rs : List Nat}
    {d : Nat} {A : IndexSet} {v : Nat} (hv : v ∈ A) (hd : v ≠ d) : v ∈ liveBefore F (mk rs d) A :=
  LiveReadersProof.keep F _ A v hv fun hk => hd ((h.kill rs d v).1 hk)

theorem DefLike.reads {mk : List Nat → Nat → XInstruction} (h : DefLike F mk) {rs : List Nat}
    {d : Nat} {A : IndexSet} (hd : d ∈ A) : ∀ r ∈ rs, r ∈ liveBefore F (mk rs d) A := by
  intro r hr
  rw [h.live]
  simp only [mem_iff_contains'.2 hd, ↓reduceIte]
  exact (mem_addUses _ _ _).2 (.inr hr)

theorem cut_last {o P Q : List XInstruction} {y z : XInstruction} (h : o ++ [y] = P ++ z :: Q) :
    (z = y ∧ Q = []) ∨ z ∈ o := by
  rcases List.eq_nil_or_concat Q with rfl | ⟨Q', q, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact .inl ⟨this.2.symm, rfl⟩
  · have h' : o ++ [y] = (P ++ z :: Q') ++ [q] := by rw [h]; simp
    have := (List.append_inj' h' rfl).1
    exact .inr (by rw [this]; simp)

/-- A window that reloads the arguments and writes an unspilled destination. -/
theorem win_defU {mk : List Nat → Nat → XInstruction} (h : DefLike F mk) {s sr s1 : SpillState}
    {o : List XInstruction} {args rs : List Nat} {d : Nat} (ho : RS F spilled V0 s sr o args rs)
    (hs1 : s1.equations = killEquation d sr.equations) (hd : d < V0) :
    WinOK F spilled V0 (mk args d) s s1 (o ++ [mk rs d]) := by
  intro X A hX
  have hdA : d ∈ X → d < V0 → d ∈ A := fun hdX hd => by
    rcases hX d hd hdX with h | ⟨-, e, he, hev, -⟩
    · exact h
    · rw [hs1] at he; exact absurd hev (mem_killEquation.1 he).2.1
  refine ⟨fun v hv hl => ?_, fun hc P z Q hcut x hx hu => ?_⟩
  · rw [List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rcases h.cases hl with ⟨hvX, hvd⟩ | ⟨hva, hdX⟩
    · refine ho.sem _ v (Nat.lt_of_lt_of_le hv ho.bound) ?_
      refine (hX v hv hvX).imp (fun h' => .inl (h.keep h' hvd)) fun e he hev het hs => ?_
      rw [hs1] at he
      obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
      exact .inr ⟨hs, e, he, hev, h.keep het h6⟩
    · exact ho.use _ (h.reads (hdA hdX hd)) v hva
  · rcases cut_last hcut with ⟨rfl, rfl⟩ | hz
    · simp only [List.foldr_nil]
      exact (h.cond rs d A).2 (mem_iff_contains'.2 (hdA (mem_iff_contains'.1 ((h.cond args d X).1 hc)) hd))
    · exact absurd hu (ho.noFresh z hz x hx)

theorem cut_last2 {o P Q : List XInstruction} {y w z : XInstruction}
    (h : o ++ [y, w] = P ++ z :: Q) : (z = w ∧ Q = []) ∨ (z = y ∧ Q = [w]) ∨ z ∈ o := by
  rcases List.eq_nil_or_concat Q with rfl | ⟨Q', q, rfl⟩
  · have h' : (o ++ [y]) ++ [w] = P ++ [z] := by rw [← h]; simp
    have := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at this
    exact .inl ⟨this.2.symm, rfl⟩
  · have h' : (o ++ [y]) ++ [w] = (P ++ z :: Q') ++ [q] := by
      simp only [List.concat_eq_append] at h
      simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    rcases cut_last h1 with ⟨rfl, rfl⟩ | hz
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr hz)

/-- A window that reloads the arguments and writes a spilled destination through a fresh
temporary. -/
theorem win_defS {mk : List Nat → Nat → XInstruction} (h : DefLike F mk) {s sr s1 : SpillState}
    {o : List XInstruction} {args rs : List Nat} {d : Nat} (ho : RS F spilled V0 s sr o args rs)
    (hs1 : s1.equations = { value := d, temporary := sr.variables.size } :: killEquation d sr.equations) :
    WinOK F spilled V0 (mk args d) s s1 (o ++ [mk rs sr.variables.size, .spill sr.variables.size d]) := by
  intro X A hX
  have hsp : liveBefore F (.spill sr.variables.size d) A = (A.erase d).insert sr.variables.size := by
    simp [liveBefore]
  have htB : sr.variables.size ∈ liveBefore F (.spill sr.variables.size d) A := by
    rw [hsp]; exact mem_insert'.2 (.inl rfl)
  refine ⟨fun v hv hl => ?_, fun hc P z Q hcut x hx hu => ?_⟩
  · rw [List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hvs : v < sr.variables.size := Nat.lt_of_lt_of_le hv (Nat.le_trans ho.bound ho.size)
    rcases h.cases hl with ⟨hvX, hvd⟩ | ⟨hva, -⟩
    · refine ho.sem _ v (Nat.lt_of_lt_of_le hv ho.bound) ?_
      refine (hX v hv hvX).imp (fun h' => .inl (h.keep (LiveReadersProof.keep F _ A v h' hvd)
        (Nat.ne_of_lt hvs))) fun e he hev het hs => ?_
      rw [hs1] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hev.symm hvd
      · obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
        exact .inr ⟨hs, e, he, hev, h.keep (LiveReadersProof.keep F _ A _ het h6)
          (Nat.ne_of_lt (ho.et e he))⟩
    · exact ho.use _ (h.reads htB) v hva
  · rcases cut_last2 hcut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz
    · trivial
    · simp only [List.foldr_cons, List.foldr_nil]
      exact (h.cond rs _ _).2 (mem_iff_contains'.2 htB)
    · exact absurd hu (ho.noFresh z hz x hx)

theorem def_shape {mk : List Nat → Nat → XInstruction} (h : DefLike F mk) (args : List Nat)
    (d : Nat) :
    Run (do
        let rs ← args.mapM (reloadValue spilled)
        let (d', after) ← saveValue spilled d
        emitSpill (mk rs d')
        after.forM emitSpill : SpillM Unit) (StepR F spilled V0 (mk args d)) := by
  refine (Run.bind (R := fun s r s' => (args.mapM (reloadValue spilled)).run s = .ok (r, s'))
    (fun _ _ _ h => h) fun rs => Run.bind (run_saveValue' spilled d)
      (R' := fun p s _ s'' => s'' = { s with code := s.code.push (mk rs p.1) ++ p.2.toArray })
      fun p => ?_).mono ?_
  · obtain ⟨d', after⟩ := p
    exact (Run.bind (run_emitSpill _) fun _ => run_forM_emit after).mono
      fun s _ s'' ⟨_, s1, h1, h2⟩ => by subst h1 h2; rfl
  rintro s _ s1 ⟨rs, sr, hr, p, sv, ⟨hcode, hcase⟩, h3⟩ hE hV hJ _
  subst h3
  have hd : d < V0 := hJ d ((h.vars args d d).2 (.inl rfl))
  obtain ⟨o, ho⟩ := rs_reloads (f := F) hE hV args rs
    (fun x hx => hJ x ((h.vars args d x).2 (.inr hx))) hr
  rcases hcase with ⟨-, rfl, hvar, heq⟩ | ⟨-, rfl, hvar, heq⟩
  · refine ⟨fun e he => ?_, by simp [hvar]; exact ho.size, o ++ [mk rs d], ?_, win_defU h ho heq hd⟩
    · simp only [heq] at he; rw [hvar]; exact ho.et e (mem_killEquation.1 he).1
    · simp [hcode, ho.code]
  · refine ⟨fun e he => ?_, by have := ho.size; simp [hvar]; omega, o ++ [mk rs sr.variables.size,
      .spill sr.variables.size d], ?_, win_defS h ho heq⟩
    · simp only [heq] at he; simp only [hvar]
      rcases List.mem_cons.1 he with rfl | he
      · simp
      · have := ho.et e (mem_killEquation.1 he).1; omega
    · simp [hcode, ho.code]

theorem op_ff {o : X86.Op.operation} {first d : Nat} {rest : List Nat} :
    Run (do
        let rest ← rest.mapM (reloadValue spilled)
        emitSpill (.op o (first :: rest) d)
        killValue d : SpillM Unit) (StepR F spilled V0 (.op o (first :: rest) d)) := by
  refine (Run.bind (R := fun s r s' => (rest.mapM (reloadValue spilled)).run s = .ok (r, s'))
    (fun _ _ _ h => h) fun rs => Run.bind (run_emitSpill _) fun _ => run_killValue d).mono ?_
  rintro s _ s1 ⟨rs, sr, hr, _, s2, h2, h3⟩ hE hV hJ _
  subst h2 h3
  obtain ⟨oo, ho⟩ := rs_reloads (f := F) hE hV rest rs
    (fun x hx => hJ x (by simp [instrVars, hx])) hr
  have ho' := (RS.direct (f := F) (spilled := spilled) hE hV (hJ first (by simp [instrVars]))).trans ho
  simp only [List.nil_append, List.singleton_append] at ho'
  refine ⟨fun e he => ho.et e (mem_killEquation.1 he).1, ho.size, oo ++ [.op o (first :: rs) d],
    by simp [ho.code], win_defU (defLike_op (F := F) o) ho' rfl (hJ d (by simp [instrVars]))⟩

theorem op_tf {o : X86.Op.operation} {first d : Nat} {rest : List Nat} :
    Run (do
        let t ← spillTemporary d
        let rest ← rest.mapM (reloadValue spilled)
        emitSpill (.move first t)
        emitSpill (.op o (t :: rest) t)
        emitSpill (.spill t d)
        killValue d
        rememberValue d t : SpillM Unit) (StepR F spilled V0 (.op o (first :: rest) d)) := by
  refine (Run.bind (run_spillTemporary d) fun t =>
    Run.bind (R := fun s r s' => (rest.mapM (reloadValue spilled)).run s = .ok (r, s'))
    (fun _ _ _ h => h) fun rs => Run.bind (run_emitSpill _) fun _ => Run.bind (run_emitSpill _)
      fun _ => Run.bind (run_emitSpill _) fun _ => Run.bind (run_killValue d) fun _ =>
        run_rememberValue d t).mono ?_
  rintro s _ s1 ⟨t, st, ⟨rfl, x, rfl⟩, rs, sr, hr, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, h6⟩
    hE hV hJ _
  subst h2 h3 h4 h5 h6
  have hEt : ET { s with variables := s.variables.push x } := fun e he => by
    have := hE e he; simp; omega
  obtain ⟨oo, ho⟩ := rs_reloads (f := F) hEt (by simp; omega) rest rs
    (fun x hx => hJ x (by simp [instrVars, hx])) hr
  have hfirst : first < V0 := hJ first (by simp [instrVars])
  have hdV : d < V0 := hJ d (by simp [instrVars])
  have hsz := ho.size
  simp only [Array.size_push] at hsz
  refine ⟨fun e he => ?_, by simp; omega,
    oo ++ [.move first s.variables.size, .op o (s.variables.size :: rs) s.variables.size,
      .spill s.variables.size d], by simp [ho.code], ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · simp; omega
    · exact ho.et e (mem_killEquation.1 he).1
  intro X A hX
  -- the live sets inside the window
  let t := s.variables.size
  let Bsp := liveBefore F (.spill t d) A
  let Bop := liveBefore F (.op o (t :: rs) t) Bsp
  let Bmv := liveBefore F (.move first t) Bop
  have htsp : t ∈ Bsp := by simp [Bsp, liveBefore, mem_insert']
  have hop : ∀ x, x ∈ Bop ↔ (x ∈ Bsp ∧ x ≠ t) ∨ x ∈ t :: rs := fun x => by
    simp only [Bop, liveBefore, mem_iff_contains'.2 htsp, ↓reduceIte, mem_addUses, mem_erase']
    grind
  have htop : t ∈ Bop := (hop t).2 (.inr (by simp))
  have hmv : ∀ x, x ∈ Bmv ↔ (x ∈ Bop ∧ x ≠ t) ∨ x = first := fun x => by
    have hc : (Bop.contains t || fixedStack F first) = true := by simp [mem_iff_contains'.2 htop]
    simp only [Bmv, liveBefore, hc, ↓reduceIte, mem_insert', mem_erase']
    grind
  -- temporaries of the reloads and equations differ from `t`
  have hrs : ∀ r ∈ rs, r ≠ t := fun r hr => by
    obtain ⟨-, h⟩ := ho.res r hr
    rcases h with h | ⟨e, he, rfl⟩ | h
    · have := hJ r (by simp [instrVars, h]); omega
    · have := hE e he; omega
    · simp at h; omega
  have heqs : ∀ e ∈ sr.equations, e.temporary ≠ t := fun e he => by
    rcases ho.eqs e he with he | he
    · have := hE e he; omega
    · simp at he; omega
  dsimp only at hX
  refine ⟨fun v hv hl => ?_, fun _ P z Q hcut x hx hu => ?_⟩
  · have hvt : v ≠ t := by have := Nat.lt_of_lt_of_le hv hV; omega
    show Sem spilled s.equations ((oo ++ _).foldr (liveBefore F) A) v
    rw [List.foldr_append]
    change Sem spilled s.equations (oo.foldr (liveBefore F) Bmv) v
    rcases (defLike_op (F := F) o).cases hl with ⟨hvX, hvd⟩ | ⟨hva, -⟩
    · refine ho.sem Bmv v (by simp; omega) ?_
      have hk : ∀ u, u ∈ A → u ≠ d → u ≠ t → u ∈ Bmv := fun u hu h1 h2 =>
        (hmv u).2 (.inl ⟨(hop u).2 (.inl ⟨keep F _ A u hu h1, h2⟩), h2⟩)
      refine (hX v hv hvX).imp (fun h => .inl (hk v h hvd hvt)) fun e he hev het hs => ?_
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hev.symm hvd
      · obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
        exact .inr ⟨hs, e, he, hev, hk _ het h6 (heqs e he)⟩
    · rcases List.mem_cons.1 hva with rfl | hva
      · exact .inl (ho.pass Bmv v ((hmv v).2 (.inr rfl)) (by simp; omega))
      · exact ho.use Bmv (fun r hr => (hmv r).2 (.inl ⟨(hop r).2 (.inr (by simp [hr])), hrs r hr⟩))
          v hva
  · have hcut' : (oo ++ [.move first t]) ++ [.op o (t :: rs) t, .spill t d] = P ++ z :: Q := by
      rw [← hcut]; simp [t]
    rcases cut_last2 hcut' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz
    · trivial
    · simp only [List.foldr_cons, List.foldr_nil]
      show (Bsp.contains t) = true
      exact mem_iff_contains'.2 htsp
    · rcases List.mem_append.1 hz with hz | hz
      · exact absurd hu (ho.noFresh z hz x hx)
      · simp only [List.mem_singleton] at hz; subst hz
        simp only [LUse, instructionUses, List.mem_singleton] at hu; omega

theorem op_ft {o : X86.Op.operation} {first d : Nat} {rest : List Nat}
    (htwo : twoAddress o = true) (hfs : spilled.contains first = true) (hds : spilled.contains d = false) :
    Run (do
        killValue d
        rememberValue first d
        emitSpill (.move first d)
        let rest ← rest.mapM (reloadValue spilled)
        emitSpill (.op o (d :: rest) d)
        killValue d : SpillM Unit) (StepR F spilled V0 (.op o (first :: rest) d)) := by
  refine (Run.bind (run_killValue d) fun _ => Run.bind (run_rememberValue first d) fun _ =>
    Run.bind (run_emitSpill _) fun _ =>
    Run.bind (R := fun s r s' => (rest.mapM (reloadValue spilled)).run s = .ok (r, s'))
    (fun _ _ _ h => h) fun rs => Run.bind (run_emitSpill _) fun _ => run_killValue d).mono ?_
  rintro s _ s1 ⟨_, s2, h2, _, s3, h3, _, s4, h4, rs, sr, hr, _, s5, h5, h6⟩ hE hV hJ hT
  subst h2 h3 h4 h5 h6
  have hfirst : first < V0 := hJ first (by simp [instrVars])
  have hdV : d < V0 := hJ d (by simp [instrVars])
  have hfd : first ≠ d := fun h => by rw [h, hds] at hfs; cases hfs
  have hdr : d ∉ rest := (hT htwo).resolve_left hfd
  have hEm : ET { s with
      equations := { value := first, temporary := d } :: killEquation d s.equations
      code := s.code.push (.move first d) } := fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · simp; omega
    · exact hE e (mem_killEquation.1 he).1
  obtain ⟨oo, ho⟩ := rs_reloads (f := F) hEm hV rest rs
    (fun x hx => hJ x (by simp [instrVars, hx])) hr
  refine ⟨fun e he => ho.et e (mem_killEquation.1 he).1, ho.size,
    [.move first d] ++ oo ++ [.op o (d :: rs) d], by simp [ho.code], ?_⟩
  intro X A hX
  dsimp only at hX
  let Bop := liveBefore F (.op o (d :: rs) d) A
  let Bo := oo.foldr (liveBefore F) Bop
  have hmv : ∀ v, v ≠ d →
      Sem spilled ({ value := first, temporary := d } :: killEquation d s.equations) Bo v →
      Sem spilled s.equations (liveBefore F (.move first d) Bo) v := fun v hvd h => by
    refine h.imp (fun h => .inl (keep F _ Bo v h hvd)) fun e he hev het hs => ?_
    rcases List.mem_cons.1 he with rfl | he
    · simp only at hev het; subst hev
      left
      have hc : (Bo.contains d || fixedStack F first) = true := by
        simp [mem_iff_contains'.2 het]
      simp only [liveBefore, hc, ↓reduceIte]
      exact mem_insert'.2 (.inl rfl)
    · obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
      exact .inr ⟨hs, e, he, hev, keep F _ Bo _ het h6⟩
  have hdA : d ∈ X → d ∈ A := fun hdX => by
    rcases hX d hdV hdX with h | ⟨-, e, he, hev, -⟩
    · exact h
    · exact absurd hev (mem_killEquation.1 he).2.1
  refine ⟨fun v hv hl => ?_, fun hc P z Q hcut x hx hu => ?_⟩
  · show Sem spilled s.equations (([XInstruction.move first d] ++ oo ++ [XInstruction.op o (d :: rs) d]).foldr (liveBefore F) A) v
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
    change Sem spilled s.equations (liveBefore F (.move first d) Bo) v
    rcases (defLike_op (F := F) o).cases hl with ⟨hvX, hvd⟩ | ⟨hva, hdX⟩
    · refine hmv v hvd (ho.sem Bop v (Nat.lt_of_lt_of_le hv hV) ?_)
      refine (hX v hv hvX).imp (fun h => .inl ((defLike_op (F := F) o).keep h hvd)) fun e he hev het hs => ?_
      obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
      exact .inr ⟨hs, e, he, hev, (defLike_op (F := F) o).keep het h6⟩
    · have hread := (defLike_op (F := F) o).reads (rs := d :: rs) (hdA hdX)
      rcases List.mem_cons.1 hva with rfl | hva
      · left
        have hdo : d ∈ Bo := ho.pass Bop d (hread d (by simp)) (by simp; omega)
        have hc : (Bo.contains d || fixedStack F v) = true := by simp [mem_iff_contains'.2 hdo]
        simp only [liveBefore, hc, ↓reduceIte]
        exact mem_insert'.2 (.inl rfl)
      · exact hmv v (fun h => hdr (h ▸ hva))
          (ho.use Bop (fun r hr => hread r (by simp [hr])) v hva)
  · have hcut' : (XInstruction.move first d :: oo) ++ [.op o (d :: rs) d] = P ++ z :: Q := by
      rw [← hcut]; simp
    rcases cut_last hcut' with ⟨rfl, rfl⟩ | hz
    · simp only [List.foldr_nil]
      exact mem_iff_contains'.2 (hdA (mem_iff_contains'.1 hc))
    · rcases List.mem_cons.1 hz with rfl | hz
      · simp only [LUse, instructionUses, List.mem_singleton] at hu; omega
      · exact absurd hu (ho.noFresh z hz x hx)

theorem op_tt {o : X86.Op.operation} {first d : Nat} {rest : List Nat} :
    Run (do
        let t ← spillTemporary d
        rememberValue first t
        emitSpill (.reload first t)
        let rest ← rest.mapM (reloadValue spilled)
        emitSpill (.op o (t :: rest) t)
        emitSpill (.spill t d)
        killValue d
        killValue t
        rememberValue d t : SpillM Unit) (StepR F spilled V0 (.op o (first :: rest) d)) := by
  refine (Run.bind (run_spillTemporary d) fun t => Run.bind (run_rememberValue first t) fun _ =>
    Run.bind (run_emitSpill _) fun _ =>
    Run.bind (R := fun s r s' => (rest.mapM (reloadValue spilled)).run s = .ok (r, s'))
    (fun _ _ _ h => h) fun rs => Run.bind (run_emitSpill _) fun _ => Run.bind (run_emitSpill _)
      fun _ => Run.bind (run_killValue d) fun _ => Run.bind (run_killValue t) fun _ =>
        run_rememberValue d t).mono ?_
  rintro s _ s1 ⟨t, st, ⟨rfl, x, rfl⟩, _, s2, h2, _, s3, h3, rs, sr, hr, _, s4, h4, _, s5, h5,
    _, s6, h6, _, s7, h7, h8⟩ hE hV hJ _
  subst h2 h3 h4 h5 h6 h7 h8
  have hfirst : first < V0 := hJ first (by simp [instrVars])
  have hdV : d < V0 := hJ d (by simp [instrVars])
  have hEm : ET { s with
      variables := s.variables.push x
      equations := { value := first, temporary := s.variables.size } :: s.equations
      code := s.code.push (.reload first s.variables.size) } := fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have := hE e he; simp; omega
  obtain ⟨oo, ho⟩ := rs_reloads (f := F) hEm (by simp; omega) rest rs
    (fun x hx => hJ x (by simp [instrVars, hx])) hr
  have hsz := ho.size
  simp only [Array.size_push] at hsz
  refine ⟨fun e he => ?_, by simp; omega,
    [.reload first s.variables.size] ++ oo ++
      [.op o (s.variables.size :: rs) s.variables.size, .spill s.variables.size d],
    by simp [ho.code], ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · simp; omega
    · exact ho.et e (mem_killEquation.1 (mem_killEquation.1 he).1).1
  intro X A hX
  dsimp only at hX
  let t := s.variables.size
  let Bsp := liveBefore F (.spill t d) A
  let Bop := liveBefore F (.op o (t :: rs) t) Bsp
  let Bo := oo.foldr (liveBefore F) Bop
  let Bseg := liveBefore F (.reload first t) Bo
  have htsp : t ∈ Bsp := by simp [Bsp, liveBefore, mem_insert']
  have hop : ∀ x, x ∈ Bop ↔ (x ∈ Bsp ∧ x ≠ t) ∨ x ∈ t :: rs := fun x => by
    simp only [Bop, liveBefore, mem_iff_contains'.2 htsp, ↓reduceIte, mem_addUses, mem_erase']
    grind
  have hto : t ∈ Bo := ho.pass Bop t ((hop t).2 (.inr (by simp))) (by simp [t])
  have hseg : ∀ x, x ∈ Bseg ↔ (x ∈ Bo ∧ x ≠ t) ∨ x = first := fun x => by
    have hc : (Bo.contains t || fixedStack F first) = true := by simp [mem_iff_contains'.2 hto]
    simp only [Bseg, liveBefore, hc, ↓reduceIte, mem_insert', mem_erase']
    grind
  have hrl : ∀ v, v < V0 →
      Sem spilled ({ value := first, temporary := t } :: s.equations) Bo v →
      Sem spilled s.equations Bseg v := fun v hv h => by
    have hvt : v ≠ t := by have := Nat.lt_of_lt_of_le hv hV; omega
    refine h.imp (fun h => .inl ((hseg v).2 (.inl ⟨h, hvt⟩))) fun e he hev het hs => ?_
    rcases List.mem_cons.1 he with rfl | he
    · simp only at hev; exact .inl ((hseg v).2 (.inr hev.symm))
    · exact .inr ⟨hs, e, he, hev, (hseg _).2 (.inl ⟨het, by have := hE e he; omega⟩)⟩
  refine ⟨fun v hv hl => ?_, fun _ P z Q hcut x hx hu => ?_⟩
  · show Sem spilled s.equations (([XInstruction.reload first t] ++ oo ++
      [XInstruction.op o (t :: rs) t, XInstruction.spill t d]).foldr (liveBefore F) A) v
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
    change Sem spilled s.equations Bseg v
    have hvt : v ≠ t := by have := Nat.lt_of_lt_of_le hv hV; omega
    rcases (defLike_op (F := F) o).cases hl with ⟨hvX, hvd⟩ | ⟨hva, -⟩
    · refine hrl v hv (ho.sem Bop v (by simp; omega) ?_)
      have hk : ∀ u, u ∈ A → u ≠ d → u ≠ t → u ∈ Bop := fun u hu h1 h2 =>
        (hop u).2 (.inl ⟨keep F _ A u hu h1, h2⟩)
      refine (hX v hv hvX).imp (fun h => .inl (hk v h hvd hvt)) fun e he hev het hs => ?_
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hev.symm hvd
      · obtain ⟨he, -, h7⟩ := mem_killEquation.1 he
        obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
        exact .inr ⟨hs, e, he, hev, hk _ het h6 h7⟩
    · rcases List.mem_cons.1 hva with rfl | hva
      · exact .inl ((hseg v).2 (.inr rfl))
      · exact hrl v hv (ho.use Bop (fun r hr => (hop r).2 (.inr (by simp [hr]))) v hva)
  · have hcut' : (XInstruction.reload first t :: oo) ++
        [XInstruction.op o (t :: rs) t, XInstruction.spill t d] = P ++ z :: Q := by
      rw [← hcut]; simp [t]
    rcases cut_last2 hcut' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hz
    · trivial
    · simp only [List.foldr_cons, List.foldr_nil]
      show (Bsp.contains t) = true
      exact mem_iff_contains'.2 htsp
    · rcases List.mem_cons.1 hz with rfl | hz
      · simp only [LUse, instructionUses, List.mem_singleton] at hu; omega
      · exact absurd hu (ho.noFresh z hz x hx)

/-- What saving a builtin result does. -/
def SaveR (V0 : Nat) (res : builtin_res Nat) (s : SpillState) (r : builtin_res Nat × List XInstruction)
    (s' : SpillState) : Prop :=
  ET s → V0 ≤ s.variables.size → (∀ x ∈ params_of_builtin_res res, x < V0) →
    s'.code = s.code ∧ s.variables.size ≤ s'.variables.size ∧ ET s' ∧
    (∀ p ∈ params_of_builtin_res r.1, p ∈ params_of_builtin_res res ∨ s.variables.size ≤ p) ∧
    (∀ y ∈ r.2, ∃ t w, y = .spill t w ∧ w ∈ params_of_builtin_res res) ∧
    (∀ e ∈ s'.equations, e.value ∉ params_of_builtin_res res →
      e ∈ s.equations ∧ e.temporary ∉ params_of_builtin_res res)

theorem run_saveBuiltin' : ∀ res : builtin_res Nat,
    Run (saveBuiltin spilled res) (SaveR V0 res)
  | .BR v => by
      simp only [saveBuiltin]
      refine (Run.bind (run_saveValue' spilled v)
        (R' := fun p s r s' => r = (.BR p.1, p.2) ∧ s' = s) fun p => ?_).mono ?_
      · obtain ⟨t, c⟩ := p; exact (Run.pure _).mono fun s r s' ⟨h1, h2⟩ => ⟨h1, h2⟩
      rintro s _ s' ⟨p, s1, ⟨hcode, hc⟩, rfl, rfl⟩ hE hV hl
      simp only [params_of_builtin_res, List.mem_singleton, forall_eq] at hl ⊢
      rcases hc with ⟨-, rfl, hvar, heq⟩ | ⟨-, rfl, hvar, heq⟩
      · refine ⟨hcode, by rw [hvar]; exact Nat.le_refl _, fun e he => ?_, by simp, by simp, fun e he hv => ?_⟩
        · rw [heq] at he; rw [hvar]; exact hE e (mem_killEquation.1 he).1
        · rw [heq] at he; exact ⟨(mem_killEquation.1 he).1, (mem_killEquation.1 he).2.2⟩
      · refine ⟨hcode, by omega, fun e he => ?_, by simp, by simp, fun e he hv => ?_⟩
        · rw [heq] at he; rw [hvar]
          rcases List.mem_cons.1 he with rfl | he
          · simp
          · have := hE e (mem_killEquation.1 he).1; omega
        · rw [heq] at he
          rcases List.mem_cons.1 he with rfl | he
          · exact absurd rfl hv
          · exact ⟨(mem_killEquation.1 he).1, (mem_killEquation.1 he).2.2⟩
  | .BR_none => by
      simp only [saveBuiltin]
      exact (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ hE _ _ => by
        subst h1 h2; exact ⟨rfl, Nat.le_refl _, hE, by simp [params_of_builtin_res], by simp,
          fun e he _ => ⟨he, by simp [params_of_builtin_res]⟩⟩
  | .BR_splitlong hi lo => by
      simp only [saveBuiltin]
      refine (Run.bind (run_saveBuiltin' hi) fun p1 => Run.bind (run_saveBuiltin' lo)
        (R' := fun p2 s r s' => r = (.BR_splitlong p1.1 p2.1, p1.2 ++ p2.2) ∧ s' = s) fun p2 => ?_).mono ?_
      · obtain ⟨a, b⟩ := p2; exact (Run.pure _).mono fun s r s' ⟨h1, h2⟩ => ⟨h1, h2⟩
      rintro s _ s' ⟨p1, s1, h1, p2, s2, h2, rfl, rfl⟩ hE hV hl
      simp only [params_of_builtin_res, List.mem_append] at hl ⊢
      obtain ⟨c1, z1, e1, r1, a1, q1⟩ := h1 hE hV fun x hx => hl x (.inl hx)
      obtain ⟨c2, z2, e2, r2, a2, q2⟩ := h2 e1 (Nat.le_trans hV z1) fun x hx => hl x (.inr hx)
      refine ⟨c2.trans c1, Nat.le_trans z1 z2, e2, fun p hp => ?_, fun y hy => ?_, fun e he hv => ?_⟩
      · rcases hp with hp | hp
        · rcases r1 p hp with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · rcases r2 p hp with h | h
          · exact .inl (.inr h)
          · exact .inr (Nat.le_trans z1 h)
      · rcases hy with hy | hy
        · obtain ⟨t, w, rfl, hw⟩ := a1 y hy; exact ⟨t, w, rfl, .inl hw⟩
        · obtain ⟨t, w, rfl, hw⟩ := a2 y hy; exact ⟨t, w, rfl, .inr hw⟩
      · simp only [not_or] at hv
        obtain ⟨he1, ht2⟩ := q2 e he hv.2
        obtain ⟨he0, ht1⟩ := q1 e he1 hv.1
        exact ⟨he0, by simp [ht1, ht2]⟩

theorem run_maybeClear (c : Bool) :
    Run (if c = true then modify fun state => { state with equations := [] } else pure () : SpillM Unit)
      (fun s _ s' => s'.code = s.code ∧ s'.variables = s.variables ∧ ∀ e ∈ s'.equations, e ∈ s.equations) := by
  split
  · exact (Run.modify _).mono fun s _ s' h => by subst h; simp
  · exact (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by subst h; simp

/-- A builtin window: reloads of the arguments, the builtin, then spills of its results. -/
theorem win_builtin {ext : external_function} {args args' : List (builtin_arg Nat)}
    {res res' : builtin_res Nat} {after oo : List XInstruction} {L rs : List Nat}
    {s sc sr sv s1 : SpillState} (ho : RS F spilled V0 sc sr oo L rs)
    (hsc : ∀ e ∈ sc.equations, e ∈ s.equations)
    (hsave : ∀ e ∈ sv.equations, e.value ∉ params_of_builtin_res res →
      e ∈ sr.equations ∧ e.temporary ∉ params_of_builtin_res res)
    (hres' : ∀ p ∈ params_of_builtin_res res', p ∈ params_of_builtin_res res ∨ sr.variables.size ≤ p)
    (hafter : ∀ y ∈ after, ∃ t w, y = .spill t w ∧ w ∈ params_of_builtin_res res)
    (hs1 : ∀ e ∈ s1.equations, e ∈ sv.equations)
    (hJ : ∀ X v, v < V0 → v ∈ liveBefore F (.builtin ext args res) X →
      (v ∈ X ∧ v ∉ params_of_builtin_res res) ∨
        (∀ A, v ∈ liveBefore F (.builtin ext args' res') A) ∨ v ∈ L)
    (hrs : ∀ A, ∀ r ∈ rs, r ∈ liveBefore F (.builtin ext args' res') A) :
    WinOK F spilled V0 (.builtin ext args res) s s1 (oo ++ .builtin ext args' res' :: after) := by
  intro X A hX
  have hafk : ∀ x, x ∈ A → x ∉ params_of_builtin_res res → x ∈ after.foldr (liveBefore F) A :=
    fun x hx hn => foldr_keep' F A x hx after fun y hy hk => by
      obtain ⟨t, w, rfl, hw⟩ := hafter y hy
      have hk : x = w := hk
      exact hn (hk ▸ hw)
  have hbk : ∀ x, x ∈ after.foldr (liveBefore F) A → x < sr.variables.size →
      x ∉ params_of_builtin_res res →
      x ∈ liveBefore F (.builtin ext args' res') (after.foldr (liveBefore F) A) := fun x hx hlt hn =>
    keep F _ _ x hx fun hk => by
      rcases hres' x hk with h | h
      · exact hn h
      · omega
  have hsem : ∀ v, Sem spilled sc.equations
      (oo.foldr (liveBefore F) (liveBefore F (.builtin ext args' res') (after.foldr (liveBefore F) A))) v →
      Sem spilled s.equations
      (oo.foldr (liveBefore F) (liveBefore F (.builtin ext args' res') (after.foldr (liveBefore F) A))) v :=
    fun v h => h.mono (fun _ h => h) fun e he _ => ⟨e, hsc e he, rfl, rfl⟩
  refine ⟨fun v hv hl => ?_, fun _ P z Q hcut x hx hu => ?_⟩
  · rw [List.foldr_append, List.foldr_cons]
    have hvs : v < sr.variables.size := Nat.lt_of_lt_of_le hv (Nat.le_trans ho.bound ho.size)
    rcases hJ X v hv hl with ⟨hvX, hvr⟩ | hall | hvL
    · refine hsem v (ho.sem _ v (Nat.lt_of_lt_of_le hv ho.bound) ?_)
      refine (hX v hv hvX).imp (fun h => .inl (hbk v (hafk v h hvr) hvs hvr))
        fun e he hev het hs => ?_
      obtain ⟨he', ht⟩ := hsave e (hs1 e he) (hev ▸ hvr)
      exact .inr ⟨hs, e, he', hev, hbk _ (hafk _ het ht) (ho.et e he') ht⟩
    · exact .inl (ho.pass _ v (hall _) (Nat.lt_of_lt_of_le hv ho.bound))
    · exact hsem v (ho.use _ (hrs _) v hvL)
  · have hz : z ∈ oo ++ .builtin ext args' res' :: after := by rw [hcut]; simp
    rcases List.mem_append.1 hz with hz | hz
    · exact absurd hu (ho.noFresh z hz x hx)
    · rcases List.mem_cons.1 hz with rfl | hz
      · trivial
      · obtain ⟨t, w, rfl, -⟩ := hafter z hz; trivial

theorem liveBefore_builtin_gen {f : XFunction} {ext : external_function}
    (hnd : ∀ k t ty, ext ≠ .EF_debug k t ty) (args : List (builtin_arg Nat)) (res : builtin_res Nat)
    (A : IndexSet) : liveBefore f (.builtin ext args res) A =
      addUses (params_of_builtin_args args) (setRemove (params_of_builtin_res res) A) := by
  cases ext <;> simp_all [liveBefore]

theorem builtin_annot {ext : external_function} {args : List (builtin_arg Nat)}
    {res : builtin_res Nat}
    (hext : (∃ k t ty, ext = .EF_annot k t ty) ∨ (∃ k t ty, ext = .EF_debug k t ty)) :
    Run (do
        let (res', after) ← saveBuiltin spilled res
        emitSpill (.builtin ext args res')
        after.forM emitSpill : SpillM Unit) (StepR F spilled V0 (.builtin ext args res)) := by
  refine (Run.bind (run_saveBuiltin' (V0 := V0) res)
    (R' := fun p s _ s'' => s'' = { s with code := s.code.push (.builtin ext args p.1) ++ p.2.toArray })
    fun p => ?_).mono ?_
  · obtain ⟨r', after⟩ := p
    exact (Run.bind (run_emitSpill _) fun _ => run_forM_emit after).mono
      fun s _ s'' ⟨_, s1, h1, h2⟩ => by subst h1 h2; rfl
  rintro s _ s1 ⟨⟨res', after⟩, sv, hsv, rfl⟩ hE hV hJ _
  obtain ⟨hcode, hsz, hET, hres', hafter, hsave⟩ := hsv hE hV
    fun x hx => hJ x (by simp [instrVars, hx])
  refine ⟨hET, hsz, [] ++ .builtin ext args res' :: after, by simp [hcode], ?_⟩
  refine win_builtin (RS.nil (f := F) (spilled := spilled) hE hV) (fun e he => he) hsave
    (fun p hp => hres' p hp) hafter (fun e he => he) ?_ (by simp)
  intro X v _ hv
  rcases hext with ⟨k, t, ty, rfl⟩ | ⟨k, t, ty, rfl⟩
  · simp only [liveBefore, mem_addUses, mem_setRemove] at hv
    rcases hv with hv | hv
    · exact .inl hv
    · exact .inr (.inl fun A => by simp only [liveBefore, mem_addUses]; exact .inr hv)
  · simp only [liveBefore, mem_setRemove] at hv
    exact .inl hv

/-- A prefix that only drops equations keeps `StepR`. -/
theorem stepR_shrink {J : XInstruction} {s sk s1 : SpillState} (hc : sk.code = s.code)
    (hv : sk.variables = s.variables) (he : ∀ e ∈ sk.equations, e ∈ s.equations)
    (h : StepR F spilled V0 J sk () s1) : StepR F spilled V0 J s () s1 := by
  intro hE hV hJ ht
  obtain ⟨hE1, hsz, seg, hseg, hw⟩ := h (fun e h => hv ▸ hE e (he e h)) (hv ▸ hV) hJ ht
  refine ⟨hE1, hv ▸ hsz, seg, by rw [hseg, hc], fun X A hX => ?_⟩
  obtain ⟨h1, h2⟩ := hw X A hX
  exact ⟨fun v hv' hl => (h1 v hv' hl).mono (fun _ h => h) fun e' he' _ => ⟨e', he e' he', rfl, rfl⟩, h2⟩

theorem run_if_jp {c : Bool} {m : SpillM Unit} {jp : Unit → SpillM Unit}
    {R : SpillState → Unit → SpillState → Prop} (h1 : c = true → Run (m >>= jp) R)
    (h2 : c = false → Run (jp ()) R) : Run (if c = true then m >>= jp else jp ()) R := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

theorem builtin_gen {ext : external_function} {args : List (builtin_arg Nat)}
    {res : builtin_res Nat} (hnd : ∀ k t ty, ext ≠ .EF_debug k t ty) :
    Run (do
        if clearsAroundBuiltin ext then
          modify fun state => { state with equations := [] }
        let args' ← args.mapM (reloadBuiltin spilled)
        let (res', after) ← saveBuiltin spilled res
        emitSpill (.builtin ext args' res')
        after.forM emitSpill
        if clearsAroundBuiltin ext then
          modify fun state => { state with equations := [] } : SpillM Unit)
      (StepR F spilled V0 (.builtin ext args res)) := by
  have hbody : Run (do
        let args' ← args.mapM (reloadBuiltin spilled)
        let (res', after) ← saveBuiltin spilled res
        emitSpill (.builtin ext args' res')
        after.forM emitSpill
        if clearsAroundBuiltin ext then
          modify fun state => { state with equations := [] } : SpillM Unit)
      (fun sc _ s1 => ∀ s : SpillState, sc.code = s.code → sc.variables = s.variables →
        (∀ e ∈ sc.equations, e ∈ s.equations) → StepR F spilled V0 (.builtin ext args res) s () s1) := by
    refine (Run.bind (run_rs_reloadBuiltins (f := F) (V0 := V0) args) fun args' =>
      Run.bind (run_saveBuiltin' (V0 := V0) res)
      (R' := fun p s _ s'' => ∃ s2, s2 = { s with code := s.code.push (.builtin ext args' p.1) ++ p.2.toArray } ∧
        s''.code = s2.code ∧ s''.variables = s2.variables ∧ ∀ e ∈ s''.equations, e ∈ s2.equations)
      fun p => ?_).mono ?_
    · obtain ⟨r', after⟩ := p
      exact (Run.bind (run_emitSpill _) fun _ => Run.bind (run_forM_emit after) fun _ =>
        run_maybeClear _).mono fun s _ s'' ⟨_, s1, h1, _, s2, h2, h3⟩ => by
          subst h1 h2; exact ⟨_, rfl, h3⟩
    rintro sc _ s1 ⟨args', sr, hr, ⟨res', after⟩, sv, hsv, s2, rfl, h1, h2, h3⟩ s hc1 hc2 hc3
      hE hV hJ _
    have hEc : ET sc := fun e he => by rw [hc2]; exact hE e (hc3 e he)
    obtain ⟨oo, ho⟩ := hr hEc (by rw [hc2]; exact hV) fun x hx => hJ x (by simp [instrVars, hx])
    obtain ⟨hcode, hsz, hET, hres', hafter, hsave⟩ := hsv ho.et (Nat.le_trans (hc2 ▸ hV) ho.size)
      fun x hx => hJ x (by simp [instrVars, hx])
    refine ⟨fun e he => by rw [h2]; exact hET e (h3 e he),
      by rw [h2, ← hc2]; exact Nat.le_trans ho.size hsz,
      oo ++ .builtin ext args' res' :: after, by simp [h1, hcode, ho.code, hc1], ?_⟩
    refine win_builtin ho hc3 hsave hres' hafter h3 ?_ ?_
    · intro X v _ hv
      rw [liveBefore_builtin_gen hnd] at hv
      simp only [mem_addUses, mem_setRemove] at hv
      rcases hv with hv | hv
      · exact .inl hv
      · exact .inr (.inr hv)
    · intro A r hr
      rw [liveBefore_builtin_gen hnd]
      exact (mem_addUses _ _ _).2 (.inr hr)
  refine run_if_jp (fun _ => ?_) (fun _ => ?_)
  · exact (Run.bind (Run.modify _) fun _ => hbody).mono fun s _ s1 ⟨_, sc, h1, h2⟩ => by
      subst h1; exact h2 s rfl rfl (by simp)
  · exact hbody.mono fun s _ s1 h => h s rfl rfl fun _ h => h

theorem step (maxAge : Nat) (J : XInstruction) :
    Run (spillInstruction spilled maxAge J) (StepR F spilled V0 J) := by
  unfold spillInstruction
  refine (Run.bind (R' := fun _ => StepR F spilled V0 J) (Run.modify _) fun _ => ?_).mono
    fun s _ s1 ⟨_, st, hst, h⟩ hE hV hJ hT => ?_
  rotate_left
  · subst hst
    have hE' : ET { s with equations := trimEquations 3 maxAge s.equations } := fun e he => by
      obtain ⟨o, ho, -, h2⟩ := trimEquations_mem 3 maxAge s.equations e he
      rw [h2]; exact hE o ho
    obtain ⟨h1, h2, seg, h3, h4⟩ := h hE' hV hJ hT
    exact ⟨h1, h2, seg, h3, winOK_trim maxAge h4⟩
  cases J with
  | branch t =>
      exact (run_emitSpill _).mono fun s _ s1 h hE hV hJ _ => by
        subst h
        exact ⟨fun e he => hE e he, Nat.le_refl _, [_], by simp,
          win_self hJ fun e he => ⟨by simp [LKill], by simp [LKill], e, he, rfl, rfl⟩⟩
  | ret args =>
      exact (Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
        fun s _ s1 ⟨_, s2, h1, h2⟩ hE hV hJ _ => by
          subst h1 h2
          exact ⟨by simp [ET], Nat.le_refl _, [_], by simp, win_self hJ (by simp)⟩
  | parmove ss ds it ft =>
      exact (Run.bind (run_emitSpill _) fun _ => run_killAll ds).mono
        fun s _ s1 ⟨_, s2, h1, h2, h3, h4⟩ hE hV hJ _ => by
          subst h1
          refine ⟨fun e he => ?_, by rw [h3]; exact Nat.le_refl _, [_], by simp [h2], win_self hJ fun e he => ?_⟩
          · rw [h3]; exact hE e (h4 e he).1
          · obtain ⟨he, h5, h6⟩ := h4 e he
            exact ⟨h6, h5, e, he, rfl, rfl⟩
  | move src dst =>
      dsimp only
      split
      · exact (Run.bind (Run.modify _) fun _ => Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
          fun s _ s1 ⟨_, s2, h1, _, s3, h2, h3⟩ hE hV hJ _ => by
            subst h1 h2 h3
            exact ⟨by simp [ET], Nat.le_refl _, [_], by simp, win_self hJ (by simp)⟩
      · split
        · rename_i _ hboth
          simp only [Bool.and_eq_true] at hboth
          refine (Run.bind (R := fun s r s' => (reloadValue spilled src).run s = .ok (r, s'))
            (fun s r s' h => h) fun t => Run.bind (run_emitSpill _) fun _ =>
              Run.bind (run_killValue dst) fun _ => run_rememberValue dst t).mono
            fun s _ s1 ⟨t, sr, hr, _, s2, h2, _, s3, h3, h4⟩ hE hV hJ _ => ?_
          subst h2 h3 h4
          obtain ⟨o, ho⟩ := rs_reload (f := F) hE hV (hJ src (by simp [instrVars])) hr
          have htr := (ho.res t (by simp)).1
          refine ⟨fun e he => ?_, ho.size, o ++ [.spill t dst], by simp [ho.code], ?_⟩
          · rcases List.mem_cons.1 he with rfl | he
            · exact htr
            · exact ho.et e (mem_killEquation.1 he).1
          intro X A hX
          refine ⟨fun v hv hl => ?_, fun _ P y Q hc x hx hu => ?_⟩
          · rw [List.foldr_append]
            simp only [List.foldr_cons, List.foldr_nil]
            rcases liveBefore_cases F _ X v hl with ⟨hvX, hk⟩ | ⟨hu, -⟩
            · have hk : v ≠ dst := hk
              refine ho.sem _ v (Nat.lt_of_lt_of_le hv hV) ?_
              refine (hX v hv hvX).imp (fun h => .inl (keep F _ A v h hk)) fun e he hev het hs => ?_
              rcases List.mem_cons.1 he with rfl | he
              · exact absurd hev.symm hk
              · obtain ⟨he, -, h6⟩ := mem_killEquation.1 he
                exact .inr ⟨hs, e, he, hev, keep F _ A _ het h6⟩
            · simp only [LUse, instructionUses, List.mem_singleton] at hu
              subst hu
              exact ho.use _ (fun r hr => by
                simp only [List.mem_singleton] at hr; subst hr
                simp only [liveBefore, Bool.or_true, ↓reduceIte]
                exact mem_insert'.2 (.inl rfl)) v (by simp)
          · have hy : y ∈ o ++ [.spill t dst] := by rw [hc]; simp
            rcases List.mem_append.1 hy with hy | hy
            · exact absurd hu (ho.noFresh y hy x hx)
            · simp only [List.mem_singleton] at hy; subst hy; trivial
        · exact (Run.bind (run_emitSpill _) fun _ => run_killValue dst).mono
            fun s _ s1 ⟨_, s2, h1, h2⟩ hE hV hJ _ => by
              subst h1 h2
              refine ⟨fun e he => hE e (mem_killEquation.1 he).1, Nat.le_refl _, [_], by simp,
                win_self hJ fun e he => ?_⟩
              obtain ⟨he, h5, h6⟩ := mem_killEquation.1 he
              exact ⟨h6, h5, e, he, rfl, rfl⟩
  | reload | spill => exact Run.throw _ _
  | cond c args t e =>
      dsimp only
      refine (Run.bind (R := fun s r s' => (args.mapM (reloadValue spilled)).run s = .ok (r, s'))
        (fun s r s' h => h) fun rs => run_emitSpill _).mono
        fun s _ s1 ⟨rs, sr, hr, h2⟩ hE hV hJ _ => ?_
      subst h2
      obtain ⟨o, ho⟩ := rs_reloads (f := F) hE hV args rs (fun x hx => hJ x (by simpa [instrVars])) hr
      refine ⟨ho.et, ho.size, o ++ [.cond c rs t e], by simp [ho.code], win_consume ho rfl ?_ ?_ ?_ ?_⟩
      · intro X v hv; simp only [liveBefore, mem_addUses] at hv; exact hv
      · intro A x hx; simp only [liveBefore, mem_addUses]; exact .inl hx
      · intro A r hr; simp only [liveBefore, mem_addUses]; exact .inr hr
      · intro A'; trivial
  | jumptable a ts =>
      dsimp only
      refine (Run.bind (R := fun s r s' => (reloadValue spilled a).run s = .ok (r, s'))
        (fun s r s' h => h) fun r => run_emitSpill _).mono
        fun s _ s1 ⟨r, sr, hr, h2⟩ hE hV hJ _ => ?_
      subst h2
      obtain ⟨o, ho⟩ := rs_reload (f := F) hE hV (hJ a (by simp [instrVars])) hr
      refine ⟨ho.et, ho.size, o ++ [.jumptable r ts], by simp [ho.code], win_consume ho rfl ?_ ?_ ?_ ?_⟩
      · intro X v hv; simp only [liveBefore, mem_insert'] at hv; rcases hv with rfl | hv
        · exact .inr (by simp)
        · exact .inl hv
      · intro A x hx; simp only [liveBefore, mem_insert']; exact .inr hx
      · intro A r' hr; simp only [List.mem_singleton] at hr; subst hr
        simp [liveBefore, mem_insert']
      · intro A'; trivial
  | store ch ad args src =>
      dsimp only
      refine (Run.bind (R := fun s r s' => (args.mapM (reloadValue spilled)).run s = .ok (r, s'))
        (fun s r s' h => h) fun rs => Run.bind (R := fun s r s' => (reloadValue spilled src).run s = .ok (r, s'))
          (fun s r s' h => h) fun r => run_emitSpill _).mono
        fun s _ s1 ⟨rs, sr, hr, r, s2, h2, h3⟩ hE hV hJ _ => ?_
      subst h3
      obtain ⟨o1, ho1⟩ := rs_reloads (f := F) hE hV args rs
        (fun x hx => hJ x (by simp [instrVars, hx])) hr
      obtain ⟨o2, ho2⟩ := rs_reload (f := F) ho1.et (Nat.le_trans hV ho1.size)
        (hJ src (by simp [instrVars])) h2
      have ho := ho1.trans ho2
      refine ⟨ho.et, ho.size, (o1 ++ o2) ++ [.store ch ad rs r], by simp [ho.code], win_consume ho rfl ?_ ?_ ?_ ?_⟩
      · intro X v hv; simp only [liveBefore, mem_addUses, mem_insert'] at hv
        rcases hv with (rfl | hv) | hv
        · exact .inr (by simp)
        · exact .inl hv
        · exact .inr (by simp [hv])
      · intro A x hx; simp only [liveBefore, mem_addUses, mem_insert']; exact .inl (.inr hx)
      · intro A r' hr; simp only [liveBefore, mem_addUses, mem_insert']
        rcases List.mem_append.1 hr with hr | hr
        · exact .inr hr
        · simp only [List.mem_singleton] at hr; exact .inl (.inl hr)
      · intro A'; trivial
  | call sg tgt args res =>
      cases tgt with
      | inl v => exact call_shape (run_rs_target (.inl v))
      | inr g => exact call_shape (run_rs_target (.inr g))
  | tailcall sg tgt args =>
      cases tgt with
      | inl v => exact tailcall_shape (run_rs_target (.inl v))
      | inr g => exact tailcall_shape (run_rs_target (.inr g))
  | load ch ad args d => exact def_shape (defLike_load ch ad) args d
  | op o args d =>
      dsimp only
      split
      · rename_i first rest
        split
        · exact op_ff
        · exact op_tf
        · exact op_ft (by assumption) (by assumption) (by assumption)
        · exact op_tt
      · exact def_shape (defLike_op (F := F) o) _ _
  | builtin ext args res =>
      cases ext with
      | EF_annot k t ty => exact builtin_annot (.inl ⟨k, t, ty, rfl⟩)
      | EF_debug k t ty =>
          refine (Run.bind (run_killAll _) (R' := fun _ => StepR F spilled V0 _)
            fun _ => builtin_annot (.inr ⟨k, t, ty, rfl⟩)).mono ?_
          rintro s _ s1 ⟨_, sk, ⟨hc, hv, he⟩, h⟩
          exact stepR_shrink hc hv (fun e h => (he e h).1) h
      | _ => exact builtin_gen (by simp)

theorem stepR_post {J : XInstruction} {s s1 s1' : SpillState} (hc : s1'.code = s1.code)
    (hv : s1'.variables = s1.variables) (he : ∀ e ∈ s1'.equations, e ∈ s1.equations)
    (h : StepR F spilled V0 J s () s1) : StepR F spilled V0 J s () s1' := by
  intro hE hV hJ ht
  obtain ⟨hE1, hsz, seg, hseg, hw⟩ := h hE hV hJ ht
  refine ⟨fun e h => hv ▸ hE1 e (he e h), hv ▸ hsz, seg, by rw [hc, hseg], fun X A hX => ?_⟩
  exact hw X A fun v hv' hx => (hX v hv' hx).mono (fun _ h => h) fun e' he' _ => ⟨e', he e' he', rfl, rfl⟩

/-- `step` for `spillStep`: clearing the equations around a window keeps it. -/
theorem stepB (maxAge : Nat) (b : Bool) (J : XInstruction) :
    Run (spillStep spilled maxAge b J) (StepR F spilled V0 J) := by
  intro s u s' h
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have h2 := step (F := F) (spilled := spilled) (V0 := V0) maxAge J _ () s1 h1
  cases b
  · exact h2
  · have h3 : StepR F spilled V0 J s () s1 := stepR_shrink (sk := SpillStep.clearIf true s) rfl rfl
      (fun e h => by simp [SpillStep.clearIf] at h) h2
    exact stepR_post (s1 := s1) rfl rfl (fun e h => by simp [SpillStep.clearIf] at h) h3

end Step

/-! ## A block -/

section Block
variable {F : XFunction} {spilled : IndexSet} {V0 : Nat}

theorem append_cut {seg D P Q : List XInstruction} {y : XInstruction} (h : seg ++ D = P ++ y :: Q) :
    (∃ Q', seg = P ++ y :: Q' ∧ Q = Q' ++ D) ∨ (∃ P', D = P' ++ y :: Q) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · exact .inr ⟨a', h2⟩
  · rcases c' with _ | ⟨c0, c''⟩
    · exact .inr ⟨[], by simpa using h2.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨c'', rfl, rfl⟩

/-- **A block of windows.** Running the original code `c` appends `D`. Original variables live
before `c` (against `S`) are represented before `D` (against `A`) when those of `S` are at the
end. If every instruction of `c` is live, the fresh readers of `D` are live. -/
theorem block (maxAge : Nat) (b : Bool) : ∀ (c : List XInstruction) (s s' : SpillState),
    (c.forM (spillStep spilled maxAge b)).run s = .ok ((), s') → ET s →
    V0 ≤ s.variables.size → (∀ J ∈ c, (∀ x ∈ instrVars J, x < V0) ∧ TwoOK J) →
    ET s' ∧ s.variables.size ≤ s'.variables.size ∧
    ∃ D, s'.code.toList = s.code.toList ++ D ∧ ∀ S A : IndexSet,
      (∀ v < V0, v ∈ S → Sem spilled s'.equations A v) →
      (∀ v < V0, v ∈ c.foldr (liveBefore F) S →
        Sem spilled s.equations (D.foldr (liveBefore F) A) v) ∧
      ((∀ c1 J c2, c = c1 ++ J :: c2 → LiveCond F (c2.foldr (liveBefore F) S) J) →
        ∀ P y Q, D = P ++ y :: Q → ∀ x, V0 ≤ x → LUse y x →
          LiveCond F (Q.foldr (liveBefore F) A) y)
  | [], s, s', h, hE, hV, _ => by
      obtain ⟨-, rfl⟩ := (Run.pure () : Run (Pure.pure () : SpillM Unit) _) s () s' h
      refine ⟨hE, Nat.le_refl _, [], by simp, fun S A hS => ⟨fun v hv h => hS v hv h, ?_⟩⟩
      intro _ P y Q hc; simp at hc
  | J :: c, s, s', h, hE, hV, hc => by
      obtain ⟨sm, h1, h2⟩ := SpillWindows.run_forM_cons h
      obtain ⟨hEm, hsm, seg, hseg, hwin⟩ := stepB (F := F) (V0 := V0) maxAge b J s () sm h1 hE hV
        (hc J (by simp)).1 (hc J (by simp)).2
      obtain ⟨hE', hs', D, hD, hblk⟩ := block maxAge b c sm s' h2 hEm (Nat.le_trans hV hsm)
        fun J' hJ' => hc J' (by simp [hJ'])
      refine ⟨hE', Nat.le_trans hsm hs', seg ++ D, by rw [hD, hseg, List.append_assoc], ?_⟩
      intro S A hS
      obtain ⟨hb1, hb2⟩ := hblk S A hS
      obtain ⟨hw1, hw2⟩ := hwin (c.foldr (liveBefore F) S) (D.foldr (liveBefore F) A) hb1
      refine ⟨fun v hv hl => by rw [List.foldr_append]; exact hw1 v hv hl, fun hDS P y Q hcut => ?_⟩
      rcases append_cut hcut with ⟨Q', rfl, rfl⟩ | ⟨P', rfl⟩
      · intro x hx hu
        have := hw2 (hDS [] J c rfl) P y Q' rfl x hx hu
        rwa [List.foldr_append]
      · exact hb2 (fun c1 J' c2 h => hDS (J :: c1) J' c2 (by simp [h])) P' y Q rfl

end Block

/-! ## Liveness of `O` and `F` agree on original instructions -/

section Congr

theorem fixedStack_eq {O F : XFunction} (h : XTLFixed.Ext O.variables F.variables) (x : Nat) :
    fixedStack F x = fixedStack O x := by
  obtain ⟨hsz, hlo, hhi⟩ := h
  by_cases hx : x < O.variables.size
  · simp only [fixedStack, variableInfo, hlo x hx]
  · have hO : O.variables[x]? = none := Array.getElem?_eq_none (by omega)
    have hF : (F.variables[x]?.getD { type := .Tint }).fixed = none := by
      cases hF : F.variables[x]? with
      | none => rfl
      | some y => exact hhi x y (by omega) hF
    simp only [fixedStack, variableInfo, hO, Option.getD_none, hF]

theorem liveBefore_eq {O F : XFunction} (h : XTLFixed.Ext O.variables F.variables) :
    liveBefore F = liveBefore O := by
  funext J A
  cases J <;> simp only [liveBefore, fixedStack_eq h]

end Congr

/-! ## Simulation of `O`'s inductive liveness at block entries -/

section Sim

variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat} (fr : SpillChains.Frame O F spilled maxAge)

/-- Representation at a successor's entry gives representation at the block's end. -/
theorem sem_succ (hcfg : SameCFG F.blocks O.blocks) (hpred : PredWF O) {L : Liveness}
    (hpost : PostFixpoint F L) {i j : Nat} {b0 b bj : XBlock} (hb0 : O.blocks[i]? = some b0)
    (hb : F.blocks[i]? = some b) (hj : j ∈ b0.successors) (hbj : O.blocks[j]? = some bj) {w : Nat}
    (hIH : Sem spilled (fr.runs j).1.equations (L.before[j]?.getD {}) w) :
    Sem spilled (fr.runs i).2.equations (L.after[i]?.getD {}) w := by
  have hsub := (hpost i b hb).1 j (by rw [SpillExpansion.successors_eq hcfg hb hb0]; exact hj)
  rcases fr.link j (Array.getElem?_eq_some_iff.1 hbj).1 with hn | ⟨hs, p, bp, hbp, hjp, -, hE⟩
  · rw [hn] at hIH
    rcases hIH with h | ⟨-, e, he, -⟩
    · exact .inl (hsub w h)
    · simp at he
  · have hpi : p = i := SpillExpansion.single_pred hbj hs (hpred p bp hbp _ hjp bj hbj)
      (hpred i b0 hb0 _ hj bj hbj)
    subst hpi
    rw [hE] at hIH
    exact hIH.mono (fun x hx => hsub x hx) fun e he _ => ⟨e, he, rfl, rfl⟩

theorem sem_entry (hO : SpillExpansion.OrigVars O) (hext : XTLFixed.Ext O.variables F.variables)
    (hcfg : SameCFG F.blocks O.blocks) (hpred : PredWF O) {L : Liveness} (hpost : PostFixpoint F L)
    (hTwo : ∀ (j : Nat) (b0 : XBlock), O.blocks[j]? = some b0 → ∀ J ∈ b0.instructions, TwoOK J) :
    ∀ i v, LiveLeast.LiveB O i v → v < O.variables.size →
      Sem spilled (fr.runs i).1.equations (L.before[i]?.getD {}) v := by
  intro i v hl
  induction hl with
  | step i b0 hb0 S succ hsucc hS v hv ih =>
    intro hvV
    have hi : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
    obtain ⟨b0', b, hb0', hb, hc0, hrun, hbF, hV1, -, -⟩ := fr.ran i hi
    rw [hb0] at hb0'; cases hb0'
    have hET : ∀ j, j < O.blocks.size → ET (fr.runs j).1 := fun j hj e he =>
      (fr.eqsLt hO hj).1 e he (fr.fresh j hj e he)
    obtain ⟨-, -, D, hD, hblk⟩ := block (F := F) (spilled := spilled) (V0 := O.variables.size)
      maxAge _ b0.instructions _ _ hrun (hET i hi) hV1
      (fun J hJ => ⟨hO i b0 hb0 J hJ, hTwo i b0 hb0 J hJ⟩)
    rw [hc0] at hD; simp only [Array.toList_empty, List.nil_append] at hD
    have hsuccs := SpillExpansion.successors_eq hcfg hb hb0
    obtain ⟨hpS, hpB⟩ := hpost i b hb
    have h1 := (hblk S (L.after[i]?.getD {}) ?_).1 v hvV (by rw [← liveBefore_eq hext] at hv; exact hv)
    · rw [← hD, ← hbF] at h1
      exact h1.mono (fun x hx => hpB x hx) fun e he _ => ⟨e, he, rfl, rfl⟩
    · intro w hw hwS
      have hj := hsucc w hwS
      have hsub := hpS (succ w) (by rw [hsuccs]; exact hj)
      have hIH := ih w hwS hw
      obtain ⟨bj, hbj⟩ : ∃ bj, O.blocks[succ w]? = some bj := by
        cases hS w hwS with | step _ bj hbj => exact ⟨bj, hbj⟩
      exact sem_succ fr hcfg hpred hpost hb0 hb hj hbj hIH

end Sim

/-! ## Dead-code elimination keeps inductive liveness (call-shaped parallel moves) -/

section Elim

/-- Each parallel move pairs its sources with its destinations, and every later instruction
list reads all its destinations (`buildXTL` follows it by a call on them). -/
def PC (c : List XInstruction) : Prop :=
  ∀ c1 srcs ds it ft c2, c = c1 ++ XInstruction.parmove srcs ds it ft :: c2 →
    srcs.length = ds.length ∧ ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ ds, d ∈ c2.foldr (liveBefore f) T

theorem PC.tail {I : XInstruction} {c : List XInstruction} (h : PC (I :: c)) : PC c :=
  fun c1 srcs ds it ft c2 hc => h (I :: c1) srcs ds it ft c2 (by rw [hc]; rfl)

theorem PC.drop : ∀ {c1 c : List XInstruction}, PC (c1 ++ c) → PC c
  | [], _, h => h
  | _ :: c1, _, h => PC.drop (c1 := c1) h.tail

theorem dead_of {Y X : IndexSet} {d : Nat} (h : Sub Y X) (hx : X.contains d = false) :
    Y.contains d = false := by
  cases hy : Y.contains d
  · rfl
  · exact absurd (contains_iff.2 (h d (contains_iff.1 hy))) (by simp [hx])

theorem incl (f : XFunction) : ∀ (c : List XInstruction) (S0 S' : IndexSet), PC c → Sub S' S0 →
    Sub (c.foldr (liveBefore f) S') ((eliminateBlock f c S0).foldr (liveBefore f) S')
  | [], _, _, _, _ => Sub.refl _
  | I :: c, S0, S', hpc, hS => by
      have ih := incl f c S0 S' hpc.tail hS
      have hYX : Sub (c.foldr (liveBefore f) S') (c.foldr (liveBefore f) S0) :=
        foldr_liveBefore_mono f c hS
      have hcode : eliminateBlock f (I :: c) S0 =
          eliminateInstruction f I (c.foldr (liveBefore f) S0) ++ eliminateBlock f c S0 := by
        simp only [eliminateBlock, List.foldr_cons, eliminateBlock_fst]
      rw [hcode, List.foldr_append, List.foldr_cons]
      have hpm : ∀ srcs ds it ft, I = .parmove srcs ds it ft → srcs.length = ds.length ∧
          (∀ d ∈ ds, d ∈ c.foldr (liveBefore f) S0) ∧ (∀ d ∈ ds, d ∈ c.foldr (liveBefore f) S') :=
        fun srcs ds it ft h => by
          obtain ⟨h1, h2⟩ := hpc [] srcs ds it ft c (by rw [h]; rfl)
          exact ⟨h1, h2 f S0, h2 f S'⟩
      generalize c.foldr (liveBefore f) S0 = X at hYX hpm ⊢
      generalize c.foldr (liveBefore f) S' = Y at ih hYX hpm ⊢
      generalize (eliminateBlock f c S0).foldr (liveBefore f) S' = Z at ih ⊢
      cases I with
      | move s d =>
          simp only [eliminateInstruction]
          split
          · exact liveBefore_mono f _ ih
          · rename_i h
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
            have hy := dead_of hYX h.1
            simp only [liveBefore, hy, h.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
              List.foldr_nil]
            exact ih
      | op o args d | load ch a args d =>
          simp only [eliminateInstruction]
          split
          · exact liveBefore_mono f _ ih
          · rename_i h
            have hy := dead_of hYX (Bool.eq_false_iff.2 h)
            simp only [liveBefore, hy, Bool.false_eq_true, ↓reduceIte, List.foldr_nil]
            exact ih
      | parmove srcs ds it ft =>
          obtain ⟨hlen, hX, hY⟩ := hpm srcs ds it ft rfl
          have hf : (srcs.zip ds).filter (fun (p : Nat × Nat) => X.contains p.2 || fixedStack f p.1) =
              srcs.zip ds := List.filter_eq_self.2 fun p hp => by
            simp [contains_iff.2 (hX p.2 (List.of_mem_zip hp).2)]
          simp only [eliminateInstruction, hf]
          have h1 : (srcs.zip ds).map Prod.fst = srcs := List.map_fst_zip (by omega)
          have h2 : (srcs.zip ds).map Prod.snd = ds := List.map_snd_zip (by omega)
          split
          · rename_i hz
            have : srcs = [] ∧ ds = [] := by
              rw [← h1, ← h2, hz]; simp
            obtain ⟨rfl, rfl⟩ := this
            intro x hx
            simp only [liveBefore, mem_addUses, mem_setRemove] at hx
            exact ih x (by simpa using hx)
          · rename_i s d hz
            have hs : srcs = [s] := by rw [← h1, hz]; rfl
            have hd : ds = [d] := by rw [← h2, hz]; rfl
            subst hs hd
            have hdZ : Z.contains d = true := contains_iff.2 (ih d (hY d (by simp)))
            simp only [List.foldr_cons, List.foldr_nil, liveBefore, hdZ, Bool.true_or, ↓reduceIte]
            intro x hx
            simp only [mem_addUses, mem_setRemove, List.mem_singleton] at hx
            rw [mem_insert', mem_erase']
            rcases hx with ⟨hx, hxd⟩ | hx
            · exact .inr ⟨hxd, ih x hx⟩
            · exact .inl hx
          · simp only [List.foldr_cons, List.foldr_nil, h1, h2]
            exact liveBefore_mono f _ ih
      | builtin ext args res =>
          cases ext <;> simp only [eliminateInstruction, List.foldr_cons, List.foldr_nil] <;>
            first
            | exact liveBefore_mono f _ ih
            | exact setRemove_mono _ ih
      | _ => exact liveBefore_mono f _ ih

end Elim

section ElimLive

variable {f0 : XFunction} {L0 : Liveness}

/-- Inductive liveness is below any post-fixpoint. -/
theorem liveB_sub (hpost : PostFixpoint f0 L0) : ∀ i v, LiveLeast.LiveB f0 i v →
    v ∈ L0.before[i]?.getD {} := by
  intro i v h
  induction h with
  | step i b hb S succ hsucc hS v hv ih =>
    obtain ⟨h1, h2⟩ := hpost i b hb
    exact h2 v (foldr_liveBefore_mono f0 b.instructions (fun w hw => h1 _ (hsucc w hw) w (ih w hw)) v hv)

/-- Liveness at a successor survives dead-code elimination. -/
theorem liveB_elim (hpost : PostFixpoint f0 L0)
    (hPC : ∀ (i : Nat) (b : XBlock), f0.blocks[i]? = some b →
      (∃ (j : Nat) (bj : XBlock), f0.blocks[j]? = some bj ∧ i ∈ bj.successors) → PC b.instructions) :
    ∀ s w, LiveLeast.LiveB f0 s w →
      (∃ (j : Nat) (bj : XBlock), f0.blocks[j]? = some bj ∧ s ∈ bj.successors) →
      LiveLeast.LiveB (eliminateDeadCode f0 L0).1 s w := by
  intro s w h
  induction h with
  | step i b hb S succ hsucc hS v hv ih =>
    intro hi
    have hb' := eliminateDeadCode_blocks f0 L0 i
    rw [hb, Option.map_some] at hb'
    refine .step i _ hb' S succ hsucc (fun w hw => ih w hw ⟨i, b, hb, hsucc w hw⟩) v ?_
    have hSub : Sub S (L0.after[i]?.getD {}) := fun w hw =>
      (hpost i b hb).1 _ (hsucc w hw) w (liveB_sub hpost _ w (hS w hw))
    rw [liveBefore_variables (f := (eliminateDeadCode f0 L0).1) (f' := f0) rfl]
    exact incl f0 b.instructions _ S (hPC i b hb hi) hSub v hv

end ElimLive

section ElimCond

theorem eliminateInstruction_short (f : XFunction) (I : XInstruction) (A : IndexSet) :
    eliminateInstruction f I A = [] ∨ ∃ K, eliminateInstruction f I A = [K] := by
  cases I with
  | move | op | load =>
      simp only [eliminateInstruction]; split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
  | parmove =>
      simp only [eliminateInstruction]; split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
  | builtin ext => cases ext <;> exact .inr ⟨_, rfl⟩
  | _ => exact .inr ⟨_, rfl⟩

theorem elim_split (f : XFunction) (S0 : IndexSet) : ∀ (c c1 c2 : List XInstruction)
    (J : XInstruction), eliminateBlock f c S0 = c1 ++ J :: c2 →
    ∃ c1' I c2', c = c1' ++ I :: c2' ∧
      J ∈ eliminateInstruction f I (c2'.foldr (liveBefore f) S0) ∧ c2 = eliminateBlock f c2' S0
  | [], c1, c2, J, h => by simp [eliminateBlock] at h
  | I :: c, c1, c2, J, h => by
      have hcode : eliminateBlock f (I :: c) S0 =
          eliminateInstruction f I (c.foldr (liveBefore f) S0) ++ eliminateBlock f c S0 := by
        simp only [eliminateBlock, List.foldr_cons, eliminateBlock_fst]
      rw [hcode] at h
      rcases eliminateInstruction_short f I (c.foldr (liveBefore f) S0) with hE | ⟨K, hE⟩
      · rw [hE, List.nil_append] at h
        obtain ⟨c1', I', c2', rfl, h2, h3⟩ := elim_split f S0 c c1 c2 J h
        exact ⟨I :: c1', I', c2', rfl, h2, h3⟩
      · rw [hE] at h
        cases c1 with
        | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨[], I, c, rfl, by simp [hE], rfl⟩
        | cons K' c1 =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
            obtain ⟨c1', I', c2', rfl, h2, h3⟩ := elim_split f S0 c c1 c2 J h.2
            exact ⟨I :: c1', I', c2', rfl, h2, h3⟩

theorem liveCond_mono {f g : XFunction} (hfs : ∀ x, fixedStack g x = fixedStack f x) {A B : IndexSet}
    (hAB : Sub A B) {J : XInstruction} (h : LiveCond f A J) : LiveCond g B J := by
  have hc : ∀ d, A.contains d = true → B.contains d = true := fun d hd =>
    contains_iff.2 (hAB d (contains_iff.1 hd))
  cases J with
  | move s d | reload s d =>
      simp only [LiveCond, Bool.or_eq_true, hfs] at h ⊢
      exact h.imp_left (hc d)
  | op _ _ d | load _ _ _ d => exact hc d h
  | _ => trivial

/-- Instructions kept by dead-code elimination satisfy `LiveCond` against the eliminated
suffix's liveness. -/
theorem liveCond_kept {f0 : XFunction} (S0 : IndexSet) {c : List XInstruction}
    (hns : ∀ I ∈ c, isSpillCode I = false) (hPC : PC c.tail) :
    ∀ c1 J c2, eliminateBlock f0 c S0 = c1 ++ J :: c2 →
      LiveCond f0 (c2.foldr (liveBefore f0) S0) J := by
  intro c1 J c2 h
  obtain ⟨c1', I, c2', rfl, hJ, rfl⟩ := elim_split f0 S0 c c1 c2 J h
  have hpc : PC c2' := by
    cases c1' with
    | nil => exact hPC
    | cons x c1' => exact (PC.drop (c1 := c1') hPC).tail
  exact liveCond_mono (fun _ => rfl) (incl f0 c2' S0 S0 hpc (Sub.refl _))
    (liveCond_of_elim f0 I _ J (hns I (by simp)) hJ)

end ElimCond

/-! ## `LiveReaders` for a spill round after dead-code elimination -/

section Final

theorem twoOK_elim (f : XFunction) (x : XInstruction) (A : IndexSet) (y : XInstruction)
    (h : y ∈ eliminateInstruction f x A) (hx : TwoOK x) : TwoOK y := by
  cases x with
  | op o args d =>
      simp only [eliminateInstruction] at h
      split at h
      · simp only [List.mem_singleton] at h; subst h; exact hx
      · simp at h
  | load | move =>
      simp only [eliminateInstruction] at h
      split at h
      · simp only [List.mem_singleton] at h; subst h; trivial
      · simp at h
  | parmove =>
      simp only [eliminateInstruction] at h
      split at h
      · simp at h
      · simp only [List.mem_singleton] at h; subst h; trivial
      · simp only [List.mem_singleton] at h; subst h; trivial
  | builtin ext => cases ext <;> (simp only [eliminateInstruction, List.mem_singleton] at h; subst h; trivial)
  | _ => simp only [eliminateInstruction, List.mem_singleton] at h; subst h; exact hx

variable {f0 : XFunction} {L0 : Liveness} {F : XFunction} {spilled : IndexSet} {maxAge : Nat}

theorem liveReaders
    (fr : SpillChains.Frame (eliminateDeadCode f0 L0).1 F spilled maxAge)
    (hL0 : analyzeLiveness f0 = .ok L0) (hpred0 : PredWF f0)
    (hns : ∀ (i : Nat) (b : XBlock), f0.blocks[i]? = some b → ∀ I ∈ b.instructions,
      isSpillCode I = false)
    (hTwo : ∀ (i : Nat) (b : XBlock), f0.blocks[i]? = some b → ∀ I ∈ b.instructions, TwoOK I)
    (hPC : ∀ (i : Nat) (b : XBlock), f0.blocks[i]? = some b →
      (∃ (j : Nat) (bj : XBlock), f0.blocks[j]? = some bj ∧ i ∈ bj.successors) → PC b.instructions)
    (hPCt : ∀ (i : Nat) (b : XBlock), f0.blocks[i]? = some b → PC b.instructions.tail)
    (hOrig : SpillExpansion.OrigVars (eliminateDeadCode f0 L0).1)
    (hext : XTLFixed.Ext (eliminateDeadCode f0 L0).1.variables F.variables)
    (hcfg : SameCFG F.blocks (eliminateDeadCode f0 L0).1.blocks)
    {L : Liveness} (hL : analyzeLiveness F = .ok L) :
    SpillChains.LiveReaders (eliminateDeadCode f0 L0).1 F L := by
  let O := (eliminateDeadCode f0 L0).1
  have hpredO : PredWF O := predWF_of_sameCFG (sameCFG_eliminateDeadCode f0 L0) hpred0
  have hpost : PostFixpoint F L := analyzeLiveness_post F (predWF_of_sameCFG hcfg hpredO) L hL
  have hpost0 : PostFixpoint f0 L0 := analyzeLiveness_post f0 hpred0 L0 hL0
  have hlbO : liveBefore F = liveBefore f0 :=
    (liveBefore_eq hext).trans (liveBefore_variables (f := O) (f' := f0) rfl)
  have hfs : ∀ x, fixedStack F x = fixedStack f0 x := fun x => fixedStack_eq hext x
  have hTwoO : ∀ (j : Nat) (b0 : XBlock), O.blocks[j]? = some b0 → ∀ J ∈ b0.instructions, TwoOK J := by
    intro j b0 hb0 J hJ
    have h := eliminateDeadCode_blocks f0 L0 j
    cases hb : f0.blocks[j]? with
    | none => rw [hb] at h; simp only [O] at hb0; rw [h] at hb0; cases hb0
    | some bf =>
        rw [hb, Option.map_some] at h; simp only [O] at hb0; rw [h] at hb0; cases hb0
        obtain ⟨x, hx, A', hy⟩ := SpillPreserve.mem_eliminateBlock f0 _ bf.instructions J hJ
        exact twoOK_elim f0 x A' J hy (hTwo j bf hb x hx)
  intro i b A ins B hb hcode x hx hu
  have hi : i < O.blocks.size := fr.lt_of_F hb
  obtain ⟨b0, b', hb0, hb', hc0, hrun, hbF, hV1, -, -⟩ := fr.ran i hi
  rw [hb] at hb'; cases hb'
  have hET : ET (fr.runs i).1 := fun e he => (fr.eqsLt hOrig hi).1 e he (fr.fresh i hi e he)
  obtain ⟨-, -, D, hD, hblk⟩ := block (F := F) (spilled := spilled) (V0 := O.variables.size)
    maxAge _ b0.instructions _ _ hrun hET hV1 (fun J hJ => ⟨hOrig i b0 hb0 J hJ, hTwoO i b0 hb0 J hJ⟩)
  rw [hc0] at hD; simp only [List.nil_append] at hD
  have h0 := eliminateDeadCode_blocks f0 L0 i
  obtain ⟨bf, hbf, rfl⟩ : ∃ bf, f0.blocks[i]? = some bf ∧ b0 = eliminatedBlock f0 L0 i bf := by
    cases hb : f0.blocks[i]? with
    | none => rw [hb] at h0; rw [h0] at hb0; cases hb0
    | some bf =>
        rw [hb, Option.map_some] at h0; rw [h0] at hb0; cases hb0
        exact ⟨bf, rfl, rfl⟩
  let S0 := L0.after[i]?.getD {}
  refine (hblk S0 (L.after[i]?.getD {}) ?_).2 ?_ A ins B (by rw [← hD, ← hbF, hcode]) x hx hu
  · intro w hw hwS
    obtain ⟨bf', hbf', s, hs, hl⟩ := ((LiveLeast.analyzeLiveness_live hL0) i w).2 hwS
    rw [hbf] at hbf'; cases hbf'
    have hlO := liveB_elim hpost0 hPC s w hl ⟨i, bf, hbf, hs⟩
    have hsem := sem_entry fr hOrig hext hcfg hpredO hpost hTwoO s w hlO hw
    obtain ⟨bs, hbs⟩ : ∃ bs, O.blocks[s]? = some bs := by
      cases hlO with | step _ bs hbs => exact ⟨bs, hbs⟩
    exact sem_succ fr hcfg hpredO hpost hb0 hb hs hbs hsem
  · intro c1 J c2 hc
    rw [hlbO]
    exact liveCond_mono hfs (Sub.refl _)
      (liveCond_kept S0 (hns i bf hbf) (hPCt i bf hbf) c1 J c2 hc)

end Final

end CompCert4Lean.Allocator.Complete.LiveReadersProof
