import CompCert4Lean.Allocator.Complete.XTLFixed
import CompCert4Lean.Allocator.Complete.SlotShape

/-!
# Per-instruction invariants through spill rounds

`insertSpills_preserves`: a block-indexed instruction predicate `Q k` that holds on every block
of the original function, and that each `spillInstruction` of block `k` keeps on the code it
emits (`Pres (CodeP (Q k))`), holds on every block after `insertSpills`.

`spillInstruction_codeP` discharges that hypothesis for shape-level predicates: if `P` holds on
every `move`/`reload`/`spill` and on every instruction with the same `erase` as `x` (same
constructor and non-variable data; parallel moves are kept whole), then `spillInstruction` of
`x` keeps `CodeP P`. `eliminateDeadCode_preserves` is the analogue for dead-code elimination.
-/

namespace CompCert4Lean.Allocator.Complete.SpillPreserve

open CompCert4Lean.Allocator.Complete.XTLFixed
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete.LivenessSound (eliminateBlock)

/-- Every instruction emitted so far satisfies `P`. -/
def CodeP (P : XInstruction → Prop) (s : SpillState) : Prop := ∀ y ∈ s.code.toList, P y

theorem pres_forM_mem {σ α : Type} {I : σ → Prop} (f : α → StateT σ (Except String) PUnit) :
    ∀ L : List α, (∀ a ∈ L, Pres I (f a)) → Pres I (L.forM f)
  | [], _ => by simpa using pres_pure I PUnit.unit
  | a :: L, hf => by
      show Pres I (f a >>= fun _ => L.forM f)
      exact pres_bind (hf a List.mem_cons_self) fun _ =>
        pres_forM_mem f L fun b hb => hf b (List.mem_cons_of_mem _ hb)

/-! ## The traversal -/

/-- The blocks of `blocks` satisfy `Q` index-wise. -/
def BlocksQ (Q : Nat → XInstruction → Prop) (blocks : Array XBlock) : Prop :=
  ∀ k b, blocks[k]? = some b → ∀ y ∈ b.instructions, Q k y

theorem spillTraversal_preserves (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (Q : Nat → XInstruction → Prop)
    (hx : ∀ k b, original.blocks[k]? = some b → ∀ x ∈ b.instructions,
      Pres (CodeP (Q k)) (spillInstruction spilled maxAge x))
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r : Array XBlock × SpillState × IndexSet) (hb : BlocksQ Q blocks)
    (h : spillTraversal original spilled maxAge pending visited blocks state = .ok r) :
    BlocksQ Q r.1 := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  · cases h; exact hb
  · rename_i ih; exact ih r hb h
  · cases h
  case case4 visited blocks st0 index eqs pend hv block hblock st ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hrun
      obtain ⟨_, st'⟩ := p
      dsimp only at h
      have hst' : CodeP (Q index) st' := by
        have hp := pres_forM_mem (I := CodeP (Q index)) (spillStep spilled maxAge (touchesOutside block))
          block.instructions fun x hx' => pres_spillStep (fun _ h => h) (hx index block hblock x hx')
        rw [pres_unfold] at hp
        exact hp st (fun y hy => by simp [st] at hy) _ _ hrun
      have hb' : BlocksQ Q (blocks.set! index { block with instructions := st'.code.toList }) := by
        intro k b hk y hy
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hk
        split at hk
        · rename_i hki
          subst hki
          split at hk
          · cases hk; exact hst' y hy
          · cases hk
        · exact hb k b hk y hy
      have ih' := ih st' r hb'
      rw [LivenessSound.filterMap_attach_eq block.successors (fun successor =>
          match original.blocks[successor]? with
          | some next => if (next.predecessors.length == 1) = true then some (successor, st'.equations) else none
          | none => none) _ (fun x => by
            rcases x with ⟨x, _⟩; simp only [dite_eq_ite]; cases original.blocks[x]? <;> rfl)] at ih'
      exact ih' h

/-- **Spill rounds keep a per-instruction invariant.** -/
theorem insertSpills_preserves {original : XFunction} {spilled : IndexSet} {round : Nat}
    {g : XFunction} {n : Nat} (Q : Nat → XInstruction → Prop)
    (horig : BlocksQ Q original.blocks)
    (hx : ∀ maxAge k b, original.blocks[k]? = some b → ∀ x ∈ b.instructions,
      Pres (CodeP (Q k)) (spillInstruction spilled maxAge x))
    (h : insertSpills original spilled round = .ok (g, n)) : BlocksQ Q g.blocks := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨blocks, state, _⟩ := r
    cases h
    exact spillTraversal_preserves _ _ _ Q (hx _) _ _ _ _ _ horig hr

/-! ## The spill monad keeps `CodeP` -/

section
variable (P : XInstruction → Prop)

theorem codeP_modify (f : SpillState → SpillState) (hf : ∀ s, (f s).code = s.code) :
    Pres (CodeP P) (modify f : SpillM Unit) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq] at h
  cases h; unfold CodeP; rw [hf]; exact hs

theorem codeP_get : Pres (CodeP P) (get : SpillM SpillState) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, Except.pure,
    Except.ok.injEq] at h
  cases h; exact hs

theorem codeP_emitSpill {x : XInstruction} (hx : P x) : Pres (CodeP P) (emitSpill x) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [emitSpill, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run,
    pure, Except.pure, Except.ok.injEq] at h
  cases h
  intro y hy
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact hs y hy
  · exact hx

theorem codeP_killValue (v : Nat) : Pres (CodeP P) (killValue v) := codeP_modify P _ fun _ => rfl
theorem codeP_rememberValue (v t : Nat) : Pres (CodeP P) (rememberValue v t) :=
  codeP_modify P _ fun _ => rfl

theorem codeP_spillTemporary (v : Nat) : Pres (CodeP P) (spillTemporary v) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, Except.bind, Except.pure] at h
  cases hv : s.variables[v]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set] at h
      obtain ⟨_, rfl⟩ := h
      exact hs

/-- `P` holds on every helper instruction spilling emits. -/
def Helpers : Prop := ∀ a b, P (.move a b) ∧ P (.reload a b) ∧ P (.spill a b)

variable {P}

macro "codeP_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply codeP_killValue
  | with_reducible apply codeP_rememberValue
  | with_reducible apply codeP_spillTemporary
  | with_reducible apply codeP_get
  | (with_reducible apply codeP_modify; intro _; rfl)
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_map
  | with_reducible apply pres_bind
  | split))

theorem codeP_reloadValue (hh : Helpers P) (sp : IndexSet) (v : Nat) :
    Pres (CodeP P) (reloadValue sp v) := by
  unfold reloadValue
  repeat (first
    | (intro _)
    | (dsimp only)
    | (apply codeP_emitSpill; exact (hh _ _).2.1)
    | with_reducible apply codeP_rememberValue
    | with_reducible apply codeP_spillTemporary
    | with_reducible apply codeP_get
    | (with_reducible apply codeP_modify; intro _; rfl)
    | with_reducible apply pres_pure
    | with_reducible apply pres_bind
    | split)

theorem codeP_saveValue (sp : IndexSet) (v : Nat) : Pres (CodeP P) (saveValue sp v) := by
  unfold saveValue; codeP_tac

theorem codeP_reloadBuiltin (hh : Helpers P) (sp : IndexSet) :
    ∀ a, Pres (CodeP P) (reloadBuiltin sp a)
  | .BA x => by
      unfold reloadBuiltin; exact pres_bind (codeP_reloadValue hh ..) fun _ => pres_pure _ _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact pres_bind (codeP_reloadBuiltin hh sp h) fun _ =>
        pres_bind (codeP_reloadBuiltin hh sp l) fun _ => pres_pure _ _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact pres_bind (codeP_reloadBuiltin hh sp h) fun _ =>
        pres_bind (codeP_reloadBuiltin hh sp l) fun _ => pres_pure _ _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact pres_pure _ _

theorem codeP_saveBuiltin (sp : IndexSet) : ∀ a, Pres (CodeP P) (saveBuiltin sp a)
  | .BR x => by
      unfold saveBuiltin; exact pres_bind (codeP_saveValue ..) fun _ => pres_pure _ _
  | .BR_none => by unfold saveBuiltin; exact pres_pure _ _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact pres_bind (codeP_saveBuiltin sp h) fun _ =>
        pres_bind (codeP_saveBuiltin sp l) fun _ => pres_pure _ _

end

/-! ## Return values -/

/-- Every successful run of `m` returns a value satisfying `R`. -/
def RetA {α : Type} (m : SpillM α) (R : α → Prop) : Prop :=
  ∀ s a s', m.run s = .ok (a, s') → R a

theorem retA_pure {α : Type} {R : α → Prop} {a : α} (h : R a) : RetA (pure a : SpillM α) R := by
  intro s b s' hr
  simp only [StateT.run_pure] at hr
  cases hr; exact h

theorem retA_any {α : Type} (m : SpillM α) : RetA m (fun _ => True) := fun _ _ _ _ => trivial

theorem RetA.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {R1 : α → Prop} {R : β → Prop}
    (hm : RetA m R1) (hk : ∀ a, R1 a → RetA (k a) R) : RetA (m >>= k) R := by
  intro s b s' h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r => rw [hr] at h; exact hk r.1 (hm s r.1 r.2 hr) r.2 b s' h

theorem pres_bind_ret {α β : Type} {I : SpillState → Prop} {m : SpillM α} {k : α → SpillM β}
    {R : α → Prop} (hm : Pres I m) (hr : RetA m R) (hk : ∀ a, R a → Pres I (k a)) :
    Pres I (m >>= k) := by
  rw [pres_unfold] at hm ⊢
  intro s hs b s' h
  simp only [StateT.run_bind] at h
  cases hrun : StateT.run m s with
  | error e => rw [hrun] at h; cases h
  | ok r =>
      rw [hrun] at h
      have := hk r.1 (hr s r.1 r.2 hrun)
      rw [pres_unfold] at this
      exact this r.2 (hm s hs r.1 r.2 hrun) b s' h

/-- Code made of spills. -/
def Spills (l : List XInstruction) : Prop := ∀ y ∈ l, ∃ u w, y = .spill u w

theorem retA_saveValue (sp : IndexSet) (v : Nat) : RetA (saveValue sp v) (fun p => Spills p.2) := by
  unfold saveValue
  refine (retA_any _).bind fun _ _ => ?_
  split
  · exact retA_pure (by intro y hy; cases hy)
  · exact (retA_any _).bind fun _ _ => (retA_any _).bind fun _ _ =>
      retA_pure (by intro y hy; simp at hy; exact ⟨_, _, hy⟩)

theorem retA_saveBuiltin (sp : IndexSet) : ∀ a, RetA (saveBuiltin sp a) (fun p => Spills p.2)
  | .BR x => by
      unfold saveBuiltin
      exact (retA_saveValue sp x).bind fun p hp => retA_pure hp
  | .BR_none => by unfold saveBuiltin; exact retA_pure (by intro y hy; cases hy)
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact (retA_saveBuiltin sp h).bind fun p hp => (retA_saveBuiltin sp l).bind fun q hq =>
        retA_pure (fun y hy => (List.mem_append.mp hy).elim (hp y) (hq y))

theorem codeP_forM_spills {P : XInstruction → Prop} (hh : Helpers P) {l : List XInstruction}
    (hl : Spills l) : Pres (CodeP P) (l.forM emitSpill) :=
  pres_forM_mem _ l fun y hy => by
    obtain ⟨u, w, rfl⟩ := hl y hy
    exact codeP_emitSpill P (hh _ _).2.2

theorem codeP_save_bind {β : Type} {P : XInstruction → Prop} (sp : IndexSet) (v : Nat)
    {k : Nat × List XInstruction → SpillM β}
    (hk : ∀ a b, Spills b → Pres (CodeP P) (k (a, b))) : Pres (CodeP P) (saveValue sp v >>= k) :=
  pres_bind_ret (codeP_saveValue sp v) (retA_saveValue sp v) fun ⟨a, b⟩ h => hk a b h

theorem codeP_saveBuiltin_bind {β : Type} {P : XInstruction → Prop} (sp : IndexSet)
    (r : builtin_res Nat) {k : builtin_res Nat × List XInstruction → SpillM β}
    (hk : ∀ a b, Spills b → Pres (CodeP P) (k (a, b))) : Pres (CodeP P) (saveBuiltin sp r >>= k) :=
  pres_bind_ret (codeP_saveBuiltin sp r) (retA_saveBuiltin sp r) fun ⟨a, b⟩ h => hk a b h

/-! ## Shape-level predicates -/

/-- An instruction with its variables erased: the constructor and the data spilling never
renames. Parallel moves, returns and branches are kept whole. -/
def erase : XInstruction → XInstruction
  | .op o _ _ => .op o [] 0
  | .load c a _ _ => .load c a [] 0
  | .store c a _ _ => .store c a [] 0
  | .call sg _ args res => .call sg (.inl 0) args res
  | .tailcall sg _ args => .tailcall sg (.inl 0) args
  | .builtin e _ _ => .builtin e [] .BR_none
  | .cond c _ a b => .cond c [] a b
  | .jumptable _ t => .jumptable 0 t
  | .move _ _ => .move 0 0
  | .reload _ _ => .reload 0 0
  | .spill _ _ => .spill 0 0
  | x => x

/-- **`spillInstruction` emits helpers and instructions shaped like its input.** -/
theorem spillInstruction_codeP {P : XInstruction → Prop} (hh : Helpers P) (sp : IndexSet)
    (age : Nat) (x : XInstruction) (hx : ∀ y, erase y = erase x → P y) :
    Pres (CodeP P) (spillInstruction sp age x) := by
  unfold spillInstruction
  refine pres_bind (codeP_modify P _ fun _ => rfl) fun _ => ?_
  split
  all_goals repeat (first
    | (intro _)
    | (dsimp only)
    | (with_reducible apply codeP_save_bind; intro _ _ _)
    | (with_reducible apply codeP_saveBuiltin_bind; intro _ _ _)
    | (apply codeP_forM_spills hh; assumption)
    | (apply codeP_emitSpill; first
        | exact (hh _ _).1 | exact (hh _ _).2.1 | exact (hh _ _).2.2 | exact hx _ rfl)
    | with_reducible apply codeP_killValue
    | with_reducible apply codeP_rememberValue
    | with_reducible apply codeP_spillTemporary
    | (with_reducible apply pres_forM_mem; intro _ _)
    | (with_reducible apply pres_mapM; intro _)
    | exact codeP_reloadValue hh sp _
    | exact codeP_reloadBuiltin hh sp _
    | (with_reducible apply codeP_modify; intro _; rfl)
    | with_reducible apply pres_throw
    | with_reducible apply pres_pure
    | with_reducible apply pres_map
    | with_reducible apply pres_bind
    | split)


/-! ## Dead-code elimination -/

theorem mem_eliminateBlock (g : XFunction) (A : IndexSet) :
    ∀ (is : List XInstruction) (y : XInstruction), y ∈ eliminateBlock g is A →
      ∃ x ∈ is, ∃ A', y ∈ eliminateInstruction g x A'
  | [], y, h => by simp [eliminateBlock] at h
  | x :: is, y, h => by
      rw [SlotShape.eliminateBlock_cons] at h
      rcases List.mem_append.mp h with h | h
      · exact ⟨x, List.mem_cons_self, _, h⟩
      · obtain ⟨x', hx', A', h'⟩ := mem_eliminateBlock g A is y h
        exact ⟨x', List.mem_cons_of_mem _ hx', A', h'⟩

/-- **Dead-code elimination keeps a per-instruction invariant.** -/
theorem eliminateDeadCode_preserves (f : XFunction) (L : Liveness) (Q : Nat → XInstruction → Prop)
    (hx : ∀ k b, f.blocks[k]? = some b → ∀ x ∈ b.instructions, ∀ A,
      ∀ y ∈ eliminateInstruction f x A, Q k y) :
    BlocksQ Q (eliminateDeadCode f L).1.blocks := by
  intro k b hk y hy
  rw [LivenessSound.eliminateDeadCode_blocks] at hk
  cases hb : f.blocks[k]? with
  | none => rw [hb] at hk; cases hk
  | some b0 =>
      rw [hb] at hk; cases hk
      obtain ⟨x, hx', A', h⟩ := mem_eliminateBlock f _ _ y hy
      exact hx k b0 hb x hx' A' y h

/-- What `eliminateInstruction` keeps of `x`: `x` itself, or (for a parallel move) one move or
a parallel move of some of its pairs, with the same temporaries. -/
theorem eliminateInstruction_cases (f : XFunction) (x : XInstruction) (A : IndexSet)
    (y : XInstruction) (h : y ∈ eliminateInstruction f x A) :
    y = x ∨ erase y = erase x ∨
      ∃ ss ds it ft, x = .parmove ss ds it ft ∧
        ((∃ s d, (s, d) ∈ ss.zip ds ∧ y = .move s d) ∨
          ∃ pairs : List (Nat × Nat), pairs.Sublist (ss.zip ds) ∧
            y = .parmove (pairs.map Prod.fst) (pairs.map Prod.snd) it ft) := by
  cases x with
  | parmove ss ds it ft =>
      right; right
      refine ⟨ss, ds, it, ft, rfl, ?_⟩
      unfold eliminateInstruction at h
      dsimp only at h
      generalize hp : List.filter _ (ss.zip ds) = pairs at h
      split at h
      · cases h
      · rename_i s d
        simp at h; subst h
        refine .inl ⟨s, d, ?_, rfl⟩
        exact (List.mem_filter.mp (hp ▸ List.mem_singleton_self (s, d))).1
      · simp at h; subst h
        exact .inr ⟨_, hp ▸ List.filter_sublist, rfl⟩
  | builtin e args r =>
      cases e <;> simp [eliminateInstruction] at h <;>
        first | exact .inl h | (subst h; right; left; rfl)
  | _ =>
      simp [eliminateInstruction] at h
      first | exact .inl h | exact .inl h.2 | (split at h <;> simp at h <;> first | exact .inl h | exact .inl h.2)

end CompCert4Lean.Allocator.Complete.SpillPreserve
