import CompCert4Lean.Allocator.Complete.SpillIncoming
import CompCert4Lean.Allocator.Complete.ShapeMatching

set_option autoImplicit false

/-!
# A spill round with nothing spilled returns the original function

With an empty spilled set, `spillInstruction` emits the instruction itself and creates no
variable (`spill_empty`), so `insertSpills original {} round` rewrites every block to itself and
keeps the variable table: it returns `original` (`insertSpills_empty`). Round 0 of the spill loop
colors `original` directly, so this transfers spill-round results to it.
-/

namespace CompCert4Lean.Allocator.Complete.SpillEmpty

open CompCert4Lean CompCert4Lean.Allocator.Complete CompCert4Lean.Common.AST

/-- Every successful run of `m` returns `a0`, appends `out` to the code and keeps the
variables. -/
def W {α : Type} (m : SpillM α) (a0 : α) (out : List XInstruction) : Prop :=
  ∀ s a s', m.run s = .ok (a, s') →
    a = a0 ∧ s'.code.toList = s.code.toList ++ out ∧ s'.variables = s.variables

namespace W
variable {α β : Type}

theorem out {m : SpillM α} {a0 : α} {o o' : List XInstruction} (h : W m a0 o) (e : o = o') :
    W m a0 o' := e ▸ h

theorem pure (a : α) : W (Pure.pure a : SpillM α) a [] := by
  intro s b s' h
  simp only [StateT.run_pure] at h
  cases h
  exact ⟨rfl, by simp, rfl⟩

theorem bind {m : SpillM α} {f : α → SpillM β} {a0 : α} {b0 : β} {o1 o2 o : List XInstruction}
    (h1 : W m a0 o1) (h2 : W (f a0) b0 o2) (he : o1 ++ o2 = o := by first | rfl | simp) :
    W (m >>= f) b0 o := by
  subst he
  intro s b s'' h
  simp only [StateT.run_bind] at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok r =>
      obtain ⟨a, s'⟩ := r
      rw [hm] at h
      obtain ⟨rfl, c1, v1⟩ := h1 s a s' hm
      obtain ⟨rfl, c2, v2⟩ := h2 s' b s'' h
      exact ⟨rfl, by rw [c2, c1, List.append_assoc], v2.trans v1⟩

theorem modify (f : SpillState → SpillState)
    (hf : ∀ s, (f s).code = s.code ∧ (f s).variables = s.variables) :
    W (modify f : SpillM Unit) () [] := by
  intro s b s' h
  simp only [StateT.run_modify, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, by rw [(hf s).1]; simp, (hf s).2⟩

theorem emit (x : XInstruction) : W (emitSpill x) () [x] := by
  intro s b s' h
  simp only [emitSpill, StateT.run_modify, Pure.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, by simp, rfl⟩

theorem kill (v : Nat) : W (killValue v) () [] := modify _ fun _ => ⟨rfl, rfl⟩

theorem eqs (f : List Equation → List Equation) :
    W (StateT.modifyGet fun s : SpillState => (PUnit.unit, { s with equations := f s.equations }) :
      SpillM PUnit) () [] := modify _ fun _ => ⟨rfl, rfl⟩

theorem forM_kill : ∀ l : List Nat, W (l.forM killValue) () []
  | [] => pure ()
  | v :: l => bind (kill v) (forM_kill l)

theorem map {m : SpillM α} {a0 : α} {o : List XInstruction} (g : α → β) (h : W m a0 o) :
    W (g <$> m) (g a0) o := by
  intro s b s' hr
  simp only [Functor.map, StateT.map, StateT.run] at hr
  cases hp : m s with
  | error e => rw [hp] at hr; cases hr
  | ok p =>
    rw [hp] at hr
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, h3⟩ := h s p.1 p.2 hp
    exact ⟨by rw [h1], h2, h3⟩

end W

theorem reloadValue_empty (v : Nat) : W (reloadValue {} v) v [] := by
  unfold reloadValue; simp only [Std.TreeSet.contains_emptyc, Bool.not_false, ite_true]
  exact W.pure v

theorem reloads_empty : ∀ l : List Nat, W (l.mapM (reloadValue {})) l []
  | [] => W.pure _
  | v :: l => by
      rw [List.mapM_cons]
      exact (reloadValue_empty v).bind ((reloads_empty l).bind (W.pure _))

theorem reloadBuiltin_empty : ∀ a : builtin_arg Nat, W (reloadBuiltin {} a) a []
  | .BA v => by
      unfold reloadBuiltin; exact (reloadValue_empty v).bind (W.pure _)
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact (reloadBuiltin_empty h).bind ((reloadBuiltin_empty l).bind (W.pure _))
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact (reloadBuiltin_empty h).bind ((reloadBuiltin_empty l).bind (W.pure _))
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin; exact W.pure _

theorem reloadBuiltins_empty : ∀ l : List (builtin_arg Nat), W (l.mapM (reloadBuiltin {})) l []
  | [] => W.pure _
  | a :: l => by
      rw [List.mapM_cons]
      exact (reloadBuiltin_empty a).bind ((reloadBuiltins_empty l).bind (W.pure _))

theorem saveValue_empty (v : Nat) : W (saveValue {} v) (v, []) [] := by
  unfold saveValue
  simp only [Std.TreeSet.contains_emptyc, Bool.not_false, ite_true]
  exact (W.kill v).bind (W.pure _)

theorem saveBuiltin_empty : ∀ r : builtin_res Nat, W (saveBuiltin {} r) (r, []) []
  | .BR v => by
      unfold saveBuiltin; exact (saveValue_empty v).bind (W.pure _)
  | .BR_none => by unfold saveBuiltin; exact W.pure _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact (saveBuiltin_empty h).bind ((saveBuiltin_empty l).bind (W.pure _))

theorem clr : W (modify fun state : SpillState => { state with equations := [] } : SpillM Unit) () [] :=
  W.modify _ fun _ => ⟨rfl, rfl⟩

theorem forM_emit_nil : W (([] : List XInstruction).forM emitSpill) () [] := W.pure _

theorem spill_empty (age : Nat) (x : XInstruction) (hx : ∀ v t, x ≠ .reload v t)
    (hx' : ∀ t v, x ≠ .spill t v) : W (spillInstruction {} age x) () [x] := by
  unfold spillInstruction
  refine W.bind (W.modify _ fun _ => ⟨rfl, rfl⟩) ?_
  cases x with
  | move a d =>
      dsimp only
      split
      · exact clr.bind ((W.emit _).bind clr)
      split
      · next h => simp at h
      · exact (W.emit _).bind (W.kill _)
  | reload v t => exact absurd rfl (hx v t)
  | spill t v => exact absurd rfl (hx' t v)
  | parmove ss ds it ft => exact (W.emit _).bind (W.forM_kill ds)
  | op o args r =>
      dsimp only
      split
      · rename_i first rest _
        split
        · exact (reloads_empty rest).bind ((W.emit _).bind (W.kill r))
        all_goals next h1 h2 => simp at h1 h2
      · exact (reloads_empty _).bind ((saveValue_empty r).bind ((W.emit _).bind forM_emit_nil))
  | load c a args d =>
      exact (reloads_empty args).bind ((saveValue_empty d).bind ((W.emit _).bind forM_emit_nil))
  | store c a args src =>
      exact (reloads_empty args).bind ((reloadValue_empty src).bind (W.emit _))
  | call sg tgt args res =>
      dsimp only
      refine clr.bind ?_
      split
      · rename_i v
        exact (W.map Sum.inl (reloadValue_empty v)).bind ((W.emit _).bind clr)
      · exact (W.pure _).bind ((W.emit _).bind clr)
  | tailcall sg tgt args =>
      dsimp only
      refine clr.bind ?_
      split
      · rename_i v
        exact (W.map Sum.inl (reloadValue_empty v)).bind ((W.emit _).bind clr)
      · exact (W.pure _).bind ((W.emit _).bind clr)
  | builtin e args res =>
      cases e
      all_goals dsimp only
      all_goals first
        | exact (saveBuiltin_empty res).bind ((W.emit _).bind forM_emit_nil)
        | exact (W.forM_kill _).bind ((saveBuiltin_empty res).bind ((W.emit _).bind forM_emit_nil))
        | exact (reloadBuiltins_empty args).bind ((saveBuiltin_empty res).bind
            ((W.emit _).bind (forM_emit_nil.bind (W.pure _))))
        | exact clr.bind ((reloadBuiltins_empty args).bind ((saveBuiltin_empty res).bind
            ((W.emit _).bind (forM_emit_nil.bind clr))))
        | skip
  | branch _ => exact W.emit _
  | cond c args a b => exact (reloads_empty args).bind (W.emit _)
  | jumptable v tbl => exact (reloadValue_empty v).bind (W.emit _)
  | ret args => exact (W.emit _).bind clr


theorem step_empty (age : Nat) (b : Bool) (x : XInstruction) (hx : ∀ v t, x ≠ .reload v t)
    (hx' : ∀ t v, x ≠ .spill t v) : W (spillStep {} age b x) () [x] := by
  unfold spillStep
  split
  · exact clr.bind ((spill_empty age x hx hx').bind clr)
  · exact spill_empty age x hx hx'

theorem forM_empty (age : Nat) (b : Bool) :
    ∀ l : List XInstruction, (∀ x ∈ l, isSpillCode x = false) →
      W (l.forM (spillStep {} age b)) () l
  | [], _ => W.pure _
  | x :: l, h => by
      have hx := h x List.mem_cons_self
      refine (step_empty age b x (fun v t e => ?_) (fun t v e => ?_)).bind
        (forM_empty age b l fun y hy => h y (List.mem_cons_of_mem _ hy))
      · subst e; cases hx
      · subst e; cases hx

/-- **A spill round with nothing spilled returns the original function.** -/
theorem insertSpills_empty {O F : XFunction} {round n : Nat} (hpred : LivenessSound.PredWF O)
    (hno : NoSpillCode O) (h : insertSpills O {} round = .ok (F, n)) : F = O := by
  have hblk : ∀ (j : Nat) (b0 : XBlock), O.blocks[j]? = some b0 → ∀ (s0 s1 : SpillState),
      (b0.instructions.forM (spillStep {} (SpillTraversal.roundAge round) (touchesOutside b0))).run
        s0 = .ok ((), s1) →
      s1.code.toList = s0.code.toList ++ b0.instructions ∧ s1.variables = s0.variables :=
    fun j b0 hb0 s0 s1 hr =>
      (forM_empty _ _ b0.instructions (hno b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0)))
        s0 () s1 hr).2
  -- The variables.
  obtain ⟨fin, hgv, hfin, -⟩ := SpillTraversal.insertSpills_runs (original := O)
    (step := fun H _ => H) (close := fun _ H => H) (I := fun _ _ _ => True)
    (S := fun s => s.variables = O.variables) (R := fun _ _ => True) round hpred
    (fun _ _ => trivial) (fun s E hs => hs) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ h => h)
    (fun j b hb s0 s1 _ hS0 _ _ hrun => ⟨(hblk j b hb s0 s1 hrun).2.trans hS0, trivial, trivial⟩)
    rfl h
  -- The blocks.
  have hcfg := LivenessSound.sameCFG_insertSpills O {} round F n h
  obtain ⟨rec, hsz, hall⟩ := SpillIncoming.insertSpills_incomingP (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ => trivial) hpred h
  have hblocks : F.blocks = O.blocks := by
    apply Array.ext_getElem?
    intro j
    have hc := hcfg j
    cases hb0 : O.blocks[j]? with
    | none =>
        rw [hb0] at hc
        cases hF : F.blocks[j]? with
        | none => rfl
        | some b => rw [hF] at hc; cases hc
    | some b0 =>
        have hj : j < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
        obtain ⟨⟨b0', b, hb0', hb, hc0, hrun, hcode, -⟩, -, -⟩ := hall j hj
        rw [hb0] at hb0'; cases hb0'
        rw [hb, hb0] at hc
        simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape,
          Prod.mk.injEq] at hc
        obtain ⟨h1, h2, h3⟩ := hc
        have hi : b.instructions = b0.instructions := by
          rw [hcode, (hblk j b0 hb0 _ _ hrun).1, hc0]; simp
        rw [hb]
        cases b; cases b0
        simp_all
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  simp only at hblocks hgv ⊢
  rw [hblocks, hgv, hfin]

end CompCert4Lean.Allocator.Complete.SpillEmpty
