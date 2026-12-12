import CompCert4Lean.Allocator.MemberOrigin

set_option autoImplicit false

/-!
# Members of a spill round are not stack-only

`buildInterference` marks a node stack-only when a move joins it to a stack-fixed variable
(`stackOnly_origin`). The members of the degenerate set (unspillable, unfixed nodes) are fresh
temporaries of the round or scratches of original parallel moves (`MemberOrigin.unsp_origin`).
A scratch sits on no move (`MemberOrigin.f_others`). A fresh temporary sits on a move only as
the destination of the two-address expansion `.move first temp`, whose source is a constrained
argument of an original operation: a range root or a machine register, never stack-fixed.
-/

namespace CompCert4Lean.Allocator.MemberClass

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Provenance
open Common.AST Backend.Locations X86.Machregs

/-! ## Where stack-only marks come from -/

/-- `x` is marked stack-only in `graph`. -/
def SO (graph : Interference) (x : Nat) : Prop := (graph.costs[x]?.getD {}).stackOnly = true

theorem charge_step_so (graph : Interference) (i amount accesses : Nat) (unspillable stackOnly : Bool)
    (x : Nat)
    (h : SO ({ graph with
      present := graph.present.insert i
      costs := graph.costs.set! i {
        amount := (graph.costs[i]?.getD {}).amount + amount
        accesses := (graph.costs[i]?.getD {}).accesses + accesses
        unspillable := (graph.costs[i]?.getD {}).unspillable || unspillable
        stackOnly := (graph.costs[i]?.getD {}).stackOnly || stackOnly } } : Interference) x) :
    SO graph x ∨ (stackOnly = true ∧ x = i) := by
  unfold SO at h ⊢
  dsimp only at h
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  by_cases hix : i = x
  · subst hix
    by_cases hlt : i < graph.costs.size
    · simp only [hlt, ↓reduceIte, Option.getD_some, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h, rfl⟩
    · simp [hlt] at h
  · simp only [hix, ↓reduceIte] at h; exact .inl h

theorem charge_back_so (l : List Nat) (amount accesses : Nat) (unspillable stackOnly : Bool) :
    ∀ (graph : Interference) (x : Nat),
      SO (charge l amount accesses unspillable stackOnly graph) x →
      SO graph x ∨ (stackOnly = true ∧ x ∈ l) := by
  induction l with
  | nil => intro graph x h; exact .inl h
  | cons i rest ih =>
      intro graph x h
      unfold charge at h
      simp only [List.foldl_cons] at h
      rcases ih _ x h with h | ⟨hu, hx⟩
      · rcases charge_step_so graph i amount accesses unspillable stackOnly x h with h | ⟨hu, rfl⟩
        · exact .inl h
        · exact .inr ⟨hu, by simp⟩
      · exact .inr ⟨hu, by simp [hx]⟩

/-- `x` is the other end of a move from or to a stack-fixed variable. -/
def StackEnd (f : XFunction) (ins : XInstruction) (x : Nat) : Prop :=
  ∃ a d, ins = .move a d ∧ ((fixedStack f a = true ∧ x = d) ∨ (fixedStack f d = true ∧ x = a))

theorem instructionCosts_back_so (f : XFunction) (ins : XInstruction) (graph : Interference)
    (x : Nat) (h : SO (instructionCosts f ins graph) x) : SO graph x ∨ StackEnd f ins x := by
  have nf : ∀ (l : List Nat) (a b : Nat) (u : Bool) (g : Interference),
      SO (charge l a b u false g) x → SO g x := by
    intro l a b u g h
    rcases charge_back_so _ _ _ _ _ _ x h with h | ⟨h, _⟩
    · exact h
    · cases h
  cases ins with
  | move s d =>
      simp only [instructionCosts] at h
      split at h
      · rename_i hs
        rcases charge_back_so _ _ _ _ _ _ x h with h | ⟨-, hx⟩
        · exact .inl h
        · exact .inr ⟨s, d, rfl, .inl ⟨hs, by simpa using hx⟩⟩
      · split at h
        · rename_i _ hd
          rcases charge_back_so _ _ _ _ _ _ x h with h | ⟨-, hx⟩
          · exact .inl h
          · exact .inr ⟨s, d, rfl, .inr ⟨hd, by simpa using hx⟩⟩
        · exact .inl (nf _ _ _ _ _ h)
  | reload s d => exact .inl (nf _ _ _ _ _ (nf _ _ _ _ _ h))
  | spill s d => exact .inl (nf _ _ _ _ _ (nf _ _ _ _ _ h))
  | parmove srcs ds it ft => exact .inl (nf _ _ _ _ _ (nf _ _ _ _ _ h))
  | op _ _ _ => exact .inl (nf _ _ _ _ _ h)
  | load _ _ _ _ => exact .inl (nf _ _ _ _ _ h)
  | store _ _ _ _ => exact .inl (nf _ _ _ _ _ h)
  | call _ _ _ _ => exact .inl (nf _ _ _ _ _ h)
  | tailcall _ _ _ => exact .inl (nf _ _ _ _ _ h)
  | cond _ _ _ _ => exact .inl (nf _ _ _ _ _ h)
  | jumptable _ _ => exact .inl (nf _ _ _ _ _ h)
  | branch _ => exact .inl h
  | ret _ => exact .inl h
  | builtin ext args res =>
      cases ext
      all_goals simp only [instructionCosts] at h
      all_goals first | exact .inl (nf _ _ _ _ _ h) | exact .inl h

/-- Every stack-only mark is the other end of a move from or to a stack-fixed variable. -/
def OriginSO (f : XFunction) (g : Interference) : Prop :=
  ∀ x, SO g x → ∃ block ∈ f.blocks.toList, ∃ ins ∈ block.instructions, StackEnd f ins x

theorem blockFold_originSO (cfg : Config.CompilerConfig) (f : XFunction) (l : List XInstruction)
    (hl : ∀ ins ∈ l, ∃ block ∈ f.blocks.toList, ins ∈ block.instructions)
    (init : IndexSet × Interference) (h : OriginSO f init.2) :
    OriginSO f (l.foldr (fun instruction (live, graph) =>
      (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) init).2 := by
  induction l with
  | nil => exact h
  | cons ins rest ih =>
      have ih := ih (fun i hi => hl i (by simp [hi]))
      simp only [List.foldr_cons]
      intro x hx
      unfold SO at hx
      rw [instructionInterference_costs] at hx
      rcases instructionCosts_back_so f ins _ x hx with hx | hx
      · exact ih x hx
      · obtain ⟨block, hb, hins⟩ := hl ins (by simp)
        exact ⟨block, hb, ins, hins, hx⟩

/-- **A node marked stack-only is the other end of a move from or to a stack-fixed variable.** -/
theorem stackOnly_origin (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    (x : Nat) (hx : SO (buildInterference cfg f L) x) :
    ∃ block ∈ f.blocks.toList, ∃ ins ∈ block.instructions, StackEnd f ins x := by
  unfold buildInterference at hx
  simp only [Id.run_bind] at hx
  unfold SO at hx
  change ((graphDestroyed _ _ _).costs[x]?.getD {}).stackOnly = true at hx
  rw [graphDestroyed_costs, Std.Legacy.Range.forIn_eq_forIn_range'] at hx
  have key : ∀ (l : List Nat) (g : Interference), OriginSO f g →
      OriginSO f (Id.run (forIn l g fun index __s =>
        match f.blocks[index]? with
        | some block =>
          pure (ForInStep.yield (List.foldr
            (fun instruction x =>
              (liveBefore f instruction x.fst, instructionInterference cfg f instruction x.fst x.snd))
            (L.after[index]?.getD ∅, __s) block.instructions).snd)
        | _ => pure (ForInStep.yield __s))) := by
    intro l
    induction l with
    | nil => intro g h; exact h
    | cons j rest ih =>
      intro g hg
      rw [List.forIn_cons]
      cases hb : f.blocks[j]? with
      | none => exact ih g hg
      | some block =>
          refine ih _ (blockFold_originSO cfg f block.instructions (fun ins hins => ⟨block, ?_, hins⟩)
            (L.after[j]?.getD ∅, g) hg)
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  refine key _ _ ?_ x hx
  intro y hy
  unfold SO at hy
  simp only [Array.getElem?_replicate] at hy
  split at hy <;> simp at hy

end CompCert4Lean.Allocator.MemberClass
