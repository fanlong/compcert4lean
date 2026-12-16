import CompCert4Lean.Allocator.Complete.ProvenanceProof

/-!
# Where unspillable marks come from (U)

`buildInterference_unsp_origin`: a node marked unspillable in `buildInterference cfg f L` is a
register temporary of some instruction of `f`: a reload destination, a spill source, or a
parallel move's integer or float scratch temporary. It is the converse of
`Provenance.buildInterference_unsp`.
-/

namespace CompCert4Lean.Allocator.Complete.UnspillableOrigin

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Provenance
open Common.AST Backend.Locations X86.Machregs

theorem charge_step (graph : Interference) (i amount accesses : Nat) (unspillable stackOnly : Bool)
    (x : Nat)
    (h : Unsp ({ graph with
      present := graph.present.insert i
      costs := graph.costs.set! i {
        amount := (graph.costs[i]?.getD {}).amount + amount
        accesses := (graph.costs[i]?.getD {}).accesses + accesses
        unspillable := (graph.costs[i]?.getD {}).unspillable || unspillable
        stackOnly := (graph.costs[i]?.getD {}).stackOnly || stackOnly } } : Interference) x) :
    Unsp graph x ∨ (unspillable = true ∧ x = i) := by
  unfold Unsp at h ⊢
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

theorem charge_back (l : List Nat) (amount accesses : Nat) (unspillable stackOnly : Bool) :
    ∀ (graph : Interference) (x : Nat),
      Unsp (charge l amount accesses unspillable stackOnly graph) x →
      Unsp graph x ∨ (unspillable = true ∧ x ∈ l) := by
  induction l with
  | nil => intro graph x h; exact .inl h
  | cons i rest ih =>
      intro graph x h
      unfold charge at h
      simp only [List.foldl_cons] at h
      rcases ih _ x h with h | ⟨hu, hx⟩
      · rcases charge_step graph i amount accesses unspillable stackOnly x h with h | ⟨hu, rfl⟩
        · exact .inl h
        · exact .inr ⟨hu, by simp⟩
      · exact .inr ⟨hu, by simp [hx]⟩

theorem instructionCosts_back (f : XFunction) (ins : XInstruction) (graph : Interference) (x : Nat)
    (h : Unsp (instructionCosts f ins graph) x) : Unsp graph x ∨ x ∈ registerTemps ins := by
  have two : ∀ (l1 l2 : List Nat) (a1 b1 a2 b2 : Nat) (s1 s2 : Bool),
      Unsp (charge l2 a2 b2 false s2 (charge l1 a1 b1 false s1 graph)) x → Unsp graph x := by
    intro l1 l2 a1 b1 a2 b2 s1 s2 h
    rcases charge_back _ _ _ _ _ _ x h with h | ⟨h, _⟩
    · rcases charge_back _ _ _ _ _ _ x h with h | ⟨h, _⟩
      · exact h
      · cases h
    · cases h
  have one : ∀ (l : List Nat) (a b : Nat) (st : Bool),
      Unsp (charge l a b false st graph) x → Unsp graph x := by
    intro l a b st h
    rcases charge_back _ _ _ _ _ _ x h with h | ⟨h, _⟩
    · exact h
    · cases h
  have tmp : ∀ (l1 l2 : List Nat) (a1 b1 a2 b2 : Nat),
      Unsp (charge l2 a2 b2 true false (charge l1 a1 b1 false false graph)) x →
        Unsp graph x ∨ x ∈ l2 := by
    intro l1 l2 a1 b1 a2 b2 h
    rcases charge_back _ _ _ _ _ _ x h with h | ⟨_, hx⟩
    · rcases charge_back _ _ _ _ _ _ x h with h | ⟨h, _⟩
      · exact .inl h
      · cases h
    · exact .inr hx
  cases ins with
  | reload s d => exact tmp _ _ _ _ _ _ h
  | spill s d => exact tmp _ _ _ _ _ _ h
  | parmove srcs ds it ft => exact tmp _ _ _ _ _ _ h
  | move s d =>
      simp only [instructionCosts] at h
      split at h
      · exact .inl (one _ _ _ _ h)
      · split at h
        · exact .inl (one _ _ _ _ h)
        · exact .inl (one _ _ _ _ h)
  | op _ _ _ => exact .inl (one _ _ _ _ h)
  | load _ _ _ _ => exact .inl (one _ _ _ _ h)
  | store _ _ _ _ => exact .inl (one _ _ _ _ h)
  | call _ _ _ _ => exact .inl (one _ _ _ _ h)
  | tailcall _ _ _ => exact .inl (one _ _ _ _ h)
  | cond _ _ _ _ => exact .inl (one _ _ _ _ h)
  | jumptable _ _ => exact .inl (one _ _ _ _ h)
  | branch _ => exact .inl h
  | ret _ => exact .inl h
  | builtin ext args res =>
      cases ext
      all_goals simp only [instructionCosts] at h
      all_goals first | exact .inl (one _ _ _ _ h) | exact .inl h

/-- Every unspillable mark is a register temporary of `f`. -/
def Origin (f : XFunction) (g : Interference) : Prop := ∀ x, Unsp g x → IsRegisterTemp f x

theorem blockFold_origin (cfg : Config.CompilerConfig) (f : XFunction) (l : List XInstruction)
    (hl : ∀ ins ∈ l, ∃ block ∈ f.blocks.toList, ins ∈ block.instructions)
    (init : IndexSet × Interference) (h : Origin f init.2) :
    Origin f (l.foldr (fun instruction (live, graph) =>
      (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) init).2 := by
  induction l with
  | nil => exact h
  | cons ins rest ih =>
      have ih := ih (fun i hi => hl i (by simp [hi]))
      simp only [List.foldr_cons]
      intro x hx
      unfold Unsp at hx
      rw [instructionInterference_costs] at hx
      rcases instructionCosts_back f ins _ x hx with hx | hx
      · exact ih x hx
      · obtain ⟨block, hb, hins⟩ := hl ins (by simp)
        exact ⟨block, hb, ins, hins, hx⟩

/-- **U.** A node marked unspillable in the interference graph is a register temporary. -/
theorem buildInterference_unsp_origin (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    (x : Nat) (hx : Unsp (buildInterference cfg f L) x) : IsRegisterTemp f x := by
  unfold buildInterference at hx
  simp only [Id.run_bind] at hx
  unfold Unsp at hx
  change ((graphDestroyed _ _ _).costs[x]?.getD {}).unspillable = true at hx
  rw [graphDestroyed_costs, Std.Legacy.Range.forIn_eq_forIn_range'] at hx
  have key : ∀ (l : List Nat) (g : Interference), Origin f g →
      Origin f (Id.run (forIn l g fun index __s =>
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
          refine ih _ (blockFold_origin cfg f block.instructions (fun ins hins => ⟨block, ?_, hins⟩)
            (L.after[j]?.getD ∅, g) hg)
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  refine key _ _ ?_ x hx
  intro y hy
  unfold Unsp at hy
  simp only [Array.getElem?_replicate] at hy
  split at hy <;> simp at hy

end CompCert4Lean.Allocator.Complete.UnspillableOrigin
