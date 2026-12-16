import CompCert4Lean.Allocator.Complete.MemberOrigin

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

namespace CompCert4Lean.Allocator.Complete.MemberClass

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Provenance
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

/-! ## Moves of a spill round -/

/-- A move's source is original, and its destination is original or its source satisfies `OK`. -/
def MVq (V0 : Nat) (OK : Nat → Prop) (y : XInstruction) : Prop :=
  ∀ a d, y = .move a d → a < V0 ∧ (d < V0 ∨ OK a)

/-- What `pr_spill_mv` asks of an original instruction: original variables, and `OK` for the
first argument of a two-address operation whose result differs from it. -/
def OrigI (V0 : Nat) (OK : Nat → Prop) (x : XInstruction) : Prop :=
  (∀ v ∈ instrVars x, v < V0) ∧
    ∀ o first rest r, x = .op o (first :: rest) r → twoAddress o = true → first ≠ r → OK first

section MV
open IncomingProof
variable {V0 : Nat} {OK : Nat → Prop}

theorem pr_spill_mv (sp : IndexSet) (age : Nat) (x : XInstruction) (hx : OrigI V0 OK x) :
    PR (fun _ => True) 0 (MVq V0 OK) (spillInstruction sp age x) (fun _ => True) := by
  have hG : ∀ v, 0 ≤ v → (fun _ : Nat => True) v := fun _ _ => trivial
  have hR : ∀ v t, MVq V0 OK (.reload v t) := fun _ _ _ _ h => by cases h
  have hS : ∀ t v, MVq V0 OK (.spill t v) := fun _ _ _ _ h => by cases h
  unfold spillInstruction
  refine PR.seq (pr_trim 3 age) ?_
  cases x with
  | move a d =>
      have hm : MVq V0 OK (.move a d) := fun a' d' h => by
        cases h; exact ⟨hx.1 _ (by simp [instrVars]), .inl (hx.1 _ (by simp [instrVars]))⟩
      dsimp only
      split
      · exact PR.seq pr_clear (PR.seq (pr_emitSpill hm) pr_clear)
      split
      · exact (pr_reloadValue hG sp a fun t _ => hR a t).bind fun t _ =>
          PR.seq (pr_emitSpill (hS _ _)) (PR.seq (pr_killValue d) (pr_rememberValue trivial))
      · exact PR.seq (pr_emitSpill hm) (pr_killValue d)
  | reload _ _ => exact PR.throw _ _
  | spill _ _ => exact PR.throw _ _
  | parmove ss ds it ft =>
      exact PR.seq (pr_emitSpill fun _ _ h => by cases h) (pr_forM_kill ds)
  | op o args r =>
      have hop : ∀ a b, MVq V0 OK (.op o a b) := fun _ _ _ _ h => by cases h
      dsimp only
      split
      · rename_i first rest htw
        have hf : first < V0 := hx.1 first (by simp [instrVars])
        have hr : r < V0 := hx.1 r (by simp [instrVars])
        have hqr : ∀ v ∈ rest, ∀ t, (fun _ : Nat => True) t → MVq V0 OK (.reload v t) :=
          fun v _ t _ => hR v t
        split
        · exact (pr_reloads hG sp rest hqr).bind fun _ _ =>
            PR.seq (pr_emitSpill (hop _ _)) (pr_killValue r)
        · rename_i hsr hsf
          have hne : first ≠ r := fun h => by rw [h] at hsf; rw [hsf] at hsr; cases hsr
          have hok : OK first := hx.2 o first rest r rfl (by simpa using htw) hne
          exact (pr_spillTemporary hG r).bind fun t _ => (pr_reloads hG sp rest hqr).bind
            fun _ _ => PR.seq (pr_emitSpill fun a d h => by cases h; exact ⟨hf, .inr hok⟩)
              (PR.seq (pr_emitSpill (hop _ _))
              (PR.seq (pr_emitSpill (hS _ _)) (PR.seq (pr_killValue r) (pr_rememberValue trivial))))
        · exact PR.seq (pr_killValue r) (PR.seq (pr_rememberValue trivial)
            (PR.seq (pr_emitSpill fun a d h => by cases h; exact ⟨hf, .inl hr⟩)
            ((pr_reloads hG sp rest hqr).bind fun _ _ =>
              PR.seq (pr_emitSpill (hop _ _)) (pr_killValue r))))
        · exact (pr_spillTemporary hG r).bind fun t _ => PR.seq (pr_rememberValue trivial)
            (PR.seq (pr_emitSpill (hR _ _)) ((pr_reloads hG sp rest hqr).bind fun _ _ =>
              PR.seq (pr_emitSpill (hop _ _)) (PR.seq (pr_emitSpill (hS _ _))
                (PR.seq (pr_killValue r) (PR.seq (pr_killValue t) (pr_rememberValue trivial))))))
      · exact (pr_reloads hG sp _ fun v _ t _ => hR v t).bind fun _ _ =>
          (pr_saveValue hG sp r).bind fun p hp => by
            obtain ⟨r', after⟩ := p
            exact PR.seq (pr_emitSpill (hop _ _)) (pr_forM_emit _ fun y hy => by
              obtain ⟨t, -, rfl⟩ := hp.2 y hy; exact hS _ _)
  | load c a args d =>
      exact (pr_reloads hG sp _ fun v _ t _ => hR v t).bind fun _ _ =>
        (pr_saveValue hG sp d).bind fun p hp => by
          obtain ⟨d', after⟩ := p
          exact PR.seq (pr_emitSpill fun _ _ h => by cases h) (pr_forM_emit _ fun y hy => by
            obtain ⟨t, -, rfl⟩ := hp.2 y hy; exact hS _ _)
  | store c a args src =>
      exact (pr_reloads hG sp _ fun v _ t _ => hR v t).bind fun _ _ =>
        (pr_reloadValue hG sp src fun t _ => hR src t).bind fun _ _ =>
          pr_emitSpill fun _ _ h => by cases h
  | call sg tgt args res =>
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        exact (PR.map Sum.inl (pr_reloadValue hG sp v fun t _ => hR v t)).bind fun _ _ =>
          PR.seq (pr_emitSpill fun _ _ h => by cases h) pr_clear
      · exact (PR.pure (R := fun _ => True) trivial).bind fun _ _ =>
          PR.seq (pr_emitSpill fun _ _ h => by cases h) pr_clear
  | tailcall sg tgt args =>
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        exact (PR.map Sum.inl (pr_reloadValue hG sp v fun t _ => hR v t)).bind fun _ _ =>
          PR.seq (pr_emitSpill fun _ _ h => by cases h) pr_clear
      · exact (PR.pure (R := fun _ => True) trivial).bind fun _ _ =>
          PR.seq (pr_emitSpill fun _ _ h => by cases h) pr_clear
  | builtin e args res =>
      have hsave : ∀ (args' : List (builtin_arg Nat)) (k : SpillM Unit),
          PR (fun _ => True) 0 (MVq V0 OK) k (fun _ => True) →
          PR (fun _ => True) 0 (MVq V0 OK)
            (saveBuiltin sp res >>= fun p =>
              emitSpill (.builtin e args' p.1) >>= fun _ =>
                p.2.forM emitSpill >>= fun _ => k) (fun _ => True) := by
        intro args' k hk
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        exact PR.seq (pr_emitSpill fun _ _ h => by cases h) (PR.seq (pr_forM_emit _ fun y hy => by
          obtain ⟨t, u, -, -, rfl⟩ := hp.2 y hy; exact hS _ _) hk)
      have hsave2 : ∀ (args' : List (builtin_arg Nat)),
          PR (fun _ => True) 0 (MVq V0 OK)
            (saveBuiltin sp res >>= fun p =>
              emitSpill (.builtin e args' p.1) >>= fun _ => p.2.forM emitSpill) (fun _ => True) := by
        intro args'
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        exact PR.seq (pr_emitSpill fun _ _ h => by cases h) (pr_forM_emit _ fun y hy => by
          obtain ⟨t, u, -, -, rfl⟩ := hp.2 y hy; exact hS _ _)
      have hrb := pr_reloadBuiltins (Q := MVq V0 OK) hG sp args (fun v _ t _ => hR v t)
      cases e
      all_goals dsimp only
      all_goals first
        | exact hsave2 args
        | exact hsave args _ (PR.pure trivial)
        | exact hrb.bind fun a' _ => hsave a' _ (PR.pure trivial)
        | exact hrb.bind fun a' _ => hsave a' _ pr_clear
        | exact PR.seq pr_clear (hrb.bind fun a' _ => hsave a' _ pr_clear)
        | exact PR.seq (pr_forM_kill _) (hsave2 args)
  | branch _ => exact pr_emitSpill fun _ _ h => by cases h
  | cond c args a b =>
      exact (pr_reloads hG sp _ fun v _ t _ => hR v t).bind fun _ _ =>
        pr_emitSpill fun _ _ h => by cases h
  | jumptable v tbl =>
      exact (pr_reloadValue hG sp v fun t _ => hR v t).bind fun _ _ =>
        pr_emitSpill fun _ _ h => by cases h
  | ret args => exact PR.seq (pr_emitSpill fun _ _ h => by cases h) pr_clear

/-- **Every move of a spill round** reads an original variable, and writes an original variable
or reads one satisfying `OK`. -/
theorem insertSpills_mv {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (hpred : LivenessSound.PredWF O)
    (hO : ∀ (k : Nat) (b : XBlock), O.blocks[k]? = some b → ∀ x ∈ b.instructions, OrigI O.variables.size OK x)
    (h : insertSpills O spilled round = .ok (F, n)) :
    ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions, MVq O.variables.size OK y := by
  obtain ⟨rec, hsz, hall⟩ := SpillIncoming.insertSpills_incomingP (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ => trivial) hpred h
  intro k b hb y hy
  have hk : k < O.blocks.size := by rw [← hsz]; exact (Array.getElem?_eq_some_iff.1 hb).1
  obtain ⟨⟨b0, b', hb0, hb', hc, hrun, hcode, -⟩, -, -⟩ := hall k hk
  rw [hb] at hb'; cases hb'
  have := pr_forM_mem (G := fun _ => True) (N := 0) (Q := MVq O.variables.size OK) b0.instructions
    (fun x hx => pr_spillStep _ (pr_spill_mv spilled _ x (hO k b0 hb0 x hx)))
    _ ⟨Nat.zero_le _, fun _ _ => trivial, fun z hz => by simp [hc] at hz⟩ () _ hrun
  exact this.1.2.2 y (by rw [← hcode]; exact hy)

end MV

end CompCert4Lean.Allocator.Complete.MemberClass
