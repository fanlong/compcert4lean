import CompCert4Lean.Allocator.XTLFixed
import CompCert4Lean.Allocator.XTLBuildWF
import CompCert4Lean.Allocator.SpillingWF

/-!
# Conflict obligations of the final allocation round (completeness plan §5.1, §5.4)

`budget_of_annotation` needs, at every RTL instruction, a `ShapeObligation` from the bound at the
block's exit to the bound at its entry. Its register-conflict parts can be proved on the final
XTL round, before emission. In the language of `requiredEdges`, they are:

| XTL instruction | conflict (with `A` = variables live after it) |
|---|---|
| `move s d`, `reload s d`, `spill s d` | `d` avoids `A \ {s}` |
| `parmove _ ds it ft` | `ds`, `it`, `ft` avoid `A \ ds` |
| `op o _ r`, `load c a _ r` | `r` avoids `A`; `destroyed_by_op o` / `destroyed_by_load c a` avoid `A \ {r}` |
| `store c a _ _`, `cond c ..`, `jumptable ..` | `destroyed_by_store` / `_cond` / `_jumptable` avoid `A` |
| `call _ _ _ res` | `destroyed_at_call` avoids `A \ res` |
| `builtin e _ res` | `res` and `destroyed_by_builtin e` avoid `A \ res` |
| function entry | `destroyed_at_function_entry` avoids the entry-live variables |

Here "avoids" means `Loc.diff` of the coloring's locations (`trace_conflicts`, `trace_killed`,
`trace_entry`). These feed `transfer_use_def`'s `reg_loc_unconstrained`/`can_undef`, the store,
cond, jumptable and builtin `can_undef` guards, the call's `destroyed_at_call` removal and
`EntryObligation`'s `can_undef destroyed_at_function_entry`. Their only premise is
`SlotEdgesSeparated`; every variable they mention is in range because the final function is
well formed (`trace_wf`, from `buildXTL_spec`, `eliminateDeadCode_wf` and `insertSpills_spec`) and
its live sets only hold variables that instructions use (`analyzeLiveness_bound`). `trace_final`
also records which round produced the trace, for the emission track.
-/

namespace CompCert4Lean.Allocator.TraceConflicts
open CompCert4Lean.Allocator ColoringProper ColoringSound InterferenceSound LivenessSound XTLFixed
open BudgetAnnotation
open Common.AST Backend.Locations X86.Machregs

/-- The final round's data: the function is the dead-code-free original or a spill round of it, its
liveness comes from `analyzeLiveness`, its coloring from `findColoring`, and the target from
`emitLTL`. -/
theorem roundsTrace_final {cfg : Config.CompilerConfig} {context : AllocationContext}
    {original : XFunction} :
    ∀ fuel round spilled g L c tg, roundsTrace cfg context original fuel round spilled = .ok (g, L, c, tg) →
      (g = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (g, n)) ∧
      analyzeLiveness g = .ok L ∧ findColoring cfg context g L = .ok c ∧
      ∃ a b, emitLTL g c = .ok (tg, a, b)
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, round, spilled, g, L, c, tg, h => by
      unfold roundsTrace at h
      dsimp only at h
      have rest : ∀ g' : XFunction, (g' = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (g', n)) →
          ∀ L' : Liveness, analyzeLiveness g' = .ok L' → ∀ c' : Coloring, findColoring cfg context g' L' = .ok c' →
          ∀ needed : IndexSet,
          (if needed.isEmpty = true then
              (do let x ← emitLTL g' c'; pure (g', L', c', x.1) :
                Except String (XFunction × Liveness × Coloring × Backend.LTL.function))
            else if (needed.toList.any fun index => decide (index ≥ original.variables.size)) = true then
              (do throw "spill temporary could not be allocated"
                  roundsTrace cfg context original fuel (round + 1) (setUnion spilled needed))
            else roundsTrace cfg context original fuel (round + 1) (setUnion spilled needed)) =
            .ok (g, L, c, tg) →
          (g = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (g, n)) ∧
            analyzeLiveness g = .ok L ∧ findColoring cfg context g L = .ok c ∧
            ∃ a b, emitLTL g c = .ok (tg, a, b) := by
        intro g' hg' L' hL' c' hc' needed h
        split at h
        · obtain ⟨⟨x, a, b⟩, hx, h⟩ := ex_bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨hg', hL', hc', a, b, hx⟩
        · split at h
          · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h
          · exact roundsTrace_final fuel _ _ g L c tg h
      split at h
      · obtain ⟨⟨g', n⟩, hg, h⟩ := ex_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, _⟩ := hg
        obtain ⟨L', hL', h⟩ := ex_bind_eq_ok h
        obtain ⟨c', hc', h⟩ := ex_bind_eq_ok h
        obtain ⟨needed, _, h⟩ := ex_bind_eq_ok h
        exact rest _ (.inl rfl) L' hL' c' hc' needed h
      · obtain ⟨⟨g', n⟩, hg, h⟩ := ex_bind_eq_ok h
        obtain ⟨L', hL', h⟩ := ex_bind_eq_ok h
        obtain ⟨c', hc', h⟩ := ex_bind_eq_ok h
        obtain ⟨needed, _, h⟩ := ex_bind_eq_ok h
        exact rest _ (.inr ⟨_, _, _, hg⟩) L' hL' c' hc' needed h

/-- The trace's final round, as in `roundsTrace_final`. -/
theorem trace_final {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    (t.function = (eliminateDeadCode t.initial t.initialLiveness).1 ∨
        ∃ sp rd n, insertSpills (eliminateDeadCode t.initial t.initialLiveness).1 sp rd = .ok (t.function, n)) ∧
      analyzeLiveness t.function = .ok t.liveness ∧
      findColoring cfg context t.function t.liveness = .ok t.coloring ∧
      ∃ a b, emitLTL t.function t.coloring = .ok (t.target, a, b) := by
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨⟨g, L, c, tg⟩, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact roundsTrace_final _ _ _ _ _ _ _ hr
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

/-- The final coloring is proper, keeps machine registers in place and colors every fixed variable
(including slot-fixed ones) to its location, given that interfering
stack-fixed variables have disjoint slots. -/
theorem trace_coloring {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function) :
    t.coloring.locations.size = t.function.variables.size ∧
      Proper (buildInterference cfg t.function t.liveness) t.coloring ∧ FixedColored t.coloring ∧
      FixedKept t.function t.coloring := by
  obtain ⟨hsz, hp, hfix, hkept⟩ := findColoring_proper cfg context _ _ _ (trace_final h).2.2.1
    (trace_fixedSeparated h) hslot
  exact ⟨hsz, hp, hfix (trace_machineFixed h), hkept⟩

/-! ## Variables named by the final round are in range -/

/-- The final function is well formed. -/
theorem trace_wf {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    XWellFormed t.function := by
  have hfin := (trace_final h).1
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · rename_i types htypes
    obtain ⟨_, hty, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hty
    subst hty
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨L0, hL0, h⟩ := ex_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
    obtain ⟨hwf0, hno0, _⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
    obtain ⟨hwf1, hno1, _⟩ := eliminateDeadCode_wf initial L0 hwf0 hno0
    simp only at hfin
    rcases hfin with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact hwf1
    · exact (Outcome.of_ok (insertSpills_spec _ sp rd hwf1 hno1) hs).1
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem mem_successorsLive {b : XBlock} {before : Array IndexSet} {v : Nat}
    (h : v ∈ successorsLive b before) : ∃ s : Nat, v ∈ before[s]?.getD ({} : IndexSet) := by
  unfold successorsLive at h
  have gen : ∀ (l : List Nat) (r : IndexSet),
      v ∈ l.foldl (fun result successor => setUnion result (before[successor]?.getD {})) r →
        v ∈ r ∨ ∃ s : Nat, v ∈ before[s]?.getD ({} : IndexSet) := by
    intro l
    induction l with
    | nil => intro r h; exact .inl h
    | cons t l ih =>
        intro r h
        rcases ih _ h with h | h
        · rcases mem_setUnion.1 h with h | h
          · exact .inl h
          · exact .inr ⟨t, h⟩
        · exact .inr h
  rcases gen _ _ h with h | h
  · exact absurd h (by simp)
  · exact h

/-- Every live-out set is drawn from `liveUniverse`. -/
def AfterU (f : XFunction) (L : Liveness) : Prop :=
  ∀ (i v : Nat), v ∈ L.after[i]?.getD ({} : IndexSet) → v ∈ liveUniverse f

theorem afterU_update {f : XFunction} {state : Liveness} (hinv : LiveInv f state)
    (ha : AfterU f state) (index : Nat) (before : IndexSet) (block : XBlock) :
    AfterU f (liveUpdate state index before (successorsLive block state.before)) := by
  intro i v hv
  simp only [liveUpdate] at hv
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hv
  split at hv
  · split at hv
    · obtain ⟨s, hs⟩ := mem_successorsLive (by simpa using hv)
      exact hinv.2 s v (contains_iff.2 hs)
    · exact absurd hv (by simp)
  · exact ha i v hv

theorem livenessWorklist_bound (f : XFunction) (pending : List Nat) (queued : IndexSet)
    (L : Liveness) (hinv : LiveInv f L) (L' : Liveness) (ha : AfterU f L)
    (hr : livenessWorklist f pending queued L hinv = .ok L') : LiveInv f L' ∧ AfterU f L' := by
  fun_induction livenessWorklist f pending queued L hinv generalizing L'
  case case1 => cases hr; exact ⟨by assumption, ha⟩
  case case2 => cases hr
  all_goals
    rename_i ih
    exact ih L' (afterU_update (by assumption) ha _ _ _) hr

theorem analyzeLiveness_bound {f : XFunction} {L : Liveness} (hr : analyzeLiveness f = .ok L) :
    LiveInv f L ∧ AfterU f L := by
  unfold analyzeLiveness at hr
  refine livenessWorklist_bound f _ _ _ _ L (fun i v hv => ?_) hr
  exfalso
  have hempty : (Array.replicate f.blocks.size ({} : IndexSet))[i]?.getD {} = {} := by
    rw [Array.getElem?_replicate]; split <;> rfl
  simp only [hempty] at hv
  exact absurd hv (by simp)

theorem uses_instrVars {ins : XInstruction} {v : Nat} (h : v ∈ instructionUses ins) :
    v ∈ instrVars ins := by
  cases ins <;> simp only [instructionUses, instrVars, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢ <;> grind

theorem universe_lt {f : XFunction} (hwf : XWellFormed f) {v : Nat} (h : v ∈ liveUniverse f) :
    v < f.variables.size := by
  unfold liveUniverse at h
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
  obtain ⟨ins, hins, h⟩ := List.mem_flatMap.1 h
  exact ((hwf.2 b hb).2 ins hins).1 v (uses_instrVars h)

/-- Bounded live sets. -/
def Bnd (n : Nat) (S : IndexSet) : Prop := ∀ v ∈ S, v < n

theorem liveBefore_sub (f : XFunction) (ins : XInstruction) (S : IndexSet) (v : Nat)
    (h : v ∈ liveBefore f ins S) : v ∈ S ∨ v ∈ instrVars ins := by
  cases ins with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove, instrVars, List.mem_append] at h ⊢ <;>
        grind
  | _ =>
      simp only [liveBefore] at h
      repeat' split at h
      all_goals
        try simp only [mem_addUses, mem_setRemove, mem_insert', mem_erase', mem_setOfList] at h
        simp only [instrVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        grind

theorem liveBefore_bnd (f : XFunction) {n : Nat} {ins : XInstruction} (hins : InstrWF n ins)
    {S : IndexSet} (hS : Bnd n S) : Bnd n (liveBefore f ins S) := fun v hv =>
  (liveBefore_sub f ins S v hv).elim (hS v) (hins.1 v)

theorem requiredEdges_fst (cfg : Config.CompilerConfig) (ins : XInstruction) (A : IndexSet)
    (p : Nat × IndexSet) (hp : p ∈ requiredEdges cfg ins A) :
    p.1 ∈ instrVars ins ∨ ∃ m, p.1 = machineIndex m := by
  obtain ⟨a, S⟩ := p
  cases ins <;> simp [requiredEdges, instrVars] at hp ⊢ <;> grind

theorem requiredEdges_snd (cfg : Config.CompilerConfig) (ins : XInstruction) (A : IndexSet)
    (p : Nat × IndexSet) (hp : p ∈ requiredEdges cfg ins A) : ∀ y ∈ p.2, y ∈ A := by
  obtain ⟨a, S⟩ := p
  intro y hy
  have e1 : ∀ k, y ∈ A.erase k → y ∈ A := fun _ h => (mem_erase'.1 h).2
  have e2 : ∀ l, y ∈ setRemove l A → y ∈ A := fun _ h => ((mem_setRemove _ _ _).1 h).1
  cases ins <;> simp [requiredEdges] at hp <;> grind

theorem foldr_bnd (f : XFunction) {n : Nat} (post : List XInstruction)
    (hpost : ∀ ins ∈ post, InstrWF n ins) {S : IndexSet} (hS : Bnd n S) :
    Bnd n (post.foldr (liveBefore f) S) := by
  induction post with
  | nil => exact hS
  | cons ins post ih =>
      exact liveBefore_bnd f (hpost ins (by simp)) (ih fun i hi => hpost i (by simp [hi]))

/-- In the final round, every live set the conflicts mention holds only variables of the
function. -/
theorem trace_live_bnd {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post) :
    InstrWF t.function.variables.size ins ∧
      Bnd t.function.variables.size (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) := by
  have hwf := trace_wf h
  obtain ⟨hinv, ha⟩ := analyzeLiveness_bound (trace_final h).2.1
  have hbm : b ∈ t.function.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  have hins : ∀ x ∈ b.instructions, InstrWF t.function.variables.size x := (hwf.2 b hbm).2
  refine ⟨hins ins (by simp [hsplit]), foldr_bnd _ post (fun x hx => hins x (by simp [hsplit, hx]))
    fun v hv => universe_lt hwf (ha i v hv)⟩

theorem trace_entry_bnd {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    Bnd t.function.variables.size (t.liveness.before[t.function.entry]?.getD {}) := by
  obtain ⟨hinv, _⟩ := analyzeLiveness_bound (trace_final h).2.1
  exact fun v hv => universe_lt (trace_wf h) (hinv.2 _ v (contains_iff.2 hv))

/-! ## Conflicts -/

/-- At every instruction of the final round, each required conflict holds in the coloring. -/
theorem trace_conflicts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post) :
    ∀ p ∈ requiredEdges cfg ins (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})),
      ∀ y ∈ p.2, p.1 ≠ y → Loc.diff (locOf t.coloring p.1) (locOf t.coloring y) := by
  obtain ⟨hsz, hp, _, _⟩ := trace_coloring h hslot
  obtain ⟨hins, hA⟩ := trace_live_bnd h i b hb pre ins post hsplit
  intro p hp' y hy hne
  have h1 : p.1 < t.function.variables.size := by
    rcases requiredEdges_fst cfg ins _ p hp' with hv | ⟨m, hm⟩
    · exact hins.1 _ hv
    · rw [hm]; exact ((trace_fixedV h).2 m).1
  have h2 : y < t.function.variables.size := hA y (requiredEdges_snd cfg ins _ p hp' y hy)
  exact conflicts_disjoint cfg _ _ _ hp (hsz.trans (buildInterference_good ..).2.symm) i b hb pre ins
    post hsplit p hp' y hy hne (hsz ▸ h1) (hsz ▸ h2)

/-- The kill case: nothing live across an instruction sits in a register it destroys. -/
theorem trace_killed {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post)
    (m : mreg) (S : IndexSet)
    (hm : (machineIndex m, S) ∈
      requiredEdges cfg ins (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})))
    (x : Nat) (hx : x ∈ S) (hne : machineIndex m ≠ x) :
    Loc.diff (.R m) (locOf t.coloring x) := by
  obtain ⟨hsz, hp, hfix, _⟩ := trace_coloring h hslot
  have hx' : x < t.function.variables.size :=
    (trace_live_bnd h i b hb pre ins post hsplit).2 x (requiredEdges_snd cfg ins _ _ hm x hx)
  have hm' : machineIndex m < t.coloring.locations.size := hsz ▸ ((trace_fixedV h).2 m).1
  exact killed_disjoint cfg _ _ _ hp hfix (hsz.trans (buildInterference_good ..).2.symm) i b hb pre
    ins post hsplit m S hm x hx hne hm' (hsz ▸ hx')

/-- Entry-live variables avoid the registers destroyed at function entry. -/
theorem trace_entry {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function)
    (m : mreg) (hm : m ∈ destroyed_at_function_entry) (x : Nat)
    (hx : x ∈ t.liveness.before[t.function.entry]?.getD {}) (hne : machineIndex m ≠ x) :
    Loc.diff (.R m) (locOf t.coloring x) := by
  obtain ⟨hsz, hp, hfix, _⟩ := trace_coloring h hslot
  have hx' : x < t.function.variables.size := trace_entry_bnd h x hx
  have hm' : machineIndex m < t.coloring.locations.size := hsz ▸ ((trace_fixedV h).2 m).1
  exact entry_disjoint cfg _ _ _ hp hfix (hsz.trans (buildInterference_good ..).2.symm) m hm x hx
    hne hm' (hsz ▸ hx')

end CompCert4Lean.Allocator.TraceConflicts
