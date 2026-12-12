import CompCert4Lean.Allocator.XTLFixed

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
`EntryObligation`'s `can_undef destroyed_at_function_entry`. Their premises are
`SlotEdgesSeparated` and that the instruction only names variables of the function. `trace_final`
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

/-- At every instruction of the final round, each required conflict holds in the coloring. -/
theorem trace_conflicts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post) :
    ∀ p ∈ requiredEdges cfg ins (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})),
      ∀ y ∈ p.2, p.1 ≠ y → p.1 < t.function.variables.size → y < t.function.variables.size →
        Loc.diff (locOf t.coloring p.1) (locOf t.coloring y) := by
  obtain ⟨hsz, hp, _, _⟩ := trace_coloring h hslot
  intro p hp' y hy hne h1 h2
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
    (x : Nat) (hx : x ∈ S) (hne : machineIndex m ≠ x) (hx' : x < t.function.variables.size) :
    Loc.diff (.R m) (locOf t.coloring x) := by
  obtain ⟨hsz, hp, hfix, _⟩ := trace_coloring h hslot
  have hm' : machineIndex m < t.coloring.locations.size := hsz ▸ ((trace_fixedV h).2 m).1
  exact killed_disjoint cfg _ _ _ hp hfix (hsz.trans (buildInterference_good ..).2.symm) i b hb pre
    ins post hsplit m S hm x hx hne hm' (hsz ▸ hx')

/-- Entry-live variables avoid the registers destroyed at function entry. -/
theorem trace_entry {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function)
    (m : mreg) (hm : m ∈ destroyed_at_function_entry) (x : Nat)
    (hx : x ∈ t.liveness.before[t.function.entry]?.getD {}) (hne : machineIndex m ≠ x)
    (hx' : x < t.function.variables.size) :
    Loc.diff (.R m) (locOf t.coloring x) := by
  obtain ⟨hsz, hp, hfix, _⟩ := trace_coloring h hslot
  have hm' : machineIndex m < t.coloring.locations.size := hsz ▸ ((trace_fixedV h).2 m).1
  exact entry_disjoint cfg _ _ _ hp hfix (hsz.trans (buildInterference_good ..).2.symm) m hm x hx
    hne hm' (hsz ▸ hx')

end CompCert4Lean.Allocator.TraceConflicts
