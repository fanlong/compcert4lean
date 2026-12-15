import CompCert4Lean.Allocator.Complete.ShapeKeys
import CompCert4Lean.Allocator.Complete.EntryConflicts
import CompCert4Lean.Allocator.Complete.SlotBuild
import CompCert4Lean.Allocator.Complete.EntryShapes
import CompCert4Lean.Allocator.Complete.NoFP0
import CompCert4Lean.Allocator.Complete.LTLReady
import CompCert4Lean.Allocator.Complete.EntryLayoutProof

/-!
# The coloring side conditions of emitted moves (`ShapeKeys.MoveSideFacts`)

`moveSideFacts_of` reduces `ShapeKeys.MoveSideFacts` to the interference edges of the final
coloring (`TraceConflicts.trace_conflicts` for `requiredEdges`, `EntryConflicts.trace_extra` for the
parallel-move destinations) and five facts about the final XTL function and its coloring, each
at a move-like instruction of a non-entry block:

* `LiveAvoidFacts`: what lives after it is not in `FP0` and below the save slots;
* `MentionAvoidFacts`: what it mentions is not in `FP0`, below the save slots, and not in an
  incoming slot;
* `TempsDeadFacts`: a parallel move's temporaries are dead after it;
* `DstsNodupFacts`: a parallel move's destinations are distinct;
* `MoveRegFacts`: a single move has a register side or is a self-move (`LTLReady.InsReady`).
-/

namespace CompCert4Lean.Allocator.Complete.MoveSideProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.Locations
open CompCert4Lean.Allocator.Complete.ShapeKeys CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Allocator.Complete.LivenessSound (mem_addUses mem_setRemove mem_insert' mem_erase' mem_setOfList)
open CompCert4Lean.Allocator.Complete.InterferenceSound (requiredEdges)
open CompCert4Lean.Allocator.Complete.ColoringSound (locOf)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Config (CompilerConfig)
open CompCert4Lean.Allocator.Complete.XTLFixed (ex_bind_eq_ok fixedAt)
open CompCert4Lean.Allocator.Complete.TraceConflicts (trace_final analyzeLiveness_bound)

/-- A location away from `FP0` and from the local slots at or above `slot`. -/
def Avoids (slot : Nat) (l : loc) : Prop :=
  Loc.diff l (.R FP0) ∧ ∀ ofs ty, (slot : Int) ≤ intOfZ ofs → Loc.diff l (.S .Local ofs ty)

/-- Instruction `x` of non-entry block `i` of the final round, with `post` after it. -/
def AtMove (t : Trace) (i : Nat) (pre : List XInstruction) (x : XInstruction)
    (post : List XInstruction) : Prop :=
  ∃ b, t.function.blocks[i]? = some b ∧ i ≠ t.function.entry ∧ b.instructions = pre ++ x :: post ∧
    ShapeMatching.xtok x = .mv

/-- The live set after position `post` of block `i`. -/
def liveAfter (t : Trace) (i : Nat) (post : List XInstruction) : IndexSet :=
  post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})

def LiveAvoidFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ i pre x post, AtMove t i pre x post →
    ∀ z ∈ liveAfter t i post, Avoids (allocatedStackWords t.coloring) (locOf t.coloring z)

def MentionAvoidFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ i pre x post, AtMove t i pre x post →
    ∀ v ∈ instrVars x, Avoids (allocatedStackWords t.coloring) (locOf t.coloring v) ∧
      ∀ ofs ty, locOf t.coloring v ≠ .S .Incoming ofs ty

def TempsDeadFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ i pre ss ds it ft post,
    AtMove t i pre (.parmove ss ds it ft) post → it ∉ liveAfter t i post ∧ ft ∉ liveAfter t i post

def DstsNodupFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ i pre ss ds it ft post,
    AtMove t i pre (.parmove ss ds it ft) post → ds.Nodup

def MoveRegFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ i pre x post, AtMove t i pre x post →
    ∀ s d, (x = .move s d ∨ x = .reload s d ∨ x = .spill s d) →
      (∃ m, locOf t.coloring s = .R m) ∨ (∃ m, locOf t.coloring d = .R m) ∨
        locOf t.coloring s = locOf t.coloring d

theorem avoids_mono {n n' : Nat} {l : loc} (h : Avoids n l) (hn : n ≤ n') : Avoids n' l :=
  ⟨h.1, fun ofs ty ho => h.2 ofs ty (by omega)⟩

/-- Without an incoming source, a single move destroys at most `FP0`. -/
theorem destroyed_fp0 {a b : loc} (ha : ∀ ofs ty, a ≠ .S .Incoming ofs ty) :
    ∀ m ∈ destroyed_by_move a b, m = FP0 := by
  intro m hm
  cases a with
  | S sl o ty =>
      cases sl
      · simp [destroyed_by_move, LTL.destroyed_by_getstack] at hm
      · exact absurd rfl (ha o ty)
      · simp [destroyed_by_move, LTL.destroyed_by_getstack] at hm
  | R r =>
      cases b with
      | R r' => simp [destroyed_by_move, destroyed_by_op] at hm
      | S sl o ty => cases ty <;> simp [destroyed_by_move, destroyed_by_setstack] at hm <;> exact hm

theorem diff_reg_side {a b : loc} (hne : a ≠ b) (h : (∃ m, a = .R m) ∨ ∃ m, b = .R m) :
    Loc.diff a b := by
  rcases h with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · cases b with
    | R m' => exact fun e => hne (e ▸ rfl)
    | S => trivial
  · cases a with
    | R m' => exact fun e => hne (e ▸ rfl)
    | S => trivial

theorem moveSideFacts_of {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hlive : LiveAvoidFacts cfg context f) (hment : MentionAvoidFacts cfg context f)
    (htemps : TempsDeadFacts cfg context f) (hnodup : DstsNodupFacts cfg context f)
    (hreg : MoveRegFacts cfg context f) : MoveSideFacts cfg context f := by
  intro t ht i b hb hi pre x post hsplit htok slot hslot
  have hat : AtMove t i pre x post := ⟨b, hb, hi, hsplit, htok⟩
  have hconf := TraceConflicts.trace_conflicts ht i b hb pre x post hsplit
  have hL := fun z hz => avoids_mono (hlive t ht i pre x post hat z hz) hslot
  have hM := fun v hv => (hment t ht i pre x post hat v hv)
  have hextra := EntryConflicts.trace_extra ht i b hb
    pre x post hsplit
  have htx : ∀ ss ds it ft, x = .parmove ss ds it ft →
      it ∉ liveAfter t i post ∧ ft ∉ liveAfter t i post := fun ss ds it ft h => by
    subst h; exact htemps t ht i pre ss ds it ft post hat
  have hnd : ∀ ss ds it ft, x = .parmove ss ds it ft → ds.Nodup := fun ss ds it ft h => by
    subst h; exact hnodup t ht i pre ss ds it ft post hat
  change MoveSide t x (liveAfter t i post) slot
  change ∀ p ∈ requiredEdges cfg x (liveAfter t i post), _ at hconf
  change ∀ p ∈ EntryConflicts.extraEdges t.function x (liveAfter t i post), _ at hextra
  generalize liveAfter t i post = L' at hL hconf hextra htx ⊢
  -- the single-move case, shared by moves, reloads and spills
  have single : ∀ s d, (x = .move s d ∨ x = .reload s d ∨ x = .spill s d) →
      requiredEdges cfg x L' = [(d, L'.erase s)] →
      ∀ z ∈ L', z ≠ d → (z = s ∧ locOf t.coloring s = locOf t.coloring d) ∨
        (Loc.diff (locOf t.coloring z) (locOf t.coloring d) ∧
          ∀ m ∈ destroyed_by_move (locOf t.coloring s) (locOf t.coloring d),
            Loc.diff (locOf t.coloring z) (.R m)) := by
    intro s d hx hreq z hz hzd
    have hsv : s ∈ instrVars x := by rcases hx with rfl | rfl | rfl <;> simp [instrVars]
    have hdes : ∀ m ∈ destroyed_by_move (locOf t.coloring s) (locOf t.coloring d),
        Loc.diff (locOf t.coloring z) (.R m) := fun m hm => by
      rw [destroyed_fp0 (hM s hsv).2 m hm]; exact (hL z hz).1
    by_cases hzs : z = s
    · subst hzs
      by_cases heq : locOf t.coloring z = locOf t.coloring d
      · exact .inl ⟨rfl, heq⟩
      · rcases hreg t ht i pre x post hat z d hx with h | h | h
        · exact .inr ⟨diff_reg_side heq (.inl h), hdes⟩
        · exact .inr ⟨diff_reg_side heq (.inr h), hdes⟩
        · exact absurd h heq
    · refine .inr ⟨?_, hdes⟩
      have := hconf (d, L'.erase s) (by rw [hreq]; simp) z (mem_erase'.mpr ⟨hzs, hz⟩) (Ne.symm hzd)
      exact Loc.diff_sym _ _ this
  cases x with
  | move s d => exact single s d (.inl rfl) rfl
  | reload s d => exact single s d (.inr (.inl rfl)) rfl
  | spill s d => exact single s d (.inr (.inr rfl)) rfl
  | parmove ss ds it ft =>
      have hnodup' := hnd ss ds it ft rfl
      obtain ⟨hit, hft⟩ := htx ss ds it ft rfl
      have hvar : ∀ v ∈ ss ++ ds, v ∈ instrVars (.parmove ss ds it ft) := fun v hv => by
        simp only [instrVars, List.mem_append] at hv ⊢; exact .inl hv
      have hsl := fun v hv => avoids_mono (hM v hv).1 hslot
      have hnoinc : ¬ ∃ ofs ty, loc.S .Incoming ofs ty ∈ ss.map (locOf t.coloring) := by
        rintro ⟨ofs, ty, hm⟩
        obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
        exact (hM v (hvar v (List.mem_append_left _ hv))).2 ofs ty he
      have hedge : ∀ d ∈ it :: ft :: ds, ∀ z ∈ L', z ∉ ds → d ≠ z →
          Loc.diff (locOf t.coloring z) (locOf t.coloring d) := by
        intro d hd z hz hzd hne
        refine Loc.diff_sym _ _ (hconf (d, setRemove ds L') ?_ z
          ((mem_setRemove _ _ _).mpr ⟨hz, hzd⟩) hne)
        simp only [requiredEdges, List.mem_map]
        exact ⟨d, hd, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, fun h => absurd h hnoinc, fun z hz hzd => ?_⟩
      · rw [List.pairwise_map]
        refine hnodup'.imp_of_mem fun {a c} ha hc hne => ?_
        refine hextra (a, setOfList ds) ?_ c ((mem_setOfList _ _).mpr hc) hne
        simp only [EntryConflicts.extraEdges, List.mem_append, List.mem_map]
        exact .inl ⟨a, ha, rfl⟩
      · intro l hl
        rw [← List.map_append] at hl
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        exact (hsl v (hvar v hv)).1
      · intro he
        have := (hM ft (by simp [instrVars])).1.1
        rw [he] at this; exact this rfl
      · intro l hl
        rw [← List.map_append] at hl
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        exact (hsl v (hvar v hv)).2
      · refine ⟨fun d hd => ?_, hedge it (by simp) z hz hzd (fun h => hit (h ▸ hz)),
          hedge ft (by simp) z hz hzd (fun h => hft (h ▸ hz)), (hL z hz).1, (hL z hz).2,
          fun h => absurd h hnoinc⟩
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
        exact hedge d' (by simp [hd']) z hz hzd (fun h => hzd (h ▸ hd'))
  | _ => trivial

/-! ## Facts about the final function and coloring -/

/-- **I-b** (entry track): no instruction of a non-entry block mentions a variable fixed to an
incoming slot (only the entry moves read the parameters' incoming slots). -/
def IncomingFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ i b, t.function.blocks[i]? = some b →
    i ≠ t.function.entry → ∀ x ∈ b.instructions, ∀ v ∈ instrVars x, ∀ ofs ty,
      fixedAt t.function.variables v ≠ some (.S .Incoming ofs ty)

/-- **I-f**: an unfixed variable is colored to a register other than `FP0` or to a local slot at a
nonnegative offset (`EntryLayout.colour`, without the slot's type). -/
def UnfixedColourFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ x, x < t.function.variables.size →
    fixedAt t.function.variables x = none →
    (∃ m, locOf t.coloring x = .R m ∧ m ≠ FP0) ∨
      ∃ ofs ty, 0 ≤ intOfZ ofs ∧ locOf t.coloring x = .S .Local ofs ty

/-- **I-g**: no variable is fixed to a local slot. -/
def FixedKindsFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → ∀ x l, fixedAt t.function.variables x = some l →
    ∀ ofs ty, l ≠ .S .Local ofs ty

/-- The final function of a trace mentions `FP0`'s variable nowhere (I-a). -/
theorem trace_good {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    NoFP0.XGood t.function := by
  have hfin := (trace_final h).1
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · obtain ⟨_, hty, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hty
    subst hty
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨L0, hL0, h⟩ := ex_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have g1 := NoFP0.eliminateDeadCode_good initial L0 (NoFP0.buildXTL_good cfg source _ hinit)
    simp only at hfin
    rcases hfin with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact g1
    · exact NoFP0.insertSpills_good _ sp rd hs g1
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem liveBefore_uses (f : XFunction) (ins : XInstruction) (S : IndexSet) (v : Nat)
    (h : v ∈ liveBefore f ins S) : v ∈ S ∨ v ∈ instructionUses ins := by
  cases ins with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove, instructionUses] at h ⊢ <;>
        grind
  | _ =>
      simp only [liveBefore] at h
      repeat' split at h
      all_goals
        try simp only [mem_addUses, mem_setRemove, mem_insert', mem_erase', mem_setOfList] at h
        simp only [instructionUses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        grind

/-- What lives inside a block is used somewhere in the function. -/
theorem live_universe {f : XFunction} {L : Liveness} (hL : analyzeLiveness f = .ok L) {i : Nat}
    {b : XBlock} (hb : f.blocks[i]? = some b) {pre x post} (hsplit : b.instructions = pre ++ x :: post) :
    ∀ v ∈ post.foldr (liveBefore f) (L.after[i]?.getD {}), v ∈ liveUniverse f := by
  have hbm : b ∈ f.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  have hu : ∀ ins ∈ post, ∀ v ∈ instructionUses ins, v ∈ liveUniverse f := by
    intro ins hins v hv
    unfold liveUniverse
    exact List.mem_flatMap.2 ⟨b, hbm, List.mem_flatMap.2 ⟨ins, by simp [hsplit, hins], hv⟩⟩
  clear hsplit
  induction post with
  | nil => exact fun v hv => (analyzeLiveness_bound hL).2 i v hv
  | cons ins post ih =>
      intro v hv
      rw [List.foldr_cons] at hv
      rcases liveBefore_uses f ins _ v hv with h | h
      · exact ih (fun j hj => hu j (by simp [hj])) v h
      · exact hu ins (by simp) v h

theorem uses_xrefs {ins : XInstruction} {v : Nat} (h : v ∈ instructionUses ins) :
    v ∈ EmissionLocations.xrefs ins := by
  cases ins <;> simp only [instructionUses, EmissionLocations.xrefs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢ <;> grind [targetUses]

/-- No variable of the live universe is `FP0`'s. -/
theorem universe_ne_iF {f : XFunction} (hg : NoFP0.XGood f) {v : Nat} (hv : v ∈ liveUniverse f) :
    v ≠ NoFP0.iF := by
  unfold liveUniverse at hv
  obtain ⟨b, hb, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨ins, hins, hv⟩ := List.mem_flatMap.1 hv
  exact hg.refs b hb ins hins v (uses_xrefs hv)

/-- A variable of the final function other than `FP0`'s avoids `FP0` and the save slots. -/
theorem var_avoids {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hcol : UnfixedColourFacts cfg context f) (hkind : FixedKindsFacts cfg context f)
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {v : Nat}
    (hv : v < t.function.variables.size) (hF : v ≠ NoFP0.iF) :
    Avoids (allocatedStackWords t.coloring) (locOf t.coloring v) ∧
      ((∀ ofs ty, fixedAt t.function.variables v ≠ some (.S .Incoming ofs ty)) →
        ∀ ofs ty, locOf t.coloring v ≠ .S .Incoming ofs ty) := by
  obtain ⟨hsz, -, -, hkept⟩ := TraceConflicts.trace_coloring ht
  cases hfx : fixedAt t.function.variables v with
  | none =>
      rcases hcol t ht v hv hfx with ⟨m, hm, hne⟩ | ⟨ofs, ty, hofs, hm⟩
      · rw [hm]; exact ⟨⟨hne, fun _ _ _ => trivial⟩, fun _ _ _ h => by cases h⟩
      · rw [hm]
        have hget : t.coloring.locations[v]? = some (.S .Local ofs ty) := by
          rw [← hm]; exact LTLReady.locOf_of_lt (hsz ▸ hv)
        refine ⟨⟨trivial, fun ofs' ty' h => EntryShapes.local_diff hofs ?_ h⟩, fun _ _ _ h => by cases h⟩
        exact EntryShapes.allocatedStackWords_ge _ hget
  | some l =>
      have hvi : (variableInfo t.function v).fixed = some l := by
        unfold fixedAt at hfx; unfold variableInfo
        rw [Array.getElem?_eq_getElem hv] at hfx ⊢; simpa using hfx
      have hlo : locOf t.coloring v = l := hkept v l (hsz ▸ hv) hvi
      rw [hlo]
      refine ⟨⟨?_, fun ofs ty _ => ?_⟩, fun hinc ofs ty h => hinc ofs ty (by rw [← h])⟩
      · cases l with
        | R m =>
            intro he; subst he
            refine hF ((trace_good ht).bad v t.function.variables[v] (Array.getElem?_eq_getElem hv) ?_)
            unfold fixedAt at hfx; rw [Array.getElem?_eq_getElem hv] at hfx; simpa using hfx
        | S => trivial
      · cases l with
        | R => trivial
        | S sl o ty' =>
            left; intro hsl; subst hsl
            exact hkind t ht v _ hfx o ty' rfl

theorem instrVars_xrefs {ins : XInstruction} {v : Nat} (h : v ∈ instrVars ins) :
    v ∈ EmissionLocations.xrefs ins := by
  cases ins <;> simp only [instrVars, EmissionLocations.xrefs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢ <;> grind [targetUses]

theorem liveAvoidFacts {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hcol : UnfixedColourFacts cfg context f) (hkind : FixedKindsFacts cfg context f) :
    LiveAvoidFacts cfg context f := by
  intro t ht i pre x post ⟨b, hb, _, hsplit, _⟩ z hz
  have hu := live_universe (trace_final ht).2.1 hb hsplit z hz
  exact (var_avoids hcol hkind ht (TraceConflicts.universe_lt (TraceConflicts.trace_wf ht) hu)
    (universe_ne_iF (trace_good ht) hu)).1

theorem mentionAvoidFacts {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hinc : IncomingFacts cfg context f) (hcol : UnfixedColourFacts cfg context f)
    (hkind : FixedKindsFacts cfg context f) : MentionAvoidFacts cfg context f := by
  intro t ht i pre x post ⟨b, hb, hi, hsplit, _⟩ v hv
  have hxb : x ∈ b.instructions := by simp [hsplit]
  have hbm : b ∈ t.function.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  have hlt := (TraceConflicts.trace_live_bnd ht i b hb pre x post hsplit).1.1 v hv
  have hF := (trace_good ht).refs b hbm x hxb v (instrVars_xrefs hv)
  obtain ⟨h1, h2⟩ := var_avoids hcol hkind ht hlt hF
  exact ⟨h1, h2 (hinc t ht i b hb hi x hxb v hv)⟩

/-! ### I-e: the final round has no needed spills, so every move has a register side. -/

theorem roundsTrace_needed {cfg : Config.CompilerConfig} {context : AllocationContext}
    {original : XFunction} :
    ∀ round spilled g L c tg, roundsTrace cfg context original round spilled = .ok (g, L, c, tg) →
      ∃ needed, neededSpills g c = .ok needed ∧ needed.isEmpty = true
  | round, spilled, g, L, c, tg, h => by
      unfold roundsTrace at h
      dsimp only at h
      split at h
      all_goals
        obtain ⟨⟨g', n⟩, hg, h⟩ := ex_bind_eq_ok h
        obtain ⟨L', hL', h⟩ := ex_bind_eq_ok h
        obtain ⟨c', hc', h⟩ := ex_bind_eq_ok h
        obtain ⟨needed, hn, h⟩ := ex_bind_eq_ok h
        split at h
        · rename_i he
          obtain ⟨⟨x, a, b⟩, hx, h⟩ := ex_bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨needed, hn, he⟩
        · split at h
          · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h
          · split at h
            · exact roundsTrace_needed _ _ g L c tg h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

theorem trace_ready {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∀ block ∈ t.function.blocks.toList, ∀ instruction ∈ block.instructions,
      LTLReady.InsReady t.coloring instruction := by
  have hwf := TraceConflicts.trace_wf h
  have hsz := (TraceConflicts.trace_coloring h).1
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
    obtain ⟨needed, hn, he⟩ := roundsTrace_needed _ _ _ _ _ _ hr
    exact LTLReady.neededSpills_ready _ _ hwf hsz needed hn he
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem moveRegFacts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : MoveRegFacts cfg context f := by
  intro t ht i pre x post ⟨b, hb, _, hsplit, _⟩ s d hx
  have hbm : b ∈ t.function.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  have hr := trace_ready ht b hbm x (by simp [hsplit])
  rcases hx with rfl | rfl | rfl
  · rcases hr with ⟨m, hm⟩ | ⟨m, hm⟩ | he
    · exact .inl ⟨m, hm⟩
    · exact .inr (.inl ⟨m, hm⟩)
    · exact .inr (.inr (SlotBuild.locEqual_eq he))
  · obtain ⟨m, hm⟩ := hr; exact .inr (.inl ⟨m, hm⟩)
  · obtain ⟨m, hm⟩ := hr; exact .inl ⟨m, hm⟩


/-! ### I-f and I-g from the entry track (`EntryLayoutProof.entryLayoutFacts`, `FixedKinds.trace_noLocal`) -/

theorem unfixedColourFacts {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : UnfixedColourFacts cfg context f := by
  intro t ht x hx hfx
  obtain ⟨types, htypes, -⟩ := SpillLiveness.trace_initial ht
  rcases (EntryLayoutProof.entryLayoutFacts cfg context f types htypes t ht).colour x hx hfx with
    h | ⟨ofs, ty, h1, h2, -⟩
  · exact .inl h
  · exact .inr ⟨ofs, ty, h1, h2⟩

theorem fixedKindsFacts {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : FixedKindsFacts cfg context f := by
  intro t ht x l hx ofs ty he
  subst he
  exact FixedKinds.trace_noLocal ht x ofs ty hx

theorem liveAvoidFacts' {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function} :
    LiveAvoidFacts cfg context f :=
  liveAvoidFacts unfixedColourFacts fixedKindsFacts

end CompCert4Lean.Allocator.Complete.MoveSideProof
