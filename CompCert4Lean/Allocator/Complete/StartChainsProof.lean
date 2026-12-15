import CompCert4Lean.Allocator.Complete.StartCurrentProof
import CompCert4Lean.Allocator.Complete.StartArgsProof
import CompCert4Lean.Allocator.Complete.OperandChainsProof

set_option autoImplicit false

/-!
# Operand chains at block start (`StartArgs.StartChains`)

The reuse invariant of `FilteredReuse.block_reuseF`, carried across the edges of the final spill
round with `SpillTraversal.insertSpills_runsIx`. A reload equation entering block `j` is OK in the
annotation's holds at the start of `j` whenever its value is `Current` at `j`
(`StartCurrent.Current`). `StartCurrent.EdgeCurrent` moves currency back across the edge; the
holds at the end of the predecessor keep the key, because the annotation's end filter
(`holdsClose`) drops only keys no root definition of the block realises.
-/

namespace CompCert4Lean.Allocator.Complete.StartChainsProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation SpillReuse FilteredReuse StartCurrent

section Edge

variable {origin : Array (List Nat)}

/-- **One edge.** The reuse invariant after a block, closed by the annotation's end filter,
for the values current at a successor. -/
theorem edge_reuse (t : Trace) (origin : Array (List Nat)) {N : Nat} {B : Nat → Prop}
    (hroot : ∀ x, N ≤ x → NonRoot origin x)
    (spilled : IndexSet) (maxAge : Nat) (b0 : XBlock)
    (hdefs : ∀ ins ∈ b0.instructions, ∀ x ∈ xtlDefs ins, x < N) (s0 s1 : SpillState) (H : Holds)
    (hS : N ≤ s0.variables.size) (hc : s0.code = #[])
    (hI : ReuseF origin N B s0.equations H s0.variables)
    (hr : (b0.instructions.forM (spillStep spilled maxAge (touchesOutside b0))).run s0 = .ok ((), s1))
    (hA : ∀ x ∈ b0.instructions, ∀ v ∈ xtlDefs x, ∃ y ∈ s1.code.toList, v ∈ xtlDefs y)
    (C : Nat → Prop)
    (hB : ∀ v, C v → B v ∨ ∃ y ∈ b0.instructions, v ∈ xtlDefs y)
    (hC2 : ∀ v, C v → ∀ y ∈ b0.instructions, ∀ d ∈ xtlDefs y, d ≠ v →
      ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD [])
    (hC3 : ∀ v, C v → ∀ ins, PTree.get b0.source t.source.fn_code = some ins →
      ∀ k ∈ origin[v]?.getD [], k ∈ closedDefs ins → ∃ y ∈ b0.instructions, v ∈ xtlDefs y) :
    N ≤ s1.variables.size ∧ s0.variables.size ≤ s1.variables.size ∧
    ReuseF origin N C s1.equations
      (holdsClose t origin { b0 with instructions := s1.code.toList }
        (s1.code.toList.foldl (holdsStep origin) H)) s1.variables := by
  obtain ⟨hN1, hsz, heqs, hhits⟩ :=
    block_reuseF hroot spilled maxAge _ b0.instructions hdefs s0 s1 H hS hc hI hr
  refine ⟨hN1, hsz, fun e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := heqs e he
  refine ⟨h1, h2, fun hcur => ?_⟩
  have hok := h3 ⟨(hB _ hcur).imp id fun ⟨y, hy, hv⟩ => hA y hy _ hv, fun y hy d hd hne k hk => by
    rcases hhits y hy d hd with hN | ⟨x, hx, hdx⟩
    · rw [nonroot_origin (hroot d hN)] at hk; cases hk
    · exact hC2 _ hcur x hx d hdx hne k hk⟩
  intro k hk
  have hk' := hok k hk
  unfold holdsClose
  split
  · exact hk'
  · rename_i ins hins
    rw [getD_holds_map _ _ _ fun z => by split <;> simp]
    rw [nonroot_origin (hroot _ h1)]
    simp only [List.isEmpty_nil, ↓reduceIte, List.mem_filter, hk', true_and]
    simp only [lostDefs, List.contains_eq_mem, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, List.mem_flatMap, not_exists, not_and]
    intro hcl
    obtain ⟨y, hy, hv⟩ := hA _ (hC3 _ hcur ins hins k hk hcl).choose_spec.1 _
      (hC3 _ hcur ins hins k hk hcl).choose_spec.2
    exact fun h => h e.value ⟨y, hy, hv⟩ hk

/-- **The final spill round.** Every rewritten block starts from equations whose values, when
current at the block (`C j`), are OK in the filtered holds traversal. -/
theorem insertSpills_reuseF (t : Trace) (origin : Array (List Nat)) {original g : XFunction}
    {spilled : IndexSet} {round n : Nat} (hpred : LivenessSound.PredWF original)
    (hdefs : ∀ (j : Nat) (b : XBlock), original.blocks[j]? = some b →
      ∀ ins ∈ b.instructions, ∀ x ∈ xtlDefs ins, x < original.variables.size)
    (hroot : ∀ x, original.variables.size ≤ x → NonRoot origin x)
    (hA : ∀ (b : Bool) (s0 s1 : SpillState) (xs : List XInstruction),
      (xs.forM (spillStep spilled (SpillTraversal.roundAge round) b)).run s0 = .ok ((), s1) →
      ∀ x ∈ xs, ∀ v ∈ xtlDefs x, ∃ y ∈ s1.code.toList, v ∈ xtlDefs y)
    (C : Nat → Nat → Prop)
    (hedge : ∀ (p : Nat) (b0 : XBlock), original.blocks[p]? = some b0 → ∀ j ∈ b0.successors,
      ∀ v, C j v →
        ((SpillTraversal.Single original p → C p v) ∨ ∃ y ∈ b0.instructions, v ∈ xtlDefs y) ∧
        (∀ y ∈ b0.instructions, ∀ d ∈ xtlDefs y, d ≠ v →
          ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD []) ∧
        (∀ ins, PTree.get b0.source t.source.fn_code = some ins →
          ∀ k ∈ origin[v]?.getD [], k ∈ closedDefs ins → ∃ y ∈ b0.instructions, v ∈ xtlDefs y))
    (h : insertSpills original spilled round = .ok (g, n)) :
    ∀ (j : Nat) (b : XBlock), g.blocks[j]? = some b →
      ∃ (b0 : XBlock) (s0 s1 : SpillState), original.blocks[j]? = some b0 ∧ s0.code = #[] ∧
        original.variables.size ≤ s0.variables.size ∧
        (b0.instructions.forM (spillStep spilled (SpillTraversal.roundAge round)
          (touchesOutside b0))).run s0 = .ok ((), s1) ∧
        b.instructions = s1.code.toList ∧
        ReuseF origin original.variables.size (C j) s0.equations
          ((holdsTraversal g.blocks (holdsStep origin) (holdsClose t origin)
            (g.entry :: (List.range g.blocks.size).filter (fun index =>
              (g.blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false) ++
              List.range g.blocks.size) {}
            (Array.replicate g.blocks.size {}) (Array.replicate g.blocks.size {})).1[j]?.getD {})
          s0.variables := by
  let N := original.variables.size
  obtain ⟨fin, -, -, hall⟩ := SpillTraversal.insertSpills_runsIx (original := original)
    (spilled := spilled) (step := holdsStep origin) (close := holdsClose t origin)
    (I := fun j E H vs => ReuseF origin N (C j) E H vs ∧
      (E ≠ [] → SpillTraversal.Single original j))
    (S := fun s => N ≤ s.variables.size)
    (R := fun s s' => s.variables.size ≤ s'.variables.size) round hpred
    (fun _ _ _ => ⟨fun e he => by simp at he, fun h => absurd rfl h⟩) (fun _ _ h => h)
    (fun _ => Nat.le_refl _) (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) (fun _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ hR hI => ⟨fun e he => let ⟨a, b, c⟩ := hI.1 e he;
      ⟨a, Nat.lt_of_lt_of_le b hR, c⟩, hI.2⟩)
    (fun index block hblock s0 s1 H hS hc hI hr => by
      have hI' : ReuseF origin N (fun v => SpillTraversal.Single original index → C index v)
          s0.equations H s0.variables := fun e he => by
        obtain ⟨a, b, c⟩ := hI.1 e he
        exact ⟨a, b, fun hB => c (hB (hI.2 fun h => by rw [h] at he; cases he))⟩
      have hA' := hA _ s0 s1 block.instructions hr
      refine ⟨?_, ?_, fun j hj hsj => ⟨?_, fun _ => hsj⟩⟩
      · exact (edge_reuse t origin hroot spilled _ block (hdefs index block hblock) s0 s1 H hS hc
          hI' hr hA' (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ h => h.elim)).1
      · exact (edge_reuse t origin hroot spilled _ block (hdefs index block hblock) s0 s1 H hS hc
          hI' hr hA' (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ h => h.elim)).2.1
      · exact (edge_reuse t origin hroot spilled _ block (hdefs index block hblock) s0 s1 H hS hc
          hI' hr hA' (C j) (fun v hv => (hedge index block hblock j hj v hv).1)
          (fun v hv => (hedge index block hblock j hj v hv).2.1)
          (fun v hv => (hedge index block hblock j hj v hv).2.2)).2.2)
    (Nat.le_refl _) h
  intro j b hb
  obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc, hE, hr, hcode, hinc, -⟩ := hall j b hb
  rw [hb] at hb'; cases hb'
  refine ⟨b0, s0, s1, hb0, hc, hS0, hr, hcode, ?_⟩
  rcases hinc with hn | ⟨hI, -⟩
  · rw [hE, hn]; intro e he; simp at he
  · rw [hE]; exact hI.1

end Edge



section Appear

open ShapeWebsProof

/-- `m` only appends code. -/
def Ext {α : Type} (m : SpillM α) : Prop :=
  Run m (fun s _ s' => ∃ o, s'.code.toList = s.code.toList ++ o)

theorem ext_bind {α β : Type} {m : SpillM α} {f : α → SpillM β} (h1 : Ext m)
    (h2 : ∀ a, Ext (f a)) : Ext (m >>= f) :=
  (Run.bind h1 h2).mono fun _ _ _ ⟨_, _, ⟨o1, h1⟩, ⟨o2, h2⟩⟩ => ⟨o1 ++ o2, by rw [h2, h1]; simp⟩

theorem ext_pure {α : Type} (a : α) : Ext (Pure.pure a : SpillM α) :=
  (Run.pure a).mono fun _ _ _ ⟨_, h⟩ => by subst h; exact ⟨[], by simp⟩

theorem ext_modify (f : SpillState → SpillState) (hf : ∀ s, (f s).code = s.code) :
    Ext (modify f : SpillM Unit) :=
  (Run.modify f).mono fun s _ s' h => by subst h; exact ⟨[], by rw [hf]; simp⟩

theorem ext_throw {α : Type} (e : String) : Ext (throw e : SpillM α) := Run.throw e _

theorem ext_emit (x : XInstruction) : Ext (emitSpill x) :=
  (run_emitSpill x).mono fun s _ s' h => by subst h; exact ⟨[x], by simp⟩
theorem ext_kill (v : Nat) : Ext (killValue v) := ext_modify _ fun _ => rfl
theorem ext_remember (v t : Nat) : Ext (rememberValue v t) := ext_modify _ fun _ => rfl

theorem ext_map {α β : Type} (g : α → β) {m : SpillM α} (h : Ext m) : Ext (g <$> m) := by
  rw [← bind_pure_comp]; exact ext_bind h fun _ => ext_pure _

theorem ext_reload (spilled : IndexSet) (v : Nat) : Ext (reloadValue spilled v) :=
  (run_reloadValue spilled v).mono fun _ r _ h => by
    rcases h.2 with ⟨hc, -⟩ | ⟨hc, -⟩
    · exact ⟨[], by rw [hc]; simp⟩
    · exact ⟨[.reload v r], by rw [hc]; simp⟩

theorem ext_save (spilled : IndexSet) (v : Nat) : Ext (saveValue spilled v) :=
  (run_saveValue spilled v).mono fun _ _ _ h => ⟨[], by rw [h.1]; simp⟩

theorem ext_spillTemporary (v : Nat) : Ext (spillTemporary v) :=
  (run_spillTemporary v).mono fun _ _ _ h => by rw [h.2.choose_spec]; exact ⟨[], by simp⟩

theorem ext_mapM {α β : Type} {f : α → SpillM β} (hf : ∀ a, Ext (f a)) :
    ∀ l : List α, Ext (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact ext_pure _
  | a :: l => by
      simp only [List.mapM_cons]
      exact ext_bind (hf a) fun b => ext_bind (ext_mapM hf l) fun bs => ext_pure _

theorem ext_forM {α : Type} {f : α → SpillM PUnit} (hf : ∀ a, Ext (f a)) :
    ∀ l : List α, Ext (l.forM f)
  | [] => ext_pure _
  | a :: l => by
      unfold List.forM
      exact ext_bind (hf a) fun _ => ext_forM hf l

theorem ext_reloadBuiltin (spilled : IndexSet) :
    ∀ a : Common.AST.builtin_arg Nat, Ext (reloadBuiltin spilled a)
  | .BA v => by
      unfold reloadBuiltin
      exact ext_bind (ext_reload spilled v) fun _ => ext_pure _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact ext_bind (ext_reloadBuiltin spilled h) fun _ =>
        ext_bind (ext_reloadBuiltin spilled l) fun _ => ext_pure _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact ext_bind (ext_reloadBuiltin spilled h) fun _ =>
        ext_bind (ext_reloadBuiltin spilled l) fun _ => ext_pure _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact ext_pure _

theorem ext_saveBuiltin (spilled : IndexSet) :
    ∀ r : Common.AST.builtin_res Nat, Ext (saveBuiltin spilled r)
  | .BR v => by
      unfold saveBuiltin
      exact ext_bind (ext_save spilled v) fun _ => ext_pure _
  | .BR_none => by unfold saveBuiltin; exact ext_pure _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact ext_bind (ext_saveBuiltin spilled h) fun _ =>
        ext_bind (ext_saveBuiltin spilled l) fun _ => ext_pure _

theorem ext_spillInstruction (spilled : IndexSet) (maxAge : Nat) (x : XInstruction) :
    Ext (spillInstruction spilled maxAge x) := by
  unfold spillInstruction
  refine ext_bind (ext_modify _ fun _ => rfl) fun _ => ?_
  split
  all_goals repeat' first
    | exact ext_pure _
    | exact ext_throw _
    | exact ext_emit _
    | exact ext_kill _
    | exact ext_remember _ _
    | exact ext_reload _ _
    | exact ext_save _ _
    | exact ext_modify _ fun _ => rfl
    | exact ext_mapM (ext_reload _) _
    | exact ext_mapM (ext_reloadBuiltin _) _
    | exact ext_saveBuiltin _ _
    | exact ext_forM ext_kill _
    | exact ext_forM ext_emit _
    | exact ext_spillTemporary _
    | refine ext_bind ?_ fun _ => ?_
    | refine ext_map _ ?_
    | split

theorem ext_mem {α : Type} {m : SpillM α} (h : Ext m) {s s' : SpillState} {a : α}
    (hr : m.run s = .ok (a, s')) {y : XInstruction} (hy : y ∈ s.code.toList) :
    y ∈ s'.code.toList := by
  obtain ⟨o, ho⟩ := h s a s' hr
  rw [ho]; exact List.mem_append_left _ hy

end Appear

section Live

open OperandChains SpillLiveness LivenessSound ShapeMatching

/-- In a block shaped like a builtin, a non-move instruction is that builtin or the branch. -/
theorem builtin_tok {ef : external_function} {args : List (builtin_arg reg)}
    {res : builtin_res reg} {n : RTL.node} {l : List XInstruction}
    (hT : TShaped (.Ibuiltin ef args res n) (l.map xtok)) {x : XInstruction} (hx : x ∈ l)
    (hmv : xtok x ≠ .mv) : xtok x = .builtin ef ∨ xtok x = .branch n := by
  obtain ⟨ms, ms', h1, h2, he⟩ := hT
  have hm : xtok x ∈ l.map xtok := List.mem_map_of_mem hx
  rw [he] at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((hm | hm | hm) | hm)
  · exact absurd (h1 _ hm) hmv
  · exact .inl hm
  · exact absurd (h2 _ hm) hmv
  · exact .inr hm

/-- An operand of the core instruction is read by it. -/
theorem pairs_luse {ins : RTL.instruction} {l : List XInstruction}
    (hT : TShaped ins (l.map xtok)) {x : XInstruction} (hx : x ∈ l) (hmv : xtok x ≠ .mv)
    {p : reg × Nat} (hp : p ∈ operandPairs ins x) : LUse x p.2 := by
  unfold operandPairs at hp
  split at hp
  · rename_i sg ros args d s sg' tgt xargs res
    simp only [LUse, instructionUses, List.mem_append]
    rcases List.mem_append.1 hp with h | h
    · exact .inl (List.of_mem_zip h).2
    · cases ros <;> cases tgt <;> simp [targetPairs] at h
      subst h; simp [targetUses]
  · rename_i sg ros args sg' tgt xargs
    simp only [LUse, instructionUses, List.mem_append]
    rcases List.mem_append.1 hp with h | h
    · exact .inl (List.of_mem_zip h).2
    · cases ros <;> cases tgt <;> simp [targetPairs] at h
      subst h; simp [targetUses]
  · cases hp
  · rename_i ef args res n ef' xargs xres hne
    rcases builtin_tok hT hx hmv with h | h
    · simp only [xtok, Tok.builtin.injEq] at h
      subst h
      have h2 := (List.of_mem_zip hp).2
      cases ef' <;> first
        | exact (hne _ _ _ rfl).elim
        | exact h2
    · simp [xtok] at h
  · unfold ShapeWebs.argPairs at hp
    split at hp
    all_goals first
      | (simp only [List.not_mem_nil] at hp)
      | (simp only [LUse, instructionUses]; exact (List.of_mem_zip hp).2)
      | (simp only [LUse, instructionUses, List.mem_cons]; exact (List.of_mem_zip hp).2)
      | (simp only [List.mem_singleton] at hp; subst hp; simp [LUse, instructionUses])
      | (simp only [LUse, instructionUses]; exact List.mem_of_mem_zip_right hp)

theorem flowSrc_live (f : XFunction) {y : XInstruction} (hmv : xtok y = .mv) (hwf : ParmoveWF y)
    {A : IndexSet} (hc : LiveCond f A y) {w : Nat} (hw : w ∈ A) :
    ShapeKeys.flowSrc y w ∈ liveBefore f y A := by
  apply live_exact f A y hc
  cases y with
  | move a d | reload a d | spill a d =>
      simp only [ShapeKeys.flowSrc]
      by_cases h : w = d
      · simp [h, LUse, instructionUses]
      · simp only [h, ↓reduceIte]; exact .inl ⟨hw, h⟩
  | parmove ss ds t1 t2 =>
      simp only [ShapeKeys.flowSrc]
      split
      · rename_i j hj
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
        have hlt' : j < ss.length := by simp only [ParmoveWF] at hwf; omega
        rw [List.getElem?_eq_getElem hlt', Option.getD_some]
        exact .inr (by simp [LUse, instructionUses])
      · rename_i hj
        refine .inl ⟨hw, fun hd => ?_⟩
        rw [List.findIdx?_eq_none_iff] at hj
        exact absurd (hj w hd) (by simp)
  | _ => cases hmv

theorem elim_chain_live (f : XFunction) : ∀ (l : List XInstruction) (A : IndexSet)
    (P Q : List XInstruction) (x : XInstruction) (v : Nat),
    (∀ i ∈ l, ParmoveWF i ∧ isSpillCode i = false) → eliminateBlock f l A = P ++ x :: Q →
    (∀ y ∈ P, xtok y = .mv ∧ ParmoveWF y) → LUse x v →
    chain P v ∈ l.foldr (liveBefore f) A
  | [], A, P, Q, x, v, _, h, _, _ => by
      simp [eliminateBlock] at h
  | i :: rest, A, P, Q, x, v, hwf, h, hP, hu => by
      rw [SlotShape.eliminateBlock_cons] at h
      rw [List.foldr_cons]
      have hsub := eliminate_sub f i (rest.foldr (liveBefore f) A) (hwf i (by simp)).1
      have hwf' : ∀ j ∈ rest, ParmoveWF j ∧ isSpillCode j = false :=
        fun j hj => hwf j (List.mem_cons_of_mem _ hj)
      rcases elim_cases f i (rest.foldr (liveBefore f) A) with he | ⟨ins, he⟩
      · rw [he, List.nil_append] at h
        rw [he] at hsub
        exact hsub _ (elim_chain_live f rest A P Q x v hwf' h hP hu)
      · rw [he] at h hsub
        have hc := liveCond_of_elim f i _ ins (hwf i (by simp)).2 (by rw [he]; simp)
        simp only [List.foldr_cons, List.foldr_nil] at hsub
        cases P with
        | nil =>
            simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact hsub _ (live_exact f _ _ hc v (.inr hu))
        | cons y P' =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨hyi, h⟩ := h
            subst hyi
            have ih := elim_chain_live f rest A P' Q x v hwf' h
              (fun z hz => hP z (List.mem_cons_of_mem _ hz)) hu
            have hy := hP _ List.mem_cons_self
            refine hsub _ ?_
            rw [ElimOperandsProof.chain_cons]
            exact flowSrc_live f hy.1 hy.2 hc ih

end Live

section Assembly

open OperandChains OperandChainsProof TraceConflicts SpillLiveness LivenessSound

/-- **Definitions survive spilling (statement).** Every variable an original instruction defines
is defined by the code its rewriting emits. -/
def DefsAppear : Prop :=
  ∀ (spilled : IndexSet) (maxAge : Nat) (b : Bool) (s0 s1 : SpillState) (xs : List XInstruction),
    (xs.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1) →
    ∀ x ∈ xs, ∀ v ∈ xtlDefs x, ∃ y ∈ s1.code.toList, v ∈ xtlDefs y


theorem saveBuiltin_defs (spilled : IndexSet) :
    ∀ (a : builtin_res Nat) {s s' : SpillState} {r : builtin_res Nat × List XInstruction},
      (saveBuiltin spilled a).run s = .ok (r, s') →
      ∀ v ∈ params_of_builtin_res a, v ∈ params_of_builtin_res r.1 ∨ ∃ y ∈ r.2, v ∈ xtlDefs y
  | .BR x, s, s', r, h => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := OperandChainsProof.run_bind h
      obtain ⟨rfl, rfl⟩ := OperandChainsProof.run_pure h
      intro v hv
      simp only [params_of_builtin_res, List.mem_singleton] at hv
      subst hv
      rcases (ShapeWebsProof.run_saveValue spilled v _ p _ h1).2.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl (by simp [params_of_builtin_res])
      · exact .inr ⟨_, List.mem_singleton_self _, by simp [xtlDefs]⟩
  | .BR_none, s, s', r, h => by
      intro v hv; simp [params_of_builtin_res] at hv
  | .BR_splitlong hi lo, s, s', r, h => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := OperandChainsProof.run_bind h
      obtain ⟨q, s2, h2, h⟩ := OperandChainsProof.run_bind h
      obtain ⟨rfl, rfl⟩ := OperandChainsProof.run_pure h
      intro v hv
      simp only [params_of_builtin_res, List.mem_append] at hv
      rcases hv with hv | hv
      · rcases saveBuiltin_defs spilled hi h1 v hv with h | ⟨y, hy, hvy⟩
        · exact .inl (by simp [params_of_builtin_res, h])
        · exact .inr ⟨y, List.mem_append_left _ hy, hvy⟩
      · rcases saveBuiltin_defs spilled lo h2 v hv with h | ⟨y, hy, hvy⟩
        · exact .inl (by simp [params_of_builtin_res, h])
        · exact .inr ⟨y, List.mem_append_right _ hy, hvy⟩

/-- Emitting `y` and then running code that only appends: `y` is in the final code. -/
theorem emit_mem {α : Type} {y : XInstruction} {k : PUnit → SpillM α} (hk : Ext (k ()))
    {s s' : SpillState} {a : α} (h : (emitSpill y >>= k).run s = .ok (a, s')) :
    y ∈ s'.code.toList := by
  obtain ⟨u, s1, h1, h⟩ := OperandChainsProof.run_bind h
  have := OperandChainsProof.run_emit h1; subst this
  exact ext_mem hk h (by simp)

/-- The save-and-emit tail of a builtin. -/
theorem builtin_tail_defs (spilled : IndexSet) (ef : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat) {β : Type}
    (tail : List XInstruction → SpillM β)
    (hta : ∀ (after : List XInstruction) (s s' : SpillState) (b : β),
      (tail after).run s = .ok (b, s') → ∀ y ∈ s.code.toList ++ after, y ∈ s'.code.toList)
    {s s' : SpillState} {b : β}
    (h : (saveBuiltin spilled res >>= fun p => match p with
      | (result, after) => emitSpill (.builtin ef args result) >>= fun _ => tail after).run s =
        .ok (b, s')) :
    ∀ v ∈ params_of_builtin_res res, ∃ y ∈ s'.code.toList, v ∈ xtlDefs y := by
  obtain ⟨⟨r, after⟩, s1, h1, h⟩ := OperandChainsProof.run_bind h
  obtain ⟨u, s2, h2, h⟩ := OperandChainsProof.run_bind h
  have := OperandChainsProof.run_emit h2; subst this
  intro v hv
  rcases saveBuiltin_defs spilled res h1 v hv with hr | ⟨y, hy, hvy⟩
  · exact ⟨.builtin ef args r, hta after _ _ _ h _ (by simp), by simpa [xtlDefs] using hr⟩
  · exact ⟨y, hta after _ _ _ h _ (by simp [hy]), hvy⟩

theorem tail_plain (after : List XInstruction) (s s' : SpillState) (b : PUnit)
    (h : (after.forM emitSpill).run s = .ok (b, s')) :
    ∀ y ∈ s.code.toList ++ after, y ∈ s'.code.toList := by
  rw [(OperandChainsProof.run_forM_emit after h).1]; exact fun _ h => h

theorem tail_bind {β : Type} {k : SpillM β} (hk : Ext k) (after : List XInstruction)
    (s s' : SpillState) (b : β)
    (h : (after.forM emitSpill >>= fun _ => k).run s = .ok (b, s')) :
    ∀ y ∈ s.code.toList ++ after, y ∈ s'.code.toList := by
  obtain ⟨u, s1, h1, h⟩ := OperandChainsProof.run_bind h
  intro y hy
  exact ext_mem hk h (tail_plain after s s1 u h1 y hy)

theorem spillInstruction_defs (spilled : IndexSet) (maxAge : Nat) (x : XInstruction)
    {s s' : SpillState} (hr : (spillInstruction spilled maxAge x).run s = .ok ((), s')) :
    ∀ v ∈ xtlDefs x, ∃ y ∈ s'.code.toList, v ∈ xtlDefs y := by
  have hop : ∀ a, ShapeWebsProof.OpR a s s' → a ∈ xtlDefs x → ∃ y ∈ s'.code.toList, a ∈ xtlDefs y := by
    intro a ⟨_, o, ho, _, d', ⟨pre, w, _, hwd, hend⟩, _⟩ _
    rcases hend with ⟨rfl, rfl⟩ | rfl
    · exact ⟨w, by rw [ho]; simp, by rw [ShapeWebsProof.xtlDefs_eq, hwd]; simp⟩
    · exact ⟨.spill d' a, by rw [ho]; simp, by simp [xtlDefs]⟩
  cases x with
  | op o args a =>
      intro v hv
      simp only [xtlDefs, List.mem_singleton] at hv; subst hv
      exact hop v (ShapeWebsProof.run_spill_op spilled maxAge o args v s () s' hr) (by simp [xtlDefs])
  | load c ad args a =>
      intro v hv
      simp only [xtlDefs, List.mem_singleton] at hv; subst hv
      exact hop v (ShapeWebsProof.run_spill_load spilled maxAge c ad args v s () s' hr) (by simp [xtlDefs])
  | move src d =>
      intro v hv
      simp only [xtlDefs, List.mem_singleton] at hv; subst hv
      unfold spillInstruction at hr
      obtain ⟨_, s1, -, h⟩ := OperandChainsProof.run_bind hr
      dsimp only at h
      split at h
      · obtain ⟨_, s2, -, h⟩ := OperandChainsProof.run_bind h
        exact ⟨_, emit_mem (ext_modify (fun state : SpillState => { state with equations := [] })
          fun _ => rfl) h, by simp [xtlDefs]⟩
      split at h
      · obtain ⟨t, s2, -, h⟩ := OperandChainsProof.run_bind h
        exact ⟨_, emit_mem (ext_bind (ext_kill _) fun _ => ext_remember _ _) h, by simp [xtlDefs]⟩
      · exact ⟨_, emit_mem (ext_kill _) h, by simp [xtlDefs]⟩
  | parmove ss ds t1 t2 =>
      intro v hv
      unfold spillInstruction at hr
      obtain ⟨_, s1, -, h⟩ := OperandChainsProof.run_bind hr
      exact ⟨_, emit_mem (ext_forM ext_kill _) h, hv⟩
  | call sg tgt args res =>
      intro v hv
      unfold spillInstruction at hr
      obtain ⟨_, s1, -, h⟩ := OperandChainsProof.run_bind hr
      obtain ⟨_, s2, -, h⟩ := OperandChainsProof.run_bind h
      dsimp only at h
      split at h
      all_goals
        obtain ⟨tgt', s3, -, h⟩ := OperandChainsProof.run_bind h
        exact ⟨_, emit_mem (by exact ext_modify _ fun _ => rfl) h, hv⟩
  | builtin ef args res =>
      intro v hv
      unfold spillInstruction at hr
      obtain ⟨_, s1, -, h⟩ := OperandChainsProof.run_bind hr
      cases ef
      all_goals dsimp only at h
      all_goals first
        | exact builtin_tail_defs spilled _ args res _ tail_plain h v hv
        | exact builtin_tail_defs spilled _ args res _ (tail_bind (ext_pure _)) h v hv
        | (obtain ⟨args', s2, -, h⟩ := OperandChainsProof.run_bind h
           first
             | exact builtin_tail_defs spilled _ args' res _ tail_plain h v hv
             | exact builtin_tail_defs spilled _ args' res _ (tail_bind (ext_pure _)) h v hv
             | exact builtin_tail_defs spilled _ args' res _
                 (tail_bind (by exact ext_modify _ fun _ => rfl)) h v hv)
        | (obtain ⟨_, s2, -, h⟩ := OperandChainsProof.run_bind h
           obtain ⟨args', s3, -, h⟩ := OperandChainsProof.run_bind h
           first
             | exact builtin_tail_defs spilled _ args' res _ tail_plain h v hv
             | exact builtin_tail_defs spilled _ args' res _ (tail_bind (ext_pure _)) h v hv
             | exact builtin_tail_defs spilled _ args' res _
                 (tail_bind (by exact ext_modify _ fun _ => rfl)) h v hv)
        | (obtain ⟨_, s2, -, h⟩ := OperandChainsProof.run_bind h
           exact builtin_tail_defs spilled _ args res _ tail_plain h v hv)
  | reload a d | spill a d =>
      intro v _
      unfold spillInstruction at hr
      obtain ⟨_, s1, -, h⟩ := OperandChainsProof.run_bind hr
      exact ShapeWebsProof.Run.throw (R := fun _ _ s' => ∃ y ∈ s'.code.toList, v ∈ xtlDefs y) _ s1 () s' h
  | _ => intro v hv; simp [xtlDefs] at hv

theorem ext_spillStep (spilled : IndexSet) (maxAge : Nat) (b : Bool) (x : XInstruction) :
    Ext (spillStep spilled maxAge b x) :=
  ShapeWebsProof.Run.spillStep (ext_spillInstruction spilled maxAge x) fun _ _ h => by
    cases b <;> exact h

theorem defsAppear : DefsAppear := by
  intro spilled maxAge b s0 s1 xs
  induction xs generalizing s0 with
  | nil => intro _ x hx; cases hx
  | cons x xs ih =>
      intro hr y hy v hv
      obtain ⟨u, s2, h1, h2⟩ := OperandChainsProof.run_bind (show
        (spillStep spilled maxAge b x >>= fun _ => xs.forM (spillStep spilled maxAge b)).run s0
          = .ok ((), s1) from hr)
      rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨t1, h1', rfl⟩ := SpillStep.spillStep_run h1
        obtain ⟨z, hz, hvz⟩ := spillInstruction_defs spilled maxAge y h1' v hv
        exact ⟨z, ext_mem (ext_forM (ext_spillStep spilled maxAge b) xs) h2 (by simpa using hz), hvz⟩
      · exact ih s2 h2 y hy v hv

/-- **Operand roots are current (statement).** In a covered or call-like non-entry block of the
dead-code-eliminated first XTL, the range root an operand of the core instruction is read from is
`Current` at the block. -/
def UseCurrent (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? = some b →
      i ≠ t.initial.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins →
      (ShapeKeys.Covered ins ∨ CallPremises.CallLike ins) →
    ∀ pre x post, b.instructions = pre ++ x :: post → ShapeMatching.xtok x ≠ .mv →
    ∀ p ∈ operandPairs ins x, Current t origin i (useRoot t i p.1)

open ElimOperandsProof EntryLiveRoots EntryBlockProof in
/-- **The root a block reads a register from is current.** In a covered or call-like non-entry
block of the dead-code-eliminated first XTL, a register the RTL instruction reads whose root
reaches a reader `x` through moves `P` is `Current` at the block: its origin is the register, and
it is live at the block start. -/
theorem current_useRoot {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (hor : rangeOrigins t = .ok origin)
    {i : Nat} {b : XBlock} (hb : (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? = some b)
    (hi : i ≠ t.initial.entry) {ins : RTL.instruction}
    (hget : PTree.get b.source f.fn_code = some ins) {r : reg} (hr : r ∈ RTL.instr_uses ins)
    {P Q : List XInstruction} {x : XInstruction} {v : Nat}
    (hcode : b.instructions = P ++ x :: Q) (hP : ∀ y ∈ P, ShapeMatching.xtok y = .mv) (hu : LUse x v)
    (hch : chain P v = useRoot t i r) :
    origin[useRoot t i r]? = some [regKey r] ∧ Current t origin i (useRoot t i r) := by
  obtain ⟨types0, htypes0, hinit0, -, -⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes0
  obtain ⟨hwf0, hno0, hpred0, -, -⟩ := Outcome.of_ok (buildXTL_spec cfg f types0 hwt) hinit0
  obtain ⟨hwf1, -, -, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  have hbmem : b ∈ (eliminateDeadCode t.initial t.initialLiveness).1.blocks.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  have hpost0 := (LivenessSound.trace_liveness cfg context f t ht hpred0).1
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := ShapeWebsProof.trace_parts ht
  obtain ⟨R, P', I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  have hDb := eliminateDeadCode_blocks t.initial t.initialLiveness i
  rw [hDb] at hb
  obtain ⟨bX, hbX, rfl⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧
      b = eliminatedBlock t.initial t.initialLiveness i bX := by
    cases hX' : t.initial.blocks[i]? with
    | none => rw [hX'] at hb; cases hb
    | some bX => rw [hX'] at hb; cases hb; exact ⟨bX, rfl, rfl⟩
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, -⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  have hins : ins = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    simp only [eliminatedBlock] at hget
    rw [hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  subst hins
  -- the range root of the register
  have hc := makeBlock_uses hmk r hr
  obtain ⟨index, hidx⟩ : ∃ index, (entryOf t.ranges i).before[regKey r]? = some index :=
    Option.isSome_iff_exists.1 (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact hc)
  have hroot : useRoot t i r = rangeRoot t.ranges.parents index := by
    simp only [useRoot]; rw [show (t.ranges.entries[i]?.getD {}) = entryOf t.ranges i from rfl,
      hidx]; rfl
  have hor' : regKey r ∈ origin[useRoot t i r]?.getD [] := by
    cases he : t.ranges.entries[i]? with
    | none => simp [entryOf, he] at hidx
    | some e =>
        have hidx' : e.before[regKey r]? = some index := by simpa [entryOf, he] using hidx
        have hm : e.before ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
            [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList := by
          refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, ?_, by simp⟩)
          exact Array.mem_toList_iff.2 (Array.mem_of_getElem? he)
        rw [hroot]; exact origin_key ht hor hm hidx'
  have hlab : origin[useRoot t i r]? = some [regKey r] := by
    cases hl : origin[useRoot t i r]? with
    | none => rw [hl] at hor'; cases hor'
    | some l =>
        rw [hl] at hor'
        rcases EntryObligation.origin_sound hor _ _ hl with rfl | ⟨k, rfl, -⟩
        · cases hor'
        · simp only [Option.getD_some, List.mem_singleton] at hor'; rw [hor']
  refine ⟨hlab, ⟨regKey r, index, hlab, hidx, hroot.symm⟩, ?_⟩
  -- liveness at the block start
  have hbins : (eliminatedBlock t.initial t.initialLiveness i bX).instructions =
      eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {}) := by
    simp only [eliminatedBlock]; rw [hinsX]
  have hXmem : bX ∈ t.initial.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hbX)
  have hlive := elim_chain_live t.initial code _ P Q x v
    (fun k hk => by
      rw [← hinsX] at hk
      exact ⟨SpillLiveness.parmoveWF_of_wf ((hwf0.2 bX hXmem).2 k hk), hno0 bX hXmem k hk⟩)
    (by rw [← hbins]; exact hcode)
    (fun y hy => ⟨hP y hy, SpillLiveness.parmoveWF_of_wf ((hwf1.2 _ hbmem).2 y
      (by rw [hcode]; exact List.mem_append_left _ hy))⟩) hu
  rw [← hch]
  have := (hpost0 i bX hbX).2 _ (by rw [hinsX]; exact hlive)
  exact LivenessSound.contains_iff.2 this

/-- **`UseCurrent`.** -/
theorem useCurrent (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    UseCurrent cfg context f := by
  intro t origin ht hor i b hb hi ins hget hcov pre x post hcode hx p hp
  have hne : operandPairs ins x ≠ [] := fun h => by rw [h] at hp; cases hp
  obtain ⟨hpre, hch⟩ := ElimOperandsProof.elimOperands cfg context f t origin ht hor i b hb hi ins
    hget hcov pre x post hcode hx hne
  obtain ⟨types0, htypes0, hinit0, -, -⟩ := SpillLiveness.trace_initial ht
  have hX1 : ShapeMatching.XShapedFn f (eliminateDeadCode t.initial t.initialLiveness).1 :=
    (ShapeMatching.buildXTL_shaped cfg f types0 hinit0).of_rel
      (ShapeMatching.eliminateDeadCode_rel _ _)
  have hT := hX1.shape b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) ins hget
  exact (current_useRoot ht hor hb hi hget (ElimOperandsProof.operandPairs_uses hp) hcode hpre
    (pairs_luse hT (by rw [hcode]; simp) hx hp) (hch p hp).1).2

theorem mem_holdsOf {origin : Array (List Nat)} {k c : Nat} (h : k ∈ origin[c]?.getD [])
    (H : Holds) : k ∈ holdsOf origin H c := by
  unfold holdsOf
  cases hc : origin[c]? with
  | none => rw [hc] at h; cases h
  | some l =>
      rw [hc] at h
      cases l with
      | nil => cases h
      | cons k' l => exact h

theorem holdsOf_nonroot {origin : Array (List Nat)} {c : Nat} (h : NonRoot origin c) (H : Holds) :
    holdsOf origin H c = H.getD c [] := by
  unfold holdsOf
  cases hc : origin[c]? with
  | none => rfl
  | some l =>
      cases l with
      | nil => rfl
      | cons k l => exact absurd hc (h k l)

/-- **The reuse invariant of the trace.** Variables from the first XTL's size on are not roots;
the final round is the first XTL, or a spill round of it whose every block starts from equations
OK in the annotation's holds for the values current at the block. -/
theorem trace_reuseF {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} (hDA : DefsAppear) {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (ho : rangeOrigins t = .ok origin) :
    (∀ x, (eliminateDeadCode t.initial t.initialLiveness).1.variables.size ≤ x →
      NonRoot origin x) ∧
    (t.function = (eliminateDeadCode t.initial t.initialLiveness).1 ∨
      ∃ (sp : IndexSet) (rd n : Nat),
        insertSpills (eliminateDeadCode t.initial t.initialLiveness).1 sp rd = .ok (t.function, n) ∧
        ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b →
          ∃ (b0 : XBlock) (s0 s1 : SpillState),
            (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? = some b0 ∧
            s0.code = #[] ∧
            (eliminateDeadCode t.initial t.initialLiveness).1.variables.size ≤ s0.variables.size ∧
            (b0.instructions.forM (spillStep sp (SpillTraversal.roundAge rd)
              (touchesOutside b0))).run s0 = .ok ((), s1) ∧
            b.instructions = s1.code.toList ∧
            ReuseF origin (eliminateDeadCode t.initial t.initialLiveness).1.variables.size
              (Current t origin i) s0.equations ((holdsAtBlocks t origin).1[i]?.getD {})
              s0.variables) := by
  have hEC := StartCurrentProof.edgeCurrent cfg context f
  obtain ⟨types, htypes, hinit, -, instrs, hsplitT⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -, -⟩ := Outcome.of_ok (buildXTL_spec cfg f types hwt) hinit
  let X1 := (eliminateDeadCode t.initial t.initialLiveness).1
  obtain ⟨hwf1, -, hvars1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  have hpred1 : LivenessSound.PredWF X1 :=
    LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
  obtain ⟨-, -, -, -, hsrc⟩ := ShapeWebsProof.trace_parts ht
  obtain ⟨R, P, I, entry, -, code, hsplit0, -, -, hentry0, -, hlast0, hRV, -⟩ :=
    EntryBlockProof.buildXTL_entry hinit
  rw [hsplitT] at hsplit0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit0
  obtain ⟨hR0, -, -⟩ := hsplit0
  subst hR0
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  have hpsize : t.ranges.parents.size ≤ t.initial.variables.size := hown.sizes ▸ hRV
  have hdefs : ∀ (j : Nat) (b : XBlock), X1.blocks[j]? = some b →
      ∀ ins ∈ b.instructions, ∀ x ∈ xtlDefs ins, x < X1.variables.size := by
    intro j b hb ins hins x hx
    have hmem : b ∈ X1.blocks.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
    exact (hwf1.2 b hmem).2 ins hins |>.1 x (SpillReuseTrace.xtlDefs_sub_instrVars ins x hx)
  have hroot : ∀ x, X1.variables.size ≤ x → NonRoot origin x := by
    intro x hx k l hxl
    rw [hvars1] at hx
    rcases EntryObligation.origin_sound ho x _ hxl with hn | ⟨k', hk', hR⟩
    · cases hn
    · have := SpillReuseTrace.rangeOf_lt hown hgood hR
      omega
  have hsingle : ∀ p, SpillTraversal.Single X1 p → p ≠ t.initial.entry := by
    intro p hp' hpe
    subst hpe
    unfold SpillTraversal.Single at hp'
    rw [eliminateDeadCode_blocks, hentry0, hlast0] at hp'
    simp [eliminatedBlock] at hp'
  refine ⟨hroot, ?_⟩
  rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
  · exact .inl he
  refine .inr ⟨sp, rd, n, hs, ?_⟩
  exact insertSpills_reuseF t origin hpred1 hdefs hroot
    (fun b s0 s1 xs hr => hDA _ _ b s0 s1 xs hr) (Current t origin)
    (fun q b0 hb0 j hj v hv => by
      obtain ⟨h1, h2, h3⟩ := hEC t origin ht ho q b0 hb0 j hj v hv
      exact ⟨(Classical.em (SpillTraversal.Single X1 q)).elim
        (fun hq => (h1 (hsingle q hq)).imp (fun h _ => h) id) (fun hq => .inl fun h => absurd h hq),
        h2, h3⟩) hs

/-- **`StartChains` from its two pieces.** -/
theorem startChains_of {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} (hDA : DefsAppear) (hUC : UseCurrent cfg context f) :
    StartArgs.StartChains cfg context f := by
  intro t origin ht ho i b hb hi ins hins hcov pre x post hsplit hx p hp _
  have hEl := ElimOperandsProof.elimOperands cfg context f
  have hEC := StartCurrentProof.edgeCurrent cfg context f
  obtain ⟨types, htypes, hinit, -, instrs, hsplitT⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -, hsh0⟩ := Outcome.of_ok (buildXTL_spec cfg f types hwt) hinit
  let X1 := (eliminateDeadCode t.initial t.initialLiveness).1
  obtain ⟨hwf1, -, hvars1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  have hsh1 : LTLReady.EmitShape X1 := LTLReady.eliminateDeadCode_emitShape _ _ hsh0
  have hpred1 : LivenessSound.PredWF X1 :=
    LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
  have hX1 : ShapeMatching.XShapedFn f X1 :=
    (ShapeMatching.buildXTL_shaped cfg f types hinit).of_rel (ShapeMatching.eliminateDeadCode_rel _ _)
  have hent1 : X1.entry = t.initial.entry := rfl
  have hne : operandPairs ins x ≠ [] := fun h => by rw [h] at hp; cases hp
  obtain ⟨hroot, hfin⟩ := trace_reuseF hDA ht ho
  rcases hfin with he' | ⟨sp, rd, n, hs', hreuse⟩
  · rw [he'] at hb hi
    obtain ⟨hch, hor⟩ := (hEl t origin ht ho i b hb hi ins hins hcov pre x post hsplit hx hne).2 p hp
    rw [hch]; exact mem_holdsOf hor _
  obtain ⟨b0, s0, s1, hb0, hc0, hS0, hrun, hins', hR⟩ := hreuse i b hb
  have hrel := ShapeMatching.insertSpills_rel _ _ _ hs'
  have hent2 : t.function.entry = X1.entry := hrel.entry
  obtain ⟨b'', hb'', hsrcb, -⟩ := hrel.block i b0 hb0
  rw [hb] at hb''; cases hb''
  have hi1 : i ≠ t.initial.entry := by rw [← hent1, ← hent2]; exact hi
  have hins0 : PTree.get b0.source f.fn_code = some ins := by rw [← hsrcb]; exact hins
  have hT := hX1.shape b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0)) ins hins0
  have hEq : ∀ e ∈ s0.equations, X1.variables.size ≤ e.temporary ∧
      e.temporary < s0.variables.size := fun e he => ⟨(hR e he).1, (hR e he).2.1⟩
  have := block_chains hwf1 hsh1 hb0 hT (useRoot t i)
    (fun r => regKey r ∈ (origin[useRoot t i r]?.getD []) ∧ Current t origin i (useRoot t i r))
    (fun pre x post h1 h2 h3 => by
      obtain ⟨hm, hc⟩ := hEl t origin ht ho i b0 hb0 hi1 ins hins0 hcov pre x post h1 h2 h3
      exact ⟨hm, fun p hp => ⟨(hc p hp).1, (hc p hp).2,
        hUC t origin ht ho i b0 hb0 hi1 ins hins0 hcov pre x post h1 h2 p hp⟩⟩)
    hc0 hS0 hEq hrun pre x post (hins' ▸ hsplit) hx p hp
  obtain ⟨⟨hG, hcur⟩, hch | ⟨⟨e, he, het, hev⟩, -⟩⟩ := this
  · rw [hch]; exact mem_holdsOf hG _
  · have hok := (hR e he).2.2 (hev ▸ hcur)
    rw [← het, holdsOf_nonroot (hroot _ (hR e he).1)]
    have := hok _ (hev ▸ hG)
    exact this

/-- **`StartArgs.StartChains`, premise-free.** -/
theorem startChains (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    StartArgs.StartChains cfg context f :=
  startChains_of defsAppear (useCurrent cfg context f)

/-- **`ShapeWebs.StartArgs`, premise-free.** -/
theorem startArgs (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    ShapeWebs.StartArgs cfg context f :=
  StartArgs.startArgs_of (startChains cfg context f)

end Assembly
end CompCert4Lean.Allocator.Complete.StartChainsProof
