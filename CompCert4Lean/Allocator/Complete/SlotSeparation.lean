import CompCert4Lean.Allocator.Complete.TraceConflicts

/-!
# Separating stack-fixed variables (completeness plan §5.4)

`findColoring_proper` needs `SlotEdgesSeparated`: interfering stack-fixed variables have disjoint
slots. Outgoing slots of different calls can overlap, so this needs a liveness argument. This file
reduces it to block structure:

* `analyzeLiveness_least`: the computed liveness is below every post-fixpoint (Kleene).
* `out_dead`: if every block defines the outgoing-slot variables it uses (`SlotClosed`), removing
  them from every boundary set gives a post-fixpoint. So no outgoing-slot variable is live at a
  block boundary.
* `buildInterference_R`: every edge of the interference graph satisfies a symmetric relation
  that holds for machine nodes and for the edges each instruction adds (`InstrR`).
* `slotEdgesSeparated_of`, `trace_slotEdgesSeparated_of`: hence `SlotEdgesSeparated` follows from
  `SlotBlocks`, a property of each block on its own.

`slotBlocks_of` further reduces `SlotBlocks` to `SlotList`, which does not mention liveness. It
tracks, backwards through a block, the outgoing-slot variables still to be defined (`Pend`). It
asks that none is pending at the block's start, and that every definition meets `DefOK`: a
stack-fixed destination is an outgoing slot, nothing else is pending there, and a parallel move's
destinations have pairwise disjoint slots. `SlotShape` and `SlotBuild` prove `SlotList` for every
block of the final round, and `SlotBuild` states `trace_slotEdgesSeparated` without premises.
-/

namespace CompCert4Lean.Allocator.Complete.SlotSeparation
open CompCert4Lean.Allocator.Complete ColoringProper ColoringSound InterferenceSound LivenessSound XTLFixed
open Common.AST Backend.Locations X86.Machregs

/-! ## Liveness is the least post-fixpoint -/

theorem mem_successorsLive' {b : XBlock} {before : Array IndexSet} {v : Nat}
    (h : v ∈ successorsLive b before) : ∃ s ∈ b.successors, v ∈ before[s]?.getD ({} : IndexSet) := by
  unfold successorsLive at h
  have gen : ∀ (l : List Nat) (r : IndexSet),
      v ∈ l.foldl (fun result successor => setUnion result (before[successor]?.getD {})) r →
        v ∈ r ∨ ∃ s ∈ l, v ∈ before[s]?.getD ({} : IndexSet) := by
    intro l
    induction l with
    | nil => intro r h; exact .inl h
    | cons t l ih =>
        intro r h
        rcases ih _ h with h | ⟨s, hs, h⟩
        · rcases mem_setUnion.1 h with h | h
          · exact .inl h
          · exact .inr ⟨t, by simp, h⟩
        · exact .inr ⟨s, by simp [hs], h⟩
  rcases gen _ _ h with h | h
  · exact absurd h (by simp)
  · exact h

/-- `L` is below `P` at every index. -/
def Below (L P : Liveness) : Prop :=
  ∀ i : Nat, Sub (L.before[i]?.getD {}) (P.before[i]?.getD {}) ∧
    Sub (L.after[i]?.getD {}) (P.after[i]?.getD {})

theorem below_update {f : XFunction} {state P : Liveness} (hP : PostFixpoint f P)
    (hb : Below state P) (index : Nat) (block : XBlock) (hblock : f.blocks[index]? = some block) :
    Below (liveUpdate state index
      (setUnion (state.before[index]?.getD {})
        (block.instructions.foldr (liveBefore f) (successorsLive block state.before)))
      (successorsLive block state.before)) P := by
  obtain ⟨hsucc, hbody⟩ := hP index block hblock
  have hafter : Sub (successorsLive block state.before) (P.after[index]?.getD {}) := by
    intro v hv
    obtain ⟨s, hs, hv⟩ := mem_successorsLive' hv
    exact hsucc s hs v ((hb s).1 v hv)
  intro i
  simp only [liveUpdate, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hi : index = i
  · subst hi
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hlt : index < state.before.size
      · simp only [hlt, ite_true, Option.getD_some] at hv
        rcases mem_setUnion.1 hv with hv | hv
        · exact (hb index).1 v hv
        · exact hbody v (foldr_liveBefore_mono f _ hafter v hv)
      · simp [hlt] at hv
    · by_cases hlt : index < state.after.size
      · simp only [hlt, ite_true, Option.getD_some] at hv
        exact hafter v hv
      · simp [hlt] at hv
  · simp only [hi, ite_false]
    exact hb i

theorem livenessWorklist_below (f : XFunction) {P : Liveness} (hP : PostFixpoint f P)
    (pending : List Nat) (queued : IndexSet) (L : Liveness) (hinv : LiveInv f L) (L' : Liveness)
    (hb : Below L P) (hr : livenessWorklist f pending queued L hinv = .ok L') : Below L' P := by
  fun_induction livenessWorklist f pending queued L hinv generalizing L'
  case case1 => cases hr; exact hb
  case case2 => cases hr
  all_goals
    rename_i ih
    exact ih L' (below_update hP hb _ _ (by assumption)) hr

/-- **Least fixpoint.** `analyzeLiveness`'s result is below every post-fixpoint. -/
theorem analyzeLiveness_least {f : XFunction} {L P : Liveness} (hr : analyzeLiveness f = .ok L)
    (hP : PostFixpoint f P) : Below L P := by
  unfold analyzeLiveness at hr
  refine livenessWorklist_below f hP _ _ _ _ L (fun i => ⟨fun v hv => ?_, fun v hv => ?_⟩) hr
  all_goals
    exfalso
    have hempty : (Array.replicate f.blocks.size ({} : IndexSet))[i]?.getD {} = {} := by
      rw [Array.getElem?_replicate]; split <;> rfl
    simp only [hempty] at hv
    exact absurd hv (by simp)

/-! ## Which edges the interference graph can contain -/

/-- Every edge of `G` satisfies `R`. -/
def EdgesR (R : Nat → Nat → Prop) (G : Interference) : Prop := ∀ x y, Adj G x y → R x y

section EdgesR
variable {R : Nat → Nat → Prop} (hsym : ∀ x y, R x y → R y x)
include hsym

omit hsym in
theorem edgesR_of {G G' : Interference} (ha : G'.adjacency = G.adjacency) (h : EdgesR R G) :
    EdgesR R G' := fun x y hxy => h x y (by unfold Adj at hxy ⊢; rwa [ha] at hxy)

theorem edge_R (l r : Nat) (G : Interference) (hlr : R l r) (h : EdgesR R G) :
    EdgesR R (graphEdgeFromTouched l r G) := by
  intro x y hxy
  rcases edge_cases hxy with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h x y h'
  · exact hlr
  · exact hsym _ _ hlr

theorem live_R (d : Nat) (S : IndexSet) (G : Interference) (hS : ∀ o ∈ S, R d o) (h : EdgesR R G) :
    EdgesR R (graphLive d S G) := by
  unfold graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have gen : ∀ (l : List Nat) (H : Interference), (∀ o ∈ l, R d o) → EdgesR R H →
      EdgesR R (l.foldl (fun graph other => graphEdgeFromTouched d other graph) H) := by
    intro l
    induction l with
    | nil => intro H _ h; exact h
    | cons o l ih =>
        intro H hl h
        exact ih _ (fun x hx => hl x (by simp [hx])) (edge_R hsym d o H (hl o (by simp)) h)
  exact gen _ _ (fun o ho => hS o (Std.TreeSet.mem_toList.1 ho)) (edgesR_of rfl h)

omit hsym in
theorem foldl_R {α : Type} (l : List α) (g : α → Interference → Interference)
    (hg : ∀ a ∈ l, ∀ H, EdgesR R H → EdgesR R (g a H)) :
    ∀ G, EdgesR R G → EdgesR R (l.foldl (fun s x => g x s) G) := by
  induction l with
  | nil => intro G h; exact h
  | cons a l ih =>
      intro G h
      exact ih (fun b hb => hg b (by simp [hb])) _ (hg a (by simp) G h)

theorem destroyed_R (hM : ∀ m x, R (machineIndex m) x) (regs : List mreg) (S : IndexSet)
    (G : Interference) (h : EdgesR R G) : EdgesR R (graphDestroyed regs S G) :=
  foldl_R regs (fun m g => graphLive (machineIndex m) S g)
    (fun m _ _ hH => live_R hsym _ _ _ (fun o _ => hM m o) hH) G h

theorem pairwise_R (l : List Nat) (G : Interference) (hl : ∀ d ∈ l, ∀ o ∈ setOfList l, R d o)
    (h : EdgesR R G) : EdgesR R (graphPairwise l G) :=
  foldl_R l (fun i g => graphLive i (setOfList l) g)
    (fun d hd _ hH => live_R hsym _ _ _ (hl d hd) hH) G h

omit hsym in
theorem preference_R (l r : Nat) (G : Interference) (h : EdgesR R G) :
    EdgesR R (graphPreference l r G) := by
  obtain ⟨adj, pref, costs, present⟩ := G
  refine edgesR_of (G := ⟨adj, pref, costs, present⟩) ?_ h
  simp only [graphPreference, graphTouch]; split <;> rfl

omit hsym in
theorem charge_R (l : List Nat) (a b : Nat) (u st : Bool) (G : Interference) (h : EdgesR R G) :
    EdgesR R (charge l a b u st G) := by
  unfold charge
  induction l generalizing G with
  | nil => exact h
  | cons x l ih => exact ih _ (edgesR_of (G := G) rfl h)

omit hsym in
theorem costs_R (f : XFunction) (i : XInstruction) (G : Interference) (h : EdgesR R G) :
    EdgesR R (instructionCosts f i G) := by
  unfold instructionCosts
  repeat (first | with_reducible exact h | with_reducible exact charge_R _ _ _ _ _ _ h |
    with_reducible exact charge_R _ _ _ _ _ _ (charge_R _ _ _ _ _ _ h) | split)

end EdgesR

/-- The non-machine edges `instructionInterference` adds at an instruction with live-out `A`. -/
def InstrR (R : Nat → Nat → Prop) : XInstruction → IndexSet → Prop
  | .move s d, A | .reload s d, A | .spill s d, A => ∀ o ∈ A.erase s, R d o
  | .parmove srcs ds it ft, A =>
      (∀ d ∈ it :: ft :: ds, ∀ o ∈ setRemove ds A, R d o) ∧ (∀ d ∈ ds, ∀ o ∈ setOfList ds, R d o) ∧
        (∀ o ∈ setOfList (srcs ++ ds), R it o) ∧ (∀ o ∈ setOfList (srcs ++ ds), R ft o)
  | .op _ args r, A => (∀ o ∈ A, R r o) ∧ ∀ s rest, args = s :: rest → ∀ o ∈ (addUses rest A).erase s, R r o
  | .load _ _ _ r, A => ∀ o ∈ A, R r o
  | .builtin _ _ res, A => ∀ r ∈ params_of_builtin_res res,
      (∀ o ∈ setRemove (params_of_builtin_res res) A, R r o) ∧
        ∀ o ∈ setOfList (params_of_builtin_res res), R r o
  | _, _ => True

theorem instr_R {R : Nat → Nat → Prop} (hsym : ∀ x y, R x y → R y x)
    (hM : ∀ m x, R (machineIndex m) x) (cfg : Config.CompilerConfig) (f : XFunction)
    (i : XInstruction) (A : IndexSet) (hi : InstrR R i A) (G : Interference) (h : EdgesR R G) :
    EdgesR R (instructionInterference cfg f i A G) := by
  have hc := costs_R f i G h
  cases i <;> simp only [InstrR] at hi <;>
    simp only [instructionInterference, Id.run, bind, pure, forIn_id_yield] <;>
    repeat (first | with_reducible exact hc |
      exact fun o _ => hM _ o | exact hi | exact hi.1 | exact hi.2 _ _ rfl |
      exact hi.2.2.1 | exact hi.2.2.2 | exact hi.2.1 | exact (fun r hr => (hi r hr).2) |
      with_reducible apply live_R hsym | with_reducible apply preference_R |
      with_reducible apply destroyed_R hsym hM | with_reducible apply pairwise_R hsym |
      with_reducible apply foldl_R _ _ (fun d hd H hH => live_R hsym _ _ _ (hi.1 d hd) hH) |
      with_reducible apply foldl_R _ _ (fun r hr H hH => live_R hsym _ _ _ (hi r hr).1 hH) |
      with_reducible apply foldl_R _ _ (fun _ _ _ hH => preference_R _ _ _ hH) | split)

theorem block_R {R : Nat → Nat → Prop} (hsym : ∀ x y, R x y → R y x)
    (hM : ∀ m x, R (machineIndex m) x) (cfg : Config.CompilerConfig) (f : XFunction) (A0 : IndexSet) :
    ∀ (is : List XInstruction) (G0 : Interference),
      (∀ pre ins post, is = pre ++ ins :: post → InstrR R ins (post.foldr (liveBefore f) A0)) →
      EdgesR R G0 →
      EdgesR R (is.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)).2
  | [], _, _, h => h
  | i :: rest, G0, hi, h => by
      rw [List.foldr_cons]
      have e := (block_sound cfg f A0 rest G0).1
      simp only at e ⊢
      rw [e]
      refine instr_R hsym hM cfg f i _ (hi [] i rest rfl) _ ?_
      exact block_R hsym hM cfg f A0 rest G0 (fun pre ins post hs => hi (i :: pre) ins post (by simp [hs])) h

/-- Every edge of the interference graph satisfies `R`, given that `R` holds for the machine
nodes and for the edges each instruction adds. -/
theorem buildInterference_R {R : Nat → Nat → Prop} (hsym : ∀ x y, R x y → R y x)
    (hM : ∀ m x, R (machineIndex m) x) (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    (hblk : ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ (pre : List XInstruction) (ins : XInstruction) post,
      b.instructions = pre ++ ins :: post →
      InstrR R ins (post.foldr (liveBefore f) (L.after[i]?.getD {}))) :
    EdgesR R (buildInterference cfg f L) := by
  let step : Nat → Interference → Interference := fun index graph =>
    match f.blocks[index]? with
    | some block => (block.instructions.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph))
        (L.after[index]?.getD {}, graph)).2
    | none => graph
  let G0 : Interference := ⟨Array.replicate f.variables.size (∅ : IndexSet),
    Array.replicate f.variables.size (∅ : IndexSet), Array.replicate f.variables.size ({} : SpillCost), ∅⟩
  have hstep : ∀ k G, EdgesR R G → EdgesR R (step k G) := by
    intro k G hG
    simp only [step]
    split
    · rename_i block hb
      exact block_R hsym hM cfg f _ block.instructions G (hblk k block hb) hG
    · exact hG
  have hfold : ∀ (l : List Nat) G, EdgesR R G → EdgesR R (l.foldl (fun G index => step index G) G) := by
    intro l
    induction l with
    | nil => intro G h; exact h
    | cons a l ih => intro G h; exact ih _ (hstep a G h)
  have h0 : EdgesR R G0 := by
    intro x y h
    unfold Adj at h
    simp only [G0] at h
    rw [Array.getElem?_replicate] at h
    split at h <;> simp at h
  have hloop : buildInterference cfg f L = graphDestroyed destroyed_at_function_entry
      (L.before[f.entry]?.getD {}) ((List.range' 0 f.blocks.size).foldl (fun G index => step index G) G0) := by
    unfold buildInterference
    simp only [Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_eq_foldl_of _ _ _ step (fun index g => by
      simp only [step]
      cases f.blocks[index]? <;> rfl)]
    have hr : [:f.blocks.size].start = 0 ∧ [:f.blocks.size].size = f.blocks.size ∧
        [:f.blocks.size].step = 1 := by simp [Std.Legacy.Range.size]
    rw [hr.1, hr.2.1, hr.2.2]
    rfl
  rw [hloop]
  exact destroyed_R hsym hM _ _ _ (hfold _ G0 h0)

/-! ## Outgoing-slot variables are dead at block boundaries -/

/-- `x` is fixed to an outgoing stack slot. -/
def outB (f : XFunction) (x : Nat) : Bool :=
  match (variableInfo f x).fixed with
  | some (.S .Outgoing _ _) => true
  | _ => false

def OFree (f : XFunction) (S : IndexSet) : Prop := ∀ x ∈ S, outB f x = false

/-- Each block maps live-out sets without outgoing-slot variables to such live-in sets: every
outgoing-slot variable a block uses is defined earlier in the same block. -/
def SlotClosed (f : XFunction) : Prop :=
  ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ S, OFree f S →
    OFree f (b.instructions.foldr (liveBefore f) S)

def dropOut (f : XFunction) (S : IndexSet) : IndexSet := setOfList (S.toList.filter fun x => !outB f x)

theorem mem_dropOut {f : XFunction} {S : IndexSet} {x : Nat} :
    x ∈ dropOut f S ↔ x ∈ S ∧ outB f x = false := by
  simp [dropOut, mem_setOfList, Std.TreeSet.mem_toList]

theorem getD_map_dropOut (f : XFunction) (a : Array IndexSet) (i : Nat) (x : Nat) :
    x ∈ (a.map (dropOut f))[i]?.getD {} ↔ x ∈ a[i]?.getD {} ∧ outB f x = false := by
  rw [Array.getElem?_map]
  cases a[i]? with
  | none => simp
  | some S => simpa using mem_dropOut

/-- Under `SlotClosed`, the least liveness has no outgoing-slot variable at any block boundary. -/
theorem out_dead {f : XFunction} {L : Liveness} (hr : analyzeLiveness f = .ok L)
    (hpost : PostFixpoint f L) (hclosed : SlotClosed f) (i : Nat) :
    OFree f (L.before[i]?.getD {}) ∧ OFree f (L.after[i]?.getD {}) := by
  let P : Liveness := ⟨L.before.map (dropOut f), L.after.map (dropOut f)⟩
  have hP : PostFixpoint f P := by
    intro j b hb
    obtain ⟨h1, h2⟩ := hpost j b hb
    refine ⟨fun s hs x hx => ?_, fun x hx => ?_⟩
    · rw [getD_map_dropOut] at hx ⊢
      exact ⟨h1 s hs x hx.1, hx.2⟩
    · rw [getD_map_dropOut]
      have hsub : Sub (P.after[j]?.getD {}) (L.after[j]?.getD {}) :=
        fun y hy => ((getD_map_dropOut f _ _ y).1 hy).1
      refine ⟨h2 x (foldr_liveBefore_mono f _ hsub x hx), ?_⟩
      exact hclosed j b hb _ (fun y hy => ((getD_map_dropOut f _ _ y).1 hy).2) x hx
  have hb := analyzeLiveness_least hr hP i
  exact ⟨fun x hx => ((getD_map_dropOut f _ _ x).1 (hb.1 x hx)).2,
    fun x hx => ((getD_map_dropOut f _ _ x).1 (hb.2 x hx)).2⟩

/-! ## Reduction of `SlotEdgesSeparated` to block structure -/

/-- Two distinct stack-fixed variables have disjoint slots. -/
def SlotR (f : XFunction) (x y : Nat) : Prop :=
  registerNode f x = false → registerNode f y = false → x ≠ y →
    ∀ a b, (variableInfo f x).fixed = some a → (variableInfo f y).fixed = some b → locDisjoint a b = true

theorem slotR_symm (f : XFunction) (x y : Nat) (h : SlotR f x y) : SlotR f y x :=
  fun hy hx hne a b ha hb => by rw [locDisjoint_comm]; exact h hx hy (Ne.symm hne) b a hb ha

theorem registerNode_machine {f : XFunction} (hm : MachineFixed f) (m : mreg) :
    registerNode f (machineIndex m) = true := by
  unfold registerNode
  by_cases hlt : machineIndex m < f.variables.size
  · rw [hm m hlt]
  · have : variableInfo f (machineIndex m) = { type := .Tint } := by
      unfold variableInfo; rw [Array.getElem?_eq_none (by omega)]; rfl
    rw [this]

/-- The structural facts about XTL blocks behind `SlotEdgesSeparated`: blocks define every
outgoing-slot variable they use (`SlotClosed`), and at every instruction, given a live-out set
without outgoing-slot variables at the block's end, the edges the instruction adds join only
stack-fixed variables with disjoint slots. -/
def SlotBlocks (f : XFunction) : Prop :=
  SlotClosed f ∧ ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ S, OFree f S →
    ∀ pre ins post, b.instructions = pre ++ ins :: post → InstrR (SlotR f) ins (post.foldr (liveBefore f) S)

theorem slotEdgesSeparated_of (cfg : Config.CompilerConfig) {f : XFunction} {L : Liveness}
    (hm : MachineFixed f) (hr : analyzeLiveness f = .ok L) (hpost : PostFixpoint f L)
    (hb : SlotBlocks f) : SlotEdgesSeparated (buildInterference cfg f L) f := by
  have hE := buildInterference_R (slotR_symm f) (fun m x hx => by rw [registerNode_machine hm] at hx; cases hx)
    cfg f L (fun i b hblk pre ins post hs =>
      hb.2 i b hblk _ (out_dead hr hpost hb.1 i).2 pre ins post hs)
  intro x y hxy hne hx hy a b ha hb'
  exact hE x y hxy hx hy hne a b ha hb'

/-! ## A liveness-free block property implying `SlotBlocks` -/

/-- The variables `liveBefore` removes from the live set. -/
def instrDefs : XInstruction → List Nat
  | .move _ d | .reload _ d | .spill _ d => [d]
  | .parmove _ ds _ _ => ds
  | .op _ _ r | .load _ _ _ r => [r]
  | .call _ _ _ res => res
  | .builtin _ _ res => params_of_builtin_res res
  | _ => []

/-- Whether `liveBefore` keeps the rest of the live set. -/
def keeps : XInstruction → Bool
  | .tailcall .. | .ret _ => false
  | _ => true

theorem live_split (f : XFunction) (i : XInstruction) (A : IndexSet) (v : Nat)
    (h : v ∈ liveBefore f i A) :
    (v ∈ A ∧ v ∉ instrDefs i ∧ keeps i = true) ∨ v ∈ instructionUses i := by
  cases i with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove] at h <;>
        simp only [instrDefs, keeps, instructionUses] <;> grind
  | _ =>
      simp only [liveBefore] at h
      repeat' split at h
      all_goals
        try simp only [mem_addUses, mem_setRemove, mem_insert', mem_erase', mem_setOfList] at h
        simp only [instrDefs, keeps, instructionUses, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_append, contains_iff] at *
        grind

/-- Outgoing-slot variables a block suffix still needs defined. -/
def Pend (f : XFunction) : List XInstruction → Nat → Prop
  | [], _ => False
  | i :: rest, v => (Pend f rest v ∧ v ∉ instrDefs i ∧ keeps i = true) ∨
      (v ∈ instructionUses i ∧ outB f v = true)

theorem pend_of_live (f : XFunction) {S : IndexSet} (hS : OFree f S) :
    ∀ (is : List XInstruction) (v : Nat), v ∈ is.foldr (liveBefore f) S → outB f v = true → Pend f is v
  | [], v, h, ho => by simp only [List.foldr_nil] at h; rw [hS v h] at ho; cases ho
  | i :: rest, v, h, ho => by
      rw [List.foldr_cons] at h
      rcases live_split f i _ v h with ⟨h1, h2, h3⟩ | h1
      · exact .inl ⟨pend_of_live f hS rest v h1 ho, h2, h3⟩
      · exact .inr ⟨h1, ho⟩

/-- Conditions on the variables an instruction defines, given the pending set after it. -/
def DefOK (f : XFunction) : XInstruction → (Nat → Prop) → Prop
  | .move _ d, P | .reload _ d, P | .spill _ d, P =>
      registerNode f d = false → outB f d = true ∧ ∀ v, P v → v = d
  | .parmove srcs ds it ft, P =>
      registerNode f it = true ∧ registerNode f ft = true ∧ srcs.length = ds.length ∧
        (∀ d ∈ ds, registerNode f d = false → outB f d = true ∧ ∀ v, P v → v ∈ ds) ∧
        ∀ d ∈ ds, ∀ d' ∈ ds, d ≠ d' → SlotR f d d'
  | .op _ _ r, _ | .load _ _ _ r, _ => registerNode f r = true
  | .builtin _ _ res, _ => ∀ r ∈ params_of_builtin_res res, registerNode f r = true
  | _, _ => True

/-- Every instruction's definitions meet `DefOK`, given the pending set after it. -/
def GoodAll (f : XFunction) : List XInstruction → Prop
  | [] => True
  | i :: rest => DefOK f i (Pend f rest) ∧ GoodAll f rest

theorem goodAll_split {f : XFunction} : ∀ {is : List XInstruction} (pre : List XInstruction)
    {ins : XInstruction} {post : List XInstruction}, GoodAll f is → is = pre ++ ins :: post →
    DefOK f ins (Pend f post)
  | _, [], _, _, h, rfl => h.1
  | _, _ :: pre, _, _, h, rfl => goodAll_split pre h.2 rfl

/-- A block needs no outgoing-slot variable from outside, and every instruction's definitions
meet `DefOK`. -/
def SlotList (f : XFunction) (is : List XInstruction) : Prop :=
  (∀ v, ¬ Pend f is v) ∧ GoodAll f is

theorem outB_true {f : XFunction} {x : Nat} (h : outB f x = true) :
    ∃ d t, (variableInfo f x).fixed = some (.S .Outgoing d t) := by
  unfold outB at h; split at h
  · next d t hx => exact ⟨d, t, hx⟩
  · cases h

/-- An outgoing-slot variable and a stack-fixed variable that is not one have disjoint slots. -/
theorem slotR_out {f : XFunction} {d o : Nat} (hd : outB f d = true) (ho : outB f o = false) :
    SlotR f d o := by
  intro _ hro _ a b ha hb
  obtain ⟨dd, td, hd⟩ := outB_true hd
  obtain ⟨sl, od, to, hof⟩ := registerNode_false hro
  rw [hd] at ha; rw [hof] at hb
  cases ha; cases hb
  have : sl ≠ .Outgoing := by
    rintro rfl; unfold outB at ho; rw [hof] at ho; cases ho
  rw [locDisjoint_iff]
  exact .inl (Ne.symm this)

theorem slotR_of_reg {f : XFunction} {d o : Nat} (h : registerNode f d = true) : SlotR f d o :=
  fun hd => by rw [h] at hd; cases hd

theorem slotBlocks_of (f : XFunction)
    (h : ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → SlotList f b.instructions) :
    SlotBlocks f := by
  refine ⟨fun i b hb S hS v hv => ?_, fun i b hb S hS pre ins post hs => ?_⟩
  · cases hov : outB f v
    · rfl
    · exact absurd (pend_of_live f hS _ v hv hov) ((h i b hb).1 v)
  · have hd := goodAll_split pre (h i b hb).2 hs
    have hp := pend_of_live f hS post
    generalize post.foldr (liveBefore f) S = A at hp
    -- A defined stack-fixed variable is an outgoing one; a live outgoing one is pending.
    have key : ∀ d o, (registerNode f d = false → outB f d = true) →
        (outB f o = true → registerNode f d = false → o = d) → SlotR f d o := by
      intro d o hdo ho hdr hor hne a b ha hb
      cases hob : outB f o
      · exact slotR_out (hdo hdr) hob hdr hor hne a b ha hb
      · exact absurd (ho hob hdr).symm hne
    cases ins <;> simp only [InstrR, DefOK] at hd ⊢
    case move s d | reload s d | spill s d =>
      intro o ho
      exact key d o (fun hdr => (hd hdr).1) fun hob hdr => (hd hdr).2 o (hp o (mem_erase'.1 ho).2 hob)
    case parmove srcs ds it ft =>
      obtain ⟨hit, hft, _, hdo, hpair⟩ := hd
      refine ⟨fun d hdm o ho => ?_, fun d hdm o ho => ?_, fun o _ => slotR_of_reg hit,
        fun o _ => slotR_of_reg hft⟩
      · rcases List.mem_cons.1 hdm with rfl | hdm
        · exact slotR_of_reg hit
        rcases List.mem_cons.1 hdm with rfl | hdm
        · exact slotR_of_reg hft
        refine key d o (fun hdr => (hdo d hdm hdr).1) fun hob hdr => ?_
        obtain ⟨hoA, hods⟩ := (mem_setRemove _ _ _).1 ho
        exact absurd ((hdo d hdm hdr).2 o (hp o hoA hob)) hods
      · intro hdr hor hne
        exact hpair d hdm o ((mem_setOfList _ _).1 ho) hne hdr hor hne
    case op o args r =>
      exact ⟨fun _ _ => slotR_of_reg hd, fun _ _ _ _ _ => slotR_of_reg hd⟩
    case load c a args r => exact fun _ _ => slotR_of_reg hd
    case builtin e args res =>
      exact fun r hr => ⟨fun _ _ => slotR_of_reg (hd r hr), fun _ _ => slotR_of_reg (hd r hr)⟩

open BudgetAnnotation TraceConflicts in
/-- `buildXTL`'s output mirrors successors in predecessors. -/
theorem trace_predWF {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    PredWF t.initial := by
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
    exact (Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit).2.2.1
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

open BudgetAnnotation TraceConflicts in
/-- `SlotEdgesSeparated` holds for the final round, given the block structure `SlotBlocks`
(discharged by `trace_slotEdgesSeparated` in `SlotBuild`). -/
theorem trace_slotEdgesSeparated_of {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hb : SlotBlocks t.function) :
    SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function :=
  slotEdgesSeparated_of cfg (trace_machineFixed h) (trace_final h).2.1
    (trace_liveness cfg context source t h (trace_predWF h)).2.1 hb

end CompCert4Lean.Allocator.Complete.SlotSeparation
