import CompCert4Lean.Allocator.Complete.XTL
import CompCert4Lean.Allocator.Complete.Measures

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend.Locations X86.Machregs

def fixedStack (function : XFunction) (index : Nat) : Bool :=
  match (variableInfo function index).fixed with
  | some (.S ..) => true
  | _ => false

def addUses (uses : List Nat) (live : IndexSet) : IndexSet :=
  uses.foldl (fun result index => result.insert index) live

def targetUses : Sum Nat ident → List Nat
  | .inl index => [index]
  | .inr _ => []

def liveBefore (function : XFunction) (instruction : XInstruction) (after : IndexSet) : IndexSet :=
  match instruction with
  | .move source destination | .reload source destination =>
      if after.contains destination || fixedStack function source then
        (after.erase destination).insert source else after
  -- A spill always reads its source; `|| true` keeps the shape of the move case for proofs.
  | .spill source destination =>
      if after.contains destination || true then (after.erase destination).insert source else after
  | .parmove sources destinations _ _ => addUses sources (setRemove destinations after)
  | .op _ arguments destination | .load _ _ arguments destination =>
      if after.contains destination then addUses arguments (after.erase destination) else after
  | .store _ _ arguments source => addUses arguments (after.insert source)
  | .call _ target arguments results => addUses (arguments ++ targetUses target) (setRemove results after)
  | .tailcall _ target arguments => setOfList (arguments ++ targetUses target)
  | .builtin (.EF_debug ..) _ result => setRemove (params_of_builtin_res result) after
  | .builtin _ arguments result =>
      addUses (params_of_builtin_args arguments) (setRemove (params_of_builtin_res result) after)
  | .branch _ => after
  | .cond _ arguments _ _ => addUses arguments after
  | .jumptable argument _ => after.insert argument
  | .ret arguments => setOfList arguments

structure Liveness where
  before : Array IndexSet
  after : Array IndexSet

@[inline] def sameIndexSet (left right : IndexSet) : Bool :=
  withPtrEq left right
    (fun _ => left.size == right.size && left.toList == right.toList)
    (by intro same; subst right; simp)

/-- Every variable index that `liveBefore` can add to a live set. -/
def instructionUses : XInstruction → List Nat
  | .move source _ | .reload source _ | .spill source _ => [source]
  | .parmove sources _ _ _ => sources
  | .op _ arguments _ | .load _ _ arguments _ => arguments
  | .store _ _ arguments source => source :: arguments
  | .call _ target arguments _ | .tailcall _ target arguments => arguments ++ targetUses target
  | .builtin _ arguments _ => params_of_builtin_args arguments
  | .branch _ => []
  | .cond _ arguments _ _ => arguments
  | .jumptable argument _ => [argument]
  | .ret arguments => arguments

/-- Every variable index that can occur in a live set of the function. -/
def liveUniverse (function : XFunction) : List Nat :=
  function.blocks.toList.flatMap fun block => block.instructions.flatMap instructionUses

def successorsLive (block : XBlock) (before : Array IndexSet) : IndexSet :=
  block.successors.foldl (fun result successor => setUnion result (before[successor]?.getD {})) {}

/-- Invariant carried by the liveness worklist: one live set per block, all drawn from
`liveUniverse`. -/
def LiveInv (function : XFunction) (state : Liveness) : Prop :=
  state.before.size = function.blocks.size ∧
    ∀ (index value : Nat), (state.before[index]?.getD ({} : IndexSet)).contains value = true →
      value ∈ liveUniverse function

/-- Lattice-height potential: for each block, the universe elements not yet live. -/
def livePotential (function : XFunction) (state : Liveness) : Nat :=
  ((List.range function.blocks.size).map fun index =>
    (liveUniverse function).countP fun value =>
      !(state.before[index]?.getD ({} : IndexSet)).contains value).sum

section LivenessTermination

open Measures

theorem contains_setUnion (left right : IndexSet) (index : Nat) :
    (setUnion left right).contains index = (left.contains index || right.contains index) := by
  unfold setUnion
  exact Std.TreeSet.contains_union

theorem contains_erase (set : IndexSet) (index query : Nat) :
    (set.erase index).contains query = true → set.contains query = true := by
  rw [Std.TreeSet.contains_erase]
  simp

theorem contains_addUses (uses : List Nat) (live : IndexSet) (index : Nat) :
    (addUses uses live).contains index = true → index ∈ uses ∨ live.contains index = true := by
  unfold addUses
  induction uses generalizing live with
  | nil => simp
  | cons head rest ih =>
      intro h
      rcases ih (live.insert head) h with hmem | hlive
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
      · rw [Measures.contains_insert] at hlive
        rcases Bool.or_eq_true_iff.mp hlive with hh | hl
        · exact Or.inl (by simp at hh; simp [hh])
        · exact Or.inr hl

theorem contains_setRemove (values : List Nat) (set : IndexSet) (index : Nat) :
    (setRemove values set).contains index = true → set.contains index = true := by
  unfold setRemove
  induction values generalizing set with
  | nil => simp
  | cons head rest ih => intro h; exact contains_erase _ _ _ (ih (set.erase head) h)

theorem contains_setOfList (values : List Nat) (index : Nat) :
    (setOfList values).contains index = true → index ∈ values := by
  have := contains_addUses values {} index
  unfold setOfList
  intro h
  rcases this h with hmem | hempty
  · exact hmem
  · simp at hempty

theorem contains_insert_erase (after : IndexSet) (source destination index : Nat) :
    ((after.erase destination).insert source).contains index = true →
      after.contains index = true ∨ index = source := by
  intro h
  rw [Measures.contains_insert] at h
  rcases Bool.or_eq_true_iff.mp h with hh | hl
  · exact Or.inr (by simp at hh; exact hh.symm)
  · exact Or.inl (contains_erase _ _ _ hl)

theorem liveBefore_contains (function : XFunction) (instruction : XInstruction)
    (after : IndexSet) (index : Nat) :
    (liveBefore function instruction after).contains index = true →
      after.contains index = true ∨ index ∈ instructionUses instruction := by
  intro h
  match instruction with
  | .move source destination | .reload source destination | .spill source destination =>
      simp only [liveBefore] at h
      split at h
      · rcases contains_insert_erase _ _ _ _ h with hl | he
        · exact Or.inl hl
        · exact Or.inr (by simp [instructionUses, he])
      · exact Or.inl h
  | .parmove sources destinations _ _ =>
      rcases contains_addUses _ _ _ h with hm | hl
      · exact Or.inr hm
      · exact Or.inl (contains_setRemove _ _ _ hl)
  | .op _ arguments destination | .load _ _ arguments destination =>
      simp only [liveBefore] at h
      split at h
      · rcases contains_addUses _ _ _ h with hm | hl
        · exact Or.inr hm
        · exact Or.inl (contains_erase _ _ _ hl)
      · exact Or.inl h
  | .store _ _ arguments source =>
      rcases contains_addUses _ _ _ h with hm | hl
      · exact Or.inr (List.mem_cons_of_mem _ hm)
      · rw [Measures.contains_insert] at hl
        rcases Bool.or_eq_true_iff.mp hl with hh | hl
        · exact Or.inr (by simp at hh; simp [instructionUses, hh])
        · exact Or.inl hl
  | .call _ target arguments results =>
      rcases contains_addUses _ _ _ h with hm | hl
      · exact Or.inr hm
      · exact Or.inl (contains_setRemove _ _ _ hl)
  | .tailcall _ target arguments => exact Or.inr (contains_setOfList _ _ h)
  | .builtin external arguments result =>
      by_cases hdebug : ∃ kind text types, external = .EF_debug kind text types
      · obtain ⟨kind, text, types, rfl⟩ := hdebug
        exact Or.inl (contains_setRemove _ _ _ h)
      · have hgen : liveBefore function (.builtin external arguments result) after =
            addUses (params_of_builtin_args arguments)
              (setRemove (params_of_builtin_res result) after) := by
          cases external <;> simp_all [liveBefore]
        rw [hgen] at h
        rcases contains_addUses _ _ _ h with hm | hl
        · exact Or.inr hm
        · exact Or.inl (contains_setRemove _ _ _ hl)
  | .branch _ => exact Or.inl h
  | .cond _ arguments _ _ =>
      rcases contains_addUses _ _ _ h with hm | hl
      · exact Or.inr hm
      · exact Or.inl hl
  | .jumptable argument _ =>
      simp only [liveBefore] at h
      rw [Measures.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with hh | hl
      · exact Or.inr (by simp at hh; simp [instructionUses, hh])
      · exact Or.inl hl
  | .ret arguments => exact Or.inr (contains_setOfList _ _ h)

theorem foldr_liveBefore_contains (function : XFunction) (after : IndexSet) (index : Nat) :
    ∀ (instructions : List XInstruction),
      (instructions.foldr (liveBefore function) after).contains index = true →
        after.contains index = true ∨ index ∈ instructions.flatMap instructionUses
  | [], h => Or.inl h
  | instruction :: rest, h => by
      rcases liveBefore_contains function instruction _ index h with hl | hu
      · rcases foldr_liveBefore_contains function after index rest hl with ha | hr
        · exact Or.inl ha
        · exact Or.inr (List.mem_append_right _ hr)
      · exact Or.inr (List.mem_append_left _ hu)

theorem successorsLive_contains (block : XBlock) (before : Array IndexSet) (index : Nat) :
    (successorsLive block before).contains index = true →
      ∃ successor : Nat, (before[successor]?.getD ({} : IndexSet)).contains index = true := by
  unfold successorsLive
  suffices ∀ (successors : List Nat) (start : IndexSet),
      (successors.foldl (fun result successor =>
        setUnion result (before[successor]?.getD {})) start).contains index = true →
        start.contains index = true ∨
          ∃ successor : Nat, (before[successor]?.getD ({} : IndexSet)).contains index = true by
    intro h
    rcases this _ _ h with he | hs
    · simp at he
    · exact hs
  intro successors
  induction successors with
  | nil => intro start h; exact Or.inl h
  | cons head rest ih =>
      intro start h
      rcases ih _ h with hu | hs
      · rw [contains_setUnion] at hu
        rcases Bool.or_eq_true_iff.mp hu with hl | hr
        · exact Or.inl hl
        · exact Or.inr ⟨head, hr⟩
      · exact Or.inr hs

theorem block_uses_universe (function : XFunction) (index : Nat) (block : XBlock)
    (hblock : function.blocks[index]? = some block) (value : Nat)
    (hvalue : value ∈ block.instructions.flatMap instructionUses) :
    value ∈ liveUniverse function := by
  unfold liveUniverse
  apply List.mem_flatMap.mpr
  refine ⟨block, ?_, hvalue⟩
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hblock
  rw [Array.mem_toList_iff, ← heq]
  exact Array.getElem_mem hlt

theorem sameIndexSet_of_contains (left right : IndexSet)
    (h : ∀ index, left.contains index = right.contains index) : sameIndexSet left right = true := by
  have hequiv : left.Equiv right := Std.TreeSet.Equiv.of_forall_mem_iff fun index => by
    simp only [Std.TreeSet.mem_iff_contains, h index]
  unfold sameIndexSet withPtrEq
  simp [hequiv.size_eq, hequiv.toList_eq]

/-- The state after updating block `index` with live-before set `before`. -/
def liveUpdate (state : Liveness) (index : Nat) (before after : IndexSet) : Liveness :=
  { before := state.before.set! index before, after := state.after.set! index after }

theorem liveUpdate_getD (function : XFunction) (state : Liveness) (hinv : LiveInv function state)
    (index : Nat) (block : XBlock) (hblock : function.blocks[index]? = some block)
    (before after : IndexSet) (query : Nat) :
    ((liveUpdate state index before after).before[query]?.getD ({} : IndexSet)) =
      if index = query then before else state.before[query]?.getD {} := by
  have hlt : index < state.before.size := by
    rw [hinv.1]; exact (Array.getElem?_eq_some_iff.mp hblock).1
  exact Measures.getD_setIfInBounds _ _ _ _ _ hlt

theorem liveUpdate_inv (function : XFunction) (state : Liveness) (hinv : LiveInv function state)
    (index : Nat) (block : XBlock) (hblock : function.blocks[index]? = some block)
    (after : IndexSet) :
    let before := setUnion (state.before[index]?.getD {})
      (block.instructions.foldr (liveBefore function) (successorsLive block state.before))
    LiveInv function (liveUpdate state index before after) := by
  intro before
  refine ⟨by simp [liveUpdate, hinv.1], ?_⟩
  intro query value hvalue
  rw [liveUpdate_getD function state hinv index block hblock] at hvalue
  split at hvalue
  · rw [contains_setUnion] at hvalue
    rcases Bool.or_eq_true_iff.mp hvalue with hprev | hnew
    · exact hinv.2 _ _ hprev
    · rcases foldr_liveBefore_contains function _ value _ hnew with hsucc | huse
      · obtain ⟨successor, hs⟩ := successorsLive_contains block state.before value hsucc
        exact hinv.2 _ _ hs
      · exact block_uses_universe function index block hblock value huse
  · exact hinv.2 _ _ hvalue

theorem livePotential_update_le (function : XFunction) (state : Liveness)
    (hinv : LiveInv function state) (index : Nat) (block : XBlock)
    (hblock : function.blocks[index]? = some block) (before after : IndexSet)
    (hgrow : ∀ value, (state.before[index]?.getD {}).contains value = true →
      before.contains value = true) :
    livePotential function (liveUpdate state index before after) ≤ livePotential function state := by
  unfold livePotential
  apply Measures.sum_map_le
  intro query _
  rw [liveUpdate_getD function state hinv index block hblock]
  split
  · subst query
    apply Measures.countP_le_of_imp
    intro value _ hq
    cases hp : (state.before[index]?.getD ({} : IndexSet)).contains value
    · rfl
    · have := hgrow value hp; simp_all
  · exact Nat.le_refl _

theorem livePotential_update_eq (function : XFunction) (state : Liveness)
    (hinv : LiveInv function state) (index : Nat) (block : XBlock)
    (hblock : function.blocks[index]? = some block) (before after : IndexSet)
    (hsame : ∀ value, before.contains value = (state.before[index]?.getD {}).contains value) :
    livePotential function (liveUpdate state index before after) = livePotential function state := by
  unfold livePotential
  congr 1
  apply List.map_congr_left
  intro query _
  rw [liveUpdate_getD function state hinv index block hblock]
  split
  · subst query; simp [hsame]
  · rfl

theorem livePotential_update_lt (function : XFunction) (state : Liveness)
    (hinv : LiveInv function state) (index : Nat) (block : XBlock)
    (hblock : function.blocks[index]? = some block) (before after : IndexSet)
    (hgrow : ∀ value, (state.before[index]?.getD {}).contains value = true →
      before.contains value = true)
    (value : Nat) (hnew : before.contains value = true)
    (hold : (state.before[index]?.getD {}).contains value = false)
    (huniverse : value ∈ liveUniverse function) :
    livePotential function (liveUpdate state index before after) < livePotential function state := by
  unfold livePotential
  have hindex : index < function.blocks.size := (Array.getElem?_eq_some_iff.mp hblock).1
  refine Measures.sum_map_lt _ _ _ ?_ index (List.mem_range.mpr hindex) ?_
  · intro query _
    rw [liveUpdate_getD function state hinv index block hblock]
    split
    · subst query
      apply Measures.countP_le_of_imp
      intro v _ hq
      cases hp : (state.before[index]?.getD ({} : IndexSet)).contains v
      · rfl
      · have := hgrow v hp; simp_all
    · exact Nat.le_refl _
  · rw [liveUpdate_getD function state hinv index block hblock]
    simp only
    apply Measures.countP_lt_of_imp _ _ _ _ value huniverse
    · simp [hold]
    · simp [hnew]
    · intro v _ hq
      cases hp : (state.before[index]?.getD ({} : IndexSet)).contains v
      · rfl
      · have := hgrow v hp; simp_all

end LivenessTermination

def livenessWorklist (function : XFunction) (pending : List Nat) (queued : IndexSet)
    (state : Liveness) (hinv : LiveInv function state) : Except String Liveness :=
  match pending with
  | [] => .ok state
  | index :: pending =>
      match hblock : function.blocks[index]? with
      | none => throw "invalid liveness block index"
      | some block =>
          let after := successorsLive block state.before
          let previous := state.before[index]?.getD {}
          -- `liveBefore` is monotone and live sets only grow, so the union with
          -- `previous` does not change the result; it makes growth syntactic.
          let before := setUnion previous (block.instructions.foldr (liveBefore function) after)
          let next := liveUpdate state index before after
          have hnext : LiveInv function next := liveUpdate_inv function state hinv index block hblock after
          let queued := queued.erase index
          if hsame : sameIndexSet before previous then
            livenessWorklist function pending queued next hnext
          else
            let (pending, queued) :=
              block.predecessors.foldl (fun (pending, queued) predecessor =>
                if queued.contains predecessor then (pending, queued)
                else (predecessor :: pending, queued.insert predecessor)) (pending, queued)
            livenessWorklist function pending queued next hnext
termination_by (livePotential function state, pending.length)
decreasing_by
  · have hgrow : ∀ value, previous.contains value = true → before.contains value = true := by
      intro value hv; simp [before, contains_setUnion, hv]
    -- membership is unchanged, otherwise `sameIndexSet` would be false
    have hsameMem : ∀ value, before.contains value = previous.contains value := by
      intro value
      cases hb : before.contains value <;> cases hp : previous.contains value <;> try rfl
      · have := hgrow value hp; simp_all
      · exfalso
        unfold sameIndexSet withPtrEq at hsame
        simp only [Bool.and_eq_true, beq_iff_eq] at hsame
        have hmem : value ∈ before.toList := by
          rw [Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains]; exact hb
        rw [hsame.2, Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains] at hmem
        simp_all
    apply Prod.Lex.right'
    · exact Nat.le_of_eq (livePotential_update_eq function state hinv index block hblock before after hsameMem)
    · simp
  · have hgrow : ∀ value, previous.contains value = true → before.contains value = true := by
      intro value hv; simp [before, contains_setUnion, hv]
    have hexists : ∃ value, before.contains value = true ∧ previous.contains value = false := by
      apply Classical.byContradiction
      intro hnone
      apply hsame
      apply sameIndexSet_of_contains
      intro value
      cases hb : before.contains value <;> cases hp : previous.contains value <;> try rfl
      · have := hgrow value hp; simp_all
      · exact absurd ⟨value, hb, hp⟩ hnone
    obtain ⟨value, hb, hp⟩ := hexists
    apply Prod.Lex.left
    exact livePotential_update_lt function state hinv index block hblock before after hgrow value hb hp
      (hnext.2 index value (by
        rw [liveUpdate_getD function state hinv index block hblock]; simpa using hb))

def analyzeLiveness (function : XFunction) : Except String Liveness :=
  let indices := (List.range function.blocks.size).reverse
  livenessWorklist function indices (setOfList indices)
    { before := Array.replicate function.blocks.size {}, after := Array.replicate function.blocks.size {} }
    ⟨by simp, by
      intro index value h
      exfalso
      have hempty : (Array.replicate function.blocks.size ({} : IndexSet))[index]?.getD {} = {} := by
        rw [Array.getElem?_replicate]; split <;> rfl
      rw [hempty] at h
      simp at h⟩

/-- Over-approximates when the validator's `add_equations_builtin_arg` can match a source
operand of the first shape against an emitted operand of the second shape. -/
def debugShapesMayMatch : builtin_arg Nat → builtin_arg Nat → Bool
  | .BA _, .BA _ | .BA _, .BA_splitlong .. => true
  | .BA_int _, .BA_int _ | .BA_long _, .BA_long _ => true
  | .BA_float _, .BA_float _ | .BA_single _, .BA_single _ => true
  | .BA_loadstack .., .BA_loadstack .. | .BA_addrstack _, .BA_addrstack _ => true
  | .BA_loadglobal .., .BA_loadglobal .. | .BA_addrglobal .., .BA_addrglobal .. => true
  | .BA_splitlong .., .BA_splitlong .. | .BA_addptr .., .BA_addptr .. => true
  | _, _ => false

/-- Selects the debug operands to retain. The validator (`add_equations_debug_args`) matches
each retained operand against the earliest not-yet-passed source operand whose shape fits, so a
dropped operand must not fit the next retained one; otherwise the retained location would be
attributed to the dropped register. Live operands that would be misattributed are dropped too,
which only loses debug precision. -/
def keepDebugArguments (keep : builtin_arg Nat → Bool) (arguments : List (builtin_arg Nat)) :
    List (builtin_arg Nat) :=
  let rec go (dropped : List (builtin_arg Nat)) : List (builtin_arg Nat) → List (builtin_arg Nat)
    | [] => []
    | argument :: rest =>
        if keep argument && dropped.all (fun previous => !debugShapesMayMatch previous argument) then
          argument :: go [] rest
        else go (argument :: dropped) rest
  go [] arguments

def eliminateInstruction (function : XFunction) (instruction : XInstruction)
    (after : IndexSet) : List XInstruction :=
  match instruction with
  | .move source destination =>
      if after.contains destination || fixedStack function source then [instruction] else []
  | .op _ _ destination | .load _ _ _ destination =>
      if after.contains destination then [instruction] else []
  | .parmove sources destinations integerTemp floatTemp =>
      let pairs := (sources.zip destinations).filter fun (source, destination) =>
        after.contains destination || fixedStack function source
      match pairs with
      | [] => []
      | [(source, destination)] => [.move source destination]
      | _ => [.parmove (pairs.map Prod.fst) (pairs.map Prod.snd) integerTemp floatTemp]
  | .builtin (.EF_debug kind text types) arguments result =>
      let across := setRemove (params_of_builtin_res result) after
      [.builtin (.EF_debug kind text types)
        (keepDebugArguments (fun argument => (params_of_builtin_arg argument).all across.contains)
          arguments) result]
  | _ => [instruction]

def eliminateDeadCode (function : XFunction) (liveness : Liveness) : XFunction × Nat := Id.run do
  let mut blocks := function.blocks
  let mut removed := 0
  for index in [:blocks.size] do
    if let some block := blocks[index]? then
      let (_, code) := block.instructions.foldr (fun instruction (after, code) =>
        (liveBefore function instruction after, eliminateInstruction function instruction after ++ code))
        (liveness.after[index]?.getD {}, [])
      removed := removed + block.instructions.length - code.length
      blocks := blocks.set! index { block with instructions := code }
  return ({ function with blocks }, removed)

structure SpillCost where
  amount : Nat := 0
  accesses : Nat := 0
  unspillable : Bool := false
  stackOnly : Bool := false

structure Interference where
  adjacency : Array IndexSet
  preferences : Array IndexSet
  costs : Array SpillCost
  present : IndexSet := {}

def graphTouch (index : Nat) (graph : Interference) : Interference :=
  { graph with present := graph.present.insert index }

def graphEdge (left right : Nat) (graph : Interference) : Interference :=
  let graph := graphTouch right (graphTouch left graph)
  if left == right then graph else
    let ⟨adjacency, preferences, costs, present⟩ := graph
    let adjacency := if left < adjacency.size && right < adjacency.size then
        (adjacency.modify left (·.insert right)).modify right (·.insert left)
      else
        let leftSet := (adjacency[left]?.getD {}).insert right
        let rightSet := (adjacency[right]?.getD {}).insert left
        (adjacency.set! left leftSet).set! right rightSet
    { adjacency, preferences, costs, present }

def graphPreference (left right : Nat) (graph : Interference) : Interference :=
  let graph := graphTouch right (graphTouch left graph)
  if left == right then graph else
    let ⟨adjacency, preferences, costs, present⟩ := graph
    let preferences := (preferences.modify left (·.insert right)).modify right (·.insert left)
    { adjacency, preferences, costs, present }

def graphEdgeFromTouched (left right : Nat) (graph : Interference) : Interference :=
  let graph := graphTouch right graph
  if left == right then graph else
    let ⟨adjacency, preferences, costs, present⟩ := graph
    let adjacency := if left < adjacency.size && right < adjacency.size then
        (adjacency.modify left (·.insert right)).modify right (·.insert left)
      else
        let leftSet := (adjacency[left]?.getD {}).insert right
        let rightSet := (adjacency[right]?.getD {}).insert left
        (adjacency.set! left leftSet).set! right rightSet
    { adjacency, preferences, costs, present }

def graphLive (index : Nat) (live : IndexSet) (graph : Interference) : Interference :=
  live.foldl (fun graph other => graphEdgeFromTouched index other graph) (graphTouch index graph)

def graphDestroyed (registers : List mreg) (live : IndexSet) (graph : Interference) : Interference :=
  registers.foldl (fun graph register => graphLive (machineIndex register) live graph) graph

def graphPairwise (indices : List Nat) (graph : Interference) : Interference :=
  let live := setOfList indices
  indices.foldl (fun graph index => graphLive index live graph) graph

def charge (indices : List Nat) (amount accesses : Nat) (unspillable stackOnly : Bool)
    (graph : Interference) : Interference :=
  indices.foldl (fun graph index =>
    let cost := graph.costs[index]?.getD {}
    { graph with
      present := graph.present.insert index
      costs := graph.costs.set! index {
        amount := cost.amount + amount
        accesses := cost.accesses + accesses
        unspillable := cost.unspillable || unspillable
        stackOnly := cost.stackOnly || stackOnly } }) graph

def instructionCosts (function : XFunction) (instruction : XInstruction)
    (graph : Interference) : Interference :=
  match instruction with
  | .move source destination =>
      if fixedStack function source then charge [destination] 0 0 false true graph
      else if fixedStack function destination then charge [source] 0 0 false true graph
      else charge [source, destination] 1 1 false false graph
  | .reload source destination => charge [destination] 0 1 true false (charge [source] 1 1 false false graph)
  | .spill source destination => charge [source] 0 1 true false (charge [destination] 1 1 false false graph)
  | .parmove sources destinations integerTemp floatTemp =>
      charge [integerTemp, floatTemp] 0 0 true false (charge (sources ++ destinations) 1 1 false false graph)
  | .op _ arguments result | .load _ _ arguments result | .store _ _ arguments result =>
      charge (result :: arguments) 10 1 false false graph
  | .call _ target _ _ | .tailcall _ target _ => charge (targetUses target) 10 1 false false graph
  | .builtin (.EF_annot ..) _ _ | .builtin (.EF_debug ..) _ _ => graph
  | .builtin external arguments result =>
      let args := params_of_builtin_args arguments
      let results := params_of_builtin_res result
      -- Upstream (`Regalloc.ml`, `EF_vstore`/`EF_memcpy`) makes these results unspillable
      -- ("result is not used but should not be spilled"). We charge them like any builtin
      -- result: well-typed RTL may give them a `BR` result with an arbitrary live range (the
      -- pipeline only produces `BR_none`), and an unspillable one live across a call can
      -- exhaust the callee-saved registers. A spilled result gets a short spill temporary.
      match external with
      | .EF_annot_val .. => charge (args ++ results) 1 1 false false graph
      | _ => charge (args ++ results) 10 1 false false graph
  | .cond _ arguments _ _ => charge arguments 10 1 false false graph
  | .jumptable argument _ => charge [argument] 10 1 false false graph
  | _ => graph

def incoming (function : XFunction) (index : Nat) : Bool :=
  match (variableInfo function index).fixed with
  | some (.S .Incoming ..) => true
  | _ => false

def instructionInterference (configuration : Config.CompilerConfig) (function : XFunction)
    (instruction : XInstruction) (live : IndexSet) (graph : Interference) : Interference := Id.run do
  let mut graph := instructionCosts function instruction graph
  match instruction with
  | .move source destination | .reload source destination | .spill source destination =>
      graph := graphLive destination (live.erase source) (graphPreference source destination graph)
      if incoming function source then graph := graphLive (machineIndex temp_for_parent_frame) live graph
  | .parmove sources destinations integerTemp floatTemp =>
      for (source, destination) in sources.zip destinations do graph := graphPreference source destination graph
      let across := setRemove destinations live
      for destination in integerTemp :: floatTemp :: destinations do graph := graphLive destination across graph
      graph := graphPairwise destinations graph
      graph := graphLive integerTemp (setOfList (sources ++ destinations)) graph
      graph := graphLive floatTemp (setOfList (sources ++ destinations)) graph
      if sources.any (incoming function) then
        graph := graphLive (machineIndex temp_for_parent_frame) (addUses destinations across) graph
  | .op operation arguments result =>
      graph := graphLive result live graph
      if twoAddress operation then
        if let source :: rest := arguments then
          graph := graphPreference source result graph
          graph := graphLive result ((addUses rest live).erase source) graph
      graph := graphDestroyed (destroyed_by_op operation) (live.erase result) graph
  | .load chunk address _ result =>
      graph := graphDestroyed (destroyed_by_load chunk address) (live.erase result) (graphLive result live graph)
  | .store chunk address _ _ => graph := graphDestroyed (destroyed_by_store chunk address) live graph
  | .call _ target _ results =>
      graph := graphDestroyed (X86.Conventions1.destroyed_at_call configuration) (setRemove results live) graph
      graph := graphDestroyed [.AX] (setOfList (targetUses target)) graph
  | .tailcall _ target _ =>
      graph := graphDestroyed (.AX :: integerRemaining) (setOfList (targetUses target)) graph
  | .builtin external arguments result =>
      let results := params_of_builtin_res result
      let across := setRemove results live
      for result in results do graph := graphLive result across graph
      graph := graphPairwise results graph
      graph := graphDestroyed (destroyed_by_builtin external) across graph
      match external, arguments, result with
      | .EF_annot_val .., [.BA source], .BR destination => graph := graphPreference source destination graph
      | .EF_inline_asm _ _ clobbers, _, _ =>
          graph := graphDestroyed (destroyed_by_clobber clobbers)
            (setOfList (params_of_builtin_args arguments ++ results)) graph
      | _, _, _ => pure ()
  | .cond condition _ _ _ => graph := graphDestroyed (destroyed_by_cond condition) live graph
  | .jumptable _ _ => graph := graphDestroyed destroyed_by_jumptable live graph
  | _ => pure ()
  return graph

def buildInterference (configuration : Config.CompilerConfig) (function : XFunction)
    (liveness : Liveness) : Interference := Id.run do
  let mut graph : Interference := {
    adjacency := Array.replicate function.variables.size {}
    preferences := Array.replicate function.variables.size {}
    costs := Array.replicate function.variables.size {} }
  for index in [:function.blocks.size] do
    if let some block := function.blocks[index]? then
      let (_, next) := block.instructions.foldr (fun instruction (live, graph) =>
        (liveBefore function instruction live, instructionInterference configuration function instruction live graph))
        (liveness.after[index]?.getD {}, graph)
      graph := next
  return graphDestroyed destroyed_at_function_entry (liveness.before[function.entry]?.getD {}) graph

end CompCert4Lean.Allocator.Complete
