import CompCert4Lean.Allocator.Spilling
import CompCert4Lean.Backend.LTL

namespace CompCert4Lean.Allocator

open Common.AST Backend.Locations Backend.LTL X86.Machregs
open Foundation.Numbers.Rocq.Coq Lib.Maps

def locationClass : loc → Nat
  | .R register => machineClass register
  | .S _ _ type => registerClass type

def emitMove (source destination : loc) : Except String (List instruction) :=
  if locEqual source destination then .ok [] else
  match source, destination with
  | .R source, .R destination => .ok [.Lop .Omove [source] destination]
  | .R source, .S slot offset type => .ok [.Lsetstack source slot offset type]
  | .S slot offset type, .R destination => .ok [.Lgetstack slot offset type destination]
  | .S .., .S .. => .error "unresolved stack-to-stack move"

/-- The temporary for a stack-to-stack copy: of the source's class, except that a `Tany64`
source (a parallel-move save slot, which may hold a value of either class) takes the
destination's class, so that a saved float is not stored to a float slot from an integer
register. -/
def copyTemp (source destination : loc) (integerTemp floatTemp : mreg) : mreg :=
  let cls := match source with
    | .S _ _ .Tany64 => locationClass destination
    | _ => locationClass source
  if cls == 0 then integerTemp else floatTemp

/-- Whether `l` is a `Tany64` stack slot (it holds a value of either class). -/
def isAny64Slot : loc → Bool
  | .S _ _ .Tany64 => true
  | _ => false

/-- The temporary that breaks a cycle at `source`: `source`'s class, except that a `Tany64` slot
takes the class of a pending destination of `source` that is not itself a `Tany64` slot (a copy
between two `Tany64` slots works through either temporary), and the integer one otherwise.
`parallelMoves` uses it only for sources that are not `Tany64` slots (those take `anySaveCode`). -/
def cycleTemp (source : loc) (moves : List (loc × loc)) (integerTemp floatTemp : mreg) : mreg :=
  if isAny64Slot source then
    match moves.find? (fun (s, d) => locEqual s source && !isAny64Slot d) with
    | some (_, d) => if locationClass d == 0 then integerTemp else floatTemp
    | none => integerTemp
  else if locationClass source == 0 then integerTemp else floatTemp

theorem cycleTemp_cases (source : loc) (moves : List (loc × loc)) (integerTemp floatTemp : mreg) :
    cycleTemp source moves integerTemp floatTemp = integerTemp ∨
      cycleTemp source moves integerTemp floatTemp = floatTemp := by
  unfold cycleTemp
  split
  · split
    · split <;> simp
    · simp
  · split <;> simp

def emitParallelCopy (source destination : loc) (integerTemp floatTemp : mreg)
    : Except String (List instruction) :=
  if locEqual source destination then .ok [] else
  match source, destination with
  | .S sourceSlot sourceOffset sourceType, .S destinationSlot destinationOffset destinationType =>
      let temporary := copyTemp source destination integerTemp floatTemp
      .ok [.Lgetstack sourceSlot sourceOffset sourceType temporary,
           .Lsetstack temporary destinationSlot destinationOffset destinationType]
  | _, _ => emitMove source destination

def replaceMoveSources (source replacement : loc) (moves : List (loc × loc)) : List (loc × loc) :=
  moves.map fun (original, destination) =>
    (if locEqual original source then replacement else original, destination)

/-- Whether `location` overlaps a destination of a pending move; only such sources can
keep a move from being ready. -/
def blocksMoves (moves : List (loc × loc)) (location : loc) : Bool :=
  moves.any fun (_, destination) => !locDisjoint destination location

/-- One past the last local stack word written by a destination. -/
def destinationEnd : loc → Nat
  | .S .Local offset type => (intOfZ offset).toNat + slotWords type
  | _ => 0

/-- A local slot at or above `nextSlot` that no destination overlaps. -/
def freshSlot (moves : List (loc × loc)) (nextSlot : Nat) : Nat :=
  moves.foldl (fun result (_, destination) => max result (destinationEnd destination)) nextSlot

/-- Destinations never alias the parallel-move temporaries. -/
def MovesSafe (integerTemp floatTemp : mreg) (moves : List (loc × loc)) : Prop :=
  ∀ move ∈ moves, locDisjoint move.2 (.R integerTemp) = true ∧ locDisjoint move.2 (.R floatTemp) = true

/-- Moves whose source overlaps some destination. -/
def blockingCount (moves : List (loc × loc)) : Nat :=
  moves.countP fun (source, _) => blocksMoves moves source

section ParallelMoveTermination

theorem locDisjoint_iff (left right : loc) : locDisjoint left right = true ↔ Loc.diff left right := by
  unfold locDisjoint
  cases h : Loc.diff_dec left right with
  | left hd => simp [hd]
  | right hn => simp [hn]

theorem freshSlot_ge (moves : List (loc × loc)) (nextSlot : Nat) :
    nextSlot ≤ freshSlot moves nextSlot ∧
      ∀ move ∈ moves, destinationEnd move.2 ≤ freshSlot moves nextSlot := by
  unfold freshSlot
  induction moves generalizing nextSlot with
  | nil => simp
  | cons move rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max nextSlot (destinationEnd move.2))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hr
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 m hr

theorem disjoint_fresh (destination : loc) (fresh : Nat) (type : typ)
    (hend : destinationEnd destination ≤ fresh) :
    locDisjoint destination (.S .Local (ZArith.BinInt.Z.of_nat fresh) type) = true := by
  rw [locDisjoint_iff]
  match destination with
  | .R _ => trivial
  | .S slot offset dtype =>
      cases slot with
      | Local =>
          right; left
          have hpos := Backend.Locations.typesize_pos dtype
          change intOfZ (ZArith.BinInt.Z.add offset (Backend.Locations.typesize dtype)) ≤
            intOfZ (ZArith.BinInt.Z.of_nat fresh)
          change 0 < intOfZ (Backend.Locations.typesize dtype) at hpos
          simp only [destinationEnd, slotWords] at hend
          simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
          have := Int.self_le_toNat (intOfZ offset)
          have := Int.toNat_of_nonneg (Int.le_of_lt hpos)
          have hcast : Int.ofNat fresh = (fresh : Int) := rfl
          rw [hcast]
          omega
      | Incoming => left; simp
      | Outgoing => left; simp

theorem blocksMoves_replace (moves : List (loc × loc)) (source replacement location : loc) :
    blocksMoves (replaceMoveSources source replacement moves) location = blocksMoves moves location := by
  unfold blocksMoves replaceMoveSources
  simp [List.any_map, Function.comp_def]

theorem movesSafe_replace (integerTemp floatTemp : mreg) (moves : List (loc × loc))
    (source replacement : loc) (h : MovesSafe integerTemp floatTemp moves) :
    MovesSafe integerTemp floatTemp (replaceMoveSources source replacement moves) := by
  intro move hmove
  unfold replaceMoveSources at hmove
  obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp hmove
  exact h original hmem

theorem movesSafe_sublist (integerTemp floatTemp : mreg) (moves pending : List (loc × loc))
    (hsub : ∀ move ∈ pending, move ∈ moves) (h : MovesSafe integerTemp floatTemp moves) :
    MovesSafe integerTemp floatTemp pending := fun move hmove => h move (hsub move hmove)

theorem temp_not_blocking (integerTemp floatTemp : mreg) (moves : List (loc × loc))
    (h : MovesSafe integerTemp floatTemp moves) (temporary : mreg)
    (htemp : temporary = integerTemp ∨ temporary = floatTemp) :
    blocksMoves moves (.R temporary) = false := by
  unfold blocksMoves
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨move, hmem, hblock⟩ := List.any_eq_true.mp hany
  have := h move hmem
  rcases htemp with rfl | rfl <;> simp_all

theorem fresh_not_blocking (moves : List (loc × loc)) (fresh : Nat) (type : typ)
    (hfresh : ∀ move ∈ moves, destinationEnd move.2 ≤ fresh) :
    blocksMoves moves (.S .Local (ZArith.BinInt.Z.of_nat fresh) type) = false := by
  unfold blocksMoves
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨move, hmem, hblock⟩ := List.any_eq_true.mp hany
  have := disjoint_fresh move.2 fresh type (hfresh move hmem)
  simp_all

/-- Redirecting a non-blocking source to another non-blocking location keeps the count. -/
theorem blockingCount_replace_le (moves : List (loc × loc)) (source replacement : loc)
    (hrep : blocksMoves moves replacement = false) :
    blockingCount (replaceMoveSources source replacement moves) ≤ blockingCount moves := by
  unfold blockingCount
  rw [show replaceMoveSources source replacement moves = moves.map (fun (original, destination) =>
      (if locEqual original source then replacement else original, destination)) from rfl]
  rw [List.countP_map]
  apply Measures.countP_le_of_imp
  intro move _ h
  simp only [Function.comp_def] at h
  rw [show blocksMoves (List.map _ moves) = blocksMoves (replaceMoveSources source replacement moves)
    from rfl, blocksMoves_replace] at h
  split at h
  · simp_all
  · exact h

theorem blockingCount_replace_lt (moves : List (loc × loc)) (source replacement : loc)
    (hrep : blocksMoves moves replacement = false) (destination : loc)
    (hmem : (source, destination) ∈ moves) (hblocks : blocksMoves moves source = true) :
    blockingCount (replaceMoveSources source replacement moves) < blockingCount moves := by
  unfold blockingCount
  rw [show replaceMoveSources source replacement moves = moves.map (fun (original, destination) =>
      (if locEqual original source then replacement else original, destination)) from rfl]
  rw [List.countP_map]
  refine Measures.countP_lt_of_imp _ _ _ ?_ (source, destination) hmem ?_ ?_
  · intro move _ h
    simp only [Function.comp_def] at h
    rw [show blocksMoves (List.map _ moves) = blocksMoves (replaceMoveSources source replacement moves)
      from rfl, blocksMoves_replace] at h
    split at h
    · simp_all
    · exact h
  · exact hblocks
  · simp only [Function.comp_def]
    rw [show blocksMoves (List.map _ moves) = blocksMoves (replaceMoveSources source replacement moves)
      from rfl, blocksMoves_replace]
    have : locEqual source source = true := by
      unfold locEqual; cases Loc.eq source source with
      | left _ => rfl
      | right h => exact absurd rfl h
    simp [this, hrep]

theorem blocksMoves_eraseIdx (moves : List (loc × loc)) (index : Nat) (location : loc) :
    blocksMoves (moves.eraseIdx index) location = true → blocksMoves moves location = true := by
  unfold blocksMoves
  intro h
  obtain ⟨move, hmem, hblock⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨move, List.mem_of_mem_eraseIdx hmem, hblock⟩

theorem countP_eraseIdx_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) (index : Nat), (l.eraseIdx index).countP p ≤ l.countP p
  | [], _ => by simp
  | x :: rest, 0 => by
      simp only [List.eraseIdx_cons_zero, List.countP_cons]
      split <;> omega
  | x :: rest, index + 1 => by
      simp only [List.eraseIdx_cons_succ, List.countP_cons]
      have := countP_eraseIdx_le p rest index
      omega

theorem blockingCount_eraseIdx_le (moves : List (loc × loc)) (index : Nat) :
    blockingCount (moves.eraseIdx index) ≤ blockingCount moves := by
  unfold blockingCount
  apply Nat.le_trans (Measures.countP_le_of_imp
    (fun (move : loc × loc) => blocksMoves moves move.1) _ _ ?_)
  · exact countP_eraseIdx_le _ _ _
  · intro move _ h; exact blocksMoves_eraseIdx moves index move.1 h

theorem lex_of_le_of_lt (a b c d : Nat) (hab : a ≤ b) (hcd : c < d) :
    Prod.Lex (· < ·) (· < ·) (a, c) (b, d) := by
  rcases Nat.lt_or_eq_of_le hab with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ hcd

theorem locEqual_temp_false (integerTemp floatTemp : mreg) (moves : List (loc × loc))
    (hsafe : MovesSafe integerTemp floatTemp moves) (source : loc)
    (hblocks : blocksMoves moves source = true) (t : mreg)
    (htemp : t = integerTemp ∨ t = floatTemp) : locEqual source (.R t) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have : source = .R t := by
    unfold locEqual at heq
    split at heq
    · assumption
    · simp at heq
  rw [this, temp_not_blocking _ _ _ hsafe _ htemp] at hblocks
  simp at hblocks

theorem cycle_lt (integerTemp floatTemp : mreg) (moves : List (loc × loc))
    (hsafe : MovesSafe integerTemp floatTemp moves) (source destination : loc)
    (hmem : (source, destination) ∈ moves) (hblocks : blocksMoves moves source = true) (t : mreg)
    (htemp : t = integerTemp ∨ t = floatTemp) :
    blockingCount (replaceMoveSources source (.R t) moves) < blockingCount moves :=
  blockingCount_replace_lt _ _ _ (temp_not_blocking _ _ _ hsafe _ htemp) destination hmem hblocks

theorem cycle_saved_lt (integerTemp floatTemp : mreg) (moves : List (loc × loc))
    (hsafe : MovesSafe integerTemp floatTemp moves) (source destination : loc)
    (hmem : (source, destination) ∈ moves) (hblocks : blocksMoves moves source = true) (t : mreg)
    (htemp : t = integerTemp ∨ t = floatTemp) (fresh : Nat)
    (hfresh : ∀ move ∈ moves, destinationEnd move.2 ≤ fresh) (type : typ) :
    blockingCount (replaceMoveSources source (.R t)
      (replaceMoveSources (.R t) (.S .Local (ZArith.BinInt.Z.of_nat fresh) type) moves)) <
      blockingCount moves := by
  have hne := locEqual_temp_false _ _ _ hsafe _ hblocks _ htemp
  apply Nat.lt_of_lt_of_le
  · apply blockingCount_replace_lt _ _ _
      (temp_not_blocking _ _ _ (movesSafe_replace _ _ _ _ _ hsafe) _ htemp) destination
    · unfold replaceMoveSources
      exact List.mem_map.mpr ⟨_, hmem, by simp [hne]⟩
    · rw [blocksMoves_replace]; exact hblocks
  · exact blockingCount_replace_le _ _ _ (fresh_not_blocking _ _ _ hfresh)

/-- Breaking a cycle at a slot by saving it to a fresh slot. -/
theorem cycle_slot_lt (moves : List (loc × loc)) (source destination : loc)
    (hmem : (source, destination) ∈ moves) (hblocks : blocksMoves moves source = true)
    (fresh : Nat) (hfresh : ∀ move ∈ moves, destinationEnd move.2 ≤ fresh) (type : typ) :
    blockingCount (replaceMoveSources source (.S .Local (ZArith.BinInt.Z.of_nat fresh) type) moves) <
      blockingCount moves :=
  blockingCount_replace_lt _ _ _ (fresh_not_blocking _ _ _ hfresh) destination hmem hblocks

/-- As `cycle_slot_lt`, after first saving a register `r` (not the slot) to a fresh slot. -/
theorem cycle_slot_saved_lt (moves : List (loc × loc)) (source destination : loc)
    (hmem : (source, destination) ∈ moves) (hblocks : blocksMoves moves source = true)
    (r : mreg) (hr : source ≠ .R r) (fresh fresh' : Nat)
    (hfresh : ∀ move ∈ moves, destinationEnd move.2 ≤ fresh)
    (hfresh' : ∀ move ∈ moves, destinationEnd move.2 ≤ fresh') (type : typ) :
    blockingCount (replaceMoveSources source (.S .Local (ZArith.BinInt.Z.of_nat fresh') type)
      (replaceMoveSources (.R r) (.S .Local (ZArith.BinInt.Z.of_nat fresh) type) moves)) <
      blockingCount moves := by
  have hne : locEqual source (.R r) = false := by
    unfold locEqual; split
    · contradiction
    · rfl
  apply Nat.lt_of_lt_of_le
  · apply blockingCount_replace_lt _ _ _ ?_ destination
    · unfold replaceMoveSources
      exact List.mem_map.mpr ⟨_, hmem, by simp [hne]⟩
    · rw [blocksMoves_replace]; exact hblocks
    · rw [blocksMoves_replace]; exact fresh_not_blocking _ _ _ hfresh'
  · exact blockingCount_replace_le _ _ _ (fresh_not_blocking _ _ _ hfresh)

/-- With no ready move, every destination overlaps some source, which is then blocking. -/
theorem blocking_of_not_ready (moves : List (loc × loc)) (hempty : moves.isEmpty = false)
    (hready : moves.findIdx? (fun (_, destination) =>
      moves.all fun (source, _) => locDisjoint destination source) = none)
    (hpick : moves.find? (fun (source, _) => blocksMoves moves source) = none) : False := by
  obtain ⟨first, hfirst⟩ : ∃ move, move ∈ moves := by
    cases moves with
    | nil => simp at hempty
    | cons move _ => exact ⟨move, by simp⟩
  have hnotready := List.findIdx?_eq_none_iff.mp hready first hfirst
  obtain ⟨other, hother, hoverlap⟩ : ∃ other ∈ moves, locDisjoint first.2 other.1 = false := by
    simpa [List.all_eq_false] using hnotready
  apply List.find?_eq_none.mp hpick other hother
  unfold blocksMoves
  exact List.any_eq_true.mpr ⟨first, hfirst, by simpa using hoverlap⟩

theorem moves_safe_of_disjoint (sources destinations : List loc) (integerTemp floatTemp : mreg)
    (hdisjoint : (sources ++ destinations).all (fun location =>
      locDisjoint location (.R integerTemp) && locDisjoint location (.R floatTemp)) = true) :
    MovesSafe integerTemp floatTemp
      ((sources.zip destinations).filter fun (source, destination) => !locEqual source destination) := by
  intro move hmove
  have hzip := (List.mem_filter.mp hmove).1
  have hdest : move.2 ∈ destinations := (List.of_mem_zip hzip).2
  have := List.all_eq_true.mp hdisjoint move.2 (List.mem_append_right _ hdest)
  simpa using this

/-! ### Breaking a cycle at a `Tany64` slot

A `Tany64` slot may feed destinations of both classes (copy sources of different classes can
share one colour slot), which no one register temporary suits. Such a cycle is broken by
saving the slot, through the integer temporary, to a fresh `Tany64` slot; if the integer
temporary is itself a pending source it is first saved to another fresh slot. -/

/-- Whether the integer temporary is a pending source. -/
def anyUsed (integerTemp : mreg) (moves : List (loc × loc)) : Bool :=
  moves.any fun (source, _) => locEqual source (.R integerTemp)

/-- The word of the save slot for the `Tany64` source (above the temporary's, if any). -/
def anySlot (integerTemp : mreg) (moves : List (loc × loc)) (nextSlot : Nat) : Nat :=
  freshSlot moves nextSlot + if anyUsed integerTemp moves then 2 else 0

/-- The moves left after saving `source`. -/
def anyPending (integerTemp : mreg) (source : loc) (moves : List (loc × loc)) (nextSlot : Nat) :
    List (loc × loc) :=
  replaceMoveSources source
    (.S .Local (ZArith.BinInt.Z.of_nat (anySlot integerTemp moves nextSlot)) .Tany64)
    (if anyUsed integerTemp moves then
      replaceMoveSources (.R integerTemp)
        (.S .Local (ZArith.BinInt.Z.of_nat (freshSlot moves nextSlot)) .Tany64) moves
    else moves)

/-- The next free slot after saving `source`. -/
def anyNext (integerTemp : mreg) (moves : List (loc × loc)) (nextSlot : Nat) : Nat :=
  anySlot integerTemp moves nextSlot + 2

/-- The code saving `source`. -/
def anySaveCode (integerTemp : mreg) (source : loc) (moves : List (loc × loc)) (nextSlot : Nat) :
    List instruction :=
  (if anyUsed integerTemp moves then
    [.Lsetstack integerTemp .Local (ZArith.BinInt.Z.of_nat (freshSlot moves nextSlot)) .Tany64]
  else []) ++
  match source with
  | .S slot offset type =>
      [.Lgetstack slot offset type integerTemp,
       .Lsetstack integerTemp .Local
         (ZArith.BinInt.Z.of_nat (anySlot integerTemp moves nextSlot)) .Tany64]
  | .R _ => []

theorem movesSafe_anyPending (integerTemp floatTemp : mreg) (source : loc)
    (moves : List (loc × loc)) (nextSlot : Nat) (h : MovesSafe integerTemp floatTemp moves) :
    MovesSafe integerTemp floatTemp (anyPending integerTemp source moves nextSlot) := by
  unfold anyPending
  apply movesSafe_replace
  split
  · exact movesSafe_replace _ _ _ _ _ h
  · exact h

theorem anyPending_lt (integerTemp : mreg) (moves : List (loc × loc)) (nextSlot : Nat)
    (source destination : loc) (hmem : (source, destination) ∈ moves)
    (hblocks : blocksMoves moves source = true) (hany : isAny64Slot source = true) :
    blockingCount (anyPending integerTemp source moves nextSlot) < blockingCount moves := by
  have hf := (freshSlot_ge moves nextSlot).2
  unfold anyPending anySlot
  split
  · exact cycle_slot_saved_lt _ _ _ hmem hblocks _
      (by intro h; rw [h] at hany; simp [isAny64Slot] at hany) _ _ hf
      (fun m hm => Nat.le_trans (hf m hm) (Nat.le_add_right _ _)) _
  · exact cycle_slot_lt _ _ _ hmem hblocks _ (by simpa using hf) _

end ParallelMoveTermination

def parallelMoves (integerTemp floatTemp : mreg) (moves : List (loc × loc)) (nextSlot : Nat)
    (code : List instruction) (hsafe : MovesSafe integerTemp floatTemp moves) :
    Except String (List instruction × Nat) :=
  if hempty : moves.isEmpty then .ok (code, nextSlot) else
      match hready : moves.findIdx? (fun (_, destination) =>
          moves.all fun (source, _) => locDisjoint destination source) with
      | some index =>
          have hindex : index < moves.length := by
            obtain ⟨h, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hready; exact h
          let source := moves[index].1
          let destination := moves[index].2
          let erased := moves.eraseIdx index
          have herased : MovesSafe integerTemp floatTemp erased :=
            movesSafe_sublist _ _ moves erased (fun _ h => List.mem_of_mem_eraseIdx h) hsafe
          let temporary := copyTemp source destination integerTemp floatTemp
          let stackToStack := match source, destination with
            | .S .., .S .. => true
            | _, _ => false
          if hsave : stackToStack && erased.any (fun (source, _) => locEqual source (.R temporary)) then
            let fresh := freshSlot erased nextSlot
            -- `Tany64` holds a value of either class (a `Tsingle` one included).
            let type := typ.Tany64
            let saved := loc.S .Local (ZArith.BinInt.Z.of_nat fresh) type
            match hpreceding : emitMove (.R temporary) saved with
            | .error message => .error message
            | .ok preceding =>
                let pending := replaceMoveSources (.R temporary) saved erased
                match emitParallelCopy source destination integerTemp floatTemp with
                | .error message => .error message
                | .ok copy =>
                    parallelMoves integerTemp floatTemp pending (fresh + 2) (code ++ preceding ++ copy)
                      (movesSafe_replace _ _ _ _ _ herased)
          else
            match emitParallelCopy source destination integerTemp floatTemp with
            | .error message => .error message
            | .ok copy => parallelMoves integerTemp floatTemp erased nextSlot (code ++ copy) herased
      | none =>
          match hpick : moves.find? (fun (source, _) => blocksMoves moves source) with
          | none => (blocking_of_not_ready moves (by simpa using hempty) hready hpick).elim
          | some (source, sourceDestination) =>
            if hany : isAny64Slot source = false then
              let temporary := cycleTemp source moves integerTemp floatTemp
              if hused : moves.any (fun (source, _) => locEqual source (.R temporary)) then
                let fresh := freshSlot moves nextSlot
                let type := typ.Tany64
                let saved := loc.S .Local (ZArith.BinInt.Z.of_nat fresh) type
                match emitMove (.R temporary) saved with
                | .error message => .error message
                | .ok spill =>
                    let saving := replaceMoveSources (.R temporary) saved moves
                    match emitMove source (.R temporary) with
                    | .error message => .error message
                    | .ok copy =>
                        parallelMoves integerTemp floatTemp
                          (replaceMoveSources source (.R temporary) saving) (fresh + 2)
                          (code ++ spill ++ copy)
                          (movesSafe_replace _ _ _ _ _ (movesSafe_replace _ _ _ _ _ hsafe))
              else
                match emitMove source (.R temporary) with
                | .error message => .error message
                | .ok copy =>
                    parallelMoves integerTemp floatTemp (replaceMoveSources source (.R temporary) moves)
                      nextSlot (code ++ copy) (movesSafe_replace _ _ _ _ _ hsafe)
            else
              -- a `Tany64` slot: save it to a fresh `Tany64` slot (see `anySaveCode`)
              parallelMoves integerTemp floatTemp (anyPending integerTemp source moves nextSlot)
                (anyNext integerTemp moves nextSlot)
                (code ++ anySaveCode integerTemp source moves nextSlot)
                (movesSafe_anyPending _ _ _ _ _ hsafe)
termination_by (blockingCount moves, moves.length)
decreasing_by
  all_goals first
    | (apply lex_of_le_of_lt
       · exact Nat.le_trans (blockingCount_replace_le _ _ _ (fresh_not_blocking _ _ _
           (freshSlot_ge _ _).2)) (blockingCount_eraseIdx_le _ _)
       · simp only [replaceMoveSources, List.length_map, List.length_eraseIdx_of_lt hindex]
         have := hindex; omega)
    | (apply lex_of_le_of_lt
       · exact blockingCount_eraseIdx_le _ _
       · simp only [List.length_eraseIdx_of_lt hindex]
         have := hindex; omega)
    | (apply Prod.Lex.left
       have hmem := List.mem_of_find?_eq_some hpick
       have hblocks : blocksMoves moves source = true := by
         have := List.find?_some hpick; simpa using this
       first
         | exact anyPending_lt _ _ _ _ _ hmem hblocks (by simpa using hany)
         | exact cycle_saved_lt _ _ _ hsafe _ _ hmem hblocks _ (cycleTemp_cases _ _ _ _) _
             (freshSlot_ge _ _).2 _
         | exact cycle_lt _ _ _ hsafe _ _ hmem hblocks _ (cycleTemp_cases _ _ _ _))

def resolveParallelMoves (sources destinations : List loc) (integerTemp floatTemp : mreg)
    (nextSlot : Nat) : Except String (List instruction × Nat) := do
  unless sources.length == destinations.length do throw "parallel move arity mismatch"
  unless machineClass integerTemp == 0 && machineClass floatTemp == 1 do
    throw "parallel move temporary has the wrong register class"
  if hdisjoint : (sources ++ destinations).all (fun location =>
      locDisjoint location (.R integerTemp) && locDisjoint location (.R floatTemp)) then
    let moves := (sources.zip destinations).filter fun (source, destination) =>
      !locEqual source destination
    parallelMoves integerTemp floatTemp moves nextSlot []
      (moves_safe_of_disjoint sources destinations integerTemp floatTemp hdisjoint)
  else throw "parallel move temporary aliases an operand"

def allocatedBuiltinResult (coloring : Coloring) : builtin_res Nat → Except String (builtin_res mreg)
  | .BR index => return .BR (← allocatedRegister coloring index)
  | .BR_none => return .BR_none
  | .BR_splitlong high low =>
      return .BR_splitlong (← allocatedBuiltinResult coloring high) (← allocatedBuiltinResult coloring low)

def allocatedBuiltinArg (coloring : Coloring) : builtin_arg Nat → Except String (builtin_arg loc)
  | .BA index => return .BA (← allocatedLocation coloring index)
  | .BA_int value => return .BA_int value
  | .BA_long value => return .BA_long value
  | .BA_float value => return .BA_float value
  | .BA_single value => return .BA_single value
  | .BA_loadstack chunk offset => return .BA_loadstack chunk offset
  | .BA_addrstack offset => return .BA_addrstack offset
  | .BA_loadglobal chunk symbol offset => return .BA_loadglobal chunk symbol offset
  | .BA_addrglobal symbol offset => return .BA_addrglobal symbol offset
  | .BA_splitlong high low =>
      return .BA_splitlong (← allocatedBuiltinArg coloring high) (← allocatedBuiltinArg coloring low)
  | .BA_addptr left right =>
      return .BA_addptr (← allocatedBuiltinArg coloring left) (← allocatedBuiltinArg coloring right)

def allocatedTarget (coloring : Coloring) : Sum Nat ident → Except String (Sum mreg ident)
  | .inl index => return .inl (← allocatedRegister coloring index)
  | .inr symbol => return .inr symbol

def emitInstruction (coloring : Coloring) (source : XInstruction) (nextSlot : Nat)
    : Except String (List instruction × Nat) := do
  match source with
  | .parmove sources destinations integerTemp floatTemp =>
      resolveParallelMoves (← sources.mapM (allocatedLocation coloring))
        (← destinations.mapM (allocatedLocation coloring)) (← allocatedRegister coloring integerTemp)
        (← allocatedRegister coloring floatTemp) nextSlot
  | .move source destination | .reload source destination | .spill source destination =>
      return (← emitMove (← allocatedLocation coloring source) (← allocatedLocation coloring destination),
        nextSlot)
  | .op operation arguments destination =>
      let arguments ← arguments.mapM (allocatedRegister coloring)
      let destination ← allocatedRegister coloring destination
      if twoAddress operation then
        if let source :: rest := arguments then
          unless regEqual source destination || !rest.any (regEqual destination) do
            throw "two-address result overlaps a remaining operand"
          return ((← emitMove (.R source) (.R destination)) ++
            [.Lop operation (destination :: rest) destination], nextSlot)
        else throw "two-address operation has no source operand"
      else return ([.Lop operation arguments destination], nextSlot)
  | .load chunk address arguments destination =>
      return ([.Lload chunk address (← arguments.mapM (allocatedRegister coloring))
        (← allocatedRegister coloring destination)], nextSlot)
  | .store chunk address arguments source =>
      return ([.Lstore chunk address (← arguments.mapM (allocatedRegister coloring))
        (← allocatedRegister coloring source)], nextSlot)
  | .call sign target _ _ => return ([.Lcall sign (← allocatedTarget coloring target)], nextSlot)
  | .tailcall sign target _ => return ([.Ltailcall sign (← allocatedTarget coloring target)], nextSlot)
  | .builtin external arguments result =>
      return ([.Lbuiltin external (← arguments.mapM (allocatedBuiltinArg coloring))
        (← allocatedBuiltinResult coloring result)], nextSlot)
  | .branch successor => return ([.Lbranch successor], nextSlot)
  | .cond condition arguments ifTrue ifFalse =>
      return ([.Lcond condition (← arguments.mapM (allocatedRegister coloring)) ifTrue ifFalse], nextSlot)
  | .jumptable argument targets =>
      return ([.Ljumptable (← allocatedRegister coloring argument) targets], nextSlot)
  | .ret _ => return ([.Lreturn], nextSlot)

def allocatedStackWords (coloring : Coloring) : Nat :=
  coloring.locations.foldl (fun count location => match location with
    | .S .Local offset type => max count ((intOfZ offset).toNat + slotWords type)
    | _ => count) 0

def emittedLocations : instruction → List loc
  | .Lop _ arguments result | .Lload _ _ arguments result | .Lstore _ _ arguments result =>
      (result :: arguments).map loc.R
  | .Lgetstack slot offset type register | .Lsetstack register slot offset type =>
      [.R register, .S slot offset type]
  | .Lcall _ (.inl target) | .Ltailcall _ (.inl target) => [.R target]
  | .Lbuiltin _ arguments result => params_of_builtin_args arguments ++ (params_of_builtin_res result).map loc.R
  | .Lcond _ arguments _ _ => arguments.map loc.R
  | .Ljumptable argument _ => [.R argument]
  | _ => []

def emitLTL (function : XFunction) (coloring : Coloring) : Except String (Backend.LTL.function × Nat × Nat) := do
  let mut code := PTree.empty (List instruction)
  let mut nextSlot := allocatedStackWords coloring
  let mut removed := 0
  for block in function.blocks do
    let mut instructions := []
    for source in block.instructions do
      let (emitted, afterSlot) ← emitInstruction coloring source nextSlot
      nextSlot := afterSlot
      match source with
      | .move .. | .spill .. | .reload .. => if emitted.isEmpty then removed := removed + 1
      | .parmove sources _ _ _ => removed := removed + (sources.length - emitted.length)
      | _ => pure ()
      instructions := instructions ++ emitted
    code := PTree.set block.source instructions code
  let some entry := function.blocks[function.entry]? | throw "invalid allocated function entry"
  return ({ fn_sig := function.signature, fn_stacksize := function.stacksize
            fn_code := code, fn_entrypoint := entry.source }, removed, nextSlot)

end CompCert4Lean.Allocator
