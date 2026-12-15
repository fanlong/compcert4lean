import CompCert4Lean.Allocator.Complete.KeyTypesFacts
import CompCert4Lean.Allocator.Complete.EntryLayoutProof
import CompCert4Lean.Allocator.Complete.EntryObligation
import CompCert4Lean.Allocator.Complete.KeyAssembly

set_option autoImplicit false

/-!
# The `start` field of `KeyTypesProof.SlotTypePremises`

The annotation's holds at a block start come from the end of another block (`holdsAtBlocks`), so
their types follow from a traversal invariant, `HTyped`: every key `holdsOf` reports for a
variable fits the variable's own type. Range roots report their origin keys (`OriginTyped`); a
non-root's holds follow `holdsStep`, whose value types `holdsTypes` track along a block like
`KeyTypesProof.valueTypes` do for the key trace: a root's value type is its own type, a move
target takes its source's, a variable given no keys takes its own type, and a spill temporary
joins its type with its spilled value's. The block-level premise `EndTyped` asks that a block
ends with every non-root's value type within its own type.
-/

namespace CompCert4Lean.Allocator.Complete.KeyTypesStart

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof KeyTypesProof
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Config (CompilerConfig)

/-- `z` is a range root: `holdsOf` reports its origin keys. -/
def isRoot (origin : Array (List Nat)) (z : Nat) : Bool := !(origin[z]?.getD []).isEmpty

/-- A common supertype of two types: the larger if they are ordered, else `Tany64`. -/
def joinT (a b : typ) : typ :=
  if subtype a b then b else if subtype b a then a
  else if subtype a .Tany32 && subtype b .Tany32 then .Tany32 else .Tany64

/-- The value type `holdsOf` gives a move source. -/
def srcT (origin : Array (List Nat)) (X : XFunction) (vh : Nat → typ) (s : Nat) : typ :=
  if isRoot origin s then (variableInfo X s).type else vh s

/-- Set `d`'s value type. -/
def setT (vh : Nat → typ) (d : Nat) (ty : typ) : Nat → typ := fun z => if z = d then ty else vh z

/-- One `holdsStep` on value types. -/
def vhStep (origin : Array (List Nat)) (X : XFunction) (vh : Nat → typ) : XInstruction → Nat → typ
  | .move s d | .reload s d => setT vh d (srcT origin X vh s)
  | .spill tmp v =>
      let vh1 := setT vh v (variableInfo X v).type
      setT vh1 tmp (if isRoot origin v then joinT (vh1 tmp) (variableInfo X v).type else vh1 tmp)
  | .parmove ss ds _ _ =>
      (ds.zip (ss.map (srcT origin X vh))).foldl (fun vh (d, ty) => setT vh d ty) vh
  | .op _ _ d | .load _ _ _ d => setT vh d (variableInfo X d).type
  | .call _ _ _ rs => rs.foldl (fun vh d => setT vh d (variableInfo X d).type) vh
  | .builtin _ _ res =>
      (params_of_builtin_res res).foldl (fun vh d => setT vh d (variableInfo X d).type) vh
  | _ => vh

/-- The value types of the annotation's holds before position `p` of `xs`, from own types. -/
def holdsTypes (origin : Array (List Nat)) (X : XFunction) (xs : List XInstruction) (p : Nat) :
    Nat → typ :=
  (xs.take p).foldl (vhStep origin X) fun z => (variableInfo X z).type

/-! ## Typed holds -/

theorem setHolds_nonroot' {origin : Array (List Nat)} {v : Nat} {H : Holds}
    (hv : origin[v]?.getD [] = []) : (setHolds origin v [] H).getD v [] = [] := by
  rw [KeyFinish.setHolds_nonroot _ _ hv]; simp

section
variable {env : RTLtyping.regenv} {origin : Array (List Nat)} {X : XFunction}

/-- Every key of a non-root's holds fits its value type. -/
def HFit (env : RTLtyping.regenv) (origin : Array (List Nat)) (vh : Nat → typ) (H : Holds) : Prop :=
  ∀ z, isRoot origin z = false → ∀ k ∈ H.getD z [],
    subtype (env (PArith.BinPos.Pos.of_nat k)) (vh z) = true

/-- A range root's origin keys fit its own type. -/
def OriginTyped (env : RTLtyping.regenv) (origin : Array (List Nat)) (X : XFunction) : Prop :=
  ∀ z, ∀ k ∈ origin[z]?.getD [], subtype (env (PArith.BinPos.Pos.of_nat k)) (variableInfo X z).type = true

theorem isRoot_false {z : Nat} : isRoot origin z = false ↔ origin[z]?.getD [] = [] := by
  unfold isRoot; cases origin[z]?.getD [] <;> simp

theorem subtype_joinT_left (a b : typ) : subtype a (joinT a b) = true := by
  unfold joinT; split
  · assumption
  · split
    · exact subtype_refl _
    · split
      · rename_i h; exact (Bool.and_eq_true _ _ ▸ h).1
      · exact subtype_any64 _

theorem subtype_joinT_right (a b : typ) : subtype b (joinT a b) = true := by
  unfold joinT; split
  · exact subtype_refl _
  · split
    · assumption
    · split
      · rename_i h; exact (Bool.and_eq_true _ _ ▸ h).2
      · exact subtype_any64 _

/-- `joinT` is a least upper bound. -/
theorem joinT_le {a b c : typ} (ha : subtype a c = true) (hb : subtype b c = true) :
    subtype (joinT a b) c = true := by
  unfold joinT; split
  · exact hb
  · split
    · exact ha
    · split <;> cases a <;> cases b <;> cases c <;> simp_all [subtype]

theorem srcT_fit {vh : Nat → typ} {H : Holds} (hH : HFit env origin vh H)
    (hO : OriginTyped env origin X) (s : Nat) :
    ∀ k ∈ holdsOf origin H s, subtype (env (PArith.BinPos.Pos.of_nat k)) (srcT origin X vh s) = true := by
  intro k hk
  rw [KeyFinish.holdsOf_eq] at hk
  unfold srcT
  split at hk
  · rename_i hr
    have hr' : isRoot origin s = false := isRoot_false.2 hr
    rw [hr']; exact hH s hr' k hk
  · rename_i hr
    have hr' : isRoot origin s = true := by
      cases h : isRoot origin s
      · exact absurd (isRoot_false.1 h) hr
      · rfl
    rw [hr']; exact hO s k hk

theorem fit_setHolds {vh : Nat → typ} {H : Holds} (hH : HFit env origin vh H) (d : Nat)
    (keys : List Nat) (ty : typ)
    (hk : isRoot origin d = false → ∀ k ∈ keys, subtype (env (PArith.BinPos.Pos.of_nat k)) ty = true) :
    HFit env origin (setT vh d ty) (setHolds origin d keys H) := by
  intro z hz k hkz
  have hz' := isRoot_false.1 hz
  have hmem : k ∈ holdsOf origin (setHolds origin d keys H) z := by
    rw [KeyFinish.holdsOf_eq, ite_eq_left hz']; exact hkz
  rcases KeyFinish.mem_setHolds hmem with ⟨h1, -⟩ | ⟨-, ⟨hd, hk2, -⟩ | ⟨hd, rfl, hk2⟩ | ⟨hd, hzd, hk2⟩⟩
  · exact absurd hz' h1
  · have hzd : z ≠ d := fun e => hd (e ▸ hz')
    simp only [setT, hzd, ite_false]; exact hH z hz k hk2
  · simp only [setT, ite_true]; exact hk (isRoot_false.2 hd) k hk2
  · simp only [setT, hzd, ite_false]; exact hH z hz k hk2

theorem fit_setNil_fold :
    ∀ (D : List Nat) {vh : Nat → typ} {H : Holds}, HFit env origin vh H →
      HFit env origin (D.foldl (fun vh d => setT vh d (variableInfo X d).type) vh)
        (D.foldl (fun holds d => setHolds origin d [] holds) H)
  | [], _, _, h => h
  | d :: D, _, _, h => by
      simp only [List.foldl_cons]
      exact fit_setNil_fold D (fit_setHolds h d [] _ (fun _ k hk => by cases hk))

theorem fit_parmove_fold {vh0 : Nat → typ} {H0 : Holds} (h0 : HFit env origin vh0 H0)
    (hO : OriginTyped env origin X) :
    ∀ (ds ss : List Nat) {vh : Nat → typ} {H : Holds}, HFit env origin vh H →
      HFit env origin ((ds.zip (ss.map (srcT origin X vh0))).foldl (fun vh (d, ty) => setT vh d ty) vh)
        ((ds.zip (ss.map (holdsOf origin H0))).foldl
          (fun holds (d, keys) => setHolds origin d keys holds) H)
  | [], _, _, _, h => by simpa using h
  | _ :: _, [], _, _, h => by simpa using h
  | d :: ds, s :: ss, _, _, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      exact fit_parmove_fold h0 hO ds ss
        (fit_setHolds h d _ _ (fun _ => srcT_fit h0 hO s))

/-- **One instruction** keeps the holds typed by `vhStep`. -/
theorem fit_holdsStep {vh : Nat → typ} {H : Holds} (hH : HFit env origin vh H)
    (hO : OriginTyped env origin X) (x : XInstruction) :
    HFit env origin (vhStep origin X vh x) (holdsStep origin H x) := by
  cases x with
  | move s d => exact fit_setHolds hH d _ _ (fun _ => srcT_fit hH hO s)
  | reload s d => exact fit_setHolds hH d _ _ (fun _ => srcT_fit hH hO s)
  | spill tmp v =>
      simp only [vhStep, holdsStep]
      have h1 := fit_setHolds hH v [] (variableInfo X v).type (fun _ k hk => by cases hk)
      refine fit_setHolds h1 tmp _ _ (fun htr k hk => ?_)
      rcases List.mem_append.1 hk with hk | hk
      · rw [KeyFinish.holdsOf_eq, ite_eq_left (isRoot_false.1 htr)] at hk
        have := h1 tmp htr k hk
        split
        · exact subtype_trans this (subtype_joinT_left _ _)
        · exact this
      · have hk' := (List.mem_filter.1 hk).1
        rw [KeyFinish.holdsOf_eq] at hk'
        split at hk'
        · rename_i hvr
          rw [setHolds_nonroot' hvr] at hk'
          simp at hk'
        · rename_i hvr
          have hvr' : isRoot origin v = true := by
            cases h : isRoot origin v
            · exact absurd (isRoot_false.1 h) hvr
            · rfl
          rw [ite_eq_left hvr']
          exact subtype_trans (hO v k hk') (subtype_joinT_right _ _)
  | parmove ss ds a b => exact fit_parmove_fold hH hO ds ss hH
  | op _ _ d => exact fit_setHolds hH d [] _ (fun _ k hk => by cases hk)
  | load _ _ _ d => exact fit_setHolds hH d [] _ (fun _ k hk => by cases hk)
  | call _ _ _ rs => exact fit_setNil_fold rs hH
  | builtin _ _ res => exact fit_setNil_fold _ hH
  | _ => exact hH

end

/-! ## Blocks and the traversal -/

section
variable {env : RTLtyping.regenv} {origin : Array (List Nat)}

/-- A block ends with every non-root's holds value type within its own type. -/
def EndTyped (origin : Array (List Nat)) (X : XFunction) (b : XBlock) : Prop :=
  ∀ z, isRoot origin z = false →
    subtype (holdsTypes origin X b.instructions b.instructions.length z) (variableInfo X z).type = true

theorem fit_foldl {X : XFunction} (hO : OriginTyped env origin X) :
    ∀ (xs : List XInstruction) {vh : Nat → typ} {H : Holds}, HFit env origin vh H →
      HFit env origin (xs.foldl (vhStep origin X) vh) (xs.foldl (holdsStep origin) H)
  | [], _, _, h => h
  | x :: xs, _, _, h => by
      simp only [List.foldl_cons]
      exact fit_foldl hO xs (fit_holdsStep h hO x)

theorem fit_weaken {vh vh' : Nat → typ} {H : Holds} (h : HFit env origin vh H)
    (hw : ∀ z, isRoot origin z = false → subtype (vh z) (vh' z) = true) : HFit env origin vh' H :=
  fun z hz k hk => subtype_trans (h z hz k hk) (hw z hz)

theorem fit_holdsClose {vh : Nat → typ} {H : Holds} (t : Trace) (b : XBlock)
    (h : HFit env origin vh H) : HFit env origin vh (holdsClose t origin b H) := by
  intro z hz k hk
  unfold holdsClose at hk
  split at hk
  · exact h z hz k hk
  · rw [KeyFinish.getD_map_nil (by intro z; split <;> simp)] at hk
    split at hk
    · exact h z hz k (List.mem_filter.1 hk).1
    · exact h z hz k hk

/-- **A block** keeps the holds typed by own types, given `EndTyped`. -/
theorem fit_blockHolds (t : Trace) (hO : OriginTyped env origin t.function) (b : XBlock)
    (hE : EndTyped origin t.function b) {H : Holds}
    (h : HFit env origin (fun z => (variableInfo t.function z).type) H) :
    HFit env origin (fun z => (variableInfo t.function z).type)
      (blockHolds (holdsStep origin) (holdsClose t origin) b H) := by
  unfold blockHolds
  refine fit_holdsClose t b (fit_weaken (fit_foldl hO b.instructions h) ?_)
  intro z hz
  have := hE z hz
  unfold holdsTypes at this
  rwa [List.take_length] at this

theorem fit_empty (vh : Nat → typ) : HFit env origin vh {} := fun z _ k hk => by simp at hk

/-- **Start holds are typed**: every key the annotation reports for a variable at a block start
fits the variable's own type, given `EndTyped` of every block and `OriginTyped`. -/
theorem start_typed (t : Trace) (hO : OriginTyped env origin t.function)
    (hE : ∀ (i : Nat) b, t.function.blocks[i]? = some b → EndTyped origin t.function b) :
    ∀ (i : Nat) (z : Nat), ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) z,
      subtype (env (PArith.BinPos.Pos.of_nat k)) (variableInfo t.function z).type = true := by
  let own := fun z => (variableInfo t.function z).type
  let P : Array Holds → Array Holds → Prop := fun st _ => ∀ j : Nat, HFit env origin own (st[j]?.getD {})
  have hinv : P (holdsAtBlocks t origin).1 (holdsAtBlocks t origin).2 := by
    unfold holdsAtBlocks
    refine AnnotationEdges.holdsTraversal_inv _ _ _ P ?_ _ _ _ _ ?_
    · intro st fi index block hblock hs j
      obtain ⟨-, hget⟩ := AnnotationEdges.pushSingles_get t.function.blocks
        (blockHolds (holdsStep origin) (holdsClose t origin) block (st[index]?.getD {}))
        block.successors st
      rw [hget j]
      split
      · exact fit_blockHolds t hO block (hE index block hblock) (hs index)
      · exact hs j
    · intro j
      simp only [Array.getElem?_replicate]
      split <;> exact fit_empty _
  intro i z k hk
  rw [KeyFinish.holdsOf_eq] at hk
  split at hk
  · rename_i hr
    exact hinv i z (isRoot_false.2 hr) k hk
  · exact hO z k hk

end

/-! ## Origin keys have their root's type -/

open SpillLiveness TraceConflicts XTLFixed EntryPremises EntryBlockProof EntryLayoutProof in
/-- **`OriginTyped` holds**: a range root's origin key is an RTL register of the root's type. -/
theorem trace_originTyped {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (ho : rangeOrigins t = .ok origin)
    (henv : RTLtyping.type_function cfg f = .OK env) : OriginTyped env origin t.function := by
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial ht
  rw [henv] at htypes
  cases htypes
  have hwt := RTLtyping.type_function_correct cfg f _ henv
  obtain ⟨hwf0, hno0, hpred0, hready0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hinit
  obtain ⟨-, -, hvars1, -, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  have hfin := trace_final ht
  obtain ⟨R, P, I, entry, locations, code0, hsplit, hfind, hbsize, hentry0, hblocksI, hlast0, hRV,
    hloclen, hlocs, hdlen, hshape, htemps, hpre⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, -⟩ := hsplit
  subst hR
  subst hP
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  have hTI := BuiltinFacts.splitLiveRanges_types hsplitT
  have hPT := splitLiveRanges_paramsT hsplitT
  have hvarsT : t.initial.variables.size ≤ t.function.variables.size ∧
      ∀ v < t.initial.variables.size, t.function.variables[v]? = t.initial.variables[v]? := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, hvars1]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · have := insertSpills_ext hs
      rw [hvars1] at this
      exact ⟨this.1, this.2.1⟩
  intro z k hk
  cases hz : origin[z]? with
  | none => rw [hz] at hk; cases hk
  | some l =>
      rw [hz, Option.getD_some] at hk
      rcases EntryObligation.origin_sound ho z l hz with rfl | ⟨k', rfl, m, hm, i, hi, hroot⟩
      · cases hk
      · rw [List.mem_singleton] at hk
        subst hk
        obtain ⟨r, hr, hv⟩ := rangeOf_mapT hTI hPT hm _ _ hi
        obtain ⟨hlt, -⟩ := root_unfixed hown (rangeOf_owner hown hgood hm hi)
        have hlt' : rangeRoot t.ranges.parents i < t.initial.variables.size :=
          Nat.lt_of_lt_of_le hlt hRV
        have heq : t.function.variables[rangeRoot t.ranges.parents i]? =
            some { type := env r } := by
          rw [hvarsT.2 _ hlt', hpre.2 _ hlt, RangeTypes.root_eq hTI]; exact hv
        subst hroot
        unfold variableInfo
        rw [heq, Option.getD_some, ← hr, KeyTraceProof.of_nat_regKey]
        exact subtype_refl _

/-! ## Assembly -/

open KeyFinish

/-- **Allocator statement.** Every block of the final round ends with each non-root's holds
value type within its own type. -/
def EndTypedAll (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → EndTyped origin t.function b

/-- **Allocator statement.** A move into a slot-coloured variable carries a value of the
variable's own type. -/
def SlotFlow (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) : Prop :=
  AtBlock cfg context f fun t _ _ b ins =>
    ∀ p (hp : p < b.instructions.length), ∀ z, slotVar t z = true → keyDest b.instructions[p] ≠ some z →
      subtype (valueTypes env t.function (slotVar t) ins b.instructions p
          (flowSrc b.instructions[p] z)) (variableInfo t.function z).type = true

/-- **The `types` field** of the key traces, for every covered or call-like non-entry block,
from `Terminal`, `EndTypedAll` and `SlotFlow`. -/
theorem types_field {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hT : Terminal cfg context f) (hE : EndTypedAll cfg context f) (hF : SlotFlow cfg context f env) :
    AtBlock cfg context f fun t origin i b ins =>
      ∀ p ≤ b.instructions.length,
        TypeFit env t (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p) := by
  intro t origin ht ho i b hb hi ins hget hcl hsr
  have P : SlotTypePremises env t origin ins i b.instructions := {
    loc := fun _ _ z _ sl o ty hz => KeyTypesFacts.trace_slotType ht z sl o ty hz
    start := fun z _ k hk => start_typed t (trace_originTyped ht ho htype) (hE t origin ht ho) i z k hk
    live := KeyTypesFacts.slot_live ht hb (hT t origin ht ho i b hb hi ins hget hcl hsr)
    flow := hF t origin ht ho i b hb hi ins hget hcl hsr
    res := fun p hp d r hs hd _ => by
      rw [KeyTypesFacts.keyDest_not_slot ht hb (List.getElem_mem hp) hd] at hs; cases hs }
  exact keys_types_block cfg env t origin ins i b.instructions _ (keyTypePremises_of P)

/-! ## Every non-entry block: `KeysFit` -/

/-- **Allocator statement.** Nothing is live after a return or tail call, in every non-entry
block of the final round (`KeyFinish.Terminal` for every block). -/
def TerminalAll (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins →
    ∀ pre x post, b.instructions = pre ++ x :: post →
      ((∃ xs', x = .ret xs') ∨ ∃ sg tgt args, x = .tailcall sg tgt args) →
      ∀ z, z ∉ liveAt t i b.instructions (pre.length + 1)

/-- **Allocator statement.** `SlotFlow` for every non-entry block of the final round. -/
def SlotFlowAll (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → RTLtyping.type_function cfg f = .OK env →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins →
    ∀ p (hp : p < b.instructions.length), ∀ z, slotVar t z = true → keyDest b.instructions[p] ≠ some z →
      subtype (valueTypes env t.function (slotVar t) ins b.instructions p
          (flowSrc b.instructions[p] z)) (variableInfo t.function z).type = true

/-- **`KeysFit`**: the key trace type-fits in every non-entry block of the final round, from
`TerminalAll`, `EndTypedAll` and `SlotFlowAll`. -/
theorem keysFit (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) (hT : TerminalAll cfg context f) (hE : EndTypedAll cfg context f)
    (hF : SlotFlowAll cfg context f env) : KeysFit cfg context f env := by
  intro t origin ht ho htype i b hb hi ins hget
  have P : SlotTypePremises env t origin ins i b.instructions := {
    loc := fun _ _ z _ sl o ty hz => KeyTypesFacts.trace_slotType ht z sl o ty hz
    start := fun z _ k hk => start_typed t (trace_originTyped ht ho htype) (hE t origin ht ho) i z k hk
    live := KeyTypesFacts.slot_live ht hb (hT t ht i b hb hi ins hget)
    flow := hF t ht htype i b hb hi ins hget
    res := fun p hp d r hs hd _ => by
      rw [KeyTypesFacts.keyDest_not_slot ht hb (List.getElem_mem hp) hd] at hs; cases hs }
  exact keys_types_block cfg env t origin ins i b.instructions _ (keyTypePremises_of P)

end CompCert4Lean.Allocator.Complete.KeyTypesStart
