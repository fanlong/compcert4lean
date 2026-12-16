import CompCert4Lean.Allocator.Complete.KeyTypesProof
import CompCert4Lean.Allocator.Complete.ShapeProof
import CompCert4Lean.Allocator.Complete.ColourTypes
import CompCert4Lean.Allocator.Complete.FixedTypes
import CompCert4Lean.Allocator.Complete.KeyFinish

set_option autoImplicit false

/-!
# Allocator facts for `KeyTypesProof.SlotTypePremises`

* `keyDest_not_slot`: the variable an instruction gives the block's RTL result to is coloured
  with a register (emission needs a register for an operation, load or builtin result; a call
  result is a fixed machine register). So `SlotTypePremises.res` holds vacuously.
* `trace_slotType`: a slot-coloured variable's own type fits its slot, which gives
  `SlotTypePremises.loc`. A stack colour is the variable's own fixed slot (stack-fixed variables
  are never coalesced, `findColoring_slotFixed`), whose type is the variable's
  (`trace_fixedType`, from `FixedTypes.buildXTL_fixTy`); otherwise it is the class slot type, i.e. its own type or `Tany64`.
-/

namespace CompCert4Lean.Allocator.Complete.KeyTypesFacts

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof KeyTypesProof
open CompCert4Lean.Config (CompilerConfig)

theorem emitsAll_mem {c : Coloring} :
    ∀ {xs : List XInstruction} {slot : Nat} {code : List LTL.instruction} {slot' : Nat},
      EntryPremises.EmitsAll c xs slot code slot' → ∀ x ∈ xs,
        ∃ n r, emitInstruction c x n = .ok r
  | _, _, _, _, .nil _, x, hx => by cases hx
  | _, _, _, _, .cons ins rest slot middle slot' first others h1 h2, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, h1⟩
      · exact emitsAll_mem h2 x hx

theorem allocatedRegister_reg {c : Coloring} {d : Nat} {m : mreg}
    (h : allocatedRegister c d = .ok m) : c.locations[d]? = some (.R m) := by
  unfold allocatedRegister allocatedLocation at h
  cases hl : c.locations[d]? with
  | none => simp [hl, bind, Except.bind] at h
  | some l =>
      cases l with
      | R m' =>
          simp [hl, bind, Except.bind, pure, Except.pure] at h
          rw [h]
      | S => simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem slotVar_of_reg {t : Trace} {d : Nat} {m : mreg} (h : t.coloring.locations[d]? = some (.R m)) :
    slotVar t d = false := by
  simp [slotVar, h]

theorem emit_dest_reg {c : Coloring} {x : XInstruction} {n : Nat} {r} {d : Nat}
    (h : emitInstruction c x n = .ok r) (hd : keyDest x = some d)
    (hcall : ∀ sg tg as rs, x = .call sg tg as rs → False) :
    ∃ m, c.locations[d]? = some (.R m) := by
  cases x with
  | op op as d' =>
      simp only [keyDest, Option.some.injEq] at hd; subst hd
      simp only [emitInstruction, bind, Except.bind] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i m hm
      exact ⟨m, allocatedRegister_reg hm⟩
  | load ch a as d' =>
      simp only [keyDest, Option.some.injEq] at hd; subst hd
      simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i m hm
      exact ⟨m, allocatedRegister_reg hm⟩
  | builtin ef as res =>
      cases res with
      | BR v =>
          simp only [keyDest, Option.some.injEq] at hd; subst hd
          simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          split at h
          · cases h
          rename_i br hbr
          simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at hbr
          split at hbr
          · cases hbr
          rename_i m hm
          exact ⟨m, allocatedRegister_reg hm⟩
      | _ => simp [keyDest] at hd
  | call sg tg as rs => exact (hcall sg tg as rs rfl).elim
  | _ => simp [keyDest] at hd

/-- **`res` holds vacuously**: result destinations are register-coloured. -/
theorem keyDest_not_slot {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) {x : XInstruction} (hx : x ∈ b.instructions) {d : Nat}
    (hd : keyDest x = some d) : slotVar t d = false := by
  obtain ⟨-, -, -, a, a', hem⟩ := TraceConflicts.trace_final ht
  obtain ⟨slot, codeB, slot', -, hall, -⟩ :=
    ShapeProof.emitLTL_block hem (ShapeProof.trace_sources_unique ht) hb
  by_cases hc : ∃ sg tg as rs, x = .call sg tg as rs
  · obtain ⟨sg, tg, as, rs, rfl⟩ := hc
    have hfix := CallSitesProof.callSites cfg context f t ht b
      (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb)) _ hx
    obtain ⟨⟨m, -, rfl⟩, -⟩ := hfix
    simp only [keyDest, Option.some.injEq] at hd; subst hd
    exact slotVar_of_reg (ShapeProof.machine_loc ht m)
  · obtain ⟨n, r, he⟩ := emitsAll_mem hall x hx
    obtain ⟨m, hm⟩ := emit_dest_reg he hd fun sg tg as rs e => hc ⟨sg, tg, as, rs, e⟩
    exact slotVar_of_reg hm

/-! ## Slot colours: a variable's own stack-fixed location, or its class slot type -/

section SlotColour
open ColoringInvariants ColoringProper ColourTypes Colorability Provenance

/-- `CInvT` with the fixed case pinned to the coloured index itself. -/
def CInvF (X : XFunction) (types : Array (Option typ)) (colors : Array (Option loc)) : Prop :=
  colors.size = X.variables.size ∧
    ∀ i sl o ty, colors[i]? = some (some (.S sl o ty)) →
      (variableInfo X i).fixed = some (.S sl o ty) ∨ ty = classSlotType types X i

theorem assignColors_slotFixed (ctx : AllocationContext) (X : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx X s = .ok c) :
    ∀ x sl o ty, c.locations[x]? = some (.S sl o ty) →
      (variableInfo X (rangeRoot s.parents x)).fixed = some (.S sl o ty) ∨
        ((rangeRoot s.parents x < X.variables.size) ∧
          ty = classSlotType (classTypes X s.parents) X (rangeRoot s.parents x)) := by
  generalize hT : classTypes X s.parents = T
  have hset : ∀ colors x L, CInvF X T colors →
      (∀ sl o ty, L = .S sl o ty → ty = classSlotType T X x) →
      CInvF X T (colors.setIfInBounds x (some L)) := by
    intro colors x L hI hL
    refine ⟨by rw [Array.size_setIfInBounds]; exact hI.1, ?_⟩
    intro i sl o ty hi
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · rename_i he _
        cases hi; subst he; exact .inr (hL _ _ _ rfl)
      · cases hi
    · exact hI.2 i sl o ty hi
  have hinit : CInvF X T (X.variables.map Variable.fixed) := by
    refine ⟨by simp, ?_⟩
    intro i sl o ty hi
    rw [Array.getElem?_map] at hi
    left
    unfold variableInfo
    cases hv : X.variables[i]? with
    | none => rw [hv] at hi; cases hi
    | some var => rw [hv] at hi; simp at hi; simpa using hi
  unfold assignColors at h
  rw [hT] at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : CInvF X T s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => CInvF X T st.1) _ ?_ s.stack ?_ _ s1 hinit h1
    · intro x st st' hstep
      revert hstep
      dsimp only
      repeat' split
      all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · intro x hx st st' hst hstep
      obtain ⟨colors, starts⟩ := st
      revert hstep
      dsimp only
      repeat' split
      all_goals
        simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      all_goals
        intro hs'
        subst hs'
      all_goals first
        | exact hset colors x _ hst (fun sl o ty he => by cases he)
        | (refine hset colors x _ hst ?_
           intro sl o ty he
           generalize hre : List.findSome? _ _ = reused at he
           cases reused with
           | none =>
               obtain ⟨d, hd⟩ := NoFP0.lowestSlot_S
                 (List.filterMap (fun neighbor => colors[rangeRoot s.parents neighbor]?.join)
                   (Std.TreeSet.toList (s.graph.adjacency[x]?.getD ∅)))
                 (classSlotType T X x)
               simp only [Option.getD_none] at he
               rw [hd] at he; cases he; rfl
           | some l =>
               obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hre
               simp only [Option.getD_some] at he
               subst he
               split at ha
               · split at ha
                 · cases ha; rfl
                 · cases ha
               · cases ha)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun j l => ∀ sl o ty, l = .S sl o ty →
      (variableInfo X (rangeRoot s.parents j)).fixed = some (.S sl o ty) ∨
        ((rangeRoot s.parents j < X.variables.size) ∧
          ty = classSlotType T X (rangeRoot s.parents j))) _ ?_ _ 0 #[] locs rfl
    (by simp) h3
  · intro x sl o ty hx
    exact hfin.2 x _ hx sl o ty rfl
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
    all_goals first
      | (refine ⟨_, rfl, ?_⟩
         intro sl o ty he
         subst he
         have hc := Option.join_eq_some_iff.1 ‹_›
         rcases hinv.2 _ sl o ty hc with h | h
         · exact .inl h
         · refine .inr ⟨?_, h⟩
           have := (Array.getElem?_eq_some_iff.mp hc).1
           rw [hinv.1] at this; exact this)
      | exact ⟨_, rfl, fun sl o ty he => by cases he⟩

/-- **Slot colours.** A variable coloured `.S sl o ty` is itself fixed there, or `ty` is its own
type or `Tany64`: stack-fixed variables are never coalesced, so a class whose root is stack-fixed
is that variable alone. -/
theorem findColoring_slotFixed (cfg : CompilerConfig) (ctx : AllocationContext) (X : XFunction)
    (L : Liveness) (col : Coloring) (h : findColoring cfg ctx X L = .ok col) :
    ∀ x sl o ty, col.locations[x]? = some (.S sl o ty) →
      (variableInfo X x).fixed = some (.S sl o ty) ∨
        ty = (variableInfo X x).type ∨ ty = .Tany64 := by
  intro x sl o ty hx
  have hsz : col.locations.size = X.variables.size := Provenance.findColoring_size cfg ctx X L col h
  unfold findColoring at h
  dsimp only at h
  have hw := colorWorklists_inv ctx X (buildInterference cfg X L)
    (buildInterference_costs_size cfg X L) _ (initialColoring_work ctx X (buildInterference cfg X L))
    (initialColoring_inv ctx X _ (buildInterference_prefs cfg X L))
  have hfree := colorWorklists_free ctx X _
    (initialColoring_work ctx X (buildInterference cfg X L))
    (initialColoring_free ctx X (buildInterference cfg X L))
  rcases assignColors_slotFixed ctx X _ col h x sl o ty hx with h1 | ⟨hr, h2⟩
  · left
    generalize hS : colorWorklists ctx X _ _ = S at hw hfree h1
    have hrn : registerNode X (rangeRoot S.parents x) = false := by
      unfold registerNode; rw [h1]
    have hx2 : registerNode X x = false := by
      cases hreg : registerNode X x
      · rfl
      · have := rangeRoot_closed (fun z => registerNode X z = true) S.parents hw.reg x hreg
        rw [hrn] at this; cases this
    obtain ⟨_, _, _, hxf⟩ := registerNode_false hx2
    have hself : rangeRoot S.parents x = x :=
      hw.forest.rangeRoot_eq (hfree.root x (by simp [precolored, hxf])) (k := 0) rfl
    rw [hself] at h1; exact h1
  · have hxlt : x < X.variables.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hx).1
    obtain ⟨-, hspec⟩ := classTypes_spec X (colorWorklists ctx X (initialColoring ctx X
      (buildInterference cfg X L)) (initialColoring_work ctx X (buildInterference cfg X L))).parents
    obtain ⟨t0, ht0, hh⟩ := hspec x hxlt hr
    unfold classSlotType at h2
    rw [ht0] at h2
    simp only [Option.join_some, Option.getD_some] at h2
    subst h2
    exact .inr hh

end SlotColour

/-! ## Stack-fixed variables have their slot's type -/

section FixedTypes
open XTLFixed

/-- **Stack-fixed types.** In a successful trace, a variable fixed to `.S sl o ty` has type `ty`. -/
theorem trace_fixedType {cfg : CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace}
    (h : allocateTrace cfg context source = .ok t) :
    ∀ z sl o ty, (variableInfo t.function z).fixed = some (.S sl o ty) →
      (variableInfo t.function z).type = ty := by
  obtain ⟨types, -, hinit, -⟩ := SpillLiveness.trace_initial h
  have h0 := FixedTypes.buildXTL_fixTy hinit
  have hft : AsmgenSpill.FixTy t.function.variables := by
    rcases (TraceConflicts.trace_final h).1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg]; unfold AsmgenSpill.FixTy; rw [eliminateDeadCode_vars]; exact h0
    · have := insertSpills_ext hs
      rw [eliminateDeadCode_vars] at this
      exact h0.ext this
  intro z sl o ty hz
  unfold variableInfo at hz ⊢
  cases hv : t.function.variables[z]? with
  | none => rw [hv] at hz; cases hz
  | some x => rw [hv] at hz; simp only [Option.getD_some] at hz ⊢; exact hft z x hv sl o ty hz

end FixedTypes

/-- **`loc` holds**: a slot-coloured variable's own type fits its slot. -/
theorem trace_slotType {cfg : CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∀ z sl o ty, t.coloring.locations[z]? = some (.S sl o ty) →
      subtype (variableInfo t.function z).type ty = true := by
  intro z sl o ty hz
  obtain ⟨-, -, hcol, -⟩ := TraceConflicts.trace_final h
  rcases findColoring_slotFixed cfg context _ _ _ hcol z sl o ty hz with hf | he | he
  · rw [trace_fixedType h z sl o ty hf]; exact subtype_refl _
  · rw [← he]; exact subtype_refl _
  · rw [he]; exact subtype_any64 _

/-! ## The `live` field -/

theorem builtinResult_reg {c : Coloring} :
    ∀ {res : builtin_res Nat} {br}, allocatedBuiltinResult c res = .ok br →
      ∀ z ∈ params_of_builtin_res res, ∃ m, c.locations[z]? = some (.R m)
  | .BR v, br, h, z, hz => by
      simp only [params_of_builtin_res, List.mem_singleton] at hz; subst hz
      simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      rename_i m hm
      exact ⟨m, allocatedRegister_reg hm⟩
  | .BR_none, _, _, z, hz => by simp [params_of_builtin_res] at hz
  | .BR_splitlong hi lo, br, h, z, hz => by
      simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      rename_i bh hh
      split at h
      · cases h
      rename_i bl hl
      simp only [params_of_builtin_res, List.mem_append] at hz
      rcases hz with hz | hz
      · exact builtinResult_reg hh z hz
      · exact builtinResult_reg hl z hz

theorem emit_builtin_reg {c : Coloring} {ef as} {res : builtin_res Nat} {n : Nat} {r}
    (h : emitInstruction c (.builtin ef as res) n = .ok r) :
    ∀ z ∈ params_of_builtin_res res, ∃ m, c.locations[z]? = some (.R m) := by
  simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i br hbr
  exact builtinResult_reg hbr

/-- **`live` holds**: a variable live after an instruction, other than the RTL result's, takes its
keys from a variable live before it, or is a register defined without keys. -/
theorem slot_live {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b)
    (hterm : ∀ pre x post, b.instructions = pre ++ x :: post →
      ((∃ a, x = .ret a) ∨ ∃ sg tg a, x = .tailcall sg tg a) →
      ∀ z, z ∉ liveAt t i b.instructions (pre.length + 1)) :
    ∀ p (hp : p < b.instructions.length), ∀ z ∈ liveAt t i b.instructions (p + 1),
      keyDest b.instructions[p] ≠ some z →
      flowSrc b.instructions[p] z ∈ liveAt t i b.instructions p ∨
        (slotVar t z = false ∧ otherDef b.instructions[p] z = true) := by
  intro p hp z hz hd
  have hx : b.instructions[p] ∈ b.instructions := List.getElem_mem hp
  have hbm : b ∈ t.function.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  have hpw : LivenessSound.ParmoveWF b.instructions[p] :=
    SpillLiveness.parmoveWF_of_wf (((TraceConflicts.trace_wf ht).2 b hbm).2 _ hx)
  obtain ⟨hsplit, hlen⟩ := KeyFinish.split_at (xs := b.instructions) p hp
  rw [KeyFinish.liveAt_succ (t := t) (i := i) p hp]
  have hnt : (∀ a, b.instructions[p] ≠ .ret a) ∧ (∀ sg tg a, b.instructions[p] ≠ .tailcall sg tg a) := by
    refine ⟨fun a he => ?_, fun sg tg a he => ?_⟩
    · exact hterm _ _ _ hsplit (.inl ⟨a, he⟩) z (by rw [hlen]; exact hz)
    · exact hterm _ _ _ hsplit (.inr ⟨sg, tg, a, he⟩) z (by rw [hlen]; exact hz)
  have hkeep : z ∉ xtlDefs b.instructions[p] →
      z ∈ liveBefore t.function b.instructions[p] (liveAt t i b.instructions (p + 1)) :=
    fun hnd => KeyFinish.live_keep _ _ _ z hz hnd hnt.1 hnt.2
  obtain ⟨-, -, -, a, a', hem⟩ := TraceConflicts.trace_final ht
  obtain ⟨slot, codeB, slot', -, hall, -⟩ :=
    ShapeProof.emitLTL_block hem (ShapeProof.trace_sources_unique ht) hb
  generalize hxe : b.instructions[p] = x at hd hpw hnt hkeep ⊢
  have hxm : x ∈ b.instructions := hxe ▸ hx
  cases x with
  | move s d | reload s d | spill s d =>
      left
      by_cases hzd : z = d
      · subst hzd
        simp only [flowSrc, ite_true]
        exact KeyFinish.live_src _ s z _ hz _ (by simp)
      · simp only [flowSrc, hzd, ite_false]
        exact hkeep (by simp [xtlDefs, hzd])
  | parmove ss ds a b' =>
      left
      rw [KeyFinish.flowSrc_parmove]
      cases hps : KeyFinish.parSrc ss ds z with
      | some s => exact KeyFinish.live_parmove_src _ _ _ _ _ _ _ (KeyFinish.parSrc_mem hps)
      | none => exact KeyFinish.live_parmove_keep _ _ _ _ _ _ _ hz (KeyFinish.parSrc_none hpw hps)
  | op op as d =>
      left; exact hkeep (by simp only [xtlDefs, List.mem_singleton]; exact fun e => hd (by simp [keyDest, e]))
  | load ch ad as d =>
      left; exact hkeep (by simp only [xtlDefs, List.mem_singleton]; exact fun e => hd (by simp [keyDest, e]))
  | call sg tg as rs =>
      left
      have hfix := CallSitesProof.callSites cfg context f t ht b hbm _ hxm
      obtain ⟨⟨m, -, hrs⟩, -⟩ := hfix
      subst hrs
      exact hkeep (by simp only [xtlDefs, List.mem_singleton]; exact fun e => hd (by simp [keyDest, e]))
  | builtin ef as res =>
      by_cases hzr : z ∈ params_of_builtin_res res
      · right
        obtain ⟨n, r, he⟩ := emitsAll_mem hall _ hxm
        obtain ⟨m, hm⟩ := emit_builtin_reg he z hzr
        exact ⟨slotVar_of_reg hm, by simp [otherDef, moveLike, xtlDefs, hzr]⟩
      · left; exact hkeep (by simpa [xtlDefs] using hzr)
  | _ => left; exact hkeep (by simp [xtlDefs])

end CompCert4Lean.Allocator.Complete.KeyTypesFacts
