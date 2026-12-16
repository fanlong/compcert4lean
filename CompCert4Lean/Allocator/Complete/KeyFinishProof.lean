import CompCert4Lean.Allocator.Complete.KeyFinishPremises
import CompCert4Lean.Allocator.Complete.ShapeWebsProof
import CompCert4Lean.Allocator.Complete.OperandChainsProof

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# Proofs of `KeyFinish.RootDefs` and `KeyFinish.DefChains`

* `RootDefs`: every definition in a block is of a variable without an owner (created while
  building the block, fixed, or fresh in a spill round), or of the root `makeBlock` writes for the
  RTL result (`makeBlock_defs'`, `elim_defs`, `spill_defs`).
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinishProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof
  EntryLiveRoots
open CompCert4Lean.Allocator.Complete.SlotSeparation (instrDefs)

/-! ## Definitions `makeBlock` emits -/

section MakeBlock

/-- The registers whose roots `makeBlock` writes. -/
def resRegs : RTL.instruction → List reg
  | .Ibuiltin _ _ res _ => params_of_builtin_res res
  | ins => (RTL.instr_defs ins).toList

theorem constrainRegisters_get : ∀ (vs : List Nat) (cs : List (Option X86.Machregs.mreg)) (i y : Nat),
    (constrainRegisters vs cs)[i]? = some y → vs[i]? = some y ∨ ∃ m, y = machineIndex m
  | [], _, i, y, h => by simp [constrainRegisters] at h
  | _ :: _, [], i, y, h => .inl (by simpa [constrainRegisters] using h)
  | x :: vs, c :: cs, i, y, h => by
      cases i with
      | zero =>
          simp only [constrainRegisters, List.getElem?_cons_zero, Option.some.injEq] at h
          cases c with
          | none => exact .inl (by simpa using h)
          | some m => exact .inr ⟨m, by simpa using h.symm⟩
      | succ i =>
          simp only [constrainRegisters, List.getElem?_cons_succ] at h
          rcases constrainRegisters_get vs cs i y h with h | h
          · exact .inl (by simpa using h)
          · exact .inr h

/-- A move of `moveList a b` writes position `i` of `b`, whose source is position `i` of `a`. -/
theorem moveList_get {a b : List Nat} {r : List XInstruction} (h : moveList a b = .ok r) :
    ∀ c ∈ r, ∃ (i x y : Nat), a[i]? = some x ∧ b[i]? = some y ∧ x ≠ y ∧ c = .move x y := by
  obtain ⟨-, m, -⟩ := moveList_mem h
  intro c hc
  obtain ⟨x, y, hxy, hne, rfl⟩ := m c hc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxy
  obtain ⟨ha, hb⟩ := List.getElem?_zip_eq_some.mp hi
  exact ⟨i, x, y, ha, hb, hne, rfl⟩

theorem moveList_defs {a b : List Nat} {r : List XInstruction} (h : moveList a b = .ok r) :
    ∀ c ∈ r, ∀ z ∈ instrDefs c, z ∈ b := by
  intro c hc z hz
  obtain ⟨i, x, y, -, hb, -, rfl⟩ := moveList_get h c hc
  simp only [instrDefs, List.mem_singleton] at hz
  subst hz
  exact List.mem_of_getElem? hb

theorem parallel_defs {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) : ∀ c ∈ code, ∀ z ∈ instrDefs c, z ∈ b := by
  obtain ⟨-, -, hshape⟩ := run_parallel a b h
  intro c hc z hz
  rcases hshape with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · cases hc
  · split at hc
    · cases hc
    · simp only [List.mem_singleton] at hc; subst hc
      simpa [instrDefs] using hz
  · simp only [List.mem_singleton] at hc; subst hc
    simpa [instrDefs] using hz

theorem makeBlock_defs' {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    ∀ c ∈ code, ∀ z ∈ instrDefs c, Gs s s' z ∨ ∃ r ∈ resRegs ins, z = defV R info r := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  cases ins
  all_goals try dsimp only at h
  case Inop =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro c hc z hz; simp at hc; subst hc; simp [instrDefs] at hz
  case Iload chunk addr args dst succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro c hc z hz
    simp at hc
    rcases hc with rfl | rfl
    · simp only [instrDefs, List.mem_singleton] at hz
      exact .inr ⟨dst, by simp [resRegs, RTL.instr_defs], hz⟩
    · simp [instrDefs] at hz
  case Istore =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro c hc z hz; simp at hc; rcases hc with rfl | rfl <;> simp [instrDefs] at hz
  case Icond =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro c hc z hz; simp at hc; subst hc; simp [instrDefs] at hz
  case Ijumptable =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro c hc z hz; simp at hc; subst hc; simp [instrDefs] at hz
  case Ireturn res =>
    cases res with
    | none =>
        obtain ⟨rfl, rfl⟩ := run_pure h
        intro c hc z hz; simp at hc; subst hc; simp [instrDefs] at hz
    | some arg =>
        dsimp only at h
        obtain ⟨m, hm⟩ := resultLocation_eq sg
        rw [hm, pure_bind] at h
        obtain ⟨c1, s1, h1, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        have d1 := parallel_defs h1
        intro c hc z hz
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · have := d1 c hc z hz
          simp at this; subst this
          exact .inl (Gs.machine hs hP m)
        · simp [instrDefs] at hz
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq csg
    rw [hm, pure_bind] at h
    obtain ⟨c2, s2, h2, h⟩ := run_bind h
    obtain ⟨c3, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨-, p2, -⟩ := run_parallel _ _ h2
    obtain ⟨-, p3, -⟩ := run_parallel _ _ h3
    have d2 := parallel_defs h2
    have d3 := parallel_defs h3
    intro c hc z hz
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hc | rfl) | hc) | rfl
    · obtain ⟨l, hl⟩ := hf1 z (d2 c hc z hz)
      exact .inl (.inr ⟨l, (p2.trans p3).fixedAt hl⟩)
    · simp only [instrDefs, List.mem_singleton] at hz; subst hz
      exact .inl (Gs.machine hs hP m)
    · have := d3 c hc z hz
      simp only [List.mem_singleton] at this
      exact .inr ⟨dst, by simp [resRegs, RTL.instr_defs], this⟩
    · simp [instrDefs] at hz
  case Itailcall csg callee args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c2, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨-, p2, -⟩ := run_parallel _ _ h2
    have d2 := parallel_defs h2
    intro c hc z hz
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨l, hl⟩ := hf1 z (d2 c hc z hz)
      exact .inl (.inr ⟨l, p2.fixedAt hl⟩)
    · simp [instrDefs] at hz
  case Iop op args dst succ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      have d1 := moveList_defs hm1
      intro c hc z hz
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · have := d1 c hc z hz
        simp only [List.mem_singleton] at this
        exact .inr ⟨dst, by simp [resRegs, RTL.instr_defs], this⟩
      · simp [instrDefs] at hz
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have hcr : ∀ (i : Nat) (y : Nat),
          (constrainRegisters (args.map (useV R info)) (operationConstraints op).1)[i]? = some y →
          (args.map (useV R info))[i]? = some y ∨ Gs s s' y := by
        intro i y hy
        rcases constrainRegisters_get _ _ i y hy with h | ⟨m, rfl⟩
        · exact .inl h
        · exact .inr (Gs.machine hs hP m)
      have hfin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          (∀ (i : Nat) (y : Nat), aa[i]? = some y →
            (args.map (useV R info))[i]? = some y ∨ Gs s s' y) →
          (ar = defV R info dst ∨ Gs s s' ar) →
          ∀ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], ∀ z ∈ instrDefs c,
            Gs s s' z ∨ ∃ r ∈ resRegs (RTL.Iop op args dst succ), z = defV R info r := by
        intro aa ar c1 c2 hm1 hm2 haa har c hc z hz
        have hdst : dst ∈ resRegs (RTL.Iop op args dst succ) := by simp [resRegs, RTL.instr_defs]
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with ((hc | rfl) | hc) | rfl
        · obtain ⟨i, x, y, hx, hy, hne, rfl⟩ := moveList_get hm1 c hc
          simp only [instrDefs, List.mem_singleton] at hz; subst hz
          rcases haa i _ hy with h' | h'
          · rw [hx] at h'; cases h'; exact absurd rfl hne
          · exact .inl h'
        · simp only [instrDefs, List.mem_singleton] at hz; subst hz
          rcases har with rfl | h'
          · exact .inr ⟨dst, hdst, rfl⟩
          · exact .inl h'
        · have := moveList_defs hm2 c hc z hz
          simp only [List.mem_singleton] at this
          exact .inr ⟨dst, hdst, this⟩
        · simp [instrDefs] at hz
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨ht, -⟩ := run_fresh_eq _ h1
        have hts : Gs s s' t := .inl (by omega)
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine hfin _ _ c1 c2 hm1 hm2 (fun i y hy => ?_) (.inr hts)
        cases i with
        | zero => simp at hy; subst hy; exact .inr hts
        | succ i =>
            simp only [List.getElem?_cons_succ] at hy
            rcases hcr (i + 1) y (by rw [List.getElem?_tail] at hy; exact hy) with h' | h'
            · exact .inl h'
            · exact .inr h'
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine hfin _ _ c1 c2 hm1 hm2 hcr ?_
        cases (operationConstraints op).2 with
        | none => exact .inl rfl
        | some m => exact .inr (Gs.machine hs hP m)
    all_goals (rename_i heq; cases heq)
  case Ibuiltin ef ra rr succ =>
    obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    have hAm := (BuiltinFacts.argsMatch_map (useV R info) ra).params
    have hCA := (BuiltinFacts.constrainBuiltinArgs_pin (ra.map (map_builtin_arg (useV R info)))
      (builtinConstraints ef).1).1.params
    have hRm := (BuiltinFacts.resMatch_map (defV R info) rr).params
    have hCR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (defV R info) rr)
      (builtinConstraints ef).2).1.params
    have hroot : ∀ y ∈ params_of_builtin_res (map_builtin_res (defV R info) rr),
        ∃ r ∈ resRegs (RTL.Ibuiltin ef ra rr succ), y = defV R info r := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := hRm.mem y hy
      exact ⟨r, hr, rfl⟩
    intro c hc z hz
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hc | rfl) | hc) | rfl
    · obtain ⟨i, x, y, hx, hy, hne, rfl⟩ := moveList_get hm1 c hc
      simp only [instrDefs, List.mem_singleton] at hz; subst hz
      obtain ⟨x', hx', hp⟩ := hCA.get i _ hy
      have e : x' = x := Option.some.inj (hx'.symm.trans hx)
      subst e
      rcases hp with he | ⟨m, -, rfl⟩
      · exact absurd he.symm hne
      · exact .inl (Gs.machine hs hP m)
    · obtain ⟨y, hy, hp⟩ := hCR.mem z hz
      rcases hp with rfl | ⟨m, -, rfl⟩
      · exact .inr (hroot _ hy)
      · exact .inl (Gs.machine hs hP m)
    · exact .inr (hroot _ (moveList_defs hm2 c hc z hz))
    · simp [instrDefs] at hz

end MakeBlock

/-! ## Dead-code elimination keeps a subset of the definitions -/

section DCE

theorem eliminateInstruction_defs (f : XFunction) (x : XInstruction) (A : IndexSet) :
    ∀ y ∈ eliminateInstruction f x A, ∀ z ∈ instrDefs y, z ∈ instrDefs x := by
  intro y hy z hz
  cases x
  case move a d =>
    simp only [eliminateInstruction] at hy
    split at hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hz
    · cases hy
  case op o args d =>
    simp only [eliminateInstruction] at hy
    split at hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hz
    · cases hy
  case load c a args d =>
    simp only [eliminateInstruction] at hy
    split at hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hz
    · cases hy
  case parmove ss ds it ft =>
    simp only [eliminateInstruction] at hy
    have hsub : ∀ p ∈ (ss.zip ds).filter (fun (p : Nat × Nat) =>
        A.contains p.2 || fixedStack f p.1), p.2 ∈ ds :=
      fun p hp => (List.of_mem_zip (List.mem_filter.1 hp).1).2
    split at hy
    · cases hy
    · rename_i a b heq
      simp only [List.mem_singleton] at hy; subst hy
      simp only [instrDefs, List.mem_singleton] at hz; subst hz
      exact hsub (a, z) (by rw [heq]; simp)
    · simp only [List.mem_singleton] at hy; subst hy
      simp only [instrDefs, List.mem_map] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact hsub p hp
  case builtin ef args res =>
    cases ef <;> simp only [eliminateInstruction, List.mem_singleton] at hy <;> subst hy <;>
      simpa [instrDefs] using hz
  all_goals (simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; exact hz)

theorem eliminateBlock_defs (f : XFunction) (A : IndexSet) :
    ∀ (is : List XInstruction), ∀ y ∈ eliminateBlock f is A, ∀ z ∈ instrDefs y,
      ∃ x ∈ is, z ∈ instrDefs x
  | [] => by simp [eliminateBlock]
  | i :: is => by
      have hcode : eliminateBlock f (i :: is) A =
          eliminateInstruction f i (is.foldr (liveBefore f) A) ++ eliminateBlock f is A := by
        simp only [eliminateBlock, List.foldr_cons, eliminateBlock_fst]
      rw [hcode]
      intro y hy z hz
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨i, List.mem_cons_self .., eliminateInstruction_defs f i _ y hy z hz⟩
      · obtain ⟨x, hx, hzx⟩ := eliminateBlock_defs f A is y hy z hz
        exact ⟨x, List.mem_cons_of_mem _ hx, hzx⟩

end DCE

/-! ## Spill rounds define the original definitions or fresh variables -/

section Spill

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_emit run_kill run_remember run_modify run_reload run_spillTemporary
  run_forM_emit run_forM_kill run_map forM_run_cons)

variable (N : Nat) (D : Nat → Prop)

/-- The rewritten code so far defines `D`-variables or fresh ones (from `N` on). -/
def DOk (s : SpillState) : Prop :=
  N ≤ s.variables.size ∧ ∀ y ∈ s.code.toList, ∀ z ∈ instrDefs y, D z ∨ N ≤ z

variable {N D}

theorem DOk.push {s : SpillState} {y : XInstruction} (h : DOk N D s)
    (hy : ∀ z ∈ instrDefs y, D z ∨ N ≤ z) : DOk N D { s with code := s.code.push y } := by
  refine ⟨h.1, fun y' hy' z hz => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy'
  rcases hy' with hy' | rfl
  · exact h.2 y' hy' z hz
  · exact hy z hz

theorem DOk.mono {s s' : SpillState} (h : DOk N D s) (hc : s'.code = s.code)
    (hv : s.variables.size ≤ s'.variables.size) : DOk N D s' :=
  ⟨Nat.le_trans h.1 hv, fun y hy => h.2 y (by rw [← hc]; exact hy)⟩

theorem reload_dok {sp : IndexSet} {v u : Nat} {s s' : SpillState} (hI : DOk N D s)
    (h : (reloadValue sp v).run s = .ok (u, s')) : DOk N D s' := by
  rcases run_reload h with ⟨-, rfl⟩ | ⟨e, -, -, -, hc, -, hv⟩ | ⟨info, rfl, hv, hc, -⟩
  · exact hI
  · exact hI.mono hc (by simp [hv])
  · have := (hI.push (y := .reload v s.variables.size) fun z hz => by
      simp only [instrDefs, List.mem_singleton] at hz; exact .inr (by have := hI.1; omega)).mono
      (s' := s') (by rw [hc]) (by rw [hv]; simp)
    exact this

theorem reloads_dok {sp : IndexSet} :
    ∀ (vs : List Nat) {s s' : SpillState} {us : List Nat}, DOk N D s →
      (vs.mapM (reloadValue sp)).run s = .ok (us, s') → DOk N D s'
  | [], s, s', us, hI, h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact hI
  | v :: vs, s, s', us, hI, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reloads_dok vs (reload_dok hI h1) h2

theorem reloadBuiltin_dok {sp : IndexSet} :
    ∀ (a : builtin_arg Nat) {s s' : SpillState} {a' : builtin_arg Nat}, DOk N D s →
      (reloadBuiltin sp a).run s = .ok (a', s') → DOk N D s'
  | .BA x, s, s', a', hI, h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reload_dok hI h1
  | .BA_splitlong hi lo, s, s', a', hI, h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reloadBuiltin_dok lo (reloadBuiltin_dok hi hI h1) h2
  | .BA_addptr hi lo, s, s', a', hI, h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reloadBuiltin_dok lo (reloadBuiltin_dok hi hI h1) h2
  | .BA_int _, s, s', a', hI, h | .BA_long _, s, s', a', hI, h
  | .BA_float _, s, s', a', hI, h | .BA_single _, s, s', a', hI, h
  | .BA_loadstack _ _, s, s', a', hI, h | .BA_addrstack _, s, s', a', hI, h
  | .BA_loadglobal _ _ _, s, s', a', hI, h | .BA_addrglobal _ _, s, s', a', hI, h => by
      unfold reloadBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact hI

theorem reloadBuiltins_dok {sp : IndexSet} :
    ∀ (as : List (builtin_arg Nat)) {s s' : SpillState} {as' : List (builtin_arg Nat)},
      DOk N D s → (as.mapM (reloadBuiltin sp)).run s = .ok (as', s') → DOk N D s'
  | [], s, s', as', hI, h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact hI
  | a :: as, s, s', as', hI, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reloadBuiltins_dok as (reloadBuiltin_dok a hI h1) h2

/-- Instructions defining `D`-variables or fresh ones. -/
def DIns (N : Nat) (D : Nat → Prop) (l : List XInstruction) : Prop :=
  ∀ y ∈ l, ∀ z ∈ instrDefs y, D z ∨ N ≤ z

theorem saveValue_dok {sp : IndexSet} {v : Nat} {s s' : SpillState} {r : Nat × List XInstruction}
    (hI : DOk N D s) (hv : D v) (h : (saveValue sp v).run s = .ok (r, s')) :
    DOk N D s' ∧ (D r.1 ∨ N ≤ r.1) ∧ DIns N D r.2 := by
  unfold saveValue at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have := run_kill h1; subst this
  by_cases hc : sp.contains v
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨T, s2, h2, h⟩ := run_bind h
    obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
    obtain ⟨_, s3, h3, h⟩ := run_bind h
    have := run_remember h3; subst this
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨hI.mono rfl (by simp), .inr hI.1, fun y hy z hz => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    simp only [instrDefs, List.mem_singleton] at hz; subst hz
    exact .inl hv
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨hI, .inl hv, fun y hy => nomatch hy⟩

theorem saveBuiltin_dok {sp : IndexSet} :
    ∀ (a : builtin_res Nat) {s s' : SpillState} {r : builtin_res Nat × List XInstruction},
      DOk N D s → (∀ v ∈ params_of_builtin_res a, D v) →
      (saveBuiltin sp a).run s = .ok (r, s') →
      DOk N D s' ∧ (∀ z ∈ params_of_builtin_res r.1, D z ∨ N ≤ z) ∧ DIns N D r.2
  | .BR x, s, s', r, hI, hv, h => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a1, a2, a3⟩ := saveValue_dok hI (hv x (by simp [params_of_builtin_res])) h1
      exact ⟨a1, fun z hz => by simp only [params_of_builtin_res, List.mem_singleton] at hz; subst hz; exact a2, a3⟩
  | .BR_none, s, s', r, hI, hv, h => by
      unfold saveBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨hI, by simp [params_of_builtin_res], fun y hy => nomatch hy⟩
  | .BR_splitlong hi lo, s, s', r, hI, hv, h => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := run_bind h
      obtain ⟨q, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a1, b1, c1⟩ := saveBuiltin_dok hi hI
        (fun v h => hv v (by simp [params_of_builtin_res, h])) h1
      obtain ⟨a2, b2, c2⟩ := saveBuiltin_dok lo a1
        (fun v h => hv v (by simp [params_of_builtin_res, h])) h2
      refine ⟨a2, fun z hz => ?_, fun y hy => ?_⟩
      · simp only [params_of_builtin_res, List.mem_append] at hz
        exact hz.elim (b1 z) (b2 z)
      · exact (List.mem_append.1 hy).elim (c1 y) (c2 y)

theorem forM_emit_dok {l : List XInstruction} {s s' : SpillState} {u : PUnit} (hI : DOk N D s)
    (hl : DIns N D l) (h : (l.forM emitSpill).run s = .ok (u, s')) : DOk N D s' := by
  obtain ⟨hc, hv⟩ := run_forM_emit l h
  refine ⟨by rw [hv]; exact hI.1, fun y hy z hz => ?_⟩
  rw [hc, List.mem_append] at hy
  exact hy.elim (fun hy => hI.2 y hy z hz) (fun hy => hl y hy z hz)

/-- **One spill-round instruction** defines only its own definitions or fresh variables. -/
theorem spill_dok {sp : IndexSet} {age : Nat} {s s' : SpillState} {x : XInstruction}
    (hI : DOk N D s) (hx : ∀ z ∈ instrDefs x, D z)
    (h : (spillInstruction sp age x).run s = .ok ((), s')) : DOk N D s' := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hI1 : DOk N D s1 := by subst hs1; exact hI
  clear h1 hs1 hI
  have d1 : ∀ {z : Nat}, D z → D z ∨ N ≤ z := .inl
  cases x with
  | move a d =>
      dsimp only at h
      have hd : D d := hx d (by simp [instrDefs])
      split at h
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        have := run_modify h2; subst this
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_modify h; subst this
        exact hI1.push fun z hz => by simp [instrDefs] at hz; subst hz; exact d1 hd
      split at h
      · obtain ⟨u, s2, h2, h⟩ := run_bind h
        have i2 := reload_dok hI1 h2
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_kill h4; subst this
        have := run_remember h; subst this
        exact i2.push fun z hz => by simp [instrDefs] at hz; subst hz; exact d1 hd
      · obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_kill h; subst this
        exact hI1.push fun z hz => by simp [instrDefs] at hz; subst hz; exact d1 hd
  | parmove ss ds it ft =>
      dsimp only at h
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      obtain ⟨hc4, hv4, -⟩ := run_forM_kill ds h
      exact (hI1.push fun z hz => d1 (hx z hz)).mono hc4 (by simp [hv4])
  | reload a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | spill a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | op o args r =>
      dsimp only at h
      have hr : D r := hx r (by simp [instrDefs])
      have gen : ((do
          let arguments ← args.mapM (reloadValue sp)
          let (result, after) ← saveValue sp r
          emitSpill (.op o arguments result)
          after.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s') → DOk N D s' := by
        intro h
        obtain ⟨us, s2, h2, h⟩ := run_bind h
        have i2 := reloads_dok args hI1 h2
        obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
        obtain ⟨i3, hr', ha⟩ := saveValue_dok i2 hr h3
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_emit h4; subst this
        exact forM_emit_dok (i3.push fun z hz => by
          simp only [instrDefs, List.mem_singleton] at hz; subst hz; exact hr') ha h
      cases hta : twoAddress o
      · simp only [hta] at h
        exact gen h
      cases args with
      | nil => simp only [hta] at h; exact gen h
      | cons first rest =>
          simp only [hta] at h
          cases hcr : sp.contains r <;> cases hcf : sp.contains first <;>
            simp only [hcr, hcf] at h
          · -- neither spilled
            obtain ⟨us, s2, h2, h⟩ := run_bind h
            have i2 := reloads_dok rest hI1 h2
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_kill h; subst this
            exact i2.push fun z hz => by simp [instrDefs] at hz; subst hz; exact d1 hr
          · -- the first operand spilled, the result not
            obtain ⟨_, s2, h2, h⟩ := run_bind h
            have := run_kill h2; subst this
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            have i4 := (hI1.push (y := .move first r) fun z hz => by
              simp [instrDefs] at hz; subst hz; exact d1 hr).mono (s' := { s1 with
                equations := { value := first, temporary := r } :: killEquation r s1.equations,
                code := s1.code.push (.move first r) }) rfl (Nat.le_refl _)
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            have i5 := reloads_dok rest i4 h5
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            have := run_kill h; subst this
            exact i5.push fun z hz => by simp [instrDefs] at hz; subst hz; exact d1 hr
          · -- the result spilled, the first operand not
            obtain ⟨T, s2, h2, h⟩ := run_bind h
            obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
            have hN := hI1.1
            have i2 : DOk N D { s1 with variables := s1.variables.push { type := info.type } } :=
              hI1.mono rfl (by simp)
            obtain ⟨us, s3, h3, h⟩ := run_bind h
            have i3 := reloads_dok rest i2 h3
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            obtain ⟨_, s5, h5, h⟩ := run_bind h
            have := run_emit h5; subst this
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            obtain ⟨_, s7, h7, h⟩ := run_bind h
            have := run_kill h7; subst this
            have := run_remember h; subst this
            refine ((i3.push ?_).push ?_).push ?_ <;> intro z hz <;>
              simp only [instrDefs, List.mem_singleton] at hz <;> subst hz
            · exact .inr hN
            · exact .inr hN
            · exact d1 hr
          · -- both spilled
            obtain ⟨T, s2, h2, h⟩ := run_bind h
            obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
            have hN := hI1.1
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            have i4 := (hI1.push (y := .reload first s1.variables.size) fun z hz => by
              simp [instrDefs] at hz; subst hz; exact .inr hN).mono (s' := { s1 with
                variables := s1.variables.push { type := info.type },
                equations := { value := first, temporary := s1.variables.size } :: s1.equations,
                code := s1.code.push (.reload first s1.variables.size) }) rfl (by simp)
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            have i5 := reloads_dok rest i4 h5
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            obtain ⟨_, s7, h7, h⟩ := run_bind h
            have := run_emit h7; subst this
            obtain ⟨_, s8, h8, h⟩ := run_bind h
            have := run_kill h8; subst this
            obtain ⟨_, s9, h9, h⟩ := run_bind h
            have := run_kill h9; subst this
            have := run_remember h; subst this
            refine (i5.push ?_).push ?_ <;> intro z hz <;>
              simp only [instrDefs, List.mem_singleton] at hz <;> subst hz
            · exact .inr hN
            · exact d1 hr
  | load c a args r =>
      dsimp only at h
      have hr : D r := hx r (by simp [instrDefs])
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      have i2 := reloads_dok args hI1 h2
      obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
      obtain ⟨i3, hr', ha⟩ := saveValue_dok i2 hr h3
      obtain ⟨_, s4, h4, h⟩ := run_bind h
      have := run_emit h4; subst this
      exact forM_emit_dok (i3.push fun z hz => by
        simp only [instrDefs, List.mem_singleton] at hz; subst hz; exact hr') ha h
  | store c a args src =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      have i2 := reloads_dok args hI1 h2
      obtain ⟨u, s3, h3, h⟩ := run_bind h
      have i3 := reload_dok i2 h3
      have := run_emit h; subst this
      exact i3.push fun z hz => by simp [instrDefs] at hz
  | call sg tgt args res =>
      have hT : ∃ tgt' s2, DOk N D s2 ∧
          (((emitSpill (.call sg tgt' args res)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            exact ⟨Sum.inl u, s2, reload_dok (s := { s1 with equations := [] }) (hI1.mono rfl (Nat.le_refl _)) h2', h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, hI1.mono (s' := { s1 with equations := [] }) rfl (Nat.le_refl _), h⟩
      obtain ⟨tgt', s2, i2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact (i2.push (y := .call sg tgt' args res) fun z hz => d1 (hx z (by simpa [instrDefs] using hz))).mono rfl (Nat.le_refl _)
  | tailcall sg tgt args =>
      have hT : ∃ tgt' s2, DOk N D s2 ∧
          (((emitSpill (.tailcall sg tgt' args)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            exact ⟨Sum.inl u, s2, reload_dok (s := { s1 with equations := [] }) (hI1.mono rfl (Nat.le_refl _)) h2', h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, hI1.mono (s' := { s1 with equations := [] }) rfl (Nat.le_refl _), h⟩
      obtain ⟨tgt', s2, i2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact (i2.push fun z hz => by simp [instrDefs] at hz).mono rfl (Nat.le_refl _)
  | cond c args s1' s2' =>
      dsimp only at h
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      have i2 := reloads_dok args hI1 h2
      have := run_emit h; subst this
      exact i2.push fun z hz => by simp [instrDefs] at hz
  | jumptable a tbl =>
      dsimp only at h
      obtain ⟨u, s2, h2, h⟩ := run_bind h
      have i2 := reload_dok hI1 h2
      have := run_emit h; subst this
      exact i2.push fun z hz => by simp [instrDefs] at hz
  | ret args =>
      dsimp only at h
      obtain ⟨_, s2, h2, h⟩ := run_bind h
      have := run_emit h2; subst this
      have := run_modify h; subst this
      exact (hI1.push fun z hz => by simp [instrDefs] at hz).mono rfl (Nat.le_refl _)
  | branch t =>
      dsimp only at h
      have := run_emit h; subst this
      exact hI1.push fun z hz => by simp [instrDefs] at hz
  | builtin e args r =>
      have hr : ∀ v ∈ params_of_builtin_res r, D v := fun v hv => hx v (by simpa [instrDefs] using hv)
      have fin : ∀ {s2 s3 : SpillState} {us : List (builtin_arg Nat)} {r' : builtin_res Nat}
          {after : List XInstruction}, DOk N D s3 → (∀ z ∈ params_of_builtin_res r', D z ∨ N ≤ z) →
          DIns N D after → (emitSpill (.builtin e us r') >>= fun _ => after.forM emitSpill).run s3 =
            .ok ((), s2) → DOk N D s2 := by
        intro s2 s3 us r' after i3 hr' ha h
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_emit h4; subst this
        exact forM_emit_dok (i3.push fun z hz => hr' z (by simpa [instrDefs] using hz)) ha h
      cases e
      all_goals dsimp only at h
      all_goals first
        | (obtain ⟨⟨r', after⟩, s2, h2, h⟩ := run_bind h
           obtain ⟨i2, hr', ha⟩ := saveBuiltin_dok r hI1 hr h2
           exact fin i2 hr' ha h)
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           obtain ⟨hk1, hk2, -⟩ := OperandChainsProof.run_forM_kill _ h1'
           obtain ⟨⟨r', after⟩, s2, h2, h⟩ := run_bind h
           obtain ⟨i2, hr', ha⟩ := saveBuiltin_dok r (hI1.mono hk1 (by simp [hk2])) hr h2
           exact fin i2 hr' ha h)
        | (obtain ⟨us, s2, h2, h⟩ := run_bind h
           have i2 := reloadBuiltins_dok args hI1 h2
           obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
           obtain ⟨i3, hr', ha⟩ := saveBuiltin_dok r i2 hr h3
           first
             | exact fin i3 hr' ha (by simpa using h)
             | (obtain ⟨_, s4, h4, h⟩ := run_bind h
                obtain ⟨_, s5, h5, h⟩ := run_bind h
                have := run_modify h; subst this
                have := run_emit h4; subst this
                exact (forM_emit_dok (i3.push fun z hz => hr' z (by simpa [instrDefs] using hz))
                  ha h5).mono rfl (Nat.le_refl _)))
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           have hs := run_modify h1'
           subst hs
           obtain ⟨us, s2, h2, h⟩ := run_bind h
           have i2 := reloadBuiltins_dok (s := { s1 with equations := [] }) args (hI1.mono rfl (Nat.le_refl _)) h2
           obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
           obtain ⟨i3, hr', ha⟩ := saveBuiltin_dok r i2 hr h3
           first
             | exact fin i3 hr' ha (by simpa using h)
             | (obtain ⟨_, s4, h4, h⟩ := run_bind h
                obtain ⟨_, s5, h5, h⟩ := run_bind h
                have := run_modify h; subst this
                have := run_emit h4; subst this
                exact (forM_emit_dok (i3.push fun z hz => hr' z (by simpa [instrDefs] using hz))
                  ha h5).mono rfl (Nat.le_refl _)))

/-- **A spill-round block** defines only the definitions of its original code or fresh
variables. -/
theorem step_dok {sp : IndexSet} {age : Nat} {b : Bool} {s s' : SpillState} {x : XInstruction}
    (hI : DOk N D s) (hx : ∀ z ∈ instrDefs x, D z)
    (h : (spillStep sp age b x).run s = .ok ((), s')) : DOk N D s' := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have hI' : DOk N D (SpillStep.clearIf b s) := by cases b <;> exact hI
  have := spill_dok hI' hx h1
  cases b <;> exact this

theorem spillBlock_dok {sp : IndexSet} {age : Nat} {b : Bool} :
    ∀ (l : List XInstruction) {s s' : SpillState}, DOk N D s → (∀ x ∈ l, ∀ z ∈ instrDefs x, D z) →
      (l.forM (spillStep sp age b)).run s = .ok ((), s') → DOk N D s'
  | [], s, s', hI, _, h => by obtain ⟨-, rfl⟩ := run_pure h; exact hI
  | x :: l, s, s', hI, hl, h => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      exact spillBlock_dok l (step_dok hI (hl x (List.mem_cons_self ..)) h1)
        (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h

end Spill

/-! ## A final block from its RTL instruction -/

section Final

open ShapeWebsProof

/-- **The final block of an instruction**: the block `makeBlock` built for it, through dead-code
elimination and, in a spill round, the rewriting of each instruction. -/
theorem final_block {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {t : Trace} (ht : allocateTrace cfg context f = .ok t)
    {i : Nat} {b : XBlock} (hb : t.function.blocks[i]? = some b) (hi : i ≠ t.function.entry)
    {ins : RTL.instruction} (hget : PTree.get b.source f.fn_code = some ins) :
    ∃ (types : RTLtyping.regenv) (I : Array (RTL.node × RTL.instruction)) (tk tk' : BuildState)
      (code : List XInstruction),
      RTLtyping.type_function cfg f = .OK types ∧
      splitLiveRanges f types = .ok (t.ranges, t.parameters, I) ∧
      buildXTL cfg f types = .ok t.initial ∧ analyzeLiveness t.initial = .ok t.initialLiveness ∧
      i < I.size ∧ I[i]?.map Prod.snd = some ins ∧
      BInv tk ∧ Prefix t.ranges.variables tk.variables ∧
      (makeBlock cfg f.fn_sig types t.ranges (entryOf t.ranges i) ins).run tk = .ok (code, tk') ∧
      Prefix tk'.variables t.initial.variables ∧
      t.initial.blocks[i]?.map XBlock.instructions = some code ∧
      t.ranges.parents.size ≤ t.initial.variables.size ∧
      (b.instructions = eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {}) ∨
        ∃ (s0 s1 : SpillState) (sp : IndexSet) (maxAge : Nat) (iso : Bool),
          t.ranges.parents.size ≤ s0.variables.size ∧ s0.code = #[] ∧
          ((eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {})).forM
            (spillStep sp maxAge iso)).run s0 = .ok ((), s1) ∧
          b.instructions = s1.code.toList) := by
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := trace_parts ht
  obtain ⟨R, P, I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -, hlast, hrv, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  obtain ⟨owner, ho, -⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  have hN0 : t.ranges.parents.size ≤ t.initial.variables.size := by rw [← ho.sizes]; exact hrv
  let D := (eliminateDeadCode t.initial t.initialLiveness).1
  have hDb : ∀ j, D.blocks[j]? = (t.initial.blocks[j]?).map
      (eliminatedBlock t.initial t.initialLiveness j) := fun j => eliminateDeadCode_blocks _ _ j
  have hDentry : D.entry = t.initial.entry := eliminateDeadCode_entry _ _
  obtain ⟨⟨round, spilled, reused, hround⟩, -⟩ := EntryLayoutProof.trace_round ht
  obtain ⟨bD, hbD, hsrc, hrel, hent⟩ : ∃ bD, D.blocks[i]? = some bD ∧ b.source = bD.source ∧
      (b.instructions = bD.instructions ∨ ∃ (s0 s1 : SpillState) (sp : IndexSet) (maxAge : Nat)
        (iso : Bool), t.ranges.parents.size ≤ s0.variables.size ∧ s0.code = #[] ∧
        (bD.instructions.forM (spillStep sp maxAge iso)).run s0 = .ok ((), s1) ∧
        b.instructions = s1.code.toList) ∧ t.function.entry = t.initial.entry := by
    by_cases h0 : round = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hround
      obtain ⟨hfun, -⟩ := hround
      rw [← hfun] at hb hi ⊢
      exact ⟨b, hb, rfl, .inl rfl, hDentry⟩
    · have h0' : (round == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hround
      have hcfg := LivenessSound.sameCFG_insertSpills _ _ _ _ _ hround i
      rw [hb] at hcfg
      cases hDi : D.blocks[i]? with
      | none => rw [hDi] at hcfg; cases hcfg
      | some bD =>
          rw [hDi] at hcfg
          simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape,
            Prod.mk.injEq] at hcfg
          have hpredD : PredWF D := LivenessSound.predWF_of_sameCFG
            (LivenessSound.sameCFG_eliminateDeadCode _ _) (SlotSeparation.trace_predWF ht)
          obtain ⟨fin, -, -, hall⟩ := SpillTraversal.insertSpills_runs
            (step := fun h _ => h) (close := fun _ h => h)
            (I := fun _ _ _ => True) (S := fun s => t.ranges.parents.size ≤ s.variables.size)
            (R := fun _ _ => True) round hpredD (fun _ _ => trivial) (fun _ _ h => h)
            (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ _ s0 s1 _ hS0 _ _ hrun =>
              ⟨Nat.le_trans hS0 (grows_forM_step _ _ _ _ s0 () s1 hrun), trivial, trivial⟩)
            (by simp only [D, eliminateDeadCode_variables]; exact hN0) hround
          obtain ⟨visited, hd⟩ := hall i b hb
          unfold SpillTraversal.Done at hd
          obtain ⟨b0, b', E, s0, s1, hb0, hb', hS0, hc0, -, hrun, hins, -⟩ := hd
          rw [hb] at hb'; cases hb'
          rw [hDi] at hb0; cases hb0
          have hlastD : D.blocks[D.entry]? ≠ none := by
            rw [hDb, hDentry, hentry, hlast]; simp
          obtain ⟨blk, hblk'⟩ := Option.ne_none_iff_exists'.1 hlastD
          refine ⟨bD, rfl, hcfg.1, .inr ⟨s0, s1, _, _, _, hS0, hc0, hrun, hins⟩, ?_⟩
          rw [(insertSpills_entry hblk' hround).1, hDentry]
  obtain ⟨bX, hbX, rfl⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧
      bD = eliminatedBlock t.initial t.initialLiveness i bX := by
    rw [hDb] at hbD
    cases hX' : t.initial.blocks[i]? with
    | none => rw [hX'] at hbD; cases hbD
    | some bX => rw [hX'] at hbD; cases hbD; exact ⟨bX, rfl, rfl⟩
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hent, hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, hpost⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  have hins : ins = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    rw [hsrc, eliminatedBlock, hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  subst hins
  have hcodeD : (eliminatedBlock t.initial t.initialLiveness i bX).instructions =
      eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {}) := by
    simp only [eliminatedBlock]; rw [hinsX]
  refine ⟨types, I, tk, tk', code, htypes, hsplit, hX, hL0, hk, by simp [hk], hBI, hpre1, hmk,
    hpost, by rw [hbX]; simp [hinsX], hN0, ?_⟩
  rw [← hcodeD]
  exact hrel

end Final

/-! ## `RootDefs` -/

section Roots

open ShapeWebsProof

theorem resKey_eq (ins : RTL.instruction) : KeyTraceProof.resKey ins = RTL.instr_defs ins := by
  cases ins <;> try rfl
  rename_i res _
  cases res <;> rfl

theorem resRegs_sub {ins : RTL.instruction}
    (hs : ∀ ef args res s, ins = .Ibuiltin ef args res s → KeyFinish.SimpleRes res) :
    ∀ r ∈ resRegs ins, r ∈ (RTL.instr_defs ins).toList := by
  intro r hr
  cases ins <;> try exact hr
  rename_i ef args res s
  have := hs ef args res s rfl
  cases res with
  | BR d => simpa [resRegs, RTL.instr_defs, params_of_builtin_res] using hr
  | BR_none => simp [resRegs, params_of_builtin_res] at hr
  | BR_splitlong _ _ => exact this.elim

/-- The owner of the root `makeBlock` writes for a register it defines is that register. -/
theorem owner_defV {owner : Nat → Option Nat} {R : RangeState} (ho : RangeOrigins.Owned owner R)
    {i : Nat} {r : reg} (hc : (entryOf R i).definitions.contains (regKey r) = true) :
    owner (defV R (entryOf R i) r) = some (regKey r) := by
  obtain ⟨d, hd⟩ : ∃ d, (entryOf R i).definitions[regKey r]? = some d :=
    Option.isSome_iff_exists.1 (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact hc)
  simp only [defV, hd, Option.getD_some]
  rw [RangeOrigins.owner_rangeRoot ho]
  exact (ho.entries i).2.2.2 (regKey r) d hd

/-- The definitions of a final block: of its built code after dead-code elimination, or fresh. -/
theorem final_defs {N : Nat} {E : List XInstruction} {b : XBlock}
    (hrel : b.instructions = E ∨ ∃ (s0 s1 : SpillState) (sp : IndexSet) (maxAge : Nat) (iso : Bool),
      N ≤ s0.variables.size ∧ s0.code = #[] ∧
      (E.forM (spillStep sp maxAge iso)).run s0 = .ok ((), s1) ∧ b.instructions = s1.code.toList) :
    ∀ x ∈ b.instructions, ∀ z ∈ instrDefs x, (∃ y ∈ E, z ∈ instrDefs y) ∨ N ≤ z := by
  rcases hrel with hrel | ⟨s0, s1, sp, maxAge, iso, hS0, hc0, hrun, hins⟩
  · intro x hx z hz; rw [hrel] at hx; exact .inl ⟨x, hx, hz⟩
  · have h0 : DOk N (fun z => ∃ y ∈ E, z ∈ instrDefs y) s0 :=
      ⟨hS0, fun y hy => by rw [hc0] at hy; simp at hy⟩
    have h1 := spillBlock_dok E h0 (fun x hx z hz => ⟨x, hx, hz⟩) hrun
    intro x hx z hz
    rw [hins] at hx
    exact h1.2 x hx z hz

/-- The definitions of a non-entry final block carry only its RTL result's key. -/
theorem rootDefs_at {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} {origin : Array (List Nat)} (ht : allocateTrace cfg context f = .ok t)
    (hor : rangeOrigins t = .ok origin) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) (hi : i ≠ t.function.entry) {ins : RTL.instruction}
    (hget : PTree.get b.source f.fn_code = some ins)
    (hsimple : ∀ ef args res s, ins = .Ibuiltin ef args res s → KeyFinish.SimpleRes res) :
    ∀ x ∈ b.instructions, ∀ z ∈ xtlDefs x, ∀ k ∈ origin[z]?.getD [],
      some k = (KeyTraceProof.resKey ins).map regKey := by
  intro x hx z hz k hk
  obtain ⟨types, I, tk, tk', code, htypes, hsplit, hX, hL0, -, -, hBI, hpre1, hmk, -, -, -, hrel⟩ :=
    final_block ht hb hi hget
  obtain ⟨owner, ho, hg⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  have labels := rangeOrigins_labels ho hg hor (trace_keys ht)
  have hown : owner z = some k := by
    cases hoz : origin[z]? with
    | none => rw [hoz] at hk; simp at hk
    | some l =>
        rw [hoz] at hk
        rcases labels z l hoz with rfl | ⟨k', rfl, hk', -⟩
        · simp at hk
        · simp only [Option.getD_some, List.mem_singleton] at hk; subst hk; exact hk'
  have hP : Prefix tk.variables tk'.variables := by
    have := g_makeBlock tk.variables cfg f.fn_sig types t.ranges (entryOf t.ranges i) ins
    unfold Pres at this
    exact (this tk ⟨hBI, Prefix.refl _⟩ code tk' hmk).2
  rw [xtlDefs_eq] at hz
  rcases final_defs hrel x hx z hz with ⟨y, hy, hzy⟩ | hfresh
  · obtain ⟨x0, hx0, hz0⟩ := eliminateBlock_defs _ _ code y hy z hzy
    rcases makeBlock_defs' hBI hmk x0 hx0 z hz0 with hG | ⟨r, hr, rfl⟩
    · rw [owner_none_of_Gs ho hpre1 hP hG] at hown; cases hown
    · have hr' := resRegs_sub hsimple r hr
      rw [owner_defV ho (makeBlock_defs hmk r hr')] at hown
      cases hown
      rw [resKey_eq]
      cases hd : RTL.instr_defs ins with
      | none => rw [hd] at hr'; cases hr'
      | some r' => rw [hd] at hr'; simp at hr'; subst hr'; rfl
  · rw [ho.fresh z hfresh] at hown; cases hown

/-- **`RootDefs`**: every range root a block defines originates from its RTL result. -/
theorem rootDefs (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    KeyFinish.RootDefs cfg context f := by
  intro t origin ht hor i b hb hi ins hget _ hsimple
  exact rootDefs_at ht hor hb hi hget hsimple

end Roots

/-! ## The tail of a block with an RTL result

`makeBlock` emits the core instruction (operation, load, call or builtin) into `a0`, then the
move of `a0` into the defined root if they differ, then the branch. -/

section Tail

open ShapeWebsProof KeyFinish

theorem coreDest_of_def {x : XInstruction} {a : Nat} (hx : ShapeKeys.isDefInstr x = true)
    (hd : instrDefs x = [a]) : coreDest x = some a := by
  cases x <;> simp_all [ShapeKeys.isDefInstr, instrDefs, coreDest]

theorem defs_of_coreDest {x : XInstruction} {a : Nat} (h : coreDest x = some a) :
    instrDefs x = [a] := by
  unfold coreDest at h
  split at h <;> cases h <;> rfl

theorem moveList_one {a b : Nat} {c : List XInstruction} (h : moveList [a] [b] = .ok c) :
    c = if a = b then [] else [.move a b] := by
  unfold moveList at h
  by_cases hab : a = b <;> simp_all [Except.pure, pure, bind, Except.bind]

theorem makeBlock_core {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s'))
    (hk : ShapeKeys.Covered ins ∨ CallPremises.CallLike ins) {res : reg}
    (hres : KeyTraceProof.resKey ins = some res) :
    ∃ A x0 a0 n, code = A ++ x0 :: ((if a0 = defV R info res then [] else
        [.move a0 (defV R info res)]) ++ [.branch n]) ∧ coreDest x0 = some a0 ∧
      (∀ y ∈ A, ∀ w ∈ instrDefs y, Gs s s' w) ∧ (a0 = defV R info res ∨ Gs s s' a0) := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  have viaShape : ShapeKeys.Covered ins → ShapeWebs.defResult ins = some res →
      ∃ A x0 a0 n, code = A ++ x0 :: ((if a0 = defV R info res then [] else
        [.move a0 (defV R info res)]) ++ [.branch n]) ∧ coreDest x0 = some a0 ∧
      (∀ y ∈ A, ∀ w ∈ instrDefs y, Gs s s' w) ∧ (a0 = defV R info res ∨ Gs s s' a0) := by
    intro hcov hdr
    obtain ⟨A, x0, a0, n, hcode, hx, hd, hA, ha⟩ := makeBlock_shape hs h hcov hdr
    refine ⟨A, x0, a0, n, ?_, coreDest_of_def hx hd, fun y hy w hw => ?_, ha⟩
    · rw [hcode]; split <;> simp
    · obtain ⟨a, d, rfl, hd'⟩ := hA y hy
      simp only [instrDefs, List.mem_singleton] at hw; subst hw; exact hd'
  cases ins with
  | Iop op args dst succ =>
      simp only [KeyTraceProof.resKey, Option.some.injEq] at hres; subst hres
      exact viaShape (hk.resolve_right (by simp [CallPremises.CallLike])) rfl
  | Iload chunk addr args dst succ =>
      simp only [KeyTraceProof.resKey, Option.some.injEq] at hres; subst hres
      exact viaShape (by simp [ShapeKeys.Covered]) rfl
  | Icall csg callee args dst succ =>
      simp only [KeyTraceProof.resKey, Option.some.injEq] at hres; subst hres
      unfold makeBlock at h
      dsimp only at h
      split at h
      rotate_left
      · exfalso
        obtain ⟨_, _, h1, _⟩ := run_bind h
        exact run_throw h1
      obtain ⟨locs, s1, h1, h⟩ := run_bind h
      obtain ⟨m, hm⟩ := resultLocation_eq csg
      rw [hm, pure_bind] at h
      obtain ⟨c2, s2, h2, h⟩ := run_bind h
      obtain ⟨c3, s3, h3, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      have hf1 := mem_fixed_of_fixedPairs hs h1
      obtain ⟨-, p2, -⟩ := run_parallel _ _ h2
      obtain ⟨-, p3, hsh3⟩ := run_parallel _ _ h3
      have d2 := parallel_defs h2
      have hc3 : c3 = if machineIndex m = defV R info dst then [] else
          [.move (machineIndex m) (defV R info dst)] := by
        rcases hsh3 with ⟨h, -⟩ | ⟨x, y, hx, hy, rfl⟩ | ⟨h, -⟩
        · cases h
        · simp only [List.cons.injEq, and_true] at hx hy; subst hx; subst hy; rfl
        · simp at h
      refine ⟨c2, .call csg (match callee with
          | .inl r => Sum.inl (useV R info r) | .inr i => Sum.inr i) locs [machineIndex m],
        machineIndex m, succ, ?_, rfl, fun y hy w hw => ?_, .inr (Gs.machine hs hP m)⟩
      · rw [hc3]; split <;> simp [useV]
      · obtain ⟨l, hl⟩ := hf1 w (d2 y hy w hw)
        exact .inr ⟨l, (p2.trans p3).fixedAt hl⟩
  | Ibuiltin ef ra rr succ =>
      cases rr with
      | BR dst =>
          simp only [KeyTraceProof.resKey, Option.some.injEq] at hres; subst hres
          unfold makeBlock at h
          dsimp only at h
          split at h
          rotate_left
          · exfalso
            obtain ⟨_, _, h1, _⟩ := run_bind h
            exact run_throw h1
          obtain ⟨c1, s1, h1, h2⟩ := run_bind h
          obtain ⟨hm1, rfl⟩ := run_liftM' h1
          obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
          obtain ⟨hm2, rfl⟩ := run_liftM' h3
          obtain ⟨rfl, rfl⟩ := run_pure h4
          have hCA := (BuiltinFacts.constrainBuiltinArgs_pin
            (ra.map (map_builtin_arg (useV R info))) (builtinConstraints ef).1).1.params
          have hA : ∀ y ∈ c1, ∀ w ∈ instrDefs y, Gs s' s' w := by
            intro c hc z hz
            obtain ⟨i, x, y, hx, hy, hne, rfl⟩ := moveList_get hm1 c hc
            simp only [instrDefs, List.mem_singleton] at hz; subst hz
            obtain ⟨x', hx', hp⟩ := hCA.get i _ hy
            have e : x' = x := Option.some.inj (hx'.symm.trans hx)
            subst e
            rcases hp with he | ⟨m, -, rfl⟩
            · exact absurd he.symm hne
            · exact Gs.machine hs hP m
          cases hcs : (builtinConstraints ef).2 with
          | nil =>
              simp only [hcs, map_builtin_res, constrainBuiltinResult] at hm2 ⊢
              have := moveList_one hm2
              refine ⟨c1, .builtin ef (constrainBuiltinArgs (ra.map (map_builtin_arg (useV R info))) (builtinConstraints ef).1).1 (.BR (defV R info dst)), defV R info dst, succ, ?_, rfl, hA, .inl rfl⟩
              rw [this]; simp [defV]; try rfl
          | cons c rest =>
              simp only [hcs, map_builtin_res, constrainBuiltinResult] at hm2 ⊢
              have := moveList_one hm2
              cases c with
              | none =>
                  refine ⟨c1, .builtin ef (constrainBuiltinArgs (ra.map (map_builtin_arg (useV R info))) (builtinConstraints ef).1).1 (.BR (defV R info dst)), defV R info dst, succ, ?_, rfl, hA, .inl rfl⟩
                  rw [this]; simp [defV]; try rfl
              | some m =>
                  refine ⟨c1, .builtin ef (constrainBuiltinArgs (ra.map (map_builtin_arg (useV R info))) (builtinConstraints ef).1).1 (.BR (machineIndex m)), machineIndex m, succ, ?_, rfl, hA, .inr (Gs.machine hs hP m)⟩
                  rw [this]; simp [defV]; try exact ⟨rfl, rfl⟩
      | BR_none => simp [KeyTraceProof.resKey] at hres
      | BR_splitlong _ _ => simp [KeyTraceProof.resKey] at hres
  | _ => simp [KeyTraceProof.resKey] at hres

end Tail

/-! ### Dead-code elimination of the tail -/

section TailDCE

open KeyFinish

theorem elimBlock_cons (f : XFunction) (i : XInstruction) (is : List XInstruction) (A : IndexSet) :
    eliminateBlock f (i :: is) A =
      eliminateInstruction f i (is.foldr (liveBefore f) A) ++ eliminateBlock f is A := by
  simp only [eliminateBlock, List.foldr_cons, eliminateBlock_fst]

theorem elimBlock_append (f : XFunction) (A : IndexSet) :
    ∀ (is js : List XInstruction),
      eliminateBlock f (is ++ js) A = eliminateBlock f is (js.foldr (liveBefore f) A) ++
        eliminateBlock f js A
  | [], js => by simp [eliminateBlock]
  | i :: is, js => by
      rw [List.cons_append, elimBlock_cons, elimBlock_append f A is js, elimBlock_cons,
        List.foldr_append, List.append_assoc]

/-- Dead-code elimination keeps a core instruction with its destination, or drops it when its
destination is dead. -/
theorem elim_core (fn : XFunction) {x0 : XInstruction} {a0 : Nat} (h : coreDest x0 = some a0)
    (L : IndexSet) :
    (eliminateInstruction fn x0 L = [] ∧ L.contains a0 = false) ∨
      ∃ x0', eliminateInstruction fn x0 L = [x0'] ∧ coreDest x0' = some a0 := by
  cases x0 with
  | op o args d =>
      simp only [coreDest, Option.some.injEq] at h; subst h
      simp only [eliminateInstruction]
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · rename_i hc; exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc⟩
  | load c ad args d =>
      simp only [coreDest, Option.some.injEq] at h; subst h
      simp only [eliminateInstruction]
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · rename_i hc; exact .inl ⟨rfl, Bool.eq_false_iff.mpr hc⟩
  | call sg tgt args res =>
      exact .inr ⟨_, by simp [eliminateInstruction], h⟩
  | builtin ef args res =>
      have e : ∀ a', coreDest (.builtin ef a' res) = coreDest (.builtin ef args res) := fun _ => by cases res <;> rfl
      cases ef <;> simp only [eliminateInstruction] <;> exact .inr ⟨_, rfl, (e _).trans h⟩
  | _ => simp [coreDest] at h

theorem elimI_move (fn : XFunction) (a d : Nat) (L : IndexSet) :
    eliminateInstruction fn (.move a d) L =
      if (L.contains d || fixedStack fn a) = true then [.move a d] else [] := rfl

theorem liveBefore_move (fn : XFunction) (a d : Nat) (L : IndexSet) :
    liveBefore fn (.move a d) L =
      if (L.contains d || fixedStack fn a) = true then (L.erase d).insert a else L := rfl

theorem liveBefore_branch (fn : XFunction) (n : RTL.node) (L : IndexSet) :
    liveBefore fn (.branch n) L = L := rfl

variable (NR : Nat → Prop)

/-- The tail of a block with a result after dead-code elimination: the branch, the core, or the
core and the move of its destination into the root `v`. -/
def TF0 (v : Nat) (T : List XInstruction) : Prop :=
  ∃ n, T = [.branch n] ∨ ∃ x0 a0, coreDest x0 = some a0 ∧
    ((T = [x0, .branch n] ∧ (a0 = v ∨ NR a0)) ∨ (T = [x0, .move a0 v, .branch n] ∧ NR a0 ∧ a0 ≠ v))

variable {NR}

theorem dce_core (fn : XFunction) {v : Nat} {A0 : List XInstruction} {x0 : XInstruction}
    {a0 : Nat} {n : RTL.node} (hc : coreDest x0 = some a0) (hT : a0 = v ∨ NR a0) (L : IndexSet) :
    ∃ A' T', eliminateBlock fn (A0 ++ x0 :: ((if a0 = v then [] else [.move a0 v]) ++
        [.branch n])) L = A' ++ T' ∧ (∀ y ∈ A', ∀ z ∈ instrDefs y, ∃ x ∈ A0, z ∈ instrDefs x) ∧
      TF0 NR v T' ∧ (L.contains v = true → ∃ y ∈ T', v ∈ instrDefs y) := by
  rw [elimBlock_append]
  refine ⟨_, _, rfl, eliminateBlock_defs _ _ _, ?_⟩
  have hbr : eliminateBlock fn [.branch n] L = [.branch n] := by
    simp [eliminateBlock, eliminateInstruction]
  by_cases hav : a0 = v
  · subst hav
    simp only [ite_true, List.nil_append]
    rw [elimBlock_cons, hbr]
    have hL : [XInstruction.branch n].foldr (liveBefore fn) L = L := by simp [liveBefore]
    rw [hL]
    rcases elim_core fn hc L with ⟨he, hn⟩ | ⟨x0', he, hc'⟩
    · rw [he]
      exact ⟨⟨n, .inl rfl⟩, fun h => by rw [hn] at h; cases h⟩
    · rw [he]
      exact ⟨⟨n, .inr ⟨x0', a0, hc', .inl ⟨rfl, .inl rfl⟩⟩⟩,
        fun _ => ⟨x0', by simp, by rw [defs_of_coreDest hc']; simp⟩⟩
  · have ha0 : NR a0 := hT.resolve_left hav
    simp only [hav, ite_false, List.singleton_append]
    rw [elimBlock_cons, elimBlock_cons, hbr]
    simp only [List.foldr_cons, List.foldr_nil, liveBefore_branch, liveBefore_move, elimI_move]
    by_cases hkeep : (L.contains v || fixedStack fn a0) = true
    · simp only [hkeep, ite_true]
      rcases elim_core fn hc ((L.erase v).insert a0) with ⟨he, hn⟩ | ⟨x0', he, hc'⟩
      · simp at hn
      · rw [he]
        exact ⟨⟨n, .inr ⟨x0', a0, hc', .inr ⟨rfl, ha0, hav⟩⟩⟩,
          fun _ => ⟨.move a0 v, by simp, by simp [instrDefs]⟩⟩
    · have hv : L.contains v = false := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hkeep; exact hkeep.1
      simp only [hkeep, Bool.false_eq_true, ite_false, List.nil_append]
      refine ⟨?_, fun h => by rw [hv] at h; cases h⟩
      rcases elim_core fn hc L with ⟨he, -⟩ | ⟨x0', he, hc'⟩
      · rw [he]; exact ⟨n, .inl rfl⟩
      · rw [he]; exact ⟨n, .inr ⟨x0', a0, hc', .inl ⟨rfl, .inr ha0⟩⟩⟩

end TailDCE

/-! ### Copies after the core -/

section Copies

open OperandChains

/-- `ys` copies only values in `G` or copied before (and branches). -/
def CopyOK : List Nat → List XInstruction → Prop
  | _, [] => True
  | G, .move s d :: ys => s ∈ G ∧ CopyOK (d :: G) ys
  | G, .reload s d :: ys => s ∈ G ∧ CopyOK (d :: G) ys
  | G, .spill s d :: ys => s ∈ G ∧ CopyOK (d :: G) ys
  | G, .branch _ :: ys => CopyOK G ys
  | _, _ :: _ => False

theorem chain_snoc' (C : List XInstruction) (y : XInstruction) (z : Nat) :
    chain (C ++ [y]) z = chain C (ShapeKeys.flowSrc y z) := by
  simp [chain, List.foldr_append]

theorem copy_step {C : List XInstruction} {G : List Nat} {c s d : Nat} {y : XInstruction}
    (hy : ∀ z, ShapeKeys.flowSrc y z = if z = d then s else z) (hs : s ∈ G)
    (hG : ∀ w ∈ G, chain C w = c) : ∀ w ∈ d :: G, chain (C ++ [y]) w = c := by
  intro w hw
  rw [chain_snoc', hy]
  split
  · exact hG s hs
  · rcases List.mem_cons.1 hw with rfl | hw
    · contradiction
    · exact hG w hw

theorem copyOK_chain {c : Nat} : ∀ (ys : List XInstruction) (G : List Nat) (C : List XInstruction),
    CopyOK G ys → (∀ w ∈ G, chain C w = c) →
      ∀ w ∈ G ++ ys.flatMap instrDefs, chain (C ++ ys) w = c
  | [], G, C, _, hG => by simpa using hG
  | y :: ys, G, C, h, hG => by
      have hrest : ∀ d, (∀ w ∈ d :: G, chain (C ++ [y]) w = c) → CopyOK (d :: G) ys →
          instrDefs y = [d] → ∀ w ∈ G ++ (y :: ys).flatMap instrDefs, chain (C ++ y :: ys) w = c := by
        intro d hG' h' hd w hw
        have := copyOK_chain ys (d :: G) (C ++ [y]) h' hG' w (by
          simp only [List.flatMap_cons, hd, List.mem_append, List.mem_cons] at hw ⊢
          rcases hw with hw | (hw | hw) | hw
          · exact .inl (.inr hw)
          · exact .inl (.inl hw)
          · simp at hw
          · exact .inr hw)
        simpa using this
      cases y with
      | move s d => exact hrest d (copy_step (fun _ => rfl) h.1 hG) h.2 rfl
      | reload s d => exact hrest d (copy_step (fun _ => rfl) h.1 hG) h.2 rfl
      | spill s d => exact hrest d (copy_step (fun _ => rfl) h.1 hG) h.2 rfl
      | branch n =>
          intro w hw
          have := copyOK_chain ys G (C ++ [.branch n]) h (fun w hw => by
            rw [chain_snoc']; exact hG w hw) w (by simpa [instrDefs] using hw)
          simpa using this
      | _ => exact h.elim

theorem copyOK_mvb : ∀ (ys : List XInstruction) (G : List Nat), CopyOK G ys →
    ∀ y ∈ ys, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n
  | [], _, _ => by simp
  | y :: ys, G, h => by
      intro y' hy'
      cases y with
      | move s d =>
          rcases List.mem_cons.1 hy' with rfl | hy'
          · exact .inl rfl
          · exact copyOK_mvb ys _ h.2 y' hy'
      | reload s d =>
          rcases List.mem_cons.1 hy' with rfl | hy'
          · exact .inl rfl
          · exact copyOK_mvb ys _ h.2 y' hy'
      | spill s d =>
          rcases List.mem_cons.1 hy' with rfl | hy'
          · exact .inl rfl
          · exact copyOK_mvb ys _ h.2 y' hy'
      | branch n =>
          rcases List.mem_cons.1 hy' with rfl | hy'
          · exact .inr ⟨n, rfl⟩
          · exact copyOK_mvb ys _ h y' hy'
      | _ => exact h.elim

theorem copyOK_spill : ∀ (p : List XInstruction) {ys q : List XInstruction} {G : List Nat} {t w : Nat},
    CopyOK G ys → ys = p ++ .spill t w :: q → t ∈ G ∨ ∃ y ∈ p, t ∈ instrDefs y
  | [], ys, q, G, t, w, h, he => by subst he; exact .inl h.1
  | y :: p, ys, q, G, t, w, h, he => by
      subst he
      have step : ∀ d, CopyOK (d :: G) (p ++ .spill t w :: q) → instrDefs y = [d] →
          t ∈ G ∨ ∃ y' ∈ y :: p, t ∈ instrDefs y' := by
        intro d h' hd
        rcases copyOK_spill p h' rfl with h1 | ⟨y', hy', ht⟩
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inr ⟨y, List.mem_cons_self .., by simp [hd]⟩
          · exact .inl h1
        · exact .inr ⟨y', List.mem_cons_of_mem _ hy', ht⟩
      cases y with
      | move s d => exact step d h.2 rfl
      | reload s d => exact step d h.2 rfl
      | spill s d => exact step d h.2 rfl
      | branch n =>
          rcases copyOK_spill p (ys := p ++ .spill t w :: q) h rfl with h1 | ⟨y', hy', ht⟩
          · exact .inl h1
          · exact .inr ⟨y', List.mem_cons_of_mem _ hy', ht⟩
      | _ => exact h.elim

variable (NR : Nat → Prop)

/-- What follows the core of a block with a result: the spill of the core's destination `d'` into
`a0`, the rewriting of the move of `a0` into the root `v`, and the branch. -/
def PostF (v a0 d' : Nat) (post : List XInstruction) : Prop :=
  ∃ S1 M n, post = S1 ++ M ++ [.branch n] ∧
    ((S1 = [] ∧ d' = a0) ∨ (S1 = [.spill d' a0] ∧ (d' = a0 ∨ NR d'))) ∧
    (M = [] ∨ M = [.move a0 v] ∨ M = [.spill a0 v] ∨ M = [.spill d' v] ∨
      ∃ r, NR r ∧ M = [.reload a0 r, .spill r v])

variable {NR}

theorem postF_ok {v a0 d' : Nat} {post : List XInstruction} (h : PostF NR v a0 d' post)
    (ha : a0 = v ∨ NR a0) :
    CopyOK [d'] post ∧ a0 ∈ d' :: post.flatMap instrDefs ∧
      ∀ w ∈ d' :: post.flatMap instrDefs, NR w ∨ w = v ∨ w = a0 := by
  obtain ⟨S1, M, n, rfl, h1, h2⟩ := h
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | hd⟩ <;>
    rcases h2 with rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩ <;>
    refine ⟨by simp [CopyOK], by simp [instrDefs], ?_⟩ <;>
    rcases ha with rfl | ha <;> simp_all [instrDefs]

end Copies

/-! ### Spilling the tail -/

section TailSpill

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_emit run_kill run_remember run_modify run_reload
  run_spillTemporary run_forM_emit run_map)
open CompCert4Lean.Allocator.Complete.ShapeWebsProof (EqPost eqPost_kill eqPost_remember)
open KeyFinish

/-- The code grew by instructions defining only variables from `s`'s size on. -/
def FreshApp (s s' : SpillState) : Prop :=
  s.variables.size ≤ s'.variables.size ∧ ∃ o, s'.code.toList = s.code.toList ++ o ∧
    ∀ y ∈ o, ∀ w ∈ instrDefs y, s.variables.size ≤ w

theorem FreshApp.refl (s : SpillState) : FreshApp s s := ⟨Nat.le_refl _, [], by simp, by simp⟩

theorem FreshApp.of {s s' : SpillState} (hc : s'.code = s.code)
    (hv : s.variables.size ≤ s'.variables.size) : FreshApp s s' :=
  ⟨hv, [], by simp [hc], by simp⟩

theorem FreshApp.trans {s1 s2 s3 : SpillState} (h1 : FreshApp s1 s2) (h2 : FreshApp s2 s3) :
    FreshApp s1 s3 := by
  obtain ⟨v1, o1, c1, d1⟩ := h1
  obtain ⟨v2, o2, c2, d2⟩ := h2
  refine ⟨Nat.le_trans v1 v2, o1 ++ o2, by rw [c2, c1, List.append_assoc], fun y hy w hw => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact d1 y hy w hw
  · exact Nat.le_trans v1 (d2 y hy w hw)

theorem reload_app {sp : IndexSet} {v u : Nat} {s s' : SpillState}
    (h : (reloadValue sp v).run s = .ok (u, s')) : FreshApp s s' := by
  rcases run_reload h with ⟨-, rfl⟩ | ⟨e, -, -, -, hc, -, hv⟩ | ⟨info, rfl, hv, hc, -⟩
  · exact FreshApp.refl _
  · exact FreshApp.of hc (by simp [hv])
  · exact ⟨by simp [hv], [.reload v s.variables.size], by simp [hc],
      fun y hy w hw => by simp at hy; subst hy; simp [instrDefs] at hw; omega⟩

theorem reloads_app {sp : IndexSet} :
    ∀ (vs : List Nat) {s s' : SpillState} {us : List Nat},
      (vs.mapM (reloadValue sp)).run s = .ok (us, s') → FreshApp s s'
  | [], s, s', us, h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact FreshApp.refl _
  | v :: vs, s, s', us, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reload_app h1).trans (reloads_app vs h2)

theorem reloadBuiltin_app {sp : IndexSet} :
    ∀ (a : builtin_arg Nat) {s s' : SpillState} {a' : builtin_arg Nat},
      (reloadBuiltin sp a).run s = .ok (a', s') → FreshApp s s'
  | .BA x, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact reload_app h1
  | .BA_splitlong hi lo, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reloadBuiltin_app hi h1).trans (reloadBuiltin_app lo h2)
  | .BA_addptr hi lo, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reloadBuiltin_app hi h1).trans (reloadBuiltin_app lo h2)
  | .BA_int _, s, s', a', h | .BA_long _, s, s', a', h
  | .BA_float _, s, s', a', h | .BA_single _, s, s', a', h
  | .BA_loadstack _ _, s, s', a', h | .BA_addrstack _, s, s', a', h
  | .BA_loadglobal _ _ _, s, s', a', h | .BA_addrglobal _ _, s, s', a', h => by
      unfold reloadBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact FreshApp.refl _

theorem reloadBuiltins_app {sp : IndexSet} :
    ∀ (as : List (builtin_arg Nat)) {s s' : SpillState} {as' : List (builtin_arg Nat)},
      (as.mapM (reloadBuiltin sp)).run s = .ok (as', s') → FreshApp s s'
  | [], s, s', as', h => by obtain ⟨rfl, rfl⟩ := run_pure h; exact FreshApp.refl _
  | a :: as, s, s', as', h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact (reloadBuiltin_app a h1).trans (reloadBuiltins_app as h2)

theorem saveBR {sp : IndexSet} {a : Nat} {s s' : SpillState} {r : builtin_res Nat × List XInstruction}
    (h : (saveBuiltin sp (.BR a)).run s = .ok (r, s')) :
    s'.code = s.code ∧ s.variables.size ≤ s'.variables.size ∧ ∃ d', r.1 = .BR d' ∧
      EqPost a d' s'.equations ∧
      ((d' = a ∧ r.2 = []) ∨ (d' = s.variables.size ∧ r.2 = [.spill d' a])) := by
  unfold saveBuiltin at h
  obtain ⟨p, s1, h1, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_pure h
  obtain ⟨hc, hv, hp⟩ := ShapeWebsProof.run_saveValue sp a s p s' h1
  refine ⟨hc, hv, ?_⟩
  rcases hp with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · exact ⟨a, rfl, by rw [he]; exact eqPost_kill a a _, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨s.variables.size, rfl, by rw [he]; exact eqPost_remember a _ _, .inr ⟨rfl, rfl⟩⟩

/-- What spilling a core instruction into `a0` emits: fresh reloads (and, for a two-address
operation, a move into `a0`), the rewritten core into `d'`, and the spill of `d'` into `a0`
when they differ. Afterwards every equation of `a0` has temporary `d'`. -/
def CoreR (a0 : Nat) (s s' : SpillState) : Prop :=
  s.variables.size ≤ s'.variables.size ∧
  ∃ R x' d' S1, s'.code.toList = s.code.toList ++ R ++ x' :: S1 ∧
    (∀ y ∈ R, ∀ w ∈ instrDefs y, w = a0 ∨ s.variables.size ≤ w) ∧ coreDest x' = some d' ∧
    ((S1 = [] ∧ d' = a0) ∨ (S1 = [.spill d' a0] ∧ (d' = a0 ∨ s.variables.size ≤ d'))) ∧
    EqPost a0 d' s'.equations

theorem coreR_fin {a0 d' : Nat} {s s2 s3 s' : SpillState} {x' : XInstruction}
    {S1 : List XInstruction} (hA : FreshApp s s2) (hc3 : s3.code = s2.code)
    (hv3 : s2.variables.size ≤ s3.variables.size) (hx' : coreDest x' = some d')
    (hS : (S1 = [] ∧ d' = a0) ∨ (S1 = [.spill d' a0] ∧ d' = s2.variables.size))
    (hcode : s'.code.toList = s3.code.toList ++ x' :: S1)
    (hvar : s3.variables.size ≤ s'.variables.size) (hep : EqPost a0 d' s'.equations) :
    CoreR a0 s s' := by
  obtain ⟨v2, o, c2, d2⟩ := hA
  refine ⟨by omega, o, x', d', S1, by rw [hcode, hc3, c2], fun y hy w hw => .inr (d2 y hy w hw),
    hx', ?_, hep⟩
  rcases hS with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, .inr (by omega)⟩

theorem spill_core {sp : IndexSet} {age : Nat} {s s' : SpillState} {x0 : XInstruction} {a0 : Nat}
    (hc : coreDest x0 = some a0) (h : (spillInstruction sp age x0).run s = .ok ((), s')) :
    CoreR a0 s s' := by
  have viaOp : ShapeKeys.isDefInstr x0 = true → CoreR a0 s s' := by
    intro hx
    obtain ⟨hv, o, ho, hdefs, d', ⟨pre, w, hw, hwd, hend⟩, hep⟩ :=
      ShapeWebsProof.run_spill_def sp age hx (defs_of_coreDest hc) s () s' h
    have hR : ∀ y ∈ pre, ∀ z ∈ instrDefs y, z = a0 ∨ s.variables.size ≤ z := by
      intro y hy z hz
      have hy' : y ∈ o := by rcases hend with ⟨-, rfl⟩ | rfl <;> simp [hy]
      rcases hdefs y hy' z hz with h | h
      · exact .inl (by simpa using h)
      · exact .inr h
    refine ⟨hv, ?_⟩
    rcases hend with ⟨rfl, rfl⟩ | rfl
    · exact ⟨pre, w, d', [], by rw [ho]; simp, hR, coreDest_of_def hw hwd, .inl ⟨rfl, rfl⟩, hep⟩
    · refine ⟨pre, w, d', [.spill d' a0], by rw [ho]; simp, hR, coreDest_of_def hw hwd,
        .inr ⟨rfl, ?_⟩, hep⟩
      rcases hdefs w (by simp) d' (by rw [hwd]; simp) with h | h
      · exact .inl (by simpa using h)
      · exact .inr h
  cases x0 with
  | op o args d => exact viaOp rfl
  | load c ad args d => exact viaOp rfl
  | call sg tgt args res =>
      obtain rfl : res = [a0] := by
        rcases res with _ | ⟨d, _ | ⟨_, _⟩⟩ <;> simp [coreDest] at hc; rw [hc]
      unfold spillInstruction at h
      obtain ⟨_, s1, h1, h⟩ := run_bind h
      have hs1 := run_modify h1
      have hT : ∃ tgt' s2, FreshApp s s2 ∧
          (((emitSpill (.call sg tgt' args [a0])) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            exact ⟨Sum.inl u, s2, (FreshApp.of (s' := { s1 with equations := [] })
              (by subst hs1; rfl) (by subst hs1; exact Nat.le_refl _)).trans (reload_app h2'), h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, FreshApp.of (s' := { s1 with equations := [] })
              (by subst hs1; rfl) (by subst hs1; exact Nat.le_refl _), h⟩
      obtain ⟨tgt', s2, hA, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact coreR_fin (s3 := s2) (S1 := []) (x' := .call sg tgt' args [a0]) hA rfl (Nat.le_refl _) rfl (.inl ⟨rfl, rfl⟩)
        (by simp) (Nat.le_refl _) (fun e he => by simp at he)
  | builtin e args r =>
      obtain rfl : r = .BR a0 := by
        rcases r with d | _ | ⟨_, _⟩ <;> simp [coreDest] at hc; rw [hc]
      unfold spillInstruction at h
      obtain ⟨_, s1, h1, h⟩ := run_bind h
      have hs1 := run_modify h1
      have hA1 : FreshApp s s1 := FreshApp.of (by subst hs1; rfl) (by subst hs1; exact Nat.le_refl _)
      clear h1 hs1
      have fin : ∀ {s2 s3 s5 s4 : SpillState} {us : List (builtin_arg Nat)}
          {r' : builtin_res Nat × List XInstruction} {u u' : PUnit}, FreshApp s s2 →
          (saveBuiltin sp (.BR a0)).run s2 = .ok (r', s3) →
          (emitSpill (.builtin e us r'.1)).run s3 = .ok (u, s5) →
          (r'.2.forM emitSpill).run s5 = .ok (u', s4) → CoreR a0 s s4 := by
        intro s2 s3 s5 s4 us r' u u' hA h3 h5 h6
        obtain ⟨hc3, hv3, d', hr1, hep, hr2⟩ := saveBR h3
        have := run_emit h5; subst this
        have h4eq := ShapeWebsProof.run_forM_emit r'.2 _ () s4 h6
        subst h4eq
        refine coreR_fin (x' := .builtin e us r'.1) (S1 := r'.2) hA hc3 hv3
          (by rw [hr1]; rfl) ?_ (by simp) (Nat.le_refl _) hep
        rcases hr2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h2, h1⟩
        · exact .inr ⟨h2, h1⟩
      have clr : ∀ {s4 : SpillState}, CoreR a0 s s4 → CoreR a0 s { s4 with equations := [] } := by
        intro s4 hR
        obtain ⟨hv, R, x', d', S1, hc, hRd, hx', hS, -⟩ := hR
        exact ⟨hv, R, x', d', S1, hc, hRd, hx', hS, fun e he => by simp at he⟩
      have tail : ∀ {s2 s3 : SpillState} {us : List (builtin_arg Nat)}
          {r' : builtin_res Nat × List XInstruction}, FreshApp s s2 →
          (saveBuiltin sp (.BR a0)).run s2 = .ok (r', s3) →
          ((emitSpill (.builtin e us r'.1) >>= fun _ => r'.2.forM emitSpill).run s3 = .ok ((), s') ∨
            (emitSpill (.builtin e us r'.1) >>= fun _ => r'.2.forM emitSpill >>= fun _ =>
              (pure () : SpillM Unit)).run s3 = .ok ((), s') ∨
            (emitSpill (.builtin e us r'.1) >>= fun _ => r'.2.forM emitSpill >>= fun _ =>
              (modify fun state => { state with equations := [] } : SpillM Unit)).run s3 =
                .ok ((), s')) → CoreR a0 s s' := by
        intro s2 s3 us r' hA h3 h
        rcases h with h | h | h
        · obtain ⟨_, s4, h4, h⟩ := run_bind h
          exact fin hA h3 h4 h
        · obtain ⟨_, s4, h4, h⟩ := run_bind h
          obtain ⟨_, s5, h5, h⟩ := run_bind h
          obtain ⟨-, rfl⟩ := run_pure h
          exact fin hA h3 h4 h5
        · obtain ⟨_, s4, h4, h⟩ := run_bind h
          obtain ⟨_, s5, h5, h⟩ := run_bind h
          have := run_modify h; subst this
          exact clr (fin hA h3 h4 h5)
      cases e
      all_goals dsimp only at h
      all_goals first
        | (obtain ⟨r', s2, h2, h⟩ := run_bind h
           exact tail hA1 h2 (.inl h))
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           obtain ⟨hk1, hk2, -⟩ := OperandChainsProof.run_forM_kill _ h1'
           obtain ⟨r', s2, h2, h⟩ := run_bind h
           exact tail (hA1.trans (FreshApp.of hk1 (by simp [hk2]))) h2 (.inl h))
        | (obtain ⟨us, s2, h2, h⟩ := run_bind h
           have hA2 := hA1.trans (reloadBuiltins_app args h2)
           obtain ⟨r', s3, h3, h⟩ := run_bind h
           first
             | exact tail hA2 h3 (.inl h)
             | exact tail hA2 h3 (.inr (.inl h))
             | exact tail hA2 h3 (.inr (.inr h)))
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           have hs := run_modify h1'
           subst hs
           obtain ⟨us, s2, h2, h⟩ := run_bind h
           have hA2 := (hA1.trans (FreshApp.of rfl (Nat.le_refl _))).trans
             (reloadBuiltins_app (s := { s1 with equations := [] }) args h2)
           obtain ⟨r', s3, h3, h⟩ := run_bind h
           first
             | exact tail hA2 h3 (.inl h)
             | exact tail hA2 h3 (.inr (.inl h))
             | exact tail hA2 h3 (.inr (.inr h)))
  | _ => simp [coreDest] at hc


theorem step_core {sp : IndexSet} {age : Nat} {b : Bool} {s s' : SpillState} {x0 : XInstruction}
    {a0 : Nat} (hc : coreDest x0 = some a0) (h : (spillStep sp age b x0).run s = .ok ((), s')) :
    CoreR a0 s s' := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have := spill_core hc h1
  cases b
  · exact this
  · obtain ⟨hv, R, x', d', S1, hc', hR, hx', hS, -⟩ := this
    exact ⟨hv, R, x', d', S1, hc', hR, hx', hS, fun e he => by simp at he⟩

end TailSpill

/-! ### The final tail -/

section FinalTail

open KeyFinish
open CompCert4Lean.Allocator.Complete.OperandChainsProof (forM_run_cons forM_run_append)

variable (NR : Nat → Prop)

/-- A final block with a result: it defines only non-roots and does not define `v` (its core
was dead), or it is `pre ++ x :: post` with `x` the core into `d'` and `post` as `PostF`. -/
def FinalTail (v : Nat) (T : List XInstruction) (o : List XInstruction) : Prop :=
  ((∀ y ∈ o, ∀ w ∈ instrDefs y, NR w) ∧ ¬ ∃ y ∈ T, v ∈ instrDefs y) ∨
  ∃ pre x post a0 d', o = pre ++ x :: post ∧ coreDest x = some d' ∧ PostF NR v a0 d' post ∧
    (a0 = v ∨ NR a0) ∧ (∀ y ∈ pre, ∀ w ∈ instrDefs y, NR w ∨ w = a0) ∧
    ((∃ y ∈ T, v ∈ instrDefs y) → v ∈ d' :: post.flatMap instrDefs)

variable {NR}

theorem tail_final {N v : Nat} (hN : ∀ w, N ≤ w → NR w) (hv : ¬ NR v)
    {A' T' o : List XInstruction}
    (hA' : ∀ y ∈ A', ∀ w ∈ instrDefs y, NR w) (hT : TF0 NR v T')
    (hrel : o = A' ++ T' ∨ ∃ (s0 s1 : SpillState) (sp : IndexSet) (age : Nat) (iso : Bool),
      N ≤ s0.variables.size ∧ s0.code = #[] ∧
      ((A' ++ T').forM (spillStep sp age iso)).run s0 = .ok ((), s1) ∧ o = s1.code.toList) :
    FinalTail NR v T' o := by
  obtain ⟨n, hT⟩ := hT
  rcases hrel with rfl | ⟨s0, s1, sp, age, iso, hs0, hc0, hrun, rfl⟩
  · rcases hT with rfl | ⟨x0, a0, hc, ⟨rfl, ha⟩ | ⟨rfl, ha, hav⟩⟩
    · refine .inl ⟨fun y hy w hw => ?_, by simp [instrDefs]⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hA' y hy w hw
      · simp at hy; subst hy; simp [instrDefs] at hw
    · refine .inr ⟨A', x0, [.branch n], a0, a0, rfl, hc,
        ⟨[], [], n, rfl, .inl ⟨rfl, rfl⟩, .inl rfl⟩, ha, fun y hy w hw => .inl (hA' y hy w hw), ?_⟩
      rintro ⟨y, hy, hvy⟩
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [defs_of_coreDest hc] at hvy; simp at hvy; simp [hvy]
      · simp [instrDefs] at hvy
    · exact .inr ⟨A', x0, [.move a0 v, .branch n], a0, a0, rfl, hc,
        ⟨[], [.move a0 v], n, rfl, .inl ⟨rfl, rfl⟩, .inr (.inl rfl)⟩, .inr ha,
        fun y hy w hw => .inl (hA' y hy w hw), fun _ => by simp [instrDefs]⟩
  · obtain ⟨sA, hA, hT'⟩ := forM_run_append A' hrun
    have hdA := spillBlock_dok A' (N := N) (D := NR) ⟨hs0, fun y hy => by rw [hc0] at hy; simp at hy⟩
      hA' hA
    have nrA : ∀ y ∈ sA.code.toList, ∀ w ∈ instrDefs y, NR w := fun y hy w hw =>
      (hdA.2 y hy w hw).elim id (hN w)
    have hNA := hdA.1
    rcases hT with rfl | ⟨x0, a0, hc, ⟨rfl, ha⟩ | ⟨rfl, ha, hav⟩⟩
    · obtain ⟨sB, hB, hnil⟩ := forM_run_cons hT'
      obtain ⟨-, rfl⟩ := run_pure hnil
      obtain ⟨-, hcB⟩ := ShapeWebsProof.run_step_branch sp age iso n sA () _ hB
      refine .inl ⟨fun y hy w hw => ?_, by simp [instrDefs]⟩
      rw [hcB] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact nrA y hy w hw
      · simp at hy; subst hy; simp [instrDefs] at hw
    all_goals
      obtain ⟨sB, hB, hT''⟩ := forM_run_cons hT'
      obtain ⟨hvB, R, x', d', S1, hcB, hRd, hx', hS, hep⟩ := step_core hc hB
      have nrPre : ∀ y ∈ sA.code.toList ++ R, ∀ w ∈ instrDefs y, NR w ∨ w = a0 := by
        intro y hy w hw
        rcases List.mem_append.1 hy with hy | hy
        · exact .inl (nrA y hy w hw)
        · rcases hRd y hy w hw with h | h
          · exact .inr h
          · exact .inl (hN w (by omega))
      have hS' : (S1 = [] ∧ d' = a0) ∨ (S1 = [.spill d' a0] ∧ (d' = a0 ∨ NR d')) := by
        rcases hS with h | ⟨h1, h2⟩
        · exact .inl h
        · exact .inr ⟨h1, h2.imp id fun h => hN _ (by omega)⟩
    · obtain ⟨sC, hC, hnil⟩ := forM_run_cons hT''
      obtain ⟨-, rfl⟩ := run_pure hnil
      obtain ⟨-, hcC⟩ := ShapeWebsProof.run_step_branch sp age iso n sB () _ hC
      refine .inr ⟨sA.code.toList ++ R, x', S1 ++ [.branch n], a0, d', by rw [hcC, hcB]; simp, hx',
        ⟨S1, [], n, by simp, hS', .inl rfl⟩, ha, nrPre, ?_⟩
      rintro ⟨y, hy, hvy⟩
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [defs_of_coreDest hc] at hvy; simp at hvy; subst hvy
        rcases hS' with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · simp
        · simp [instrDefs]
      · simp [instrDefs] at hvy
    · obtain ⟨sC, hC, hT3⟩ := forM_run_cons hT''
      obtain ⟨sD, hD, hnil⟩ := forM_run_cons hT3
      obtain ⟨-, rfl⟩ := run_pure hnil
      obtain ⟨hvC, M, hcC, hM⟩ := ShapeWebsProof.run_step_move sp age iso a0 v sB () sC hC
      obtain ⟨-, hcD⟩ := ShapeWebsProof.run_step_branch sp age iso n sC () _ hD
      have hM' : M = [] ∨ M = [.move a0 v] ∨ M = [.spill a0 v] ∨ M = [.spill d' v] ∨
          ∃ r, NR r ∧ M = [.reload a0 r, .spill r v] := by
        rcases hM with rfl | ⟨r, rfl, rfl | ⟨e, he, h1, h2⟩⟩ | ⟨r, rfl, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · rw [← h2, hep e he h1]; exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr ⟨_, hN _ (by omega), rfl⟩)))
      refine .inr ⟨sA.code.toList ++ R, x', S1 ++ M ++ [.branch n], a0, d',
        by rw [hcD, hcC, hcB]; simp, hx', ⟨S1, M, n, rfl, hS', hM'⟩, .inr ha, nrPre, fun _ => ?_⟩
      rcases hM' with rfl | rfl | rfl | rfl | ⟨r, -, rfl⟩
      · rcases hM with h | ⟨r, h, -⟩ | ⟨r, h, -⟩ <;> simp at h
      all_goals simp [instrDefs]

end FinalTail

/-! ## `DefChains` -/

section Chains

open ShapeWebsProof KeyFinish OperandChains

variable {origin : Array (List Nat)}

/-- With no root labelled `[k]` defined in the block, `holdsClose` leaves `k` to no non-root. -/
theorem nonRoot_none {t : Trace} (hs : Single origin) {b : XBlock} {ins : RTL.instruction}
    (hget : PTree.get b.source t.source.fn_code = some ins) {k : Nat}
    (hk : k ∈ closedDefs ins)
    (hnone : ∀ y ∈ b.instructions, ∀ w ∈ instrDefs y, origin[w]? ≠ some [k])
    (H : Holds) {z : Nat} (hz : NonRoot origin z)
    (h : k ∈ (blockHolds (holdsStep origin) (holdsClose t origin) b H).getD z []) : False := by
  unfold blockHolds holdsClose at h
  rw [hget] at h
  obtain ⟨l, hl, hkl⟩ := mem_getD_map h
  have hz' : (origin[z]?.getD []).isEmpty = true := by
    cases hoz : origin[z]? with
    | none => rfl
    | some l' => rw [hz _ hoz]; rfl
  rw [hz'] at hkl
  simp only [ite_true, List.mem_filter, Bool.not_eq_true'] at hkl
  obtain ⟨-, hlost⟩ := hkl
  rw [Bool.eq_false_iff] at hlost
  apply hlost
  simp only [lostDefs, List.contains_eq_mem, decide_eq_true_eq]
  simp only [List.mem_filter, hk, true_and, Bool.not_eq_true', decide_eq_false_iff_not,
    List.mem_flatMap]
  rintro ⟨w, ⟨y, hy, hw⟩, hkw⟩
  rw [xtlDefs_eq] at hw
  have hw' : origin[w]? = some [k] := by
    cases how : origin[w]? with
    | none => simp [how] at hkw
    | some l' =>
        rw [how] at hkw
        rcases hs _ _ how with rfl | ⟨k', rfl⟩
        · simp at hkw
        · simp only [Option.getD_some, List.mem_singleton] at hkw; rw [hkw]
  exact hnone y hy w hw hw'

/-- A non-root holding `k` at the end of a block whose last definition of a root labelled `[k]`
is at or after `x` is defined at or after `x`. -/
theorem nonRoot_core {t : Trace} (hs : Single origin) {b : XBlock} {ins : RTL.instruction}
    (hget : PTree.get b.source t.source.fn_code = some ins) {k : Nat}
    (hk : k ∈ closedDefs ins) {pre post : List XInstruction} {x : XInstruction}
    (ho : b.instructions = pre ++ x :: post)
    (hpre : (∀ y ∈ x :: post, ∀ w ∈ instrDefs y, origin[w]? ≠ some [k]) →
      ∀ y ∈ pre, ∀ w ∈ instrDefs y, origin[w]? ≠ some [k])
    (hsp : ∀ p t w q, x :: post = p ++ .spill t w :: q → origin[w]? = some [k] →
      ∃ y ∈ p, t ∈ instrDefs y)
    (hpm : ParmovesOK b.instructions) (H : Holds) {z : Nat} (hz : NonRoot origin z)
    (h : k ∈ (blockHolds (holdsStep origin) (holdsClose t origin) b H).getD z []) :
    ∃ y ∈ x :: post, z ∈ instrDefs y := by
  rcases last_split (fun y => ∃ w ∈ instrDefs y, origin[w]? = some [k]) (x :: post)
    with hnone | ⟨p, y, q, hxp, hy, hq⟩
  · refine (nonRoot_none hs hget hk (fun y hy w hw hw' => ?_) H hz h).elim
    rw [ho] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hpre (fun y hy w hw hw' => hnone y hy ⟨w, hw, hw'⟩) y hy w hw hw'
    · exact hnone y hy ⟨w, hw, hw'⟩
  have h' := h
  unfold blockHolds holdsClose at h'
  rw [hget] at h'
  obtain ⟨l, hl, hkl⟩ := mem_getD_map h'
  have hz' : (origin[z]?.getD []).isEmpty = true := by
    cases hoz : origin[z]? with
    | none => rfl
    | some l' => rw [hz _ hoz]; rfl
  rw [hz'] at hkl
  simp only [ite_true, List.mem_filter, Bool.not_eq_true'] at hkl
  obtain ⟨hkl, -⟩ := hkl
  subst hl
  rw [ho] at hkl hpm
  exact holds_block hs hxp hy (fun y' hy' w hw hw' => hq y' hy' ⟨w, hw, hw'⟩)
    (fun t' w hyw => by
      subst hyw
      obtain ⟨w', hw', hwk⟩ := hy
      simp only [instrDefs, List.mem_singleton] at hw'
      subst hw'
      exact hsp p t' w' q hxp hwk) hpm H z hz hkl

theorem closedDefs_res {ins : RTL.instruction} {res : reg}
    (hk : ShapeKeys.Covered ins ∨ CallPremises.CallLike ins) (hr : KeyTraceProof.resKey ins = some res) :
    regKey res ∈ closedDefs ins := by
  have hsm : selfMove ins = false := by
    cases ins <;> simp_all [selfMove, KeyTraceProof.resKey]
    rename_i op args _ _
    cases hk with
    | inl h => simp [ShapeKeys.Covered] at h; simp [h]
    | inr h => simp [CallPremises.CallLike] at h
  simp only [closedDefs, hsm, Bool.false_eq_true, ↓reduceIte]
  rw [← resKey_eq, hr]
  simp

/-- **`DefChains`**: a variable live after a block holding the RTL result's key received it along
moves from the core's destination. -/
theorem defChains (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    KeyFinish.DefChains cfg context f := by
  intro t origin ht hor i b hb hi ins hget hcov hsimple z hzl k hk hkres
  cases hr : KeyTraceProof.resKey ins with
  | none => rw [hr] at hkres; cases hkres
  | some res =>
  rw [hr] at hkres
  simp only [Option.map_some, Option.some.injEq] at hkres
  subst hkres
  obtain ⟨types, I, tk, tk', code, htypes, hsplit, hX, hL0, hik, -, hBI, hpre1, hmk, -, -, hN0,
    hrel⟩ := final_block ht hb hi hget
  obtain ⟨owner, ho, hg⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  have labels := rangeOrigins_labels ho hg hor (trace_keys ht)
  have hs : Single origin := fun r l hl => (labels r l hl).imp id fun ⟨k, h, _⟩ => ⟨k, h⟩
  have hP : Prefix tk.variables tk'.variables := by
    have := g_makeBlock tk.variables cfg f.fn_sig types t.ranges (entryOf t.ranges i) ins
    unfold Pres at this
    exact (this tk ⟨hBI, Prefix.refl _⟩ code tk' hmk).2
  let v := defV t.ranges (entryOf t.ranges i) res
  let NR : Nat → Prop := fun w => owner w = none
  have hresd : res ∈ (RTL.instr_defs ins).toList := by rw [← resKey_eq, hr]; simp
  have hownv : owner v = some (regKey res) := owner_defV ho (makeBlock_defs hmk res hresd)
  have hvNR : ¬ NR v := fun h => by simp only [NR] at h; rw [hownv] at h; cases h
  have nr_of : ∀ w, NR w → NonRoot origin w := fun w hw l hl => by
    rcases labels w l hl with h | ⟨k, rfl, hk, -⟩
    · exact h
    · simp only [NR] at hw; rw [hw] at hk; cases hk
  have nr_lab : ∀ w, NR w → origin[w]? ≠ some [regKey res] := fun w hw e => by
    cases nr_of w hw _ e
  -- the block's tail
  obtain ⟨A, x0, a0, n, hcode, hc, hA, ha⟩ := makeBlock_core hBI hmk hcov hr
  have ha' : a0 = v ∨ NR a0 := ha.imp id (owner_none_of_Gs ho hpre1 hP)
  obtain ⟨A', T', heq, hA', hT, hlive⟩ := dce_core (NR := NR) t.initial (n := n) (A0 := A) hc ha'
    (t.initialLiveness.after[i]?.getD {})
  rw [hcode, heq] at hrel
  have hA'' : ∀ y ∈ A', ∀ w ∈ instrDefs y, NR w := by
    intro y hy w hw
    obtain ⟨x, hx, hwx⟩ := hA' y hy w hw
    exact owner_none_of_Gs ho hpre1 hP (hA x hx w hwx)
  have hfin := tail_final (N := t.ranges.parents.size) (fun w hw => ho.fresh w hw) hvNR hA'' hT hrel
  -- the root case: a live root labelled with the result is `v`, live in the initial round
  have hroot : ∀ z, z ∈ t.liveness.after[i]?.getD {} → origin[z]? = some [regKey res] →
      z = v ∧ (t.initialLiveness.after[i]?.getD {}).contains z = true := by
    intro z hz hoz
    have hown : owner z = some (regKey res) := by
      rcases labels z _ hoz with h | ⟨k, hk, ho', -⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at hk; rw [hk]; exact ho'
    have hlt : z < t.ranges.parents.size := Nat.lt_of_not_le fun hge => by
      rw [ho.fresh z hge] at hown; cases hown
    have hx0 := (SpillLiveness.trace_live_original ht i z (by omega)).2 hz
    have hwt := Backend.RTLtyping.type_function_correct cfg f _ htypes
    have hpred0 := SlotSeparation.trace_predWF ht
    obtain ⟨hpost0, -, -⟩ := LivenessSound.trace_liveness cfg context f t ht hpred0
    have hcl := cfgClosed_of_wt cfg f _ hwt
    obtain ⟨j, hj, hjz⟩ := (live_roots hX hsplit hL0 hpost0 hcl ho i hik z (regKey res) hown).2 hx0
    obtain ⟨e, -, -, hsr⟩ := splitLiveRanges_unfold hsplit
    have hst := SplitStable.splitRanges_stable f types I (compactIndices I) e
    rw [hsr] at hst
    obtain ⟨d, hd⟩ : ∃ d, (entryOf t.ranges i).definitions[regKey res]? = some d :=
      Option.isSome_iff_exists.1 (by
        rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact makeBlock_defs hmk res hresd)
    have := (hst.2.1 i).2.2.1 (regKey res) d j hd hj
    refine ⟨?_, Std.TreeSet.mem_iff_contains.1 hx0⟩
    simp only [v, defV, hd, Option.getD_some]
    rw [this, hjz]
  have hsrc : t.source = f := (trace_parts ht).choose_spec.choose_spec.2.2.2.2
  have hget' : PTree.get b.source t.source.fn_code = some ins := by rw [hsrc]; exact hget
  have hkc := closedDefs_res hcov hr
  have hpm := trace_parmovesOK ht hb
  have hpred : LivenessSound.PredWF t.function := LivenessSound.predWF_of_sameCFG
    (LivenessSound.trace_liveness cfg context f t ht (SlotSeparation.trace_predWF ht)).2.2
    (SlotSeparation.trace_predWF ht)
  -- what the core decomposition gives
  have conclude : ∀ (pre post : List XInstruction) (x : XInstruction) (a0 d' : Nat),
      b.instructions = pre ++ x :: post → coreDest x = some d' → PostF NR v a0 d' post →
      (a0 = v ∨ NR a0) → z ∈ d' :: post.flatMap instrDefs →
      ∃ pre x post, b.instructions = pre ++ x :: post ∧ coreDest x = some (post.foldr ShapeKeys.flowSrc z) ∧
        ∀ y ∈ post, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n := by
    intro pre post x a0 d' ho hx hpf ha hz
    obtain ⟨hok, -, -⟩ := postF_ok hpf ha
    have hch := copyOK_chain post [d'] [] hok (fun w hw => by simp at hw; subst hw; rfl) z
      (by simpa using hz)
    refine ⟨pre, x, post, ho, ?_, copyOK_mvb post _ hok⟩
    have : post.foldr ShapeKeys.flowSrc z = d' := by simpa [chain] using hch
    rw [this]; exact hx
  unfold holdsOf at hk
  split at hk
  · -- a range root
    rename_i key rest hoz
    have hoz' : origin[z]? = some [regKey res] := by
      rcases hs z _ hoz with h | ⟨k', h⟩
      · cases h
      · rw [h] at hk; simp only [List.mem_singleton] at hk; rw [hoz, h, hk]
    obtain ⟨hzv, hz0⟩ := hroot z hzl hoz'
    rcases hfin with ⟨-, hnone⟩ | ⟨pre, x, post, a0', d', ho', hx, hpf, ha0, -, hvT⟩
    · obtain ⟨y, hy, hvy⟩ := hlive (hzv ▸ hz0)
      exact (hnone ⟨y, hy, hvy⟩).elim
    · obtain ⟨y, hy, hvy⟩ := hlive (hzv ▸ hz0)
      exact conclude pre post x a0' d' ho' hx hpf ha0 (hzv ▸ hvT ⟨y, hy, hvy⟩)
  · -- a non-root
    rename_i hnr
    have hz' : NonRoot origin z := fun l hl => by
      cases l with
      | nil => rfl
      | cons a l => exact absurd hl (hnr a l)
    have hk' : regKey res ∈ ((holdsAtBlocks t origin).2[i]?.getD {}).getD z [] := hk
    rcases AnnotationEdges.holdsAtBlocks_close t origin hpred i b hb with he | he | he
    · rw [he] at hk'; simp at hk'
    all_goals
      rw [he] at hk'
      rcases hfin with ⟨hall, -⟩ | ⟨pre, x, post, a0', d', ho', hx, hpf, ha0, hpre, -⟩
      · exact (nonRoot_none hs hget' hkc (fun y hy w hw => nr_lab w (hall y hy w hw)) _ hz' hk').elim
      · obtain ⟨hok, ha0m, hdefs⟩ := postF_ok hpf ha0
        have hnv : ∀ y ∈ x :: post, ∀ w ∈ instrDefs y, w ∈ d' :: post.flatMap instrDefs := by
          intro y hy w hw
          rcases List.mem_cons.1 hy with rfl | hy
          · rw [defs_of_coreDest hx] at hw; simp at hw; simp [hw]
          · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨y, hy, hw⟩)
        have hpre' : (∀ y ∈ x :: post, ∀ w ∈ instrDefs y, origin[w]? ≠ some [regKey res]) →
            ∀ y ∈ pre, ∀ w ∈ instrDefs y, origin[w]? ≠ some [regKey res] := by
          intro hnone y hy w hw
          rcases hpre y hy w hw with h | rfl
          · exact nr_lab w h
          · rcases List.mem_cons.1 ha0m with h | h
            · exact hnone x (List.mem_cons_self ..) _ (by rw [defs_of_coreDest hx, h]; simp)
            · obtain ⟨y', hy', hw'⟩ := List.mem_flatMap.1 h
              exact hnone y' (List.mem_cons_of_mem _ hy') _ hw'
        have hsp : ∀ p t' w q, x :: post = p ++ .spill t' w :: q →
            origin[w]? = some [regKey res] → ∃ y ∈ p, t' ∈ instrDefs y := by
          intro p t' w q hxp _
          cases p with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hxp
              rw [hxp.1] at hx; simp [coreDest] at hx
          | cons y p =>
              simp only [List.cons_append, List.cons.injEq] at hxp
              obtain ⟨rfl, hpost⟩ := hxp
              rcases copyOK_spill p hok hpost with h | ⟨y', hy', ht'⟩
              · simp at h; subst h
                exact ⟨x, List.mem_cons_self .., by rw [defs_of_coreDest hx]; simp⟩
              · exact ⟨y', List.mem_cons_of_mem _ hy', ht'⟩
        obtain ⟨y, hy, hzy⟩ := nonRoot_core hs hget' hkc ho' hpre' hsp hpm _ hz' hk'
        exact conclude pre post x a0' d' ho' hx hpf ha0 (hnv y hy z hzy)

end Chains

end CompCert4Lean.Allocator.Complete.KeyFinishProof
