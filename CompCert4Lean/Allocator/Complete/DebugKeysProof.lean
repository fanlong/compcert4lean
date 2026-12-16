import CompCert4Lean.Allocator.Complete.CallKeysProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.KeyFinishLive
import CompCert4Lean.Allocator.Complete.EntryBlockProof
import CompCert4Lean.Allocator.Complete.EntryLiveRoots
import CompCert4Lean.Allocator.Complete.XTLBuildWF
import CompCert4Lean.Allocator.Complete.DebugLiveProof
import CompCert4Lean.Allocator.Complete.ElimOperandsProof

set_option autoImplicit false

/-!
# Debug annotations keep their keys (`KeyFinish.DebugKeys`)

The kept operands of a final-round debug annotation match its RTL operands greedily, as the
validator's `add_equations_debug_args` pairs them:

* `debugMatch_keep`: `keepDebugArguments` keeps an operand only if no operand dropped since the
  last kept one may match its shape (`debugShapesMayMatch`), and an RTL operand whose shape fits
  (`shapeFits`) may match, so every skipped RTL operand fails to fit;
* the keys at the annotation are the keys at the start of the block, where the root of each
  operand holds its RTL register (`ElimOperandsProof.origin_key`);
* the kept operands are live at the annotation (`DebugLiveProof.debugLive`).
-/

namespace CompCert4Lean.Allocator.Complete.DebugKeysProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete KeyFinish CallPremises
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-! ## The greedy matching -/

section Match

variable {env : regenv} {K : Nat → List Nat} {L : IndexSet}

/-- An RTL operand whose shape fits may match the XTL operand built from it. -/
theorem mayMatch_of_fits (u : reg → Nat) :
    ∀ (a : builtin_arg reg) (x : builtin_arg Nat), shapeFits env a x = true →
      debugShapesMayMatch (map_builtin_arg u a) x = true := by
  intro a x h
  cases a <;> cases x <;> simp_all [shapeFits, debugShapesMayMatch, map_builtin_arg]

/-- Skipping RTL operands that do not fit the next kept operand. -/
theorem skips {x : builtin_arg Nat} {xs : List (builtin_arg Nat)} :
    ∀ (P A : List (builtin_arg reg)), (∀ p ∈ P, shapeFits env p x = false) →
      DebugMatch env K L A (x :: xs) → DebugMatch env K L (P ++ A) (x :: xs)
  | [], _, _, h => h
  | p :: P, A, hP, h =>
      .skip (hP p List.mem_cons_self) (skips P A (fun q hq => hP q (List.mem_cons_of_mem _ hq)) h)

/-- An operand built by `u` matches when every leaf's root is live and holds its register. -/
theorem argMatch_use (u : reg → Nat) :
    ∀ (a : builtin_arg reg), (∀ r ∈ params_of_builtin_arg a, u r ∈ L ∧ regKey r ∈ K (u r)) →
      ArgMatch K L a (map_builtin_arg u a)
  | .BA r, h => .ba (h r (by simp [params_of_builtin_arg])).1 (h r (by simp [params_of_builtin_arg])).2
  | .BA_int n, _ => .int n
  | .BA_long n, _ => .long n
  | .BA_float x, _ => .float x
  | .BA_single x, _ => .single x
  | .BA_loadstack c o, _ => .loadstack c o
  | .BA_addrstack o, _ => .addrstack o
  | .BA_loadglobal c id o, _ => .loadglobal c id o
  | .BA_addrglobal id o, _ => .addrglobal id o
  | .BA_splitlong a b, h =>
      .splitlong (argMatch_use u a fun r hr => h r (by simp [params_of_builtin_arg, hr]))
        (argMatch_use u b fun r hr => h r (by simp [params_of_builtin_arg, hr]))
  | .BA_addptr a b, h =>
      .addptr (argMatch_use u a fun r hr => h r (by simp [params_of_builtin_arg, hr]))
        (argMatch_use u b fun r hr => h r (by simp [params_of_builtin_arg, hr]))

theorem go_match (u : reg → Nat) (keep : builtin_arg Nat → Bool) :
    ∀ (A P : List (builtin_arg reg)) (dropped : List (builtin_arg Nat)),
      (∀ a ∈ A, ∀ r ∈ params_of_builtin_arg a, regKey r ∈ K (u r)) →
      (∀ p ∈ P, map_builtin_arg u p ∈ dropped) →
      (∀ v ∈ params_of_builtin_args (keepDebugArguments.go keep dropped (A.map (map_builtin_arg u))),
        v ∈ L) →
      DebugMatch env K L (P ++ A) (keepDebugArguments.go keep dropped (A.map (map_builtin_arg u)))
  | [], P, d, _, _, _ => by
      simpa [keepDebugArguments.go] using DebugMatch.done (env := env) (K := K) (L := L) P
  | a :: A, P, d, hk, hP, hL => by
      simp only [List.map_cons, keepDebugArguments.go] at hL ⊢
      split
      · rename_i hc
        simp only [hc, ↓reduceIte] at hL
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        have hL1 : ∀ v ∈ params_of_builtin_arg (map_builtin_arg u a), v ∈ L := fun v hv =>
          hL v (by simp only [params_of_builtin_args, List.foldr_cons]; exact List.mem_append_left _ hv)
        have hL2 : ∀ v ∈ params_of_builtin_args
            (keepDebugArguments.go keep [] (A.map (map_builtin_arg u))), v ∈ L := fun v hv =>
          hL v (by
            simp only [params_of_builtin_args, List.foldr_cons] at hv ⊢
            exact List.mem_append_right _ hv)
        refine skips P (a :: A) (fun p hp => ?_) (.keep (argMatch_use u a fun r hr =>
          ⟨hL1 _ (by rw [params_of_map_builtin_arg]; exact List.mem_map_of_mem hr),
           hk a List.mem_cons_self r hr⟩) ?_)
        · have h1 := hc.2 _ (hP p hp)
          cases hf : shapeFits env p (map_builtin_arg u a)
          · rfl
          · rw [mayMatch_of_fits u p _ hf] at h1; cases h1
        · simpa using go_match u keep A [] [] (fun a' ha => hk a' (List.mem_cons_of_mem _ ha))
            (by simp) hL2
      · rename_i hc
        simp only [hc] at hL
        have := go_match u keep A (P ++ [a]) (map_builtin_arg u a :: d)
          (fun a' ha => hk a' (List.mem_cons_of_mem _ ha)) (by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact List.mem_cons_of_mem _ (hP p hp)
          · rw [List.mem_singleton.1 hp]; exact List.mem_cons_self) hL
        simpa using this

/-- **The greedy matching** of `keepDebugArguments` over operands built by `u`. -/
theorem debugMatch_keep (u : reg → Nat) (keep : builtin_arg Nat → Bool)
    (A : List (builtin_arg reg))
    (hk : ∀ a ∈ A, ∀ r ∈ params_of_builtin_arg a, regKey r ∈ K (u r))
    (hL : ∀ v ∈ params_of_builtin_args (keepDebugArguments keep (A.map (map_builtin_arg u))), v ∈ L) :
    DebugMatch env K L A (keepDebugArguments keep (A.map (map_builtin_arg u))) := by
  unfold keepDebugArguments at hL ⊢
  simpa using go_match u keep A [] [] hk (by simp) hL

end Match

/-! ## The built block of a debug annotation -/

section Build

open EntryBlockProof EntryLiveRoots

theorem constrainArg_nil : ∀ a : builtin_arg Nat, constrainBuiltinArg a [] = (a, [])
  | .BA_splitlong a b => by simp [constrainBuiltinArg, constrainArg_nil a, constrainArg_nil b]
  | .BA_addptr a b => by simp [constrainBuiltinArg, constrainArg_nil a, constrainArg_nil b]
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack .. | .BA_addrstack _
  | .BA_loadglobal .. | .BA_addrglobal .. => by simp [constrainBuiltinArg]

theorem constrainArgs_nil : ∀ as : List (builtin_arg Nat), constrainBuiltinArgs as [] = (as, [])
  | [] => rfl
  | a :: as => by simp [constrainBuiltinArgs, constrainArg_nil a, constrainArgs_nil as]

theorem constrainRes_nil : ∀ r : builtin_res Nat, constrainBuiltinResult r [] = (r, [])
  | .BR_splitlong a b => by simp [constrainBuiltinResult, constrainRes_nil a, constrainRes_nil b]
  | .BR _ | .BR_none => by simp [constrainBuiltinResult]

theorem zip_self_eq : ∀ (l : List Nat) (p : Nat × Nat), p ∈ l.zip l → p.1 = p.2
  | [], _, h => by cases h
  | x :: l, p, h => by
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact zip_self_eq l p h

theorem moveList_self (l : List Nat) : moveList l l = .ok [] := by
  simp only [moveList, beq_self_eq_true]
  have : ((l.zip l).filterMap fun (p : Nat × Nat) =>
      if (p.1 == p.2) = true then none else some (XInstruction.move p.1 p.2)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    simp [zip_self_eq l p hp]
  simp only [this]; rfl

/-- `makeBlock` builds a debug annotation and the branch, with no moves. -/
theorem makeBlock_debug {cfg : CompilerConfig} {sg : signature} {types : regenv}
    {R : RangeState} {info : RangeInfo} {s s' : BuildState} {code : List XInstruction}
    {k : Foundation.Numbers.Rocq.Coq.positive} {tx : ident} {ty : List typ}
    {rargs : List (builtin_arg reg)} {rres : builtin_res reg} {succ : RTL.node}
    (h : (makeBlock cfg sg types R info (.Ibuiltin (.EF_debug k tx ty) rargs rres succ)).run s =
      .ok (code, s')) :
    code = [.builtin (.EF_debug k tx ty) (rargs.map (map_builtin_arg (useV R info)))
        (map_builtin_res (defV R info) rres), .branch succ] ∧
      ∀ r ∈ params_of_builtin_args rargs, info.before.contains (regKey r) = true := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  obtain ⟨c1, s1, h1, h2⟩ := run_bind h
  obtain ⟨hm1, rfl⟩ := run_liftM' h1
  obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
  obtain ⟨hm2, rfl⟩ := run_liftM' h3
  obtain ⟨rfl, rfl⟩ := run_pure h4
  simp only [builtinConstraints, constrainArgs_nil, constrainRes_nil, moveList_self,
    Except.ok.injEq] at hm1 hm2
  subst hm1 hm2
  refine ⟨by simp only [builtinConstraints, constrainArgs_nil, constrainRes_nil, List.nil_append]; rfl, fun r hr => ?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  exact hchk.1 r (by simpa [RTL.instr_uses] using hr)

end Build

/-! ## The final block of a debug annotation -/

section Spill

open CompCert4Lean.Allocator.Complete.OperandChainsProof (run_bind run_modify run_emit run_forM_kill run_saveBuiltin run_forM_emit
  forM_run_cons)
open CompCert4Lean.Allocator.Complete.ShapeMatching (xtok)

theorem si_debug {sp : IndexSet} {age : Nat} {k : Foundation.Numbers.Rocq.Coq.positive} {tx : ident}
    {ty : List typ} {xa : List (builtin_arg Nat)} {r : builtin_res Nat} {s s' : SpillState}
    (h : (spillInstruction sp age (.builtin (.EF_debug k tx ty) xa r)).run s = .ok ((), s')) :
    ∃ r' after, s'.code.toList = s.code.toList ++ .builtin (.EF_debug k tx ty) xa r' :: after ∧
      ∀ z ∈ after, xtok z = .mv := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have e1 := run_modify h1
  obtain ⟨_, s2, h2, h⟩ := run_bind h
  obtain ⟨c2, -, -⟩ := run_forM_kill _ h2
  obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
  obtain ⟨c3, -, hm⟩ := run_saveBuiltin r h3
  obtain ⟨_, s4, h4, h⟩ := run_bind h
  have e4 := run_emit h4
  obtain ⟨c5, -⟩ := run_forM_emit after h
  refine ⟨r', after, ?_, hm⟩
  rw [c5, e4, c3, c2, e1]
  simp

theorem step_debug {sp : IndexSet} {age : Nat} {b : Bool} {k : Foundation.Numbers.Rocq.Coq.positive}
    {tx : ident} {ty : List typ} {xa : List (builtin_arg Nat)} {r : builtin_res Nat}
    {s s' : SpillState}
    (h : (spillStep sp age b (.builtin (.EF_debug k tx ty) xa r)).run s = .ok ((), s')) :
    ∃ r' after, s'.code.toList = s.code.toList ++ .builtin (.EF_debug k tx ty) xa r' :: after ∧
      ∀ z ∈ after, xtok z = .mv := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  obtain ⟨r', after, hc, hm⟩ := si_debug h1
  refine ⟨r', after, ?_, hm⟩
  cases b <;> simpa using hc

theorem step_branch {sp : IndexSet} {age : Nat} {b : Bool} {sc : RTL.node} {s s' : SpillState}
    (h : (spillStep sp age b (.branch sc)).run s = .ok ((), s')) :
    s'.code.toList = s.code.toList ++ [.branch sc] := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  unfold spillInstruction at h1
  obtain ⟨_, s2, h2, h1⟩ := run_bind h1
  have e2 := run_modify h2
  have e3 := run_emit h1
  cases b <;> simp [e3, e2]

/-- The spill run of a built debug block: the annotation keeps its operands and comes first. -/
theorem spill_debug {sp : IndexSet} {age : Nat} {b : Bool} {k : Foundation.Numbers.Rocq.Coq.positive}
    {tx : ident} {ty : List typ} {xa : List (builtin_arg Nat)} {r : builtin_res Nat} {sc : RTL.node}
    {s s' : SpillState}
    (h : ([XInstruction.builtin (.EF_debug k tx ty) xa r, .branch sc].forM (spillStep sp age b)).run s =
      .ok ((), s')) :
    ∃ r' after, s'.code.toList = s.code.toList ++ .builtin (.EF_debug k tx ty) xa r' :: (after ++ [.branch sc]) ∧
      ∀ z ∈ after, xtok z = .mv := by
  obtain ⟨s1, h1, h⟩ := forM_run_cons h
  obtain ⟨s2, h2, h⟩ := forM_run_cons h
  obtain ⟨-, rfl⟩ := EntryBlockProof.run_pure h
  obtain ⟨r', after, hc, hm⟩ := step_debug h1
  refine ⟨r', after, ?_, hm⟩
  rw [step_branch h2, hc]
  simp

end Spill

/-! ## Assembly -/

section Assembly

open CompCert4Lean.Allocator.Complete.ShapeMatching (xtok)
open CompCert4Lean.Allocator.Complete.KeyTraceProof (keys rawKeys)
open CompCert4Lean.Allocator.Complete.EntryLiveRoots (useV defV)
open CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Allocator.Complete.LivenessSound (eliminateBlock)

theorem mem_params_args {α : Type} {a : builtin_arg α} {r : α} (hr : r ∈ params_of_builtin_arg a) :
    ∀ {as : List (builtin_arg α)}, a ∈ as → r ∈ params_of_builtin_args as
  | [], h => by cases h
  | b :: as, h => by
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at h ⊢
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl hr
      · exact .inr (by simpa [params_of_builtin_args] using mem_params_args hr h)

/-- The keys at the start of a non-empty block. -/
theorem keys_zero (cfg : CompilerConfig) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (hne : xs ≠ []) :
    keys cfg t origin ins i xs 0 = holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) := by
  have h0 : (0 = xs.length) = False := by
    apply propext; constructor
    · intro h; exact hne (List.length_eq_zero_iff.1 h.symm)
    · intro h; exact h.elim
  simp [keys, rawKeys, h0]

/-- The root a block's range map gives a used register holds the register's key. -/
theorem key_useV {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} {origin : Array (List Nat)} (ht : allocateTrace cfg context f = .ok t)
    (ho : rangeOrigins t = .ok origin) {i : Nat} {r : reg}
    (hc : (entryOf t.ranges i).before.contains (regKey r) = true) (H : Holds) :
    regKey r ∈ holdsOf origin H (useV t.ranges (entryOf t.ranges i) r) := by
  cases he : t.ranges.entries[i]? with
  | none =>
      simp [entryOf, he] at hc
  | some e =>
      have hent : entryOf t.ranges i = e := by simp [entryOf, he]
      rw [hent] at hc ⊢
      obtain ⟨idx, hidx⟩ : ∃ idx, e.before[regKey r]? = some idx := Option.isSome_iff_exists.1
        (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact hc)
      have hm : e.before ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
          [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList := by
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, ?_, by simp⟩)
        exact Array.mem_toList_iff.2 (Array.mem_of_getElem? he)
      have hk := ElimOperandsProof.origin_key ht ho hm hidx
      have hu : useV t.ranges e r = rangeRoot t.ranges.parents idx := by simp [useV, hidx]
      rw [hu]
      exact root_holds (fun h => by rw [h] at hk; cases hk) hk

/-- **`DebugKeys`.** -/
theorem debugKeys (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : DebugKeys cfg context f env := by
  intro t origin ht ho i b hb hi ins hget _ _ pre x post hxs ef xargs xres hx ef' args res sc hins
    hdbg
  cases ef' <;> simp only [isDebug, Bool.false_eq_true] at hdbg
  rename_i kd tx ty
  subst hins
  obtain ⟨types, I, tk, tk', code, -, -, -, -, -, -, -, -, hmk, -, hcode, -, hcase⟩ :=
    KeyFinishProof.final_block ht hb hi hget
  obtain ⟨rfl, hbefore⟩ := makeBlock_debug hmk
  -- dead-code elimination keeps the annotation (with fewer operands) and the branch
  obtain ⟨kf, helim⟩ : ∃ kf, eliminateBlock t.initial [.builtin (.EF_debug kd tx ty)
      (args.map (map_builtin_arg (useV t.ranges (entryOf t.ranges i)))) (map_builtin_res (defV t.ranges (entryOf t.ranges i)) res),
      .branch sc] (t.initialLiveness.after[i]?.getD {}) = [.builtin (.EF_debug kd tx ty) (keepDebugArguments kf (args.map (map_builtin_arg (useV t.ranges (entryOf t.ranges i)))))
      (map_builtin_res (defV t.ranges (entryOf t.ranges i)) res), .branch sc] := by
    refine ⟨fun argument => (params_of_builtin_arg argument).all
      (setRemove (params_of_builtin_res (map_builtin_res (defV t.ranges (entryOf t.ranges i)) res))
        (liveBefore t.initial (.branch sc) (t.initialLiveness.after[i]?.getD {}))).contains, ?_⟩
    simp only [KeyFinishProof.elimBlock_cons, eliminateInstruction, List.foldr_cons, List.foldr_nil,
      List.cons_append, List.nil_append]
    simp [eliminateBlock]
  -- the final block starts with it
  obtain ⟨r', rest, hbi, hrest⟩ : ∃ r' rest, b.instructions =
      .builtin (.EF_debug kd tx ty) (keepDebugArguments kf (args.map (map_builtin_arg (useV t.ranges (entryOf t.ranges i))))) r' :: rest ∧
      ∀ z ∈ rest, ∀ e a w, z ≠ .builtin e a w := by
    rcases hcase with h | ⟨s0, s1, sp, age, iso, -, hs0, hrun, h⟩
    · rw [helim] at h
      refine ⟨_, _, h, fun z hz e a w he => ?_⟩
      simp only [List.mem_singleton] at hz
      rw [hz] at he; cases he
    · rw [helim] at hrun
      obtain ⟨r', after, hc, hm⟩ := spill_debug hrun
      rw [hs0] at hc
      refine ⟨r', after ++ [.branch sc], by rw [h, hc]; simp, fun z hz e a w he => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · have := hm z hz; rw [he] at this; cases this
      · simp only [List.mem_singleton] at hz; rw [hz] at he; cases he
  have hpre : pre = [] := by
    cases pre with
    | nil => rfl
    | cons p pre =>
        rw [hbi, hx] at hxs
        simp only [List.cons_append, List.cons.injEq] at hxs
        exact (hrest _ (hxs.2 ▸ List.mem_append_right _ List.mem_cons_self) _ _ _ rfl).elim
  subst hpre
  have hxs0 := hxs
  rw [hbi, hx] at hxs
  simp only [List.nil_append, List.cons.injEq, XInstruction.builtin.injEq] at hxs
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hxs
  -- the operands are live, and their roots hold their registers
  obtain ⟨bI, hbI, hbIc⟩ : ∃ bI, t.initial.blocks[i]? = some bI ∧ bI.instructions = _ := by
    cases h : t.initial.blocks[i]? with
    | none => rw [h] at hcode; cases hcode
    | some bI => exact ⟨bI, rfl, by simpa [h] using hcode⟩
  have hlive := DebugLiveProof.debugLive cfg context f t ht i b hb hi [] x post
    hxs0 kd tx ty _ _ hx ⟨bI, args.map (map_builtin_arg (useV t.ranges (entryOf t.ranges i))), _, sc, hbI, hbIc⟩
  rw [hbi] at hlive ⊢
  simp only [List.length_nil] at hlive ⊢
  rw [keys_zero cfg t origin _ i _ (List.cons_ne_nil _ _)]
  refine debugMatch_keep (useV t.ranges (entryOf t.ranges i)) kf args (fun a ha r hr => key_useV ht ho (hbefore r (mem_params_args hr ha)) _) ?_
  intro v hv
  exact hlive v hv

end Assembly

end CompCert4Lean.Allocator.Complete.DebugKeysProof
