import CompCert4Lean.Allocator.Complete.CallKeysProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.SpillPreserve
import CompCert4Lean.Allocator.Complete.EntryBlockProof
import CompCert4Lean.Allocator.Complete.EntryLiveRoots

set_option autoImplicit false

/-!
# The call shapes of the final round (`KeyFinish.CallShapes`)

`callShapes`: the core of a call, tail-call or builtin block of the final round has its RTL
instruction's shape. `makeBlock` builds it so; dead-code elimination keeps calls and builtins
(debug annotations lose operands only); spilling renames variables only (`shape`).
-/

namespace CompCert4Lean.Allocator.Complete.CallShapesProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete KeyFinish CallPremises SpillPreserve XTLFixed
open CompCert4Lean.Config (CompilerConfig)

/-! ## Instructions without a call shape -/

/-- Calls, tail calls and builtins. -/
def IsCallX : XInstruction → Prop
  | .call .. | .tailcall .. | .builtin .. => True
  | _ => False

theorem callShape_of_not {ins : RTL.instruction} {y : XInstruction} (h : ¬ IsCallX y) :
    CallShape ins y := by
  cases y <;> simp only [IsCallX, not_true_eq_false] at h <;> cases ins <;> trivial

theorem callShape_nonCall {ins : RTL.instruction} (h : ¬ CallLike ins) (y : XInstruction) :
    CallShape ins y := by
  cases ins <;> simp only [CallLike, not_true_eq_false] at h <;> cases y <;> trivial

theorem helpers (ins : RTL.instruction) : Helpers (CallShape ins) :=
  fun _ _ => ⟨callShape_of_not id, callShape_of_not id, callShape_of_not id⟩

/-! ## Shapes up to renaming -/

def tgtZ : Sum Nat ident → Sum Nat ident
  | .inl _ => .inl 0
  | .inr id => .inr id

def argZ (a : builtin_arg Nat) : builtin_arg Nat := map_builtin_arg (fun _ => 0) a

def resZ (r : builtin_res Nat) : builtin_res Nat := map_builtin_res (fun _ => 0) r

/-- An instruction up to the variables spilling renames; finer than `SpillPreserve.erase` on
calls, tail calls and builtins. -/
def shape : XInstruction → XInstruction
  | .call sg tgt args res => .call sg (tgtZ tgt) args res
  | .tailcall sg tgt args => .tailcall sg (tgtZ tgt) args
  | .builtin e args res => .builtin e (args.map argZ) (resZ res)
  | x => erase x

theorem shape_of_erase {x y : XInstruction} (hx : ¬ IsCallX x) (h : erase y = erase x) :
    shape y = shape x := by
  cases x <;> simp only [IsCallX, not_true_eq_false] at hx <;> cases y <;>
    simp_all [erase, shape]

theorem map_map_arg {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ a : builtin_arg α, map_builtin_arg g (map_builtin_arg f a) = map_builtin_arg (g ∘ f) a := by
  intro a
  induction a <;> simp_all [map_builtin_arg]

theorem eraseArg_of_argZ {a b : builtin_arg Nat} (h : argZ a = argZ b) : eraseArg a = eraseArg b := by
  have ha : eraseArg a = map_builtin_arg (fun _ => ()) (argZ a) := by
    unfold eraseArg argZ; rw [map_map_arg]
  have hb : eraseArg b = map_builtin_arg (fun _ => ()) (argZ b) := by
    unfold eraseArg argZ; rw [map_map_arg]
  rw [ha, hb, h]

theorem eraseArgs_of_argZ {as bs : List (builtin_arg Nat)} (h : as.map argZ = bs.map argZ) :
    as.map eraseArg = bs.map eraseArg := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h ⊢
          exact ⟨eraseArg_of_argZ h.1, ih h.2⟩

theorem resShape_of_resZ {r : builtin_res reg} {a b : builtin_res Nat} (h : resZ a = resZ b)
    (hr : ResShape r b) : ResShape r a := by
  cases r <;> cases a <;> cases b <;> simp_all [ResShape, resZ, map_builtin_res]

theorem tgtShape_of_tgtZ {ros : Sum reg ident} {a b : Sum Nat ident} (h : tgtZ a = tgtZ b)
    (hr : TgtShape ros b) : TgtShape ros a := by
  cases ros <;> cases a <;> cases b <;> simp_all [TgtShape, tgtZ]

theorem callShape_of_shape {ins : RTL.instruction} {x y : XInstruction} (h : shape y = shape x)
    (hx : CallShape ins x) : CallShape ins y := by
  by_cases hy : IsCallX y
  · cases y <;> simp only [IsCallX] at hy <;> cases x <;>
      simp only [shape, erase, reduceCtorEq, XInstruction.call.injEq, XInstruction.tailcall.injEq,
        XInstruction.builtin.injEq] at h
    · obtain ⟨rfl, ht, rfl, rfl⟩ := h
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, hx.2.1, tgtShape_of_tgtZ ht hx.2.2⟩
    · obtain ⟨rfl, ht, rfl⟩ := h
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, tgtShape_of_tgtZ ht hx.2⟩
    · obtain ⟨rfl, ha, hr⟩ := h
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, resShape_of_resZ hr hx.2.1, fun hd => (eraseArgs_of_argZ ha).symm ▸ hx.2.2 hd⟩
  · exact callShape_of_not hy

/-! ## Spilling keeps shapes -/

theorem retA_and {α : Type} {m : SpillM α} {R1 R2 : α → Prop} (h1 : RetA m R1) (h2 : RetA m R2) :
    RetA m fun a => R1 a ∧ R2 a := fun s a s' h => ⟨h1 s a s' h, h2 s a s' h⟩

theorem retA_reloadBuiltin (sp : IndexSet) :
    ∀ a, RetA (reloadBuiltin sp a) (fun a' => argZ a' = argZ a)
  | .BA x => by
      unfold reloadBuiltin
      exact (retA_any _).bind fun _ _ => retA_pure rfl
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact (retA_reloadBuiltin sp h).bind fun h' hh => (retA_reloadBuiltin sp l).bind fun l' hl =>
        retA_pure (by simp only [argZ, map_builtin_arg] at hh hl ⊢; rw [hh, hl])
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact (retA_reloadBuiltin sp h).bind fun h' hh => (retA_reloadBuiltin sp l).bind fun l' hl =>
        retA_pure (by simp only [argZ, map_builtin_arg] at hh hl ⊢; rw [hh, hl])
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact retA_pure rfl

theorem retA_mapM_reload (sp : IndexSet) :
    ∀ L : List (builtin_arg Nat), RetA (L.mapM (reloadBuiltin sp)) (fun L' => L'.map argZ = L.map argZ)
  | [] => by rw [List.mapM_nil]; exact retA_pure rfl
  | a :: L => by
      rw [List.mapM_cons]
      exact (retA_reloadBuiltin sp a).bind fun a' ha => (retA_mapM_reload sp L).bind fun L' hL =>
        retA_pure (by simp [ha, hL])

theorem retA_saveBuiltin_res (sp : IndexSet) :
    ∀ r, RetA (saveBuiltin sp r) (fun p => resZ p.1 = resZ r)
  | .BR x => by
      unfold saveBuiltin
      exact (retA_any _).bind fun _ _ => retA_pure rfl
  | .BR_none => by unfold saveBuiltin; exact retA_pure rfl
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact (retA_saveBuiltin_res sp h).bind fun p hp => (retA_saveBuiltin_res sp l).bind fun q hq =>
        retA_pure (by simp only [resZ, map_builtin_res] at hp hq ⊢; rw [hp, hq])

theorem retA_inl (sp : IndexSet) (v : Nat) :
    RetA (Sum.inl <$> reloadValue sp v : SpillM (Sum Nat ident)) (fun t' => tgtZ t' = .inl 0) := by
  rw [map_eq_pure_bind]
  exact (retA_any _).bind fun _ _ => retA_pure rfl

/-- **Spilling emits helpers and instructions shaped like its input.** -/
theorem spill_shape {P : XInstruction → Prop} (hh : Helpers P) (sp : IndexSet) (age : Nat)
    (x : XInstruction) (hx : ∀ y, shape y = shape x → P y) :
    Pres (CodeP P) (spillInstruction sp age x) := by
  by_cases hc : IsCallX x
  rotate_left
  · exact spillInstruction_codeP hh sp age x fun y hy => hx y (shape_of_erase hc hy)
  cases x <;> simp only [IsCallX] at hc
  · rename_i sg tgt args res
    unfold spillInstruction
    refine pres_bind (codeP_modify P _ fun _ => rfl) fun _ => ?_
    dsimp only
    refine pres_bind (codeP_modify P _ fun _ => rfl) fun _ => ?_
    cases tgt with
    | inl v =>
        dsimp only
        refine pres_bind_ret (pres_map _ (codeP_reloadValue hh sp v)) (retA_inl sp v) fun t' ht => ?_
        refine pres_bind (codeP_emitSpill P (hx _ (by cases t' <;> simp_all [shape, tgtZ]))) fun _ => ?_
        exact codeP_modify P _ fun _ => rfl
    | inr id =>
        dsimp only
        refine pres_bind_ret (R := fun t' => t' = Sum.inr id) (pres_pure _ _) (retA_pure rfl) fun t' ht => ?_
        subst ht
        refine pres_bind (codeP_emitSpill P (hx _ rfl)) fun _ => ?_
        exact codeP_modify P _ fun _ => rfl
  · rename_i sg tgt args
    unfold spillInstruction
    refine pres_bind (codeP_modify P _ fun _ => rfl) fun _ => ?_
    dsimp only
    refine pres_bind (codeP_modify P _ fun _ => rfl) fun _ => ?_
    cases tgt with
    | inl v =>
        dsimp only
        refine pres_bind_ret (pres_map _ (codeP_reloadValue hh sp v)) (retA_inl sp v) fun t' ht => ?_
        refine pres_bind (codeP_emitSpill P (hx _ (by cases t' <;> simp_all [shape, tgtZ]))) fun _ => ?_
        exact codeP_modify P _ fun _ => rfl
    | inr id =>
        dsimp only
        refine pres_bind_ret (R := fun t' => t' = Sum.inr id) (pres_pure _ _) (retA_pure rfl) fun t' ht => ?_
        subst ht
        refine pres_bind (codeP_emitSpill P (hx _ rfl)) fun _ => ?_
        exact codeP_modify P _ fun _ => rfl
  · rename_i e args res
    unfold spillInstruction
    refine pres_bind (codeP_modify P _ fun _ => rfl) fun _ => ?_
    have hsave : ∀ (args' : List (builtin_arg Nat)), args'.map argZ = args.map argZ →
        Pres (CodeP P) (saveBuiltin sp res >>= fun p => emitSpill (.builtin e args' p.1) >>= fun _ =>
          p.2.forM emitSpill) := by
      intro args' ha
      refine pres_bind_ret (codeP_saveBuiltin sp res)
        (retA_and (retA_saveBuiltin_res sp res) (retA_saveBuiltin sp res)) fun p ⟨hr, hs⟩ => ?_
      refine pres_bind (codeP_emitSpill P (hx _ (by simp [shape, hr, ha]))) fun _ => ?_
      exact codeP_forM_spills hh hs
    have hsaveK : ∀ (args' : List (builtin_arg Nat)), args'.map argZ = args.map argZ →
        ∀ (k : PUnit → SpillM PUnit), (∀ u, Pres (CodeP P) (k u)) →
        Pres (CodeP P) (saveBuiltin sp res >>= fun p => emitSpill (.builtin e args' p.1) >>= fun _ =>
          p.2.forM emitSpill >>= k) := by
      intro args' ha k hk
      refine pres_bind_ret (codeP_saveBuiltin sp res)
        (retA_and (retA_saveBuiltin_res sp res) (retA_saveBuiltin sp res)) fun p ⟨hr, hs⟩ => ?_
      refine pres_bind (codeP_emitSpill P (hx _ (by simp [shape, hr, ha]))) fun _ => ?_
      exact pres_bind (codeP_forM_spills hh hs) hk
    have hreload : ∀ (k : List (builtin_arg Nat) → SpillM PUnit),
        (∀ args', args'.map argZ = args.map argZ → Pres (CodeP P) (k args')) →
        Pres (CodeP P) (args.mapM (reloadBuiltin sp) >>= k) := fun k hk =>
      pres_bind_ret (pres_mapM _ (codeP_reloadBuiltin hh sp) args) (retA_mapM_reload sp args) hk
    cases e
    all_goals dsimp only
    all_goals first
      | exact hsave args rfl
      | exact hreload _ fun args' ha => hsaveK args' ha _ fun _ => pres_pure _ _
      | exact pres_bind (codeP_modify P _ fun _ => rfl) fun _ =>
          hreload _ fun args' ha => hsaveK args' ha _ fun _ => codeP_modify P _ fun _ => rfl
      | exact pres_bind (pres_forM_mem _ _ fun v _ => codeP_killValue P v) fun _ => hsave args rfl

/-! ## Dead-code elimination keeps shapes -/

theorem elim_shape {ins : RTL.instruction} (f : XFunction) (x : XInstruction) (A : IndexSet)
    {y : XInstruction} (hy : y ∈ eliminateInstruction f x A) (hx : CallShape ins x) :
    CallShape ins y := by
  by_cases hyc : IsCallX y
  rotate_left
  · exact callShape_of_not hyc
  cases x
  case builtin e args res =>
    cases e
    case EF_debug kind text targs =>
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy
      cases ins <;> simp only [CallShape] at hx ⊢
      exact ⟨hx.1, hx.2.1, fun h => by rw [← hx.1] at h; simp [isDebug] at h⟩
    all_goals simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; exact hx
  case parmove ss ds it ft =>
    rcases eliminateInstruction_cases f _ A y hy with rfl | he | ⟨_, _, _, _, he, h⟩
    · exact absurd hyc id
    · cases y <;> simp [erase] at he <;> simp [IsCallX] at hyc
    · rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact absurd hyc id
  case move | op | load =>
    simp only [eliminateInstruction] at hy
    split at hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hy
    subst hy; exact absurd hyc id
  all_goals simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; exact hx

/-! ## `makeBlock` builds the shapes -/

open EntryBlockProof in
theorem parallel_plain {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) : ∀ y ∈ code, ¬ IsCallX y := by
  obtain ⟨-, -, hc⟩ := run_parallel _ _ h
  intro y hy
  rcases hc with ⟨-, rfl⟩ | ⟨x, z, -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
  · cases hy
  · split at hy <;> simp at hy; subst hy; exact id
  · simp at hy; subst hy; exact id

theorem moveList_plain {a b : List Nat} {code : List XInstruction} (h : moveList a b = .ok code) :
    ∀ y ∈ code, ¬ IsCallX y := by
  intro y hy
  obtain ⟨_, _, _, _, _, _, rfl⟩ := KeyFinishProof.moveList_get h y hy
  exact id

theorem constrainArg_erase : ∀ (a : builtin_arg Nat) (cs : List (Option mreg)),
    eraseArg (constrainBuiltinArg a cs).1 = eraseArg a
  | .BA _, [] => rfl
  | .BA _, _ :: _ => rfl
  | .BA_splitlong h l, cs => by
      have e1 := constrainArg_erase h cs
      have e2 := constrainArg_erase l (constrainBuiltinArg h cs).2
      simp only [eraseArg, map_builtin_arg, constrainBuiltinArg] at e1 e2 ⊢
      rw [e1, e2]
  | .BA_addptr h l, cs => by
      have e1 := constrainArg_erase h cs
      have e2 := constrainArg_erase l (constrainBuiltinArg h cs).2
      simp only [eraseArg, map_builtin_arg, constrainBuiltinArg] at e1 e2 ⊢
      rw [e1, e2]
  | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _ | .BA_loadstack _ _, _
  | .BA_addrstack _, _ | .BA_loadglobal _ _ _, _ | .BA_addrglobal _ _, _ => rfl

theorem constrainArgs_erase : ∀ (as : List (builtin_arg Nat)) (cs : List (Option mreg)),
    (constrainBuiltinArgs as cs).1.map eraseArg = as.map eraseArg
  | [], _ => rfl
  | a :: as, cs => by
      simp only [constrainBuiltinArgs, List.map_cons, constrainArg_erase, constrainArgs_erase]

theorem eraseArg_map {α : Type} (g : α → Nat) (a : builtin_arg α) :
    eraseArg (map_builtin_arg g a) = eraseArg a := by
  unfold eraseArg; rw [map_map_arg]

theorem resShape_constrain {r : builtin_res reg} (hr : SimpleRes r) (g : reg → Nat)
    (cs : List (Option mreg)) :
    ResShape r (constrainBuiltinResult (map_builtin_res g r) cs).1 := by
  cases r with
  | BR x => cases cs with
    | nil => trivial
    | cons c _ => trivial
  | BR_none => cases cs <;> trivial
  | BR_splitlong => exact absurd hr id

open EntryBlockProof EntryLiveRoots in
/-- **`makeBlock` builds a call, tail call or builtin of its RTL instruction's shape.** -/
theorem makeBlock_shape {cfg : CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s'))
    (hsr : ∀ ef args res succ, ins = .Ibuiltin ef args res succ → SimpleRes res) :
    ∀ y ∈ code, CallShape ins y := by
  by_cases hcl : CallLike ins
  rotate_left
  · exact fun y _ => callShape_nonCall hcl y
  cases ins <;> simp only [CallLike] at hcl
  · rename_i csg callee args dst succ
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
    have hl := (run_parallel _ _ h2).1
    intro y hy
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | hy | rfl
    · exact callShape_of_not (parallel_plain h2 y hy)
    · refine ⟨⟨_, rfl⟩, by simpa using hl.symm, ?_⟩
      cases callee <;> trivial
    · exact callShape_of_not (parallel_plain h3 y hy)
    · exact callShape_of_not id
  · rename_i csg callee args
    unfold makeBlock at h
    dsimp only at h
    split at h
    rotate_left
    · exfalso
      obtain ⟨_, _, h1, _⟩ := run_bind h
      exact run_throw h1
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c2, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hl := (run_parallel _ _ h2).1
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact callShape_of_not (parallel_plain h2 y hy)
    · refine ⟨by simpa using hl.symm, ?_⟩
      cases callee <;> trivial
  · rename_i ef ra rr succ
    have hsimple := hsr ef ra rr succ rfl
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
    intro y hy
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | hy | rfl
    · exact callShape_of_not (moveList_plain hm1 y hy)
    · refine ⟨rfl, resShape_constrain hsimple _ _, fun _ => ?_⟩
      rw [constrainArgs_erase, List.map_map]
      exact List.map_congr_left fun a _ => (eraseArg_map _ a).symm
    · exact callShape_of_not (moveList_plain hm2 y hy)
    · exact callShape_of_not id

/-! ## The final round -/

/-- **`KeyFinish.CallShapes`.** -/
theorem callShapes (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    CallShapes cfg context f := by
  intro t origin ht ho i b hb hi ins hget hcl hsr pre x post hxs
  obtain ⟨types, I, tk, tk', code, -, -, -, -, -, -, -, -, hmb, -, -, -, hfin⟩ :=
    KeyFinishProof.final_block ht hb hi hget
  have h1 := makeBlock_shape hmb hsr
  have h2 : ∀ y ∈ LivenessSound.eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {}),
      CallShape ins y := by
    intro y hy
    obtain ⟨x0, hx0, A', h⟩ := mem_eliminateBlock _ _ code y hy
    exact elim_shape _ x0 A' h (h1 x0 hx0)
  have hx : x ∈ b.instructions := by rw [hxs]; simp
  rcases hfin with he | ⟨s0, s1, sp, maxAge, iso, -, hs0, hrun, he⟩
  · rw [he] at hx; exact h2 x hx
  · have hP := pres_forM_mem (spillStep sp maxAge iso) _ fun x0 hx0 =>
      pres_spillStep (fun _ h => h) <|
      spill_shape (helpers ins) sp maxAge x0 fun y hy => callShape_of_shape hy (h2 x0 hx0)
    have := (pres_unfold.1 hP) s0 (by intro y hy; simp [hs0] at hy) () s1 hrun
    rw [he] at hx; exact this x hx

end CompCert4Lean.Allocator.Complete.CallShapesProof
