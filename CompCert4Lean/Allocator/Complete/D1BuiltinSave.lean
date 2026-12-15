import CompCert4Lean.Allocator.Complete.D1BuiltinLeaves
import CompCert4Lean.Allocator.Complete.D1BuiltinNbrs
import CompCert4Lean.Allocator.Complete.D1BuiltinWindow
import CompCert4Lean.Allocator.Complete.D1BuiltinCount
import CompCert4Lean.Allocator.Complete.D1VarsPrefix
import CompCert4Lean.Allocator.Complete.D1Temps
import CompCert4Lean.Allocator.Complete.D1Lsc
import CompCert4Lean.Allocator.Complete.D1Call

set_option autoImplicit false

/-!
# D1 for the save temporaries of a builtin

`d1_builtin_save`: a member `u` that the window of a builtin spills (`spill u v`) is a save
temporary of the builtin's result. Its competitors are the fresh variables live past the
window, which are the trimmed end equations' temporaries, and, for inline assembly, the
unreserved clobbered registers of its class. For inline assembly the equations are cleared and
`builtinFitsStrict` counts the result as one register of `u`'s class besides the clobbers.

`o_res`: every builtin of the first-round XTL function, debug ones included, has a register
result or none, when the source's builtins do.
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.NoFP0 CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Allocator.Complete.BuiltinFacts
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs

/-! ## Builtin results are simple -/

/-- A builtin instruction's result is a register or none. -/
def RS (x : XInstruction) : Prop :=
  ∀ ext args res, x = .builtin ext args res → (∃ v, res = .BR v) ∨ res = .BR_none

theorem rs_of_moves {r : List XInstruction} (h : AllMv (r.map xtok)) {x : XInstruction}
    (hx : x ∈ r) : RS x := by
  intro ef a b he
  subst he
  have := h _ (List.mem_map_of_mem hx)
  cases this

theorem rs_of_mem_moves {r : List XInstruction} (h : AllMv (r.map xtok)) (s : RTL.node) :
    ∀ x ∈ r ++ [.branch s], RS x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact rs_of_moves h hx
  · simp at hx; subst hx; intro _ _ _ h; cases h

theorem ret_makeBlock_rs (cfg : Config.CompilerConfig) (f : RTL.function)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction)
    (hs : ∀ ef ra rr s, i = .Ibuiltin ef ra rr s → KeyFinish.SimpleRes rr) :
    Ret (makeBlock cfg f.fn_sig types ranges info i) (fun xs => ∀ x ∈ xs, RS x) := by
  cases i
  case Ibuiltin ef ra rr s =>
    have hsr := hs ef ra rr s rfl
    unfold makeBlock
    simp only
    split
    · refine Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
        ret_pure ?_
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · exact rs_of_moves h1 hx
      · intro ef' a r he
        cases he
        have hsh := constrainBuiltinResult_shape (fun register =>
          rangeRoot ranges.parents (info.definitions[regKey register]?.getD 0))
          (builtinConstraints ef).2 rr
        cases rr with
        | BR x => exact .inl (hsh.1 x rfl)
        | BR_none => exact .inr (hsh.2 rfl)
        | BR_splitlong => exact hsr.elim
      · exact rs_of_moves h2 hx
      · intro _ _ _ h; cases h
    · exact ret_throw _ _
  all_goals
    exact (ret_makeBlock cfg f.fn_sig types ranges info _).mono fun xs hT x hx ef a r he =>
      absurd (List.mem_map_of_mem (f := xtok) (he ▸ hx)) (tshaped_no_builtin hT (by
        intro _ _ _ _ h; cases h) ef)

/-- Every builtin of `buildXTL`'s output has a simple result. -/
theorem buildXTL_rs (cfg : Config.CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    (hsimple : KeyFinish.SimpleBuiltins f)
    {X : XFunction} (h : buildXTL cfg f types = .ok X) :
    ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, RS x := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := XTLFixed.ex_bind_eq_ok h
  have hins := splitLiveRanges_instructions hr
  obtain ⟨R, P, I⟩ := r
  simp only at hins
  subst hins
  dsimp only at h
  obtain ⟨a, hx, h⟩ := XTLFixed.ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  let Q : Array XBlock → Prop := fun arr =>
    ∀ b ∈ arr.toList, ∀ x ∈ b.instructions, RS x
  have hQ : Q blocks := by
    refine Ret.bind (P := Q) ?_ ?_ _ _ _ hx
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine (forIn'_ret (fun _ (arr : Array XBlock) => Q arr) _ [] _ _ ?_
        (by intro b hb; simp at hb)).mono fun _ h => h
      intro idx hidx arr pre hpre
      have hlt : idx < (PTree.elements f.fn_code).toArray.size := by
        simp [List.mem_range'_1] at hidx; exact hidx
      have hget : PTree.get ((PTree.elements f.fn_code).toArray[idx]'hlt).1 f.fn_code =
          some ((PTree.elements f.fn_code).toArray[idx]'hlt).2 :=
        PTree.elements_complete_proof _ _ _ (by simp; exact List.getElem_mem _)
      refine Ret.bind (ret_makeBlock_rs cfg f types R _ _ (hsimple.at hget))
        fun code hc => ret_pure ⟨_, rfl, ?_⟩
      intro b hb
      rcases Array.mem_push.mp (Array.mem_toList_iff.mp hb) with hb | rfl
      · exact hpre b (Array.mem_toList_iff.mpr hb)
      · exact hc
    · intro arr harr
      split
      · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun code hc =>
          ret_pure fun b hb => ?_
        rcases Array.mem_push.mp (Array.mem_toList_iff.mp hb) with hb | rfl
        · obtain ⟨b0, hb0, _, hi⟩ := mem_modify_same (g := fun first =>
            { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
          rw [hi]; exact harr b0 (Array.mem_toList_iff.mpr hb0)
        · exact rs_of_mem_moves hc _
      · exact ret_throw _ _
  exact hQ

/-- Dead-code elimination keeps simple builtin results; a debug builtin keeps its result. -/
theorem eliminateInstruction_rs (F : XFunction) (x : XInstruction) (after : IndexSet)
    (hx : RS x) : ∀ y ∈ eliminateInstruction F x after, RS y := by
  have hnb : ∀ y : XInstruction, (∀ ef a r, y ≠ .builtin ef a r) → RS y :=
    fun y hy ef a r he => absurd he (hy ef a r)
  cases x
  case builtin ef args res =>
    cases ef
    case EF_debug kind text types =>
      intro y hy
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy
      intro ef' a r he
      cases he
      exact hx _ _ _ rfl
    all_goals
      intro y hy
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy
      exact hx
  case move s d =>
    intro y hy
    simp only [eliminateInstruction] at hy
    split at hy
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
    · cases hy
  case op _ _ d | load _ _ _ d =>
    intro y hy
    simp only [eliminateInstruction] at hy
    split at hy
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
    · cases hy
  case parmove ss ds t1 t2 =>
    intro y hy
    simp only [eliminateInstruction] at hy
    split at hy
    · cases hy
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
  all_goals
    intro y hy
    simp only [eliminateInstruction, List.mem_singleton] at hy
    subst hy
    exact hx

/-- **Builtin results of the first-round XTL function are simple**, debug builtins included. -/
theorem o_res {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
    {initial : XFunction} (hinit : buildXTL cfg source types = .ok initial)
    (hsimple : KeyFinish.SimpleBuiltins source) (L0 : Liveness)
    {j : Nat} {b0 : XBlock} (hb0 : (eliminateDeadCode initial L0).1.blocks[j]? = some b0) :
    ∀ x ∈ b0.instructions, RS x := by
  have hall := eliminateDeadCode_preserves initial L0 RS
    (fun x A hx y hy => eliminateInstruction_rs initial x A hx y hy)
    (buildXTL_rs cfg source types hsimple hinit)
  exact hall b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0))

/-! ## The window of a builtin -/

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat} {ext : external_function} {args : List (builtin_arg Nat)}
  {res : builtin_res Nat}

open D1Kinds SegShapes SpillExpansion in
/-- The window of a builtin: reloads `Rc` into `args'`, the builtin, and the saves `after` of
`saveBuiltin` from `sN`, all of whose variables before it are below `sN`'s. -/
theorem save_window
    (h : D1Kinds.D1Ctx cfg context source types initial L0 spilled round n F L rec j pre
      (.builtin ext args res) rest Fpre seg Fpost s s' u) :
    ∃ (Rc after : List XInstruction) (args' : List (builtin_arg Nat)) (res' : builtin_res Nat)
      (sN s2 : SpillState),
      seg = Rc ++ .builtin ext args' res' :: after ∧
      (∀ ins ∈ Rc, ∃ v t, ins = .reload v t ∧ v ∈ params_of_builtin_args args ∧
        spilled.contains v = true ∧ t ∈ params_of_builtin_args args' ∧ t < sN.variables.size) ∧
      (∀ x ∈ params_of_builtin_args args', x < sN.variables.size) ∧
      s.variables.size ≤ sN.variables.size ∧
      SB spilled sN res (res', after) s2 ∧ s'.variables = s2.variables ∧
      (clearsAroundBuiltin ext = true → s'.equations = []) ∧
      (builtinNeedsRegisters ext = false → Rc = []) := by
  have hO := MemberOrigin.origVars h.types_ok h.init L0
  obtain ⟨b0, hb0, hsplit⟩ := h.win.exp.orig
  have hJV : ∀ x ∈ instrVars (.builtin ext args res), x < (eliminateDeadCode initial L0).1.variables.size :=
    hO j b0 hb0 _ (by rw [hsplit]; simp)
  have hVs := h.win.exp.vars.1
  have hEs := (h.win.facts hO h.eqs).1
  have hargs : ∀ x ∈ params_of_builtin_args args, x < s.variables.size := fun x hx =>
    Nat.lt_of_lt_of_le (hJV x (by simp [instrVars, hx])) hVs
  obtain ⟨s1, hr, he⟩ := SpillStep.spillStep_run h.win.exp.run
  have hv' : s'.variables = s1.variables := by rw [he]; simp
  have hc' : s'.code = s1.code := by rw [he]; simp
  cases hn : builtinNeedsRegisters ext
  · obtain ⟨s0, s2, res', after, hv0, hc0, hsb, -, hv1, -, hcode⟩ := D1Builtin.annot_window hn hr
    refine ⟨[], after, args, res', s0, s2, ?_, by simp, ?_, ?_, hsb, hv'.trans hv1, ?_,
      fun _ => rfl⟩
    · exact D1Lsc.D1Ctx.seg_eq h (s0 := s0) (sE := s1) (by rw [hc0]; simp) hc' (by simpa using hcode)
    · intro x hx; rw [hv0]; simpa using hargs x hx
    · rw [hv0]; simp
    · intro hc; cases ext <;> simp_all [clearsAroundBuiltin, builtinNeedsRegisters]
  · obtain ⟨s0, s1', s2, args', res', after, hv0, hc0, he0, -, hrl, hsb, -, hv1, he1, hcode, -⟩ :=
      D1Builtin.builtin_window hn hr
    replace hv0 : s0.variables = s.variables := by rw [hv0]; simp
    have S := rls_sum spilled hrl
    obtain ⟨c, hc, hci⟩ := S.code
    refine ⟨c, after, args', res', s1', s2, ?_, ?_, ?_, ?_, hsb, hv'.trans hv1, ?_,
      fun h' => by cases h'⟩
    · refine D1Lsc.D1Ctx.seg_eq h (s0 := s0) (sE := s1) (by rw [hc0]; simp) hc' ?_
      rw [hcode, hc]; simp
    · intro ins hins
      obtain ⟨v, t, rfl, hv, hsp, -, ht, ht'⟩ := hci ins hins
      exact ⟨v, t, rfl, hv, hsp, ht', ht⟩
    · intro x hx
      rcases S.res x hx with ⟨hx', -⟩ | hx' | ⟨-, hx'⟩
      · exact Nat.lt_of_lt_of_le (hargs x hx') (by rw [← hv0]; exact S.size)
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 hx'
        rw [he0] at he'
        have hes : e.temporary < s.variables.size := by
          split at he'
          · simp at he'
          · obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist 3 _ _ e he'
            have ho' : o ∈ s.equations := by
              cases hb : SpillStep.blockTouches (eliminateDeadCode initial L0).1 j <;>
                simp_all
            rw [ht]; exact hEs o ho' (h.eqs_fresh o ho')
        exact Nat.lt_of_lt_of_le hes (by rw [← hv0]; exact S.size)
      · exact hx'
    · rw [← hv0]; exact S.size
    · intro hcl
      rw [he]; simp only [hcl, ↓reduceIte] at he1
      cases SpillStep.blockTouches (eliminateDeadCode initial L0).1 j <;> simp [he1]

end

/-! ## Counting -/

theorem mem_pinApply_or : ∀ {vs : List Nat} {cs : List (Option mreg)} {x : Nat},
    x ∈ pinApply vs cs → x ∈ vs ∨ ∃ m, x = machineIndex m
  | vs, [], x, h => .inl (by simpa [pinApply] using h)
  | [], _ :: _, x, h => by simp [pinApply] at h
  | v :: vs, c :: cs, x, h => by
      simp only [pinApply, List.mem_cons] at h
      rcases h with rfl | h
      · cases c with
        | none => exact .inl List.mem_cons_self
        | some m => exact .inr ⟨m, rfl⟩
      · rcases mem_pinApply_or h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

/-- The unreserved registers of class `c` an inline assembly statement clobbers. -/
def asmClobs (context : AllocationContext) (c : Nat) : external_function → List Nat
  | .EF_inline_asm _ _ clobbers => ((BuiltinFitsStrict.classRegisters c).filter fun r =>
      (destroyed_by_clobber clobbers).any (regEqual r) &&
        !context.reserved.any (regEqual r)).map machineIndex
  | _ => []

theorem mem_asmClobs {context : AllocationContext} {c : Nat} {text : Foundation.RocqString.Rocq.Coq.Strings.String.string} {sg : signature}
    {clobbers : List Foundation.RocqString.Rocq.Coq.Strings.String.string} {m : mreg} (hm : m ∈ destroyed_by_clobber clobbers)
    (hcls : machineClass m = c) (hres : context.reserved.any (regEqual m) = false) :
    machineIndex m ∈ asmClobs context c (.EF_inline_asm text sg clobbers) := by
  refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨BuiltinFitsStrict.mem_classRegisters.mpr hcls, ?_⟩, rfl⟩
  simp only [hres, Bool.not_false, Bool.and_true]
  exact List.any_eq_true.mpr ⟨m, hm, (Colorability.regEqual_iff m m).mpr rfl⟩

/-- One unpinned result register of class `c` demands a register of `c`. -/
theorem demand_one (context : AllocationContext) (types : RTLtyping.regenv) (c : Nat)
    (x : Registers.reg) (cs : List (Option mreg)) (hcs : ∀ m cs', cs ≠ some m :: cs')
    (hc : registerClass (types x) = c) : 1 ≤ operandDemand context types c [x] cs := by
  have hu : unpinnedRegisters [x] cs = [x] := by
    match cs, hcs with
    | [], _ => rfl
    | none :: t, _ => cases t <;> rfl
    | some m :: cs', hcs => exact absurd rfl (hcs m cs')
  unfold operandDemand classDemand
  rw [hu]
  have : [x].eraseDups = [x] := by simp [List.eraseDups_cons]
  simp [hc, this]

/-! ## D1 for save temporaries -/

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat} {ext : external_function} {args : List (builtin_arg Nat)}
  {res : builtin_res Nat}

open D1Kinds SegShapes SpillExpansion InterferenceSound Colorability Degenerate in
/-- **D1 for the save temporaries of a builtin.** -/
theorem d1_builtin_save
    (h : D1Kinds.D1Ctx cfg context source types initial L0 spilled round n F L rec j pre
      (.builtin ext args res) rest Fpre seg Fpost s s' u)
    (hu : ∃ v, XInstruction.spill u v ∈ seg) :
    D1Kinds.D1Goal context F (buildInterference cfg F L) u := by
  have hO := MemberOrigin.origVars h.types_ok h.init L0
  have hpred := MemberOrigin.predWF_O h.types_ok h.init L0
  have hcfg := LivenessSound.sameCFG_insertSpills _ _ _ _ _ h.round_ok
  have hpost := D1Call.D1Ctx.post h
  have hext := XTLFixed.insertSpills_ext h.round_ok
  have hVs := h.win.exp.vars.1
  obtain ⟨b0, hb0, hsplit⟩ := h.win.exp.orig
  have hJV : ∀ x ∈ instrVars (.builtin ext args res),
      x < (eliminateDeadCode initial L0).1.variables.size :=
    hO j b0 hb0 _ (by rw [hsplit]; simp)
  obtain ⟨Rc, after, args', res', sN, s2, hseg, hRc, hargs', hsN, hsb, hv2, hclr, hnR⟩ :=
    save_window h
  obtain ⟨v, hv⟩ := hu
  have hva : XInstruction.spill u v ∈ after := by
    rw [hseg] at hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨_, _, he, -⟩ := hRc _ hv; cases he
    · rcases List.mem_cons.1 hv with he | hv
      · cases he
      · exact hv
  -- the result is a spilled register `v0`, saved through `sN`'s next variable
  have hRS := o_res h.init h.simple L0 hb0 _ (by rw [hsplit]; simp) ext args res rfl
  obtain ⟨v0, rfl⟩ : ∃ v0, res = .BR v0 := by
    rcases hRS with h' | rfl
    · exact h'
    · obtain ⟨he, -⟩ := hsb
      simp only [Prod.mk.injEq] at he
      rw [he.2] at hva; simp at hva
  obtain ⟨v', after', he, hsv⟩ := hsb
  rcases hsv with ⟨-, hr, -⟩ | ⟨hsp, info, hinfo, hr, hs2⟩
  · simp only [Prod.mk.injEq] at he hr
    rw [he.2, hr.2] at hva; simp at hva
  simp only [Prod.mk.injEq] at he hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨rfl, rfl⟩ := he
  simp only [List.mem_singleton, XInstruction.spill.injEq] at hva
  obtain ⟨rfl, -⟩ := hva
  have hv0O : v0 < (eliminateDeadCode initial L0).1.variables.size :=
    hJV v0 (by simp [instrVars, params_of_builtin_res])
  have hNO : (eliminateDeadCode initial L0).1.variables.size ≤ sN.variables.size :=
    Nat.le_trans hVs hsN
  have hunfN : (variableInfo F sN.variables.size).fixed = none := D1Temps.fresh_unfixed h hNO
  have hs'size : sN.variables.size < s'.variables.size := by rw [hv2, hs2]; simp
  -- the neighbours of `u`
  have hRc' : ∀ ins ∈ Rc, ∃ v t, ins = .reload v t ∧ t ∈ params_of_builtin_args args' ∧
      incoming F v = false := by
    intro ins hins
    obtain ⟨v, t, rfl, hva, hspv, ht, -⟩ := hRc ins hins
    refine ⟨v, t, rfl, ht, ?_⟩
    cases hn : builtinNeedsRegisters ext
    · rw [hnR hn] at hins; cases hins
    have hdbg : isDebug ext = false := by cases ext <;> simp_all [builtinNeedsRegisters, isDebug]
    obtain ⟨ra, rr, sR, pc, use, dfn, -, hpa, -, -, -, hleafA, -⟩ :=
      orig_builtin h.init L0 hb0 hsplit hdbg
    rw [hpa] at hva
    rcases mem_pinApply_or hva with hm | ⟨m, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨hlt, hfix, -⟩ := hleafA r hr
      have hF : variableInfo F (use r) = variableInfo (eliminateDeadCode initial L0).1 (use r) := by
        unfold variableInfo; rw [hext.2.1 _ hlt]
      unfold incoming; rw [hF, hfix]
    · exact absurd (D1Call.D1Ctx.machine_fixed h m) (h.nofix _ _ hspv)
  have hafter' : ∀ ins ∈ [XInstruction.spill sN.variables.size v0], ∃ t v, ins = .spill t v ∧
      t ∈ params_of_builtin_res (.BR sN.variables.size) ∧ incoming F t = false := by
    intro ins hins
    simp only [List.mem_singleton] at hins
    subst hins
    refine ⟨_, _, rfl, by simp [params_of_builtin_res], ?_⟩
    unfold incoming; rw [hunfN]
  have hNargs : sN.variables.size ∉ params_of_builtin_args args' := fun hm => by
    have := hargs' _ hm; omega
  have hNRc : ∀ ins ∈ Rc, sN.variables.size ∉ instrVars ins := by
    intro ins hins hm
    obtain ⟨v, t, rfl, hva, -, -, ht⟩ := hRc ins hins
    have hvO := hJV v (by simp [instrVars, hva])
    simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have hl : LocalCompetitors.Local F L sN.variables.size j Fpre
      (Rc ++ .builtin ext args' (.BR sN.variables.size) :: [.spill sN.variables.size v0]) Fpost :=
    hseg ▸ h.loc
  have hnb : ∀ {w}, Adj (buildInterference cfg F L) sN.variables.size w → _ := fun {w} hadj =>
    (D1Builtin.nbr_builtin h.live hpost hl hRc' hafter' (w := w) hadj).2
      (by simp [params_of_builtin_res]) hNargs hNRc
  -- unfixed competitors are fresh
  have hfr : ∀ {rank w}, Adj (buildInterference cfg F L) sN.variables.size w →
      competes context F (buildInterference cfg F L) rank
        (nodeClass F (buildInterference cfg F L) sN.variables.size) sN.variables.size w = true →
      (variableInfo F w).fixed = none →
      (eliminateDeadCode initial L0).1.variables.size ≤ w := by
    intro rank w hadj hc hf
    rcases D1Temps.temps_part h (fun _ _ _ _ => nofun) hadj hc hf with hw | ⟨h1, -⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      obtain ⟨o, ho, ht⟩ := vis_sub _ _ _ e he
      rw [ht]; exact h.eqs_fresh o ho
    · omega
  have hS : ∀ x ∈ L.after[j]?.getD {}, (eliminateDeadCode initial L0).1.variables.size ≤ x →
      LiveLeast.LiveA F j x := fun x hx _ => ((LiveLeast.analyzeLiveness_live h.live) j x).2 hx
  refine d1_of_cover (temps (trimEquations 3 (SpillTraversal.roundAge round) s'.equations) ++
    asmClobs context (nodeClass F (buildInterference cfg F L) sN.variables.size) ext) ?_ ?_
  · intro rank w hadj hc
    have hwN : w ≠ sN.variables.size := by rintro rfl; exact h.irr _ hadj
    rcases hnb hadj with hw | ⟨hw, -⟩ | ⟨t, v', hmem, rfl⟩ | ⟨text, sg, clobbers, rfl, m, hm, rfl⟩
    · simp [params_of_builtin_res] at hw; exact absurd hw hwN
    · rcases competes_cases hc with ⟨r, hr, -, -⟩ | ⟨hf, -, -⟩
      · exfalso
        have hd := FixedRanges.fixed_live_core h.types_ok h.init h.live0
          (.inr ⟨_, _, _, h.round_ok⟩) h.live hb0 hsplit rfl h.win.exp.segs hr
          (by rw [D1Call.D1Ctx.fixed_eq h hr]; exact MemberOrigin.machine_lt h.init L0 r) hw
        simp only [BudgetAnnotation.xtlDefs, params_of_builtin_res, List.mem_singleton] at hd
        subst hd
        exact h.nofix _ _ hsp hr
      · exact List.mem_append_left _ (d3_after h.rec_ok hpred hcfg hO h.win.exp h.win.run _ hS w hw
          (hfr hadj hc hf))
    · exfalso
      simp only [List.mem_singleton, XInstruction.spill.injEq] at hmem
      obtain ⟨-, rfl⟩ := hmem
      rcases competes_cases hc with ⟨r, hr, -, -⟩ | ⟨hf, -, -⟩
      · exact h.nofix _ _ hsp hr
      · have := hfr hadj hc hf; omega
    · apply List.mem_append_right
      rcases competes_cases hc with ⟨r, hr, hcls, hres⟩ | ⟨hf, -, -⟩
      · rw [D1Call.D1Ctx.machine_fixed h m] at hr
        cases hr
        exact mem_asmClobs hm hcls hres
      · rw [D1Call.D1Ctx.machine_fixed h m] at hf; cases hf
  · have h9 := h.cap9
    by_cases hasm : ∃ text sg clobbers, ext = .EF_inline_asm text sg clobbers
    · obtain ⟨text, sg, clobbers, rfl⟩ := hasm
      rw [hclr rfl]
      simp only [temps, trimEquations, List.map_nil, List.nil_append]
      -- `u`'s class is a register class
      have hc3 := Colorability.nodeClass_lt F (buildInterference cfg F L) sN.variables.size
      have hc2 : nodeClass F (buildInterference cfg F L) sN.variables.size ≠ 2 := by
        intro h2; rw [h2] at h9; simp [Colorability.selectPool] at h9
      have hpool : Colorability.selectPool context
          (nodeClass F (buildInterference cfg F L) sN.variables.size) =
          registerPool context (nodeClass F (buildInterference cfg F L) sN.variables.size) := by
        simp [Colorability.selectPool, hc2]
      have hlen : (asmClobs context (nodeClass F (buildInterference cfg F L) sN.variables.size)
          (.EF_inline_asm text sg clobbers)).length = BuiltinFitsStrict.strictClobbered context
            (nodeClass F (buildInterference cfg F L) sN.variables.size)
            (destroyed_by_clobber clobbers) := by
        simp [asmClobs, BuiltinFitsStrict.strictClobbered]
      rw [hpool, hlen]
      -- the RTL builtin
      obtain ⟨ra, rr, sR, pc, use, dfn, hget, -, hresp, -, hNone, -, hleaf⟩ :=
        orig_builtin h.init L0 hb0 hsplit (ext := .EF_inline_asm text sg clobbers) rfl
      have hsr := h.simple pc _ ra rr sR hget
      cases rr with
      | BR_none => cases hNone rfl
      | BR_splitlong => exact hsr.elim
      | BR x =>
        have hcs : (builtinConstraints (.EF_inline_asm text sg clobbers)).2 = [] := rfl
        rw [hcs] at hresp
        simp only [params_of_builtin_res, List.map_cons, List.map_nil, pinApply,
          List.cons.injEq, and_true] at hresp
        subst hresp
        obtain ⟨-, -, hcl⟩ := hleaf x rfl
        -- `u`'s type is `v0`'s
        have hFN : F.variables[sN.variables.size]? = some { type := info.type } := by
          rw [D1Kinds.D1Ctx.vars_prefix h _ hs'size, hv2, hs2]; simp
        have hF0 : F.variables[dfn x]? = some info := by
          rw [D1Kinds.D1Ctx.vars_prefix h _ (by omega), hv2, hs2]
          simp only [Array.getElem?_push]
          rw [if_neg (by omega)]; exact hinfo
        have hO0 : (eliminateDeadCode initial L0).1.variables[dfn x]? = some info := by
          rw [← hext.2.1 _ hv0O]; exact hF0
        have hcls : registerClass (types x) =
            nodeClass F (buildInterference cfg F L) sN.variables.size := by
          have hnc : nodeClass F (buildInterference cfg F L) sN.variables.size =
              registerClass (variableInfo F sN.variables.size).type := by
            revert hc2; unfold nodeClass; rw [hunfN]; simp only
            split
            · intro h; exact absurd rfl h
            · intro _; rfl
          rw [← hcl, hnc]
          simp [variableInfo, hFN, hO0]
        -- the strict fit
        have hf := List.all_eq_true.mp h.fits _ (PTree.elements_correct_proof _ pc hget)
        simp only [BuiltinFitsStrict.builtinFitsStrictAt, builtinNeedsRegisters, Bool.not_true,
          Bool.false_or, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq] at hf
        have hfc := hf (nodeClass F (buildInterference cfg F L) sN.variables.size) (by omega)
        have hd := demand_one context types _ x [] (fun _ _ h => by cases h) hcls
        unfold BuiltinFitsStrict.strictDemand at hfc
        simp only [hcs] at hfc
        have : destroyed_by_builtin (.EF_inline_asm text sg clobbers) =
            destroyed_by_clobber clobbers := rfl
        rw [this] at hfc
        have := Nat.le_max_right
          (operandDemand context types (nodeClass F (buildInterference cfg F L) sN.variables.size)
            (params_of_builtin_args ra) (builtinConstraints (.EF_inline_asm text sg clobbers)).1)
          (operandDemand context types (nodeClass F (buildInterference cfg F L) sN.variables.size)
            [x] [])
        simp only [params_of_builtin_res] at hfc
        omega
    · have hnil : asmClobs context (nodeClass F (buildInterference cfg F L) sN.variables.size) ext
          = [] := by
        cases ext <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hasm
      rw [hnil, List.append_nil]
      have := D1Lsc.trim_length 3 (SpillTraversal.roundAge round) s'.equations
      simp only [temps, List.length_map]
      omega

end

end CompCert4Lean.Allocator.Complete.D1Builtin
