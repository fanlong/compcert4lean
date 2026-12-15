import CompCert4Lean.Allocator.Complete.BuiltinFacts

/-!
# Positional builtin leaves of the first-round XTL function

`orig_builtin`: every non-debug builtin of `(eliminateDeadCode initial L0).1` (with
`buildXTL … = .ok initial`) comes from an RTL builtin `Ibuiltin ext ra rr s`, its parameter
leaves are the RTL argument registers' range roots `use r` with the `i`-th replaced by the
`i`-th argument constraint's machine register when there is one (`pinApply`), and likewise for
the result with the definition roots `dfn r`. The roots of argument registers, and of a plain
`BR x` result, are original unfixed variables of their register's class (`LeafOK`).

A `BR_splitlong` result's halves are not in the instruction's definition map (`instr_defs` only
names a `BR` result), so their roots default to variable `0`, a fixed machine register; hence the
result-leaf clause is stated for `rr = .BR x` only.
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.NoFP0 CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Allocator.Complete.BuiltinFacts
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs

/-- Positional pinning: the i-th leaf becomes the i-th constraint's register if it has one. -/
def pinApply : List Nat → List (Option X86.Machregs.mreg) → List Nat
  | vs, [] => vs
  | [], _ :: _ => []
  | v :: vs, c :: cs => (c.map machineIndex |>.getD v) :: pinApply vs cs

/-- A leaf standing for RTL register `r` in `O`: an original, unfixed variable of `r`'s class. -/
def LeafOK (O : XFunction) (T : RTLtyping.regenv) (r : Registers.reg) (v : Nat) : Prop :=
  v < O.variables.size ∧ (variableInfo O v).fixed = none ∧
    registerClass (variableInfo O v).type = registerClass (T r)

/-! ## `pinApply` and the constraint functions -/

theorem pinApply_nil (cs : List (Option mreg)) : pinApply [] cs = [] := by
  cases cs <;> rfl

theorem pinApply_append : ∀ (a b : List Nat) (cs : List (Option mreg)),
    pinApply (a ++ b) cs = pinApply a cs ++ pinApply b (cs.drop a.length)
  | [], b, [] => by simp [pinApply]
  | [], b, _ :: _ => by simp [pinApply]
  | v :: a, b, [] => by simp [pinApply]
  | v :: a, b, c :: cs => by simp [pinApply, pinApply_append a b cs]

theorem constrainBuiltinArg_pos : ∀ (a : builtin_arg Nat) (cs : List (Option mreg)),
    params_of_builtin_arg (constrainBuiltinArg a cs).1 = pinApply (params_of_builtin_arg a) cs
  | .BA v, [] => by simp [constrainBuiltinArg, params_of_builtin_arg, pinApply]
  | .BA v, c :: cs => by
      simp [constrainBuiltinArg, params_of_builtin_arg, pinApply, pinApply_nil]
  | .BA_splitlong h l, cs => by
      simp only [constrainBuiltinArg, params_of_builtin_arg]
      rw [constrainBuiltinArg_pos h, constrainBuiltinArg_pos l, (constrainBuiltinArg_pin h cs).2.1,
        pinApply_append]
  | .BA_addptr h l, cs => by
      simp only [constrainBuiltinArg, params_of_builtin_arg]
      rw [constrainBuiltinArg_pos h, constrainBuiltinArg_pos l, (constrainBuiltinArg_pin h cs).2.1,
        pinApply_append]
  | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _ | .BA_loadstack _ _, _
  | .BA_addrstack _, _ | .BA_loadglobal _ _ _, _ | .BA_addrglobal _ _, _ => by
      simp [constrainBuiltinArg, params_of_builtin_arg, pinApply_nil]

theorem constrainBuiltinArgs_pos : ∀ (as : List (builtin_arg Nat)) (cs : List (Option mreg)),
    params_of_builtin_args (constrainBuiltinArgs as cs).1 = pinApply (params_of_builtin_args as) cs
  | [], cs => by simp [constrainBuiltinArgs, params_of_builtin_args, pinApply_nil]
  | a :: as, cs => by
      simp only [constrainBuiltinArgs, params_of_builtin_args_cons]
      rw [constrainBuiltinArg_pos a cs, constrainBuiltinArgs_pos as, (constrainBuiltinArg_pin a cs).2.1,
        pinApply_append]

theorem constrainBuiltinResult_pos : ∀ (a : builtin_res Nat) (cs : List (Option mreg)),
    params_of_builtin_res (constrainBuiltinResult a cs).1 = pinApply (params_of_builtin_res a) cs
  | .BR v, [] => by simp [constrainBuiltinResult, params_of_builtin_res, pinApply]
  | .BR v, c :: cs => by
      simp [constrainBuiltinResult, params_of_builtin_res, pinApply, pinApply_nil]
  | .BR_splitlong h l, cs => by
      simp only [constrainBuiltinResult, params_of_builtin_res]
      rw [constrainBuiltinResult_pos h, constrainBuiltinResult_pos l,
        (constrainBuiltinResult_pin h cs).2.1, pinApply_append]
  | .BR_none, cs => by simp [constrainBuiltinResult, params_of_builtin_res, pinApply_nil]

theorem params_map_arg {α β : Type} (f : α → β) : ∀ a : builtin_arg α,
    params_of_builtin_arg (map_builtin_arg f a) = (params_of_builtin_arg a).map f
  | .BA _ => rfl
  | .BA_splitlong h l => by
      simp [map_builtin_arg, params_of_builtin_arg, params_map_arg f h, params_map_arg f l]
  | .BA_addptr h l => by
      simp [map_builtin_arg, params_of_builtin_arg, params_map_arg f h, params_map_arg f l]
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => rfl

theorem params_map_args {α β : Type} (f : α → β) : ∀ as : List (builtin_arg α),
    params_of_builtin_args (as.map (map_builtin_arg f)) = (params_of_builtin_args as).map f
  | [] => rfl
  | a :: as => by
      simp only [List.map_cons, params_of_builtin_args_cons, params_map_arg, params_map_args f as,
        List.map_append]

theorem params_map_res {α β : Type} (f : α → β) : ∀ a : builtin_res α,
    params_of_builtin_res (map_builtin_res f a) = (params_of_builtin_res a).map f
  | .BR _ => rfl
  | .BR_none => rfl
  | .BR_splitlong h l => by
      simp [map_builtin_res, params_of_builtin_res, params_map_res f h, params_map_res f l]

theorem constrainBuiltinResult_shape {α : Type} (d : α → Nat) (cs : List (Option mreg)) :
    ∀ rr : builtin_res α,
      (∀ x, rr = .BR x → ∃ v, (constrainBuiltinResult (map_builtin_res d rr) cs).1 = .BR v) ∧
      (rr = .BR_none → (constrainBuiltinResult (map_builtin_res d rr) cs).1 = .BR_none)
  | .BR x => by
      refine ⟨fun _ _ => ?_, fun h => by cases h⟩
      cases cs <;> simp [map_builtin_res, constrainBuiltinResult]
  | .BR_none => ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | .BR_splitlong _ _ => ⟨fun _ h => (by cases h), fun h => (by cases h)⟩

/-! ## The builtin description, over a variable table -/

/-- `v` is a variable of `V` exactly as the range splitter creates it for `r`. -/
def LeafV (V : Array Variable) (T : RTLtyping.regenv) (r : Registers.reg) (v : Nat) : Prop :=
  V[v]? = some { type := T r }

/-- The positional description of the builtin `ext args res`. -/
def Desc (f : RTL.function) (T : RTLtyping.regenv) (V : Array Variable) (ext : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat) : Prop :=
  ∃ (ra : List (builtin_arg Registers.reg)) (rr : builtin_res Registers.reg) (s pc : RTL.node)
    (use dfn : Registers.reg → Nat),
    PTree.get pc f.fn_code = some (.Ibuiltin ext ra rr s) ∧
    params_of_builtin_args args = pinApply ((params_of_builtin_args ra).map use) (builtinConstraints ext).1 ∧
    params_of_builtin_res res = pinApply ((params_of_builtin_res rr).map dfn) (builtinConstraints ext).2 ∧
    (∀ x, rr = .BR x → ∃ v, res = .BR v) ∧ (rr = .BR_none → res = .BR_none) ∧
    (∀ r ∈ params_of_builtin_args ra, LeafV V T r (use r)) ∧
    (∀ x, rr = .BR x → LeafV V T x (dfn x))

/-- Every non-debug builtin `x` is described by `Desc`. -/
def PB (f : RTL.function) (T : RTLtyping.regenv) (V : Array Variable) (x : XInstruction) : Prop :=
  ∀ ext args res, x = .builtin ext args res → isDebug ext = false → Desc f T V ext args res

theorem LeafV.mono {V V' : Array Variable} {T : RTLtyping.regenv} {r : Registers.reg} {v : Nat}
    (h : LeafV V T r v) (he : Extends V V') : LeafV V' T r v := by
  have hv : v < V.size := (Array.getElem?_eq_some_iff.mp h).1
  unfold LeafV; rw [he.2 v hv]; exact h

theorem PB.mono {f : RTL.function} {T : RTLtyping.regenv} {V V' : Array Variable} {x : XInstruction}
    (h : PB f T V x) (he : Extends V V') : PB f T V' x := by
  intro ext args res hx hd
  obtain ⟨ra, rr, s, pc, use, dfn, h1, h2, h3, h4, h5, h6, h7⟩ := h ext args res hx hd
  exact ⟨ra, rr, s, pc, use, dfn, h1, h2, h3, h4, h5, fun r hr => (h6 r hr).mono he,
    fun x hx => (h7 x hx).mono he⟩

theorem pb_of_moves {f : RTL.function} {T : RTLtyping.regenv} {V : Array Variable}
    {r : List XInstruction} (h : AllMv (r.map xtok)) {x : XInstruction} (hx : x ∈ r) : PB f T V x := by
  intro ef a b he
  subst he
  have := h _ (List.mem_map_of_mem hx)
  cases this

theorem pb_of_mem_moves {f : RTL.function} {T : RTLtyping.regenv} {V : Array Variable}
    {r : List XInstruction} (h : AllMv (r.map xtok)) (s : RTL.node) :
    ∀ x ∈ r ++ [.branch s], PB f T V x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact pb_of_moves h hx
  · simp at hx; subst hx; intro _ _ _ h; cases h

/-- A range recorded for `r` in a typed map is the splitter's variable for `r`. -/
theorem root_leaf {types : RTLtyping.regenv} {R : RangeState} (hT : RangeTypes.TI types R)
    {map : IndexMap} (hmap : RangeTypes.MapT types R.variables map) (r : Registers.reg)
    (hc : map.contains (regKey r) = true) :
    LeafV R.variables types r (rangeRoot R.parents ((map[regKey r]?).getD 0)) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    (by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hc : (map[regKey r]?).isSome)
  unfold LeafV
  rw [hv]
  exact hT.root hmap r v hv

theorem ret_makeBlock_pb (cfg : Config.CompilerConfig) (f : RTL.function)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction)
    (pc : Foundation.Numbers.Rocq.Coq.positive) (hpc : PTree.get pc f.fn_code = some i)
    (V : Array Variable)
    (hku : ∀ r : Registers.reg, info.before.contains (regKey r) = true →
      LeafV V types r (rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)))
    (hkd : ∀ r : Registers.reg, info.definitions.contains (regKey r) = true →
      LeafV V types r (rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0))) :
    Ret (makeBlock cfg f.fn_sig types ranges info i) (fun xs => ∀ x ∈ xs, PB f types V x) := by
  cases i
  case Ibuiltin ef ra rr s =>
    unfold makeBlock
    simp only
    split
    · rename_i hchk
      refine Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
        ret_pure ?_
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      obtain ⟨hcu, hcd⟩ := hchk
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · exact pb_of_moves h1 hx
      · intro ef' a r he _
        cases he
        have hsh := constrainBuiltinResult_shape (fun register =>
          rangeRoot ranges.parents (info.definitions[regKey register]?.getD 0))
          (builtinConstraints ef).2 rr
        refine ⟨ra, rr, s, pc,
          fun register => rangeRoot ranges.parents (info.before[regKey register]?.getD 0),
          fun register => rangeRoot ranges.parents (info.definitions[regKey register]?.getD 0),
          hpc, ?_, ?_, hsh.1, hsh.2, ?_, ?_⟩
        · rw [constrainBuiltinArgs_pos, params_map_args]
        · rw [constrainBuiltinResult_pos, params_map_res]
        · intro r hr
          exact hku r (hcu r hr)
        · intro x hx
          subst hx
          exact hkd x (hcd x (by simp [RTL.instr_defs]))
      · exact pb_of_moves h2 hx
      · intro _ _ _ h; cases h
    · exact ret_throw _ _
  all_goals
    exact (ret_makeBlock cfg f.fn_sig types ranges info _).mono fun xs hT x hx ef a r he =>
      absurd (List.mem_map_of_mem (f := xtok) (he ▸ hx)) (tshaped_no_builtin hT (by
        intro _ _ _ _ h; cases h) ef)

/-- Every non-debug builtin of `buildXTL`'s output is described positionally. -/
theorem buildXTL_pb (cfg : Config.CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    {X : XFunction} (h : buildXTL cfg f types = .ok X) :
    ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, PB f types X.variables x := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := XTLFixed.ex_bind_eq_ok h
  have hty := splitLiveRanges_types hr
  have hins := splitLiveRanges_instructions hr
  obtain ⟨R, P, I⟩ := r
  simp only at hins hty
  subst hins
  dsimp only at h
  obtain ⟨a, hx, h⟩ := XTLFixed.ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hext : Extends R.variables st.variables := by
    have key : ∀ m : BuildM (Array XBlock), XTLFixed.Pres (PreI R.variables) m →
        m.run { variables := R.variables, fixedLocations := some fixedMachineLocations } =
          .ok (blocks, st) → PreI R.variables st := fun m hm hx => by
      unfold XTLFixed.Pres at hm
      exact hm _ ⟨⟨_, rfl⟩, Extends.refl _⟩ _ _ hx
    refine (key _ ?_ hx).2
    refine XTLFixed.pres_bind ?_ fun _ => ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine XTLFixed.pres_forIn' _ _ _ fun _ _ _ => ?_
      exact XTLFixed.pres_bind (pre_makeBlock ..) fun _ => XTLFixed.pres_pure _ _
    · pre_tac
  let Q : Array XBlock → Prop := fun arr =>
    ∀ b ∈ arr.toList, ∀ x ∈ b.instructions, PB f types R.variables x
  have hQ : Q blocks := by
    refine Ret.bind (P := Q) ?_ ?_ _ _ _ hx
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine (forIn'_ret (fun _ (arr : Array XBlock) => Q arr) _ [] _ _ ?_
        (by intro b hb; simp at hb)).mono fun _ h => h
      intro idx hidx arr pre hpre
      have hlt : idx < (PTree.elements f.fn_code).toArray.size := by
        simp [List.mem_range'_1] at hidx; exact hidx
      refine Ret.bind (ret_makeBlock_pb cfg f types R _ _
        ((PTree.elements f.fn_code).toArray[idx]'hlt).1
        (PTree.elements_complete_proof _ _ _ (by simp; exact List.getElem_mem _))
        R.variables
        (root_leaf hty (RangeTypes.entryOf_T hty idx).1)
        (root_leaf hty (RangeTypes.entryOf_T hty idx).2.2.2)) fun code hc =>
          ret_pure ⟨_, rfl, ?_⟩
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
        · exact pb_of_mem_moves hc _
      · exact ret_throw _ _
  intro blk hb x hx'
  exact (hQ blk hb x hx').mono hext

/-- Dead-code elimination keeps the description of non-debug builtins. -/
theorem eliminateInstruction_pb (F : XFunction) (f : RTL.function) (T : RTLtyping.regenv)
    (V : Array Variable) (x : XInstruction) (after : IndexSet) (hx : PB f T V x) :
    ∀ y ∈ eliminateInstruction F x after, PB f T V y := by
  have hnb : ∀ y : XInstruction, (∀ ef a r, y ≠ .builtin ef a r) → PB f T V y :=
    fun y hy ef a r he => absurd he (hy ef a r)
  cases x
  case builtin ef args res =>
    cases ef
    case EF_debug kind text types =>
      intro y hy
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy
      intro ef' a r he hd
      cases he
      simp [isDebug] at hd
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

theorem leafOK_of_leafV {O : XFunction} {T : RTLtyping.regenv} {r : Registers.reg} {v : Nat}
    (h : LeafV O.variables T r v) : LeafOK O T r v := by
  have hv : v < O.variables.size := (Array.getElem?_eq_some_iff.mp h).1
  unfold LeafOK variableInfo
  rw [h]
  exact ⟨hv, rfl, rfl⟩

/-- **Positional builtin leaves of the first-round XTL function.** -/
theorem orig_builtin {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
    {initial : XFunction}
    (hinit : buildXTL cfg source types = .ok initial) (L0 : Liveness)
    {j : Nat} {b0 : XBlock} {pre rest : List XInstruction} {ext : external_function}
    {args : List (builtin_arg Nat)} {res : builtin_res Nat}
    (hb0 : (eliminateDeadCode initial L0).1.blocks[j]? = some b0)
    (hs : b0.instructions = pre ++ .builtin ext args res :: rest)
    (hdbg : BuiltinFacts.isDebug ext = false) :
    ∃ (ra : List (builtin_arg Registers.reg)) (rr : builtin_res Registers.reg) (s pc : RTL.node)
      (use dfn : Registers.reg → Nat),
      Lib.Maps.PTree.get pc source.fn_code = some (.Ibuiltin ext ra rr s) ∧
      params_of_builtin_args args = pinApply ((params_of_builtin_args ra).map use) (builtinConstraints ext).1 ∧
      params_of_builtin_res res = pinApply ((params_of_builtin_res rr).map dfn) (builtinConstraints ext).2 ∧
      (∀ x, rr = .BR x → ∃ v, res = .BR v) ∧ (rr = .BR_none → res = .BR_none) ∧
      (∀ r ∈ params_of_builtin_args ra, LeafOK (eliminateDeadCode initial L0).1 types r (use r)) ∧
      (∀ x, rr = .BR x → LeafOK (eliminateDeadCode initial L0).1 types x (dfn x)) := by
  have hall := eliminateDeadCode_preserves initial L0 (PB source types initial.variables)
    (fun x A hx y hy => eliminateInstruction_pb initial source types _ x A hx y hy)
    (buildXTL_pb cfg source types hinit)
  have hmem : XInstruction.builtin ext args res ∈ b0.instructions := by
    rw [hs]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨ra, rr, s, pc, use, dfn, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hall b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0)) _ hmem ext args res rfl hdbg
  have hv : (eliminateDeadCode initial L0).1.variables = initial.variables :=
    XTLFixed.eliminateDeadCode_vars _ _
  refine ⟨ra, rr, s, pc, use, dfn, h1, h2, h3, h4, h5, fun r hr => ?_, fun x hx => ?_⟩
  · exact leafOK_of_leafV (hv ▸ h6 r hr)
  · exact leafOK_of_leafV (hv ▸ h7 x hx)

end CompCert4Lean.Allocator.Complete.D1Builtin
