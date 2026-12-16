import CompCert4Lean.Allocator.Complete.D1Call

set_option autoImplicit false

/-!
# Machine registers named by original code

`original_okRegs`: every register-fixed variable an instruction of a first-round block names is
fixed to `AX`, `BX` or a parameter register (`okRegs`). The registers come from the operation and
builtin constraints (`AX`, `BX`, `CX`, `DX`, `SI`, `DI`), the argument and parameter locations
(`D1Call.paramRegs`) and the result locations (`AX`, `X0`); everything else is a live-range root,
a fresh temporary or a stack slot, none of them register-fixed. So at most eight registers of a
class occur in original code (`okW_length`).
-/

namespace CompCert4Lean.Allocator.Complete.OkRegs

open CompCert4Lean.Allocator.Complete XTLFixed SlotBuild BoundaryRegisters
open Common.AST Backend Backend.Locations X86.Machregs

/-- The registers original code names. -/
def okRegs : List mreg := .AX :: .BX :: D1Call.paramRegs

/-- `x` is a variable of `V`, register-fixed only to a register of `okRegs`. -/
def OkV (V : Array Variable) (x : Nat) : Prop :=
  x < V.size ∧ ∀ r, fixedAt V x = some (.R r) → r ∈ okRegs

theorem okV_mono {a b : Array Variable} (he : Extends a b) {x : Nat} (h : OkV a x) : OkV b x := by
  refine ⟨Nat.lt_of_lt_of_le h.1 he.1, fun r hr => h.2 r ?_⟩
  unfold fixedAt at hr ⊢
  rwa [he.2 x h.1] at hr

theorem okV_unfixed {V : Array Variable} {x : Nat} (hx : x < V.size) (h : fixedAt V x = none) :
    OkV V x := ⟨hx, fun r hr => by rw [h] at hr; cases hr⟩

theorem okV_machine {V : Array Variable} (hm : MachineV V) {r : mreg} (hr : r ∈ okRegs) :
    OkV V (machineIndex r) := by
  refine ⟨(hm r).1, fun r' h => ?_⟩
  rw [(hm r).2] at h
  cases h
  exact hr

theorem fixedAt_lt {V : Array Variable} {x : Nat} {l : loc} (h : fixedAt V x = some l) :
    x < V.size := by
  unfold fixedAt at h
  cases hx : V[x]? with
  | none => rw [hx] at h; cases h
  | some _ => exact (Array.getElem?_eq_some_iff.1 hx).1

/-- A list of variables meeting `OkV`. -/
def OkL (V : Array Variable) (xs : List Nat) : Prop := ∀ x ∈ xs, OkV V x

theorem okL_mono {a b : Array Variable} (he : Extends a b) {xs : List Nat} (h : OkL a xs) :
    OkL b xs := fun x hx => okV_mono he (h x hx)

/-- The code `c` names only `OkV` variables. -/
def OkC (V : Array Variable) (c : List XInstruction) : Prop := ∀ i ∈ c, OkL V (instrVars i)

theorem okC_mono {a b : Array Variable} (he : Extends a b) {c : List XInstruction} (h : OkC a c) :
    OkC b c := fun i hi => okL_mono he (h i hi)

theorem okC_append {V : Array Variable} {c d : List XInstruction} (hc : OkC V c) (hd : OkC V d) :
    OkC V (c ++ d) := fun i hi => by
  rcases List.mem_append.1 hi with hi | hi
  · exact hc i hi
  · exact hd i hi

theorem okC_single {V : Array Variable} {i : XInstruction} (h : OkL V (instrVars i)) : OkC V [i] :=
  fun j hj => by rw [List.mem_singleton] at hj; subst hj; exact h

theorem okC_branch (V : Array Variable) (s : RTL.node) : OkC V [.branch s] :=
  okC_single fun x hx => by simp [instrVars] at hx

/-! ## Build steps -/

theorem ht_fresh_ok {Inv : Array Variable → Prop} (hR : Mono Inv) (t : typ) :
    HT Inv (fun x V => Inv V ∧ OkV V x) (fresh t) := by
  intro s hs hp a s' h
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  refine ⟨binv_push_unfixed hs t, Extends.push _ _, hR _ _ hp (Extends.push _ _),
    okV_unfixed (by simp) ?_⟩
  simp [fixedAt]

theorem moveList_vars {srcs dsts : List Nat} {c : List XInstruction} (h : moveList srcs dsts = .ok c) :
    ∀ i ∈ c, ∀ x ∈ instrVars i, x ∈ srcs ∨ x ∈ dsts := by
  intro i hi x hx
  obtain ⟨s, d, rfl, hs, hd⟩ := (moveList_ok h).2 i hi
  simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl hs
  · exact .inr hd

theorem ht_moves_ok {Inv : Array Variable → Prop} (srcs dsts : List Nat) :
    HT (fun V => Inv V ∧ OkL V srcs ∧ OkL V dsts) (fun c V => Inv V ∧ OkL V srcs ∧ OkL V dsts ∧
      OkC V c) (monadLift (moveList srcs dsts)) :=
  ht_lift fun c hc V h => ⟨h.1, h.2.1, h.2.2, fun i hi x hx => by
    rcases moveList_vars hc i hi x hx with hx | hx
    · exact h.2.1 x hx
    · exact h.2.2 x hx⟩

/-- `parallel` names its operands and fresh unfixed temporaries. -/
theorem ht_parallel_ok {Inv : Array Variable → Prop} (hR : Mono Inv) (srcs dsts : List Nat) :
    HT (fun V => Inv V ∧ OkL V srcs ∧ OkL V dsts) (fun c V => Inv V ∧ OkC V c)
      (parallel srcs dsts) := by
  have hM : Mono (fun V => Inv V ∧ OkL V srcs ∧ OkL V dsts) := fun V V' h he =>
    ⟨hR V V' h.1 he, okL_mono he h.2.1, okL_mono he h.2.2⟩
  unfold parallel
  by_cases hl : srcs.length = dsts.length
  · simp only [hl, beq_self_eq_true, ↓reduceIte]
    split
    · exact ht_pure fun V h => ⟨h.1, fun i hi => by cases hi⟩
    · exact ht_mono (ht_moves_ok (Inv := Inv) _ _) (fun _ h => h) fun _ _ h => ⟨h.1, h.2.2.2⟩
    · refine ht_bind (ht_fresh_ok hM _) fun it => ht_bind (ht_fresh_ok
        (Inv := fun V => (Inv V ∧ OkL V srcs ∧ OkL V dsts) ∧ OkV V it)
        (fun V V' h he => ⟨hM V V' h.1 he, okV_mono he h.2⟩) _) fun ft => ht_pure fun V h => ?_
      obtain ⟨⟨⟨hI, hs, hd⟩, hit⟩, hft⟩ := h
      refine ⟨hI, okC_single fun x hx => ?_⟩
      simp only [instrVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (hx | hx) | rfl | rfl
      · exact hs x hx
      · exact hd x hx
      · exact hit
      · exact hft
  · have : (srcs.length == dsts.length) = false := by simpa using hl
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false

theorem paramRegs_ok {r : mreg} (h : r ∈ D1Call.paramRegs) : r ∈ okRegs :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem ht_fixedPairs_ok {Inv : Array Variable → Prop} (hR : Mono Inv) (cfg : Config.CompilerConfig)
    (sg : signature) :
    HT Inv (fun xs V => Inv V ∧ OkL V xs ∧ FixedList V (X86.Conventions1.loc_arguments cfg sg) xs)
      (fixedPairs (X86.Conventions1.loc_arguments cfg sg)) :=
  ht_mono (ht_fixedPairs _ hR) (fun _ h => h) fun xs V h => ⟨h.1, fun x hx => by
    obtain ⟨p, hp, l, rfl, hl⟩ := D1Call.fixedList_mem h.2 x hx
    refine ⟨fixedAt_lt hl, fun r hr => ?_⟩
    rw [hl] at hr
    cases hr
    exact paramRegs_ok (D1Call.loc_arguments_regs cfg sg _ hp r rfl), h.2⟩

theorem resultLocation_ok (sign : signature) :
    ∃ m ∈ okRegs, resultLocation sign = pure (machineIndex m) := by
  unfold resultLocation
  simp only [X86.Conventions1.loc_result, X86_64.Archi.ptr64, ↓reduceIte,
    X86.Conventions1.loc_result_64]
  cases proj_sig_res sign <;> exact ⟨_, by simp [okRegs, D1Call.paramRegs], rfl⟩


/-! ## Constraints -/

theorem constrainRegisters_mem : ∀ {vs : List Nat} {cs : List (Option mreg)} {x : Nat},
    x ∈ constrainRegisters vs cs → x ∈ vs ∨ ∃ r, some r ∈ cs ∧ x = machineIndex r
  | [], _, _, h => by simp [constrainRegisters] at h
  | _ :: _, [], _, h => .inl (by simpa [constrainRegisters] using h)
  | v :: vs, c :: cs, x, h => by
      simp only [constrainRegisters, List.mem_cons] at h
      rcases h with h | h
      · cases c with
        | none => exact .inl (by simp [h])
        | some r => exact .inr ⟨r, List.mem_cons_self, by simpa using h⟩
      · rcases constrainRegisters_mem h with h | ⟨r, hr, rfl⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨r, List.mem_cons_of_mem _ hr, rfl⟩

theorem constrainBuiltinArg_mem : ∀ (a : builtin_arg Nat) (cs : List (Option mreg)) (x : Nat),
    x ∈ params_of_builtin_arg (constrainBuiltinArg a cs).1 →
      x ∈ params_of_builtin_arg a ∨ ∃ r, some r ∈ cs ∧ x = machineIndex r
  | .BA v, c :: cs, x, h => by
      simp only [constrainBuiltinArg, params_of_builtin_arg, List.mem_singleton] at h
      cases c with
      | none => exact .inl (by simp [params_of_builtin_arg, h])
      | some r => exact .inr ⟨r, List.mem_cons_self, by simpa using h⟩
  | .BA_splitlong hi lo, cs, x, h => by
      simp only [constrainBuiltinArg, params_of_builtin_arg, List.mem_append] at h
      rcases h with h | h
      · rcases constrainBuiltinArg_mem hi cs x h with h | h
        · exact .inl (by simp [params_of_builtin_arg, h])
        · exact .inr h
      · rcases constrainBuiltinArg_mem lo _ x h with h | ⟨r, hr, rfl⟩
        · exact .inl (by simp [params_of_builtin_arg, h])
        · exact .inr ⟨r, constrainBuiltinArg_rest hi cs r hr, rfl⟩
  | .BA_addptr hi lo, cs, x, h => by
      simp only [constrainBuiltinArg, params_of_builtin_arg, List.mem_append] at h
      rcases h with h | h
      · rcases constrainBuiltinArg_mem hi cs x h with h | h
        · exact .inl (by simp [params_of_builtin_arg, h])
        · exact .inr h
      · rcases constrainBuiltinArg_mem lo _ x h with h | ⟨r, hr, rfl⟩
        · exact .inl (by simp [params_of_builtin_arg, h])
        · exact .inr ⟨r, constrainBuiltinArg_rest hi cs r hr, rfl⟩
  | .BA _, [], x, h => .inl (by simpa [constrainBuiltinArg] using h)
  | .BA_int _, _, x, h | .BA_long _, _, x, h | .BA_float _, _, x, h | .BA_single _, _, x, h
  | .BA_loadstack _ _, _, x, h | .BA_addrstack _, _, x, h | .BA_loadglobal _ _ _, _, x, h
  | .BA_addrglobal _ _, _, x, h => .inl (by simpa [constrainBuiltinArg] using h)
where
  constrainBuiltinArg_rest : ∀ (a : builtin_arg Nat) (cs : List (Option mreg)) (r : mreg),
      some r ∈ (constrainBuiltinArg a cs).2 → some r ∈ cs
    | .BA _, _ :: cs, r, h => by simp only [constrainBuiltinArg] at h; exact List.mem_cons_of_mem _ h
    | .BA_splitlong hi lo, cs, r, h => by
        simp only [constrainBuiltinArg] at h
        exact constrainBuiltinArg_rest hi cs r (constrainBuiltinArg_rest lo _ r h)
    | .BA_addptr hi lo, cs, r, h => by
        simp only [constrainBuiltinArg] at h
        exact constrainBuiltinArg_rest hi cs r (constrainBuiltinArg_rest lo _ r h)
    | .BA _, [], _, h | .BA_int _, _, _, h | .BA_long _, _, _, h | .BA_float _, _, _, h
    | .BA_single _, _, _, h | .BA_loadstack _ _, _, _, h | .BA_addrstack _, _, _, h
    | .BA_loadglobal _ _ _, _, _, h | .BA_addrglobal _ _, _, _, h => by
        simpa [constrainBuiltinArg] using h

theorem constrainBuiltinArgs_mem : ∀ (as : List (builtin_arg Nat)) (cs : List (Option mreg)) (x : Nat),
    x ∈ params_of_builtin_args (constrainBuiltinArgs as cs).1 →
      x ∈ params_of_builtin_args as ∨ ∃ r, some r ∈ cs ∧ x = machineIndex r
  | [], _, x, h => by simp [constrainBuiltinArgs, params_of_builtin_args] at h
  | a :: as, cs, x, h => by
      simp only [constrainBuiltinArgs, params_of_builtin_args, List.foldr_cons, List.mem_append] at h
      rcases h with h | h
      · rcases constrainBuiltinArg_mem a cs x h with h | h
        · exact .inl (by simp [params_of_builtin_args, h])
        · exact .inr h
      · rcases constrainBuiltinArgs_mem as _ x h with h | ⟨r, hr, rfl⟩
        · exact .inl (by simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at h ⊢; exact .inr h)
        · exact .inr ⟨r, constrainBuiltinArg_mem.constrainBuiltinArg_rest a cs r hr, rfl⟩

theorem constrainBuiltinResult_mem : ∀ (a : builtin_res Nat) (cs : List (Option mreg)) (x : Nat),
    x ∈ params_of_builtin_res (constrainBuiltinResult a cs).1 →
      x ∈ params_of_builtin_res a ∨ ∃ r, some r ∈ cs ∧ x = machineIndex r
  | .BR v, c :: cs, x, h => by
      simp only [constrainBuiltinResult, params_of_builtin_res, List.mem_singleton] at h
      cases c with
      | none => exact .inl (by simp [params_of_builtin_res, h])
      | some r => exact .inr ⟨r, List.mem_cons_self, by simpa using h⟩
  | .BR _, [], x, h => .inl (by simpa [constrainBuiltinResult] using h)
  | .BR_none, _, x, h => .inl (by simpa [constrainBuiltinResult] using h)
  | .BR_splitlong hi lo, cs, x, h => by
      simp only [constrainBuiltinResult, params_of_builtin_res, List.mem_append] at h
      rcases h with h | h
      · rcases constrainBuiltinResult_mem hi cs x h with h | h
        · exact .inl (by simp [params_of_builtin_res, h])
        · exact .inr h
      · rcases constrainBuiltinResult_mem lo _ x h with h | ⟨r, hr, rfl⟩
        · exact .inl (by simp [params_of_builtin_res, h])
        · exact .inr ⟨r, res_rest hi cs r hr, rfl⟩
where
  res_rest : ∀ (a : builtin_res Nat) (cs : List (Option mreg)) (r : mreg),
      some r ∈ (constrainBuiltinResult a cs).2 → some r ∈ cs
    | .BR _, _ :: cs, r, h => by simp only [constrainBuiltinResult] at h; exact List.mem_cons_of_mem _ h
    | .BR_splitlong hi lo, cs, r, h => by
        simp only [constrainBuiltinResult] at h
        exact res_rest hi cs r (res_rest lo _ r h)
    | .BR _, [], _, h | .BR_none, _, _, h => by simpa [constrainBuiltinResult] using h

theorem operationConstraints_ok (op : X86.Op.operation) :
    (∀ r, some r ∈ (operationConstraints op).1 → r ∈ okRegs) ∧
      ∀ r, (operationConstraints op).2 = some r → r ∈ okRegs := by
  unfold operationConstraints
  split <;> simp [okRegs, D1Call.paramRegs]

theorem builtinConstraints_ok (ef : external_function) :
    (∀ r, some r ∈ (builtinConstraints ef).1 → r ∈ okRegs) ∧
      ∀ r, some r ∈ (builtinConstraints ef).2 → r ∈ okRegs := by
  unfold builtinConstraints
  split
  · split <;> simp [okRegs, D1Call.paramRegs]
  · split
    · simp [okRegs, D1Call.paramRegs]
    · split
      · simp [okRegs, D1Call.paramRegs]
      · split
        · simp [okRegs, D1Call.paramRegs]
        · split <;> simp [okRegs, D1Call.paramRegs]
  · simp


/-! ## `makeBlock` -/

theorem machineV_mono {a b : Array Variable} (he : Extends a b) (h : MachineV a) : MachineV b :=
  fun m => ⟨Nat.lt_of_lt_of_le (h m).1 he.1, by unfold fixedAt; rw [he.2 _ (h m).1]; exact (h m).2⟩

/-- The precondition of a block build: the variables extend the range table's, and machine
registers are fixed to themselves. -/
def Pre (R : Array Variable) (V : Array Variable) : Prop := Extends R V ∧ MachineV V

theorem pre_mono (R : Array Variable) : Mono (Pre R) := fun _ _ h he =>
  ⟨h.1.trans he, machineV_mono he h.2⟩

theorem okL_cons {V : Array Variable} {x : Nat} {xs : List Nat} (hx : OkV V x) (hxs : OkL V xs) :
    OkL V (x :: xs) := fun y hy => by
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hxs y hy

theorem okL_append {V : Array Variable} {xs ys : List Nat} (hx : OkL V xs) (hy : OkL V ys) :
    OkL V (xs ++ ys) := fun z hz => by
  rcases List.mem_append.1 hz with hz | hz
  · exact hx z hz
  · exact hy z hz

theorem okL_constrain {V : Array Variable} (hm : MachineV V) {vs : List Nat}
    {cs : List (Option mreg)} (hv : OkL V vs) (hc : ∀ r, some r ∈ cs → r ∈ okRegs) :
    OkL V (constrainRegisters vs cs) := fun x hx => by
  rcases constrainRegisters_mem hx with hx | ⟨r, hr, rfl⟩
  · exact hv x hx
  · exact okV_machine hm (hc r hr)

theorem ht_makeBlock_ok (cfg : Config.CompilerConfig) (sg : signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (ins : RTL.instruction)
    (huse : ∀ r, info.before.contains (regKey r) = true →
      OkV ranges.variables (rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)))
    (hdef : ∀ r, info.definitions.contains (regKey r) = true →
      OkV ranges.variables (rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)))
    (hsimple : ∀ ef args res s, ins = .Ibuiltin ef args res s → KeyFinish.SimpleRes res) :
    HT (Pre ranges.variables) (fun code V => OkC V code)
      (makeBlock cfg sg types ranges info ins) := by
  have hM := pre_mono ranges.variables
  unfold makeBlock
  split
  all_goals
    dsimp only
    split
    rotate_left
    · exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false
  all_goals
    rename_i hguard
    simp only [Bool.and_eq_true, List.all_eq_true] at hguard
    have hu : ∀ V, Pre ranges.variables V → ∀ r ∈ RTL.instr_uses _, OkV V _ :=
      fun V hV r hr => okV_mono hV.1 (huse r (hguard.1 r hr))
    have hd : ∀ V, Pre ranges.variables V → ∀ r ∈ (RTL.instr_defs _).toList, OkV V _ :=
      fun V hV r hr => okV_mono hV.1 (hdef r (hguard.2 r hr))
    simp only [RTL.instr_uses, RTL.instr_defs, Option.toList_some, List.mem_singleton,
      forall_eq] at hu hd
  case h_1.isTrue => exact ht_pure fun V _ => okC_branch V _
  case h_2.isTrue =>
    refine ht_bind (ht_mono (ht_moves_ok (Inv := Pre ranges.variables) _ _)
      (fun V h => ⟨h, ?_, ?_⟩) fun _ _ h => h) fun c => ht_pure fun V h =>
        okC_append h.2.2.2 (okC_branch V _)
    · exact okL_cons (hu V h) fun _ h => by cases h
    · exact okL_cons (hd V h) fun _ h => by cases h
  case h_4.isTrue =>
    exact ht_pure fun V h => okC_append (okC_single (okL_cons (hd V h) fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact hu V h r hr)) (okC_branch V _)
  case h_5.isTrue =>
    exact ht_pure fun V h => okC_append (okC_single (okL_cons (hu V h _ List.mem_cons_self)
      fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact hu V h r (List.mem_cons_of_mem _ hr)))
      (okC_branch V _)
  case h_9.isTrue =>
    exact ht_pure fun V h => okC_single fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact hu V h r hr
  case h_10.isTrue =>
    exact ht_pure fun V h => okC_single (okL_cons (hu V h) fun _ h => by cases h)
  case h_11.isTrue =>
    exact ht_pure fun V h => okC_single fun x hx => by cases hx
  case h_12.isTrue =>
    obtain ⟨m, hm, hm'⟩ := resultLocation_ok sg
    rw [hm', pure_bind]
    refine ht_bind (ht_mono (ht_parallel_ok hM _ _) (fun V h => ⟨h, okL_cons (hu V h) (fun _ h => by
      cases h), okL_cons (okV_machine h.2 hm) (fun _ h => by cases h)⟩) fun _ _ h => h) fun c =>
        ht_pure fun V h => okC_append h.2 (okC_single (okL_cons (okV_machine h.1.2 hm)
          fun _ h => by cases h))
  case h_7.isTrue =>
    rename_i sg' callee args
    refine ht_bind (ht_fixedPairs_ok hM cfg sg') fun locs => ?_
    refine ht_bind (ht_mono (ht_parallel_ok (Inv := fun V => Pre ranges.variables V ∧ OkL V locs)
      (fun V V' h he => ⟨hM V V' h.1 he, okL_mono he h.2⟩) _ _)
      (fun V h => ⟨⟨h.1, h.2.1⟩, fun x hx => ?_, h.2.1⟩) fun _ _ h => h) fun c =>
        ht_pure fun V h => okC_append h.2 (okC_single (okL_append ?_ h.1.2))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      cases callee <;> simp only at hu
      · exact hu V h.1 r (List.mem_cons_of_mem _ hr)
      · exact hu V h.1 r hr
    · cases callee <;> simp only at hu
      · exact okL_cons (hu V h.1.1 _ List.mem_cons_self) fun _ h => by cases h
      · exact fun _ h => by cases h
  case h_6.isTrue =>
    rename_i sg' callee args dst succ
    obtain ⟨m, hm, hm'⟩ := resultLocation_ok sg'
    refine ht_bind (ht_fixedPairs_ok hM cfg sg') fun locs => ?_
    rw [hm', pure_bind]
    have hargs : ∀ V, Pre ranges.variables V →
        OkL V (args.map fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) := by
      intro V h x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      cases callee <;> simp only at hu
      · exact hu V h r (List.mem_cons_of_mem _ hr)
      · exact hu V h r hr
    refine ht_bind (ht_mono (ht_parallel_ok (Inv := fun V => Pre ranges.variables V ∧ OkL V locs)
      (fun V V' h he => ⟨hM V V' h.1 he, okL_mono he h.2⟩) _ _)
      (fun V h => ⟨⟨h.1, h.2.1⟩, hargs V h.1, h.2.1⟩) fun _ _ h => h) fun c1 => ?_
    refine ht_bind (ht_mono (ht_parallel_ok
      (Inv := fun V => (Pre ranges.variables V ∧ OkL V locs) ∧ OkC V c1)
      (fun V V' h he => ⟨⟨hM V V' h.1.1 he, okL_mono he h.1.2⟩, okC_mono he h.2⟩) _ _)
      (fun V h => ⟨h, okL_cons (okV_machine h.1.1.2 hm) (fun _ h => by cases h),
        okL_cons (hd V h.1.1) (fun _ h => by cases h)⟩) fun _ _ h => h) fun c2 =>
      ht_pure fun V h => ?_
    obtain ⟨⟨⟨hP, hl⟩, h1⟩, h2⟩ := h
    simp only [List.append_assoc]
    refine okC_append h1 (okC_append (okC_single ?_) (okC_append h2 (okC_branch V _)))
    refine okL_append (okL_append ?_ hl) (okL_cons (okV_machine hP.2 hm) fun _ h => by cases h)
    cases callee <;> simp only [targetUses] at hu ⊢
    · exact okL_cons (hu V hP _ List.mem_cons_self) fun _ h => by cases h
    · exact fun _ h => by cases h
  case h_8.isTrue =>
    rename_i e args res succ
    have hsr := hsimple e args res succ rfl
    have hA : ∀ V, Pre ranges.variables V → OkL V (params_of_builtin_args (args.map (map_builtin_arg
        fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)))) := by
      intro V h x hx
      rw [params_of_map_builtin_args] at hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hu V h r hr
    have hR : ∀ V, Pre ranges.variables V → OkL V (params_of_builtin_res (map_builtin_res
        (fun r => rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)) res)) := by
      intro V h
      cases res with
      | BR r => exact okL_cons (by simpa using hd V h) fun _ h => by cases h
      | BR_none => exact fun _ h => by cases h
      | BR_splitlong => exact hsr.elim
    have hbc := builtinConstraints_ok e
    generalize builtinConstraints e = bc at hbc
    obtain ⟨ac, rc⟩ := bc
    dsimp only
    generalize args.map (map_builtin_arg
        fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) = A at hA
    generalize map_builtin_res
        (fun r => rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)) res = B at hR
    have hCA : ∀ V, Pre ranges.variables V → OkL V (params_of_builtin_args (constrainBuiltinArgs A ac).1) :=
      fun V h x hx => by
        rcases constrainBuiltinArgs_mem A ac x hx with hx | ⟨r, hr, rfl⟩
        · exact hA V h x hx
        · exact okV_machine h.2 (hbc.1 r hr)
    have hCB : ∀ V, Pre ranges.variables V → OkL V (params_of_builtin_res (constrainBuiltinResult B rc).1) :=
      fun V h x hx => by
        rcases constrainBuiltinResult_mem B rc x hx with hx | ⟨r, hr, rfl⟩
        · exact hR V h x hx
        · exact okV_machine h.2 (hbc.2 r hr)
    refine ht_bind (ht_mono (ht_moves_ok (Inv := Pre ranges.variables) _ _)
      (fun V h => ⟨h, hA V h, hCA V h⟩) fun _ _ h => h) fun c1 => ?_
    refine ht_bind (ht_mono (ht_moves_ok (Inv := fun V => Pre ranges.variables V ∧ OkC V c1) _ _)
      (fun V h => ⟨⟨h.1, h.2.2.2⟩, hCB V h.1, hR V h.1⟩) fun _ _ h => h) fun c2 =>
        ht_pure fun V h => ?_
    simp only [List.append_assoc]
    refine okC_append h.1.2 (okC_append (okC_single ?_) (okC_append h.2.2.2 (okC_branch V _)))
    simp only [instrVars]
    exact okL_append (hCA V h.1.1) (hCB V h.1.1)
  case h_3.isTrue =>
    rename_i op args dst succ _
    have hoc := operationConstraints_ok op
    generalize operationConstraints op = oc at hoc
    obtain ⟨ac, rc⟩ := oc
    dsimp only
    have hS : ∀ V, Pre ranges.variables V →
        OkL V (args.map fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) := by
      intro V h x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hu V h r hr
    have hD : ∀ V, Pre ranges.variables V →
        OkV V (rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0)) := hd
    have K : ∀ (aa : List Nat) (ar : Nat) (P : Array Variable → Prop),
        (∀ V, P V → Pre ranges.variables V ∧ OkL V aa ∧ OkV V ar) → Mono P →
        HT P (fun code V => OkC V code) (do
          let a ← (liftM (moveList (args.map fun r =>
            rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) aa) : BuildM _)
          let b ← (liftM (moveList [ar]
            [rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0)]) : BuildM _)
          pure (a ++ [XInstruction.op op aa ar] ++ b ++ [XInstruction.branch succ])) := by
      intro aa ar P hP _
      refine ht_bind (ht_mono (ht_moves_ok (Inv := P) _ _)
        (fun V h => ⟨h, hS V (hP V h).1, (hP V h).2.1⟩) fun _ _ h => h) fun c1 => ?_
      refine ht_bind (ht_mono (ht_moves_ok (Inv := fun V => P V ∧ OkC V c1) _ _)
        (fun V h => ⟨⟨h.1, h.2.2.2⟩, okL_cons (hP V h.1).2.2 (fun _ h => by cases h),
          okL_cons (hD V (hP V h.1).1) (fun _ h => by cases h)⟩) fun _ _ h => h) fun c2 =>
          ht_pure fun V h => ?_
      simp only [List.append_assoc]
      refine okC_append h.1.2 (okC_append (okC_single ?_) (okC_append h.2.2.2 (okC_branch V _)))
      exact okL_cons (hP V h.1.1).2.2 (hP V h.1.1).2.1
    have hCA : ∀ V, Pre ranges.variables V → OkL V (constrainRegisters
        (args.map fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) ac) :=
      fun V h => okL_constrain h.2 (hS V h) hoc.1
    have hCR : ∀ V, Pre ranges.variables V → OkV V ((rc.map machineIndex).getD
        (rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0))) := by
      intro V h
      cases rc with
      | none => exact hD V h
      | some r => exact okV_machine h.2 (hoc.2 r rfl)
    split
    · refine ht_bind (ht_fresh_ok hM _) fun t => ?_
      rw [pure_bind]
      refine K _ t _ (fun V h => ⟨h.1, okL_cons h.2 fun x hx =>
        hCA V h.1 x (List.mem_of_mem_tail hx), h.2⟩) fun V V' h he => ⟨hM V V' h.1 he, okV_mono he h.2⟩
    · rw [pure_bind]
      exact K _ _ _ (fun V h => ⟨h, hCA V h, hCR V h⟩) hM

/-! ## `buildXTL` -/

theorem loc_parameters_regs (cfg : Config.CompilerConfig) (sg : signature) :
    ∀ p ∈ Conventions.loc_parameters cfg sg, ∀ r, p = .One (.R r) → r ∈ okRegs := by
  intro p hp r hr
  simp only [Conventions.loc_parameters, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  cases q with
  | One l =>
      cases l with
      | R r' =>
          simp only [map_rpair, Conventions.parameter_of_argument, rpair.One.injEq,
            loc.R.injEq] at hr
          subst hr
          exact paramRegs_ok (D1Call.loc_arguments_regs cfg sg _ hq _ rfl)
      | S sl n ty =>
          cases sl <;> simp [map_rpair, Conventions.parameter_of_argument] at hr
  | Twolong _ _ => simp [map_rpair] at hr

theorem ht_fixedPairs_params {Inv : Array Variable → Prop} (hR : Mono Inv) (cfg : Config.CompilerConfig)
    (sg : signature) :
    HT Inv (fun xs V => Inv V ∧ OkL V xs ∧ FixedList V (Conventions.loc_parameters cfg sg) xs)
      (fixedPairs (Conventions.loc_parameters cfg sg)) :=
  ht_mono (ht_fixedPairs _ hR) (fun _ h => h) fun xs V h => ⟨h.1, fun x hx => by
    obtain ⟨p, hp, l, rfl, hl⟩ := D1Call.fixedList_mem h.2 x hx
    refine ⟨fixedAt_lt hl, fun r hr => ?_⟩
    rw [hl] at hr
    cases hr
    exact loc_parameters_regs cfg sg _ hp r rfl, h.2⟩

/-- Every variable of every block `buildXTL` builds is unfixed or fixed to a register of
`okRegs` (or a stack slot). -/
theorem buildXTL_ok {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f)
    (hsimple : KeyFinish.SimpleBuiltins src) :
    ∀ b ∈ f.blocks.toList, OkC f.variables b.instructions := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hr
  obtain ⟨-, hI, -⟩ := EntryLiveRoots.splitLiveRanges_unfold hr
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hroot : ∀ {i k}, owner i = some k → OkV R.variables (rangeRoot R.parents i) := fun hk =>
    okV_unfixed (EntryBlockProof.root_unfixed hown hk).1 (EntryBlockProof.root_unfixed hown hk).2
  have huse : ∀ (j : Nat) (r : Registers.reg),
      ((R.entries[j]?.getD {}).before).contains (regKey r) = true →
      OkV R.variables (rangeRoot R.parents (((R.entries[j]?.getD {}).before[regKey r]?).getD 0)) := by
    intro j r hc
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc
    rw [hi, Option.getD_some]
    exact hroot ((hown.entries j).1 _ _ hi)
  have hdef : ∀ (j : Nat) (r : Registers.reg),
      ((R.entries[j]?.getD {}).definitions).contains (regKey r) = true →
      OkV R.variables
        (rangeRoot R.parents (((R.entries[j]?.getD {}).definitions[regKey r]?).getD 0)) := by
    intro j r hc
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc
    rw [hi, Option.getD_some]
    exact hroot ((hown.entries j).2.2.2 _ _ hi)
  have hparam : ∀ r ∈ src.fn_params, OkV R.variables (rangeRoot R.parents ((P[regKey r]?).getD 0)) := by
    intro r hm
    obtain ⟨i, hi⟩ := EntryBlockProof.splitLiveRanges_params hr r hm
    rw [hi, Option.getD_some]
    exact hroot (hgood _ _ hi)
  let Inv : Array XBlock → Array Variable → Prop := fun bs V =>
    Pre R.variables V ∧ ∀ b ∈ bs.toList, OkC V b.instructions
  have hInv : ∀ bs, Mono (Inv bs) := fun _ V V' h he =>
    ⟨pre_mono _ V V' h.1 he, fun b hb => okC_mono he (h.2 b hb)⟩
  have hB := binv_init hV
  refine ((?_ : HT (Inv #[]) (fun bs V => ∀ b ∈ bs.toList, OkC V b.instructions) _) _
    hB ⟨⟨Extends.refl _, hB.choose_spec.2.2.2.2⟩, by simp⟩ _ _ hx).2.2
  refine ht_bind (Q1 := Inv) ?_ fun bs => ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ht_forIn' Inv _ _ _ fun i hi bs => ?_
    have hi' : i < I.size := by simpa using hi
    have hs : ∀ ef args res s, (I[i]'hi').2 = .Ibuiltin ef args res s → KeyFinish.SimpleRes res := by
      intro ef args res s he
      have hmem : (I[i]'hi') ∈ (Lib.Maps.PTree.elements src.fn_code) := by
        have hT : I.toList = Lib.Maps.PTree.elements src.fn_code := by rw [hI]
        have := Array.mem_toList_iff.2 (Array.getElem_mem hi')
        rwa [hT] at this
      have hget : Lib.Maps.PTree.get (I[i]'hi').1 src.fn_code = some (I[i]'hi').2 :=
        Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
      rw [he] at hget
      exact hsimple _ _ _ _ _ hget
    refine ht_bind (ht_mono (ht_frame (F := Inv bs)
      (ht_makeBlock_ok cfg src.fn_sig types R _ _ (huse i) (hdef i) hs) (hInv bs))
      (fun V h => ⟨h.1, h⟩) (fun _ _ h => h)) fun code =>
        ht_pure fun V h => ⟨h.2.1, fun b hb => ?_⟩
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact h.2.2 b hb
    · exact h.1
  · split
    · refine ht_bind (ht_fixedPairs_params (hInv bs) _ _) fun locs => ?_
      refine ht_bind (ht_mono (ht_parallel_ok (Inv := fun V => Inv bs V ∧ OkL V locs)
        (fun V V' h he => ⟨hInv bs V V' h.1 he, okL_mono he h.2⟩) _ _)
        (fun V h => ⟨⟨h.1, h.2.1⟩, h.2.1, fun x hx => ?_⟩) fun _ _ h => h) fun code => ?_
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact okV_mono h.1.1.1 (hparam r hr)
      refine ht_pure fun V h => fun b hb => ?_
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · rcases mem_modify hb with hb | ⟨b0, hb0, rfl⟩
        · exact h.1.1.2 b hb
        · exact h.1.1.2 b0 hb0
      · exact okC_append h.2 (okC_branch V _)
    · exact ht_throw _

/-- **The registers of the original code.** After `buildXTL` and dead-code elimination, every
register-fixed variable an instruction names is fixed to a register of `okRegs`: `AX`, `BX` or a
parameter register. -/
theorem original_okRegs : ∀ {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction}, buildXTL cfg source types = .ok initial →
    KeyFinish.SimpleBuiltins source → ∀ (L0 : Liveness) (k : Nat) (b : XBlock),
    (eliminateDeadCode initial L0).1.blocks[k]? = some b → ∀ i ∈ b.instructions,
    ∀ x ∈ instrVars i, ∀ r, fixedAt initial.variables x = some (.R r) → r ∈ okRegs := by
  intro cfg source types initial hinit hsimple L0 k b hb i hi x hx r hr
  have H := eliminateDeadCode_preserves initial L0 (fun i => OkL initial.variables (instrVars i))
    (fun i A h y hy v hv => h v (IncomingProof.eliminateInstruction_vars initial i A y hy v hv))
    (fun bl hbl i hi => buildXTL_ok hinit hsimple bl hbl i hi)
  exact (H b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb)) i hi x hx).2 r hr

/-- The `okRegs` registers of class `c`, as variables. -/
def okW (c : Nat) : List Nat := (okRegs.filter (fun r => machineClass r == c)).map machineIndex

theorem okRegs_class_le (c : Nat) : (okRegs.filter (fun r => machineClass r == c)).length ≤ 8 := by
  rcases Nat.lt_or_ge c 2 with h | h
  · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> decide
  · have : ∀ r, (machineClass r == c) = false := fun r => by
      cases r <;> simp only [machineClass, beq_eq_false_iff_ne] <;> omega
    simp [this, okRegs, D1Call.paramRegs]

theorem okW_length (c : Nat) : (okW c).length ≤ 8 := by
  rw [okW, List.length_map]; exact okRegs_class_le c

end CompCert4Lean.Allocator.Complete.OkRegs
