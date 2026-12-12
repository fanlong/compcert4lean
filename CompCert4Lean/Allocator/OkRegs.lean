import CompCert4Lean.Allocator.D1Call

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

namespace CompCert4Lean.Allocator.OkRegs

open CompCert4Lean.Allocator XTLFixed SlotBuild BoundaryRegisters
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

end CompCert4Lean.Allocator.OkRegs
