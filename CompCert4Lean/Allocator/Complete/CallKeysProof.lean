import CompCert4Lean.Allocator.Complete.KeyAssembly

set_option autoImplicit false

/-!
# `CallKeys` from the key trace

`callKeys_of` gives every non-entry call, tail-call or builtin block of the final round the key
trace `KeyTraceProof.keys` as its `CallPremises.Trail`, and proves `CallCore` at its core. Its
destination, clobber, outgoing-slot and result parts hold by construction. The operand and target
keys come from `operand_key`. Two allocator statements cover the rest:

* `CallShapes`: the core has the RTL instruction's shape, with one call result, the RTL argument
  count, a matching target, the same builtin function, a matching builtin result, and the RTL
  builtin arguments' shapes and constants.
* `DebugKeys`: the kept operands of a debug annotation match the RTL operands as
  `CallPremises.DebugMatch` asks.

Both are checked on the corpus by `tests/allocator/keys/KeysProbe.lean`.
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof ShapeMatching CallPremises
open CompCert4Lean.Config (CompilerConfig)

/-! ## The statements -/

/-- A call target and its XTL counterpart have the same kind; symbols are equal. -/
def TgtShape : Sum reg ident → Sum Nat ident → Prop
  | .inl _, .inl _ => True
  | .inr id, .inr id' => id = id'
  | _, _ => False

/-- A builtin result and its XTL counterpart: both a register, or both none. -/
def ResShape : builtin_res reg → builtin_res Nat → Prop
  | .BR _, .BR _ | .BR_none, .BR_none => True
  | _, _ => False

/-- A builtin operand with its leaves forgotten. -/
def eraseArg {α : Type} (a : builtin_arg α) : builtin_arg Unit := map_builtin_arg (fun _ => ()) a

/-- Debug annotations. -/
def isDebug : external_function → Bool
  | .EF_debug .. => true
  | _ => false

/-- The XTL core of a call, tail-call or builtin block has the RTL instruction's shape. -/
def CallShape : RTL.instruction → XInstruction → Prop
  | .Icall _ ros args _ _, .call _ tgt locs results =>
      (∃ r, results = [r]) ∧ locs.length = args.length ∧ TgtShape ros tgt
  | .Itailcall _ ros args, .tailcall _ tgt locs => locs.length = args.length ∧ TgtShape ros tgt
  | .Ibuiltin ef' args res _, .builtin ef xargs xres => ef = ef' ∧ ResShape res xres ∧
      (isDebug ef' = false → args.map eraseArg = xargs.map eraseArg)
  | _, _ => True

/-- **Allocator statement.** The core of a call, tail-call or builtin block has the RTL
instruction's shape. -/
def CallShapes (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun _ _ _ b ins =>
    ∀ pre x post, b.instructions = pre ++ x :: post → CallShape ins x

/-- **Allocator statement.** The kept operands of a debug annotation match its RTL operands. -/
def DebugKeys (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) : Prop :=
  AtBlock cfg context f fun t origin i b ins =>
    ∀ pre x post, b.instructions = pre ++ x :: post →
    ∀ ef xargs xres, x = .builtin ef xargs xres →
    ∀ ef' args res s, ins = .Ibuiltin ef' args res s → isDebug ef' = true →
      DebugMatch env (keys cfg t origin ins i b.instructions pre.length)
        (liveAt t i b.instructions pre.length) args xargs

/-! ## Builtin operands -/

theorem params_length_of_erase {a : builtin_arg reg} {x : builtin_arg Nat}
    (h : eraseArg a = eraseArg x) :
    (params_of_builtin_arg a).length = (params_of_builtin_arg x).length := by
  induction a generalizing x with
  | BA_splitlong a b iha ihb | BA_addptr a b iha ihb =>
      cases x <;> simp only [eraseArg, map_builtin_arg, reduceCtorEq,
        builtin_arg.BA_splitlong.injEq, builtin_arg.BA_addptr.injEq] at h
      simp only [params_of_builtin_arg, List.length_append, iha h.1, ihb h.2]
  | _ => cases x <;> simp_all [eraseArg, map_builtin_arg, params_of_builtin_arg]

theorem argMatch_of {K : Nat → List Nat} {L : IndexSet} {a : builtin_arg reg}
    {x : builtin_arg Nat} (h : eraseArg a = eraseArg x)
    (hq : ∀ q ∈ (params_of_builtin_arg a).zip (params_of_builtin_arg x),
      q.2 ∈ L ∧ regKey q.1 ∈ K q.2) : ArgMatch K L a x := by
  induction a generalizing x with
  | BA r =>
      cases x <;> simp only [eraseArg, map_builtin_arg, reduceCtorEq] at h
      rename_i v
      have := hq (r, v) (by simp [params_of_builtin_arg]); exact .ba this.1 this.2
  | BA_splitlong a b iha ihb =>
      cases x <;> simp only [eraseArg, map_builtin_arg, reduceCtorEq,
        builtin_arg.BA_splitlong.injEq] at h
      simp only [params_of_builtin_arg] at hq
      rw [List.zip_append (params_length_of_erase h.1)] at hq
      exact .splitlong (iha h.1 fun q hq' => hq q (List.mem_append_left _ hq'))
        (ihb h.2 fun q hq' => hq q (List.mem_append_right _ hq'))
  | BA_addptr a b iha ihb =>
      cases x <;> simp only [eraseArg, map_builtin_arg, reduceCtorEq,
        builtin_arg.BA_addptr.injEq] at h
      simp only [params_of_builtin_arg] at hq
      rw [List.zip_append (params_length_of_erase h.1)] at hq
      exact .addptr (iha h.1 fun q hq' => hq q (List.mem_append_left _ hq'))
        (ihb h.2 fun q hq' => hq q (List.mem_append_right _ hq'))
  | _ =>
      cases x <;> simp only [eraseArg, map_builtin_arg, reduceCtorEq,
        builtin_arg.BA_int.injEq, builtin_arg.BA_long.injEq, builtin_arg.BA_float.injEq,
        builtin_arg.BA_single.injEq, builtin_arg.BA_loadstack.injEq,
        builtin_arg.BA_addrstack.injEq, builtin_arg.BA_loadglobal.injEq,
        builtin_arg.BA_addrglobal.injEq] at h
      all_goals first
        | (obtain ⟨rfl, rfl, rfl⟩ := h; constructor)
        | (obtain ⟨rfl, rfl⟩ := h; constructor)
        | (subst h; constructor)

theorem argsMatch_of {K : Nat → List Nat} {L : IndexSet} :
    ∀ {args : List (builtin_arg reg)} {xargs : List (builtin_arg Nat)},
    args.map eraseArg = xargs.map eraseArg →
    (∀ q ∈ (params_of_builtin_args args).zip (params_of_builtin_args xargs),
      q.2 ∈ L ∧ regKey q.1 ∈ K q.2) → ArgsMatch K L args xargs
  | [], [], _, _ => .nil
  | a :: args, x :: xargs, h, hq => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hq' : ∀ q ∈ (params_of_builtin_arg a ++ params_of_builtin_args args).zip
          (params_of_builtin_arg x ++ params_of_builtin_args xargs), q.2 ∈ L ∧ regKey q.1 ∈ K q.2 :=
        hq
      rw [List.zip_append (params_length_of_erase h.1)] at hq'
      exact .cons (argMatch_of h.1 fun q h' => hq' q (List.mem_append_left _ h'))
        (argsMatch_of h.2 fun q h' => hq' q (List.mem_append_right _ h'))
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

/-! ## Clearing -/

theorem clear_sub {c : Nat → Bool} {keep : Option Nat} {K : Nat → List Nat} {z k : Nat}
    (h : k ∈ clearKeys c keep K z) : k ∈ K z := by
  unfold clearKeys at h; split at h
  · simp at h
  · exact h

theorem clear_nil {c : Nat → Bool} {keep : Option Nat} {K K' : Nat → List Nat} {z : Nat}
    (hK : ∀ k ∈ K' z, k ∈ clearKeys c keep K z) (hz : some z ≠ keep) (hc : c z = true) :
    K' z = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro k hk
  have := hK k hk
  simp [clearKeys, hz, hc] at this

theorem builtinClobbered_of {ef : external_function} {m : mreg} (hm : m ∈ destroyed_by_builtin ef) :
    builtinClobbered ef (machineIndex m) = true := by
  simp only [builtinClobbered, List.any_eq_true, beq_iff_eq]; exact ⟨m, hm, rfl⟩

/-! ## Token positions -/

/-- The token the core of a call, tail-call or builtin block of `ins` has. -/
def CallTok : RTL.instruction → Tok → Prop
  | .Icall sg .., tk => tk = .call sg
  | .Itailcall sg .., tk => tk = .tailcall sg
  | .Ibuiltin ef .., tk => tk = .builtin ef
  | _, _ => False

theorem tok_call {ins : RTL.instruction} (hcl : CallLike ins) {T A B : List Tok} {y : Tok}
    (hT : TShaped ins T) (h : T = A ++ y :: B) (hy : y ≠ .mv) :
    (∃ s, y = .branch s) ∨ (CallTok ins y ∧ AllMv A) := by
  cases ins with
  | Icall sg ros args res s =>
      obtain ⟨ms, ms', hms, hms', hT⟩ := hT
      rcases class_core hms hms' hy (hT ▸ h) with ⟨rfl, rfl⟩ | rfl
      · exact .inr ⟨rfl, hms⟩
      · exact .inl ⟨s, rfl⟩
  | Itailcall sg ros args =>
      obtain ⟨ms, hms, hT⟩ := hT
      obtain ⟨rfl, rfl⟩ := class_last hms hy (hT ▸ h)
      exact .inr ⟨rfl, hms⟩
  | Ibuiltin ef args res s =>
      obtain ⟨ms, ms', hms, hms', hT⟩ := hT
      rcases class_core hms hms' hy (hT ▸ h) with ⟨rfl, rfl⟩ | rfl
      · exact .inr ⟨rfl, hms⟩
      · exact .inl ⟨s, rfl⟩
  | _ => exact absurd hcl id

/-! ## The field -/

/-- **`CallKeys`**, from the premises of its fields. -/
theorem callKeys_of {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hsimple : SimpleBuiltins f)
    (hR : RootDefs cfg context f) (hD : DefChains cfg context f) (hC : ClobberDead cfg context f)
    (hT : Terminal cfg context f) (hDW : ShapeWebs.DefWebs cfg context f)
    (hW : OperandChains.WrittenOperands cfg context f) (hS : StartArgs.StartChains cfg context f)
    (hCS : CallShapes cfg context f) (hDK : DebugKeys cfg context f env)
    (hty : KeysFit cfg context f env) :
    CallKeys cfg context f env := by
  intro t origin ht ho i b hb hi ins hget hcl
  have hsr := hsimple.at hget
  have hTs : TShaped ins (b.instructions.map xtok) :=
    (ShapeProof.trace_xshaped ht).shape b (ShapeProof.mem_of_get hb) ins hget
  have hne : b.instructions ≠ [] := by
    intro e; exact tshaped_ne_nil hTs (by rw [e]; rfl)
  refine ⟨keys cfg t origin ins i b.instructions, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact finish_field htype hR hD hC hT hDW t origin ht ho i b hb hi ins hget (.inr hcl) hsr
  · intro z _ k hk
    rwa [keys_zero cfg t origin ins i b.instructions hne] at hk
  · exact hty t origin ht ho htype i b hb hi ins hget
  · intro p hp hmv
    exact flow_of hmv (keys_succ_sub cfg t origin ins i b.instructions p hp) _
  · intro p hp s hbr
    have hK' := keys_succ_sub cfg t origin ins i b.instructions p hp
    rw [hbr] at hK'
    exact pass_of (fun _ => rfl) hK' _
  intro p hp
  obtain ⟨hsplit, hlen⟩ := split_at (xs := b.instructions) p hp
  have hK' := keys_succ_sub cfg t origin ins i b.instructions p hp
  have hmap : b.instructions.map xtok =
      (b.instructions.take p).map xtok ++ xtok b.instructions[p] ::
        (b.instructions.drop (p + 1)).map xtok := by
    have := congrArg (List.map xtok) hsplit
    rw [List.map_append, List.map_cons] at this
    exact this
  have hlive := liveAt_succ (t := t) (i := i) p hp
  have hDK' := hDK t origin ht ho i b hb hi ins hget (.inr hcl) hsr _ _ _ hsplit
  rw [hlen] at hDK'
  generalize b.instructions[p] = x at hsplit hK' hmap hlive hDK' ⊢
  have CS := hCS t origin ht ho i b hb hi ins hget (.inr hcl) hsr _ _ _ hsplit
  by_cases hmv : xtok x = .mv
  · cases x <;> simp [xtok] at hmv <;> trivial
  rcases tok_call hcl hTs hmap hmv with ⟨s, hs⟩ | ⟨hcore, hpre⟩
  · cases x <;> simp [xtok] at hs; trivial
  have hpre' : ∀ y ∈ b.instructions.take p, xtok y = .mv :=
    fun y hy => hpre _ (List.mem_map_of_mem hy)
  have opk : ∀ a v, (a, v) ∈ OperandChains.operandPairs ins x →
      regKey a ∈ keys cfg t origin ins i b.instructions p v := by
    intro a v hav
    have := operand_key hW hS ht ho hb hi hget (.inr hcl) hsplit hpre' hmv hav
    rwa [hlen] at this
  have addU : ∀ (l : List Nat) (A : IndexSet) v, v ∈ l → v ∈ addUses l A :=
    fun l A v hv => (LivenessSound.mem_addUses _ _ _).2 (.inr hv)
  -- the target, given its pair is an operand pair and its use is live
  have tgtk : ∀ ros tgt, TgtShape ros tgt →
      OperandChains.targetPairs ros tgt ⊆ OperandChains.operandPairs ins x →
      (∀ v ∈ targetUses tgt, v ∈ liveAt t i b.instructions p) →
      TargetKeys ros tgt (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p) := by
    intro ros tgt hsh hsub hl
    cases ros <;> cases tgt <;> simp only [TgtShape] at hsh
    · exact ⟨hl _ (by simp [targetUses]), opk _ _ (hsub (by simp [OperandChains.targetPairs]))⟩
    · exact hsh
  have argk : ∀ (args : List reg) (xargs : List Nat), xargs.length = args.length →
      args.zip xargs ⊆ OperandChains.operandPairs ins x →
      (∀ v ∈ xargs, v ∈ liveAt t i b.instructions p) →
      ArgKeys args xargs (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p) :=
    fun args xargs hl hsub hl' => ⟨hl, fun j h1 h2 =>
      ⟨hl' _ (List.getElem_mem h1), opk _ _ (hsub (zip_mem_of h2 h1))⟩⟩
  cases ins with
  | Icall sg ros args res s =>
      cases x <;> simp only [xtok, CallTok, Tok.call.injEq, reduceCtorEq] at hcore
      rename_i sg' tgt locs results
      obtain ⟨⟨r, rfl⟩, hl, hsh⟩ := CS
      have hK2 : ∀ z, ∀ k ∈ keys cfg t origin _ i b.instructions (p + 1) z,
          k ∈ defineKeys (some res) r (keys cfg t origin (.Icall sg ros args res s) i b.instructions p) z :=
        fun z k hk => clear_sub (hK' z k hk)
      have hlv : ∀ v ∈ locs ++ targetUses tgt, v ∈ liveAt t i b.instructions p := by
        intro v hv; rw [hlive]; exact addU _ _ v hv
      refine ⟨r, rfl, ⟨define_dest rfl hK2, define_other rfl hK2 _,
        argk args locs hl (fun q hq => by simp [OperandChains.operandPairs, hq])
          (fun v hv => hlv v (List.mem_append_left _ hv)), ?_⟩, ?_,
        tgtk ros tgt hsh (fun q hq => by simp [OperandChains.operandPairs, hq])
          (fun v hv => hlv v (List.mem_append_right _ hv))⟩
      · intro m hm _ hne
        exact clear_nil (hK' _) hne (by
          simp only [callClobbered, List.any_eq_true, beq_iff_eq, Bool.or_eq_true]
          exact .inl ⟨m, hm, rfl⟩)
      · intro z _ hz ofs ty hloc
        exact clear_nil (hK' _) (fun e => hz (Option.some.inj e))
          (by simp [callClobbered, outgoingVar, hloc])
  | Itailcall sg ros args =>
      cases x <;> simp only [xtok, CallTok, Tok.tailcall.injEq, reduceCtorEq] at hcore
      rename_i sg' tgt locs
      obtain ⟨hl, hsh⟩ := CS
      have hlv : ∀ v ∈ locs ++ targetUses tgt, v ∈ liveAt t i b.instructions p := by
        intro v hv; rw [hlive]; exact (LivenessSound.mem_setOfList _ _).2 hv
      exact ⟨argk args locs hl (fun q hq => by simp [OperandChains.operandPairs, hq])
          (fun v hv => hlv v (List.mem_append_left _ hv)),
        tgtk ros tgt hsh (fun q hq => by simp [OperandChains.operandPairs, hq])
          (fun v hv => hlv v (List.mem_append_right _ hv))⟩
  | Ibuiltin ef' args res s =>
      cases x <;> simp only [xtok, CallTok, Tok.builtin.injEq, reduceCtorEq] at hcore
      rename_i ef xargs xres
      obtain ⟨rfl, hres, hargs⟩ := CS
      clear hcore
      have hRK : ResKeys res xres (keys cfg t origin (.Ibuiltin ef args res s) i b.instructions p)
          (keys cfg t origin (.Ibuiltin ef args res s) i b.instructions (p + 1)) (liveAt t i b.instructions (p + 1)) ∧
          Killed (destroyed_by_builtin ef) (resVar xres) (keys cfg t origin (.Ibuiltin ef args res s) i b.instructions (p + 1))
            (liveAt t i b.instructions (p + 1)) := by
        cases res <;> cases xres <;> simp only [ResShape] at hres
        · rename_i r v
          have hK2 : ∀ z, ∀ k ∈ keys cfg t origin _ i b.instructions (p + 1) z,
              k ∈ defineKeys (some r) v (keys cfg t origin (.Ibuiltin ef args (.BR r) s) i
                b.instructions p) z :=
            fun z k hk => clear_sub (hK' z k hk)
          exact ⟨⟨define_dest rfl hK2, define_other rfl hK2 _⟩,
            fun m hm _ hne => clear_nil (hK' _) hne (builtinClobbered_of hm)⟩
        · exact ⟨fun z _ k hk => clear_sub (hK' z k hk),
            fun m hm _ _ => clear_nil (hK' _) (by simp) (builtinClobbered_of hm)⟩
      refine ⟨hRK.1, hRK.2, ?_⟩
      cases ef with
      | EF_debug kind text targs => exact hDK' _ _ _ rfl _ _ _ _ rfl rfl
      | _ =>
          refine argsMatch_of (hargs rfl) fun q hq => ⟨?_, opk _ _ (by simpa [OperandChains.operandPairs] using hq)⟩
          rw [hlive]; simp only [liveBefore]
          exact addU _ _ _ (List.of_mem_zip hq).2
  | _ => exact absurd hcl id

end CompCert4Lean.Allocator.Complete.KeyFinish
