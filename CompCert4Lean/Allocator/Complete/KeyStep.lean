import CompCert4Lean.Allocator.Complete.KeyFinishField
import CompCert4Lean.Allocator.Complete.StartArgsProof
import CompCert4Lean.Allocator.Complete.ShapeProof

set_option autoImplicit false

/-!
# The `step` field of the key trace, for covered blocks

Each instruction of a covered block relates consecutive maps of `KeyTraceProof.keys` as
`ShapeKeys.LocalKeys` asks. Moves, branches and the definition parts hold by construction. The
operand keys come from `OperandChains.WrittenOperands` and `StartArgs.StartChains`. Two small
allocator statements cover the rest:

* `KilledDead`: a machine register an operation, load, store, condition or jump table destroys
  is dead after it, unless it is the result.
* `CoreFacts`: the core's operand lists have the RTL lengths, an operation's or load's
  destination is live after it, and a returned value is in the result register.

Both are checked on the corpus by `tests/allocator/keys/KeysProbe.lean`.
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof ShapeMatching
open CompCert4Lean.Config (CompilerConfig)

/-- The machine registers a non-call core instruction destroys. -/
def destroyedBy : XInstruction → List mreg
  | .op op _ _ => destroyed_by_op op
  | .load chunk addr _ _ => destroyed_by_load chunk addr
  | .store chunk addr _ _ => destroyed_by_store chunk addr
  | .cond c _ _ _ => destroyed_by_cond c
  | .jumptable _ _ => destroyed_by_jumptable
  | _ => []

/-- **Allocator statement.** A machine register an operation, load, store, condition or jump
table destroys is dead after it, unless it is the result. -/
def KilledDead (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t _ i b _ =>
    ∀ pre x post, b.instructions = pre ++ x :: post →
    ∀ m ∈ destroyedBy x, machineIndex m ∈ liveAt t i b.instructions (pre.length + 1) →
      some (machineIndex m) = coreDest x

/-- The core's operand lists have the RTL instruction's lengths. -/
def ArgLength : RTL.instruction → XInstruction → Prop
  | .Iload _ _ args _ _, .load _ _ xargs _ | .Icond _ args _ _, .cond _ xargs _ _ =>
      xargs.length = args.length
  | .Istore _ _ args _ _, .store _ _ xargs _ => xargs.length = args.length
  | _, _ => True

/-- A returned value is in the result register. -/
def RetFixed (t : Trace) (sg : signature) : RTL.instruction → XInstruction → Prop
  | .Ireturn (some _), .ret rs => ∃ r m, rs = [r] ∧
      X86.Conventions1.loc_result sg = .One m ∧ t.coloring.locations[r]? = some (.R m)
  | _, _ => True

/-- **Allocator statement.** Operand lengths, live destinations and the returned register of a
block's core. -/
def CoreFacts (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t _ i b ins =>
    ∀ pre x post, b.instructions = pre ++ x :: post →
      ArgLength ins x ∧ RetFixed t f.fn_sig ins x ∧
      ∀ d, coreDest x = some d → (∃ op xa, x = .op op xa d) ∨ (∃ c a xa, x = .load c a xa d) →
        d ∈ liveAt t i b.instructions (pre.length + 1)

/-! ## Token positions -/

/-- The token the core of a covered block of `ins` has. -/
def CoreTok : RTL.instruction → Tok → Prop
  | .Iop op args _ _, tk => tk = .op op args.length
  | .Iload chunk addr _ _ _, tk => tk = .load chunk addr
  | .Istore chunk addr _ _ _, tk => tk = .store chunk addr
  | .Icond c _ s1 s2, tk => tk = .cond c s1 s2
  | .Ijumptable _ tbl, tk => tk = .jumptable tbl
  | .Ireturn _, tk => tk = .ret
  | _, _ => False

theorem split_mv {ms R A B : List Tok} {y : Tok} (hms : AllMv ms) (hy : y ≠ .mv)
    (h : A ++ y :: B = ms ++ R) : ∃ A', A = ms ++ A' ∧ A' ++ y :: B = R := by
  rcases List.append_eq_append_iff.1 h with ⟨c, hms', hc⟩ | ⟨c, hA, hc⟩
  · cases c with
    | nil => exact ⟨[], by simpa using hms'.symm, by simpa using hc⟩
    | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at hc
        exact absurd (hms c (by rw [hms']; simp)) (hc.1 ▸ hy)
  · exact ⟨c, hA, hc.symm⟩

theorem split_last {A B : List Tok} {y z : Tok} (h : A ++ y :: B = [z]) : A = [] ∧ y = z := by
  cases A with
  | nil => simp at h; exact ⟨rfl, h.1⟩
  | cons a A => cases A <;> simp at h

theorem split_core {A B R : List Tok} {y c : Tok} (hR : AllMv R) (hy : y ≠ .mv) {z : Tok}
    (h : A ++ y :: B = c :: (R ++ [z])) : (A = [] ∧ y = c) ∨ y = z := by
  cases A with
  | nil => simp at h; exact .inl ⟨rfl, h.1⟩
  | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨A', -, h'⟩ := split_mv hR hy h.2
      exact .inr (split_last h').2

/-- A block `ms ++ [z]` of moves and one last token. -/
theorem class_last {ms A B : List Tok} {y z : Tok} (hms : AllMv ms) (hy : y ≠ .mv)
    (h : ms ++ [z] = A ++ y :: B) : A = ms ∧ y = z := by
  obtain ⟨A', hA, h'⟩ := split_mv hms hy h.symm
  obtain ⟨rfl, rfl⟩ := split_last h'
  exact ⟨by simpa using hA, rfl⟩

/-- A block `ms ++ c :: ms' ++ [z]`. -/
theorem class_core {ms ms' A B : List Tok} {y c z : Tok} (hms : AllMv ms) (hms' : AllMv ms')
    (hy : y ≠ .mv) (h : ms ++ c :: ms' ++ [z] = A ++ y :: B) : (A = ms ∧ y = c) ∨ y = z := by
  obtain ⟨A', hA, h'⟩ := split_mv (R := c :: (ms' ++ [z])) hms hy (by rw [← h]; simp)
  rcases split_core hms' hy h' with ⟨h1, h2⟩ | h2
  · subst h1; exact .inl ⟨by simpa using hA, h2⟩
  · exact .inr h2

/-- In a covered block, a non-move token is the branch or the core, and only moves precede the
core. -/
theorem tok_class {ins : RTL.instruction} (hcov : Covered ins) {T A B : List Tok} {y : Tok}
    (hT : TShaped ins T) (h : T = A ++ y :: B) (hy : y ≠ .mv) :
    (∃ s, y = .branch s) ∨ (CoreTok ins y ∧ AllMv A) := by
  cases ins with
  | Inop s =>
      obtain ⟨ms, hms, hT⟩ := hT
      exact .inl ⟨s, (class_last hms hy (hT ▸ h)).2⟩
  | Iop op args res s =>
      obtain ⟨ms, ms', hms, hms', hT | hT⟩ := hT
      · have h' : (ms ++ ms') ++ [Tok.branch s] = A ++ y :: B := by rw [← h, hT]
        exact .inl ⟨s, (class_last (allMv_append.2 ⟨hms, hms'⟩) hy h').2⟩
      · rcases class_core hms hms' hy (hT ▸ h) with ⟨rfl, rfl⟩ | rfl
        · exact .inr ⟨rfl, hms⟩
        · exact .inl ⟨s, rfl⟩
  | Iload chunk addr args res s =>
      obtain ⟨ms, ms', hms, hms', hT | hT⟩ := hT
      · have h' : (ms ++ ms') ++ [Tok.branch s] = A ++ y :: B := by rw [← h, hT]
        exact .inl ⟨s, (class_last (allMv_append.2 ⟨hms, hms'⟩) hy h').2⟩
      · rcases class_core hms hms' hy (hT ▸ h) with ⟨rfl, rfl⟩ | rfl
        · exact .inr ⟨rfl, hms⟩
        · exact .inl ⟨s, rfl⟩
  | Istore chunk addr args src s =>
      obtain ⟨ms, hms, hT⟩ := hT
      have h' : ms ++ Tok.store chunk addr :: [] ++ [Tok.branch s] = A ++ y :: B := by
        rw [← h, hT]; simp
      rcases class_core hms allMv_nil hy h' with ⟨rfl, rfl⟩ | rfl
      · exact .inr ⟨rfl, hms⟩
      · exact .inl ⟨s, rfl⟩
  | Icond c args s1 s2 =>
      obtain ⟨ms, hms, hT⟩ := hT
      obtain ⟨rfl, rfl⟩ := class_last hms hy (hT ▸ h)
      exact .inr ⟨rfl, hms⟩
  | Ijumptable arg tbl =>
      obtain ⟨ms, hms, hT⟩ := hT
      obtain ⟨rfl, rfl⟩ := class_last hms hy (hT ▸ h)
      exact .inr ⟨rfl, hms⟩
  | Ireturn a =>
      obtain ⟨ms, hms, hT⟩ := hT
      obtain ⟨rfl, rfl⟩ := class_last hms hy (hT ▸ h)
      exact .inr ⟨rfl, hms⟩
  | Icall _ _ _ _ _ => exact absurd hcov id
  | Itailcall _ _ _ => exact absurd hcov id
  | Ibuiltin _ _ _ _ => exact absurd hcov id

/-! ## Operand keys -/

theorem keys_lt {cfg : CompilerConfig} {t : Trace} {origin : Array (List Nat)}
    {ins : RTL.instruction} {i : Nat} {xs : List XInstruction} {p : Nat} (hp : p < xs.length) :
    keys cfg t origin ins i xs p =
      rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) xs p := by
  have h1 : ¬ (p = xs.length ∧ xs ≠ []) := fun h => by omega
  have h2 : p ≠ xs.length := by omega
  unfold keys; rw [if_neg h2, if_neg h1]

/-- An operand of the core holds its RTL register's key. -/
theorem operand_key {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hW : OperandChains.WrittenOperands cfg context f) (hS : StartArgs.StartChains cfg context f)
    {t : Trace} {origin : Array (List Nat)} (ht : allocateTrace cfg context f = .ok t)
    (ho : rangeOrigins t = .ok origin) {i : Nat} {b : XBlock} (hb : t.function.blocks[i]? = some b)
    (hi : i ≠ t.function.entry) {ins : RTL.instruction}
    (hget : PTree.get b.source f.fn_code = some ins) (hcl : Covered ins ∨ CallPremises.CallLike ins)
    {pre post : List XInstruction} {x : XInstruction} (hxs : b.instructions = pre ++ x :: post)
    (hpre : ∀ y ∈ pre, xtok y = .mv) (hx : xtok x ≠ .mv) {a : reg} {v : Nat}
    (hp : (a, v) ∈ OperandChains.operandPairs ins x) :
    regKey a ∈ keys cfg t origin ins i b.instructions pre.length v := by
  have hlt : pre.length < b.instructions.length := by rw [hxs]; simp
  rw [keys_lt hlt]
  unfold rawKeys
  have htake : b.instructions.take pre.length = pre := by rw [hxs]; simp
  rw [htake, foldl_chain pre _ (fun y hy => .inl (hpre y hy))]
  rcases hW t origin ht ho i b hb hi ins hget hcl pre x post hxs hx (a, v) hp with h | h
  · have hne : origin[OperandChains.chain pre v]?.getD [] ≠ [] := fun e => by simp [e] at h
    exact root_holds hne h
  · exact hS t origin ht ho i b hb hi ins hget hcl pre x post hxs hx (a, v) hp h

/-! ## The step field -/

theorem zip_mem_of {α β : Type} {as : List α} {bs : List β} {j : Nat} (h1 : j < as.length)
    (h2 : j < bs.length) : (as[j], bs[j]) ∈ as.zip bs :=
  List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩

/-- **The `step` field**, for covered blocks. -/
theorem step_field {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hW : OperandChains.WrittenOperands cfg context f) (hS : StartArgs.StartChains cfg context f)
    (hKD : KilledDead cfg context f) (hCF : CoreFacts cfg context f) :
    AtBlock cfg context f fun t origin i b ins => Covered ins →
      ∀ p (hp : p < b.instructions.length),
        LocalKeys t f.fn_sig ins b.instructions[p] (keys cfg t origin ins i b.instructions p)
          (keys cfg t origin ins i b.instructions (p + 1)) (liveAt t i b.instructions (p + 1))
          (liveAt t i b.instructions p) := by
  intro t origin ht ho i b hb hi ins hget hcl hsr hcov p hp
  obtain ⟨hsplit, hlen⟩ := split_at (xs := b.instructions) p hp
  have hK' := keys_succ_sub cfg t origin ins i b.instructions p hp
  have hT : TShaped ins (b.instructions.map xtok) :=
    (ShapeProof.trace_xshaped ht).shape b (ShapeProof.mem_of_get hb) ins hget
  have hmap : b.instructions.map xtok =
      (b.instructions.take p).map xtok ++ xtok b.instructions[p] ::
        (b.instructions.drop (p + 1)).map xtok := by
    have := congrArg (List.map xtok) hsplit
    rw [List.map_append, List.map_cons] at this
    exact this
  have hlive := liveAt_succ (t := t) (i := i) p hp
  generalize b.instructions[p] = x at hsplit hK' hmap hlive ⊢
  have KD := hKD t origin ht ho i b hb hi ins hget hcl hsr _ _ _ hsplit
  have CF := hCF t origin ht ho i b hb hi ins hget hcl hsr _ _ _ hsplit
  rw [hlen] at KD CF
  by_cases hmv : xtok x = .mv
  · cases x <;> simp [xtok] at hmv <;> exact flow_of (by simp [xtok]) hK' _
  rcases tok_class hcov hT hmap hmv with ⟨s, hs⟩ | ⟨hcore, hpre⟩
  · cases x <;> simp [xtok] at hs
    subst hs
    exact pass_of (fun _ => rfl) hK' _
  have hpre' : ∀ y ∈ b.instructions.take p, xtok y = .mv :=
    fun y hy => hpre _ (List.mem_map_of_mem hy)
  -- operand keys
  have opk : ∀ a v, (a, v) ∈ OperandChains.operandPairs ins x →
      regKey a ∈ keys cfg t origin ins i b.instructions p v := by
    intro a v hav
    have := operand_key hW hS ht ho hb hi hget hcl hsplit hpre' hmv hav
    rwa [hlen] at this
  have argk : ∀ (args : List reg) (xargs : List Nat), xargs.length = args.length →
      (∀ j (h1 : j < args.length) (h2 : j < xargs.length),
        (args[j], xargs[j]) ∈ OperandChains.operandPairs ins x) →
      (∀ v ∈ xargs, v ∈ liveAt t i b.instructions p) →
      ArgKeys args xargs (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p) :=
    fun args xargs hl hpair hl' => ⟨hl, fun j h1 h2 =>
      ⟨hl' _ (List.getElem_mem h1), opk _ _ (hpair j h2 h1)⟩⟩
  have killed : ∀ ms d, ms = destroyedBy x → coreDest x = d →
      Killed ms d (keys cfg t origin ins i b.instructions (p + 1)) (liveAt t i b.instructions (p + 1)) := by
    intro ms d hms hd m hm hl hne
    exact absurd ((KD m (hms ▸ hm) hl).trans hd) hne
  have addU : ∀ (l : List Nat) (A : IndexSet) v, v ∈ l → v ∈ addUses l A :=
    fun l A v hv => (LivenessSound.mem_addUses _ _ _).2 (.inr hv)
  cases ins with
  | Inop s => exact absurd hcore id
  | Iop op args res s =>
      cases x <;> simp only [xtok, CoreTok, Tok.op.injEq, reduceCtorEq] at hcore
      rename_i op' xargs d
      obtain ⟨rfl, hl⟩ := hcore
      have hd := CF.2.2 d rfl (.inl ⟨_, _, rfl⟩)
      refine ⟨define_dest rfl hK', define_other rfl hK' _, argk args xargs hl ?_ ?_,
        killed _ _ rfl rfl⟩
      · intro j h1 h2; simpa [OperandChains.operandPairs, ShapeWebs.argPairs] using zip_mem_of h1 h2
      · intro v hv
        rw [hlive]; simp only [liveBefore, Std.TreeSet.contains_iff_mem.2 hd, ite_true]
        exact addU _ _ v hv
  | Iload chunk addr args res s =>
      cases x <;> simp only [xtok, CoreTok, Tok.load.injEq, reduceCtorEq] at hcore
      rename_i chunk' addr' xargs d
      obtain ⟨rfl, rfl⟩ := hcore
      have hd := CF.2.2 d rfl (.inr ⟨_, _, _, rfl⟩)
      have hl : xargs.length = args.length := CF.1
      refine ⟨define_dest rfl hK', define_other rfl hK' _, argk args xargs hl ?_ ?_,
        killed _ _ rfl rfl⟩
      · intro j h1 h2; simpa [OperandChains.operandPairs, ShapeWebs.argPairs] using zip_mem_of h1 h2
      · intro v hv
        rw [hlive]; simp only [liveBefore, Std.TreeSet.contains_iff_mem.2 hd, ite_true]
        exact addU _ _ v hv
  | Istore chunk addr args src s =>
      cases x <;> simp only [xtok, CoreTok, Tok.store.injEq, reduceCtorEq] at hcore
      rename_i chunk' addr' xargs xsrc
      obtain ⟨rfl, rfl⟩ := hcore
      have hl : xargs.length = args.length := CF.1
      refine ⟨pass_of (fun _ => rfl) hK' _, argk (src :: args) (xsrc :: xargs) (by simp [hl]) ?_ ?_,
        killed _ _ rfl rfl⟩
      · intro j h1 h2; simpa [OperandChains.operandPairs, ShapeWebs.argPairs] using zip_mem_of h1 h2
      · intro v hv
        rw [hlive]; simp only [liveBefore]
        rcases List.mem_cons.1 hv with rfl | hv
        · exact (LivenessSound.mem_addUses _ _ _).2 (.inl (LivenessSound.mem_insert'.2 (.inl rfl)))
        · exact addU _ _ v hv
  | Icond c args s1 s2 =>
      cases x <;> simp only [xtok, CoreTok, Tok.cond.injEq, reduceCtorEq] at hcore
      rename_i c' xargs s1' s2'
      obtain ⟨rfl, rfl, rfl⟩ := hcore
      have hl : xargs.length = args.length := CF.1
      refine ⟨pass_of (fun _ => rfl) hK' _, argk args xargs hl ?_ ?_, killed _ _ rfl rfl⟩
      · intro j h1 h2; simpa [OperandChains.operandPairs, ShapeWebs.argPairs] using zip_mem_of h1 h2
      · intro v hv
        rw [hlive]; simp only [liveBefore]
        exact addU _ _ v hv
  | Ijumptable arg tbl =>
      cases x <;> simp only [xtok, CoreTok, Tok.jumptable.injEq, reduceCtorEq] at hcore
      rename_i xa tbl'
      subst hcore
      refine ⟨pass_of (fun _ => rfl) hK' _, argk [arg] [xa] rfl ?_ ?_, killed _ _ rfl rfl⟩
      · intro j h1 h2; simp [OperandChains.operandPairs, ShapeWebs.argPairs]
      · intro v hv
        rw [hlive]; simp only [liveBefore]
        rcases List.mem_singleton.1 hv with rfl
        exact LivenessSound.mem_insert'.2 (.inl rfl)
  | Icall _ _ _ _ _ => exact absurd hcov id
  | Itailcall _ _ _ => exact absurd hcov id
  | Ibuiltin _ _ _ _ => exact absurd hcov id
  | Ireturn a =>
      cases x <;> simp only [xtok, CoreTok, reduceCtorEq] at hcore
      rename_i rs
      cases a with
      | none => trivial
      | some a =>
          obtain ⟨r, m, rfl, hm, hl⟩ := CF.2.1
          exact ⟨r, m, rfl, opk a r (by simp [OperandChains.operandPairs, ShapeWebs.argPairs]), hm, hl⟩

end CompCert4Lean.Allocator.Complete.KeyFinish
