import CompCert4Lean.Allocator.Complete.KeyStep
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.SpillPreserve

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# `KeyFinish.CoreFacts`, split into its local part and `LiveDest`

`CoreFacts` asks three things of a block's core. Two of them are local to the block:

* `ArgLength`: the core's operand lists have the RTL lengths;
* `RetFixed`: a returned value is in the result register.

`coreArgs` proves both (`CoreArgs`). `makeBlock` builds the core with the right lengths and the
result register. Dead-code elimination keeps or drops it. Spill rounds rewrite it with one
reload per operand (`SpillPreserve.CodeP`).

The third, `LiveDest`, says that an operation's or load's destination is live after it in the
final liveness. That is a lower bound on the least fixpoint, across spill rounds, and it stays
open. `coreFacts_of` gives `CoreFacts` from it.
-/

namespace CompCert4Lean.Allocator.Complete.CoreFactsProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed ShapeKeys
open CompCert4Lean.Allocator.Complete.SpillPreserve
open CompCert4Lean.Allocator.Complete.LivenessSound (eliminateBlock)
open CompCert4Lean.Allocator.Complete.KeyFinish (AtBlock ArgLength RetFixed CoreFacts)
open CompCert4Lean.Config (CompilerConfig)

/-! ## The split statement -/

/-- **The local part of `CoreFacts`**: operand lengths and the returned register. -/
def CoreArgs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t _ _ b ins =>
    ∀ pre x post, b.instructions = pre ++ x :: post → ArgLength ins x ∧ RetFixed t f.fn_sig ins x

/-- **Allocator statement.** An operation's or load's destination is live after it, in the final
liveness. -/
def LiveDest (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t _ i b _ =>
    ∀ pre x post, b.instructions = pre ++ x :: post →
      ∀ d, KeyFinish.coreDest x = some d → (∃ op xa, x = .op op xa d) ∨ (∃ c a xa, x = .load c a xa d) →
        d ∈ liveAt t i b.instructions (pre.length + 1)

/-! ## Instruction predicates -/

/-- Loads, stores and conditions have `n` operands. -/
def LenOK (n : Nat) : XInstruction → Prop
  | .load _ _ xa _ | .store _ _ xa _ | .cond _ xa _ _ => xa.length = n
  | _ => True

/-- A return returns exactly `r`. -/
def RetOK (r : Nat) : XInstruction → Prop
  | .ret rs => rs = [r]
  | _ => True

/-- Dead-code elimination keeps an instruction, or yields moves, parallel moves or builtins. -/
theorem elim_kinds (g : XFunction) (x : XInstruction) (A : IndexSet) (y : XInstruction)
    (h : y ∈ eliminateInstruction g x A) :
    y = x ∨ (∃ s d, y = .move s d) ∨ (∃ a b c d, y = .parmove a b c d) ∨
      (∃ e a r, y = .builtin e a r) := by
  cases x with
  | move s d =>
      simp only [eliminateInstruction] at h
      split at h <;> simp at h; exact .inl h
  | op o a d =>
      simp only [eliminateInstruction] at h
      split at h <;> simp at h; exact .inl h
  | load c ad a d =>
      simp only [eliminateInstruction] at h
      split at h <;> simp at h; exact .inl h
  | parmove ss ds it ft =>
      rcases eliminateInstruction_cases g _ A y h with h | h | ⟨_, _, _, _, he, h⟩
      · exact .inl h
      · cases y <;> simp [erase] at h; exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
      · rcases h with ⟨s, d, -, rfl⟩ | ⟨_, -, rfl⟩
        · exact .inr (.inl ⟨_, _, rfl⟩)
        · exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | builtin e a r =>
      cases e <;> simp [eliminateInstruction] at h <;>
        first | exact .inl h | exact .inr (.inr (.inr ⟨_, _, _, h⟩))
  | _ => simp [eliminateInstruction] at h; exact .inl h

theorem elim_lenOK {n : Nat} (g : XFunction) (x : XInstruction) (A : IndexSet) (hx : LenOK n x)
    (y : XInstruction) (h : y ∈ eliminateInstruction g x A) : LenOK n y := by
  rcases elim_kinds g x A y h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hx
  all_goals trivial

theorem elim_retOK {r : Nat} (g : XFunction) (x : XInstruction) (A : IndexSet) (hx : RetOK r x)
    (y : XInstruction) (h : y ∈ eliminateInstruction g x A) : RetOK r y := by
  rcases elim_kinds g x A y h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hx
  all_goals trivial

theorem retA_mapM_len (sp : IndexSet) :
    ∀ L : List Nat, RetA (L.mapM (reloadValue sp)) (fun us => us.length = L.length)
  | [] => by simpa using retA_pure (R := fun us : List Nat => us.length = 0) rfl
  | a :: L => by
      rw [List.mapM_cons]
      exact (retA_any _).bind fun _ _ => (retA_mapM_len sp L).bind fun us h =>
        retA_pure (by simp [h])

theorem helpers_lenOK (n : Nat) : Helpers (LenOK n) := fun _ _ => ⟨trivial, trivial, trivial⟩
theorem helpers_retOK (r : Nat) : Helpers (RetOK r) := fun _ _ => ⟨trivial, trivial, trivial⟩

theorem spill_retOK {r : Nat} (sp : IndexSet) (age : Nat) (x : XInstruction) (hx : RetOK r x) :
    Pres (CodeP (RetOK r)) (spillInstruction sp age x) :=
  spillInstruction_codeP (helpers_retOK r) sp age x fun y hy => by
    cases x <;> cases y <;> simp_all [erase, RetOK]

theorem spill_lenOK {n : Nat} (sp : IndexSet) (age : Nat) (x : XInstruction) (hx : LenOK n x) :
    Pres (CodeP (LenOK n)) (spillInstruction sp age x) := by
  have hh := helpers_lenOK n
  cases x with
  | load c a args d =>
      unfold spillInstruction
      refine pres_bind (codeP_modify _ _ fun _ => rfl) fun _ => ?_
      dsimp only
      refine pres_bind_ret (pres_mapM _ (codeP_reloadValue hh sp) args) (retA_mapM_len sp args)
        fun args' hl => codeP_save_bind sp d fun _ _ hb =>
          pres_bind (codeP_emitSpill _ (by simp only [LenOK] at hx ⊢; omega)) fun _ =>
            codeP_forM_spills hh hb
  | store c a args src =>
      unfold spillInstruction
      refine pres_bind (codeP_modify _ _ fun _ => rfl) fun _ => ?_
      dsimp only
      refine pres_bind_ret (pres_mapM _ (codeP_reloadValue hh sp) args) (retA_mapM_len sp args)
        fun args' hl => pres_bind (codeP_reloadValue hh sp src) fun _ =>
          codeP_emitSpill _ (by simp only [LenOK] at hx ⊢; omega)
  | cond c args s1 s2 =>
      unfold spillInstruction
      refine pres_bind (codeP_modify _ _ fun _ => rfl) fun _ => ?_
      dsimp only
      refine pres_bind_ret (pres_mapM _ (codeP_reloadValue hh sp) args) (retA_mapM_len sp args)
        fun args' hl => codeP_emitSpill _ (by simp only [LenOK] at hx ⊢; omega)
  | _ =>
      refine spillInstruction_codeP hh sp age _ fun y hy => ?_
      cases y <;> simp_all [erase, LenOK]

/-- A per-instruction predicate of the built code holds on the final block. -/
theorem final_P {P : XInstruction → Prop}
    (hsp : ∀ sp age x, P x → Pres (CodeP P) (spillInstruction sp age x))
    (hel : ∀ g x A, P x → ∀ y ∈ eliminateInstruction g x A, P y)
    {g : XFunction} {code : List XInstruction} {L : IndexSet} {N : Nat} {b : XBlock}
    (hc : ∀ y ∈ code, P y)
    (hrel : b.instructions = eliminateBlock g code L ∨ ∃ (s0 s1 : SpillState) (sp : IndexSet)
      (maxAge : Nat) (iso : Bool), N ≤ s0.variables.size ∧ s0.code = #[] ∧
      ((eliminateBlock g code L).forM (spillStep sp maxAge iso)).run s0 = .ok ((), s1) ∧
      b.instructions = s1.code.toList) :
    ∀ y ∈ b.instructions, P y := by
  have hE : ∀ y ∈ eliminateBlock g code L, P y := by
    intro y hy
    obtain ⟨x, hx, A, h⟩ := mem_eliminateBlock g L code y hy
    exact hel g x A (hc x hx) y h
  rcases hrel with h | ⟨s0, s1, sp, age, iso, -, hc0, hrun, h⟩
  · rw [h]; exact hE
  · rw [h]
    have hp := pres_forM_mem (spillStep sp age iso) _
      (fun x hx => pres_spillStep (fun _ h => h) (hsp sp age x (hE x hx)))
    unfold Pres at hp
    exact hp s0 (fun y hy => by rw [hc0] at hy; simp at hy) () s1 hrun

/-! ## The built code -/

section MakeBlock

open CompCert4Lean.Allocator.Complete.EntryBlockProof (run_pure run_bind run_throw)

variable {cfg : CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
  {R : RangeState} {info : RangeInfo} {s s' : BuildState} {code : List XInstruction}

/-- The operands of a load, store or condition. -/
def lscArgs : RTL.instruction → Option (List reg)
  | .Iload _ _ args _ _ | .Istore _ _ args _ _ | .Icond _ args _ _ => some args
  | _ => none

theorem makeBlock_len {ins : RTL.instruction} {args : List reg} (hins : lscArgs ins = some args)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    ∀ y ∈ code, LenOK args.length y := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  cases ins
  all_goals try (simp [lscArgs] at hins; done)
  all_goals simp only [lscArgs, Option.some.injEq] at hins
  all_goals subst hins
  all_goals dsimp only at h
  all_goals obtain ⟨rfl, rfl⟩ := run_pure h
  all_goals intro y hy
  all_goals simp at hy
  all_goals first
    | (rcases hy with rfl | rfl <;> simp [LenOK])
    | (subst hy; simp [LenOK])

theorem makeBlock_ret {a : reg}
    (h : (makeBlock cfg sg types R info (.Ireturn (some a))).run s = .ok (code, s')) :
    ∃ m, X86.Conventions1.loc_result sg = .One m ∧ ∀ y ∈ code, RetOK (machineIndex m) y := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  try dsimp only at h
  obtain ⟨m, hm, hm'⟩ := SlotBuild.resultLocation_eq' sg
  rw [hm', pure_bind] at h
  obtain ⟨c1, s1, h1, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_pure h
  refine ⟨m, hm, fun y hy => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · obtain ⟨-, -, hsh⟩ := EntryBlockProof.run_parallel _ _ h1
    rcases hsh with ⟨-, rfl⟩ | ⟨x, y', -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
    · cases hy
    · split at hy
      · cases hy
      · simp at hy; subst hy; trivial
    · simp at hy; subst hy; trivial
  · rfl

end MakeBlock

/-! ## `CoreArgs` and `CoreFacts` -/

/-- **`CoreArgs`**: the core's operand lists have the RTL lengths and a return returns the result
register. -/
theorem coreArgs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    CoreArgs cfg context f := by
  intro t origin ht hor i b hb hi ins hget hcov hsimple pre x post hxs
  obtain ⟨types, I, tk, tk', code, -, -, -, -, -, -, -, -, hmk, -, -, -, hrel⟩ :=
    KeyFinishProof.final_block ht hb hi hget
  have hx : x ∈ b.instructions := by rw [hxs]; simp
  refine ⟨?_, ?_⟩
  · cases hl : lscArgs ins with
    | none => cases ins <;> simp [lscArgs] at hl <;> cases x <;> trivial
    | some args =>
        have hP := final_P (P := LenOK args.length) spill_lenOK elim_lenOK
          (makeBlock_len hl hmk) hrel x hx
        cases ins <;> simp only [lscArgs, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;>
          cases x <;> simp_all [ArgLength, LenOK]
  · cases ins with
    | Ireturn a =>
        cases a with
        | none => cases x <;> trivial
        | some a =>
            obtain ⟨m, hm, hR⟩ := makeBlock_ret hmk
            have hP := final_P (P := RetOK (machineIndex m)) spill_retOK elim_retOK hR hrel x hx
            cases x <;> try trivial
            exact ⟨_, m, hP, hm, ShapeProof.machine_loc ht m⟩
    | _ => cases x <;> trivial

/-- **`CoreFacts`** from its open part `LiveDest`. -/
theorem coreFacts_of {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hL : LiveDest cfg context f) : CoreFacts cfg context f := by
  intro t origin ht hor i b hb hi ins hget hcov hsimple pre x post hxs
  have := coreArgs cfg context f t origin ht hor i b hb hi ins hget hcov hsimple pre x post hxs
  exact ⟨this.1, this.2, hL t origin ht hor i b hb hi ins hget hcov hsimple pre x post hxs⟩

end CompCert4Lean.Allocator.Complete.CoreFactsProof
