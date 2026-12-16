import CompCert4Lean.Backend.Allocation
import CompCert4Lean.Backend.KildallWF
import CompCert4Lean.Backend.Allocproof

/-!
# Acceptance specification for the register-allocation validator

`Allocation.check_function` accepts an allocation when the backward analysis
of equations never fails and the equations at the function entry are
compatible with the calling convention. This module states, against the
checker's own definitions, a sufficient condition that the register
allocator's output can be proved to satisfy: an *equation budget*.

A budget assigns to every live node `n` two equation sets, `after n` (an upper
bound on the equations required at the exit of the block at `n`) and
`before n` (at its entry). Each block shape must map any equation set below
`after n` to one below `before n` (`ShapeObligation`), and along every edge
`n → s` the requirement at `s` must fit below `after n`. The entry block must
then satisfy the calling-convention checks (`EntryObligation`).

`check_function_of_budget` proves that a budget implies acceptance. The proof
compares the fuel-free solver's result with the budget node by node
(`KildallWF.Indexed.backward_invariant`); no monotonicity of `transfer` is
needed, because every obligation quantifies over all equation sets below the
bound. `budget_of_check_function` is the converse under
`TransferMonotone`, so the specification is not stronger than the checker;
AllocationMonotone.lean discharges that hypothesis (`check_function_iff_budget`).

The per-shape obligations decompose each block into the checker's phases
(moves, use/def, argument equations, guards). They are the proof targets for
the allocator components; see `Allocator/COMPLETENESS.md`.

This specification covers the Allocation checker only. Acceptance by later
passes (for example Asmgen's fixed-register and two-address requirements) is
specified separately and is meant to be conjoined with `AllocationBudget`.
-/

namespace CompCert4Lean.Backend.AllocationComplete

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Kildall
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op
open CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-! ## Equation-set bounds -/

/-- Inclusion of equation sets. -/
def EqsLe (e e' : eqs) : Prop :=
  ∀ q, EqSet.In q e.eqs1 → EqSet.In q e'.eqs1

theorem EqsLe.refl (e : eqs) : EqsLe e e := fun _ h => h

theorem EqsLe.trans {a b c : eqs} (h1 : EqsLe a b) (h2 : EqsLe b c) : EqsLe a c :=
  fun q h => h2 q (h1 q h)

theorem EqsLe.empty (e : eqs) : EqsLe empty_eqs e :=
  fun q h => False.elim (EqSet.empty_1 q h)

/-- `step` succeeds on every equation set below `A` and lands below `B`. -/
def Within (step : eqs → Option eqs) (A B : eqs) : Prop :=
  ∀ e, EqsLe e A → ∃ e', step e = some e' ∧ EqsLe e' B

/-- A pure transformation maps every equation set below `A` below `B`. -/
def MapWithin (g : eqs → eqs) (A B : eqs) : Prop :=
  ∀ e, EqsLe e A → EqsLe (g e) B

/-- A Boolean check holds on every equation set below `A`. -/
def GuardWithin (c : eqs → Bool) (A : eqs) : Prop :=
  ∀ e, EqsLe e A → c e = true

/-- Moves (parallel-move sequences, spills, reloads) succeed below `A` and
land below `B`. -/
def MovesWithin (env : regenv) (mv : moves) (A B : eqs) : Prop :=
  Within (track_moves env mv) A B

/-- The argument-equation step of a builtin. -/
def builtinArgsStep (env : regenv) (ef : external_function)
    (args : List (builtin_arg reg)) (args' : List (builtin_arg loc)) : eqs → Option eqs :=
  match ef with
  | EF_debug _ _ _ => add_equations_debug_args env args args'
  | _ => add_equations_builtin_args env args args'

/-- The result/clobber check of a call. -/
def callResultGuard (cfg : CompilerConfig) (res : reg) (res' : rpair mreg) (e : eqs) : Bool :=
  (regs_of_rpair res').all (fun l => reg_loc_unconstrained res (R l) e) &&
    no_caller_saves cfg e

/-- The result/clobber check of a builtin. -/
def builtinResultGuard (ef : external_function) (res : builtin_res reg)
    (res' : builtin_res mreg) (e : eqs) : Bool :=
  (params_of_builtin_res res).all (fun r => reg_unconstrained r e) &&
    (params_of_builtin_res res').all (fun mr => loc_unconstrained (R mr) e) &&
    can_undef (destroyed_by_builtin ef) e

/-! ## Per-shape obligations

Each obligation states what the emitted LTL code for one RTL instruction must
satisfy, from the bound `A` at the block exit to the bound `B` at its entry.
Intermediate bounds name the equations live between the phases of the block:
`M1` after the trailing moves, `M2` after the instruction's use/def, and so
on. The shapes that only arise with split 64-bit values (`BSmakelong`,
`BSlowlong`, `BShighlong`, `BSload2*`, `BSstore2`) are kept as the raw
`transfer_aux` condition; they do not occur on x86-64. -/

def ShapeObligation (cfg : CompilerConfig) (f : RTL.function) (env : regenv) :
    block_shape → eqs → eqs → Prop
  | BSnop mv _, A, B =>
      MovesWithin env mv A B
  | BSmove src dst mv _, A, B =>
      ∃ M, MapWithin (subst_reg dst src) A M ∧ MovesWithin env mv M B
  | BSop op args res mv1 args' res' mv2 _, A, B =>
      ∃ M1 M2, MovesWithin env mv2 A M1 ∧
        Within (transfer_use_def args res args' res' (destroyed_by_op op)) M1 M2 ∧
        MovesWithin env mv1 M2 B
  | BSopdead _ _ res mv _, A, B =>
      GuardWithin (reg_unconstrained res) A ∧ MovesWithin env mv A B
  | BSload chunk addr args dst mv1 args' dst' mv2 _, A, B =>
      ∃ M1 M2, MovesWithin env mv2 A M1 ∧
        Within (transfer_use_def args dst args' dst' (destroyed_by_load chunk addr)) M1 M2 ∧
        MovesWithin env mv1 M2 B
  | BSloaddead _ _ _ dst mv _, A, B =>
      GuardWithin (reg_unconstrained dst) A ∧ MovesWithin env mv A B
  | BSstore chunk addr args src mv args' src' _, A, B =>
      GuardWithin (can_undef (destroyed_by_store chunk addr)) A ∧
        ∃ M, Within (add_equations (src :: args) (src' :: args')) A M ∧
          MovesWithin env mv M B
  | BScall sg ros args res mv1 ros' mv2 _, A, B =>
      ∃ M1 M2 M3 M4, MovesWithin env mv2 A M1 ∧
        Within (remove_equations_res res (CompCert4Lean.X86.Conventions1.loc_result sg)) M1 M2 ∧
        GuardWithin (callResultGuard cfg res (CompCert4Lean.X86.Conventions1.loc_result sg)) M2 ∧
        Within (add_equation_ros ros ros') M2 M3 ∧
        Within (add_equations_args args (proj_sig_args sg)
          (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg)) M3 M4 ∧
        MovesWithin env mv1 M4 B
  | BStailcall sg ros args mv1 ros', _, B =>
      (CompCert4Lean.Backend.Conventions.tailcall_is_possible cfg sg &&
          decide (sg.sig_res = f.fn_sig.sig_res) &&
          ros_compatible_tailcall cfg ros') = true ∧
        ∃ e1 e2, add_equation_ros ros ros' empty_eqs = some e1 ∧
          add_equations_args args (proj_sig_args sg)
            (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg) e1 = some e2 ∧
          MovesWithin env mv1 e2 B
  | BSbuiltin ef args res mv1 args' res' mv2 _, A, B =>
      ∃ M1 M2 M3, MovesWithin env mv2 A M1 ∧
        Within (remove_equations_builtin_res env res res') M1 M2 ∧
        GuardWithin (builtinResultGuard ef res res') M2 ∧
        Within (builtinArgsStep env ef args args') M2 M3 ∧
        MovesWithin env mv1 M3 B
  | BScond cond args mv args' _ _, A, B =>
      GuardWithin (can_undef (destroyed_by_cond cond)) A ∧
        ∃ M, Within (add_equations args args') A M ∧ MovesWithin env mv M B
  | BSjumptable arg mv arg' _, A, B =>
      GuardWithin (can_undef destroyed_by_jumptable) A ∧
        ∃ M, MapWithin (add_equation { ekind := Full, ereg := arg, eloc := R arg' }) A M ∧
          MovesWithin env mv M B
  | BSreturn none mv, _, B =>
      MovesWithin env mv empty_eqs B
  | BSreturn (some arg) mv, _, B =>
      ∃ e1, add_equations_res arg (proj_sig_res f.fn_sig)
          (CompCert4Lean.X86.Conventions1.loc_result f.fn_sig) empty_eqs = some e1 ∧
        MovesWithin env mv e1 B
  | sh, A, B => Within (transfer_aux cfg f env sh) A B

/-- Entry obligation: the entry moves map every equation set below `A` to one
compatible with the parameter locations and the registers destroyed at
function entry; frame size and signature agree. -/
def EntryObligation (cfg : CompilerConfig) (f : RTL.function) (tf : LTL.function)
    (env : regenv) (A : eqs) : Prop :=
  ∃ mv M, pair_entrypoints f tf = some mv ∧ MovesWithin env mv A M ∧
    GuardWithin (fun e =>
      compat_entry f.fn_params
          (CompCert4Lean.Backend.Conventions.loc_parameters cfg f.fn_sig) e &&
        can_undef destroyed_at_function_entry e) M ∧
    f.fn_stacksize = tf.fn_stacksize ∧ f.fn_sig = tf.fn_sig

/-! ## Soundness of the per-shape obligations -/

section Sound

variable {cfg : CompilerConfig} {f : RTL.function} {env : regenv}

private theorem bind_some {α β : Type} {o : Option α} {a : α} (k : α → Option β)
    (h : o = some a) : (match o with | none => none | some x => k x) = k a := by
  subst h; rfl

theorem shapeObligation_sound (sh : block_shape) (A B : eqs)
    (h : ShapeObligation cfg f env sh A B) : Within (transfer_aux cfg f env sh) A B := by
  cases sh with
  | BSnop mv s => exact h
  | BSmove src dst mv s =>
      obtain ⟨M, h1, h2⟩ := h
      intro e he
      obtain ⟨e', he', hle⟩ := h2 _ (h1 e he)
      exact ⟨e', by simpa [transfer_aux] using he', hle⟩
  | BSmakelong _ _ _ _ _ => exact h
  | BSlowlong _ _ _ _ => exact h
  | BShighlong _ _ _ _ => exact h
  | BSop op args res mv1 args' res' mv2 s =>
      obtain ⟨M1, M2, h1, h2, h3⟩ := h
      intro e he
      obtain ⟨e1, he1, l1⟩ := h1 e he
      obtain ⟨e2, he2, l2⟩ := h2 e1 l1
      obtain ⟨e3, he3, l3⟩ := h3 e2 l2
      refine ⟨e3, ?_, l3⟩
      simp only [transfer_aux, he1, he2, he3]
  | BSopdead _ _ res mv s =>
      obtain ⟨hg, h2⟩ := h
      intro e he
      obtain ⟨e', he', hle⟩ := h2 e he
      exact ⟨e', by simp [transfer_aux, hg e he, he'], hle⟩
  | BSload chunk addr args dst mv1 args' dst' mv2 s =>
      obtain ⟨M1, M2, h1, h2, h3⟩ := h
      intro e he
      obtain ⟨e1, he1, l1⟩ := h1 e he
      obtain ⟨e2, he2, l2⟩ := h2 e1 l1
      obtain ⟨e3, he3, l3⟩ := h3 e2 l2
      refine ⟨e3, ?_, l3⟩
      simp only [transfer_aux, he1, he2, he3]
  | BSload2 _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | BSload2_1 _ _ _ _ _ _ _ _ => exact h
  | BSload2_2 _ _ _ _ _ _ _ _ _ => exact h
  | BSloaddead _ _ _ dst mv s =>
      obtain ⟨hg, h2⟩ := h
      intro e he
      obtain ⟨e', he', hle⟩ := h2 e he
      exact ⟨e', by simp [transfer_aux, hg e he, he'], hle⟩
  | BSstore chunk addr args src mv args' src' s =>
      obtain ⟨hg, M, h1, h2⟩ := h
      intro e he
      obtain ⟨e1, he1, l1⟩ := h1 e he
      obtain ⟨e2, he2, l2⟩ := h2 e1 l1
      refine ⟨e2, ?_, l2⟩
      simp [transfer_aux, hg e he, he1, he2]
  | BSstore2 _ _ _ _ _ _ _ _ _ _ _ => exact h
  | BScall sg ros args res mv1 ros' mv2 s =>
      obtain ⟨M1, M2, M3, M4, h1, h2, hg, h3, h4, h5⟩ := h
      intro e he
      obtain ⟨e1, he1, l1⟩ := h1 e he
      obtain ⟨e2, he2, l2⟩ := h2 e1 l1
      have hg2 := hg e2 l2
      obtain ⟨e3, he3, l3⟩ := h3 e2 l2
      obtain ⟨e4, he4, l4⟩ := h4 e3 l3
      obtain ⟨e5, he5, l5⟩ := h5 e4 l4
      refine ⟨e5, ?_, l5⟩
      simp only [callResultGuard] at hg2
      simp only [transfer_aux, he1, he2, hg2, he3, he4, he5, if_true]
  | BStailcall sg ros args mv1 ros' =>
      obtain ⟨hc, e1, e2, he1, he2, h3⟩ := h
      intro e _
      obtain ⟨e3, he3, l3⟩ := h3 e2 (EqsLe.refl _)
      refine ⟨e3, ?_, l3⟩
      simp only [transfer_aux, hc, if_true, he1, he2, he3]
  | BSbuiltin ef args res mv1 args' res' mv2 s =>
      obtain ⟨M1, M2, M3, h1, h2, hg, h3, h4⟩ := h
      intro e he
      obtain ⟨e1, he1, l1⟩ := h1 e he
      obtain ⟨e2, he2, l2⟩ := h2 e1 l1
      have hg2 := hg e2 l2
      obtain ⟨e3, he3, l3⟩ := h3 e2 l2
      obtain ⟨e4, he4, l4⟩ := h4 e3 l3
      refine ⟨e4, ?_, l4⟩
      simp only [builtinResultGuard] at hg2
      simp only [transfer_aux, he1, he2, hg2, if_true]
      cases ef <;> simp_all [builtinArgsStep]
  | BScond cond args mv args' s1 s2 =>
      obtain ⟨hg, M, h1, h2⟩ := h
      intro e he
      obtain ⟨e1, he1, l1⟩ := h1 e he
      obtain ⟨e2, he2, l2⟩ := h2 e1 l1
      refine ⟨e2, ?_, l2⟩
      simp [transfer_aux, hg e he, he1, he2]
  | BSjumptable arg mv arg' tbl =>
      obtain ⟨hg, M, h1, h2⟩ := h
      intro e he
      obtain ⟨e2, he2, l2⟩ := h2 _ (h1 e he)
      refine ⟨e2, ?_, l2⟩
      simp [transfer_aux, hg e he, he2]
  | BSreturn arg mv =>
      cases arg with
      | none =>
          intro e _
          obtain ⟨e2, he2, l2⟩ := h empty_eqs (EqsLe.refl _)
          exact ⟨e2, by simpa [transfer_aux] using he2, l2⟩
      | some r =>
          obtain ⟨e1, he1, h2⟩ := h
          intro e _
          obtain ⟨e2, he2, l2⟩ := h2 e1 (EqsLe.refl _)
          refine ⟨e2, ?_, l2⟩
          simp only [transfer_aux, he1, he2]

theorem entryObligation_sound (tf : LTL.function) (A : eqs)
    (h : EntryObligation cfg f tf env A) :
    ∀ e, EqsLe e A → check_entrypoints_aux cfg f tf env e = some () := by
  obtain ⟨mv, M, hpe, hmv, hg, hst, hsig⟩ := h
  intro e he
  obtain ⟨e2, he2, l2⟩ := hmv e he
  have hg2 := hg e2 l2
  simp only [Bool.and_eq_true] at hg2
  unfold check_entrypoints_aux
  simp only [hpe, he2]
  rw [if_pos]
  simp only [hg2.1, hg2.2, Bool.true_and, Bool.and_eq_true]
  constructor
  · cases CompCert4Lean.Lib.Coqlib.zeq f.fn_stacksize tf.fn_stacksize with
    | left _ => rfl
    | right h => exact absurd hst h
  · cases signature_eq f.fn_sig tf.fn_sig with
    | left _ => rfl
    | right h => exact absurd hsig h

end Sound

/-! ## Budgets and the reduction theorem -/

/-- An equation budget for an allocation `tf` of `f`, over the block shapes
the checker pairs (`pair_codes f tf`). Obligations are required only at
`live` nodes: a set containing the entry and closed under successors. -/
structure AllocationBudget (cfg : CompilerConfig) (f : RTL.function)
    (tf : LTL.function) (env : regenv) where
  live : RTL.node → Prop
  after : RTL.node → eqs
  before : RTL.node → eqs
  live_entry : live f.fn_entrypoint
  live_succ : ∀ n sh s, live n → PTree.get n (pair_codes f tf) = some sh →
    s ∈ successors_block_shape sh → live s
  /-- Every live node has a paired block shape whose transfer maps any
  equation set below `after n` below `before n`. `shapeObligation_sound`
  derives this from the phase-by-phase `ShapeObligation`. -/
  shape : ∀ n, live n → ∃ sh, PTree.get n (pair_codes f tf) = some sh ∧
    Within (transfer_aux cfg f env sh) (after n) (before n)
  /-- What a successor requires fits below what its predecessor provides. -/
  edge : ∀ n sh s, live n → PTree.get n (pair_codes f tf) = some sh →
    s ∈ successors_block_shape sh → EqsLe (before s) (after n)
  /-- The entry checks accept every equation set below `before entry`.
  `entryObligation_sound` derives this from `EntryObligation`. -/
  entry : ∀ e, EqsLe e (before f.fn_entrypoint) →
    check_entrypoints_aux cfg f tf env e = some ()

private theorem lub_ok (a b : eqs) :
    ∃ c, DS.L.lub (OK a) (OK b) = OK c ∧
      ∀ q, EqSet.In q c.eqs1 → EqSet.In q a.eqs1 ∨ EqSet.In q b.eqs1 :=
  ⟨_, rfl, fun q hq => EqSet.union_1 a.eqs1 b.eqs1 q hq⟩

private theorem transfer_ok {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {bsh : PTree.t block_shape} {pc : RTL.node} {sh : block_shape} {e e' : eqs}
    (hsh : PTree.get pc bsh = some sh) (ht : transfer_aux cfg f env sh e = some e') :
    transfer cfg f env bsh pc (OK e) = OK e' := by
  simp [transfer, hsh, ht]

/-- **Reduction theorem.** An equation budget implies acceptance by the
unchanged Allocation checker. -/
theorem check_function_of_budget {cfg : CompilerConfig} {f : RTL.function}
    {tf : LTL.function} {env : regenv} (B : AllocationBudget cfg f tf env) :
    check_function true cfg f tf env = OK () := by
  let bsh := pair_codes f tf
  let Q : RTL.node → res eqs → Prop := fun n v =>
    B.live n → ∃ e, v = OK e ∧ EqsLe e (B.after n)
  have hinv : ∀ n, Q n (PMap.get n (KildallWF.Backward.fixpoint_allnodes DS.L
      NodeSetBackward bsh successors_block_shape (transfer cfg f env bsh)
      (analysisPotential cfg f env bsh) KildallWF.nodeSetBackwardSize)) := by
    apply KildallWF.Indexed.backward_invariant
    · intro n _
      exact ⟨empty_eqs, rfl, EqsLe.empty _⟩
    · intro n x y hx hy hl
      obtain ⟨a, rfl, ha⟩ := hx hl
      obtain ⟨b, rfl, hb⟩ := hy hl
      obtain ⟨c, hc, hmem⟩ := lub_ok a b
      refine ⟨c, hc, fun q hq => ?_⟩
      rcases hmem q hq with h | h
      · exact ha q h
      · exact hb q h
    · intro n sh s x hn hs hx hl
      have hls := B.live_succ n sh s hl hn hs
      obtain ⟨e, rfl, he⟩ := hx hls
      obtain ⟨shs, hshs, hob⟩ := B.shape s hls
      obtain ⟨e', he', hle⟩ := hob e he
      exact ⟨e', transfer_ok hshs he', hle.trans (B.edge n sh s hl hn hs)⟩
  unfold check_function analyze analyzeWF
  simp only [↓reduceIte]
  unfold check_entrypoints
  obtain ⟨e, he, hle⟩ := hinv f.fn_entrypoint B.live_entry
  rw [he]
  obtain ⟨she, hshe, hob⟩ := B.shape f.fn_entrypoint B.live_entry
  obtain ⟨e1, he1, hle1⟩ := hob e hle
  rw [transfer_ok hshe he1]
  simp only
  rw [B.entry e1 hle1]

/-- Build a budget from phase-by-phase obligations. -/
def AllocationBudget.ofObligations {cfg : CompilerConfig} {f : RTL.function}
    {tf : LTL.function} {env : regenv} (live : RTL.node → Prop) (after before : RTL.node → eqs)
    (live_entry : live f.fn_entrypoint)
    (live_succ : ∀ n sh s, live n → PTree.get n (pair_codes f tf) = some sh →
      s ∈ successors_block_shape sh → live s)
    (shape : ∀ n, live n → ∃ sh, PTree.get n (pair_codes f tf) = some sh ∧
      ShapeObligation cfg f env sh (after n) (before n))
    (edge : ∀ n sh s, live n → PTree.get n (pair_codes f tf) = some sh →
      s ∈ successors_block_shape sh → EqsLe (before s) (after n))
    (entry : EntryObligation cfg f tf env (before f.fn_entrypoint)) :
    AllocationBudget cfg f tf env where
  live := live
  after := after
  before := before
  live_entry := live_entry
  live_succ := live_succ
  shape := fun n hn => by
    obtain ⟨sh, hsh, hob⟩ := shape n hn
    exact ⟨sh, hsh, shapeObligation_sound sh _ _ hob⟩
  edge := edge
  entry := entryObligation_sound tf _ entry

/-! ## The specification is not stronger than the checker

The checker's transfer functions are monotone: removing equations can only
make guards (`can_undef`, `reg_unconstrained`, `compat_entry`, ...) and
location substitutions succeed, and shrinks every result. Under that
property, which is not yet proved here, every accepted allocation has a
budget: take the analysis result itself on the nodes reachable from the
entry. -/

/-- Monotonicity of the per-block transfer. -/
def TransferMonotone (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (sh : block_shape) : Prop :=
  ∀ e e' r', EqsLe e e' → transfer_aux cfg f env sh e' = some r' →
    ∃ r, transfer_aux cfg f env sh e = some r ∧ EqsLe r r'

/-- Antitonicity of the entry checks. -/
def EntryAntitone (cfg : CompilerConfig) (f : RTL.function) (tf : LTL.function)
    (env : regenv) : Prop :=
  ∀ e e', EqsLe e e' → check_entrypoints_aux cfg f tf env e' = some () →
    check_entrypoints_aux cfg f tf env e = some ()

/-- Nodes reachable from the entry through paired block shapes. -/
inductive Reach (bsh : PTree.t block_shape) (entry : RTL.node) : RTL.node → Prop where
  | entry : Reach bsh entry entry
  | succ (n s : RTL.node) (sh : block_shape) : Reach bsh entry n →
      PTree.get n bsh = some sh → s ∈ successors_block_shape sh → Reach bsh entry s

private theorem transfer_cases {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {bsh : PTree.t block_shape} {pc : RTL.node} {x : res eqs} {r : eqs}
    (h : transfer cfg f env bsh pc x = OK r) :
    ∃ e sh, x = OK e ∧ PTree.get pc bsh = some sh ∧ transfer_aux cfg f env sh e = some r := by
  unfold transfer at h
  cases x with
  | Error _ => cases h
  | OK e =>
      cases hsh : PTree.get pc bsh with
      | none => simp [hsh] at h
      | some sh =>
          cases ht : transfer_aux cfg f env sh e with
          | none => simp [hsh, ht] at h
          | some r' =>
              simp [hsh, ht] at h
              exact ⟨e, sh, rfl, rfl, by rw [ht, h]⟩

/-- **Completeness of the specification.** If the checker's transfer
functions are monotone, every accepted allocation admits a budget. -/
theorem budget_of_check_function {cfg : CompilerConfig} {f : RTL.function}
    {tf : LTL.function} {env : regenv}
    (hmono : ∀ sh, TransferMonotone cfg f env sh) (hentry : EntryAntitone cfg f tf env)
    (hcheck : check_function true cfg f tf env = OK ()) :
    Nonempty (AllocationBudget cfg f tf env) := by
  classical
  let an := KildallWF.Backward.fixpoint_allnodes DS.L NodeSetBackward (pair_codes f tf)
    successors_block_shape (transfer cfg f env (pair_codes f tf)) (analysisPotential cfg f env (pair_codes f tf))
    KildallWF.nodeSetBackwardSize
  have han : analyze true cfg f env (pair_codes f tf) = some an := rfl
  unfold check_function at hcheck
  dsimp only at hcheck
  rw [han] at hcheck
  dsimp only at hcheck
  unfold check_entrypoints at hcheck
  cases hent : transfer cfg f env (pair_codes f tf) f.fn_entrypoint (PMap.get f.fn_entrypoint an) with
  | Error m => rw [hent] at hcheck; cases hcheck
  | OK e1 =>
    rw [hent] at hcheck
    simp only at hcheck
    cases haux : check_entrypoints_aux cfg f tf env e1 with
    | none => rw [haux] at hcheck; cases hcheck
    | some u =>
    -- Every reachable node has an `OK` value whose transfer succeeds.
    have hreach : ∀ n, Reach (pair_codes f tf) f.fn_entrypoint n →
        ∃ e r, PMap.get n an = OK e ∧ transfer cfg f env (pair_codes f tf) n (OK e) = OK r := by
      intro n hn
      induction hn with
      | entry =>
          obtain ⟨e, sh, hx, hsh, ht⟩ := transfer_cases hent
          exact ⟨e, e1, hx, by rw [← hx]; exact hent⟩
      | succ n s sh _ hsh hs ih =>
          obtain ⟨e, _, he, _⟩ := ih
          obtain ⟨e', ht, _⟩ := Allocproof.analyze_successors true cfg f env (pair_codes f tf) an n sh s e
            han hsh hs he
          obtain ⟨es, shs, hx, hshs, hts⟩ := transfer_cases ht
          exact ⟨es, e', hx, by rw [← hx]; exact ht⟩
    let live : RTL.node → Prop := Reach (pair_codes f tf) f.fn_entrypoint
    let after : RTL.node → eqs := fun n =>
      if h : live n then Classical.choose (hreach n h) else empty_eqs
    let before : RTL.node → eqs := fun n =>
      if h : live n then Classical.choose (Classical.choose_spec (hreach n h)) else empty_eqs
    have hspec : ∀ n (h : live n), PMap.get n an = OK (after n) ∧
        transfer cfg f env (pair_codes f tf) n (OK (after n)) = OK (before n) := by
      intro n h
      have := Classical.choose_spec (Classical.choose_spec (hreach n h))
      simp only [after, before, dif_pos h]
      exact this
    refine ⟨{ live := live, after := after, before := before,
              live_entry := Reach.entry,
              live_succ := fun n sh s hn hsh hs => Reach.succ n s sh hn hsh hs,
              shape := ?_, edge := ?_, entry := ?_ }⟩
    · intro n hn
      obtain ⟨_, ht⟩ := hspec n hn
      obtain ⟨e, sh, hx, hsh, hts⟩ := transfer_cases ht
      cases hx
      exact ⟨sh, hsh, fun e' he' => hmono sh e' _ _ he' hts⟩
    · intro n sh s hn hsh hs
      have hls : live s := Reach.succ n s sh hn hsh hs
      obtain ⟨hn1, _⟩ := hspec n hn
      obtain ⟨hs1, hs2⟩ := hspec s hls
      obtain ⟨e', ht, hsub⟩ := Allocproof.analyze_successors true cfg f env (pair_codes f tf) an n sh s
        (after n) han hsh hs hn1
      have ht' : transfer cfg f env (pair_codes f tf) s (OK (after s)) = OK e' :=
        (congrArg (transfer cfg f env (pair_codes f tf) s) hs1.symm).trans ht
      rw [hs2] at ht'
      cases ht'
      exact hsub
    · intro e he
      have hle : live f.fn_entrypoint := Reach.entry
      obtain ⟨hx, ht⟩ := hspec f.fn_entrypoint hle
      have hent' : transfer cfg f env (pair_codes f tf) f.fn_entrypoint
          (OK (after f.fn_entrypoint)) = OK e1 :=
        (congrArg (transfer cfg f env (pair_codes f tf) f.fn_entrypoint) hx.symm).trans hent
      rw [hent'] at ht
      cases ht
      exact hentry e _ he haux

/-! ## Executable spot check of the monotonicity hypotheses

`budget_of_check_function` assumes `TransferMonotone` and `EntryAntitone`.
`monotonicityProbe` tests them on an accepted allocation: at every paired node
whose analysis value is `OK e` with a successful transfer, it drops each
equation of `e` in turn and checks that the transfer still succeeds with a
result included in the original; it does the same for the entry checks. It
returns a description of each violation found. -/

def monotonicityProbe (cfg : CompilerConfig) (f : RTL.function) (tf : LTL.function)
    (env : regenv) : List String := Id.run do
  let bsh := pair_codes f tf
  let some an := analyze true cfg f env bsh | return ["analysis returned none"]
  let mut problems : List String := []
  for (pc, sh) in PTree.elements bsh do
    match PMap.get pc an with
    | OK e =>
        match transfer_aux cfg f env sh e with
        | some r =>
            for q in EqSet.elements e.eqs1 do
              match transfer_aux cfg f env sh (remove_equation q e) with
              | none =>
                  problems := s!"node {posToNat pc}: transfer fails after dropping an equation" :: problems
              | some r' =>
                  unless EqSet.subset r'.eqs1 r.eqs1 do
                    problems := s!"node {posToNat pc}: transfer grows after dropping an equation" :: problems
        | none => pure ()
    | Error _ => pure ()
  match transfer cfg f env bsh f.fn_entrypoint (PMap.get f.fn_entrypoint an) with
  | OK e1 =>
      if (check_entrypoints_aux cfg f tf env e1).isSome then
        for q in EqSet.elements e1.eqs1 do
          if (check_entrypoints_aux cfg f tf env (remove_equation q e1)).isNone then
            problems := "entry: checks fail after dropping an equation" :: problems
  | Error _ => pure ()
  return problems.reverse

end CompCert4Lean.Backend.AllocationComplete
