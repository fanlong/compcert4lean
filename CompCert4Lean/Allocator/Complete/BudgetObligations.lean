import CompCert4Lean.Allocator.Complete.AnnotationEdges
import CompCert4Lean.Allocator.Complete.XTLBuildWF
import CompCert4Lean.Allocator.Complete.RangeOrigins

set_option autoImplicit false

/-!
# The equation budget, reduced to emission obligations (plan §5.7–§5.10)

`budget_of_obligations` builds the `AllocationBudget` that `check_function` needs from the
equation annotation of the final allocation round (`BudgetAnnotation.annotation`), given the
facts in `BudgetObligation`. The structure lists what is still open, per block shape the
validator pairs (`pair_codes`), plus pairing, the edge correspondence and the entry moves.

Proved here:

* `rounds_trace`, `allocateTrace_target`: a successful `allocate` has a successful
  `allocateTrace` whose target is the allocator's output, and whose initial XTL function is the
  output of `buildXTL`.
* The `live` set is the set of nodes `pair_codes` pairs. It contains the entry and is closed
  under successors, by `PairsWith` and the CFG conditions of `wt_function` (`cfgClosed_of_wt`).
* `edge`: from the XTL edge correspondence `xtl_edge` by `trace_annotation_edge`, with
  `PredWF` of the built XTL function from `buildXTL_spec`.
* `annotation` succeeds on every trace (`RangeOrigins.trace_annotation_ok`).
* `EntryObligation`: pairing of the entry block, frame size and signature come from
  `PairsWith`. Only the entry moves are left (`entry`).
-/

namespace CompCert4Lean.Allocator.Complete.BudgetObligations

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-! ## The trace of a successful allocation -/

theorem rounds_trace (cfg : CompilerConfig) (context : AllocationContext) (original : XFunction)
    (dead : Nat) : ∀ m round spilled, original.variables.size - spilled.size = m →
      ∀ r, allocationRounds cfg context original dead round spilled = .ok r →
      ∃ x, roundsTrace cfg context original round spilled = .ok x ∧ x.2.2.2 = r.1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro round spilled hm r h
    rw [allocationRounds] at h
    rw [roundsTrace]
    obtain ⟨function, reused, h0⟩ : ∃ function reused, (round = 0 ∧ function = original ∧ reused = 0) ∨
        (round ≠ 0 ∧ insertSpills original spilled round = .ok (function, reused)) := by
      by_cases hr : round = 0
      · exact ⟨original, 0, .inl ⟨hr, rfl, rfl⟩⟩
      · cases hins : insertSpills original spilled round with
        | error e => simp [hr, hins, Bind.bind, Except.bind] at h
        | ok p => obtain ⟨a, b⟩ := p; exact ⟨a, b, .inr ⟨hr, rfl⟩⟩
    rcases h0 with ⟨hr, rfl, rfl⟩ | ⟨hr, hins⟩
    all_goals first
      | simp only [hr, hins, Bind.bind, Except.bind, pure, Except.pure, beq_iff_eq, ite_false] at h ⊢
      | simp only [hr, Bind.bind, Except.bind, pure, Except.pure, BEq.rfl, ite_true] at h ⊢
    all_goals
      cases hl : analyzeLiveness function with
      | error e => simp [hl] at h
      | ok l =>
        simp only [hl] at h ⊢
        cases hc : findColoring cfg context function l with
        | error e => simp [hc] at h
        | ok c =>
          simp only [hc] at h ⊢
          cases hn : neededSpills function c with
          | error e => simp [hn] at h
          | ok needed =>
            simp only [hn] at h ⊢
            cases he : needed.isEmpty
            · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
              split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · rename_i hany
                simp only [hany, Bool.false_eq_true, ite_false]
                split at h
                · rename_i hlt
                  simp only [hlt, and_self, ↓reduceDIte]
                  exact ih _ (by omega) _ _ rfl r h
                · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp only [he, ite_true] at h ⊢
              cases hm' : emitLTL function c with
              | error e => simp [hm'] at h
              | ok q =>
                simp [hm'] at h ⊢
                rw [← h]

theorem splitLiveRanges_of_buildXTL (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (x : XFunction) (h : buildXTL cfg f env = .ok x) : ∃ p, splitLiveRanges f env = .ok p := by
  unfold buildXTL at h
  cases hs : splitLiveRanges f env with
  | error e => simp [hs, Bind.bind, Except.bind] at h
  | ok p => exact ⟨p, rfl⟩

/-- A successful `allocate` has a successful `allocateTrace` with the same output, built from
the XTL function `buildXTL` returns for the inferred types. -/
theorem allocateTrace_target (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (tf : LTL.function) (s : AllocationStats)
    (h : allocate cfg context f = .ok (tf, s)) :
    ∃ t env, allocateTrace cfg context f = .ok t ∧ t.target = tf ∧
      RTLtyping.type_function cfg f = .OK env ∧ buildXTL cfg f env = .ok t.initial := by
  unfold allocate at h
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  cases hw : X86_64.Archi.win64 cfg <;>
    simp only [hw, ite_true, ite_false, Bool.false_eq_true] at h
  · cases hr : reservedWellFormed context <;>
      simp only [hr, ite_true, ite_false, Bool.false_eq_true] at h
    · simp at h
    · cases ht : RTLtyping.type_function cfg f with
      | Error e => simp [ht] at h
      | OK env =>
        simp only [ht] at h
        cases ha : builtinOverflow context env f with
        | some x => obtain ⟨a, b, c, d⟩ := x; simp [ha] at h
        | none =>
          simp only [ha] at h
          cases hb : buildXTL cfg f env with
          | error e => simp [hb] at h
          | ok initial =>
            simp only [hb] at h
            cases hl : analyzeLiveness initial with
            | error e => simp [hl] at h
            | ok l =>
              simp only [hl] at h
              obtain ⟨p, hp⟩ := splitLiveRanges_of_buildXTL cfg f env initial hb
              obtain ⟨x, hx, hxt⟩ := rounds_trace cfg context _ _ _ 0 {} rfl _ h
              obtain ⟨function, liveness, coloring, target⟩ := x
              refine ⟨⟨initial, l, p.1, p.2.1, function, liveness, coloring, target, f⟩, env, ?_, hxt,
                rfl, hb⟩
              unfold allocateTrace
              simp [ht, hp, hb, hl, hx, Bind.bind, Except.bind, pure, Except.pure]
  · simp at h

theorem allocate_of_regalloc {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {tf : LTL.function} (h : regalloc cfg context f = .OK tf) :
    ∃ s, allocate cfg context f = .ok (tf, s) := by
  unfold regalloc at h
  cases ha : allocate cfg context f with
  | error m => rw [ha] at h; cases h
  | ok r => rw [ha] at h; cases h; exact ⟨r.2, rfl⟩

theorem rangeOrigins_of_annotation {t : Trace} {ann : PTree.t eqs × PTree.t eqs}
    (h : annotation t = .ok ann) : ∃ origin, rangeOrigins t = .ok origin := by
  unfold annotation at h
  cases ho : rangeOrigins t with
  | error e => simp [ho, Bind.bind, Except.bind] at h
  | ok o => exact ⟨o, rfl⟩

/-! ## The obligations -/

/-- Shape matching and entry pairing: the statement of `ShapeMatching.PairsWith`, proved for
every `allocate` output by `ShapeMatching.allocate_pairs` (emission track, branch
`alloc-emission`). -/
def PairsWith (f : RTL.function) (tf : LTL.function) : Prop :=
  (∀ pc i, PTree.get pc f.fn_code = some i → ∃ sh, PTree.get pc (pair_codes f tf) = some sh ∧
      successors_block_shape sh = RTL.successors_instr i) ∧
    (∃ mv, pair_entrypoints f tf = some mv) ∧ f.fn_stacksize = tf.fn_stacksize ∧
      f.fn_sig = tf.fn_sig

/-- A successful allocation trace with its equation annotation. -/
structure Annotated (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) where
  trace : Trace
  origin : Array (List Nat)
  ann : PTree.t eqs × PTree.t eqs
  trace_ok : allocateTrace cfg context f = .ok trace
  origin_ok : rangeOrigins trace = .ok origin
  ann_ok : annotation trace = .ok ann

namespace Annotated

variable {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}

/-- The equations required at the start of node `n` (as in `checkAllocation`). -/
def before (A : Annotated cfg context f) (n : RTL.node) : eqs := (PTree.get n A.ann.1).getD empty_eqs

/-- The equations provided at the end of node `n`. -/
def after (A : Annotated cfg context f) (n : RTL.node) : eqs := (PTree.get n A.ann.2).getD empty_eqs

/-- The block shape the validator pairs at node `n`. -/
def code (A : Annotated cfg context f) (n : RTL.node) : Option block_shape :=
  PTree.get n (pair_codes f A.trace.target)

/-- The equations `annotation` computes at the start of XTL block `j`. -/
def startEqs (A : Annotated cfg context f) (j : Nat) (w : String) : Except String eqs :=
  equationsOf A.trace A.origin ((holdsAtBlocks A.trace A.origin).1[j]?.getD {})
    (A.trace.liveness.before[j]?.getD {}) w

/-- The equations `annotation` computes at the end of XTL block `i`. -/
def endEqs (A : Annotated cfg context f) (i : Nat) (w : String) : Except String eqs :=
  equationsOf A.trace A.origin ((holdsAtBlocks A.trace A.origin).2[i]?.getD {})
    (A.trace.liveness.after[i]?.getD {}) w

end Annotated

/-- The split-long block shapes, unused on x86-64 output but paired for `Omakelong`,
`Olowlong`, `Ohighlong` and the 64-bit split loads and stores. -/
def isSplitLong : block_shape → Bool
  | .BSmakelong .. | .BSlowlong .. | .BShighlong .. | .BSload2 .. | .BSload2_1 .. | .BSload2_2 ..
  | .BSstore2 .. => true
  | _ => false

/-- What is left of the equation budget for the allocation of `f`. Every field is about the final
round of a successful allocation and its annotation (`Annotated`); `A.after n` and `A.before n`
are the equations at the end and start of node `n`. The per-shape fields are the cases of
`AllocationComplete.ShapeObligation`, one per instruction class the allocator emits; the
intermediate sets `M1`, `M2`, … are the equations between the phases of a block (`mv2` the
moves after the instruction, `mv1` the moves before it). They are expected from the emission
track: the moves of each block are those `emitLTL` emits (sequentialised parallel moves
included), and their effect on the annotation is the `MovesWithin` step. -/
structure BudgetObligation (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (env : regenv) : Prop where
  /-- Every node is paired with the RTL successors, the entry moves exist, and frame size and
  signature are kept: `ShapeMatching.allocate_pairs` (alloc-emission). -/
  pairs : ∀ tf s, allocate cfg context f = .ok (tf, s) → PairsWith f tf
  /-- Each RTL edge `n → s` of a paired block is an XTL edge `i → j` whose end and start
  equations are the annotation at `n` and `s`. -/
  xtl_edge : ∀ (A : Annotated cfg context f) n sh s, A.code n = some sh →
    s ∈ successors_block_shape sh → ∃ i j bi wi wj, A.trace.function.blocks[i]? = some bi ∧
      j ∈ bi.successors ∧ A.startEqs j wj = .ok (A.before s) ∧ A.endEqs i wi = .ok (A.after n)
  nop : ∀ (A : Annotated cfg context f) n mv s, A.code n = some (.BSnop mv s) →
    MovesWithin env mv (A.after n) (A.before n)
  move : ∀ (A : Annotated cfg context f) n src dst mv s, A.code n = some (.BSmove src dst mv s) →
    ∃ M, MapWithin (subst_reg dst src) (A.after n) M ∧ MovesWithin env mv M (A.before n)
  op : ∀ (A : Annotated cfg context f) n op args res mv1 args' res' mv2 s,
    A.code n = some (.BSop op args res mv1 args' res' mv2 s) →
    ∃ M1 M2, MovesWithin env mv2 (A.after n) M1 ∧
      Within (transfer_use_def args res args' res' (X86.Machregs.destroyed_by_op op)) M1 M2 ∧
      MovesWithin env mv1 M2 (A.before n)
  opdead : ∀ (A : Annotated cfg context f) n op args res mv s,
    A.code n = some (.BSopdead op args res mv s) →
    GuardWithin (reg_unconstrained res) (A.after n) ∧ MovesWithin env mv (A.after n) (A.before n)
  load : ∀ (A : Annotated cfg context f) n chunk addr args dst mv1 args' dst' mv2 s,
    A.code n = some (.BSload chunk addr args dst mv1 args' dst' mv2 s) →
    ∃ M1 M2, MovesWithin env mv2 (A.after n) M1 ∧
      Within (transfer_use_def args dst args' dst' (X86.Machregs.destroyed_by_load chunk addr))
        M1 M2 ∧
      MovesWithin env mv1 M2 (A.before n)
  loaddead : ∀ (A : Annotated cfg context f) n chunk addr args dst mv s,
    A.code n = some (.BSloaddead chunk addr args dst mv s) →
    GuardWithin (reg_unconstrained dst) (A.after n) ∧ MovesWithin env mv (A.after n) (A.before n)
  store : ∀ (A : Annotated cfg context f) n chunk addr args src mv args' src' s,
    A.code n = some (.BSstore chunk addr args src mv args' src' s) →
    GuardWithin (can_undef (X86.Machregs.destroyed_by_store chunk addr)) (A.after n) ∧
      ∃ M, Within (add_equations (src :: args) (src' :: args')) (A.after n) M ∧
        MovesWithin env mv M (A.before n)
  call : ∀ (A : Annotated cfg context f) n sg ros args res mv1 ros' mv2 s,
    A.code n = some (.BScall sg ros args res mv1 ros' mv2 s) →
    ∃ M1 M2 M3 M4, MovesWithin env mv2 (A.after n) M1 ∧
      Within (remove_equations_res res (X86.Conventions1.loc_result sg)) M1 M2 ∧
      GuardWithin (callResultGuard cfg res (X86.Conventions1.loc_result sg)) M2 ∧
      Within (add_equation_ros ros ros') M2 M3 ∧
      Within (add_equations_args args (proj_sig_args sg) (X86.Conventions1.loc_arguments cfg sg))
        M3 M4 ∧
      MovesWithin env mv1 M4 (A.before n)
  tailcall : ∀ (A : Annotated cfg context f) n sg ros args mv1 ros',
    A.code n = some (.BStailcall sg ros args mv1 ros') →
    (Conventions.tailcall_is_possible cfg sg && decide (sg.sig_res = f.fn_sig.sig_res) &&
        ros_compatible_tailcall cfg ros') = true ∧
      ∃ e1 e2, add_equation_ros ros ros' empty_eqs = some e1 ∧
        add_equations_args args (proj_sig_args sg) (X86.Conventions1.loc_arguments cfg sg) e1 =
          some e2 ∧
        MovesWithin env mv1 e2 (A.before n)
  builtin : ∀ (A : Annotated cfg context f) n ef args res mv1 args' res' mv2 s,
    A.code n = some (.BSbuiltin ef args res mv1 args' res' mv2 s) →
    ∃ M1 M2 M3, MovesWithin env mv2 (A.after n) M1 ∧
      Within (remove_equations_builtin_res env res res') M1 M2 ∧
      GuardWithin (builtinResultGuard ef res res') M2 ∧
      Within (builtinArgsStep env ef args args') M2 M3 ∧
      MovesWithin env mv1 M3 (A.before n)
  cond : ∀ (A : Annotated cfg context f) n cond args mv args' s1 s2,
    A.code n = some (.BScond cond args mv args' s1 s2) →
    GuardWithin (can_undef (X86.Machregs.destroyed_by_cond cond)) (A.after n) ∧
      ∃ M, Within (add_equations args args') (A.after n) M ∧ MovesWithin env mv M (A.before n)
  jumptable : ∀ (A : Annotated cfg context f) n arg mv arg' tbl,
    A.code n = some (.BSjumptable arg mv arg' tbl) →
    GuardWithin (can_undef X86.Machregs.destroyed_by_jumptable) (A.after n) ∧
      ∃ M, MapWithin (add_equation { ekind := .Full, ereg := arg, eloc := .R arg' }) (A.after n) M ∧
        MovesWithin env mv M (A.before n)
  return_none : ∀ (A : Annotated cfg context f) n mv, A.code n = some (.BSreturn none mv) →
    MovesWithin env mv empty_eqs (A.before n)
  return_some : ∀ (A : Annotated cfg context f) n arg mv,
    A.code n = some (.BSreturn (some arg) mv) →
    ∃ e1, add_equations_res arg (proj_sig_res f.fn_sig) (X86.Conventions1.loc_result f.fn_sig)
        empty_eqs = some e1 ∧ MovesWithin env mv e1 (A.before n)
  /-- Split-long shapes, if any: the raw transfer. -/
  split_long : ∀ (A : Annotated cfg context f) n sh, A.code n = some sh → isSplitLong sh = true →
    Within (transfer_aux cfg f env sh) (A.after n) (A.before n)

/-- The entry moves, tracked back from the annotation at the RTL entry, establish the parameter
equations and leave nothing in registers destroyed at function entry. (Pointwise form of
`EntryObligation`'s moves and guard; `entry_within` gives the `Within` form.) Proved from the entry
premises by `EntryShapes.entry_obligation`, so it is kept apart from `BudgetObligation`. -/
def EntryCondition (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop :=
  ∀ (A : Annotated cfg context f) mv, pair_entrypoints f A.trace.target = some mv →
    ∃ M, track_moves env mv (A.before f.fn_entrypoint) = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef X86.Machregs.destroyed_at_function_entry M) = true

/-! ## The budget -/

/-- The pointwise entry condition gives the `Within` form `EntryObligation` uses. -/
theorem entry_within {cfg : CompilerConfig} {f : RTL.function} {env : regenv} {mv : moves}
    {A M : eqs} (hM : track_moves env mv A = some M)
    (hg : (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
      can_undef X86.Machregs.destroyed_at_function_entry M) = true) :
    MovesWithin env mv A M ∧ GuardWithin (fun e =>
      compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) e &&
        can_undef X86.Machregs.destroyed_at_function_entry e) M := by
  refine ⟨fun e he => track_moves_mono env mv e A M he hM, fun e he => ?_⟩
  simp only [Bool.and_eq_true] at hg ⊢
  exact ⟨compat_entry_anti _ _ _ _ he hg.1, can_undef_anti _ _ _ he hg.2⟩

theorem shape_of_obligations {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {env : regenv} (B : BudgetObligation cfg context f env)
    (A : Annotated cfg context f) (n : RTL.node) (sh : block_shape) (hsh : A.code n = some sh) :
    ShapeObligation cfg f env sh (A.after n) (A.before n) := by
  cases sh with
  | BSnop => exact B.nop A n _ _ hsh
  | BSmove => exact B.move A n _ _ _ _ hsh
  | BSop => exact B.op A n _ _ _ _ _ _ _ _ hsh
  | BSopdead => exact B.opdead A n _ _ _ _ _ hsh
  | BSload => exact B.load A n _ _ _ _ _ _ _ _ _ hsh
  | BSloaddead => exact B.loaddead A n _ _ _ _ _ _ hsh
  | BSstore => exact B.store A n _ _ _ _ _ _ _ _ hsh
  | BScall => exact B.call A n _ _ _ _ _ _ _ _ hsh
  | BStailcall => exact B.tailcall A n _ _ _ _ _ hsh
  | BSbuiltin => exact B.builtin A n _ _ _ _ _ _ _ _ hsh
  | BScond => exact B.cond A n _ _ _ _ _ _ hsh
  | BSjumptable => exact B.jumptable A n _ _ _ _ hsh
  | BSreturn arg mv =>
      cases arg with
      | none => exact B.return_none A n _ hsh
      | some arg => exact B.return_some A n _ _ hsh
  | BSmakelong => exact B.split_long A n _ hsh rfl
  | BSlowlong => exact B.split_long A n _ hsh rfl
  | BShighlong => exact B.split_long A n _ hsh rfl
  | BSload2 => exact B.split_long A n _ hsh rfl
  | BSload2_1 => exact B.split_long A n _ hsh rfl
  | BSload2_2 => exact B.split_long A n _ hsh rfl
  | BSstore2 => exact B.split_long A n _ hsh rfl

theorem pair_codes_source {f : RTL.function} {tf : LTL.function} {n : RTL.node}
    {sh : block_shape} (h : PTree.get n (pair_codes f tf) = some sh) :
    ∃ i, PTree.get n f.fn_code = some i := by
  unfold pair_codes at h
  erw [PTree.gcombine_proof _ rfl] at h
  cases hi : PTree.get n f.fn_code with
  | none => rw [hi] at h; cases h
  | some i => exact ⟨i, rfl⟩

/-- **The budget from the emission obligations.** -/
theorem budget_of_obligations {cfg : CompilerConfig} {context : AllocationContext}
    {f : RTL.function} {env : regenv} (B : BudgetObligation cfg context f env)
    (hentry : EntryCondition cfg context f env)
    (htype : RTLtyping.type_function cfg f = .OK env) {tf : LTL.function}
    (h : regalloc cfg context f = .OK tf) : Nonempty (AllocationBudget cfg f tf env) := by
  obtain ⟨s, ha⟩ := allocate_of_regalloc h
  have P := B.pairs tf s ha
  obtain ⟨t, env', ht, htgt, htype', hb⟩ := allocateTrace_target cfg context f tf s ha
  rw [htype] at htype'
  cases htype'
  subst htgt
  obtain ⟨ann, hann⟩ := RangeOrigins.trace_annotation_ok ht
  obtain ⟨origin, ho⟩ := rangeOrigins_of_annotation hann
  let A : Annotated cfg context f := ⟨t, origin, ann, ht, ho, hann⟩
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have hclosed := cfgClosed_of_wt cfg f env hwt
  have hpred : LivenessSound.PredWF t.initial := by
    have hs := buildXTL_spec cfg f env hwt
    rw [hb] at hs
    exact hs.2.2.1
  have live_of_code : ∀ n, RTLtyping.valid_successor f n →
      (PTree.get n (pair_codes f t.target)).isSome = true := fun n ⟨i, hi⟩ => by
    obtain ⟨sh, hsh, -⟩ := P.1 n i hi
    simp [hsh]
  refine ⟨AllocationBudget.ofObligations
    (fun n => (PTree.get n (pair_codes f t.target)).isSome = true) A.after A.before
    (live_of_code _ hclosed.1) ?_ ?_ ?_ ?_⟩
  · intro n sh s' _ hsh hs
    obtain ⟨i, hi⟩ := pair_codes_source hsh
    obtain ⟨sh', hsh', hsucc⟩ := P.1 n i hi
    rw [hsh] at hsh'
    cases hsh'
    rw [hsucc] at hs
    exact live_of_code _ (hclosed.2 n i hi s' hs)
  · intro n hn
    cases hsh : PTree.get n (pair_codes f t.target) with
    | none => rw [hsh] at hn; cases hn
    | some sh => exact ⟨sh, rfl, shape_of_obligations B A n sh hsh⟩
  · intro n sh s' _ hsh hs
    obtain ⟨i, j, bi, wi, wj, hbi, hj, hej, hei⟩ := B.xtl_edge A n sh s' hsh hs
    exact AnnotationEdges.trace_annotation_edge cfg context f t ht hpred origin hbi hj hej hei
  · obtain ⟨mv, hmv⟩ := P.2.1
    obtain ⟨M, hM, hg⟩ := hentry A mv hmv
    obtain ⟨hW, hG⟩ := entry_within hM hg
    exact ⟨mv, M, hmv, hW, hG, P.2.2.1, P.2.2.2⟩

end CompCert4Lean.Allocator.Complete.BudgetObligations
