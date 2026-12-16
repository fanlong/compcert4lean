import CompCert4Lean.Allocator.Complete.BudgetObligations

/-!
# Per-shape obligations from one transfer (completeness plan §5.7)

By monotonicity of the validator's steps (`AllocationMonotone`), a per-shape obligation of
`AllocationComplete.ShapeObligation` follows from a single run of the block transfer on the
end-of-block bound: if `transfer_aux` succeeds on `A` with a result below `B`, the obligation
holds from `A` to `B`, with the intermediate bounds the results of the phases on `A` itself
(`shapeObligation_of_transfer`). The `BudgetObligation` fields for nop, op, load, store, cond,
jumptable and return blocks thus reduce to `TransferOK` at the annotation.
-/

namespace CompCert4Lean.Allocator.Complete.ShapeObligations

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.Common.AST
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-- The block transfer succeeds on `A` and lands below `B`. -/
def TransferOK (cfg : CompilerConfig) (f : RTL.function) (env : regenv) (sh : block_shape)
    (A B : eqs) : Prop :=
  ∃ r, transfer_aux cfg f env sh A = some r ∧ EqsLe r B

theorem within_of_step {st : eqs → Option eqs} (hm : StepMono st) {A r : eqs}
    (h : st A = some r) : Within st A r :=
  fun e he => hm e A r he h

theorem within_le {st : eqs → Option eqs} {A B C : eqs} (h : Within st A B) (hle : EqsLe B C) :
    Within st A C := fun e he => let ⟨e', h1, h2⟩ := h e he; ⟨e', h1, h2.trans hle⟩

theorem guard_of_anti {g : eqs → Bool} (hg : Antitone g) {A : eqs} (h : g A = true) :
    GuardWithin g A := fun e he => hg e A he h

theorem mapWithin_add (q : equation) (A : eqs) : MapWithin (add_equation q) A (add_equation q A) :=
  fun _ he => EqsLe.add q he

/-- Calls, tail calls and builtins, whose obligations name call-specific phases. -/
def isCallLike : block_shape → Bool
  | .BScall .. | .BStailcall .. | .BSbuiltin .. => true
  | _ => false

/-- A successful transfer gives the per-shape obligation (for the shapes other than calls and
builtins). -/
theorem shapeObligation_of_transfer {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {sh : block_shape} {A B : eqs} (hc : isCallLike sh = false) (h : TransferOK cfg f env sh A B) :
    ShapeObligation cfg f env sh A B := by
  obtain ⟨r, hr, hle⟩ := h
  cases sh with
  | BScall => cases hc
  | BStailcall => cases hc
  | BSbuiltin => cases hc
  | BSnop mv s => exact within_le (within_of_step (track_moves_mono env mv) hr) hle
  | BSmove src dst mv s =>
      exact ⟨subst_reg dst src A, fun e he => subst_reg_mono dst src he,
        within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
  | BSop op args res mv1 args' res' mv2 s =>
      simp only [transfer_aux] at hr
      split at hr
      · cases hr
      rename_i M1 h1
      split at hr
      · cases hr
      rename_i M2 h2
      exact ⟨M1, M2, within_of_step (track_moves_mono env mv2) h1,
        within_of_step (transfer_use_def_mono _ _ _ _ _) h2,
        within_le (within_of_step (track_moves_mono env mv1) hr) hle⟩
  | BSopdead op args res mv s =>
      simp only [transfer_aux] at hr
      split at hr
      · rename_i hg
        exact ⟨guard_of_anti (reg_unconstrained_anti res) hg,
          within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
      · cases hr
  | BSload chunk addr args dst mv1 args' dst' mv2 s =>
      simp only [transfer_aux] at hr
      split at hr
      · cases hr
      rename_i M1 h1
      split at hr
      · cases hr
      rename_i M2 h2
      exact ⟨M1, M2, within_of_step (track_moves_mono env mv2) h1,
        within_of_step (transfer_use_def_mono _ _ _ _ _) h2,
        within_le (within_of_step (track_moves_mono env mv1) hr) hle⟩
  | BSloaddead chunk addr args dst mv s =>
      simp only [transfer_aux] at hr
      split at hr
      · rename_i hg
        exact ⟨guard_of_anti (reg_unconstrained_anti dst) hg,
          within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
      · cases hr
  | BSstore chunk addr args src mv args' src' s =>
      simp only [transfer_aux] at hr
      split at hr
      · rename_i hg
        split at hr
        · cases hr
        rename_i M hM
        exact ⟨guard_of_anti (can_undef_anti _) hg, M,
          within_of_step (add_equations_mono _ _) hM,
          within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
      · cases hr
  | BScond cond args mv args' s1 s2 =>
      simp only [transfer_aux] at hr
      split at hr
      · rename_i hg
        split at hr
        · cases hr
        rename_i M hM
        exact ⟨guard_of_anti (can_undef_anti _) hg, M,
          within_of_step (add_equations_mono _ _) hM,
          within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
      · cases hr
  | BSjumptable arg mv arg' tbl =>
      simp only [transfer_aux] at hr
      split at hr
      · rename_i hg
        exact ⟨guard_of_anti (can_undef_anti _) hg, _, mapWithin_add _ A,
          within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
      · cases hr
  | BSreturn arg mv =>
      cases arg with
      | none => exact within_le (within_of_step (track_moves_mono env mv) hr) hle
      | some arg =>
          simp only [transfer_aux] at hr
          split at hr
          · cases hr
          rename_i e1 h1
          exact ⟨e1, h1, within_le (within_of_step (track_moves_mono env mv) hr) hle⟩
  | _ =>
      exact fun e he => (transferMonotone_all cfg f env _ e A r he hr).imp
        fun _ h => ⟨h.1, h.2.trans hle⟩

theorem callResultGuard_anti (cfg : CompilerConfig) (res : reg) (res' : rpair X86.Machregs.mreg) :
    Antitone (callResultGuard cfg res res') :=
  (Antitone.all _ (fun l => reg_loc_unconstrained res (R l))
    (fun l => reg_loc_unconstrained_anti res (R l))).and (no_caller_saves_anti cfg)

theorem builtinResultGuard_anti (ef : external_function) (res : builtin_res reg)
    (res' : builtin_res X86.Machregs.mreg) : Antitone (builtinResultGuard ef res res') :=
  ((Antitone.all _ (fun r => reg_unconstrained r) (fun r => reg_unconstrained_anti r)).and
    (Antitone.all _ (fun mr => loc_unconstrained (R mr))
      (fun mr => loc_unconstrained_anti (R mr)))).and (can_undef_anti _)

theorem builtinArgsStep_mono (env : regenv) (ef : external_function)
    (args : List (builtin_arg reg)) (args' : List (builtin_arg loc)) :
    StepMono (builtinArgsStep env ef args args') := by
  intro e e' r' hle h
  cases ef <;> simp only [builtinArgsStep] at h ⊢
  all_goals first
    | exact add_equations_debug_args_mono env _ _ e' e r' hle h
    | exact add_equations_builtin_args_mono env _ _ e' e r' hle h

/-- A successful transfer gives the obligation of a call block. -/
theorem callObligation_of_transfer {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {sg : signature} {ros : Sum reg ident} {args : List reg} {res : reg} {mv1 : moves}
    {ros' : Sum X86.Machregs.mreg ident} {mv2 : moves} {s : RTL.node} {A B : eqs}
    (h : TransferOK cfg f env (.BScall sg ros args res mv1 ros' mv2 s) A B) :
    ShapeObligation cfg f env (.BScall sg ros args res mv1 ros' mv2 s) A B := by
  obtain ⟨r, hr, hle⟩ := h
  simp only [transfer_aux] at hr
  split at hr
  · cases hr
  rename_i M1 h1
  split at hr
  · cases hr
  rename_i M2 h2
  split at hr
  · rename_i hg
    split at hr
    · cases hr
    rename_i M3 h3
    split at hr
    · cases hr
    rename_i M4 h4
    exact ⟨M1, M2, M3, M4, within_of_step (track_moves_mono env mv2) h1,
      within_of_step (remove_equations_res_mono _ _) h2,
      guard_of_anti (callResultGuard_anti _ _ _) (by simpa [callResultGuard] using hg),
      within_of_step (add_equation_ros_mono _ _) h3,
      within_of_step (fun e e' r' hle h => add_equations_args_mono _ _ _ e' e r' hle h) h4,
      within_le (within_of_step (track_moves_mono env mv1) hr) hle⟩
  · cases hr

/-- A successful transfer gives the obligation of a tail-call block. -/
theorem tailcallObligation_of_transfer {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {sg : signature} {ros : Sum reg ident} {args : List reg} {mv1 : moves}
    {ros' : Sum X86.Machregs.mreg ident} {A B : eqs}
    (h : TransferOK cfg f env (.BStailcall sg ros args mv1 ros') A B) :
    ShapeObligation cfg f env (.BStailcall sg ros args mv1 ros') A B := by
  obtain ⟨r, hr, hle⟩ := h
  simp only [transfer_aux] at hr
  split at hr
  · rename_i hc
    split at hr
    · cases hr
    rename_i e1 h1
    split at hr
    · cases hr
    rename_i e2 h2
    exact ⟨hc, e1, e2, h1, h2, within_le (within_of_step (track_moves_mono env mv1) hr) hle⟩
  · cases hr

/-- A successful transfer gives the obligation of a builtin block. -/
theorem builtinObligation_of_transfer {cfg : CompilerConfig} {f : RTL.function} {env : regenv}
    {ef : external_function} {args : List (builtin_arg reg)} {res : builtin_res reg}
    {mv1 : moves} {args' : List (builtin_arg loc)} {res' : builtin_res X86.Machregs.mreg} {mv2 : moves}
    {s : RTL.node} {A B : eqs}
    (h : TransferOK cfg f env (.BSbuiltin ef args res mv1 args' res' mv2 s) A B) :
    ShapeObligation cfg f env (.BSbuiltin ef args res mv1 args' res' mv2 s) A B := by
  obtain ⟨r, hr, hle⟩ := h
  simp only [transfer_aux] at hr
  split at hr
  · cases hr
  rename_i M1 h1
  split at hr
  · cases hr
  rename_i M2 h2
  split at hr
  · rename_i hg
    have hg' : builtinResultGuard ef res res' M2 = true := by
      simpa [builtinResultGuard, Bool.and_assoc] using hg
    obtain ⟨M3, h3, h4⟩ : ∃ M3, builtinArgsStep env ef args args' M2 = some M3 ∧
        track_moves env mv1 M3 = some r := by
      cases ef <;> simp only [builtinArgsStep] at hr ⊢ <;> split at hr <;>
        first | cases hr | exact ⟨_, by assumption, hr⟩
    exact ⟨M1, M2, M3, within_of_step (track_moves_mono env mv2) h1,
      within_of_step (remove_equations_builtin_res_mono _ _ _) h2,
      guard_of_anti (builtinResultGuard_anti _ _ _) hg',
      within_of_step (builtinArgsStep_mono _ _ _ _) h3,
      within_le (within_of_step (track_moves_mono env mv1) h4) hle⟩
  · cases hr

end CompCert4Lean.Allocator.Complete.ShapeObligations
