import CompCert4Lean.Backend.RTLtypingNoAny32
import CompCert4Lean.Backend.RTLSupportedOpsPasses
import CompCert4Lean.Backend.InliningSupportedOps

/-!
# The RTL passes keep `SigsNA`

`RTLtypingNoAny32.SigsNA` asks that a function's signature and the signatures
of its calls, tail calls and builtins avoid `Xany32` (a builtin's result only
when it is a register). The passes before register allocation keep the
function's signature, keep every call and builtin with its signature (Inlining
turns a callee's tail call into a call with the same signature and its return
into a move), and otherwise only introduce instructions without a signature.
Builtin results (`BuiltinResNA`) are not tracked here.
-/

namespace CompCert4Lean.Backend.RTLtypingNoAny32

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Backend.RTLSupportedOps

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig
private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-- Every instruction of `c` passes `instrNA`. -/
def CodeNA (c : code) : Prop :=
  ∀ pc i, PTree.get pc c = some i → instrNA i = true

/-- Every internal function of the program passes `SigsNA`. -/
def SigsNAProgram (p : program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → SigsNA f

/-! ## Lifting per-function and per-instruction preservation -/

theorem transf_function_na (tr : node → instruction → instruction) (f : function)
    (htr : ∀ pc i, PTree.get pc f.fn_code = some i → instrNA i = true →
      instrNA (tr pc i) = true)
    (h : SigsNA f) : SigsNA (RTL.transf_function tr f) := by
  refine ⟨h.1, fun pc i' hi' => ?_⟩
  have hi' := (get_transf tr f pc).symm.trans hi'
  cases hi : PTree.get pc f.fn_code with
  | none => simp [hi] at hi'
  | some i =>
      simp only [hi, Option.map_some, Option.some.injEq] at hi'
      subst hi'
      exact htr pc i hi (h.2 pc i hi)

theorem transform_program_na (tf : function → function)
    (htf : ∀ f, SigsNA f → SigsNA (tf f)) (p : program) (h : SigsNAProgram p) :
    SigsNAProgram (transform_program (transf_fundef tf) p) := by
  intro i f' hin
  obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
  cases gd with
  | Gfun fd0 =>
      cases fd0 with
      | Internal f0 => cases heq; exact htf f0 (h _ _ hin')
      | External ef => cases heq
  | Gvar v => cases heq

theorem transform_partial_program_na (tf : function → res function)
    (htf : ∀ f f', tf f = OK f' → SigsNA f → SigsNA f') (p p' : program)
    (ht : transform_partial_program (transf_partial_fundef tf) p = OK p')
    (h : SigsNAProgram p) : SigsNAProgram p' := by
  intro i f' hin
  obtain ⟨f, hf, hff⟩ :=
    CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal tf p p' ht i f' hin
  exact htf f f' hff (h i f hf)

/-! ## Tailcall -/

theorem tailcall_transf_program_na (cfg : Cfg) (p : program) (hp : SigsNAProgram p) :
    SigsNAProgram (Tailcall.transf_program cfg p) := by
  refine transform_program_na _ (fun f hf => ?_) p hp
  unfold Tailcall.transf_function
  split
  · refine transf_function_na _ f (fun pc i _ hi => ?_) hf
    cases i with
    | Icall sig ros args res s =>
        simp only [Tailcall.transf_instr]
        split <;> exact hi
    | _ => exact hi
  · exact hf

/-! ## Renumber -/

theorem renumber_transf_program_na (p : program) (hp : SigsNAProgram p) :
    SigsNAProgram (Renumber.transf_program p) := by
  refine transform_program_na Renumber.transf_function
    (fun f hf => ⟨hf.1, fun pc' i' hi' => ?_⟩) p hp
  obtain ⟨pc, i, hi, _, rfl⟩ := renum_cfg_origin _ f.fn_code pc' i' hi'
  have := hf.2 pc i hi
  cases i <;> exact this

/-! ## Unusedglob -/

theorem unusedglob_transf_program_na (p p' : program) (hp : SigsNAProgram p)
    (ht : Unusedglob.transform_program p = OK p') : SigsNAProgram p' := by
  unfold Unusedglob.transform_program at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
      intro i f hm
      rcases filter_globdefs_mem _ [] _ _ hm with h | h
      · cases h
      · exact hp i f (List.mem_reverse.mp h)
    · cases ht

/-! ## Constprop -/

theorem constprop_transf_instr_na
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : _) (rm : _) (pc : node) (i : instruction)
    (h : instrNA i = true) :
    instrNA (Constprop.transf_instr cfg f an rm pc i) = true := by
  unfold Constprop.transf_instr
  split
  · exact h
  · rename_i ae am _
    cases i with
    | Iop op args res s =>
        dsimp only
        split
        · rfl
        · cases CompCert4Lean.X86.ConstpropOp.op_strength_reduction cfg op args
            (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
          rfl
    | Iload chunk addr args dst s =>
        dsimp only
        split
        · rfl
        · cases CompCert4Lean.X86.ConstpropOp.addr_strength_reduction addr args
            (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
          rfl
    | Istore chunk addr args src s =>
        dsimp only
        cases CompCert4Lean.X86.ConstpropOp.addr_strength_reduction addr args
          (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
        rfl
    | Ibuiltin ef args res s =>
        dsimp only
        repeat' split
        all_goals first | rfl | exact h
    | Icond cond args s1 s2 =>
        dsimp only
        split
        · split <;> rfl
        · cases CompCert4Lean.X86.ConstpropOp.cond_strength_reduction cond args
            (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
          rfl
    | Ijumptable arg tbl =>
        dsimp only
        repeat' split
        all_goals rfl
    | Inop _ => rfl
    | Icall _ _ _ _ _ => exact h
    | Itailcall _ _ _ => exact h
    | Ireturn _ => rfl

theorem constprop_transf_program_na
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p : program) (h : SigsNAProgram p) :
    SigsNAProgram (Constprop.transf_program cfg p) := by
  refine transform_program_na _ (fun f hf => ?_) p h
  have : Constprop.transf_function cfg (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p)
      (Constprop.helpers_for p) f =
      RTL.transf_function (Constprop.transf_instr_checked cfg f
        (CompCert4Lean.Backend.ValueAnalysis.analyze cfg
          (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p) f)
        (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p) (Constprop.helpers_for p)
        (Constprop.type_env cfg f)) f := rfl
  rw [this]
  refine transf_function_na _ f (fun pc i _ hi => ?_) hf
  unfold Constprop.transf_instr_checked
  dsimp only
  split
  · exact constprop_transf_instr_na cfg f _ _ pc i hi
  · exact hi

/-! ## CSE -/

theorem cse_transf_instr_na (dm : _) (n : CompCert4Lean.Backend.CSEdomain.numbering)
    (i : instruction) (h : instrNA i = true) : instrNA (CSE.transf_instr dm n i) = true := by
  unfold CSE.transf_instr
  cases i
  all_goals
    repeat' (first | (dsimp only) | split)
    all_goals first | rfl | exact h | contradiction

theorem cse_transf_program_na
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p p' : program) (ht : CSE.transf_program cfg p = .OK p')
    (h : SigsNAProgram p) : SigsNAProgram p' := by
  refine transform_partial_program_na _ ?_ p p' ht h
  intro f f' hf hok
  unfold CSE.transf_function at hf
  dsimp only at hf
  split at hf
  · cases hf
  · rename_i approxs _
    cases hf
    refine ⟨hok.1, fun pc i' hi' => ?_⟩
    have hmap := @PTree.gmap instruction instruction
      (fun pc instr => CSE.transf_instr (prog_defmap p) (PMap.get pc approxs) instr)
      (show positive from pc) f.fn_code
    change PTree.get pc (PTree.map _ f.fn_code) = _ at hi'
    rw [hmap] at hi'
    cases hget : PTree.get pc f.fn_code with
    | none => rw [hget] at hi'; cases hi'
    | some i =>
        rw [hget] at hi'
        simp only [Option.map, Option.some.injEq] at hi'
        subst hi'
        exact cse_transf_instr_na _ _ i (hok.2 pc i hget)

/-! ## Deadcode -/

theorem deadcode_transf_program_na
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p p' : program) (ht : Deadcode.transf_program cfg p = .OK p')
    (h : SigsNAProgram p) : SigsNAProgram p' := by
  refine transform_partial_program_na _ ?_ p p' ht h
  intro f f' hf hok
  unfold Deadcode.transf_function at hf
  dsimp only at hf
  split at hf
  · rename_i an _
    cases hf
    refine transf_function_na _ f (fun pc i _ hi => ?_) hok
    unfold Deadcode.transf_instr
    repeat' (first | (dsimp only) | split)
    all_goals first | rfl | exact hi
  · cases hf

/-! ## Inlining -/

namespace Inline

open CompCert4Lean.Backend.Inlining
open CompCert4Lean.Backend.InliningSupportedOps (resState foldl_inv)

/-- A monadic step keeps every instruction of the code under construction `instrNA`. -/
def Pres {A : Type} (m : mon A) : Prop :=
  ∀ s, CodeNA s.st_code → CodeNA (resState (m s)).st_code

/-- Every function of the inlining environment has `instrNA` code. -/
def FenvOK (fenv : funenv) : Prop :=
  ∀ id f, PTree.get id fenv = some f → CodeNA f.fn_code

theorem codeNA_set {c : code} (hc : CodeNA c) (n : positive) (i : instruction)
    (hi : instrNA i = true) : CodeNA (PTree.set n i c) := by
  intro pc j h
  rw [show PTree.get pc (PTree.set n i c) = _ from PTree.gsspec_proof pc n i c] at h
  split at h
  · cases h; exact hi
  · exact hc pc j h

theorem fenvOK_remove {fenv : funenv} (h : FenvOK fenv) (id : ident) :
    FenvOK (PTree.remove id fenv) := by
  intro j f hj
  rw [show PTree.get j (PTree.remove id fenv) = _ from PTree.grspec_proof j id fenv] at hj
  split at hj
  · cases hj
  · exact h j f hj

theorem pres_ret {A : Type} (x : A) : Pres (ret x) := fun _ hc => hc

theorem pres_bind {A B : Type} {m : mon A} {g : A → mon B} (hm : Pres m)
    (hg : ∀ a, Pres (g a)) : Pres (Inlining.bind m g) := by
  intro s hc
  have h1 := hm s hc
  unfold Inlining.bind
  split
  rename_i a s2 h12 hms
  rw [hms] at h1
  have h2 := hg a s2 h1
  split
  rename_i b s3 h23 hgs
  rw [hgs] at h2
  exact h2

theorem pres_set_instr (pc : positive) (i : instruction) (hi : instrNA i = true) :
    Pres (set_instr pc i) := fun _ hc => codeNA_set hc pc i hi

theorem pres_add_instr (i : instruction) (hi : instrNA i = true) : Pres (add_instr i) :=
  fun _ hc => codeNA_set hc _ i hi

theorem pres_reserve_nodes (n : positive) : Pres (reserve_nodes n) := fun _ hc => hc

theorem pres_reserve_regs (n : positive) : Pres (reserve_regs n) := fun _ hc => hc

theorem pres_request_stack (sz : Z) : Pres (request_stack sz) := fun _ hc => hc

theorem pres_add_moves : ∀ (srcs dsts : List CompCert4Lean.Backend.Registers.reg) (succ : node),
    Pres (add_moves srcs dsts succ)
  | src :: srcs, dst :: dsts, succ => by
      unfold add_moves
      exact pres_bind (pres_add_instr _ rfl) fun _ => pres_add_moves srcs dsts _
  | [], _, succ => by unfold add_moves; exact pres_ret _
  | _ :: _, [], succ => by unfold add_moves; exact pres_ret _

theorem pres_ptree_mfold {A : Type} (f : positive → A → mon Unit) (tree : PTree.t A)
    (hf : ∀ k v, PTree.get k tree = some v → Pres (f k v)) : Pres (ptree_mfold f tree) := by
  intro s hc
  unfold ptree_mfold
  rw [PTree.fold_spec_proof]
  refine foldl_inv (fun acc => CodeNA (resState acc).st_code) _ _ _ ?_ hc
  intro acc p hp hacc
  exact hf p.1 p.2 (PTree.elements_complete_proof tree p.1 p.2 hp) _ hacc

/-- The recursive call of `expand_cfg_rec` keeps `instrNA` on `instrNA` inputs. -/
def RecOK (fenv : funenv)
    (rec : ∀ fenv', size_fenv fenv' < size_fenv fenv → context → function → mon Unit) : Prop :=
  ∀ fenv' h ctx f, FenvOK fenv' → CodeNA f.fn_code → Pres (rec fenv' h ctx f)

theorem pres_inline_function (fenv : funenv) (rec) (hrec : RecOK fenv rec) (hfenv : FenvOK fenv)
    (ctx : context) (id : ident) (f : function) (lookup : PTree.get id fenv = some f)
    (args retpc retreg) : Pres (inline_function fenv rec ctx id f lookup args retpc retreg) := by
  unfold inline_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (hrec _ _ _ _ (fenvOK_remove hfenv id) (hfenv id f lookup)) fun _ =>
        pres_add_moves _ _ _

theorem pres_inline_tail_function (fenv : funenv) (rec) (hrec : RecOK fenv rec)
    (hfenv : FenvOK fenv) (ctx : context) (id : ident) (f : function)
    (lookup : PTree.get id fenv = some f) (args) :
    Pres (inline_tail_function fenv rec ctx id f lookup args) := by
  unfold inline_tail_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (hrec _ _ _ _ (fenvOK_remove hfenv id) (hfenv id f lookup)) fun _ =>
        pres_add_moves _ _ _

theorem pres_expand_instr (fenv : funenv) (rec) (hrec : RecOK fenv rec) (hfenv : FenvOK fenv)
    (ctx : context) (pc : node) (i : instruction) (hi : instrNA i = true) :
    Pres (expand_instr fenv rec ctx pc i) := by
  cases i with
  | Icall sig ros args res s =>
      dsimp only [expand_instr]
      split
      · exact pres_set_instr _ _ hi
      · exact pres_bind (pres_inline_function fenv rec hrec hfenv _ _ _ _ _ _ _) fun _ =>
          pres_set_instr _ _ rfl
  | Itailcall sig ros args =>
      dsimp only [expand_instr]
      split
      · split
        · exact pres_set_instr _ _ hi
        · exact pres_set_instr _ _ hi
      · exact pres_bind (pres_inline_tail_function fenv rec hrec hfenv _ _ _ _ _) fun _ =>
          pres_set_instr _ _ rfl
  | Ireturn res =>
      dsimp only [expand_instr]
      split
      · exact pres_set_instr _ _ rfl
      · apply pres_set_instr
        unfold inline_return
        split <;> rfl
  | Ibuiltin ef args res s =>
      exact pres_set_instr _ _ hi
  | _ => exact pres_set_instr _ _ rfl

theorem pres_expand_cfg : ∀ (n : Nat) (fenv : funenv), size_fenv fenv = n → FenvOK fenv →
    ∀ ctx f, CodeNA f.fn_code → Pres (expand_cfg fenv ctx f) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro fenv hn hfenv ctx f hf
      unfold expand_cfg
      rw [CompCert4Lean.Lib.Wfsimpl.unroll_Fixm]
      unfold expand_cfg_rec
      refine pres_bind (pres_request_stack _) fun _ => pres_ptree_mfold _ _ fun pc i hpi =>
        pres_expand_instr fenv _ ?_ hfenv ctx pc i (hf pc i hpi)
      intro fenv' hlt ctx' f' hfenv' hf'
      exact ih _ (hn ▸ hlt) fenv' rfl hfenv' ctx' f' hf'

theorem pres_expand_function (fenv : funenv) (hfenv : FenvOK fenv) (f : function)
    (hf : CodeNA f.fn_code) : Pres (expand_function fenv f) := by
  unfold expand_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (pres_expand_cfg _ fenv rfl hfenv _ f hf) fun _ => pres_ret _

theorem transf_function_na (fenv : funenv) (hfenv : FenvOK fenv) (f f' : function)
    (hf : SigsNA f) (h : Inlining.transf_function fenv f = .OK f') : SigsNA f' := by
  have hinit : CodeNA initstate.st_code := fun pc i h => by
    simp [initstate, show PTree.get pc (PTree.empty instruction) = none from
      PTree.gempty _ pc] at h
  have hres := pres_expand_function fenv hfenv f hf.2 initstate hinit
  unfold Inlining.transf_function at h
  split at h
  rename_i ctx s _ hexp
  rw [hexp] at hres
  split at h
  · cases h
    exact ⟨hf.1, hres⟩
  · cases h

theorem funenv_program_na (cfg : InliningConfig) (p : program)
    (hp : SigsNAProgram p) : FenvOK (funenv_program cfg p) := by
  unfold funenv_program
  dsimp only
  suffices ∀ (l : List (ident × globdef fundef Unit)) (fenv : funenv),
      (∀ x ∈ l, x ∈ p.prog_defs) → FenvOK fenv →
      FenvOK (l.foldl (add_globdef cfg (inlining_analysis cfg p)) fenv) from
    this p.prog_defs _ (fun _ h => h) (fun _ _ h => by
      simp [show ∀ i, PTree.get i (PTree.empty function) = none from PTree.gempty _] at h)
  intro l
  induction l with
  | nil => intro fenv _ h; exact h
  | cons x rest ih =>
      intro fenv hl hfenv
      apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      obtain ⟨id, gd⟩ := x
      cases gd with
      | Gvar v => exact fenvOK_remove hfenv _
      | Gfun fd =>
          cases fd with
          | External ef => exact fenvOK_remove hfenv _
          | Internal f =>
              show FenvOK (if should_inline cfg (inlining_analysis cfg p) id f then
                PTree.set id f fenv else PTree.remove id fenv)
              cases should_inline cfg (inlining_analysis cfg p) id f
              · exact fenvOK_remove hfenv _
              · intro j g hj
                change PTree.get j (PTree.set id f fenv) = some g at hj
                rw [show PTree.get j (PTree.set id f fenv) = _ from
                  PTree.gsspec_proof j id f fenv] at hj
                split at hj
                · cases hj
                  exact (hp id _ (hl _ (List.mem_cons_self ..))).2
                · exact hfenv j g hj

end Inline

theorem inlining_transf_program_na (cfg : Inlining.InliningConfig) (p p' : program)
    (hp : SigsNAProgram p) (h : Inlining.transf_program cfg p = .OK p') : SigsNAProgram p' :=
  transform_partial_program_na _
    (fun f f' hf hna => Inline.transf_function_na _ (Inline.funenv_program_na cfg p hp) f f' hna hf)
    p p' h hp

end CompCert4Lean.Backend.RTLtypingNoAny32
