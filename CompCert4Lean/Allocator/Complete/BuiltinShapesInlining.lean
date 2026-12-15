import CompCert4Lean.Backend.InliningSupportedOps
import CompCert4Lean.Allocator.Complete.BuiltinShapesPasses

/-!
# Inlining keeps builtin shapes ready

Inlining copies builtins with their registers and stack offsets shifted
(`sbuiltinarg`), which keeps every operand shape. An inlined callee's
builtins land in the caller, whose variadic flag may differ: a callee's
`__builtin_va_start` is ready only in a variadic function. So we assume (P2')
that Inlining inlines no variadic function; the builtins of a non-variadic
function are ready in any function.

The proof is the state invariant of `InliningSupportedOps`, with "every
builtin of the code is ready for the caller" in place of "every instruction
is supported".
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinShapesInlining

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.Inlining
open CompCert4Lean.Backend.InliningSupportedOps (resState foldl_inv)
open CompCert4Lean.Allocator.Complete.BridgeAllocation
open CompCert4Lean.Allocator.Complete.BuiltinReadiness
open CompCert4Lean.Allocator.Complete.BuiltinShapesPasses

/-! ## Shapes survive renaming -/

theorem shapeOK_sb (ctx : context) (c : builtin_arg_constraint) :
    ∀ a, shapeOK c (sbuiltinarg ctx a) = shapeOK c a := by
  intro a
  cases c <;> cases a <;> try rfl
  all_goals
    rename_i a1 a2
    cases a1 <;> cases a2 <;> rfl

theorem shapesOK_sb (ctx : context) :
    ∀ (cl : List builtin_arg_constraint) (al : List (builtin_arg Reg)),
      shapesOK cl (al.map (sbuiltinarg ctx)) = shapesOK cl al
  | _, [] => rfl
  | cl, a :: al => by simp [shapesOK, shapeOK_sb, shapesOK_sb ctx cl.tail al]

@[simp] theorem isBA_sb (ctx : context) (a : builtin_arg Reg) :
    isBA (sbuiltinarg ctx a) = isBA a := by
  cases a <;> rfl

theorem allBA_sb (ctx : context) (al : List (builtin_arg Reg)) :
    (al.map (sbuiltinarg ctx)).all isBA = al.all isBA := by
  induction al with
  | nil => rfl
  | cons a al ih => cases a <;> simp [isBA, sbuiltinarg] at ih ⊢ <;> simp [ih]

theorem shape_sb (ctx : context) (v : Bool) (ef : external_function)
    (args : List (builtin_arg Reg)) (res : builtin_res Reg) (h : ShapeReady v ef args res = true) :
    ShapeReady v ef (args.map (sbuiltinarg ctx)) (sbuiltinres ctx res) = true := by
  have hr : simpleRes res = true := by simp [ShapeReady, Bool.and_eq_true] at h; exact h.1.1
  cases res with
  | BR_splitlong _ _ => simp [simpleRes] at hr
  | BR x =>
      cases ef <;> simpa [ShapeReady, inlineShape, shapesOK_sb, allBA_sb, isBA_sb, sbuiltinres, simpleRes,
        isBR, isNone] using h
  | BR_none =>
      cases ef <;> simpa [ShapeReady, inlineShape, shapesOK_sb, allBA_sb, isBA_sb, sbuiltinres, simpleRes,
        isBR, isNone] using h

theorem shape_mono {ef : external_function} {args : List (builtin_arg Reg)} {res : builtin_res Reg}
    (v : Bool) (h : ShapeReady false ef args res = true) : ShapeReady v ef args res = true := by
  cases ef <;> try exact h
  rename_i name sg
  simp only [ShapeReady, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · simp at h2
  · rw [if_neg (by assumption)]; exact h2

/-! ## The state invariant -/

def CodeOK (v : Bool) (c : code) : Prop :=
  ∀ pc i, PTree.get pc c = some i → BuiltinIn (Ready v) i

def Pres (v : Bool) {A : Type} (m : mon A) : Prop :=
  ∀ s, CodeOK v s.st_code → CodeOK v (resState (m s)).st_code

/-- (P2') Every function of the inlining environment is non-variadic with ready
builtins. -/
def FenvOK (fenv : funenv) : Prop :=
  ∀ id f, PTree.get id fenv = some f → ShapesReady f ∧ f.fn_sig.sig_cc.cc_vararg = none

def ShapesV (v : Bool) (f : function) : Prop :=
  ∀ pc i, PTree.get pc f.fn_code = some i → BuiltinIn (Ready v) i

theorem shapesV_of_fenv {f : function} (h : ShapesReady f ∧ f.fn_sig.sig_cc.cc_vararg = none)
    (v : Bool) : ShapesV v f := by
  intro pc i hi ef args res s he
  subst he
  have := h.1 pc ef args res s hi
  rw [h.2] at this
  exact ⟨shape_mono v this.1, this.2⟩

theorem codeOK_set {v : Bool} {c : code} (hc : CodeOK v c) (n : positive) (i : instruction)
    (hi : BuiltinIn (Ready v) i) : CodeOK v (PTree.set n i c) := by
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

theorem pres_ret {v : Bool} {A : Type} (x : A) : Pres v (ret x) := fun _ hc => hc

theorem pres_bind {v : Bool} {A B : Type} {m : mon A} {g : A → mon B} (hm : Pres v m)
    (hg : ∀ a, Pres v (g a)) : Pres v (CompCert4Lean.Backend.Inlining.bind m g) := by
  intro s hc
  have h1 := hm s hc
  unfold CompCert4Lean.Backend.Inlining.bind
  split
  rename_i a s2 h12 hms
  rw [hms] at h1
  have h2 := hg a s2 h1
  split
  rename_i b s3 h23 hgs
  rw [hgs] at h2
  exact h2

theorem pres_set_instr {v : Bool} (pc : positive) (i : instruction) (hi : BuiltinIn (Ready v) i) :
    Pres v (set_instr pc i) := fun _ hc => codeOK_set hc pc i hi

theorem pres_add_instr {v : Bool} (i : instruction) (hi : BuiltinIn (Ready v) i) : Pres v (add_instr i) :=
  fun _ hc => codeOK_set hc _ i hi

theorem pres_reserve_nodes {v : Bool} (n : positive) : Pres v (reserve_nodes n) := fun _ hc => hc

theorem pres_reserve_regs {v : Bool} (n : positive) : Pres v (reserve_regs n) := fun _ hc => hc

theorem pres_request_stack {v : Bool} (sz : Z) : Pres v (request_stack sz) := fun _ hc => hc

theorem pres_add_moves {v : Bool} : ∀ (srcs dsts : List CompCert4Lean.Backend.Registers.reg) (succ : node),
    Pres v (add_moves srcs dsts succ)
  | src :: srcs, dst :: dsts, succ => by
      unfold add_moves
      exact pres_bind (pres_add_instr _ (fun _ _ _ _ he => by cases he)) fun _ => pres_add_moves srcs dsts _
  | [], _, succ => by unfold add_moves; exact pres_ret _
  | _ :: _, [], succ => by unfold add_moves; exact pres_ret _

theorem foldl_inv {α β : Type} (P : β → Prop) (step : β → α → β) :
    ∀ (l : List α) (acc : β), (∀ a p, p ∈ l → P a → P (step a p)) → P acc → P (l.foldl step acc)
  | [], _, _, h => h
  | p :: rest, acc, hs, h =>
      foldl_inv P step rest _ (fun a q hq ha => hs a q (List.mem_cons_of_mem _ hq) ha)
        (hs acc p (List.mem_cons_self ..) h)

theorem pres_ptree_mfold {v : Bool} {A : Type} (f : positive → A → mon Unit) (tree : PTree.t A)
    (hf : ∀ k x, PTree.get k tree = some x → Pres v (f k x)) : Pres v (ptree_mfold f tree) := by
  intro s hc
  unfold ptree_mfold
  rw [PTree.fold_spec_proof]
  refine foldl_inv (fun acc => CodeOK v (resState acc).st_code) _ _ _ ?_ hc
  intro acc p hp hacc
  exact hf p.1 p.2 (PTree.elements_complete_proof tree p.1 p.2 hp) _ hacc

/-- The recursive call of `expand_cfg_rec` keeps support on supported inputs. -/
def RecOK (v : Bool) (fenv : funenv)
    (rec : ∀ fenv', size_fenv fenv' < size_fenv fenv → context → function → mon Unit) : Prop :=
  ∀ fenv' h ctx f, FenvOK fenv' → ShapesV v f → Pres v (rec fenv' h ctx f)

theorem pres_inline_function {v : Bool} (fenv : funenv) (rec) (hrec : RecOK v fenv rec) (hfenv : FenvOK fenv)
    (ctx : context) (id : ident) (f : function) (lookup : PTree.get id fenv = some f)
    (args retpc retreg) : Pres v (inline_function fenv rec ctx id f lookup args retpc retreg) := by
  unfold inline_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (hrec _ _ _ _ (fenvOK_remove hfenv id) (shapesV_of_fenv (hfenv id f lookup) v)) fun _ =>
        pres_add_moves _ _ _

theorem pres_inline_tail_function {v : Bool} (fenv : funenv) (rec) (hrec : RecOK v fenv rec)
    (hfenv : FenvOK fenv) (ctx : context) (id : ident) (f : function)
    (lookup : PTree.get id fenv = some f) (args) :
    Pres v (inline_tail_function fenv rec ctx id f lookup args) := by
  unfold inline_tail_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (hrec _ _ _ _ (fenvOK_remove hfenv id) (shapesV_of_fenv (hfenv id f lookup) v)) fun _ =>
        pres_add_moves _ _ _

theorem nb : ∀ {v : Bool} (i : instruction), (∀ ef args res s, i ≠ .Ibuiltin ef args res s) →
    BuiltinIn (Ready v) i := fun i h ef args res s he => absurd he (h ef args res s)

theorem pres_expand_instr {v : Bool} (fenv : funenv) (rec) (hrec : RecOK v fenv rec)
    (hfenv : FenvOK fenv) (ctx : context) (pc : node) (i : instruction)
    (hi : BuiltinIn (Ready v) i) : Pres v (expand_instr fenv rec ctx pc i) := by
  cases i with
  | Ibuiltin ef args res s =>
      refine pres_set_instr _ _ ?_
      intro ef' a' r' s' he
      cases he
      have := hi ef args res s rfl
      exact ⟨shape_sb ctx v ef args res this.1, this.2⟩
  | Icall sig ros args res s =>
      dsimp only [expand_instr]
      split
      · exact pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)
      · exact pres_bind (pres_inline_function fenv rec hrec hfenv _ _ _ _ _ _ _) fun _ =>
          pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)
  | Itailcall sig ros args =>
      dsimp only [expand_instr]
      split
      · split
        · exact pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)
        · exact pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)
      · exact pres_bind (pres_inline_tail_function fenv rec hrec hfenv _ _ _ _ _) fun _ =>
          pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)
  | Ireturn res =>
      dsimp only [expand_instr]
      split
      · exact pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)
      · apply pres_set_instr
        unfold inline_return
        split <;> exact nb _ fun _ _ _ _ h => by cases h
  | _ => exact pres_set_instr _ _ (nb _ fun _ _ _ _ h => by cases h)

theorem pres_expand_cfg {v : Bool} : ∀ (n : Nat) (fenv : funenv), size_fenv fenv = n → FenvOK fenv →
    ∀ ctx f, ShapesV v f → Pres v (expand_cfg fenv ctx f) := by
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

theorem pres_expand_function {v : Bool} (fenv : funenv) (hfenv : FenvOK fenv) (f : function)
    (hf : ShapesV v f) : Pres v (expand_function fenv f) := by
  unfold expand_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (pres_expand_cfg _ fenv rfl hfenv _ f hf) fun _ => pres_ret _

theorem transf_function_ready (fenv : funenv) (hfenv : FenvOK fenv) (f f' : function)
    (hf : ShapesReady f) (h : CompCert4Lean.Backend.Inlining.transf_function fenv f = .OK f') : ShapesReady f' := by
  have hfv : ShapesV f.fn_sig.sig_cc.cc_vararg.isSome f :=
    (shapesReady_iff f).mp hf
  have hinit : CodeOK f.fn_sig.sig_cc.cc_vararg.isSome initstate.st_code := fun pc i h => by
    simp [initstate, show PTree.get pc (PTree.empty instruction) = none from
      PTree.gempty _ pc] at h
  have hres := pres_expand_function fenv hfenv f hfv initstate hinit
  unfold CompCert4Lean.Backend.Inlining.transf_function at h
  split at h
  rename_i ctx s _ hexp
  rw [hexp] at hres
  split at h
  · cases h
    exact (shapesReady_iff _).mpr hres
  · cases h

/-- (P2') Inlining inlines no variadic function. -/
def NoVariadicInlined (cfg : InliningConfig) (p : program) : Prop :=
  ∀ id f, (id, Gfun (Internal f)) ∈ p.prog_defs →
    should_inline cfg (inlining_analysis cfg p) id f = true → f.fn_sig.sig_cc.cc_vararg = none

/-- (P2') as the frontend states it: upstream `C2C` gives every variadic
function the `noinline` status (`fd_vararg`, CompCert PR#15), and the bridge
passes `C2C.atom_inline` through as `inlineStatus`. -/
def VariadicNoinline (cfg : InliningConfig) (p : program) : Prop :=
  ∀ id f, (id, Gfun (Internal f)) ∈ p.prog_defs → f.fn_sig.sig_cc.cc_vararg.isSome = true →
    cfg.inlineStatus id = .noinline

theorem noVariadicInlined_of (cfg : InliningConfig) (p : program) (h : VariadicNoinline cfg p) :
    NoVariadicInlined cfg p := by
  intro id f hm hs
  cases hv : f.fn_sig.sig_cc.cc_vararg with
  | none => rfl
  | some _ =>
      have := h id f hm (by simp [hv])
      unfold should_inline at hs
      rw [this] at hs
      split at hs <;> simp_all

theorem funenv_program_ready (cfg : InliningConfig) (p : program)
    (hp : ShapesReadyProgram p) (hv : NoVariadicInlined cfg p) : FenvOK (funenv_program cfg p) := by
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
              cases hs : should_inline cfg (inlining_analysis cfg p) id f
              · exact fenvOK_remove hfenv _
              · simp only [↓reduceIte]
                intro j g hj
                rw [show PTree.get j (PTree.set id f fenv) = _ from
                  PTree.gsspec_proof j id f fenv] at hj
                split at hj
                · cases hj
                  have hm := hl _ (List.mem_cons_self ..)
                  exact ⟨hp id _ hm, hv id _ hm hs⟩
                · exact hfenv j g hj

theorem inlining_program_ready (cfg : InliningConfig) (p p' : program)
    (hp : ShapesReadyProgram p) (hv : NoVariadicInlined cfg p)
    (h : CompCert4Lean.Backend.Inlining.transf_program cfg p = .OK p') : ShapesReadyProgram p' :=
  transform_partial_program_ready _
    (fun f f' hf hok => transf_function_ready _ (funenv_program_ready cfg p hp hv) f f' hok hf)
    p p' h hp

end CompCert4Lean.Allocator.Complete.BuiltinShapesInlining
