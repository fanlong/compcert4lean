import CompCert4Lean.Backend.Inlining
import CompCert4Lean.Backend.RTLSupportedOpsPreserve
import CompCert4Lean.Backend.SelectionSupportedOps

/-!
# Inlining keeps RTL supported

Inlining copies the instructions of the caller and of the inlined callees,
shifting registers, nodes and stack offsets (`sop` only moves `Ainstack`
offsets), and adds `Omove`s and `Inop`s. So if every internal function of the
program is supported, so is every function Inlining produces.

The proof is a state invariant of Inlining's monad, as for RTLgen: every
instruction in the code under construction is supported.
-/

namespace CompCert4Lean.Backend.InliningSupportedOps

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.Inlining
open CompCert4Lean.Backend.RTLSupportedOps
open CompCert4Lean.X86.Op

def CodeOK (c : code) : Prop :=
  ∀ pc i, PTree.get pc c = some i → instrOK i = true

def resState {A : Type} {s : Inlining.state} : res (A := A) (s := s) → Inlining.state
  | .R _ s' _ => s'

/-- A monadic step keeps every instruction of the code supported. -/
def Pres {A : Type} (m : mon A) : Prop :=
  ∀ s, CodeOK s.st_code → CodeOK (resState (m s)).st_code

/-- Every function of the inlining environment is supported. -/
def FenvOK (fenv : funenv) : Prop :=
  ∀ id f, PTree.get id fenv = some f → NoUnsupportedOps f

theorem codeOK_set {c : code} (hc : CodeOK c) (n : positive) (i : instruction)
    (hi : instrOK i = true) : CodeOK (PTree.set n i c) := by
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

theorem fenvOK_ite (b : Bool) {a c : funenv} (ha : FenvOK a) (hc : FenvOK c) :
    FenvOK (if b = true then a else c) := by
  cases b
  · exact hc
  · exact ha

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

theorem pres_set_instr (pc : positive) (i : instruction) (hi : instrOK i = true) :
    Pres (set_instr pc i) := fun _ hc => codeOK_set hc pc i hi

theorem pres_add_instr (i : instruction) (hi : instrOK i = true) : Pres (add_instr i) :=
  fun _ hc => codeOK_set hc _ i hi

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

theorem foldl_inv {α β : Type} (P : β → Prop) (step : β → α → β) :
    ∀ (l : List α) (acc : β), (∀ a p, p ∈ l → P a → P (step a p)) → P acc → P (l.foldl step acc)
  | [], _, _, h => h
  | p :: rest, acc, hs, h =>
      foldl_inv P step rest _ (fun a q hq ha => hs a q (List.mem_cons_of_mem _ hq) ha)
        (hs acc p (List.mem_cons_self ..) h)

theorem pres_ptree_mfold {A : Type} (f : positive → A → mon Unit) (tree : PTree.t A)
    (hf : ∀ k v, PTree.get k tree = some v → Pres (f k v)) : Pres (ptree_mfold f tree) := by
  intro s hc
  unfold ptree_mfold
  rw [PTree.fold_spec_proof]
  refine foldl_inv (fun acc => CodeOK (resState acc).st_code) _ _ _ ?_ hc
  intro acc p hp hacc
  exact hf p.1 p.2 (PTree.elements_complete_proof tree p.1 p.2 hp) _ hacc

theorem opOK_sop (ctx : context) (op : operation) : opOK (sop ctx op) = opOK op := by
  cases op <;> rfl

/-- The recursive call of `expand_cfg_rec` keeps support on supported inputs. -/
def RecOK (fenv : funenv)
    (rec : ∀ fenv', size_fenv fenv' < size_fenv fenv → context → function → mon Unit) : Prop :=
  ∀ fenv' h ctx f, FenvOK fenv' → NoUnsupportedOps f → Pres (rec fenv' h ctx f)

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
    (ctx : context) (pc : node) (i : instruction) (hi : instrOK i = true) :
    Pres (expand_instr fenv rec ctx pc i) := by
  cases i with
  | Iop op args res s =>
      exact pres_set_instr _ _ (by simpa [instrOK, opOK_sop] using hi)
  | Iload chunk addr args dst s => exact pres_set_instr _ _ hi
  | Istore chunk addr args src s => exact pres_set_instr _ _ hi
  | Icall sig ros args res s =>
      dsimp only [expand_instr]
      split
      · exact pres_set_instr _ _ rfl
      · exact pres_bind (pres_inline_function fenv rec hrec hfenv _ _ _ _ _ _ _) fun _ =>
          pres_set_instr _ _ rfl
  | Itailcall sig ros args =>
      dsimp only [expand_instr]
      split
      · split
        · exact pres_set_instr _ _ rfl
        · exact pres_set_instr _ _ rfl
      · exact pres_bind (pres_inline_tail_function fenv rec hrec hfenv _ _ _ _ _) fun _ =>
          pres_set_instr _ _ rfl
  | Ireturn res =>
      dsimp only [expand_instr]
      split
      · exact pres_set_instr _ _ rfl
      · apply pres_set_instr
        unfold inline_return
        split <;> rfl
  | Inop s => exact pres_set_instr _ _ rfl
  | Ibuiltin ef args res s => exact pres_set_instr _ _ rfl
  | Icond cond args s1 s2 => exact pres_set_instr _ _ rfl
  | Ijumptable arg tbl => exact pres_set_instr _ _ rfl

theorem pres_expand_cfg : ∀ (n : Nat) (fenv : funenv), size_fenv fenv = n → FenvOK fenv →
    ∀ ctx f, NoUnsupportedOps f → Pres (expand_cfg fenv ctx f) := by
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
    (hf : NoUnsupportedOps f) : Pres (expand_function fenv f) := by
  unfold expand_function
  exact pres_bind (pres_reserve_nodes _) fun _ =>
    pres_bind (pres_reserve_regs _) fun _ =>
      pres_bind (pres_expand_cfg _ fenv rfl hfenv _ f hf) fun _ => pres_ret _

theorem transf_function_ok (fenv : funenv) (hfenv : FenvOK fenv) (f f' : function)
    (hf : NoUnsupportedOps f) (h : Inlining.transf_function fenv f = .OK f') :
    NoUnsupportedOps f' := by
  have hinit : CodeOK initstate.st_code := fun pc i h => by
    simp [initstate, show PTree.get pc (PTree.empty instruction) = none from
      PTree.gempty _ pc] at h
  have hres := pres_expand_function fenv hfenv f hf initstate hinit
  unfold Inlining.transf_function at h
  split at h
  rename_i ctx s _ hexp
  rw [hexp] at hres
  split at h
  · cases h
    exact hres
  · cases h

theorem funenv_program_ok (cfg : InliningConfig) (p : program)
    (hp : NoUnsupportedOpsProgram p) : FenvOK (funenv_program cfg p) := by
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
              refine fenvOK_ite _ ?_ (fenvOK_remove hfenv _)
              intro j g hj
              rw [show PTree.get j (PTree.set id f fenv) = _ from
                PTree.gsspec_proof j id f fenv] at hj
              split at hj
              · cases hj
                exact hp id (Internal _) (hl _ (List.mem_cons_self ..))
              · exact hfenv j g hj

theorem inlining_transf_program_ok (cfg : InliningConfig) (p p' : program)
    (hp : NoUnsupportedOpsProgram p) (h : Inlining.transf_program cfg p = .OK p') :
    NoUnsupportedOpsProgram p' := by
  have hfenv := funenv_program_ok cfg p hp
  intro i fd hm
  cases fd with
  | External _ => trivial
  | Internal f' =>
      obtain ⟨f, hin, hf⟩ :=
        CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ p p' h i f' hm
      exact transf_function_ok _ hfenv f f' (hp i (Internal f) hin) hf

end CompCert4Lean.Backend.InliningSupportedOps
