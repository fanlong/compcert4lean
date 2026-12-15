import CompCert4Lean.Allocator.Complete.AsmgenReady
import CompCert4Lean.Backend.Tunneling
import CompCert4Lean.Backend.Linearize
import CompCert4Lean.Backend.CleanupLabels
import CompCert4Lean.Backend.Debugvar
import CompCert4Lean.Driver.Compopts

/-!
# From allocated LTL to Asm

`AsmgenReady` (in `AsmgenReady.lean`) is checked on the allocator's LTL. This
file carries it through Tunneling, Linearize and CleanupLabels to the Linear
code Stacking consumes, and composes the result with `stacking_ok` and
`transf_function_ok`: an `AsmgenReady` function passes every pass from
Tunneling to Asmgen, given that the enumeration oracle succeeds, the frame
fits and the code fits.

Debugvar (only with `-g`) is carried as a hypothesis, `DebugvarPreserves`: its
analysis runs on bounded iteration, and the debug builtins it inserts take
their locations from the function's existing debug builtins.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op

abbrev LTLFunction := CompCert4Lean.Backend.LTL.function
abbrev LinearFunction := CompCert4Lean.Backend.Linear.function
abbrev LinearInstr := CompCert4Lean.Backend.Linear.instruction
abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-! ## Readiness of Linear code -/

/-- A Linear instruction Stacking accepts and turns into ready Mach code. -/
def linOK (cfg : Cfg) (sig : signature) (i : LinearInstr) : Bool :=
  linearInstrReady i && CompCert4Lean.Backend.Lineartyping.wt_instr cfg (sigShell sig) i

/-- Every instruction of the code is `linOK`. -/
def AllLin (cfg : Cfg) (sig : signature) (k : List LinearInstr) : Prop :=
  ∀ i, List.Mem i k → linOK cfg sig i = true

theorem allLin_nil (cfg : Cfg) (sig : signature) : AllLin cfg sig [] :=
  fun _ h => nomatch h

theorem allLin_cons {cfg : Cfg} {sig : signature} {i : LinearInstr} {k : List LinearInstr}
    (hi : linOK cfg sig i = true) (hk : AllLin cfg sig k) : AllLin cfg sig (i :: k) := by
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ hx => exact hk x hx

theorem linOK_label (cfg : Cfg) (sig : signature) (l) :
    linOK cfg sig (.Llabel l) = true := rfl

theorem linOK_goto (cfg : Cfg) (sig : signature) (l) :
    linOK cfg sig (.Lgoto l) = true := rfl

/-- `Lineartyping.wt_instr` reads only the function's signature. -/
theorem wt_instr_sig (cfg : Cfg) (f g : LinearFunction) (h : f.fn_sig = g.fn_sig)
    (i : LinearInstr) :
    CompCert4Lean.Backend.Lineartyping.wt_instr cfg f i =
      CompCert4Lean.Backend.Lineartyping.wt_instr cfg g i := by
  have hslot : CompCert4Lean.Backend.Lineartyping.slot_valid cfg f =
      CompCert4Lean.Backend.Lineartyping.slot_valid cfg g := by
    funext sl ofs ty
    unfold CompCert4Lean.Backend.Lineartyping.slot_valid
    rw [h]
  have hloc : CompCert4Lean.Backend.Lineartyping.loc_valid cfg f =
      CompCert4Lean.Backend.Lineartyping.loc_valid cfg g := by
    funext l
    unfold CompCert4Lean.Backend.Lineartyping.loc_valid
    rw [hslot]
  cases i <;> simp only [CompCert4Lean.Backend.Lineartyping.wt_instr, hslot, hloc]

theorem type_of_condition_negate (c : condition) :
    type_of_condition (negate_condition c) = type_of_condition c := by
  cases c <;> rfl

theorem condReady_negate (c : condition) (args : List mreg) :
    condReady (negate_condition c) args = condReady c args := by
  simp only [condReady, type_of_condition_negate]

/-! ## Generic folds -/

theorem list_fold_left_pres {A B : Type} (P : B → Prop) (Q : A → Prop) (f : A → B → B)
    (hf : ∀ x acc, Q x → P acc → P (f x acc)) :
    ∀ (l : List A) (acc : B), (∀ x, List.Mem x l → Q x) → P acc →
      P (CompCert4Lean.Lib.Coqlib.list_fold_left f acc l)
  | [], _, _, hacc => hacc
  | x :: xs, acc, hl, hacc => by
      simp only [CompCert4Lean.Lib.Coqlib.list_fold_left]
      exact list_fold_left_pres P Q f hf xs _ (fun y hy => hl y (List.Mem.tail _ hy))
        (hf x acc (hl x (List.Mem.head _)) hacc)

theorem list_fold_right_pres {A B : Type} (P : B → Prop) (Q : A → Prop) (f : A → B → B)
    (hf : ∀ x acc, Q x → P acc → P (f x acc))
    (l : List A) (base : B) (hl : ∀ x, List.Mem x l → Q x) (hbase : P base) :
    P (CompCert4Lean.Lib.Coqlib.list_fold_right f l base) := by
  unfold CompCert4Lean.Lib.Coqlib.list_fold_right
  exact list_fold_left_pres P Q f hf _ base (fun x hx => hl x (List.mem_reverse.mp hx)) hbase

/-! ## LTL blocks -/

/-- Every block of the LTL code consists of ready instructions. -/
def BlocksReady (cfg : Cfg) (sig : signature) (c : CompCert4Lean.Backend.LTL.code) : Prop :=
  ∀ pc b, CompCert4Lean.Lib.Maps.PTree.get pc c = some b →
    ∀ i, List.Mem i b → ltlInstrReady cfg sig i = true

theorem asmgenReady_blocks (cfg : Cfg) (f : LTLFunction) (h : AsmgenReady cfg f = true) :
    BlocksReady cfg f.fn_sig f.fn_code := by
  intro pc b hget i hi
  have hmem := CompCert4Lean.Lib.Maps.PTree.elements_correct_proof f.fn_code pc hget
  unfold AsmgenReady at h
  have := List.all_eq_true.mp h _ hmem
  exact List.all_eq_true.mp this i hi

/-! ## Tunneling -/

theorem tunnel_instr_ready (cfg : Cfg) (sig : signature) (u)
    (i : CompCert4Lean.Backend.LTL.instruction) (h : ltlInstrReady cfg sig i = true) :
    ltlInstrReady cfg sig (CompCert4Lean.Backend.Tunneling.tunnel_instr u i) = true := by
  cases i with
  | Lcond c args s1 s2 =>
      simp only [CompCert4Lean.Backend.Tunneling.tunnel_instr]
      split
      · rfl
      · exact h
  | Ljumptable arg tbl => exact h
  | _ => exact h

theorem tunnel_blocks_ready (cfg : Cfg) (f : LTLFunction)
    (h : BlocksReady cfg f.fn_sig f.fn_code) :
    BlocksReady cfg (CompCert4Lean.Backend.Tunneling.tunnel_function f).fn_sig
      (CompCert4Lean.Backend.Tunneling.tunnel_function f).fn_code := by
  intro pc b hget i hi
  simp only [CompCert4Lean.Backend.Tunneling.tunnel_function] at hget ⊢
  have hg : CompCert4Lean.Lib.Maps.PTree.get pc
      (CompCert4Lean.Lib.Maps.PTree.map1
        (CompCert4Lean.Backend.Tunneling.tunnel_block
          (CompCert4Lean.Backend.Tunneling.record_gotos f)) f.fn_code) =
      Option.map (CompCert4Lean.Backend.Tunneling.tunnel_block
          (CompCert4Lean.Backend.Tunneling.record_gotos f))
        (CompCert4Lean.Lib.Maps.PTree.get pc f.fn_code) :=
    CompCert4Lean.Lib.Maps.PTree.gmap1 _ pc f.fn_code
  rw [hg] at hget
  cases hb : CompCert4Lean.Lib.Maps.PTree.get pc f.fn_code with
  | none => rw [hb] at hget; cases hget
  | some b0 =>
      rw [hb] at hget
      cases hget
      simp only [CompCert4Lean.Backend.Tunneling.tunnel_block] at hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact tunnel_instr_ready cfg _ _ j (h pc b0 hb j hj)

/-! ## Linearize -/

theorem add_branch_ok (cfg : Cfg) (sig : signature) (s) (k : List LinearInstr)
    (hk : AllLin cfg sig k) :
    AllLin cfg sig (CompCert4Lean.Backend.Linearize.add_branch s k) := by
  unfold CompCert4Lean.Backend.Linearize.add_branch
  cases CompCert4Lean.Backend.Linearize.starts_with s k
  · exact allLin_cons (linOK_goto cfg sig s) hk
  · exact hk

theorem linearize_block_ok (cfg : Cfg) (sig : signature) :
    ∀ (b : CompCert4Lean.Backend.LTL.bblock) (k : List LinearInstr),
      (∀ i, List.Mem i b → ltlInstrReady cfg sig i = true) → AllLin cfg sig k →
      AllLin cfg sig (CompCert4Lean.Backend.Linearize.linearize_block b k)
  | [], _, _, hk => hk
  | i :: b', k, hb, hk => by
      have hi := hb i (List.Mem.head _)
      have hb' : ∀ j, List.Mem j b' → ltlInstrReady cfg sig j = true :=
        fun j hj => hb j (List.Mem.tail _ hj)
      have ih := linearize_block_ok cfg sig b' k hb' hk
      cases i with
      | Lop op args res =>
          exact allLin_cons hi ih
      | Lload chunk addr args dst => exact allLin_cons hi ih
      | Lgetstack sl ofs ty dst => exact allLin_cons hi ih
      | Lsetstack src sl ofs ty => exact allLin_cons hi ih
      | Lstore chunk addr args src => exact allLin_cons hi ih
      | Lcall sig' ros => exact allLin_cons hi ih
      | Ltailcall sig' ros => exact allLin_cons hi hk
      | Lbuiltin ef args res => exact allLin_cons hi ih
      | Lbranch s => exact add_branch_ok cfg sig s k hk
      | Lcond c args s1 s2 =>
          simp only [CompCert4Lean.Backend.Linearize.linearize_block]
          cases CompCert4Lean.Backend.Linearize.starts_with s1 k
          · refine allLin_cons ?_ (add_branch_ok cfg sig s2 k hk)
            simpa [linOK, linearInstrReady, ltlInstrReady,
              CompCert4Lean.Backend.Lineartyping.wt_instr] using hi
          · refine allLin_cons ?_ (add_branch_ok cfg sig s1 k hk)
            simp only [linOK, linearInstrReady, condReady_negate]
            simpa [ltlInstrReady, CompCert4Lean.Backend.Lineartyping.wt_instr] using hi
      | Ljumptable arg tbl =>
          refine allLin_cons ?_ hk
          simpa [linOK, linearInstrReady, ltlInstrReady, ltlToLinear,
            CompCert4Lean.Backend.Lineartyping.wt_instr] using hi
      | Lreturn => exact allLin_cons hi hk

theorem linearize_body_ok (cfg : Cfg) (f : LTLFunction) (enum : List CompCert4Lean.Backend.LTL.node)
    (h : BlocksReady cfg f.fn_sig f.fn_code) :
    AllLin cfg f.fn_sig (CompCert4Lean.Backend.Linearize.linearize_body f enum) := by
  unfold CompCert4Lean.Backend.Linearize.linearize_body
  apply list_fold_right_pres (AllLin cfg f.fn_sig) (fun _ => True)
  · intro pc k _ hk
    unfold CompCert4Lean.Backend.Linearize.linearize_node
    split
    · exact hk
    · rename_i b hb
      exact allLin_cons (linOK_label cfg _ pc) (linearize_block_ok cfg _ b k (h pc b hb) hk)
  · intros; trivial
  · exact allLin_nil cfg _

theorem linearize_ok (cfg : Cfg) (service) (f : LTLFunction) (lf : LinearFunction)
    (h : BlocksReady cfg f.fn_sig f.fn_code)
    (hlf : CompCert4Lean.Backend.Linearize.transf_function true service f = .OK lf) :
    lf.fn_sig = f.fn_sig ∧ AllLin cfg f.fn_sig lf.fn_code := by
  unfold CompCert4Lean.Backend.Linearize.transf_function at hlf
  split at hlf
  · cases hlf
  · cases hlf
    exact ⟨rfl, add_branch_ok cfg _ _ _ (linearize_body_ok cfg f _ h)⟩

/-! ## CleanupLabels -/

theorem cleanup_ok (cfg : Cfg) (sig : signature) (lf : LinearFunction)
    (h : AllLin cfg sig lf.fn_code) :
    AllLin cfg sig (CompCert4Lean.Backend.CleanupLabels.transf_function lf).fn_code := by
  simp only [CompCert4Lean.Backend.CleanupLabels.transf_function,
    CompCert4Lean.Backend.CleanupLabels.cleanup_labels,
    CompCert4Lean.Backend.CleanupLabels.remove_unused_labels]
  apply list_fold_right_pres (AllLin cfg sig) (fun i => linOK cfg sig i = true)
  · intro i k hi hk
    cases i with
    | Llabel lbl =>
        show AllLin cfg sig (if CompCert4Lean.Backend.CleanupLabels.Labelset.mem lbl
          (CompCert4Lean.Backend.CleanupLabels.labels_branched_to lf.fn_code) = true then _ else _)
        cases CompCert4Lean.Backend.CleanupLabels.Labelset.mem lbl
          (CompCert4Lean.Backend.CleanupLabels.labels_branched_to lf.fn_code)
        · exact hk
        · exact allLin_cons hi hk
    | _ => exact allLin_cons hi hk
  · exact h
  · exact allLin_nil cfg sig

/-! ## Stacking's typing check -/

theorem wt_function_of_allLin (cfg : Cfg) (lf : LinearFunction)
    (h : AllLin cfg lf.fn_sig lf.fn_code) :
    CompCert4Lean.Backend.Lineartyping.wt_function cfg lf = true := by
  unfold CompCert4Lean.Backend.Lineartyping.wt_function CompCert4Lean.Backend.Lineartyping.wt_code
  apply (CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.forallb_forall _ _).mpr
  intro i hi
  have := h i hi
  simp only [linOK, Bool.and_eq_true] at this
  rw [wt_instr_sig cfg lf (sigShell lf.fn_sig) rfl]
  exact this.2

theorem linearInstrReady_of_allLin {cfg : Cfg} {sig : signature} {k : List LinearInstr}
    (h : AllLin cfg sig k) : ∀ i, List.Mem i k → linearInstrReady i = true := by
  intro i hi
  have := h i hi
  simp only [linOK, Bool.and_eq_true] at this
  exact this.1

/-! ## Debugvar -/

/-- Hypothesis for `-g`: Debugvar succeeds on ready Linear code and keeps it
ready. Its analysis iterates with bounded fuel (`PrimIter.iterate`), and the
debug builtins it inserts reuse the locations of existing debug builtins;
neither fact is proved here. -/
def DebugvarPreserves (cfg : Cfg) (lf : LinearFunction) : Prop :=
  AllLin cfg lf.fn_sig lf.fn_code →
    ∃ lf', CompCert4Lean.Backend.Debugvar.transf_function true cfg lf = .OK lf' ∧
      lf'.fn_sig = lf.fn_sig ∧ AllLin cfg lf'.fn_sig lf'.fn_code

/-! ## The downstream pipeline -/

/-- Stacking's frame fits. -/
def FrameFits (cfg : Cfg) (lf : LinearFunction) : Prop :=
  ¬ CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
    CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned
    (CompCert4Lean.X86.Stacklayout.make_env cfg
      (CompCert4Lean.Backend.Bounds.function_bounds cfg lf)).fe_size

/-- Asmgen's code fits. -/
def CodeFits (mf : CompCert4Lean.Backend.Mach.function) : Prop :=
  ∀ tf, CompCert4Lean.X86.Asmgen.transl_function mf = .OK tf →
    ¬ CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
      CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned
      (CompCert4Lean.Lib.Coqlib.list_length_z tf.fn_code)

/-- Stacking then Asmgen accept ready Linear code whose frame and code fit. -/
theorem stacking_asmgen_ok (cfg : Cfg) (lf : LinearFunction)
    (h : AllLin cfg lf.fn_sig lf.fn_code) (hframe : FrameFits cfg lf)
    (hsize : ∀ mf, CompCert4Lean.Backend.Stacking.transf_function cfg lf = .OK mf → CodeFits mf) :
    ∃ mf, CompCert4Lean.Backend.Stacking.transf_function cfg lf = .OK mf ∧
      Succeeds (CompCert4Lean.X86.Asmgen.transf_function mf) := by
  obtain ⟨mf, hmf, hready⟩ := stacking_ok cfg lf (wt_function_of_allLin cfg lf h)
    (linearInstrReady_of_allLin h) hframe
  exact ⟨mf, hmf, transf_function_ok mf hready (hsize mf hmf)⟩

/-- The Linear function Linearize and CleanupLabels produce. -/
def linearOf (service : CompCert4Lean.Backend.Linearize.EnumerationService) (f : LTLFunction) :
    res LinearFunction :=
  match CompCert4Lean.Backend.Linearize.transf_function true service
      (CompCert4Lean.Backend.Tunneling.tunnel_function f) with
  | .OK lf => .OK (CompCert4Lean.Backend.CleanupLabels.transf_function lf)
  | .Error e => .Error e

/-- Tunneling, Linearize and CleanupLabels keep an `AsmgenReady` function ready,
given that Linearize's enumeration oracle succeeds. -/
theorem linearOf_ok (cfg : Cfg) (service) (f : LTLFunction) (hready : AsmgenReady cfg f = true)
    (henum : Succeeds (CompCert4Lean.Backend.Linearize.enumerate true service
      (CompCert4Lean.Backend.Tunneling.tunnel_function f))) :
    ∃ lf, linearOf service f = .OK lf ∧ lf.fn_sig = f.fn_sig ∧ AllLin cfg lf.fn_sig lf.fn_code := by
  have hb := tunnel_blocks_ready cfg f (asmgenReady_blocks cfg f hready)
  obtain ⟨enum, he⟩ := henum
  have hlin : CompCert4Lean.Backend.Linearize.transf_function true service
      (CompCert4Lean.Backend.Tunneling.tunnel_function f) = .OK
      { fn_sig := f.fn_sig
        fn_stacksize := f.fn_stacksize
        fn_code := CompCert4Lean.Backend.Linearize.add_branch
          (CompCert4Lean.Backend.Tunneling.tunnel_function f).fn_entrypoint
          (CompCert4Lean.Backend.Linearize.linearize_body
            (CompCert4Lean.Backend.Tunneling.tunnel_function f) enum) } := by
    unfold CompCert4Lean.Backend.Linearize.transf_function
    rw [he]
    rfl
  obtain ⟨hsig, hall⟩ := linearize_ok cfg service _ _ hb hlin
  refine ⟨_, ?_, ?_, cleanup_ok cfg _ _ hall⟩
  · unfold linearOf; rw [hlin]
  · exact hsig

/-- Debugvar under `-g`, the identity otherwise. -/
def debugStage (cfg : Cfg) (lf : LinearFunction) : res LinearFunction :=
  if CompCert4Lean.Driver.Compopts.debug cfg then
    CompCert4Lean.Backend.Debugvar.transf_function true cfg lf
  else .OK lf

/-- `lf'` is the Linear function the pipeline hands to Stacking for `f`. -/
def ReachesStacking (cfg : Cfg) (service : CompCert4Lean.Backend.Linearize.EnumerationService) (f : LTLFunction) (lf' : LinearFunction) : Prop :=
  ∃ lf, linearOf service f = .OK lf ∧ debugStage cfg lf = .OK lf'

/-- **Asmgen acceptance.** If the allocator's LTL function is `AsmgenReady`,
Linearize's enumeration oracle succeeds, Debugvar (under `-g`) preserves
readiness, and the frame and the generated code of this function fit, then
every pass from Tunneling to Asmgen accepts it. -/
theorem asmgen_accepts (cfg : Cfg) (service) (f : LTLFunction)
    (hready : AsmgenReady cfg f = true)
    (henum : Succeeds (CompCert4Lean.Backend.Linearize.enumerate true service
      (CompCert4Lean.Backend.Tunneling.tunnel_function f)))
    (hdebug : ∀ lf, linearOf service f = .OK lf →
      CompCert4Lean.Driver.Compopts.debug cfg = true → DebugvarPreserves cfg lf)
    (hframe : ∀ lf', ReachesStacking cfg service f lf' → FrameFits cfg lf')
    (hsize : ∀ lf' mf, ReachesStacking cfg service f lf' →
      CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf → CodeFits mf) :
    ∃ lf', ReachesStacking cfg service f lf' ∧
      ∃ mf, CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf ∧
        Succeeds (CompCert4Lean.X86.Asmgen.transf_function mf) := by
  obtain ⟨lf, hlf, _, hall⟩ := linearOf_ok cfg service f hready henum
  have go : ∀ lf', debugStage cfg lf = .OK lf' → AllLin cfg lf'.fn_sig lf'.fn_code →
      ∃ lf', ReachesStacking cfg service f lf' ∧
        ∃ mf, CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf ∧
          Succeeds (CompCert4Lean.X86.Asmgen.transf_function mf) := by
    intro lf' hd hall'
    have hr : ReachesStacking cfg service f lf' := ⟨lf, hlf, hd⟩
    exact ⟨lf', hr, stacking_asmgen_ok cfg lf' hall' (hframe lf' hr) (hsize lf' · hr)⟩
  cases hd : CompCert4Lean.Driver.Compopts.debug cfg
  · exact go lf (by simp [debugStage, hd]) hall
  · obtain ⟨lf', hdv, _, hall'⟩ := hdebug lf hlf hd hall
    exact go lf' (by simp [debugStage, hd, hdv]) hall'

end CompCert4Lean.Allocator.Complete.AsmgenReady
