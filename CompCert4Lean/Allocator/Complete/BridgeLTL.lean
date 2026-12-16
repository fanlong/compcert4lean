import CompCert4Lean.Allocator.Complete.BridgeLinear
import CompCert4Lean.Allocator.Complete.AsmgenProgram
import CompCert4Lean.Backend.SelectionSupportedOps

/-!
# The bridge's builtin check, stated on LTL

`LTLBuiltinsOK f` checks every LTL builtin of `f` with the bridge's
`builtinCompatible`, on the operand shapes Asm will see with stack offsets
erased (`BridgeLinear.ltlShape`). Tunneling, Linearize and CleanupLabels copy
builtins unchanged. Debugvar (under `-g`) adds debug builtins: end-of-range
ones have no argument, start-of-range ones take one argument recorded from an
existing debug builtin, which already passed the check. So the check holds of
the Linear function Stacking receives (`LinearBuiltinsOK`), and
`BridgeLinear.asmFunctionCompatible_of_linear` gives the Asm check.

`bridgeAccepts_of_builtinsOK` derives `BridgeAccepts` for a whole program.
-/

namespace CompCert4Lean.Allocator.Complete.BridgeLTL

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Backend.Debugvar
open CompCert4Lean.Allocator.Complete.BridgeCompat
open CompCert4Lean.Allocator.Complete.BridgeLinear
open CompCert4Lean.Allocator.Complete.AsmgenReady

abbrev LInstr := CompCert4Lean.Backend.Linear.instruction

/-- The bridge's check on one builtin, on offset-free shapes. -/
def builtinOK (v : Bool) (ef : external_function) (args : List (builtin_arg loc))
    (res : builtin_res CompCert4Lean.X86.Machregs.mreg) : Bool :=
  builtinCompatible v ef (args.map ltlShape) (map_builtin_res CompCert4Lean.X86.Asm.preg_of res)

def linB (v : Bool) : LInstr → Bool
  | .Lbuiltin ef args res => builtinOK v ef args res
  | _ => true

def ltlB (v : Bool) : CompCert4Lean.Backend.LTL.instruction → Bool
  | .Lbuiltin ef args res => builtinOK v ef args res
  | _ => true

/-- Every builtin of the LTL function passes the bridge's check. -/
def LTLBuiltinsOK (f : CompCert4Lean.Backend.LTL.function) : Bool :=
  (CompCert4Lean.Lib.Maps.PTree.elements f.fn_code).all fun (_, block) =>
    block.all (ltlB f.fn_sig.sig_cc.cc_vararg.isSome)

def AllB (v : Bool) (k : List LInstr) : Prop := ∀ i, List.Mem i k → linB v i = true

theorem allB_nil (v) : AllB v [] := fun _ h => nomatch h

theorem allB_cons {v} {i : LInstr} {k} (hi : linB v i = true) (hk : AllB v k) : AllB v (i :: k) := by
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ hx => exact hk x hx

/-! ## Tunneling, Linearize, CleanupLabels -/

def BlocksB (v : Bool) (c : CompCert4Lean.Backend.LTL.code) : Prop :=
  ∀ pc b, CompCert4Lean.Lib.Maps.PTree.get pc c = some b → ∀ i, List.Mem i b → ltlB v i = true

theorem blocksB_of_ok (f : CompCert4Lean.Backend.LTL.function) (h : LTLBuiltinsOK f = true) :
    BlocksB f.fn_sig.sig_cc.cc_vararg.isSome f.fn_code := by
  intro pc b hget i hi
  have hmem := CompCert4Lean.Lib.Maps.PTree.elements_correct_proof f.fn_code pc hget
  unfold LTLBuiltinsOK at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ hmem) i hi

theorem tunnel_blocksB (v) (f : CompCert4Lean.Backend.LTL.function) (h : BlocksB v f.fn_code) :
    BlocksB v (CompCert4Lean.Backend.Tunneling.tunnel_function f).fn_code := by
  intro pc b hget i hi
  simp only [CompCert4Lean.Backend.Tunneling.tunnel_function] at hget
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
      have := h pc b0 hb j hj
      cases j with
      | Lcond c args s1 s2 =>
          simp only [CompCert4Lean.Backend.Tunneling.tunnel_instr]
          split <;> rfl
      | _ => exact this

theorem add_branchB (v) (s) (k : List LInstr) (hk : AllB v k) :
    AllB v (CompCert4Lean.Backend.Linearize.add_branch s k) := by
  unfold CompCert4Lean.Backend.Linearize.add_branch
  cases CompCert4Lean.Backend.Linearize.starts_with s k
  · exact allB_cons rfl hk
  · exact hk

theorem linearize_blockB (v) :
    ∀ (b : CompCert4Lean.Backend.LTL.bblock) (k : List LInstr),
      (∀ i, List.Mem i b → ltlB v i = true) → AllB v k →
      AllB v (CompCert4Lean.Backend.Linearize.linearize_block b k)
  | [], _, _, hk => hk
  | i :: b', k, hb, hk => by
      have hi := hb i (List.Mem.head _)
      have ih := linearize_blockB v b' k (fun j hj => hb j (List.Mem.tail _ hj)) hk
      cases i with
      | Ltailcall sig' ros => exact allB_cons rfl hk
      | Lbuiltin ef args res => exact allB_cons hi ih
      | Lbranch s => exact add_branchB v s k hk
      | Lcond c args s1 s2 =>
          simp only [CompCert4Lean.Backend.Linearize.linearize_block]
          cases CompCert4Lean.Backend.Linearize.starts_with s1 k
          · exact allB_cons rfl (add_branchB v s2 k hk)
          · exact allB_cons rfl (add_branchB v s1 k hk)
      | Ljumptable arg tbl => exact allB_cons rfl hk
      | Lreturn => exact allB_cons rfl hk
      | _ => exact allB_cons rfl ih

theorem linearize_okB (v) (service) (f : CompCert4Lean.Backend.LTL.function)
    (lf : CompCert4Lean.Backend.Linear.function) (h : BlocksB v f.fn_code)
    (hlf : CompCert4Lean.Backend.Linearize.transf_function true service f = .OK lf) :
    lf.fn_sig = f.fn_sig ∧ AllB v lf.fn_code := by
  unfold CompCert4Lean.Backend.Linearize.transf_function at hlf
  split at hlf
  · cases hlf
  · cases hlf
    refine ⟨rfl, add_branchB v _ _ ?_⟩
    unfold CompCert4Lean.Backend.Linearize.linearize_body
    apply list_fold_right_pres (AllB v) (fun _ => True)
    · intro pc k _ hk
      unfold CompCert4Lean.Backend.Linearize.linearize_node
      split
      · exact hk
      · rename_i b hb
        exact allB_cons rfl (linearize_blockB v b k (h pc b hb) hk)
    · intros; trivial
    · exact allB_nil v

theorem cleanup_okB (v) (lf : CompCert4Lean.Backend.Linear.function) (h : AllB v lf.fn_code) :
    AllB v (CompCert4Lean.Backend.CleanupLabels.transf_function lf).fn_code := by
  simp only [CompCert4Lean.Backend.CleanupLabels.transf_function,
    CompCert4Lean.Backend.CleanupLabels.cleanup_labels,
    CompCert4Lean.Backend.CleanupLabels.remove_unused_labels]
  apply list_fold_right_pres (AllB v) (fun i => linB v i = true)
  · intro i k hi hk
    cases i with
    | Llabel lbl =>
        show AllB v (if CompCert4Lean.Backend.CleanupLabels.Labelset.mem lbl
          (CompCert4Lean.Backend.CleanupLabels.labels_branched_to lf.fn_code) = true then _ else _)
        cases CompCert4Lean.Backend.CleanupLabels.Labelset.mem lbl
          (CompCert4Lean.Backend.CleanupLabels.labels_branched_to lf.fn_code)
        · exact hk
        · exact allB_cons hi hk
    | _ => exact allB_cons hi hk
  · exact h
  · exact allB_nil v

/-! ## Debugvar -/

/-- A recorded debug location passes the annotation check. -/
def ArgB (a : builtin_arg loc) : Prop := supportedAnnotationArg (ltlShape a) = true

def AvailB (s : avail) : Prop := ∀ e, List.Mem e (s : List (ident × debuginfo)) → ArgB e.2.1
def OptB (s : Option avail) : Prop := ∀ a, s = some a → AvailB a
def LmB (lm : labelmap) : Prop :=
  ∀ lbl s, CompCert4Lean.Lib.Maps.PTree.get lbl lm.1 = some s → AvailB s

theorem availB_nil : AvailB ([] : List (ident × debuginfo)) := fun _ h => nomatch h

theorem availB_sub {s t : avail}
    (hsub : ∀ e, List.Mem e (t : List (ident × debuginfo)) → List.Mem e (s : List (ident × debuginfo)))
    (hs : AvailB s) : AvailB t := fun e he => hs e (hsub e he)

theorem normalize_debug_1_mem (a : builtin_arg loc) (i : debuginfo)
    (h : normalize_debug_1 a = some i) : i.1 = a := by
  unfold normalize_debug_1 at h
  split at h <;> (try cases h) <;> rfl

theorem normalize_debug_mem :
    ∀ (args : List (builtin_arg loc)) (i : debuginfo), normalize_debug args = some i →
      List.Mem i.1 args
  | [], _, h => by simp [normalize_debug] at h
  | a :: rest, i, h => by
      have hconst : (match normalize_debug rest with
          | some i => some i
          | none => normalize_debug_1 a) = some i → List.Mem i.1 (a :: rest) := by
        intro hr
        split at hr
        · cases hr
          exact List.Mem.tail _ (normalize_debug_mem rest _ (by assumption))
        · rw [normalize_debug_1_mem a i hr]; exact List.Mem.head _
      cases a <;> simp only [normalize_debug] at h <;>
        first
        | exact hconst h
        | (rw [normalize_debug_1_mem _ i h]; exact List.Mem.head _)

theorem annot_of_builtinOK (v) (k txt targs) (args : List (builtin_arg loc)) (res)
    (h : builtinOK v (.EF_debug k txt targs) args res = true) :
    ∀ a, List.Mem a args → ArgB a := by
  simp only [builtinOK, builtinCompatible, Bool.and_eq_true] at h
  intro a ha
  have := List.all_eq_true.mp h.2 (ltlShape a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact this

theorem set_debug_infoB (v : ident) (args : List (builtin_arg loc)) (s : avail)
    (hargs : ∀ a, List.Mem a args → ArgB a) (hs : AvailB s) :
    AvailB (set_debug_info v args s) := by
  unfold set_debug_info
  split
  · rename_i i hi
    intro e he
    rcases set_state_mem v i s e he with rfl | he
    · exact hargs _ (normalize_debug_mem args i hi)
    · exact hs e he
  · exact availB_sub (remove_state_mem v s) hs

theorem update_labelB (lbl) (s : avail) (lm : labelmap) (hs : AvailB s) (hlm : LmB lm) :
    LmB (update_label lbl s lm).1 ∧ AvailB (update_label lbl s lm).2 := by
  unfold update_label
  split
  · refine ⟨fun l t ht => ?_, hs⟩
    rw [show CompCert4Lean.Lib.Maps.PTree.get l (CompCert4Lean.Lib.Maps.PTree.set lbl s lm.1) = _ from
      CompCert4Lean.Lib.Maps.PTree.gsspec_proof l lbl s lm.1] at ht
    split at ht
    · cases ht; exact hs
    · exact hlm l t ht
  · rename_i s2 hs2
    have hs2ok : AvailB s2 := hlm lbl s2 hs2
    dsimp only
    split
    · exact ⟨hlm, hs2ok⟩
    · have hj : AvailB (join s s2) := availB_sub (join_mem s s2) hs
      refine ⟨fun l t ht => ?_, hj⟩
      rw [show CompCert4Lean.Lib.Maps.PTree.get l
          (CompCert4Lean.Lib.Maps.PTree.set lbl (join s s2) lm.1) = _ from
        CompCert4Lean.Lib.Maps.PTree.gsspec_proof l lbl (join s s2) lm.1] at ht
      split at ht
      · cases ht; exact hj
      · exact hlm l t ht

theorem update_labelsB : ∀ (lbls : List CompCert4Lean.Backend.Linear.label) (s : avail)
    (lm : labelmap), AvailB s → LmB lm → LmB (update_labels lbls s lm)
  | [], _, _, _, hlm => hlm
  | l :: rest, s, lm, hs, hlm => update_labelsB rest s _ hs (update_labelB l s lm hs hlm).1

section
variable {cfg : Cfg} {vb : Bool}

theorem transferB (lm : labelmap) (before : Option avail) (i : LInstr)
    (hi : linB vb i = true) (hlm : LmB lm) (hb : OptB before) :
    LmB (transfer cfg lm before i).1 ∧ OptB (transfer cfg lm before i).2 := by
  cases before with
  | none =>
      cases i <;> simp only [transfer] <;> refine ⟨hlm, ?_⟩ <;>
        first
        | (intro a ha; cases ha)
        | (intro a ha; exact hlm _ a ha)
  | some s =>
      have hs := hb s rfl
      cases i with
      | Lgetstack _ _ _ rd =>
          exact ⟨hlm, fun a ha => by cases ha; exact availB_sub (kill_mem _ s) hs⟩
      | Lsetstack _ sl ofs ty =>
          exact ⟨hlm, fun a ha => by cases ha; exact availB_sub (kill_mem _ s) hs⟩
      | Lop _ _ dst =>
          exact ⟨hlm, fun a ha => by cases ha; exact availB_sub (kill_mem _ s) hs⟩
      | Lload _ _ _ dst =>
          exact ⟨hlm, fun a ha => by cases ha; exact availB_sub (kill_mem _ s) hs⟩
      | Lstore => exact ⟨hlm, hb⟩
      | Lcall =>
          exact ⟨hlm, fun a ha => by cases ha; exact availB_sub (kill_at_call_mem cfg s) hs⟩
      | Ltailcall => exact ⟨hlm, fun a ha => by cases ha⟩
      | Lbuiltin ef args res =>
          refine ⟨hlm, fun a ha => ?_⟩
          simp only [transfer] at ha
          cases ha
          apply availB_sub (kill_res_mem res _)
          split
          · rename_i x hx
            cases ef with
            | EF_debug k txt targs =>
                exact set_debug_infoB _ args s (annot_of_builtinOK vb k txt targs args res hi) hs
            | _ => simp [is_debug_setvar] at hx
          · exact hs
      | Llabel lbl =>
          have := update_labelB lbl s lm hs hlm
          exact ⟨this.1, fun a ha => by cases ha; exact this.2⟩
      | Lgoto lbl =>
          exact ⟨(update_labelB lbl s lm hs hlm).1, fun a ha => by cases ha⟩
      | Lcond _ _ lbl =>
          exact ⟨(update_labelB lbl s lm hs hlm).1, hb⟩
      | Ljumptable _ lbls =>
          exact ⟨update_labelsB lbls s lm hs hlm, fun a ha => by cases ha⟩
      | Lreturn => exact ⟨hlm, fun a ha => by cases ha⟩

theorem ana_codeB : ∀ (lm : labelmap) (before : Option avail) (c : List LInstr),
    AllB vb c → LmB lm → OptB before → LmB (ana_code cfg lm before c)
  | _, _, [], _, hlm, _ => hlm
  | lm, before, i :: rest, hc, hlm, hb => by
      simp only [ana_code]
      have ht := transferB (cfg := cfg) lm before i (hc i (List.Mem.head _)) hlm hb
      exact ana_codeB _ _ rest (fun j hj => hc j (List.Mem.tail _ hj)) ht.1 ht.2

theorem topB : OptB (some top) := by
  intro a ha
  cases ha
  exact availB_nil

theorem ana_functionB (lf : CompCert4Lean.Backend.Linear.function) (hc : AllB vb lf.fn_code)
    (lm : labelmap) (h : ana_function true cfg lf = some lm) : LmB lm := by
  unfold ana_function ana_functionWF at h
  cases h
  have key : ∀ a, LmB a → LmB (Termination.iterate cfg lf.fn_code a) := by
    intro a
    induction a using (Termination.ord_wf lf.fn_code).induction with
    | _ a ih =>
        intro ha
        rw [Termination.iterate_unfold]
        split
        · rename_i b hb
          unfold ana_iter at hb
          dsimp only at hb
          split at hb
          · cases hb
          · cases hb; exact ha
        · rename_i a' ha'
          refine ih a' (Termination.ana_iter_ord cfg lf.fn_code a a' ha') ?_
          unfold ana_iter at ha'
          dsimp only at ha'
          split at ha'
          · cases ha'; exact ana_codeB _ _ _ hc ha topB
          · cases ha'
  apply key
  intro l s hs
  rw [CompCert4Lean.Lib.Maps.PTree.gempty] at hs
  cases hs

theorem skip_debug_setvarB (lm : labelmap) (hlm : LmB lm) :
    ∀ (before : Option avail) (c : List LInstr), AllB vb c → OptB before →
      OptB (skip_debug_setvar cfg lm before c)
  | _, [], _, hb => hb
  | before, i :: rest, hc, hb => by
      simp only [skip_debug_setvar]
      split
      · exact skip_debug_setvarB lm hlm _ rest (fun j hj => hc j (List.Mem.tail _ hj))
          (transferB (cfg := cfg) lm before i (hc i (List.Mem.head _)) hlm hb).2
      · exact hb

theorem add_end_rangeB (vi : ident × debuginfo) (c : List LInstr) (hc : AllB vb c) :
    AllB vb (add_end_range vi c) :=
  allB_cons rfl hc

theorem add_start_rangeB (vi : ident × debuginfo) (c : List LInstr)
    (hvi : ArgB vi.2.1) (hc : AllB vb c) : AllB vb (add_start_range vi c) := by
  refine allB_cons ?_ hc
  simp only [linB, builtinOK, builtinCompatible, List.map, map_builtin_res, resultRegisters,
    nodup, builtinConstraints, satisfiesConstraints, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and]
  exact hvi

theorem foldr_endB : ∀ (ks : List (ident × debuginfo)) (c : List LInstr),
    AllB vb c → AllB vb (ks.foldr add_end_range c)
  | [], _, hc => hc
  | k :: ks, c, hc => add_end_rangeB k _ (foldr_endB ks c hc)

theorem foldr_startB : ∀ (ks : List (ident × debuginfo)) (c : List LInstr),
    AvailB ks → AllB vb c → AllB vb (ks.foldr add_start_range c)
  | [], _, _, hc => hc
  | k :: ks, c, hks, hc =>
      add_start_rangeB k _ (hks k (List.Mem.head _))
        (foldr_startB ks c (fun e he => hks e (List.Mem.tail _ he)) hc)

theorem add_delta_rangesB (before after : Option avail) (c : List LInstr)
    (hb : OptB before) (ha : OptB after) (hc : AllB vb c) :
    AllB vb (add_delta_ranges before after c) := by
  unfold add_delta_ranges delta_state
  apply foldr_endB
  apply foldr_startB _ _ _ hc
  cases before <;> cases after
  · exact availB_nil
  · exact ha _ rfl
  · exact availB_nil
  · exact availB_sub (diff_mem _ _) (ha _ rfl)

theorem transf_codeB (lm : labelmap) (hlm : LmB lm) :
    ∀ (n : Nat) (before : Option avail) (c : List LInstr), c.length ≤ n →
      AllB vb c → OptB before → AllB vb (transf_code cfg lm before c)
  | _, _, [], _, _, _ => allB_nil vb
  | 0, _, _ :: _, hl, _, _ => absurd hl (by simp)
  | n + 1, before, i :: rest, hl, hc, hb => by
      have hrest : AllB vb rest := fun j hj => hc j (List.Mem.tail _ hj)
      by_cases hsp : ∃ l1 l2 r, i = .Lgoto l1 ∧ rest = .Llabel l2 :: r
      · obtain ⟨l1, l2, r, rfl, rfl⟩ := hsp
        have hr : AllB vb r := fun j hj => hrest j (List.Mem.tail _ hj)
        have hafter : OptB (get_label l2 lm) := fun a ha => hlm l2 a ha
        have heq : transf_code cfg lm before (.Lgoto l1 :: .Llabel l2 :: r) =
            .Lgoto l1 :: .Llabel l2 ::
              add_delta_ranges before (get_label l2 lm) (transf_code cfg lm (get_label l2 lm) r) := rfl
        rw [heq]
        exact allB_cons rfl (allB_cons rfl (add_delta_rangesB _ _ _ hb hafter
          (transf_codeB lm hlm n _ r (by simp at hl; omega) hr hafter)))
      · rw [transf_code_general lm before i rest (fun l1 l2 r h => hsp ⟨l1, l2, r, h⟩)]
        have hafter := skip_debug_setvarB (cfg := cfg) lm hlm _ rest hrest
          (transferB (cfg := cfg) lm before i (hc i (List.Mem.head _)) hlm hb).2
        exact allB_cons (hc i (List.Mem.head _))
          (add_delta_rangesB _ _ _ hb hafter
            (transf_codeB lm hlm n _ rest (by simp at hl; omega) hrest hafter))

end

theorem debugvarB (cfg : Cfg) (vb) (lf lf' : CompCert4Lean.Backend.Linear.function)
    (hc : AllB vb lf.fn_code)
    (h : CompCert4Lean.Backend.Debugvar.transf_function true cfg lf = .OK lf') :
    lf'.fn_sig = lf.fn_sig ∧ AllB vb lf'.fn_code := by
  unfold CompCert4Lean.Backend.Debugvar.transf_function at h
  split at h
  · cases h
  · rename_i lm hlm
    cases h
    exact ⟨rfl, transf_codeB lm (ana_functionB lf hc lm hlm) _ _ _ (Nat.le_refl _) hc topB⟩

/-! ## Whole function and program -/

theorem linearBuiltinsOK_of_allB (lf : CompCert4Lean.Backend.Linear.function)
    (h : AllB lf.fn_sig.sig_cc.cc_vararg.isSome lf.fn_code) : LinearBuiltinsOK lf :=
  fun ef args res hm => h _ hm

/-- The Linear function Stacking receives passes the check on its builtins. -/
theorem reaches_linearBuiltinsOK (cfg : Cfg) (service) (f : CompCert4Lean.Backend.LTL.function)
    (hf : LTLBuiltinsOK f = true) (lf' : CompCert4Lean.Backend.Linear.function)
    (hr : ReachesStacking cfg service f lf') : LinearBuiltinsOK lf' := by
  obtain ⟨lf, hlf, hd⟩ := hr
  have hb := tunnel_blocksB _ f (blocksB_of_ok f hf)
  unfold linearOf at hlf
  split at hlf
  · rename_i lf0 hlin
    cases hlf
    obtain ⟨hsig, hall⟩ := linearize_okB _ service _ lf0 hb hlin
    have hall := cleanup_okB _ lf0 hall
    have hsig : (CompCert4Lean.Backend.CleanupLabels.transf_function lf0).fn_sig = f.fn_sig := hsig
    unfold debugStage at hd
    split at hd
    · obtain ⟨hsig', hall'⟩ := debugvarB cfg _ _ lf' hall hd
      apply linearBuiltinsOK_of_allB
      rw [hsig', hsig]
      exact hall'
    · cases hd
      apply linearBuiltinsOK_of_allB
      rw [hsig]
      exact hall
  · cases hlf

theorem internal_of_transform {F G V : Type} (t : F → G) (p : program (fundef F) V) (id g)
    (h : (id, globdef.Gfun (fundef.Internal g)) ∈
      (transform_program (CompCert4Lean.Common.AST.transf_fundef t) p).prog_defs) :
    ∃ f, (id, globdef.Gfun (fundef.Internal f)) ∈ p.prog_defs ∧ g = t f := by
  simp only [transform_program, List.mem_map] at h
  obtain ⟨⟨id', d⟩, hd, he⟩ := h
  cases d with
  | Gfun fd =>
      cases fd with
      | Internal f =>
          simp only [transform_program_globdef, CompCert4Lean.Common.AST.transf_fundef,
            Prod.mk.injEq, globdef.Gfun.injEq, fundef.Internal.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨f, hd, rfl⟩
      | External ef =>
          simp [transform_program_globdef, CompCert4Lean.Common.AST.transf_fundef] at he
  | Gvar v => simp [transform_program_globdef] at he

/-- **`BridgeAccepts` from LTL.** If every builtin of every internal function
of the allocator's LTL program passes the bridge's check on its offset-free
shapes, the bridge accepts whatever Asm program the downstream passes produce. -/
theorem bridgeAccepts_of_builtinsOK (cfg : Cfg) (service) (p : CompCert4Lean.Backend.LTL.program)
    (hp : ∀ f, InternalIn p f → LTLBuiltinsOK f = true) : BridgeAccepts cfg service p := by
  intro asm hasm
  unfold downstreamProgram at hasm
  split at hasm
  · cases hasm
  rename_i p2 hp2
  dsimp only at hasm
  split at hasm
  · cases hasm
  rename_i p4 hp4
  split at hasm
  · cases hasm
  rename_i p5 hp5
  -- every Linear function reaching Stacking comes from an internal LTL function
  have h4 : ∀ id g, (id, globdef.Gfun (fundef.Internal g)) ∈ p4.prog_defs →
      ∃ f, InternalIn p f ∧ ReachesStacking cfg service f g := by
    intro id g hg
    have h3 : ∀ id g, (id, globdef.Gfun (fundef.Internal g)) ∈
        (CompCert4Lean.Backend.CleanupLabels.transf_program p2).prog_defs →
        ∃ f, InternalIn p f ∧ linearOf service f = .OK g := by
      intro id g hg
      obtain ⟨g2, hg2, rfl⟩ := internal_of_transform _ p2 id g hg
      obtain ⟨g1, hg1, hlin⟩ :=
        CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ _ _ hp2
          id g2 hg2
      obtain ⟨f, hf, rfl⟩ := internal_of_transform _ p id g1 hg1
      exact ⟨f, ⟨id, hf⟩, by unfold linearOf; rw [hlin]⟩
    cases hdb : CompCert4Lean.Driver.Compopts.debug cfg
    · rw [hdb] at hp4
      simp only [Bool.false_eq_true, ite_false] at hp4
      cases hp4
      obtain ⟨f, hf, hl⟩ := h3 id g hg
      exact ⟨f, hf, g, hl, by simp [debugStage, hdb]⟩
    · rw [hdb] at hp4
      simp only [ite_true] at hp4
      obtain ⟨g3, hg3, hdv⟩ :=
        CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ _ _ hp4
          id g hg
      obtain ⟨f, hf, hl⟩ := h3 id g3 hg3
      exact ⟨f, hf, g3, hl, by simp [debugStage, hdb, hdv]⟩
  unfold asmProgramCompatible
  apply List.all_eq_true.mpr
  rintro ⟨id, d⟩ hd
  split
  · rename_i id' tf heq
    cases heq
    obtain ⟨mf, hmf, htf⟩ :=
      CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ _ _ hasm
        id tf hd
    obtain ⟨g, hg, hs⟩ :=
      CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ _ _ hp5
        id mf hmf
    obtain ⟨f, hf, hr⟩ := h4 id g hg
    exact asmFunctionCompatible_of_linear cfg g mf tf hs htf
      (reaches_linearBuiltinsOK cfg service f (hp f hf) g hr)
  · rfl

end CompCert4Lean.Allocator.Complete.BridgeLTL
