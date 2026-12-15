import CompCert4Lean.Allocator.Complete.AsmgenPipeline
import CompCert4Lean.Backend.DebugvarTermination

/-!
# Debugvar keeps code ready

Debugvar (run only with `-g`) keeps every instruction and inserts debug
builtins. An end-of-range builtin has no arguments. A start-of-range builtin
takes one location recorded from an existing debug builtin of the function.
`Lineartyping.wt_instr` has already accepted that builtin, so the location is
valid. This file proves that invariant through the analysis and the code
transformation.

The analysis always converges (`Debugvar.ana_function_isSome`, by
well-founded iteration), so Debugvar keeps every ready function ready:
`debugvar_always_preserves`.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Backend.Debugvar
open CompCert4Lean.Backend.Locations

section
variable (cfg : Cfg) (sig : signature)

/-- Every location of the argument is valid for Stacking. -/
def ArgOK (a : builtin_arg loc) : Prop :=
  ∀ l, List.Mem l (params_of_builtin_arg a) →
    CompCert4Lean.Backend.Lineartyping.loc_valid cfg (sigShell sig) l = true

def AvailOK (s : avail) : Prop :=
  ∀ e, List.Mem e (s : List (ident × debuginfo)) → ArgOK cfg sig e.2.1

def OptOK (s : Option avail) : Prop :=
  ∀ a, s = some a → AvailOK cfg sig a

def LmOK (lm : labelmap) : Prop :=
  ∀ lbl s, CompCert4Lean.Lib.Maps.PTree.get lbl lm.1 = some s → AvailOK cfg sig s

end

theorem availOK_nil (cfg : Cfg) (sig : signature) : AvailOK cfg sig ([] : List (ident × debuginfo)) :=
  fun _ h => nomatch h

theorem availOK_sub {cfg : Cfg} {sig : signature} {s t : avail}
    (hsub : ∀ e, List.Mem e (s : List (ident × debuginfo)) → List.Mem e (t : List (ident × debuginfo)))
    (ht : AvailOK cfg sig t) : AvailOK cfg sig s :=
  fun e he => ht e (hsub e he)

/-! ## Availability operations only keep or add recorded entries -/

theorem set_state_mem (v : ident) (i : debuginfo) :
    ∀ (s : avail) e, List.Mem e (set_state v i s : List (ident × debuginfo)) →
      e = (v, i) ∨ List.Mem e (s : List (ident × debuginfo))
  | [], e, h => by
      simp only [set_state] at h
      cases h with
      | head => exact .inl rfl
      | tail _ h => nomatch h
  | (v', i') :: rest, e, h => by
      simp only [set_state] at h
      split at h
      · cases h with
        | head => exact .inl rfl
        | tail _ h => exact .inr (List.Mem.tail _ h)
      · cases h with
        | head => exact .inl rfl
        | tail _ h => exact .inr h
      · cases h with
        | head => exact .inr (List.Mem.head _)
        | tail _ h =>
            rcases set_state_mem v i rest e h with h | h
            · exact .inl h
            · exact .inr (List.Mem.tail _ h)

theorem remove_state_mem (v : ident) :
    ∀ (s : avail) e, List.Mem e (remove_state v s : List (ident × debuginfo)) →
      List.Mem e (s : List (ident × debuginfo))
  | [], e, h => by simp only [remove_state] at h; exact h
  | (v', i') :: rest, e, h => by
      simp only [remove_state] at h
      split at h
      · exact List.Mem.tail _ h
      · exact h
      · cases h with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (remove_state_mem v rest e h)

theorem join_mem : ∀ (s1 s2 : avail) e, List.Mem e (join s1 s2 : List (ident × debuginfo)) →
    List.Mem e (s1 : List (ident × debuginfo))
  | [], _, e, h => by rw [CompCert4Lean.Backend.Debugvar.join.eq_1] at h; exact h
  | _ :: _, [], e, h => by rw [CompCert4Lean.Backend.Debugvar.join.eq_2] at h; nomatch h
  | (v1, i1) :: rest1, (v2, i2) :: rest2, e, h => by
      rw [CompCert4Lean.Backend.Debugvar.join.eq_3] at h
      split at h
      · split at h
        · cases h with
          | head => exact List.Mem.head _
          | tail _ h => exact List.Mem.tail _ (join_mem rest1 rest2 e h)
        · exact List.Mem.tail _ (join_mem rest1 rest2 e h)
      · exact List.Mem.tail _ (join_mem rest1 _ e h)
      · exact join_mem _ rest2 e h
termination_by s1 s2 => s1.length + s2.length

theorem diff_mem : ∀ (s1 s2 : avail) e, List.Mem e (diff s1 s2 : List (ident × debuginfo)) →
    List.Mem e (s1 : List (ident × debuginfo))
  | [], _, e, h => by rw [CompCert4Lean.Backend.Debugvar.diff.eq_1] at h; exact h
  | _ :: _, [], e, h => by rw [CompCert4Lean.Backend.Debugvar.diff.eq_2] at h; exact h
  | (v1, i1) :: rest1, (v2, i2) :: rest2, e, h => by
      rw [CompCert4Lean.Backend.Debugvar.diff.eq_3] at h
      split at h
      · split at h
        · exact List.Mem.tail _ (diff_mem rest1 rest2 e h)
        · cases h with
          | head => exact List.Mem.head _
          | tail _ h => exact List.Mem.tail _ (diff_mem rest1 rest2 e h)
      · cases h with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (diff_mem rest1 _ e h)
      · exact diff_mem _ rest2 e h
termination_by s1 s2 => s1.length + s2.length

theorem kill_mem (l : loc) (s : avail) e
    (h : List.Mem e (kill l s : List (ident × debuginfo))) : List.Mem e (s : List (ident × debuginfo)) :=
  (List.mem_filter.mp h).1

theorem kill_res_mem : ∀ (r : builtin_res CompCert4Lean.X86.Machregs.mreg) (s : avail) e,
    List.Mem e (kill_res r s : List (ident × debuginfo)) → List.Mem e (s : List (ident × debuginfo))
  | .BR r, s, e, h => kill_mem _ s e h
  | .BR_none, _, _, h => h
  | .BR_splitlong hi lo, s, e, h =>
      kill_res_mem lo s e (kill_res_mem hi _ e h)

theorem kill_at_call_mem (cfg : Cfg) (s : avail) e
    (h : List.Mem e (kill_at_call cfg s : List (ident × debuginfo))) :
    List.Mem e (s : List (ident × debuginfo)) :=
  (List.mem_filter.mp h).1

/-! ## Recorded debug information comes from builtin arguments -/

theorem params_of_builtin_args_cons {A : Type} (a : builtin_arg A) (al : List (builtin_arg A)) :
    params_of_builtin_args (a :: al) = params_of_builtin_arg a ++ params_of_builtin_args al := rfl

theorem normalize_debug_1_params (a : builtin_arg loc) (i : debuginfo)
    (h : normalize_debug_1 a = some i) :
    ∀ l, List.Mem l (params_of_builtin_arg i.1) → List.Mem l (params_of_builtin_arg a) := by
  unfold normalize_debug_1 at h
  split at h <;> (try cases h) <;> intro l hl <;> exact hl

theorem normalize_debug_params :
    ∀ (args : List (builtin_arg loc)) (i : debuginfo), normalize_debug args = some i →
      ∀ l, List.Mem l (params_of_builtin_arg i.1) → List.Mem l (params_of_builtin_args args)
  | [], _, h => by simp [normalize_debug] at h
  | a :: rest, i, h => by
      intro l hl
      rw [params_of_builtin_args_cons]
      have hconst : (match normalize_debug rest with
          | some i => some i
          | none => normalize_debug_1 a) = some i →
          List.Mem l (params_of_builtin_arg a ++ params_of_builtin_args rest) := by
        intro hr
        split at hr
        · cases hr
          exact List.mem_append_right _ (normalize_debug_params rest _ (by assumption) l hl)
        · exact List.mem_append_left _ (normalize_debug_1_params a i hr l hl)
      cases a <;> simp only [normalize_debug] at h <;>
        first
        | exact hconst h
        | exact List.mem_append_left _ (normalize_debug_1_params _ i h l hl)

/-! ## The analysis keeps every recorded location valid -/

section
variable {cfg : Cfg} {sig : signature}

theorem set_debug_info_ok (v : ident) (args : List (builtin_arg loc)) (s : avail)
    (hargs : ∀ l, List.Mem l (params_of_builtin_args args) →
      CompCert4Lean.Backend.Lineartyping.loc_valid cfg (sigShell sig) l = true)
    (hs : AvailOK cfg sig s) : AvailOK cfg sig (set_debug_info v args s) := by
  unfold set_debug_info
  split
  · rename_i i hi
    intro e he
    rcases set_state_mem v i s e he with rfl | he
    · exact fun l hl => hargs l (normalize_debug_params args i hi l hl)
    · exact hs e he
  · exact availOK_sub (remove_state_mem v s) hs

theorem update_label_ok (lbl) (s : avail) (lm : labelmap) (hs : AvailOK cfg sig s)
    (hlm : LmOK cfg sig lm) :
    LmOK cfg sig (update_label lbl s lm).1 ∧ AvailOK cfg sig (update_label lbl s lm).2 := by
  unfold update_label
  split
  · refine ⟨fun l t ht => ?_, hs⟩
    rw [show CompCert4Lean.Lib.Maps.PTree.get l (CompCert4Lean.Lib.Maps.PTree.set lbl s lm.1) = _ from
      CompCert4Lean.Lib.Maps.PTree.gsspec_proof l lbl s lm.1] at ht
    split at ht
    · cases ht; exact hs
    · exact hlm l t ht
  · rename_i s2 hs2
    have hs2ok : AvailOK cfg sig s2 := hlm lbl s2 hs2
    dsimp only
    split
    · exact ⟨hlm, hs2ok⟩
    · have hj : AvailOK cfg sig (join s s2) := availOK_sub (join_mem s s2) hs
      refine ⟨fun l t ht => ?_, hj⟩
      rw [show CompCert4Lean.Lib.Maps.PTree.get l
          (CompCert4Lean.Lib.Maps.PTree.set lbl (join s s2) lm.1) = _ from
        CompCert4Lean.Lib.Maps.PTree.gsspec_proof l lbl (join s s2) lm.1] at ht
      split at ht
      · cases ht; exact hj
      · exact hlm l t ht

theorem update_labels_ok : ∀ (lbls : List CompCert4Lean.Backend.Linear.label) (s : avail)
    (lm : labelmap), AvailOK cfg sig s → LmOK cfg sig lm → LmOK cfg sig (update_labels lbls s lm)
  | [], _, _, _, hlm => hlm
  | l :: rest, s, lm, hs, hlm =>
      update_labels_ok rest s _ hs (update_label_ok l s lm hs hlm).1

theorem transfer_ok (lm : labelmap) (before : Option avail) (i : LinearInstr)
    (hi : linOK cfg sig i = true) (hlm : LmOK cfg sig lm) (hb : OptOK cfg sig before) :
    LmOK cfg sig (transfer cfg lm before i).1 ∧ OptOK cfg sig (transfer cfg lm before i).2 := by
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
          exact ⟨hlm, fun a ha => by cases ha; exact availOK_sub (kill_mem _ s) hs⟩
      | Lsetstack _ sl ofs ty =>
          exact ⟨hlm, fun a ha => by cases ha; exact availOK_sub (kill_mem _ s) hs⟩
      | Lop _ _ dst =>
          exact ⟨hlm, fun a ha => by cases ha; exact availOK_sub (kill_mem _ s) hs⟩
      | Lload _ _ _ dst =>
          exact ⟨hlm, fun a ha => by cases ha; exact availOK_sub (kill_mem _ s) hs⟩
      | Lstore => exact ⟨hlm, hb⟩
      | Lcall =>
          exact ⟨hlm, fun a ha => by cases ha; exact availOK_sub (kill_at_call_mem cfg s) hs⟩
      | Ltailcall => exact ⟨hlm, fun a ha => by cases ha⟩
      | Lbuiltin ef args res =>
          have hargs : ∀ l, List.Mem l (params_of_builtin_args args) →
              CompCert4Lean.Backend.Lineartyping.loc_valid cfg (sigShell sig) l = true := by
            simp only [linOK, Bool.and_eq_true, CompCert4Lean.Backend.Lineartyping.wt_instr] at hi
            exact (CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.forallb_forall _ _).mp hi.2.2
          refine ⟨hlm, fun a ha => ?_⟩
          simp only [transfer] at ha
          cases ha
          apply availOK_sub (kill_res_mem res _)
          split
          · exact set_debug_info_ok _ args s hargs hs
          · exact hs
      | Llabel lbl =>
          have := update_label_ok lbl s lm hs hlm
          exact ⟨this.1, fun a ha => by cases ha; exact this.2⟩
      | Lgoto lbl =>
          exact ⟨(update_label_ok lbl s lm hs hlm).1, fun a ha => by cases ha⟩
      | Lcond _ _ lbl =>
          exact ⟨(update_label_ok lbl s lm hs hlm).1, hb⟩
      | Ljumptable _ lbls =>
          exact ⟨update_labels_ok lbls s lm hs hlm, fun a ha => by cases ha⟩
      | Lreturn => exact ⟨hlm, fun a ha => by cases ha⟩

theorem ana_code_ok : ∀ (lm : labelmap) (before : Option avail) (c : List LinearInstr),
    AllLin cfg sig c → LmOK cfg sig lm → OptOK cfg sig before → LmOK cfg sig (ana_code cfg lm before c)
  | _, _, [], _, hlm, _ => hlm
  | lm, before, i :: rest, hc, hlm, hb => by
      simp only [ana_code]
      have ht := transfer_ok lm before i (hc i (List.Mem.head _)) hlm hb
      exact ana_code_ok _ _ rest (fun j hj => hc j (List.Mem.tail _ hj)) ht.1 ht.2

theorem top_ok : OptOK cfg sig (some top) := by
  intro a ha
  cases ha
  exact availOK_nil cfg sig

theorem ana_function_ok (lf : LinearFunction) (hc : AllLin cfg sig lf.fn_code) (lm : labelmap)
    (h : ana_function true cfg lf = some lm) : LmOK cfg sig lm := by
  unfold ana_function ana_functionWF at h
  cases h
  have key : ∀ a, LmOK cfg sig a → LmOK cfg sig (Termination.iterate cfg lf.fn_code a) := by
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
          · cases ha'; exact ana_code_ok _ _ _ hc ha top_ok
          · cases ha'
  apply key
  intro l s hs
  rw [CompCert4Lean.Lib.Maps.PTree.gempty] at hs
  cases hs

theorem skip_debug_setvar_ok (lm : labelmap) (hlm : LmOK cfg sig lm) :
    ∀ (before : Option avail) (c : List LinearInstr), AllLin cfg sig c → OptOK cfg sig before →
      OptOK cfg sig (skip_debug_setvar cfg lm before c)
  | _, [], _, hb => hb
  | before, i :: rest, hc, hb => by
      simp only [skip_debug_setvar]
      split
      · exact skip_debug_setvar_ok lm hlm _ rest (fun j hj => hc j (List.Mem.tail _ hj))
          (transfer_ok lm before i (hc i (List.Mem.head _)) hlm hb).2
      · exact hb

/-! ## Inserted builtins are ready -/

theorem add_end_range_ok (vi : ident × debuginfo) (c : List LinearInstr) (hc : AllLin cfg sig c) :
    AllLin cfg sig (add_end_range vi c) :=
  allLin_cons rfl hc

theorem add_start_range_ok (vi : ident × debuginfo) (c : List LinearInstr)
    (hvi : ArgOK cfg sig vi.2.1) (hc : AllLin cfg sig c) :
    AllLin cfg sig (add_start_range vi c) := by
  refine allLin_cons ?_ hc
  simp only [linOK, linearInstrReady, CompCert4Lean.Backend.Lineartyping.wt_instr,
    CompCert4Lean.Backend.Lineartyping.wt_builtin_res, Bool.true_and]
  apply (CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.forallb_forall _ _).mpr
  intro l hl
  apply hvi l
  simpa [params_of_builtin_args] using hl

theorem foldr_end_ok : ∀ (ks : List (ident × debuginfo)) (c : List LinearInstr),
    AllLin cfg sig c → AllLin cfg sig (ks.foldr add_end_range c)
  | [], _, hc => hc
  | k :: ks, c, hc => add_end_range_ok k _ (foldr_end_ok ks c hc)

theorem foldr_start_ok : ∀ (ks : List (ident × debuginfo)) (c : List LinearInstr),
    AvailOK cfg sig ks → AllLin cfg sig c → AllLin cfg sig (ks.foldr add_start_range c)
  | [], _, _, hc => hc
  | k :: ks, c, hks, hc =>
      add_start_range_ok k _ (hks k (List.Mem.head _))
        (foldr_start_ok ks c (fun e he => hks e (List.Mem.tail _ he)) hc)

theorem add_delta_ranges_ok (before after : Option avail) (c : List LinearInstr)
    (hb : OptOK cfg sig before) (ha : OptOK cfg sig after) (hc : AllLin cfg sig c) :
    AllLin cfg sig (add_delta_ranges before after c) := by
  unfold add_delta_ranges delta_state
  apply foldr_end_ok
  apply foldr_start_ok _ _ _ hc
  cases before <;> cases after
  · exact availOK_nil cfg sig
  · exact ha _ rfl
  · exact availOK_nil cfg sig
  · exact availOK_sub (diff_mem _ _) (ha _ rfl)

theorem transf_code_general (lm : labelmap) (before : Option avail) (i : LinearInstr)
    (rest : List LinearInstr)
    (hne : ∀ l1 l2 r, ¬ (i = .Lgoto l1 ∧ rest = .Llabel l2 :: r)) :
    transf_code cfg lm before (i :: rest) =
      i :: add_delta_ranges before (skip_debug_setvar cfg lm (transfer cfg lm before i).2 rest)
        (transf_code cfg lm (skip_debug_setvar cfg lm (transfer cfg lm before i).2 rest) rest) := by
  cases i with
  | Lgoto l1 =>
      cases rest with
      | nil => rfl
      | cons j r =>
          cases j with
          | Llabel l2 => exact absurd ⟨rfl, rfl⟩ (hne l1 l2 r)
          | _ => rfl
  | _ => rfl

theorem transf_code_ok (lm : labelmap) (hlm : LmOK cfg sig lm) :
    ∀ (n : Nat) (before : Option avail) (c : List LinearInstr), c.length ≤ n →
      AllLin cfg sig c → OptOK cfg sig before → AllLin cfg sig (transf_code cfg lm before c)
  | _, _, [], _, _, _ => allLin_nil cfg sig
  | 0, _, _ :: _, hl, _, _ => absurd hl (by simp)
  | n + 1, before, i :: rest, hl, hc, hb => by
      have hrest : AllLin cfg sig rest := fun j hj => hc j (List.Mem.tail _ hj)
      by_cases hsp : ∃ l1 l2 r, i = .Lgoto l1 ∧ rest = .Llabel l2 :: r
      · obtain ⟨l1, l2, r, rfl, rfl⟩ := hsp
        have hr : AllLin cfg sig r := fun j hj => hrest j (List.Mem.tail _ hj)
        have hafter : OptOK cfg sig (get_label l2 lm) := fun a ha => hlm l2 a ha
        have heq : transf_code cfg lm before (.Lgoto l1 :: .Llabel l2 :: r) =
            .Lgoto l1 :: .Llabel l2 ::
              add_delta_ranges before (get_label l2 lm) (transf_code cfg lm (get_label l2 lm) r) := rfl
        rw [heq]
        exact allLin_cons rfl (allLin_cons rfl (add_delta_ranges_ok _ _ _ hb hafter
          (transf_code_ok lm hlm n _ r (by simp at hl; omega) hr hafter)))
      · rw [transf_code_general lm before i rest (fun l1 l2 r h => hsp ⟨l1, l2, r, h⟩)]
        have hafter := skip_debug_setvar_ok lm hlm _ rest hrest
          (transfer_ok lm before i (hc i (List.Mem.head _)) hlm hb).2
        exact allLin_cons (hc i (List.Mem.head _))
          (add_delta_ranges_ok _ _ _ hb hafter
            (transf_code_ok lm hlm n _ rest (by simp at hl; omega) hrest hafter))

end

/-- Debugvar's analysis converges within its fuel. -/
def DebugvarConverges (cfg : Cfg) (lf : LinearFunction) : Prop :=
  (ana_function true cfg lf).isSome = true

/-- Convergence is all Debugvar needs: it then keeps ready code ready. -/
theorem debugvar_preserves (cfg : Cfg) (lf : LinearFunction) (h : DebugvarConverges cfg lf) :
    DebugvarPreserves cfg lf := by
  intro hc
  unfold DebugvarConverges at h
  cases hlm : ana_function true cfg lf with
  | none => rw [hlm] at h; cases h
  | some lm =>
      let lf' : LinearFunction := { fn_sig := lf.fn_sig, fn_stacksize := lf.fn_stacksize, fn_code := transf_code cfg lm (some top) lf.fn_code }
      refine ⟨lf',
        by unfold transf_function; rw [hlm], rfl, ?_⟩
      exact transf_code_ok lm (ana_function_ok lf hc lm hlm) _ _ _ (Nat.le_refl _) hc top_ok

end CompCert4Lean.Allocator.Complete.AsmgenReady

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

/-- `asmgen_accepts`'s Debugvar hypothesis follows from convergence alone. -/
theorem debug_hyp_of_converges (cfg : Cfg) (service) (f : LTLFunction)
    (h : ∀ lf, linearOf service f = .OK lf →
      CompCert4Lean.Driver.Compopts.debug cfg = true → DebugvarConverges cfg lf) :
    ∀ lf, linearOf service f = .OK lf →
      CompCert4Lean.Driver.Compopts.debug cfg = true → DebugvarPreserves cfg lf :=
  fun lf hlf hd => debugvar_preserves cfg lf (h lf hlf hd)

end CompCert4Lean.Allocator.Complete.AsmgenReady

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

/-- Debugvar keeps every ready function ready. -/
theorem debugvar_always_preserves (cfg : Cfg) (lf : LinearFunction) : DebugvarPreserves cfg lf :=
  debugvar_preserves cfg lf (CompCert4Lean.Backend.Debugvar.ana_function_isSome cfg lf)

/-- `asmgen_accepts` without its Debugvar hypothesis. -/
theorem asmgen_accepts_any_debug (cfg : Cfg) (service) (f : LTLFunction)
    (hready : AsmgenReady cfg f = true)
    (henum : Succeeds (CompCert4Lean.Backend.Linearize.enumerate true service
      (CompCert4Lean.Backend.Tunneling.tunnel_function f)))
    (hframe : ∀ lf', ReachesStacking cfg service f lf' → FrameFits cfg lf')
    (hsize : ∀ lf' mf, ReachesStacking cfg service f lf' →
      CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf → CodeFits mf) :
    ∃ lf', ReachesStacking cfg service f lf' ∧
      ∃ mf, CompCert4Lean.Backend.Stacking.transf_function cfg lf' = .OK mf ∧
        Succeeds (CompCert4Lean.X86.Asmgen.transf_function mf) :=
  asmgen_accepts cfg service f hready henum (fun lf _ _ => debugvar_always_preserves cfg lf)
    hframe hsize

end CompCert4Lean.Allocator.Complete.AsmgenReady
