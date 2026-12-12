import CompCert4Lean.Backend.RTLtyping
import CompCert4Lean.Backend.Tailcall
import CompCert4Lean.Backend.Renumberproof
import CompCert4Lean.Backend.Unusedglob

/-!
# Preservation of RTL well-typedness by RTL passes

Upstream CompCert re-infers RTL types at register allocation and never proves
that the RTL optimizations preserve `wt_function`. This file proves it pass by
pass, for the allocator completeness theorem.
-/

namespace CompCert4Lean.Backend.RTLtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-- `wt_instr` only depends on the function through valid successors and the
signature. -/
theorem wt_instr_mono {cfg : Cfg} {f f' : function} {env : regenv} {i : instruction}
    (hsucc : ∀ s, valid_successor f s → valid_successor f' s)
    (hsig : f'.fn_sig = f.fn_sig) (h : wt_instr cfg f env i) : wt_instr cfg f' env i := by
  cases h with
  | wt_Inop s h1 => exact wt_Inop s (hsucc _ h1)
  | wt_Iopmove r1 r s h0 h1 => exact wt_Iopmove r1 r s h0 (hsucc _ h1)
  | wt_Iop op args res s h0 h1 h2 h3 => exact wt_Iop op args res s h0 h1 h2 (hsucc _ h3)
  | wt_Iload chunk addr args dst s h1 h2 h3 =>
      exact wt_Iload chunk addr args dst s h1 h2 (hsucc _ h3)
  | wt_Istore chunk addr args src s h1 h2 h3 =>
      exact wt_Istore chunk addr args src s h1 h2 (hsucc _ h3)
  | wt_Icall sg ros args res s h1 h2 h3 h4 => exact wt_Icall sg ros args res s h1 h2 h3 (hsucc _ h4)
  | wt_Itailcall sg ros args h1 h2 h3 h4 =>
      exact wt_Itailcall sg ros args h1 h2 (by rw [hsig]; exact h3) h4
  | wt_Ibuiltin ef args res s h1 h2 h3 => exact wt_Ibuiltin ef args res s h1 h2 (hsucc _ h3)
  | wt_Icond cond args s1 s2 h1 h2 h3 => exact wt_Icond cond args s1 s2 h1 (hsucc _ h2) (hsucc _ h3)
  | wt_Ijumptable arg tbl h1 h2 h3 => exact wt_Ijumptable arg tbl h1 (fun s hs => hsucc _ (h2 s hs)) h3
  | wt_Ireturn_none h1 => exact wt_Ireturn_none (by rw [hsig]; exact h1)
  | wt_Ireturn_some arg ty h1 h2 h3 =>
      exact wt_Ireturn_some arg ty (by rw [hsig]; exact h1) (by rw [hsig]; exact h2) h3

theorem get_transf (tr : node → instruction → instruction) (f : function) (pc : node) :
    PTree.get pc (RTL.transf_function tr f).fn_code =
      Option.map (tr pc) (PTree.get pc f.fn_code) :=
  @PTree.gmap instruction instruction tr (show positive from pc) f.fn_code

theorem valid_successor_transf (tr : node → instruction → instruction) (f : function) (s : node) :
    valid_successor (RTL.transf_function tr f) s ↔ valid_successor f s := by
  unfold valid_successor
  rw [get_transf]
  constructor
  · rintro ⟨i, hi⟩
    cases h : PTree.get s f.fn_code with
    | none => simp [h] at hi
    | some j => exact ⟨j, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨tr s i, by simp [hi]⟩

/-- Generic preservation for passes that rewrite instructions in place. -/
theorem wt_transf_function {cfg : Cfg} {f : function} {env : regenv}
    (tr : node → instruction → instruction) (hwt : wt_function cfg f env)
    (htr : ∀ pc i, PTree.get pc f.fn_code = some i →
      wt_instr cfg (RTL.transf_function tr f) env (tr pc i)) :
    wt_function cfg (RTL.transf_function tr f) env := by
  refine ⟨hwt.wt_params, hwt.wt_norepet, ?_, ?_⟩
  · intro pc i hi
    have hi : Option.map (tr pc) (PTree.get pc f.fn_code) = some i :=
      (get_transf tr f pc).symm.trans hi
    cases h : PTree.get pc f.fn_code with
    | none => simp [h] at hi
    | some j =>
        simp [h] at hi
        subst hi
        exact htr pc j h
  · exact (valid_successor_transf tr f _).mpr hwt.wt_entrypoint

/-! ## Tailcall -/

theorem tailcall_transf_function_wt (cfg : Cfg) (f : function) (env : regenv)
    (hwt : wt_function cfg f env) :
    wt_function cfg (Tailcall.transf_function cfg f) env := by
  unfold Tailcall.transf_function
  split
  · apply wt_transf_function _ hwt
    intro pc i hi
    have hi' := hwt.wt_instrs pc i hi
    have hmono := wt_instr_mono (f' := RTL.transf_function (Tailcall.transf_instr cfg f) f)
      (fun s hs => (valid_successor_transf _ f s).mpr hs) rfl hi'
    cases i with
    | Icall sig ros args res s =>
        simp only [Tailcall.transf_instr]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hi' with
          | wt_Icall _ _ _ _ _ h1 h2 _ _ =>
              exact wt_Itailcall sig ros args h1 h2 hcond.1.2
                (Conventions.tailcall_is_possible_correct cfg sig hcond.1.1.2)
        · exact hmono
    | _ => exact hmono
  · exact hwt

/-! ## Renumber -/

section Renumber

open CompCert4Lean.Backend.Renumber

/-- Every instruction of the renumbered code comes from a numbered node. -/
theorem renum_cfg_origin (pnum : PTree.t positive) (c : code) (pc' : positive)
    (i' : instruction) (h : PTree.get pc' (renum_cfg pnum c) = some i') :
    ∃ pc i, PTree.get pc c = some i ∧ PTree.get pc pnum = some pc' ∧
      i' = renum_instr pnum i := by
  revert h
  unfold renum_cfg
  apply PTree_Properties.fold_rec_proof
    (P := fun (c0 : PTree.t instruction) (c' : code) =>
      PTree.get pc' c' = some i' → ∃ pc i, PTree.get pc c = some i ∧
        PTree.get pc pnum = some pc' ∧ i' = renum_instr pnum i)
  · intro _ _ _ _ h
    exact h
  · intro h
    have : PTree.get pc' (PTree.empty instruction) = none := by cases pc' <;> rfl
    rw [this] at h
    cases h
  · intro _ a k v _ hfinal ih h
    unfold renum_node at h
    cases hk : PTree.get k pnum with
    | none =>
        rw [hk] at h
        exact ih h
    | some k' =>
        rw [hk] at h
        change PTree.get pc' (PTree.set k' (renum_instr pnum v)
          (show PTree.tree instruction from a)) = some i' at h
        rw [PTree.getSet_equation] at h
        by_cases he : pc' = k'
        · subst he
          simp at h
          exact ⟨k, v, hfinal, hk, h.symm⟩
        · simp [he] at h
          exact ih h

theorem list_length_z_aux_map {A B : Type} (g : A → B) :
    ∀ (l : List A) (z : Z), CompCert4Lean.Lib.Coqlib.list_length_z_aux (l.map g) z =
      CompCert4Lean.Lib.Coqlib.list_length_z_aux l z
  | [], _ => rfl
  | _ :: l, z => by
      simp only [List.map, CompCert4Lean.Lib.Coqlib.list_length_z_aux]
      exact list_length_z_aux_map g l _

theorem list_length_z_map {A B : Type} (g : A → B) (l : List A) :
    CompCert4Lean.Lib.Coqlib.list_length_z (l.map g) =
      CompCert4Lean.Lib.Coqlib.list_length_z l :=
  list_length_z_aux_map g l _

theorem wt_renum_instr {cfg : Cfg} {f f' : function} {env : regenv} {pnum : PTree.t positive}
    {i : instruction}
    (hsucc : ∀ s, valid_successor f s → s ∈ successors_instr i →
      valid_successor f' (renum_pc pnum s))
    (hsig : f'.fn_sig = f.fn_sig) (h : wt_instr cfg f env i) :
    wt_instr cfg f' env (renum_instr pnum i) := by
  cases h with
  | wt_Inop s h1 => exact wt_Inop _ (hsucc _ h1 (by simp [successors_instr]))
  | wt_Iopmove r1 r s h0 h1 => exact wt_Iopmove r1 r _ h0 (hsucc _ h1 (by simp [successors_instr]))
  | wt_Iop op args res s h0 h1 h2 h3 =>
      exact wt_Iop op args res _ h0 h1 h2 (hsucc _ h3 (by simp [successors_instr]))
  | wt_Iload chunk addr args dst s h1 h2 h3 =>
      exact wt_Iload chunk addr args dst _ h1 h2 (hsucc _ h3 (by simp [successors_instr]))
  | wt_Istore chunk addr args src s h1 h2 h3 =>
      exact wt_Istore chunk addr args src _ h1 h2 (hsucc _ h3 (by simp [successors_instr]))
  | wt_Icall sg ros args res s h1 h2 h3 h4 =>
      exact wt_Icall sg ros args res _ h1 h2 h3 (hsucc _ h4 (by simp [successors_instr]))
  | wt_Itailcall sg ros args h1 h2 h3 h4 =>
      exact wt_Itailcall sg ros args h1 h2 (by rw [hsig]; exact h3) h4
  | wt_Ibuiltin ef args res s h1 h2 h3 =>
      exact wt_Ibuiltin ef args res _ h1 h2 (hsucc _ h3 (by simp [successors_instr]))
  | wt_Icond cond args s1 s2 h1 h2 h3 =>
      exact wt_Icond cond args _ _ h1 (hsucc _ h2 (by simp [successors_instr]))
        (hsucc _ h3 (by simp [successors_instr]))
  | wt_Ijumptable arg tbl h1 h2 h3 =>
      refine wt_Ijumptable arg _ h1 ?_ ?_
      · intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact hsucc _ (h2 t ht) (by simpa [successors_instr] using ht)
      · rw [list_length_z_map]
        exact h3
  | wt_Ireturn_none h1 => exact wt_Ireturn_none (by rw [hsig]; exact h1)
  | wt_Ireturn_some arg ty h1 h2 h3 =>
      exact wt_Ireturn_some arg ty (by rw [hsig]; exact h1) (by rw [hsig]; exact h2) h3

theorem renumber_transf_function_wt (cfg : Cfg) (f : function) (env : regenv)
    (hwt : wt_function cfg f env) :
    wt_function cfg (Renumber.transf_function f) env := by
  let pnum := CompCert4Lean.Lib.Postorder.postorder (successors_map f) f.fn_entrypoint
  obtain ⟨hinj, hreach⟩ :=
    CompCert4Lean.Lib.Postorder.postorder_correct (successors_map f) f.fn_entrypoint
  have hgsucc : ∀ pc i, PTree.get pc f.fn_code = some i →
      PTree.get pc (successors_map f) = some (successors_instr i) := by
    intro pc i hi
    have hm := @PTree.gmap1 instruction (List node) successors_instr (show positive from pc)
      (show PTree.t instruction from f.fn_code)
    exact hm.trans (by simp [hi])
  have hgnone : ∀ pc, valid_successor f pc → PTree.get pc (successors_map f) ≠ none := by
    rintro pc ⟨i, hi⟩
    rw [hgsucc pc i hi]
    simp
  -- A numbered node with an instruction has an instruction at its new number.
  have hnew : ∀ pc pc' i, PTree.get pc f.fn_code = some i → PTree.get pc pnum = some pc' →
      valid_successor (Renumber.transf_function f) pc' := by
    intro pc pc' i hi hp
    exact ⟨_, Renumberproof.renum_cfg_nodes pnum hinj f.fn_code pc pc' i hi hp⟩
  have hnumbered : ∀ pc s i, PTree.get pc f.fn_code = some i →
      PTree.get pc pnum ≠ none → s ∈ successors_instr i → valid_successor f s →
      valid_successor (Renumber.transf_function f) (renum_pc pnum s) := by
    intro pc s i hi hp hs hvs
    have hsm := CompCert4Lean.Lib.Postorder.postorder_closed (successors_map f)
      f.fn_entrypoint pc (successors_instr i) s (hgsucc pc i hi) hp hs (hgnone s hvs)
    obtain ⟨j, hj⟩ := hvs
    cases hps : PTree.get s pnum with
    | none => exact absurd hps hsm
    | some s' =>
        have : renum_pc pnum s = s' := by unfold renum_pc; rw [hps]
        rw [this]
        exact hnew s s' j hj hps
  refine ⟨hwt.wt_params, hwt.wt_norepet, ?_, ?_⟩
  · intro pc' i' hi'
    obtain ⟨pc, i, hi, hp, rfl⟩ := renum_cfg_origin pnum f.fn_code pc' i' hi'
    exact wt_renum_instr (f' := Renumber.transf_function f)
      (fun s hvs hs => hnumbered pc s i hi (by simp [hp]) hs hvs) rfl
      (hwt.wt_instrs pc i hi)
  · obtain ⟨i, hi⟩ := hwt.wt_entrypoint
    have hroot := hreach f.fn_entrypoint
      (CompCert4Lean.Lib.Postorder.reachable.reachable_root) (hgnone _ ⟨i, hi⟩)
    cases hps : PTree.get f.fn_entrypoint pnum with
    | none => exact absurd hps hroot
    | some e' =>
        have : renum_pc pnum f.fn_entrypoint = e' := by unfold renum_pc; rw [hps]
        change valid_successor (Renumber.transf_function f) (renum_pc pnum f.fn_entrypoint)
        rw [this]
        exact hnew _ e' i hi hps

end Renumber

/-! ## Program-level lifting -/

section Programs

open CompCert4Lean.Common.Errors

/-- Function-level preservation, up to a change of type environment. -/
def PreservesWT (cfg : Cfg) (tf : function → function) : Prop :=
  ∀ f env, wt_function cfg f env → ∃ env', wt_function cfg (tf f) env'

def PreservesWTPartial (cfg : Cfg) (tf : function → res function) : Prop :=
  ∀ f f' env, tf f = OK f' → wt_function cfg f env → ∃ env', wt_function cfg f' env'

theorem wt_fundef_transf (cfg : Cfg) (tf : function → function) (h : PreservesWT cfg tf)
    (fd : fundef) (hfd : wt_fundef cfg fd) :
    wt_fundef cfg (CompCert4Lean.Common.AST.transf_fundef tf fd) := by
  cases hfd with
  | wt_fundef_external ef => exact wt_fundef_external ef
  | wt_function_internal f env hwt =>
      obtain ⟨env', h'⟩ := h f env hwt
      exact wt_function_internal _ env' h'

theorem wt_program_transform (cfg : Cfg) (tf : function → function) (h : PreservesWT cfg tf)
    (p : program) (hp : wt_program cfg p) :
    wt_program cfg (transform_program (CompCert4Lean.Common.AST.transf_fundef tf) p) := by
  intro i fd hmem
  obtain ⟨⟨j, gd⟩, hin, heq⟩ := List.mem_map.mp hmem
  cases gd with
  | Gfun f0 =>
      simp only [transform_program_globdef] at heq
      cases heq
      exact wt_fundef_transf cfg tf h f0 (hp _ _ hin)
  | Gvar v => simp [transform_program_globdef] at heq

theorem transf_globdefs_mem {A B V W : Type} (tfun : ident → A → res B)
    (tvar : ident → V → res W) :
    ∀ (defs : List (ident × globdef A V)) (defs' : List (ident × globdef B W)),
      transf_globdefs tfun tvar defs = OK defs' →
      ∀ i fd', (i, Gfun fd') ∈ defs' → ∃ fd, (i, Gfun fd) ∈ defs ∧ tfun i fd = OK fd'
  | [], defs', h, i, fd', hm => by
      simp [transf_globdefs] at h
      subst h
      cases hm
  | (j, .Gfun f) :: rest, defs', h, i, fd', hm => by
      simp only [transf_globdefs] at h
      cases hf : tfun j f with
      | Error _ => simp [hf] at h
      | OK g =>
          cases hr : transf_globdefs tfun tvar rest with
          | Error _ => simp [hf, hr] at h
          | OK tail =>
              simp [hf, hr] at h
              subst h
              rcases List.mem_cons.mp hm with he | hm
              · simp only [Prod.mk.injEq, globdef.Gfun.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                exact ⟨f, List.mem_cons_self .., hf⟩
              · obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem tfun tvar rest tail hr i fd' hm
                exact ⟨fd, List.mem_cons_of_mem _ hin, hfd⟩
  | (j, .Gvar v) :: rest, defs', h, i, fd', hm => by
      simp only [transf_globdefs] at h
      cases hv : transf_globvar tvar j v with
      | Error _ => simp [hv] at h
      | OK g =>
          cases hr : transf_globdefs tfun tvar rest with
          | Error _ => simp [hv, hr] at h
          | OK tail =>
              simp [hv, hr] at h
              subst h
              rcases List.mem_cons.mp hm with he | hm
              · simp at he
              · obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem tfun tvar rest tail hr i fd' hm
                exact ⟨fd, List.mem_cons_of_mem _ hin, hfd⟩

theorem wt_program_transform_partial (cfg : Cfg) (tf : function → res function)
    (h : PreservesWTPartial cfg tf) (p p' : program) (hp : wt_program cfg p)
    (ht : transform_partial_program (transf_partial_fundef tf) p = OK p') :
    wt_program cfg p' := by
  unfold transform_partial_program transform_partial_program2 at ht
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at ht
  | OK defs =>
      simp [hd] at ht
      cases ht
      intro i fd' hm
      obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem _ _ _ _ hd i fd' hm
      have hwt := hp _ _ hin
      cases hwt with
      | wt_fundef_external ef =>
          simp [transf_partial_fundef] at hfd
          cases hfd
          exact wt_fundef_external ef
      | wt_function_internal f env hwt =>
          simp only [transf_partial_fundef] at hfd
          cases hf : tf f with
          | Error _ => simp [hf] at hfd
          | OK f' =>
              simp [hf] at hfd
              cases hfd
              obtain ⟨env', h'⟩ := h f f' env hf hwt
              exact wt_function_internal _ env' h'

/-- As `wt_program_transform_partial`, for function transformations whose
preservation proof needs the function to come from the program. -/
theorem wt_program_transform_partial_mem (cfg : Cfg) (tf : function → res function)
    (p p' : program)
    (h : ∀ i f f' env, (i, Gfun (Internal f)) ∈ p.prog_defs → tf f = OK f' →
      wt_function cfg f env → ∃ env', wt_function cfg f' env')
    (hp : wt_program cfg p)
    (ht : transform_partial_program (transf_partial_fundef tf) p = OK p') :
    wt_program cfg p' := by
  unfold transform_partial_program transform_partial_program2 at ht
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at ht
  | OK defs =>
      simp [hd] at ht
      cases ht
      intro i fd' hm
      obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem _ _ _ _ hd i fd' hm
      have hwt := hp _ _ hin
      cases hwt with
      | wt_fundef_external ef =>
          simp [transf_partial_fundef] at hfd
          cases hfd
          exact wt_fundef_external ef
      | wt_function_internal f env hwt =>
          simp only [transf_partial_fundef] at hfd
          cases hf : tf f with
          | Error _ => simp [hf] at hfd
          | OK f' =>
              simp [hf] at hfd
              cases hfd
              obtain ⟨env', h'⟩ := h i f f' env hin hf hwt
              exact wt_function_internal _ env' h'

theorem tailcall_transf_program_wt (cfg : Cfg) (p : program) (hp : wt_program cfg p) :
    wt_program cfg (Tailcall.transf_program cfg p) :=
  wt_program_transform cfg _ (fun f env h => ⟨env, tailcall_transf_function_wt cfg f env h⟩) p hp

theorem renumber_transf_program_wt (cfg : Cfg) (p : program) (hp : wt_program cfg p) :
    wt_program cfg (Renumber.transf_program p) :=
  wt_program_transform cfg _ (fun f env h => ⟨env, renumber_transf_function_wt cfg f env h⟩) p hp

/-! ## Unusedglob -/

theorem filter_globdefs_mem (used : Unusedglob.IS.t) :
    ∀ (accu defs : List (ident × globdef fundef Unit)) x,
      x ∈ Unusedglob.filter_globdefs used accu defs → x ∈ accu ∨ x ∈ defs
  | accu, [], x, h => Or.inl (by simpa [Unusedglob.filter_globdefs] using h)
  | accu, (id, gd) :: rest, x, h => by
      unfold Unusedglob.filter_globdefs at h
      split at h
      · rcases filter_globdefs_mem _ _ rest x h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (h ▸ List.mem_cons_self ..)
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases filter_globdefs_mem _ _ rest x h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unusedglob_transf_program_wt (cfg : Cfg) (p p' : program) (hp : wt_program cfg p)
    (ht : Unusedglob.transform_program p = OK p') : wt_program cfg p' := by
  unfold Unusedglob.transform_program at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
      intro i fd hm
      rcases filter_globdefs_mem _ [] _ _ hm with h | h
      · cases h
      · exact hp i fd (List.mem_reverse.mp h)
    · cases ht

end Programs

end CompCert4Lean.Backend.RTLtyping
