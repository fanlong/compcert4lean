import CompCert4Lean.Backend.RTLtyping
import CompCert4Lean.Backend.Tailcall
import CompCert4Lean.Backend.Renumberproof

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
              exact wt_Itailcall sig ros args h1 h2 hcond.2
                (Conventions.tailcall_is_possible_correct cfg sig hcond.1.2)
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

end CompCert4Lean.Backend.RTLtyping
