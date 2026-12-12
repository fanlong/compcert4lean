import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.Constprop
import CompCert4Lean.Backend.RTLtypingComplete
import CompCert4Lean.Backend.RTLruntimeCalls

/-!
# Constprop preserves RTL typing and runtime-call agreement

Constprop checks each rewrite before using it (`Constprop.instr_ok`) and keeps
the original instruction otherwise. With that guard:

* `constprop_transf_program_wt`: Constprop preserves `wt_program`. When the
  function has a type assignment, every kept rewrite type-checks under it,
  and calls, jump tables and returns keep their types anyway.
* `constprop_transf_program_agree`: Constprop preserves `RuntimeCallsAgree`.
  The guard never takes a helper's address and never turns an indirect call
  into a direct call to a helper. No value-analysis soundness is needed.

Without the guard Constprop broke typing: `tests/typing/ConstpropLea32.lean`
folded a 32-bit `Olea (Aglobal ..)` (type `Tint`) to a `Tlong` constant.
-/

namespace CompCert4Lean.Backend.RTLtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.ValueDomain
open CompCert4Lean.Backend.ValueAnalysis
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig
private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-- `transf_ros` only turns `inl r` into `inr id` when `r` is known to hold the
address of `id` at offset zero. -/
theorem constprop_transf_ros_inr (ae : aenv) (ros : Sum reg ident) (id : ident)
    (h : Constprop.transf_ros ae ros = .inr id) :
    ros = .inr id ∨
      ∃ r ofs, ros = .inl r ∧ areg ae r = Ptr (Gl id ofs) ∧
        CompCert4Lean.Lib.Integers.Ptrofs.eq ofs CompCert4Lean.Lib.Integers.Ptrofs.zero = true := by
  cases ros with
  | inr j => exact .inl h
  | inl r =>
      refine .inr ?_
      unfold Constprop.transf_ros at h
      dsimp only at h
      split at h
      · rename_i symb ofs hareg
        split at h
        · rename_i hofs
          simp only [Sum.inr.injEq] at h
          subst h
          exact ⟨r, ofs, rfl, hareg, hofs⟩
        · simp at h
      · simp at h

/-- `transf_ros` leaves a call target alone unless it makes it direct. -/
theorem constprop_transf_ros_inl (ae : aenv) (ros : Sum reg ident) (r : reg)
    (h : Constprop.transf_ros ae ros = .inl r) : ros = .inl r := by
  cases ros with
  | inr j => exact h
  | inl r0 =>
      unfold Constprop.transf_ros at h
      dsimp only at h
      split at h
      · split at h
        · simp at h
        · exact h
      · exact h

/-- Constprop rewrites a call only by `transf_ros`; no other instruction
becomes a call. -/
theorem constprop_transf_instr_call
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (pc : node)
    (i : instruction) (sig : signature) (ros' : Sum reg ident) (args : List reg)
    (res : reg) (s : node)
    (h : Constprop.transf_instr cfg f an rm pc i = Icall sig ros' args res s) :
    ∃ ros, i = Icall sig ros args res s ∧
      (ros = ros' ∨ ∃ ae am, PMap.get pc an = .State ae am ∧
        Constprop.transf_ros ae ros = ros') := by
  unfold Constprop.transf_instr at h
  split at h
  · exact ⟨ros', h, .inl rfl⟩
  · rename_i ae am han
    cases i with
    | Icall sig0 ros0 args0 res0 s0 =>
        injection h with h1 h2 h3 h4 h5
        subst h1 h3 h4 h5
        exact ⟨ros0, rfl, .inr ⟨ae, am, han, h2⟩⟩
    | _ =>
        simp only [] at h
        repeat' split at h
        all_goals simp at h

theorem constprop_transf_instr_tailcall
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (pc : node)
    (i : instruction) (sig : signature) (ros' : Sum reg ident) (args : List reg)
    (h : Constprop.transf_instr cfg f an rm pc i = Itailcall sig ros' args) :
    ∃ ros, i = Itailcall sig ros args ∧
      (ros = ros' ∨ ∃ ae am, PMap.get pc an = .State ae am ∧
        Constprop.transf_ros ae ros = ros') := by
  unfold Constprop.transf_instr at h
  split at h
  · exact ⟨ros', h, .inl rfl⟩
  · rename_i ae am han
    cases i with
    | Itailcall sig0 ros0 args0 =>
        injection h with h1 h2 h3
        subst h1 h3
        exact ⟨ros0, rfl, .inr ⟨ae, am, han, h2⟩⟩
    | _ =>
        simp only [] at h
        repeat' split at h
        all_goals simp at h

theorem constprop_transf_instr_jumptable
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (pc : node)
    (i : instruction) (arg : reg) (tbl : List node)
    (h : Constprop.transf_instr cfg f an rm pc i = Ijumptable arg tbl) :
    i = Ijumptable arg tbl := by
  unfold Constprop.transf_instr at h
  split at h
  · exact h
  · cases i with
    | Ijumptable arg0 tbl0 =>
        simp only [] at h
        repeat' split at h
        all_goals first | exact h | simp at h
    | _ =>
        simp only [] at h
        repeat' split at h
        all_goals simp at h

theorem constprop_transf_instr_return
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (pc : node)
    (i : instruction) (o : Option reg)
    (h : Constprop.transf_instr cfg f an rm pc i = Ireturn o) : i = Ireturn o := by
  unfold Constprop.transf_instr at h
  split at h
  · exact h
  · cases i with
    | Ireturn o0 => exact h
    | _ =>
        simp only [] at h
        repeat' split at h
        all_goals simp at h

/-! ## The type check is sound -/

theorem succ_ok_valid {f : function} {s : node} (h : Constprop.succ_ok f s = true) :
    valid_successor f s := by
  unfold Constprop.succ_ok at h
  cases hs : PTree.get s f.fn_code with
  | none => rw [hs] at h; cases h
  | some i => exact ⟨i, hs⟩

/-- Instructions `check_instr` actually checks. -/
def CheckedForm : instruction → Prop
  | Icall _ _ _ _ _ | Itailcall _ _ _ | Ijumptable _ _ | Ireturn _ => False
  | _ => True

theorem check_instr_sound (cfg : Cfg) (f : function) (env : regenv) (i : instruction)
    (h : Constprop.check_instr f env i = true) (hk : CheckedForm i) :
    wt_instr cfg f env i := by
  cases i with
  | Inop s => exact wt_Inop s (succ_ok_valid h)
  | Iop op args res s =>
      by_cases hmove : op = .Omove
      · subst hmove
        match args, h with
        | [r1], h =>
            simp only [Constprop.check_instr, Bool.and_eq_true, decide_eq_true_eq] at h
            exact wt_Iopmove r1 res s h.1 (succ_ok_valid h.2)
        | [], h => simp [Constprop.check_instr] at h
        | _ :: _ :: _, h => simp [Constprop.check_instr] at h
      · have h' : True ∧
            args.map env = (type_of_operation op).1 ∧ env res = (type_of_operation op).2 ∧
            Constprop.succ_ok f s = true := by
          have hunf : Constprop.check_instr f env (Iop op args res s) =
              ((match op with | .Omove => false | _ => true) &&
                decide (args.map env = (type_of_operation op).1) &&
                decide (env res = (type_of_operation op).2) && Constprop.succ_ok f s) := by
            cases op <;> first | exact absurd rfl hmove | rfl
          rw [hunf] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨trivial, h.1.1.2, h.1.2, h.2⟩
        exact wt_Iop op args res s hmove h'.2.1 h'.2.2.1 (succ_ok_valid h'.2.2.2)
  | Iload chunk addr args dst s =>
      simp only [Constprop.check_instr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact wt_Iload chunk addr args dst s h.1.1 h.1.2 (succ_ok_valid h.2)
  | Istore chunk addr args src s =>
      simp only [Constprop.check_instr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact wt_Istore chunk addr args src s h.1.1 h.1.2 (succ_ok_valid h.2)
  | Ibuiltin ef args res s =>
      simp only [Constprop.check_instr, Bool.and_eq_true, decide_eq_true_eq] at h
      refine wt_Ibuiltin ef args res s ?_ h.1.2 (succ_ok_valid h.2)
      have h1 := h.1.1
      cases ef <;> first | trivial | simpa using h1
  | Icond cond args s1 s2 =>
      simp only [Constprop.check_instr, Bool.and_eq_true, decide_eq_true_eq] at h
      exact wt_Icond cond args s1 s2 h.1.1 (succ_ok_valid h.1.2) (succ_ok_valid h.2)
  | Icall _ _ _ _ _ => exact hk.elim
  | Itailcall _ _ _ => exact hk.elim
  | Ijumptable _ _ => exact hk.elim
  | Ireturn _ => exact hk.elim

/-! ## Typing -/

theorem constprop_transf_instr_wt
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (hs : PTree.t Unit)
    (env : regenv) (f' : function)
    (hsucc : ∀ s, valid_successor f s → valid_successor f' s)
    (hsig : f'.fn_sig = f.fn_sig) (pc : node) (i : instruction)
    (hi : wt_instr cfg f env i) :
    wt_instr cfg f' env
      (Constprop.transf_instr_checked cfg f an rm hs (some env) pc i) := by
  unfold Constprop.transf_instr_checked
  dsimp only
  cases hok : Constprop.instr_ok f hs (some env) i (Constprop.transf_instr cfg f an rm pc i)
  · exact wt_instr_mono hsucc hsig hi
  · simp only [ite_true]
    have hcheck : Constprop.check_instr f env (Constprop.transf_instr cfg f an rm pc i) = true := by
      simp only [Constprop.instr_ok, Bool.and_eq_true] at hok
      exact hok.2
    generalize hi' : Constprop.transf_instr cfg f an rm pc i = i' at hcheck
    cases i' with
    | Icall sig ros' args res s =>
        obtain ⟨ros, rfl, hros⟩ := constprop_transf_instr_call cfg f an rm pc i sig ros' args res s hi'
        cases hi with
        | wt_Icall _ _ _ _ _ h1 h2 h3 h4 =>
            refine wt_Icall sig ros' args res s ?_ h2 h3 (hsucc _ h4)
            cases ros' with
            | inr _ => trivial
            | inl r =>
                rcases hros with rfl | ⟨ae, am, _, hr⟩
                · exact h1
                · rw [constprop_transf_ros_inl ae ros r hr] at h1; exact h1
    | Itailcall sig ros' args =>
        obtain ⟨ros, rfl, hros⟩ := constprop_transf_instr_tailcall cfg f an rm pc i sig ros' args hi'
        cases hi with
        | wt_Itailcall _ _ _ h1 h2 h3 h4 =>
            refine wt_Itailcall sig ros' args ?_ h2 (hsig ▸ h3) h4
            cases ros' with
            | inr _ => trivial
            | inl r =>
                rcases hros with rfl | ⟨ae, am, _, hr⟩
                · exact h1
                · rw [constprop_transf_ros_inl ae ros r hr] at h1; exact h1
    | Ijumptable arg tbl =>
        obtain rfl := constprop_transf_instr_jumptable cfg f an rm pc i arg tbl hi'
        exact wt_instr_mono hsucc hsig hi
    | Ireturn o =>
        obtain rfl := constprop_transf_instr_return cfg f an rm pc i o hi'
        exact wt_instr_mono hsucc hsig hi
    | Inop _ => exact wt_instr_mono hsucc hsig (check_instr_sound cfg f env _ hcheck trivial)
    | Iop _ _ _ _ => exact wt_instr_mono hsucc hsig (check_instr_sound cfg f env _ hcheck trivial)
    | Iload _ _ _ _ _ => exact wt_instr_mono hsucc hsig (check_instr_sound cfg f env _ hcheck trivial)
    | Istore _ _ _ _ _ => exact wt_instr_mono hsucc hsig (check_instr_sound cfg f env _ hcheck trivial)
    | Ibuiltin _ _ _ _ => exact wt_instr_mono hsucc hsig (check_instr_sound cfg f env _ hcheck trivial)
    | Icond _ _ _ _ => exact wt_instr_mono hsucc hsig (check_instr_sound cfg f env _ hcheck trivial)

theorem constprop_transf_function_wt
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (rm : romem) (hs : PTree.t Unit) :
    PreservesWT cfg (Constprop.transf_function cfg rm hs) := by
  intro f env hwt
  obtain ⟨env0, htype⟩ := type_function_complete cfg f env hwt
  have hwt0 := type_function_correct cfg f env0 htype
  have henv : Constprop.type_env cfg f = some env0 := by
    unfold Constprop.type_env; rw [htype]
  refine ⟨env0, ?_⟩
  let tr := Constprop.transf_instr_checked cfg f (ValueAnalysis.analyze cfg rm f) rm hs
    (some env0)
  have heq : Constprop.transf_function cfg rm hs f = RTL.transf_function tr f := by
    unfold Constprop.transf_function
    rw [henv]
    rfl
  rw [heq]
  exact wt_transf_function tr hwt0 (fun pc i hi =>
    constprop_transf_instr_wt cfg f _ rm hs env0 _
      (fun s h => (valid_successor_transf tr f s).mpr h) rfl pc i (hwt0.wt_instrs pc i hi))

/-- Constprop preserves well-typedness of whole programs. -/
theorem constprop_transf_program_wt
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p : program) (hp : wt_program cfg p) :
    wt_program cfg (Constprop.transf_program cfg p) :=
  wt_program_transform cfg _ (constprop_transf_function_wt cfg _ _) p hp

/-! ## Runtime-call agreement -/

section Agree

open CompCert4Lean.Backend.RuntimeCalls

private theorem get_set_isSome (t : PTree.t Unit) (j id : positive)
    (h : (PTree.get id t).isSome = true ∨ id = j) :
    (PTree.get id (PTree.set j () t)).isSome = true := by
  rw [PTree.gsspec_proof]
  cases hp : CompCert4Lean.Lib.Coqlib.peq id j with
  | left _ => rfl
  | right hne =>
      rcases h with h | h
      · exact h
      · exact absurd h hne

private theorem helper_fold_mono (defs : List (ident × globdef fundef Unit)) (t : PTree.t Unit)
    (id : positive) (h : (PTree.get id t).isSome = true) :
    (PTree.get id (defs.foldl (fun t d =>
      match d.2 with
      | .Gfun (.External (.EF_runtime _ _)) => PTree.set d.1 () t
      | _ => t) t)).isSome = true := by
  induction defs generalizing t with
  | nil => exact h
  | cons d ds ih =>
      simp only [List.foldl]
      apply ih
      rcases d with ⟨j, gd⟩
      cases gd with
      | Gvar _ => exact h
      | Gfun fd =>
          cases fd with
          | Internal _ => exact h
          | External ef =>
              cases ef <;> first | exact h | exact get_set_isSome t j id (.inl h)

theorem helper_set_mem (defs : List (ident × globdef fundef Unit)) (id : ident)
    (name : _) (sg : signature)
    (h : (id, Gfun (External (EF_runtime name sg))) ∈ defs) :
    Constprop.is_helper (Constprop.helper_set defs) id = true := by
  unfold Constprop.is_helper Constprop.helper_set
  generalize PTree.empty Unit = t
  induction defs generalizing t with
  | nil => cases h
  | cons d ds ih =>
      simp only [List.foldl]
      rcases List.mem_cons.mp h with rfl | h'
      · exact helper_fold_mono ds _ id (get_set_isSome t id id (.inr rfl))
      · exact ih h' _

theorem addr_globals_eq (i : instruction) :
    addr_globals i = Constprop.instr_addr_globals i := by
  cases i <;> rfl

theorem constprop_fun_agree
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (rm : romem) (H : ident → signature → Prop) (hs : PTree.t Unit)
    (hH : ∀ id sg, H id sg → Constprop.is_helper hs id = true)
    (f : function) (h : FunAgrees H f) :
    FunAgrees H (Constprop.transf_function cfg rm hs f) := by
  intro pc i'' hi''
  have hmap := @PTree.gmap instruction instruction
    (Constprop.transf_instr_checked cfg f (ValueAnalysis.analyze cfg rm f) rm hs
      (Constprop.type_env cfg f))
    (show positive from pc) f.fn_code
  change PTree.get pc (PTree.map _ f.fn_code) = _ at hi''
  rw [hmap] at hi''
  cases hget : PTree.get pc f.fn_code with
  | none => rw [hget] at hi''; cases hi''
  | some i =>
      rw [hget] at hi''
      simp only [Option.map, Option.some.injEq] at hi''
      subst hi''
      have ha := h pc i hget
      unfold Constprop.transf_instr_checked
      dsimp only
      cases hok : Constprop.instr_ok f hs (Constprop.type_env cfg f) i
          (Constprop.transf_instr cfg f (ValueAnalysis.analyze cfg rm f) rm pc i)
      · exact ha
      · simp only [ite_true]
        simp only [Constprop.instr_ok, Bool.and_eq_true] at hok
        obtain ⟨⟨hglob, hcall⟩, _⟩ := hok
        generalize hi' : Constprop.transf_instr cfg f (ValueAnalysis.analyze cfg rm f) rm pc i = i'
          at hglob hcall
        refine ⟨?_, ?_, ?_⟩
        · intro sg id args res s sg' heq hh
          subst heq
          obtain ⟨ros, rfl, hros⟩ := constprop_transf_instr_call cfg f _ rm pc i sg _ args res s hi'
          cases ros with
          | inr id0 =>
              have : Sum.inr id0 = (Sum.inr id : Sum reg ident) := by
                rcases hros with h | ⟨ae, am, _, h⟩
                · exact h
                · exact h
              cases this
              exact ha.call sg id args res s sg' rfl hh
          | inl r =>
              simp [Constprop.call_target_ok, hH id sg' hh] at hcall
        · intro sg id args sg' heq hh
          subst heq
          obtain ⟨ros, rfl, hros⟩ := constprop_transf_instr_tailcall cfg f _ rm pc i sg _ args hi'
          cases ros with
          | inr id0 =>
              have : Sum.inr id0 = (Sum.inr id : Sum reg ident) := by
                rcases hros with h | ⟨ae, am, _, h⟩
                · exact h
                · exact h
              cases this
              exact ha.tailcall sg id args sg' rfl hh
          | inl r =>
              simp [Constprop.call_target_ok, hH id sg' hh] at hcall
        · intro id hid sg hh
          rw [addr_globals_eq] at hid
          have := List.all_eq_true.mp hglob id hid
          simp [hH id sg hh] at this

/-- Constprop preserves runtime-call agreement. -/
theorem constprop_transf_program_agree
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p : program) (h : RuntimeCallsAgree p) :
    RuntimeCallsAgree (Constprop.transf_program cfg p) := by
  let tf := Constprop.transf_function cfg (ValueAnalysis.romem_for cfg p) (Constprop.helpers_for p)
  have hHp : ∀ id sg, IsHelper p id sg → Constprop.is_helper (Constprop.helpers_for p) id = true :=
    fun id sg ⟨name, hm⟩ => helper_set_mem p.prog_defs id name sg hm
  have hH := transform_isHelper tf p
  change RuntimeCallsAgree (transform_program (transf_fundef tf) p)
  refine ⟨?_, ?_⟩
  · intro i f hin
    have hfun : FunAgrees (IsHelper (transform_program (transf_fundef tf) p)) =
        FunAgrees (IsHelper p) := by
      have : IsHelper (transform_program (transf_fundef tf) p) = IsHelper p := by
        funext id sg; exact propext (hH id sg)
      rw [this]
    rw [hfun]
    obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
    cases gd with
    | Gfun fd =>
        cases fd with
        | Internal f0 =>
            cases heq
            exact constprop_fun_agree cfg _ _ _ hHp f0 (h.funs _ f0 hin')
        | External ef => cases heq
    | Gvar v => cases heq
  · intro i v hin id ofs hinit sg hh
    obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
    cases gd with
    | Gfun fd => cases heq
    | Gvar v0 =>
        cases heq
        exact h.vars _ _ hin' id ofs hinit sg ((hH id sg).1 hh)

end Agree

end CompCert4Lean.Backend.RTLtyping
