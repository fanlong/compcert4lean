import CompCert4Lean.Backend.CSEtyping

/-!
# Runtime helper calls agree with their declarations

CSE and Deadcode treat a direct call to an `EF_runtime` helper as that
helper's builtin, and the builtin's signature is the declared one. This
is sound for typing only if each such call uses the declared signature.
Constprop can turn an indirect call into a direct one, so we also require
that no instruction or initializer takes the address of a helper.

`RuntimeCallsAgree` states both conditions on an RTL program. This file
proves that the condition implies the CSE premise, and that Tailcall,
Renumber and Unusedglob preserve it.
-/

namespace CompCert4Lean.Backend.RuntimeCalls

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-- Globals whose address an instruction takes. Call targets are not included. -/
def addr_globals : instruction → List ident
  | .Iop op _ _ _ => globals_operation op
  | .Iload _ addr _ _ _ => globals_addressing addr
  | .Istore _ addr _ _ _ => globals_addressing addr
  | .Ibuiltin _ args _ _ => globals_of_builtin_args args
  | _ => []

/-- `id` is defined in `p` as an `EF_runtime` helper with signature `sg`. -/
def IsHelper (p : program) (id : ident) (sg : signature) : Prop :=
  ∃ name, (id, Gfun (External (EF_runtime name sg))) ∈ p.prog_defs

structure InstrAgrees (H : ident → signature → Prop) (i : instruction) : Prop where
  call : ∀ sg id args res s sg', i = Icall sg (.inr id) args res s → H id sg' → sg' = sg
  tailcall : ∀ sg id args sg', i = Itailcall sg (.inr id) args → H id sg' → sg' = sg
  noaddr : ∀ id, id ∈ addr_globals i → ∀ sg, ¬ H id sg

def FunAgrees (H : ident → signature → Prop) (f : function) : Prop :=
  ∀ pc i, PTree.get pc f.fn_code = some i → InstrAgrees H i

/-- Direct calls to runtime helpers use the declared signatures, and no
helper's address is taken. -/
structure RuntimeCallsAgree (p : program) : Prop where
  funs : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → FunAgrees (IsHelper p) f
  vars : ∀ i v, (i, Gvar v) ∈ p.prog_defs →
    ∀ id ofs, Init_addrof id ofs ∈ v.gvar_init → ∀ sg, ¬ IsHelper p id sg

/-! ## The CSE premise -/

theorem cse_premise (p : program) (h : RuntimeCallsAgree p) :
    CSEtyping.ProgramRuntimeCallsAgree p := by
  intro i f hin pc ins hins sg id args res s name sg' heq hget
  exact (h.funs i f hin pc ins hins).call sg id args res s sg' heq
    ⟨name, in_prog_defmap _ _ p id _ hget⟩

/-! ## Programs with fewer definitions -/

theorem agree_sub (p p' : program) (hsub : ∀ x, x ∈ p'.prog_defs → x ∈ p.prog_defs)
    (h : RuntimeCallsAgree p) : RuntimeCallsAgree p' := by
  have hH : ∀ id sg, IsHelper p' id sg → IsHelper p id sg :=
    fun id sg ⟨name, hm⟩ => ⟨name, hsub _ hm⟩
  refine ⟨?_, ?_⟩
  · intro i f hin pc ins hins
    have ha := h.funs i f (hsub _ hin) pc ins hins
    exact ⟨fun sg id args res s sg' heq hh => ha.call sg id args res s sg' heq (hH _ _ hh),
      fun sg id args sg' heq hh => ha.tailcall sg id args sg' heq (hH _ _ hh),
      fun id hid sg hh => ha.noaddr id hid sg (hH _ _ hh)⟩
  · intro i v hin id ofs hinit sg hh
    exact h.vars i v (hsub _ hin) id ofs hinit sg (hH _ _ hh)

theorem unusedglob_agree (p p' : program) (ht : Unusedglob.transform_program p = OK p')
    (h : RuntimeCallsAgree p) : RuntimeCallsAgree p' := by
  unfold Unusedglob.transform_program at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
      refine agree_sub p _ (fun x hx => ?_) h
      rcases filter_globdefs_mem _ [] _ _ hx with hx | hx
      · cases hx
      · exact List.mem_reverse.mp hx
    · cases ht

/-! ## Function transformations -/

theorem transform_isHelper (tf : function → function) (p : program) (id : ident)
    (sg : signature) :
    IsHelper (transform_program (transf_fundef tf) p) id sg ↔ IsHelper p id sg := by
  constructor
  · rintro ⟨name, hm⟩
    obtain ⟨⟨j, gd⟩, hin, heq⟩ := List.mem_map.mp hm
    cases gd with
    | Gfun fd =>
        cases fd with
        | Internal f => cases heq
        | External ef =>
            cases heq
            exact ⟨name, hin⟩
    | Gvar v => cases heq
  · rintro ⟨name, hm⟩
    exact ⟨name, List.mem_map.mpr ⟨_, hm, rfl⟩⟩

theorem transform_agree (tf : function → function)
    (htf : ∀ H f, FunAgrees H f → FunAgrees H (tf f)) (p : program)
    (h : RuntimeCallsAgree p) : RuntimeCallsAgree (transform_program (transf_fundef tf) p) := by
  have hH := transform_isHelper tf p
  have hfun : FunAgrees (IsHelper (transform_program (transf_fundef tf) p)) =
      FunAgrees (IsHelper p) := by
    funext f
    have : IsHelper (transform_program (transf_fundef tf) p) = IsHelper p := by
      funext id sg; exact propext (hH id sg)
    rw [this]
  refine ⟨?_, ?_⟩
  · intro i f hin
    rw [hfun]
    obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
    cases gd with
    | Gfun fd =>
        cases fd with
        | Internal f0 =>
            cases heq
            exact htf _ f0 (h.funs _ f0 hin')
        | External ef => cases heq
    | Gvar v => cases heq
  · intro i v hin id ofs hinit sg hh
    obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
    cases gd with
    | Gfun fd => cases heq
    | Gvar v0 =>
        cases heq
        exact h.vars _ _ hin' id ofs hinit sg ((hH id sg).1 hh)

/-! ## Tailcall and Renumber -/

theorem tailcall_fun_agree (cfg : Cfg) (H : ident → signature → Prop) (f : function)
    (h : FunAgrees H f) : FunAgrees H (Tailcall.transf_function cfg f) := by
  unfold Tailcall.transf_function
  split
  · intro pc i' hi'
    have hi' := (get_transf (Tailcall.transf_instr cfg f) f pc).symm.trans hi'
    cases hi : PTree.get pc f.fn_code with
    | none => simp [hi] at hi'
    | some i =>
        simp only [hi, Option.map_some, Option.some.injEq] at hi'
        subst hi'
        have ha := h pc i hi
        cases i with
        | Icall sig ros args res s =>
            simp only [Tailcall.transf_instr]
            split
            · refine ⟨?_, ?_, ?_⟩
              · intro _ _ _ _ _ _ heq; cases heq
              rotate_left
              · intro _ hid; cases hid
              intro sg id args' sg' heq hh
              cases heq
              exact ha.call _ _ _ res s _ rfl hh
            · exact ha
        | _ => exact ha
  · exact h

theorem renumber_fun_agree (H : ident → signature → Prop) (f : function)
    (h : FunAgrees H f) : FunAgrees H (Renumber.transf_function f) := by
  intro pc' i' hi'
  obtain ⟨pc, i, hi, _, rfl⟩ := renum_cfg_origin _ f.fn_code pc' i' hi'
  have ha := h pc i hi
  refine ⟨?_, ?_, ?_⟩
  · intro sg id args res s sg' heq hh
    cases i <;> simp only [Renumber.renum_instr] at heq <;> try cases heq
    exact ha.call sg id args res _ sg' rfl hh
  · intro sg id args sg' heq hh
    cases i <;> simp only [Renumber.renum_instr] at heq <;> try cases heq
    exact ha.tailcall sg id args sg' rfl hh
  · intro id hid sg
    exact ha.noaddr id (by cases i <;> exact hid) sg

theorem tailcall_agree (cfg : Cfg) (p : program) (h : RuntimeCallsAgree p) :
    RuntimeCallsAgree (Tailcall.transf_program cfg p) :=
  transform_agree _ (fun H f hf => tailcall_fun_agree cfg H f hf) p h

theorem renumber_agree (p : program) (h : RuntimeCallsAgree p) :
    RuntimeCallsAgree (Renumber.transf_program p) :=
  transform_agree _ (fun H f hf => renumber_fun_agree H f hf) p h

end CompCert4Lean.Backend.RuntimeCalls
