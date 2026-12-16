import CompCert4Lean.Backend.CminorSel
import CompCert4Lean.Backend.Conventions

/-!
# A typing judgement for CminorSel

Upstream CompCert has no typing judgement for CminorSel. This one is the
middle step of the RTLgen well-typedness proof. Selection maps well-typed
Cminor to well-typed CminorSel, and RTLgen maps well-typed CminorSel to
well-typed RTL.

Each rule mirrors the RTL rule for the instruction RTLgen emits. For
example, `Eop` follows `wt_Iop`/`wt_Iopmove`, and `Sbuiltin` follows
`wt_Ibuiltin`. Variables are typed by `env`. Let-bound values are typed by
the list `le`, innermost first, matching RTLgen's `map_letvars`.

The judgement also carries runtime-call agreement for a helper predicate
`H`. No operation, addressing mode or builtin argument may name a helper.
A direct call to `id`, or an `Eexternal id sg`, must use every signature
`H` declares for `id`. This is the CminorSel form of
`RuntimeCalls.InstrAgrees`.
-/

namespace CompCert4Lean.Backend.CminorSeltyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.Backend.Conventions
open CompCert4Lean.X86.Op

variable (cfg : CompCert4Lean.Config.CompilerConfig) (env : ident → typ)
  (H : ident → signature → Prop)

/-- No helper is named by `ids`. -/
def NoHelper (ids : List ident) : Prop := ∀ id, id ∈ ids → ∀ sg, ¬ H id sg

/-- Every signature declared for `id` is `sg`. -/
def SigAgrees (id : ident) (sg : signature) : Prop := ∀ sg', H id sg' → sg' = sg

mutual
  inductive wt_expr : List typ → expr → typ → Prop where
    | wt_Evar (le : List typ) (id : ident) :
        wt_expr le (.Evar id) (env id)
    | wt_Eopmove (le : List typ) (a : expr) (t : typ) :
        wt_expr le a t →
        wt_expr le (.Eop Omove (.Econs a .Enil)) t
    | wt_Eop (le : List typ) (op : operation) (al : exprlist) :
        op ≠ Omove →
        NoHelper H (globals_operation op) →
        wt_exprlist le al (type_of_operation op).1 →
        wt_expr le (.Eop op al) (type_of_operation op).2
    | wt_Eload (le : List typ) (chunk : memory_chunk) (addr : addressing) (al : exprlist) :
        NoHelper H (globals_addressing addr) →
        wt_exprlist le al (type_of_addressing addr) →
        wt_expr le (.Eload chunk addr al) (type_of_chunk chunk)
    | wt_Econdition (le : List typ) (c : condexpr) (a b : expr) (t : typ) :
        wt_condexpr le c → wt_expr le a t → wt_expr le b t →
        wt_expr le (.Econdition c a b) t
    | wt_Elet (le : List typ) (a b : expr) (t1 t : typ) :
        wt_expr le a t1 → wt_expr (t1 :: le) b t →
        wt_expr le (.Elet a b) t
    | wt_Eletvar (le : List typ) (n : Nat) (t : typ) :
        le[n]? = some t →
        wt_expr le (.Eletvar n) t
    | wt_Ebuiltin (le : List typ) (ef : external_function) (al : exprlist) :
        wt_exprlist le al (proj_sig_args (ef_sig ef)) →
        wt_expr le (.Ebuiltin ef al) (proj_sig_res (ef_sig ef))
    | wt_Eexternal (le : List typ) (id : ident) (sg : signature) (al : exprlist) :
        SigAgrees H id sg →
        wt_exprlist le al (proj_sig_args sg) →
        wt_expr le (.Eexternal id sg al) (proj_sig_res sg)

  inductive wt_exprlist : List typ → exprlist → List typ → Prop where
    | wt_Enil (le : List typ) : wt_exprlist le .Enil []
    | wt_Econs (le : List typ) (a : expr) (al : exprlist) (t : typ) (tl : List typ) :
        wt_expr le a t → wt_exprlist le al tl →
        wt_exprlist le (.Econs a al) (t :: tl)

  inductive wt_condexpr : List typ → condexpr → Prop where
    | wt_CEcond (le : List typ) (c : condition) (al : exprlist) :
        wt_exprlist le al (type_of_condition c) →
        wt_condexpr le (.CEcond c al)
    | wt_CEcondition (le : List typ) (a b c : condexpr) :
        wt_condexpr le a → wt_condexpr le b → wt_condexpr le c →
        wt_condexpr le (.CEcondition a b c)
    | wt_CElet (le : List typ) (a : expr) (c : condexpr) (t1 : typ) :
        wt_expr le a t1 → wt_condexpr (t1 :: le) c →
        wt_condexpr le (.CElet a c)
end

inductive wt_exitexpr : List typ → exitexpr → Prop where
  | wt_XEexit (le : List typ) (n : Nat) : wt_exitexpr le (.XEexit n)
  | wt_XEjumptable (le : List typ) (a : expr) (tbl : List Nat) :
      wt_expr env H le a Tint →
      ZArith.BinInt.Z.le
        (ZArith.BinInt.Z.mul (list_length_z tbl) (ZArith.BinInt.Z.of_nat 4))
        Int.max_unsigned →
      wt_exitexpr le (.XEjumptable a tbl)
  | wt_XEcondition (le : List typ) (c : condexpr) (a b : exitexpr) :
      wt_condexpr env H le c → wt_exitexpr le a → wt_exitexpr le b →
      wt_exitexpr le (.XEcondition c a b)
  | wt_XElet (le : List typ) (a : expr) (b : exitexpr) (t1 : typ) :
      wt_expr env H le a t1 → wt_exitexpr (t1 :: le) b →
      wt_exitexpr le (.XElet a b)

/-- A builtin argument of type `t`, following RTL's `type_of_builtin_arg`.
Subarguments of `BA_splitlong` and `BA_addptr` need only be well typed. -/
inductive wt_barg : builtin_arg expr → typ → Prop where
  | wt_BA (a : expr) (t : typ) : wt_expr env H [] a t → wt_barg (.BA a) t
  | wt_BA_int (n : Int.int) : wt_barg (.BA_int n) Tint
  | wt_BA_long (n : Int64.int) : wt_barg (.BA_long n) Tlong
  | wt_BA_float (f : CompCert4Lean.Lib.Floats.float) : wt_barg (.BA_float f) Tfloat
  | wt_BA_single (f : CompCert4Lean.Lib.Floats.float32) : wt_barg (.BA_single f) Tsingle
  | wt_BA_loadstack (chunk : memory_chunk) (ofs : Ptrofs.int) :
      wt_barg (.BA_loadstack chunk ofs) (type_of_chunk chunk)
  | wt_BA_addrstack (ofs : Ptrofs.int) : wt_barg (.BA_addrstack ofs) Tptr
  | wt_BA_loadglobal (chunk : memory_chunk) (id : ident) (ofs : Ptrofs.int) :
      wt_barg (.BA_loadglobal chunk id ofs) (type_of_chunk chunk)
  | wt_BA_addrglobal (id : ident) (ofs : Ptrofs.int) : wt_barg (.BA_addrglobal id ofs) Tptr
  | wt_BA_splitlong (hi lo : builtin_arg expr) (t1 t2 : typ) :
      wt_barg hi t1 → wt_barg lo t2 → wt_barg (.BA_splitlong hi lo) Tlong
  | wt_BA_addptr (a1 a2 : builtin_arg expr) (t1 t2 : typ) :
      wt_barg a1 t1 → wt_barg a2 t2 → wt_barg (.BA_addptr a1 a2) Tptr

/-- Builtin arguments, following `wt_Ibuiltin`: annotations and debug
information only need well-typed arguments. -/
def wt_bargs (ef : external_function) (args : List (builtin_arg expr)) : Prop :=
  NoHelper H (globals_of_builtin_args args) ∧
  match ef with
  | .EF_annot _ _ _ | .EF_debug _ _ _ => ∀ a, a ∈ args → ∃ t, wt_barg env H a t
  | _ => list_forall2 (wt_barg env H) args (proj_sig_args (ef_sig ef))

def wt_bres (ef : external_function) : builtin_res ident → Prop
  | .BR id => env id = proj_sig_res (ef_sig ef)
  | .BR_none => True
  | .BR_splitlong _ _ => False

def wt_optid (optid : Option ident) (sg : signature) : Prop :=
  match optid with
  | some id => env id = proj_sig_res sg
  | none => True

def wt_callee (sg : signature) : Sum expr ident → Prop
  | .inl a => wt_expr env H [] a Tptr
  | .inr id => SigAgrees H id sg

inductive wt_stmt (tret : xtype) : stmt → Prop where
  | wt_Sskip : wt_stmt tret .Sskip
  | wt_Sassign (id : ident) (a : expr) :
      wt_expr env H [] a (env id) → wt_stmt tret (.Sassign id a)
  | wt_Sstore (chunk : memory_chunk) (addr : addressing) (al : exprlist) (b : expr) :
      NoHelper H (globals_addressing addr) →
      wt_exprlist env H [] al (type_of_addressing addr) →
      wt_expr env H [] b (type_of_chunk chunk) →
      wt_stmt tret (.Sstore chunk addr al b)
  | wt_Scall (optid : Option ident) (sg : signature) (fn : Sum expr ident) (al : exprlist) :
      wt_callee env H sg fn →
      wt_exprlist env H [] al (proj_sig_args sg) →
      wt_optid env optid sg →
      wt_stmt tret (.Scall optid sg fn al)
  | wt_Stailcall (sg : signature) (fn : Sum expr ident) (al : exprlist) :
      wt_callee env H sg fn →
      wt_exprlist env H [] al (proj_sig_args sg) →
      sg.sig_res = tret →
      tailcall_possible cfg sg →
      wt_stmt tret (.Stailcall sg fn al)
  | wt_Sbuiltin (res : builtin_res ident) (ef : external_function)
      (args : List (builtin_arg expr)) :
      wt_bargs env H ef args → wt_bres env ef res →
      wt_stmt tret (.Sbuiltin res ef args)
  | wt_Sseq (s1 s2 : stmt) : wt_stmt tret s1 → wt_stmt tret s2 → wt_stmt tret (.Sseq s1 s2)
  | wt_Sifthenelse (c : condexpr) (s1 s2 : stmt) :
      wt_condexpr env H [] c → wt_stmt tret s1 → wt_stmt tret s2 →
      wt_stmt tret (.Sifthenelse c s1 s2)
  | wt_Sloop (s : stmt) : wt_stmt tret s → wt_stmt tret (.Sloop s)
  | wt_Sblock (s : stmt) : wt_stmt tret s → wt_stmt tret (.Sblock s)
  | wt_Sexit (n : Nat) : wt_stmt tret (.Sexit n)
  | wt_Sswitch (a : exitexpr) : wt_exitexpr env H [] a → wt_stmt tret (.Sswitch a)
  | wt_Sreturn_none : wt_stmt tret (.Sreturn none)
  | wt_Sreturn_some (a : expr) :
      wt_expr env H [] a (proj_xtype tret) → wt_stmt tret (.Sreturn (some a))
  | wt_Slabel (lbl : ident) (s : stmt) : wt_stmt tret s → wt_stmt tret (.Slabel lbl s)
  | wt_Sgoto (lbl : ident) : wt_stmt tret (.Sgoto lbl)

structure wt_function (f : function) : Prop where
  params : f.fn_params.map env = proj_sig_args f.fn_sig
  body : wt_stmt cfg env H f.fn_sig.sig_res f.fn_body

end CompCert4Lean.Backend.CminorSeltyping
