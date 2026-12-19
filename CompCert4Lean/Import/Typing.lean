import CompCert4Lean.Import.Types

/-!
# Type-annotating constructors for CompCert C expressions

The smart constructors of `cfrontend/Ctyping.v` (`ebinop`, `ecast`,
`evalof`, ...), which the OCaml frontend uses to give every Csyntax node its
type. The translator builds every node through them, so that the types are
the ones C2C would give.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes Cfrontend.Cop Cfrontend.Csyntax

def sizeT : type := .Tlong .Unsigned noattr
def ptrdiffT : type := .Tlong .Signed noattr
def int32s : type := .Tint .I32 .Signed noattr
def int32u : type := .Tint .I32 .Unsigned noattr

def typeErr {α : Type} (what : String) : M α := fail s!"retyping error: {what}"

def typeUnop (op : unary_operation) (ty : type) : M type :=
  match op with
  | .Onotbool => match classify_bool ty with
      | .bool_default => typeErr "operator !"
      | _ => return int32s
  | .Onotint => match classify_notint ty with
      | .notint_case_i sg => return .Tint .I32 sg noattr
      | .notint_case_l sg => return .Tlong sg noattr
      | .notint_default => typeErr "operator ~"
  | .Oneg => match classify_neg ty with
      | .neg_case_i sg => return .Tint .I32 sg noattr
      | .neg_case_f => return .Tfloat .F64 noattr
      | .neg_case_s => return .Tfloat .F32 noattr
      | .neg_case_l sg => return .Tlong sg noattr
      | .neg_default => typeErr "operator prefix -"
  | .Oabsfloat => match classify_neg ty with
      | .neg_default => typeErr "operator __builtin_fabs"
      | _ => return .Tfloat .F64 noattr

def binarithType (t1 t2 : type) (m : String) : M type :=
  match classify_binarith t1 t2 with
  | .bin_case_i sg => return .Tint .I32 sg noattr
  | .bin_case_l sg => return .Tlong sg noattr
  | .bin_case_f => return .Tfloat .F64 noattr
  | .bin_case_s => return .Tfloat .F32 noattr
  | .bin_default => typeErr m

def binarithIntType (t1 t2 : type) (m : String) : M type :=
  match classify_binarith t1 t2 with
  | .bin_case_i sg => return .Tint .I32 sg noattr
  | .bin_case_l sg => return .Tlong sg noattr
  | _ => typeErr m

def shiftType (t1 t2 : type) (m : String) : M type :=
  match classify_shift t1 t2 with
  | .shift_case_ii sg | .shift_case_il sg => return .Tint .I32 sg noattr
  | .shift_case_li sg | .shift_case_ll sg => return .Tlong sg noattr
  | .shift_default => typeErr m

def comparisonType (t1 t2 : type) (m : String) : M type :=
  match classify_cmp t1 t2 with
  | .cmp_default => match classify_binarith t1 t2 with
      | .bin_default => typeErr m
      | _ => return int32s
  | _ => return int32s

def typeBinop (op : binary_operation) (t1 t2 : type) : M type :=
  match op with
  | .Oadd => match classify_add t1 t2 with
      | .add_case_pi ty _ | .add_case_ip _ ty | .add_case_pl ty | .add_case_lp ty =>
          return .Tpointer ty noattr
      | .add_default => binarithType t1 t2 "operator +"
  | .Osub => match classify_sub t1 t2 with
      | .sub_case_pi ty _ | .sub_case_pl ty => return .Tpointer ty noattr
      | .sub_case_pp _ => return ptrdiffT
      | .sub_default => binarithType t1 t2 "operator infix -"
  | .Omul => binarithType t1 t2 "operator infix *"
  | .Odiv => binarithType t1 t2 "operator /"
  | .Omod => binarithIntType t1 t2 "operator %"
  | .Oand => binarithIntType t1 t2 "operator &"
  | .Oor => binarithIntType t1 t2 "operator |"
  | .Oxor => binarithIntType t1 t2 "operator ^"
  | .Oshl => shiftType t1 t2 "operator <<"
  | .Oshr => shiftType t1 t2 "operator >>"
  | _ => comparisonType t1 t2 "comparison"

def typeDeref (t : type) : M type :=
  match t with
  | .Tpointer e _ => return e
  | .Tarray e _ _ => return e
  | .Tfunction .. => return t
  | _ => typeErr "operator prefix *"

def attrCombine (a1 a2 : attr) : attr :=
  { attr_volatile := a1.attr_volatile || a2.attr_volatile,
    attr_alignas := match a1.attr_alignas, a2.attr_alignas with
      | none, b => b
      | a, none => a
      | some n1, some n2 => some (if NArith.BinNat.N.to_nat n1 ≥ NArith.BinNat.N.to_nat n2 then n1 else n2) }

partial def typeCombine (t1 t2 : type) : Option type :=
  match t1, t2 with
  | .Tvoid, .Tvoid => some .Tvoid
  | .Tint s1 g1 a1, .Tint s2 g2 a2 =>
      if s1 = s2 ∧ g1 = g2 then some (.Tint s1 g1 (attrCombine a1 a2)) else none
  | .Tlong g1 a1, .Tlong g2 a2 => if g1 = g2 then some (.Tlong g1 (attrCombine a1 a2)) else none
  | .Tfloat s1 a1, .Tfloat s2 a2 => if s1 = s2 then some (.Tfloat s1 (attrCombine a1 a2)) else none
  | .Tpointer e1 a1, .Tpointer e2 a2 => do
      let e ← typeCombine e1 e2
      some (.Tpointer e (attrCombine a1 a2))
  | .Tarray e1 n1 a1, .Tarray e2 n2 a2 => do
      let e ← typeCombine e1 e2
      if n1 = n2 then some (.Tarray e n1 (attrCombine a1 a2)) else none
  | .Tfunction as1 r1 c1, .Tfunction as2 r2 c2 => do
      let r ← typeCombine r1 r2
      let args ← if c1.cc_unproto then some as2 else if c2.cc_unproto then some as1 else
        if as1.length = as2.length then (as1.zip as2).mapM fun (a, b) => typeCombine a b else none
      if c1.cc_vararg = c2.cc_vararg then
        let cc : Common.AST.calling_convention :=
          ⟨c1.cc_vararg, c1.cc_unproto && c2.cc_unproto, c1.cc_structret⟩
        some (.Tfunction args r cc)
      else none
  | .Tstruct i1 a1, .Tstruct i2 a2 => if i1 = i2 then some (.Tstruct i1 (attrCombine a1 a2)) else none
  | .Tunion i1 a1, .Tunion i2 a2 => if i1 = i2 then some (.Tunion i1 (attrCombine a1 a2)) else none
  | _, _ => none

def typeConditional (t1 t2 : type) : M type := do
  let arith (t : type) := match t with
    | .Tint .. | .Tlong .. | .Tfloat .. => true
    | _ => false
  match typeconv t1, typeconv t2 with
  | c1, c2 =>
    if arith c1 && arith c2 then binarithType t1 t2 "conditional expression" else
    match c1, c2 with
    | .Tpointer e1 _, .Tpointer e2 _ =>
        let t := if e1 matches .Tvoid then .Tvoid else if e2 matches .Tvoid then .Tvoid else
          (typeCombine e1 e2).getD .Tvoid
        return .Tpointer t noattr
    | .Tpointer e1 _, .Tint .. => return .Tpointer e1 noattr
    | .Tint .., .Tpointer e2 _ => return .Tpointer e2 noattr
    | _, _ => match typeCombine c1 c2 with
        | some t => return t
        | none => typeErr "conditional expression"

def isLval : expr → Bool
  | .Eloc .. | .Evar .. | .Ederef .. | .Efield .. => true
  | _ => false

def evalof (l : expr) : M expr := do
  unless isLval l do typeErr "not a l-value"
  return .Evalof l (typeof l)

def eaddrof (l : expr) : M expr := do
  unless isLval l do typeErr "not a l-value"
  return .Eaddrof l (.Tpointer (typeof l) noattr)

def ederef (r : expr) : M expr := do
  return .Ederef r (← typeDeref (typeof r))

def eunop (op : unary_operation) (r : expr) : M expr := do
  return .Eunop op r (← typeUnop op (typeof r))

def ebinop (op : binary_operation) (r1 r2 : expr) : M expr := do
  return .Ebinop op r1 r2 (← typeBinop op (typeof r1) (typeof r2))

def ecast (ty : type) (r : expr) : M expr := do
  match classify_cast (typeof r) ty with
  | .cast_case_default => typeErr "illegal cast"
  | _ => return .Ecast r ty

def eseqand (r1 r2 : expr) : M expr := return .Eseqand r1 r2 type_int32s
def eseqor (r1 r2 : expr) : M expr := return .Eseqor r1 r2 type_int32s

def econdition (r1 r2 r3 : expr) : M expr := do
  return .Econdition r1 r2 r3 (← typeConditional (typeof r2) (typeof r3))

def esizeof (ty : type) : expr := .Esizeof ty sizeT
def ealignof (ty : type) : expr := .Ealignof ty sizeT

def eassign (l r : expr) : M expr := do
  unless isLval l do typeErr "not a l-value"
  return .Eassign l r (typeof l)

def eassignop (op : binary_operation) (l r : expr) : M expr := do
  let ty ← typeBinop op (typeof l) (typeof r)
  return .Eassignop op l r ty (typeof l)

def epostincr (id : incr_or_decr) (l : expr) : M expr := do
  let _ ← typeBinop (match id with | .Incr => .Oadd | .Decr => .Osub) (typeof l) type_int32s
  return .Epostincr id l (typeof l)

def econstInt (n : Int) (sg : signedness) : expr := .Eval (.Vint (mkInt n)) (.Tint .I32 sg noattr)
def econstLong (n : Int) (sg : signedness) : expr := .Eval (.Vlong (mkLong n)) (.Tlong sg noattr)

def epreincr (id : incr_or_decr) (l : expr) : M expr :=
  eassignop (match id with | .Incr => .Oadd | .Decr => .Osub) l (econstInt 1 .Signed)

def ecomma (r1 r2 : expr) : M expr := return .Ecomma r1 r2 (typeof r2)

def exprList : List expr → exprlist
  | [] => .Enil
  | e :: es => .Econs e (exprList es)

def ecall (fn : expr) (args : List expr) : M expr := do
  match classify_fun (typeof fn) with
  | .fun_case_f _ tyres _ => return .Ecall fn (exprList args) tyres
  | _ => typeErr "call: not a function"

end CompCert4Lean.Import
