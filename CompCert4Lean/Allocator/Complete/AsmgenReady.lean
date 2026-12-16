import CompCert4Lean.Allocator.TargetConstraints
import CompCert4Lean.Allocator.Complete.AsmgenUnfold
import CompCert4Lean.Backend.Stacking
import CompCert4Lean.Backend.LTL

/-!
# What code generation needs from the register allocator

The allocation validator (`Backend/Allocation.lean`) checks dataflow equations
between RTL registers and locations. It does not check machine-specific
operand placement: on x86-64 every machine register has type `Tany64`, so
`loc_type_compat` and `Lineartyping.wt_function` accept an integer value in a
float register. Asmgen rejects such code, as it rejects any two-address or
fixed-register operation whose operands are not where the instruction needs
them.

This file states, per Mach instruction, the conditions under which
`Asmgen.transl_instr` succeeds, and proves that they suffice. The conditions
are phrased with the allocator's own tables (`registerClass`, `twoAddress`,
`operationConstraints`), so they double as the allocator's obligations.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op

abbrev Asm := CompCert4Lean.X86.Asm.preg

/-- Register class of a machine register as Asmgen sees it: 0 for integer
registers, 1 for SSE registers, `none` for the x87 stack top. -/
def regClass (r : mreg) : Option Nat :=
  match CompCert4Lean.X86.Asm.preg_of r with
  | .IR _ => some 0
  | .FR _ => some 1
  | _ => none

/-- `r` can hold a value of type `ty` in the register class Asmgen expects. -/
def classOK (ty : typ) (r : mreg) : Bool := regClass r == some (registerClass ty)

def isInt (r : mreg) : Bool := regClass r == some 0

def isFloat (r : mreg) : Bool := regClass r == some 1

/-- Fixed-register constraints (`operationConstraints`) hold for the operands. -/
def fixedOK : List (Option mreg) → List mreg → Bool
  | [], _ => true
  | _, [] => true
  | c :: cs, r :: rs =>
      (match c with | some m => regEqual r m | none => true) && fixedOK cs rs

def resultFixedOK : Option mreg → mreg → Bool
  | some m, r => regEqual r m
  | none, _ => true

/-- Conditions whose Asmgen encoding needs two jumps or two setcc's joined by
`or`; `Osel` cannot use them. -/
def condIsOr (c : condition) : Bool :=
  match CompCert4Lean.X86.Asmgen.testcond_for_condition c with
  | .Cond_or _ _ => true
  | _ => false

/-- Operand shape, register classes, two-address and fixed-register placement
for a generic operation. -/
def genericOpReady (op : operation) (args : List mreg) (dst : mreg) : Bool :=
  args.length == (type_of_operation op).1.length &&
  ((type_of_operation op).1.zip args).all (fun (ty, r) => classOK ty r) &&
  classOK (type_of_operation op).2 dst &&
  (!twoAddress op || args.head? == some dst) &&
  fixedOK (operationConstraints op).1 args &&
  resultFixedOK (operationConstraints op).2 dst

def opReady (op : operation) (args : List mreg) (dst : mreg) : Bool :=
  match op with
  | .Omove =>
      match args with
      | [a] => regClass a == regClass dst && (regClass a).isSome
      | _ => false
  | .Omakelong | .Ohighlong => false
  | .Osel c ty => registerClass ty == 0 && !condIsOr c && genericOpReady op args dst
  | _ => genericOpReady op args dst

theorem isInt_ireg {r : mreg} (h : regClass r = some 0) :
    ∃ i, CompCert4Lean.X86.Asmgen.ireg_of r = .OK i := by
  unfold regClass at h
  unfold CompCert4Lean.X86.Asmgen.ireg_of
  split at h <;> simp_all

theorem isFloat_freg {r : mreg} (h : regClass r = some 1) :
    ∃ f, CompCert4Lean.X86.Asmgen.freg_of r = .OK f := by
  unfold regClass at h
  unfold CompCert4Lean.X86.Asmgen.freg_of
  split at h <;> simp_all

/-- A partial computation succeeds. -/
def Succeeds {A : Type} (x : res A) : Prop := ∃ a, x = .OK a

def irOf (r : mreg) : CompCert4Lean.X86.Asm.ireg :=
  match CompCert4Lean.X86.Asm.preg_of r with | .IR i => i | _ => .RAX

def frOf (r : mreg) : CompCert4Lean.X86.Asm.freg :=
  match CompCert4Lean.X86.Asm.preg_of r with | .FR f => f | _ => .XMM0

theorem ireg_of_eq {r : mreg} (h : regClass r = some 0) :
    CompCert4Lean.X86.Asmgen.ireg_of r = .OK (irOf r) := by
  unfold regClass at h
  unfold CompCert4Lean.X86.Asmgen.ireg_of irOf
  split at h <;> simp_all

theorem freg_of_eq {r : mreg} (h : regClass r = some 1) :
    CompCert4Lean.X86.Asmgen.freg_of r = .OK (frOf r) := by
  unfold regClass at h
  unfold CompCert4Lean.X86.Asmgen.freg_of frOf
  split at h <;> simp_all

theorem regEqual_iff {a b : mreg} : regEqual a b = true ↔ a = b := by
  unfold regEqual
  cases h : mreg_eq a b <;> simp_all

theorem mk_intconv_succ (mk : CompCert4Lean.X86.Asm.ireg → CompCert4Lean.X86.Asm.ireg →
      CompCert4Lean.X86.Asm.instruction) (rd rs : CompCert4Lean.X86.Asm.ireg)
    (k : CompCert4Lean.X86.Asm.code) :
    ∃ c, CompCert4Lean.X86.Asmgen.mk_intconv mk rd rs k = .OK c := by
  unfold CompCert4Lean.X86.Asmgen.mk_intconv
  split <;> exact ⟨_, rfl⟩

/-- Unfold `transl_op` on a concrete operation and argument list, without
generating its (very large) equation lemmas. -/
macro "asmgen_unfold_op" : tactic => `(tactic|
  (delta CompCert4Lean.X86.Asmgen.transl_op; dsimp only))

macro "asmgen_close" : tactic => `(tactic|
  ((try simp_all [CompCert4Lean.X86.Asmgen.assertMregEq_self, CompCert4Lean.X86.Asmgen.bindRes_eq,
      ireg_of_eq, freg_of_eq, CompCert4Lean.Common.Errors.bind,
      CompCert4Lean.X86.Asmgen.pure_eq, CompCert4Lean.X86.Asmgen.mk_shrximm,
      CompCert4Lean.X86.Asmgen.mk_shrxlimm, mk_intconv_succ]) <;>
    (try exact ⟨_, rfl⟩)))

/-- Operand shape and register classes for a condition. -/
def condReady (c : condition) (args : List mreg) : Bool :=
  args.length == (type_of_condition c).length &&
  ((type_of_condition c).zip args).all (fun (ty, r) => classOK ty r)

set_option maxHeartbeats 1000000 in
theorem transl_cond_ok (c : condition) (args : List mreg) (k : CompCert4Lean.X86.Asm.code)
    (h : condReady c args = true) : Succeeds (CompCert4Lean.X86.Asmgen.transl_cond c args k) := by
  unfold Succeeds
  cases c <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    simp [condReady, classOK, type_of_condition, registerClass] at h <;>
    simp only [CompCert4Lean.X86.Asmgen.transl_cond, CompCert4Lean.X86.Asmgen.bindRes_eq] <;>
    asmgen_close

theorem mk_sel_ok (c : condition) (rd r2 : CompCert4Lean.X86.Asm.ireg)
    (k : CompCert4Lean.X86.Asm.code) (h : condIsOr c = false) :
    Succeeds (CompCert4Lean.X86.Asmgen.mk_sel
      (CompCert4Lean.X86.Asmgen.testcond_for_condition c) rd r2 k) := by
  unfold Succeeds
  unfold condIsOr at h
  unfold CompCert4Lean.X86.Asmgen.mk_sel
  split <;> simp_all <;> exact ⟨_, rfl⟩

theorem transl_sel_ok (c : condition) (rest : List mreg) (rd r2 : CompCert4Lean.X86.Asm.ireg)
    (k : CompCert4Lean.X86.Asm.code) (hc : condReady c rest = true) (hor : condIsOr c = false) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_sel c rest rd r2 k) := by
  unfold CompCert4Lean.X86.Asmgen.transl_sel
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨k1, hk1⟩ := mk_sel_ok c rd r2 k hor
    rw [CompCert4Lean.X86.Asmgen.bindRes_eq, hk1]
    exact transl_cond_ok c rest k1 hc

set_option maxHeartbeats 1000000 in
theorem transl_op_ok (op : operation) (args : List mreg) (dst : mreg)
    (k : CompCert4Lean.X86.Asm.code) (h : opReady op args dst = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_op op args dst k) := by
  unfold Succeeds
  cases op
  case Omove =>
    rcases args with _ | ⟨a1, _ | ⟨a2, rest⟩⟩ <;> simp [opReady] at h
    asmgen_unfold_op
    unfold CompCert4Lean.X86.Asmgen.mk_mov
    cases a1 <;> cases dst <;> simp_all [regClass, CompCert4Lean.X86.Asm.preg_of] <;> exact ⟨_, rfl⟩
  case Olea addr =>
    cases addr <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
      simp [opReady, genericOpReady, classOK, type_of_operation, twoAddress, operationConstraints,
        fixedOK, resultFixedOK, registerClass, regEqual_iff, Tptr, type_of_addressing32,
        type_of_addressing64, type_of_addressing_gen, type_of_condition,
        CompCert4Lean.X86_64.Archi.ptr64] at h <;>
      asmgen_unfold_op <;>
      simp only [CompCert4Lean.X86.Asmgen.transl_addressing, CompCert4Lean.X86.Asmgen.transl_cond,
        CompCert4Lean.X86.Asmgen.bindRes_eq] <;>
      asmgen_close
  case Oleal addr =>
    cases addr <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
      simp [opReady, genericOpReady, classOK, type_of_operation, twoAddress, operationConstraints,
        fixedOK, resultFixedOK, registerClass, regEqual_iff, Tptr, type_of_addressing32,
        type_of_addressing64, type_of_addressing_gen, type_of_condition,
        CompCert4Lean.X86_64.Archi.ptr64] at h <;>
      asmgen_unfold_op <;>
      simp only [CompCert4Lean.X86.Asmgen.transl_addressing, CompCert4Lean.X86.Asmgen.transl_cond,
        CompCert4Lean.X86.Asmgen.bindRes_eq] <;>
      asmgen_close
  case Ocmp c =>
    cases c <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
      simp [opReady, genericOpReady, classOK, type_of_operation, twoAddress, operationConstraints,
        fixedOK, resultFixedOK, registerClass, regEqual_iff, Tptr, type_of_addressing32,
        type_of_addressing64, type_of_addressing_gen, type_of_condition,
        CompCert4Lean.X86_64.Archi.ptr64] at h <;>
      asmgen_unfold_op <;>
      simp only [CompCert4Lean.X86.Asmgen.transl_addressing, CompCert4Lean.X86.Asmgen.transl_cond,
        CompCert4Lean.X86.Asmgen.bindRes_eq] <;>
      asmgen_close
  case Osel c ty =>
    rcases args with _ | ⟨a1, _ | ⟨a2, rest⟩⟩ <;>
      simp [opReady, genericOpReady, classOK, type_of_operation, twoAddress,
        operationConstraints, fixedOK, resultFixedOK] at h
    obtain ⟨⟨hty, hor⟩, ⟨⟨hlen, h1, h2, hrest⟩, hdst⟩, rfl⟩ := h
    rw [hty] at h1 h2 hdst
    asmgen_unfold_op
    simp only [CompCert4Lean.X86.Asmgen.assertMregEq_self, CompCert4Lean.X86.Asmgen.bindRes_eq,
      ireg_of_eq h1, ireg_of_eq h2, CompCert4Lean.Common.Errors.bind]
    have hc : condReady c rest = true := by
      simp only [condReady, classOK, hlen, beq_self_eq_true, Bool.true_and, List.all_eq_true]
      intro x hx
      simpa using hrest x.1 x.2 hx
    exact transl_sel_ok c rest _ _ k hc hor
  all_goals
    rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    simp [opReady, genericOpReady, classOK, type_of_operation, twoAddress, operationConstraints,
      fixedOK, resultFixedOK, registerClass, regEqual_iff, Tptr,
      CompCert4Lean.X86_64.Archi.ptr64] at h <;>
    asmgen_unfold_op <;>
    asmgen_close

/-! ## Mach instructions -/

/-- Addressing operands are integer registers in the number the mode needs. -/
def addrReady (a : addressing) (args : List mreg) : Bool :=
  args.length == (type_of_addressing a).length && args.all isInt

/-- Register class Asmgen needs for the value of a load chunk, if it can load it. -/
def loadClass : memory_chunk → Option Nat
  | .Mint8unsigned | .Mint8signed | .Mint16unsigned | .Mint16signed
  | .Mint32 | .Mint64 => some 0
  | .Mfloat32 | .Mfloat64 => some 1
  | _ => none

/-- Register class Asmgen needs for the value of a store chunk, if it can store it. -/
def storeClass : memory_chunk → Option Nat
  | .Mint8unsigned | .Mint16unsigned | .Mint32 | .Mint64 => some 0
  | .Mfloat32 | .Mfloat64 => some 1
  | _ => none

/-- A stack slot of type `ty` can be moved to or from `r` (`loadind`/`storeind`). -/
def stackReady (ty : typ) (r : mreg) : Bool :=
  match ty, CompCert4Lean.X86.Asm.preg_of r with
  | .Tint, .IR _ | .Tlong, .IR _ | .Tany64, .IR _ => true
  | .Tsingle, .FR _ | .Tfloat, .FR _ | .Tany64, .FR _ => true
  | .Tsingle, .ST0 | .Tfloat, .ST0 => true
  | _, _ => false

def rosReady : Sum mreg ident → Bool
  | .inl r => isInt r
  | .inr _ => true

/-- Conditions under which Asmgen translates a Mach instruction. -/
def machInstrReady : CompCert4Lean.Backend.Mach.instruction → Bool
  | .Mgetstack _ ty dst => stackReady ty dst
  | .Msetstack src _ ty => stackReady ty src
  | .Mgetparam _ ty dst => stackReady ty dst
  | .Mop op args dst => opReady op args dst
  | .Mload chunk addr args dst =>
      addrReady addr args && (loadClass chunk).isSome && loadClass chunk == regClass dst
  | .Mstore chunk addr args src =>
      addrReady addr args && (storeClass chunk).isSome && storeClass chunk == regClass src
  | .Mcall _ ros | .Mtailcall _ ros => rosReady ros
  | .Mcond cond args _ => condReady cond args
  | .Mjumptable arg _ => isInt arg
  | .Mbuiltin .. | .Mlabel _ | .Mgoto _ | .Mreturn => true

theorem transl_addressing_ok (a : addressing) (args : List mreg) (h : addrReady a args = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_addressing a args) := by
  unfold Succeeds
  cases a <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    simp [addrReady, isInt, type_of_addressing, type_of_addressing_gen] at h <;>
    simp only [CompCert4Lean.X86.Asmgen.transl_addressing, CompCert4Lean.X86.Asmgen.bindRes_eq] <;>
    asmgen_close

theorem loadind_ok (base : CompCert4Lean.X86.Asm.ireg) (ofs) (ty : typ) (r : mreg)
    (k : CompCert4Lean.X86.Asm.code) (h : stackReady ty r = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.loadind base ofs ty r k) := by
  unfold Succeeds stackReady at *
  unfold CompCert4Lean.X86.Asmgen.loadind
  cases ty <;> cases r <;> simp_all [CompCert4Lean.X86.Asm.preg_of] <;> exact ⟨_, rfl⟩

theorem storeind_ok (r : mreg) (base : CompCert4Lean.X86.Asm.ireg) (ofs) (ty : typ)
    (k : CompCert4Lean.X86.Asm.code) (h : stackReady ty r = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.storeind r base ofs ty k) := by
  unfold Succeeds stackReady at *
  unfold CompCert4Lean.X86.Asmgen.storeind
  cases ty <;> cases r <;> simp_all [CompCert4Lean.X86.Asm.preg_of] <;> exact ⟨_, rfl⟩

theorem transl_load_ok (chunk : memory_chunk) (a : addressing) (args : List mreg) (dst : mreg)
    (k : CompCert4Lean.X86.Asm.code) (ha : addrReady a args = true)
    (hc : loadClass chunk = regClass dst) (hs : (loadClass chunk).isSome = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_load chunk a args dst k) := by
  obtain ⟨am, ham⟩ := transl_addressing_ok a args ha
  unfold Succeeds
  unfold CompCert4Lean.X86.Asmgen.transl_load
  rw [CompCert4Lean.X86.Asmgen.bindRes_eq, ham]
  cases chunk <;> simp [loadClass] at hc hs <;>
    simp only [CompCert4Lean.Common.Errors.bind] <;> asmgen_close

theorem transl_store_ok (chunk : memory_chunk) (a : addressing) (args : List mreg) (src : mreg)
    (k : CompCert4Lean.X86.Asm.code) (ha : addrReady a args = true)
    (hc : storeClass chunk = regClass src) (hs : (storeClass chunk).isSome = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_store chunk a args src k) := by
  obtain ⟨am, ham⟩ := transl_addressing_ok a args ha
  unfold Succeeds
  unfold CompCert4Lean.X86.Asmgen.transl_store
  rw [CompCert4Lean.X86.Asmgen.bindRes_eq, ham]
  cases chunk <;> simp [storeClass] at hc hs <;>
    simp only [CompCert4Lean.Common.Errors.bind] <;>
    first
    | asmgen_close
    | (unfold CompCert4Lean.X86.Asmgen.mk_storebyte; split <;> (try split) <;> exact ⟨_, rfl⟩)

theorem transl_instr_ok (f : CompCert4Lean.Backend.Mach.function)
    (i : CompCert4Lean.Backend.Mach.instruction) (axp : Bool) (k : CompCert4Lean.X86.Asm.code)
    (h : machInstrReady i = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_instr f i axp k) := by
  cases i
  case Mgetstack ofs ty dst => exact loadind_ok _ _ ty dst k h
  case Msetstack src ofs ty => exact storeind_ok src _ _ ty k h
  case Mgetparam ofs ty dst =>
      simp only [CompCert4Lean.X86.Asmgen.transl_instr]
      split
      · exact loadind_ok _ _ ty dst k h
      · obtain ⟨k1, hk1⟩ := loadind_ok .RAX ofs ty dst k h
        rw [CompCert4Lean.X86.Asmgen.bindRes_eq, hk1]
        exact loadind_ok .RSP f.fn_link_ofs Tptr .AX k1 (by
          simp [stackReady, Tptr, CompCert4Lean.X86_64.Archi.ptr64, CompCert4Lean.X86.Asm.preg_of])
  case Mop op args dst => exact transl_op_ok op args dst k h
  case Mload chunk a args dst =>
      simp only [machInstrReady, Bool.and_eq_true, beq_iff_eq] at h
      exact transl_load_ok chunk a args dst k h.1.1 h.2 h.1.2
  case Mstore chunk a args src =>
      simp only [machInstrReady, Bool.and_eq_true, beq_iff_eq] at h
      exact transl_store_ok chunk a args src k h.1.1 h.2 h.1.2
  case Mcall sg ros =>
      cases ros with
      | inl r =>
          simp [machInstrReady, rosReady, isInt] at h
          unfold Succeeds; simp only [CompCert4Lean.X86.Asmgen.transl_instr]; asmgen_close
      | inr s => exact ⟨_, rfl⟩
  case Mtailcall sg ros =>
      cases ros with
      | inl r =>
          simp [machInstrReady, rosReady, isInt] at h
          unfold Succeeds; simp only [CompCert4Lean.X86.Asmgen.transl_instr]; asmgen_close
      | inr s => exact ⟨_, rfl⟩
  case Mcond cond args lbl => exact transl_cond_ok cond args _ h
  case Mjumptable arg tbl =>
      simp [machInstrReady, isInt] at h
      unfold Succeeds; simp only [CompCert4Lean.X86.Asmgen.transl_instr]; asmgen_close
  all_goals exact ⟨_, rfl⟩

theorem transl_code_rec_ok (f : CompCert4Lean.Backend.Mach.function) :
    ∀ (il : List CompCert4Lean.Backend.Mach.instruction) (axp : Bool)
      (k : CompCert4Lean.X86.Asm.code → res CompCert4Lean.X86.Asm.code),
      (∀ i ∈ il, machInstrReady i = true) → (∀ c, Succeeds (k c)) →
      Succeeds (CompCert4Lean.X86.Asmgen.transl_code_rec f il axp k)
  | [], _, _, _, hk => hk []
  | i1 :: il', axp, k, hil, hk => by
      simp only [CompCert4Lean.X86.Asmgen.transl_code_rec]
      apply transl_code_rec_ok f il' _ _ (fun i hi => hil i (List.mem_cons_of_mem _ hi))
      intro c1
      obtain ⟨c2, hc2⟩ := transl_instr_ok f i1 axp c1 (hil i1 List.mem_cons_self)
      rw [CompCert4Lean.X86.Asmgen.bindRes_eq, hc2]
      exact hk c2

/-- Asmgen translates a Mach function whose instructions are all ready. Only the
final code-size check remains. -/
theorem transl_function_ok (f : CompCert4Lean.Backend.Mach.function)
    (h : ∀ i, List.Mem i f.fn_code → machInstrReady i = true) :
    Succeeds (CompCert4Lean.X86.Asmgen.transl_function f) := by
  obtain ⟨c, hc⟩ := transl_code_rec_ok f f.fn_code true (fun c => .OK c) (fun i hi => h i hi)
    (fun c => ⟨c, rfl⟩)
  unfold CompCert4Lean.X86.Asmgen.transl_function CompCert4Lean.X86.Asmgen.transl_code'
  rw [CompCert4Lean.X86.Asmgen.bindRes_eq]
  rw [show CompCert4Lean.X86.Asmgen.transl_code_rec f f.fn_code true (fun c => pure c) = .OK c
    from hc]
  exact ⟨_, rfl⟩

/-- Asmgen accepts a ready Mach function whose generated code fits the
`Ptrofs` code-size bound. -/
theorem transf_function_ok (f : CompCert4Lean.Backend.Mach.function)
    (h : ∀ i, List.Mem i f.fn_code → machInstrReady i = true)
    (hsize : ∀ tf, CompCert4Lean.X86.Asmgen.transl_function f = .OK tf →
      ¬ CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
        CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned
        (CompCert4Lean.Lib.Coqlib.list_length_z tf.fn_code)) :
    Succeeds (CompCert4Lean.X86.Asmgen.transf_function f) := by
  obtain ⟨tf, htf⟩ := transl_function_ok f h
  unfold CompCert4Lean.X86.Asmgen.transf_function
  rw [CompCert4Lean.X86.Asmgen.bindRes_eq, htf]
  simp only [CompCert4Lean.Common.Errors.bind]
  split
  · rename_i hlt _
    exact absurd hlt (hsize tf htf)
  · exact ⟨_, rfl⟩

/-! ## Linear instructions and Stacking -/

/-- Conditions on a Linear instruction under which Stacking emits ready Mach
instructions. Slot validity and the other `Lineartyping` checks are separate:
Stacking rejects the function unless `Lineartyping.wt_function` holds. -/
def linearInstrReady : CompCert4Lean.Backend.Linear.instruction → Bool
  | .Lgetstack _ _ ty dst => stackReady ty dst
  | .Lsetstack src _ _ ty => stackReady ty src
  | .Lop op args dst => opReady op args dst
  | .Lload chunk addr args dst =>
      addrReady addr args &&
        (loadClass (CompCert4Lean.Backend.Stacking.simplify_load chunk)).isSome &&
        loadClass (CompCert4Lean.Backend.Stacking.simplify_load chunk) == regClass dst
  | .Lstore chunk addr args src =>
      addrReady addr args &&
        (storeClass (CompCert4Lean.Backend.Stacking.simplify_store chunk)).isSome &&
        storeClass (CompCert4Lean.Backend.Stacking.simplify_store chunk) == regClass src
  | .Lcall _ ros | .Ltailcall _ ros => rosReady ros
  | .Lcond cond args _ => condReady cond args
  | .Ljumptable arg _ => isInt arg
  | .Lbuiltin .. | .Llabel _ | .Lgoto _ | .Lreturn => true

theorem type_of_addressing_gen_shift (t : typ) (d) (a : addressing) :
    type_of_addressing_gen t (shift_stack_addressing d a) = type_of_addressing_gen t a := by
  cases a <;> rfl

theorem addrReady_shift (d) (a : addressing) (args : List mreg) :
    addrReady (shift_stack_addressing d a) args = addrReady a args := by
  simp [addrReady, type_of_addressing, type_of_addressing_gen_shift]

theorem opReady_shift (d) (op : operation) (args : List mreg) (dst : mreg) :
    opReady (shift_stack_operation d op) args dst = opReady op args dst := by
  cases op <;> try rfl
  all_goals simp [shift_stack_operation, opReady, genericOpReady, type_of_operation,
    type_of_addressing32, type_of_addressing64, type_of_addressing_gen_shift, twoAddress,
    operationConstraints]

theorem stackReady_callee_save (cfg : CompCert4Lean.Config.CompilerConfig) (r : mreg)
    (h : CompCert4Lean.X86.Conventions1.is_callee_save cfg r = true) :
    stackReady (mreg_type r) r = true := by
  cases r <;> simp_all [stackReady, mreg_type, CompCert4Lean.X86_64.Archi.ptr64,
    CompCert4Lean.X86.Asm.preg_of, CompCert4Lean.X86.Conventions1.is_callee_save]

/-- Every instruction of the list is ready. -/
def AllReady (k : List CompCert4Lean.Backend.Mach.instruction) : Prop :=
  ∀ m, List.Mem m k → machInstrReady m = true

theorem allReady_cons {m} {k} (hm : machInstrReady m = true) (hk : AllReady k) :
    AllReady (m :: k) := by
  intro x hx
  cases hx with
  | head => exact hm
  | tail _ hx => exact hk x hx

theorem save_callee_save_rec_ready (cfg : CompCert4Lean.Config.CompilerConfig) :
    ∀ (rl : List mreg) (ofs) (k : List CompCert4Lean.Backend.Mach.instruction),
      (∀ r ∈ rl, CompCert4Lean.X86.Conventions1.is_callee_save cfg r = true) →
      AllReady k → AllReady (CompCert4Lean.Backend.Stacking.save_callee_save_rec rl ofs k)
  | [], _, _, _, hk => hk
  | r :: rl, ofs, k, hrl, hk => by
      simp only [CompCert4Lean.Backend.Stacking.save_callee_save_rec]
      apply allReady_cons
      · exact stackReady_callee_save cfg r (hrl r List.mem_cons_self)
      · exact save_callee_save_rec_ready cfg rl _ k
          (fun r' hr' => hrl r' (List.mem_cons_of_mem _ hr')) hk

theorem restore_callee_save_rec_ready (cfg : CompCert4Lean.Config.CompilerConfig) :
    ∀ (rl : List mreg) (ofs) (k : List CompCert4Lean.Backend.Mach.instruction),
      (∀ r ∈ rl, CompCert4Lean.X86.Conventions1.is_callee_save cfg r = true) →
      AllReady k → AllReady (CompCert4Lean.Backend.Stacking.restore_callee_save_rec rl ofs k)
  | [], _, _, _, hk => hk
  | r :: rl, ofs, k, hrl, hk => by
      simp only [CompCert4Lean.Backend.Stacking.restore_callee_save_rec]
      apply allReady_cons
      · exact stackReady_callee_save cfg r (hrl r List.mem_cons_self)
      · exact restore_callee_save_rec_ready cfg rl _ k
          (fun r' hr' => hrl r' (List.mem_cons_of_mem _ hr')) hk

theorem stacking_transl_instr_ready (cfg : CompCert4Lean.Config.CompilerConfig)
    (fe : CompCert4Lean.Backend.Bounds.frame_env)
    (hfe : ∀ r ∈ fe.fe_used_callee_save,
      CompCert4Lean.X86.Conventions1.is_callee_save cfg r = true)
    (i : CompCert4Lean.Backend.Linear.instruction) (k : List CompCert4Lean.Backend.Mach.instruction)
    (hi : linearInstrReady i = true) (hk : AllReady k) :
    AllReady (CompCert4Lean.Backend.Stacking.transl_instr cfg fe i k) := by
  cases i with
  | Lgetstack sl ofs ty dst =>
      cases sl <;> exact allReady_cons hi hk
  | Lsetstack src sl ofs ty =>
      cases sl
      · exact allReady_cons hi hk
      · exact hk
      · exact allReady_cons hi hk
  | Lop op args dst =>
      apply allReady_cons _ hk
      simp only [machInstrReady, CompCert4Lean.Backend.Stacking.transl_op, opReady_shift]
      exact hi
  | Lload chunk addr args dst =>
      apply allReady_cons _ hk
      simp only [machInstrReady, CompCert4Lean.Backend.Stacking.transl_addr, addrReady_shift]
      exact hi
  | Lstore chunk addr args src =>
      apply allReady_cons _ hk
      simp only [machInstrReady, CompCert4Lean.Backend.Stacking.transl_addr, addrReady_shift]
      exact hi
  | Lcall sig ros => exact allReady_cons hi hk
  | Ltailcall sig ros =>
      exact restore_callee_save_rec_ready cfg _ _ _ hfe (allReady_cons hi hk)
  | Lbuiltin ef args res => exact allReady_cons rfl hk
  | Llabel lbl => exact allReady_cons rfl hk
  | Lgoto lbl => exact allReady_cons rfl hk
  | Lcond cond args lbl => exact allReady_cons hi hk
  | Ljumptable arg tbl => exact allReady_cons hi hk
  | Lreturn => exact restore_callee_save_rec_ready cfg _ _ _ hfe (allReady_cons rfl hk)

theorem fold_left_ready (cfg : CompCert4Lean.Config.CompilerConfig)
    (fe : CompCert4Lean.Backend.Bounds.frame_env)
    (hfe : ∀ r ∈ fe.fe_used_callee_save,
      CompCert4Lean.X86.Conventions1.is_callee_save cfg r = true) :
    ∀ (il : List CompCert4Lean.Backend.Linear.instruction)
      (acc : List CompCert4Lean.Backend.Mach.instruction),
      (∀ i ∈ il, linearInstrReady i = true) → AllReady acc →
      AllReady (CompCert4Lean.Lib.Coqlib.list_fold_left
        (CompCert4Lean.Backend.Stacking.transl_instr cfg fe) acc il)
  | [], _, _, hacc => hacc
  | i :: il, acc, hil, hacc => by
      simp only [CompCert4Lean.Lib.Coqlib.list_fold_left]
      exact fold_left_ready cfg fe hfe il _ (fun j hj => hil j (List.mem_cons_of_mem _ hj))
        (stacking_transl_instr_ready cfg fe hfe i acc (hil i List.mem_cons_self) hacc)

/-- Stacking accepts a well-typed Linear function whose frame fits, and every
Mach instruction it produces is ready for Asmgen. -/
theorem stacking_ok (cfg : CompCert4Lean.Config.CompilerConfig)
    (f : CompCert4Lean.Backend.Linear.function)
    (hwt : CompCert4Lean.Backend.Lineartyping.wt_function cfg f = true)
    (hready : ∀ i, List.Mem i f.fn_code → linearInstrReady i = true)
    (hframe : ¬ CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.lt
      CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned
      (CompCert4Lean.X86.Stacklayout.make_env cfg
        (CompCert4Lean.Backend.Bounds.function_bounds cfg f)).fe_size) :
    ∃ tf, CompCert4Lean.Backend.Stacking.transf_function cfg f = .OK tf ∧
      ∀ m, List.Mem m tf.fn_code → machInstrReady m = true := by
  have hfe : ∀ r ∈ (CompCert4Lean.X86.Stacklayout.make_env cfg
      (CompCert4Lean.Backend.Bounds.function_bounds cfg f)).fe_used_callee_save,
      CompCert4Lean.X86.Conventions1.is_callee_save cfg r = true :=
    fun r hr => CompCert4Lean.Backend.Bounds.function_bounds_used_callee_save_prop_proof cfg f r hr
  unfold CompCert4Lean.Backend.Stacking.transf_function
  rw [if_neg (by simp [hwt])]
  split
  · rename_i hlt _
    exact absurd hlt hframe
  · refine ⟨_, rfl, ?_⟩
    simp only [CompCert4Lean.Backend.Stacking.transl_body,
      CompCert4Lean.Backend.Stacking.save_callee_save,
      CompCert4Lean.Backend.Stacking.transl_code, CompCert4Lean.Lib.Coqlib.list_fold_right]
    apply save_callee_save_rec_ready cfg _ _ _ hfe
    apply fold_left_ready cfg _ hfe _ [] _ (fun m hm => nomatch hm)
    intro i hi
    exact hready i (List.mem_reverse.mp hi)

/-! ## The allocator's obligation on LTL

Tunneling, Linearize, CleanupLabels and Debugvar copy every non-branch LTL
instruction to Linear unchanged; Linearize may negate a condition, which keeps
its operand shape. `ltlInstrReady` is therefore the Linear-level condition
(Asmgen readiness plus the `Lineartyping.wt_instr` check Stacking performs)
read on LTL instructions. `Lineartyping.wt_instr` only consults the
function's signature. -/

/-- A Linear function shell with the given signature, for `wt_instr`. -/
def sigShell (sig : signature) : CompCert4Lean.Backend.Linear.function :=
  { fn_sig := sig, fn_stacksize := .Z0, fn_code := [] }

/-- The Linear instruction Linearize emits for a non-branch LTL instruction. -/
def ltlToLinear : CompCert4Lean.Backend.LTL.instruction →
    Option CompCert4Lean.Backend.Linear.instruction
  | .Lop op args res => some (.Lop op args res)
  | .Lload chunk addr args dst => some (.Lload chunk addr args dst)
  | .Lgetstack sl ofs ty dst => some (.Lgetstack sl ofs ty dst)
  | .Lsetstack src sl ofs ty => some (.Lsetstack src sl ofs ty)
  | .Lstore chunk addr args src => some (.Lstore chunk addr args src)
  | .Lcall sig ros => some (.Lcall sig ros)
  | .Ltailcall sig ros => some (.Ltailcall sig ros)
  | .Lbuiltin ef args res => some (.Lbuiltin ef args res)
  | .Ljumptable arg _ => some (.Ljumptable arg [])
  | .Lreturn => some .Lreturn
  | .Lbranch _ | .Lcond .. => none

/-- What the allocator must guarantee for each emitted LTL instruction so that
every pass up to and including Asmgen accepts it. -/
def ltlInstrReady (cfg : CompCert4Lean.Config.CompilerConfig) (sig : signature) :
    CompCert4Lean.Backend.LTL.instruction → Bool
  | .Lcond cond args _ _ => condReady cond args
  | .Lbranch _ => true
  | i => match ltlToLinear i with
    | some li => linearInstrReady li &&
        CompCert4Lean.Backend.Lineartyping.wt_instr cfg (sigShell sig) li
    | none => true

/-- `AsmgenReady`: every instruction the allocator emitted is ready. -/
def AsmgenReady (cfg : CompCert4Lean.Config.CompilerConfig)
    (f : CompCert4Lean.Backend.LTL.function) : Bool :=
  (CompCert4Lean.Lib.Maps.PTree.elements f.fn_code).all fun (_, block) =>
    block.all (ltlInstrReady cfg f.fn_sig)

/-- The first unready instruction, for diagnostics. -/
def firstUnready (cfg : CompCert4Lean.Config.CompilerConfig)
    (f : CompCert4Lean.Backend.LTL.function) :
    Option (CompCert4Lean.Foundation.Numbers.Rocq.Coq.positive ×
      CompCert4Lean.Backend.LTL.instruction) :=
  (CompCert4Lean.Lib.Maps.PTree.elements f.fn_code).findSome? fun (pc, block) =>
    (block.find? (fun i => !ltlInstrReady cfg f.fn_sig i)).map (pc, ·)

end CompCert4Lean.Allocator.Complete.AsmgenReady
