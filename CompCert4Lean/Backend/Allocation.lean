import CompCert4Lean.Foundation.Logic
import CompCert4Lean.Foundation.Numbers
import CompCert4Lean.Foundation.Ordered
import CompCert4Lean.Foundation.RocqString
import CompCert4Lean.Common.Errors
import CompCert4Lean.Common.AST
import CompCert4Lean.Lib.Coqlib
import CompCert4Lean.Lib.Maps
import CompCert4Lean.Lib.Integers
import CompCert4Lean.Lib.Ordered
import CompCert4Lean.Lib.FSetAVLplus
import CompCert4Lean.Backend.Kildall
import CompCert4Lean.Backend.KildallWF
import CompCert4Lean.Backend.RTL
import CompCert4Lean.Backend.Locations
import CompCert4Lean.Backend.Conventions
import CompCert4Lean.Backend.RTLtyping
import CompCert4Lean.Backend.LTL
import CompCert4Lean.X86.Conventions1
import CompCert4Lean.X86_64.Archi

/-!
# Validated register allocation

Definition-bearing translation of CompCert's `backend/Allocation.v`.  The
allocator is represented by explicit proposal data; successful proposals have
no authority until the source validator accepts them.
-/

namespace CompCert4Lean.Backend.Allocation

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Logic.Support
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Kildall
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op

private abbrev CompilerConfig := CompCert4Lean.Config.CompilerConfig
private abbrev regenv := CompCert4Lean.Backend.RTLtyping.regenv
private def boolOfSumbool {P Q : Prop} : Sumbool P Q → Bool
  | .left _ => true
  | .right _ => false

private def bytesToString :
    List UInt8 → CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string
  | [] => .EmptyString
  | b :: bs => .String b (bytesToString bs)

private def invalidAllocationAtEntryText := bytesToString
  [105, 110, 118, 97, 108, 105, 100, 32, 114, 101, 103, 105, 115, 116, 101,
   114, 32, 97, 108, 108, 111, 99, 97, 116, 105, 111, 110, 32, 97, 116, 32,
   101, 110, 116, 114, 121, 32, 112, 111, 105, 110, 116]

private def allocationAnalysisDivergesText := bytesToString
  [97, 108, 108, 111, 99, 97, 116, 105, 111, 110, 32, 97, 110, 97, 108, 121,
   115, 105, 115, 32, 100, 105, 118, 101, 114, 103, 101, 115]

private def atPcText := bytesToString [65, 116, 32, 80, 67, 32]
private def unmatchedBlockText := bytesToString
  [58, 32, 117, 110, 109, 97, 116, 99, 104, 101, 100, 32, 98, 108, 111, 99, 107]
private def invalidAllocationText := bytesToString
  [58, 32, 105, 110, 118, 97, 108, 105, 100, 32, 114, 101, 103, 105, 115,
   116, 101, 114, 32, 97, 108, 108, 111, 99, 97, 116, 105, 111, 110]

/-! ## Structural checks -/

inductive move : Type where
  | MV (src dst : loc)
  | MVmakelong (src1 src2 dst : mreg)
  | MVlowlong (src dst : mreg)
  | MVhighlong (src dst : mreg)

export move (MV MVmakelong MVlowlong MVhighlong)

def moves := List move

inductive block_shape : Type where
  | BSnop (mv : moves) (s : RTL.node)
  | BSmove (src dst : reg) (mv : moves) (s : RTL.node)
  | BSmakelong (src1 src2 dst : reg) (mv : moves) (s : RTL.node)
  | BSlowlong (src dst : reg) (mv : moves) (s : RTL.node)
  | BShighlong (src dst : reg) (mv : moves) (s : RTL.node)
  | BSop (op : operation) (args : List reg) (res : reg)
      (mv1 : moves) (args' : List mreg) (res' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSopdead (op : operation) (args : List reg) (res : reg)
      (mv : moves) (s : RTL.node)
  | BSload (chunk : memory_chunk) (addr : addressing) (args : List reg)
      (dst : reg) (mv1 : moves) (args' : List mreg) (dst' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSloaddead (chunk : memory_chunk) (addr : addressing) (args : List reg)
      (dst : reg) (mv : moves) (s : RTL.node)
  | BSload2 (addr1 addr2 : addressing) (args : List reg) (dst : reg)
      (mv1 : moves) (args1' : List mreg) (dst1' : mreg)
      (mv2 : moves) (args2' : List mreg) (dst2' : mreg)
      (mv3 : moves) (s : RTL.node)
  | BSload2_1 (addr : addressing) (args : List reg) (dst : reg)
      (mv1 : moves) (args' : List mreg) (dst' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSload2_2 (addr addr' : addressing) (args : List reg) (dst : reg)
      (mv1 : moves) (args' : List mreg) (dst' : mreg)
      (mv2 : moves) (s : RTL.node)
  | BSstore (chunk : memory_chunk) (addr : addressing) (args : List reg)
      (src : reg) (mv1 : moves) (args' : List mreg) (src' : mreg)
      (s : RTL.node)
  | BSstore2 (addr1 addr2 : addressing) (args : List reg) (src : reg)
      (mv1 : moves) (args1' : List mreg) (src1' : mreg)
      (mv2 : moves) (args2' : List mreg) (src2' : mreg)
      (s : RTL.node)
  | BScall (sg : signature) (ros : Sum reg ident) (args : List reg)
      (res : reg) (mv1 : moves) (ros' : Sum mreg ident)
      (mv2 : moves) (s : RTL.node)
  | BStailcall (sg : signature) (ros : Sum reg ident) (args : List reg)
      (mv1 : moves) (ros' : Sum mreg ident)
  | BSbuiltin (ef : external_function) (args : List (builtin_arg reg))
      (res : builtin_res reg) (mv1 : moves)
      (args' : List (builtin_arg loc)) (res' : builtin_res mreg)
      (mv2 : moves) (s : RTL.node)
  | BScond (cond : condition) (args : List reg) (mv : moves)
      (args' : List mreg) (s1 s2 : RTL.node)
  | BSjumptable (arg : reg) (mv : moves) (arg' : mreg)
      (tbl : List RTL.node)
  | BSreturn (arg : Option reg) (mv : moves)

export block_shape
  (BSnop BSmove BSmakelong BSlowlong BShighlong BSop BSopdead BSload
   BSloaddead BSload2 BSload2_1 BSload2_2 BSstore BSstore2 BScall BStailcall
   BSbuiltin BScond BSjumptable BSreturn)

inductive operation_kind {A : Type} : operation → List A → Type where
  | operation_Omove (arg : A) : operation_kind Omove [arg]
  | operation_Omakelong (arg1 arg2 : A) : operation_kind Omakelong [arg1, arg2]
  | operation_Olowlong (arg : A) : operation_kind Olowlong [arg]
  | operation_Ohighlong (arg : A) : operation_kind Ohighlong [arg]
  | operation_other (op : operation) (args : List A) : operation_kind op args

export operation_kind
  (operation_Omove operation_Omakelong operation_Olowlong operation_Ohighlong
   operation_other)

def classify_operation {A : Type} (op : operation) (args : List A) :
    operation_kind op args :=
  match op, args with
  | .Omove, [arg] => .operation_Omove arg
  | .Omakelong, [arg1, arg2] => .operation_Omakelong arg1 arg2
  | .Olowlong, [arg] => .operation_Olowlong arg
  | .Ohighlong, [arg] => .operation_Ohighlong arg
  | op, args => .operation_other op args

def extract_moves (accu : moves) : LTL.bblock → moves × LTL.bblock
  | LTL.Lgetstack sl ofs ty dst :: b' =>
      extract_moves (MV (S sl ofs ty) (R dst) :: accu) b'
  | LTL.Lsetstack src sl ofs ty :: b' =>
      extract_moves (MV (R src) (S sl ofs ty) :: accu) b'
  | b@(LTL.Lop op args res :: b') =>
      match is_move_operation op args with
      | some arg => extract_moves (MV (R arg) (R res) :: accu) b'
      | none => (accu.reverse, b)
  | b => (accu.reverse, b)

def extract_moves_ext (accu : moves) : LTL.bblock → moves × LTL.bblock
  | LTL.Lgetstack sl ofs ty dst :: b' =>
      extract_moves_ext (MV (S sl ofs ty) (R dst) :: accu) b'
  | LTL.Lsetstack src sl ofs ty :: b' =>
      extract_moves_ext (MV (R src) (S sl ofs ty) :: accu) b'
  | b@(LTL.Lop op args res :: b') =>
      match classify_operation op args with
      | .operation_Omove arg =>
          extract_moves_ext (MV (R arg) (R res) :: accu) b'
      | .operation_Omakelong arg1 arg2 =>
          extract_moves_ext (MVmakelong arg1 arg2 res :: accu) b'
      | .operation_Olowlong arg =>
          extract_moves_ext (MVlowlong arg res :: accu) b'
      | .operation_Ohighlong arg =>
          extract_moves_ext (MVhighlong arg res :: accu) b'
      | .operation_other _ _ => (accu.reverse, b)
  | b => (accu.reverse, b)

def check_succ (s : RTL.node) : LTL.bblock → Bool
  | LTL.Lbranch s' :: _ => boolOfSumbool (peq s s')
  | _ => false

def pair_Iop_block (op : operation) (args : List reg) (res : reg)
    (s : RTL.node) (b : LTL.bblock) : Option block_shape :=
  let (mv1, b1) := extract_moves [] b
  match b1 with
  | LTL.Lop op' args' res' :: b2 =>
      let (mv2, b3) := extract_moves [] b2
      if boolOfSumbool (eq_operation op op') && check_succ s b3 then
        some (BSop op args res mv1 args' res' mv2 s)
      else none
  | _ =>
      if check_succ s b1 then some (BSopdead op args res mv1 s) else none

def pair_instr_block (i : RTL.instruction) (b : LTL.bblock) :
    Option block_shape :=
  match i with
  | RTL.Inop s =>
      let (mv, b1) := extract_moves [] b
      if check_succ s b1 then some (BSnop mv s) else none
  | RTL.Iop op args res s =>
      match classify_operation op args with
      | .operation_Omove arg =>
          let (mv, b1) := extract_moves [] b
          if check_succ s b1 then some (BSmove arg res mv s) else none
      | .operation_Omakelong arg1 arg2 =>
          if CompCert4Lean.X86_64.Archi.splitlong then
            let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (BSmakelong arg1 arg2 res mv s) else none
          else pair_Iop_block Omakelong [arg1, arg2] res s b
      | .operation_Olowlong arg =>
          if CompCert4Lean.X86_64.Archi.splitlong then
            let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (BSlowlong arg res mv s) else none
          else pair_Iop_block Olowlong [arg] res s b
      | .operation_Ohighlong arg =>
          if CompCert4Lean.X86_64.Archi.splitlong then
            let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (BShighlong arg res mv s) else none
          else pair_Iop_block Ohighlong [arg] res s b
      | .operation_other op' args' => pair_Iop_block op' args' res s b
  | RTL.Iload chunk addr args dst s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | LTL.Lload chunk' addr' args' dst' :: b2 =>
          if boolOfSumbool (chunk_eq chunk Mint64) &&
              CompCert4Lean.X86_64.Archi.splitlong then
            if !boolOfSumbool (chunk_eq chunk' Mint32) then none else
            let (mv2, b3) := extract_moves [] b2
            match b3 with
            | LTL.Lload chunk'' addr'' args'' dst'' :: b4 =>
                let (mv3, b5) := extract_moves [] b4
                if boolOfSumbool (chunk_eq chunk'' Mint32) &&
                    boolOfSumbool (eq_addressing addr addr') &&
                    boolOfSumbool (option_eq eq_addressing
                      (offset_addressing addr (ZArith.BinInt.Z.of_nat 4))
                      (some addr'')) && check_succ s b5 then
                  some (BSload2 addr addr'' args dst mv1 args' dst' mv2
                    args'' dst'' mv3 s)
                else none
            | _ =>
                if !check_succ s b3 then none
                else if boolOfSumbool (eq_addressing addr addr') then
                  some (BSload2_1 addr args dst mv1 args' dst' mv2 s)
                else if boolOfSumbool (option_eq eq_addressing
                    (offset_addressing addr (ZArith.BinInt.Z.of_nat 4))
                    (some addr')) then
                  some (BSload2_2 addr addr' args dst mv1 args' dst' mv2 s)
                else none
          else
            let (mv2, b3) := extract_moves [] b2
            if boolOfSumbool (chunk_eq chunk chunk') &&
                boolOfSumbool (eq_addressing addr addr') && check_succ s b3 then
              some (BSload chunk addr args dst mv1 args' dst' mv2 s)
            else none
      | _ =>
          if check_succ s b1 then some (BSloaddead chunk addr args dst mv1 s)
          else none
  | RTL.Istore chunk addr args src s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | LTL.Lstore chunk' addr' args' src' :: b2 =>
          if boolOfSumbool (chunk_eq chunk Mint64) &&
              CompCert4Lean.X86_64.Archi.splitlong then
            let (mv2, b3) := extract_moves [] b2
            match b3 with
            | LTL.Lstore chunk'' addr'' args'' src'' :: b4 =>
                if boolOfSumbool (chunk_eq chunk' Mint32) &&
                    boolOfSumbool (chunk_eq chunk'' Mint32) &&
                    boolOfSumbool (eq_addressing addr addr') &&
                    boolOfSumbool (option_eq eq_addressing
                      (offset_addressing addr (ZArith.BinInt.Z.of_nat 4))
                      (some addr'')) && check_succ s b4 then
                  some (BSstore2 addr addr'' args src mv1 args' src' mv2
                    args'' src'' s)
                else none
            | _ => none
          else if boolOfSumbool (chunk_eq chunk chunk') &&
              boolOfSumbool (eq_addressing addr addr') && check_succ s b2 then
            some (BSstore chunk addr args src mv1 args' src' s)
          else none
      | _ => none
  | RTL.Icall sg ros args res s =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | LTL.Lcall sg' ros' :: b2 =>
          let (mv2, b3) := extract_moves_ext [] b2
          if boolOfSumbool (signature_eq sg sg') && check_succ s b3 then
            some (BScall sg ros args res mv1 ros' mv2 s)
          else none
      | _ => none
  | RTL.Itailcall sg ros args =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | LTL.Ltailcall sg' ros' :: _ =>
          if boolOfSumbool (signature_eq sg sg') then
            some (BStailcall sg ros args mv1 ros')
          else none
      | _ => none
  | RTL.Ibuiltin ef args res s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | LTL.Lbuiltin ef' args' res' :: b2 =>
          let (mv2, b3) := extract_moves [] b2
          if boolOfSumbool (external_function_eq ef ef') && check_succ s b3 then
            some (BSbuiltin ef args res mv1 args' res' mv2 s)
          else none
      | _ => none
  | RTL.Icond cond args s1 s2 =>
      let (mv, b1) := extract_moves [] b
      match b1 with
      | LTL.Lcond cond' args' s1' s2' :: _ =>
          if boolOfSumbool (eq_condition cond cond') &&
              boolOfSumbool (peq s1 s1') && boolOfSumbool (peq s2 s2') then
            some (BScond cond args mv args' s1 s2)
          else none
      | _ => none
  | RTL.Ijumptable arg tbl =>
      let (mv, b1) := extract_moves [] b
      match b1 with
      | LTL.Ljumptable arg' tbl' :: _ =>
          if boolOfSumbool (CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.list_eq_dec
              peq tbl tbl') then some (BSjumptable arg mv arg' tbl) else none
      | _ => none
  | RTL.Ireturn arg =>
      let (mv, b1) := extract_moves_ext [] b
      match b1 with
      | LTL.Lreturn :: _ => some (BSreturn arg mv)
      | _ => none

def pair_codes (f1 : RTL.function) (f2 : LTL.function) : PTree.t block_shape :=
  PTree.combine
    (fun oi ob =>
      match oi, ob with
      | some i, some b => pair_instr_block i b
      | _, _ => none)
    f1.fn_code f2.fn_code

def pair_entrypoints (f1 : RTL.function) (f2 : LTL.function) : Option moves :=
  match PTree.get f2.fn_entrypoint f2.fn_code with
  | none => none
  | some b =>
      let (mv, b1) := extract_moves_ext [] b
      if check_succ f1.fn_entrypoint b1 then some mv else none

/-! ## Equation sets -/

inductive equation_kind : Type where
  | Full
  | Low
  | High
deriving DecidableEq

export equation_kind (Full Low High)

private def mregDecEq : DecidableEq mreg := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

private def slotDecEq : DecidableEq slot := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

private def locDecEq : DecidableEq loc
  | .R r1, .R r2 =>
      match mregDecEq r1 r2 with
      | .isTrue h => .isTrue (congrArg R h)
      | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .R _, .S _ _ _ => .isFalse (by intro h; cases h)
  | .S _ _ _, .R _ => .isFalse (by intro h; cases h)
  | .S s1 d1 t1, .S s2 d2 t2 =>
      match slotDecEq s1 s2 with
      | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
      | .isTrue hs =>
          match (inferInstance : Decidable (d1 = d2)) with
          | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
          | .isTrue hd =>
              match (inferInstance : Decidable (t1 = t2)) with
              | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
              | .isTrue ht => .isTrue (by subst s2; subst d2; subst t2; rfl)

private instance : DecidableEq mreg := mregDecEq
private instance : DecidableEq slot := slotDecEq
private instance : DecidableEq loc := locDecEq

structure equation : Type where
  ekind : equation_kind
  ereg : reg
  eloc : loc
deriving DecidableEq

export equation (ekind ereg eloc)

namespace IndexedEqKind

abbrev t := equation_kind

def index : t → positive
  | .Full => PArith.BinPos.Pos.of_nat 1
  | .Low => PArith.BinPos.Pos.of_nat 2
  | .High => PArith.BinPos.Pos.of_nat 3

theorem index_inj (x y : t) : index x = index y → x = y := by
  cases x <;> cases y <;> decide

def eq (x y : t) : Sumbool (x = y) (x ≠ y) := by
  exact match (inferInstance : Decidable (x = y)) with
    | .isTrue h => .left h
    | .isFalse h => .right h

end IndexedEqKind

namespace OrderedEqKind

abbrev t := equation_kind
def eq (x y : t) : Prop := x = y
def lt (x y : t) : Prop := Plt (IndexedEqKind.index x) (IndexedEqKind.index y)

theorem eq_refl (x : t) : eq x x := rfl

theorem eq_sym (x y : t) : eq x y → eq y x := Eq.symm

theorem eq_trans (x y z : t) : eq x y → eq y z → eq x z := Eq.trans

theorem lt_trans (x y z : t) : lt x y → lt y z → lt x z := Nat.lt_trans

theorem lt_not_eq (x y : t) (hlt : lt x y) : ¬ eq x y := by
  intro hxy
  subst y
  exact Nat.lt_irrefl _ hlt

def compare (x y : t) :
    CompCert4Lean.Foundation.Ordered.Rocq.Coq.Structures.OrderedType.Compare
      lt eq x y := by
  cases x <;> cases y
  · exact .EQ rfl
  · exact .LT (by
      unfold lt IndexedEqKind.index CompCert4Lean.Lib.Coqlib.Plt
        PArith.BinPos.Pos.lt
      decide)
  · exact .LT (by
      unfold lt IndexedEqKind.index CompCert4Lean.Lib.Coqlib.Plt
        PArith.BinPos.Pos.lt
      decide)
  · exact .GT (by
      unfold lt IndexedEqKind.index CompCert4Lean.Lib.Coqlib.Plt
        PArith.BinPos.Pos.lt
      decide)
  · exact .EQ rfl
  · exact .LT (by
      unfold lt IndexedEqKind.index CompCert4Lean.Lib.Coqlib.Plt
        PArith.BinPos.Pos.lt
      decide)
  · exact .GT (by
      unfold lt IndexedEqKind.index CompCert4Lean.Lib.Coqlib.Plt
        PArith.BinPos.Pos.lt
      decide)
  · exact .GT (by
      unfold lt IndexedEqKind.index CompCert4Lean.Lib.Coqlib.Plt
        PArith.BinPos.Pos.lt
      decide)
  · exact .EQ rfl

def eq_dec := IndexedEqKind.eq

def OrderedEqKind :
    CompCert4Lean.Foundation.Ordered.Rocq.Coq.Structures.OrderedType.OrderedType where
  t := t
  eq := eq
  lt := lt
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  lt_trans := lt_trans
  lt_not_eq := lt_not_eq
  compare := compare
  eq_dec := eq_dec

end OrderedEqKind

private theorem positiveLtTrans {x y z : positive} :
    Plt x y → Plt y z → Plt x z :=
  Nat.lt_trans

private theorem positiveLtIrrefl (x : positive) : ¬ Plt x x :=
  Nat.lt_irrefl _

private theorem orderedSlotLtTrans (x y z : slot) :
    Locations.OrderedSlot.lt x y → Locations.OrderedSlot.lt y z →
      Locations.OrderedSlot.lt x z := by
  cases x <;> cases y <;> cases z <;>
    simp_all [Locations.OrderedSlot.lt, Plt, PArith.BinPos.Pos.lt] <;> omega

private theorem orderedSlotLtIrrefl (x : slot) :
    ¬ Locations.OrderedSlot.lt x x := by
  cases x <;> simp [Locations.OrderedSlot.lt, Plt, PArith.BinPos.Pos.lt]

private theorem orderedTypLtTrans (x y z : typ) :
    Locations.OrderedTyp.lt x y → Locations.OrderedTyp.lt y z →
      Locations.OrderedTyp.lt x z := by
  cases x <;> cases y <;> cases z <;>
    simp_all [Locations.OrderedTyp.lt, Plt, PArith.BinPos.Pos.lt] <;> omega

private theorem orderedTypLtIrrefl (x : typ) :
    ¬ Locations.OrderedTyp.lt x x := by
  cases x <;> simp [Locations.OrderedTyp.lt, Plt, PArith.BinPos.Pos.lt]

private theorem orderedLocLtTrans (x y z : loc) :
    Locations.OrderedLoc.lt x y → Locations.OrderedLoc.lt y z →
      Locations.OrderedLoc.lt x z := by
  intro hxy hyz
  cases x with
  | R rx =>
      cases y with
      | R ry =>
          cases z with
          | R rz => exact positiveLtTrans hxy hyz
          | S _ _ _ => trivial
      | S _ _ _ =>
          cases z with
          | R _ => contradiction
          | S _ _ _ => trivial
  | S sx ox tx =>
      cases y with
      | R _ => contradiction
      | S sy oy ty =>
          cases z with
          | R _ => contradiction
          | S sz oz tz =>
              rcases hxy with hsxy | ⟨hesxy, hoxy | ⟨heoxy, htxy⟩⟩
              · rcases hyz with hsyz | ⟨hesyz, _⟩
                · exact Or.inl (orderedSlotLtTrans _ _ _ hsxy hsyz)
                · exact Or.inl (by simpa [hesyz] using hsxy)
              · rcases hyz with hsyz | ⟨hesyz, hosyz | ⟨heoyz, _⟩⟩
                · exact Or.inl (by simpa [hesxy] using hsyz)
                · exact Or.inr ⟨hesxy.trans hesyz, Or.inl (Int.lt_trans hoxy hosyz)⟩
                · exact Or.inr ⟨hesxy.trans hesyz, Or.inl (by
                    simpa [heoyz] using hoxy)⟩
              · rcases hyz with hsyz | ⟨hesyz, hosyz | ⟨heoyz, htyz⟩⟩
                · exact Or.inl (by simpa [hesxy] using hsyz)
                · exact Or.inr ⟨hesxy.trans hesyz, Or.inl (by
                    simpa [heoxy] using hosyz)⟩
                · exact Or.inr ⟨hesxy.trans hesyz, Or.inr
                    ⟨heoxy.trans heoyz, orderedTypLtTrans _ _ _ htxy htyz⟩⟩

private theorem orderedLocLtIrrefl (x : loc) :
    ¬ Locations.OrderedLoc.lt x x := by
  intro h
  cases x with
  | R r =>
      exact positiveLtIrrefl
        (CompCert4Lean.X86.Machregs.IndexedMreg.index r) h
  | S s o t =>
      rcases h with hs | ⟨_, ho | ⟨_, ht⟩⟩
      · exact orderedSlotLtIrrefl s hs
      · exact Int.lt_irrefl _ ho
      · exact orderedTypLtIrrefl t ht

namespace OrderedEquation

abbrev t := equation
def eq (x y : t) : Prop := x = y
def lt (x y : t) : Prop :=
  Plt x.ereg y.ereg ∨
    (x.ereg = y.ereg ∧
      (Locations.OrderedLoc.lt x.eloc y.eloc ∨
        (x.eloc = y.eloc ∧ OrderedEqKind.lt x.ekind y.ekind)))

theorem eq_refl (x : t) : eq x x := rfl

theorem eq_sym (x y : t) : eq x y → eq y x := Eq.symm

theorem eq_trans (x y z : t) : eq x y → eq y z → eq x z := Eq.trans

theorem lt_trans (x y z : t) (hxy : lt x y) (hyz : lt y z) : lt x z := by
  rcases hxy with hrxy | ⟨herxy, hlxy | ⟨helxy, hkxy⟩⟩
  · rcases hyz with hryz | ⟨heryz, _⟩
    · exact Or.inl (positiveLtTrans hrxy hryz)
    · exact Or.inl (by simpa [heryz] using hrxy)
  · rcases hyz with hryz | ⟨heryz, hlryz | ⟨helryz, _⟩⟩
    · exact Or.inl (by simpa [herxy] using hryz)
    · exact Or.inr ⟨herxy.trans heryz,
        Or.inl (orderedLocLtTrans _ _ _ hlxy hlryz)⟩
    · exact Or.inr ⟨herxy.trans heryz, Or.inl (by
        simpa [helryz] using hlxy)⟩
  · rcases hyz with hryz | ⟨heryz, hlryz | ⟨helryz, hkryz⟩⟩
    · exact Or.inl (by simpa [herxy] using hryz)
    · exact Or.inr ⟨herxy.trans heryz, Or.inl (by
        simpa [helxy] using hlryz)⟩
    · exact Or.inr ⟨herxy.trans heryz, Or.inr
        ⟨helxy.trans helryz, OrderedEqKind.lt_trans _ _ _ hkxy hkryz⟩⟩

theorem lt_not_eq (x y : t) (hlt : lt x y) : ¬ eq x y := by
  intro hxy
  subst y
  rcases hlt with hr | ⟨_, hl | ⟨_, hk⟩⟩
  · exact positiveLtIrrefl x.ereg hr
  · exact orderedLocLtIrrefl x.eloc hl
  · exact OrderedEqKind.lt_not_eq _ _ hk rfl

def compare (x y : t) :
    CompCert4Lean.Foundation.Ordered.Rocq.Coq.Structures.OrderedType.Compare
      lt eq x y := by
  cases CompCert4Lean.Lib.Ordered.OrderedPositive.compare x.ereg y.ereg with
  | LT hr => exact .LT (Or.inl hr)
  | GT hr => exact .GT (Or.inl hr)
  | EQ her =>
      cases Locations.OrderedLoc.compare x.eloc y.eloc with
      | LT hl => exact .LT (Or.inr ⟨her, Or.inl hl⟩)
      | GT hl => exact .GT (Or.inr ⟨her.symm, Or.inl hl⟩)
      | EQ hel =>
          cases OrderedEqKind.compare x.ekind y.ekind with
          | LT hk => exact .LT (Or.inr ⟨her, Or.inr ⟨hel, hk⟩⟩)
          | GT hk => exact .GT (Or.inr ⟨her.symm, Or.inr ⟨hel.symm, hk⟩⟩)
          | EQ hek =>
              cases x
              cases y
              subst_vars
              exact .EQ rfl

def eq_dec (x y : t) : Sumbool (x = y) (x ≠ y) := by
  exact match (inferInstance : Decidable (x = y)) with
    | .isTrue h => .left h
    | .isFalse h => .right h

def OrderedEquation :
    CompCert4Lean.Foundation.Ordered.Rocq.Coq.Structures.OrderedType.OrderedType where
  t := t
  eq := eq
  lt := lt
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  lt_trans := lt_trans
  lt_not_eq := lt_not_eq
  compare := compare
  eq_dec := eq_dec

end OrderedEquation

namespace «OrderedEquation'»

abbrev t := equation
def eq (x y : t) : Prop := x = y
def lt (x y : t) : Prop :=
  Locations.OrderedLoc.lt x.eloc y.eloc ∨
    (x.eloc = y.eloc ∧
      (Plt x.ereg y.ereg ∨
        (x.ereg = y.ereg ∧ OrderedEqKind.lt x.ekind y.ekind)))

theorem eq_refl (x : t) : eq x x := rfl

theorem eq_sym (x y : t) : eq x y → eq y x := Eq.symm

theorem eq_trans (x y z : t) : eq x y → eq y z → eq x z := Eq.trans

theorem lt_trans (x y z : t) (hxy : lt x y) (hyz : lt y z) : lt x z := by
  rcases hxy with hlxy | ⟨helxy, hrxy | ⟨herxy, hkxy⟩⟩
  · rcases hyz with hlryz | ⟨helryz, _⟩
    · exact Or.inl (orderedLocLtTrans _ _ _ hlxy hlryz)
    · exact Or.inl (by simpa [helryz] using hlxy)
  · rcases hyz with hlryz | ⟨helryz, hryz | ⟨heryz, _⟩⟩
    · exact Or.inl (by simpa [helxy] using hlryz)
    · exact Or.inr ⟨helxy.trans helryz,
        Or.inl (positiveLtTrans hrxy hryz)⟩
    · exact Or.inr ⟨helxy.trans helryz, Or.inl (by
        simpa [heryz] using hrxy)⟩
  · rcases hyz with hlryz | ⟨helryz, hryz | ⟨heryz, hkryz⟩⟩
    · exact Or.inl (by simpa [helxy] using hlryz)
    · exact Or.inr ⟨helxy.trans helryz, Or.inl (by
        simpa [herxy] using hryz)⟩
    · exact Or.inr ⟨helxy.trans helryz, Or.inr
        ⟨herxy.trans heryz, OrderedEqKind.lt_trans _ _ _ hkxy hkryz⟩⟩

theorem lt_not_eq (x y : t) (hlt : lt x y) : ¬ eq x y := by
  intro hxy
  subst y
  rcases hlt with hl | ⟨_, hr | ⟨_, hk⟩⟩
  · exact orderedLocLtIrrefl x.eloc hl
  · exact positiveLtIrrefl x.ereg hr
  · exact OrderedEqKind.lt_not_eq _ _ hk rfl

def compare (x y : t) :
    CompCert4Lean.Foundation.Ordered.Rocq.Coq.Structures.OrderedType.Compare
      lt eq x y := by
  cases Locations.OrderedLoc.compare x.eloc y.eloc with
  | LT hl => exact .LT (Or.inl hl)
  | GT hl => exact .GT (Or.inl hl)
  | EQ hel =>
      cases CompCert4Lean.Lib.Ordered.OrderedPositive.compare x.ereg y.ereg with
      | LT hr => exact .LT (Or.inr ⟨hel, Or.inl hr⟩)
      | GT hr => exact .GT (Or.inr ⟨hel.symm, Or.inl hr⟩)
      | EQ her =>
          cases OrderedEqKind.compare x.ekind y.ekind with
          | LT hk => exact .LT (Or.inr ⟨hel, Or.inr ⟨her, hk⟩⟩)
          | GT hk => exact .GT (Or.inr ⟨hel.symm, Or.inr ⟨her.symm, hk⟩⟩)
          | EQ hek =>
              cases x
              cases y
              subst_vars
              exact .EQ rfl

def eq_dec := OrderedEquation.eq_dec

def OrderedEquation' :
    CompCert4Lean.Foundation.Ordered.Rocq.Coq.Structures.OrderedType.OrderedType where
  t := t
  eq := eq
  lt := lt
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  lt_trans := lt_trans
  lt_not_eq := lt_not_eq
  compare := compare
  eq_dec := eq_dec

end «OrderedEquation'»

/-! ## The two source `FSetAVLplus.Make` applications -/

open CompCert4Lean.Lib.FSetAVLplus

namespace EqSet

abbrev E := OrderedEquation.OrderedEquation
abbrev «X'» := E
abbrev MSet := Make.MSet E
abbrev Raw : Type := Make.Raw.tree E
abbrev EqSet : Type := Make.t E
abbrev t := Make.t E
abbrev elt := Make.elt E

namespace MSet

abbrev Mkt := @Make.MSet.Mkt E
abbrev this := @Make.MSet.this E
abbrev is_ok := @Make.MSet.is_ok E

end MSet

namespace Raw

abbrev tree := Make.Raw.tree E
abbrev t := tree
abbrev IsOk (s : tree) : Prop := Make.Raw.IsOk s
abbrev Ok (s : tree) : Prop := Make.Raw.Ok s
abbrev Leaf : tree := Make.Raw.Leaf
abbrev Node := @Make.Raw.Node E
abbrev empty : tree := Make.Raw.empty
abbrev singleton := @Make.Raw.singleton E
export CompCert4Lean.Lib.FSetAVLplus.Make.Raw
  (is_empty mem min_elt max_elt choose fold elements_aux elements
   rev_elements_aux rev_elements cardinal maxdepth mindepth for_all exists_
   compare equal subset subsetl subsetr ltb_tree gtb_tree isok In InT IsRoot
   InLeft InRight Equal Subset Empty For_all Exists lt_tree gt_tree bst InA
   NoDupA Sorted RespectsEq enumeration End More cons compare_more compare_cont
   compare_end flatten_e eq lt CompSpec CompareSpec CompEq CompLt CompGt Cmp
   height create assert_false bal add join remove_min merge remove concat triple
   split inter diff union filter partition singleton_spec create_spec create_bst
   singleton_bst bal_spec bal_bst add_spec add_bst join_spec join_bst
   remove_min_spec remove_min_bst_gt remove_min_bst remove_min_ok
   remove_min_gt_tree merge_spec merge_bst concat_spec concat_bst remove_spec
   remove_bst split_left_spec split_right_spec split_in_spec split_bst
   split_membership_spec union_spec union_bst inter_spec_bst inter_spec inter_bst
   diff_spec_bst diff_spec diff_bst filter_weak_spec filter_spec filter_bst
   partition_fst partition_snd partition_bst ltb_tree_iff gtb_tree_iff isok_iff
   In_1 In_node_iff In_leaf_iff lt_leaf gt_leaf lt_tree_node gt_tree_node
   lt_tree_not_in gt_tree_not_in lt_tree_trans gt_tree_trans empty_spec empty_ok
   is_empty_spec mem_spec min_elt_spec1 min_elt_spec2 min_elt_spec3
   max_elt_spec1 max_elt_spec2 max_elt_spec3 choose_spec1 choose_spec2
   choose_spec3 elements_spec1' elements_spec1 elements_spec2' elements_spec2
   elements_spec2w elements_aux_cardinal elements_cardinal cardinal_spec
   elements_app elements_node rev_elements_app rev_elements_node rev_elements_rev
   sorted_app_inv elements_sort_ok for_all_spec exists_spec fold_spec' fold_spec
   subsetl_spec subsetr_spec subset_spec eq_Leq eq_equiv lt_strorder lt_compat
   flatten_e_elements cons_1 compare_end_Cmp compare_more_Cmp compare_cont_Cmp
   compare_Cmp compare_spec equal_spec mindepth_maxdepth maxdepth_cardinal
   mindepth_cardinal maxdepth_log_cardinal mindepth_log_cardinal join_ok
   concat_ok)

end Raw

abbrev In := @Make.In E
abbrev Equal := @Make.Equal E
abbrev Subset := @Make.Subset E
abbrev Empty := @Make.Empty E
abbrev For_all := @Make.For_all E
abbrev Exists := @Make.Exists E
abbrev eq := @Make.eq E
abbrev lt := @Make.lt E
abbrev empty : t := Make.empty
abbrev is_empty := @Make.is_empty E
abbrev mem := @Make.mem E
abbrev add := @Make.add E
abbrev singleton := @Make.singleton E
abbrev remove := @Make.remove E
abbrev union := @Make.union E
abbrev inter := @Make.inter E
abbrev diff := @Make.diff E
abbrev equal := @Make.equal E
abbrev subset := @Make.subset E
abbrev fold := @Make.fold E
abbrev for_all := @Make.for_all E
abbrev exists_ := @Make.exists_ E
abbrev filter := @Make.filter E
abbrev partition := @Make.partition E
abbrev cardinal := @Make.cardinal E
abbrev elements := @Make.elements E
abbrev choose := @Make.choose E
abbrev min_elt := @Make.min_elt E
abbrev max_elt := @Make.max_elt E
abbrev eq_dec := @Make.eq_dec E
abbrev compare := @Make.compare E
abbrev In_1 := @Make.In_1 E
abbrev eq_refl := @Make.eq_refl E
abbrev eq_sym := @Make.eq_sym E
abbrev eq_trans := @Make.eq_trans E
abbrev mem_1 := @Make.mem_1 E
abbrev mem_2 := @Make.mem_2 E
abbrev equal_1 := @Make.equal_1 E
abbrev equal_2 := @Make.equal_2 E
abbrev subset_1 := @Make.subset_1 E
abbrev subset_2 := @Make.subset_2 E
abbrev empty_1 := @Make.empty_1 E
abbrev is_empty_1 := @Make.is_empty_1 E
abbrev is_empty_2 := @Make.is_empty_2 E
abbrev add_1 := @Make.add_1 E
abbrev add_2 := @Make.add_2 E
abbrev add_3 := @Make.add_3 E
abbrev remove_1 := @Make.remove_1 E
abbrev remove_2 := @Make.remove_2 E
abbrev remove_3 := @Make.remove_3 E
abbrev singleton_1 := @Make.singleton_1 E
abbrev singleton_2 := @Make.singleton_2 E
abbrev union_1 := @Make.union_1 E
abbrev union_2 := @Make.union_2 E
abbrev union_3 := @Make.union_3 E
abbrev inter_1 := @Make.inter_1 E
abbrev inter_2 := @Make.inter_2 E
abbrev inter_3 := @Make.inter_3 E
abbrev diff_1 := @Make.diff_1 E
abbrev diff_2 := @Make.diff_2 E
abbrev diff_3 := @Make.diff_3 E
abbrev fold_1 := @Make.fold_1 E
abbrev cardinal_1 := @Make.cardinal_1 E
abbrev filter_1 := @Make.filter_1 E
abbrev filter_2 := @Make.filter_2 E
abbrev filter_3 := @Make.filter_3 E
abbrev for_all_1 := @Make.for_all_1 E
abbrev for_all_2 := @Make.for_all_2 E
abbrev exists_1 := @Make.exists_1 E
abbrev exists_2 := @Make.exists_2 E
abbrev partition_1 := @Make.partition_1 E
abbrev partition_2 := @Make.partition_2 E
abbrev elements_1 := @Make.elements_1 E
abbrev elements_2 := @Make.elements_2 E
abbrev elements_3w := @Make.elements_3w E
abbrev choose_1 := @Make.choose_1 E
abbrev choose_2 := @Make.choose_2 E
abbrev lt_trans := @Make.lt_trans E
abbrev lt_not_eq := @Make.lt_not_eq E
abbrev elements_3 := @Make.elements_3 E
abbrev min_elt_1 := @Make.min_elt_1 E
abbrev min_elt_2 := @Make.min_elt_2 E
abbrev min_elt_3 := @Make.min_elt_3 E
abbrev max_elt_1 := @Make.max_elt_1 E
abbrev max_elt_2 := @Make.max_elt_2 E
abbrev max_elt_3 := @Make.max_elt_3 E
abbrev choose_3 := @Make.choose_3 E
abbrev MF := Make.MF E
private abbrev AboveMonotone := @Make.AboveMonotone E
private abbrev BelowMonotone := @Make.BelowMonotone E
private abbrev PredCompat := @Make.PredCompat E
abbrev raw_mem_between := @Make.raw_mem_between E
abbrev mem_between := @Make.mem_between E
abbrev raw_elements_between := @Make.raw_elements_between E
abbrev elements_between := @Make.elements_between E
abbrev raw_for_all_between := @Make.raw_for_all_between E
abbrev for_all_between := @Make.for_all_between E
abbrev raw_partition_between := @Make.raw_partition_between E
abbrev partition_between := @Make.partition_between E

def raw_mem_between_1 : Prop :=
  ∀ (above below : elt → Bool) (m : Raw.tree),
    raw_mem_between above below m = true →
      ∃ x, Raw.InT x m ∧ above x = true ∧ below x = true

def raw_mem_between_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      above x = true → below x = true → raw_mem_between above below m = true

def mem_between_1 : Prop :=
  ∀ (above below : elt → Bool) (s : t),
    mem_between above below s = true →
      ∃ x, In x s ∧ above x = true ∧ below x = true

def mem_between_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t), In x s → above x = true → below x = true →
      mem_between above below s = true

def In_raw_elements_between_1 : Prop :=
  ∀ (above below : elt → Bool) (x : elt) (m : Raw.tree),
    Raw.InT x (raw_elements_between above below m) → Raw.InT x m

def raw_elements_between_ok : Prop :=
  ∀ (above below : elt → Bool) (m : Raw.tree),
    Raw.bst m → Raw.bst (raw_elements_between above below m)

def In_raw_elements_between_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree),
      Raw.InT x (raw_elements_between above below m) →
        above x = true ∧ below x = true

def In_raw_elements_between_3 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      above x = true → below x = true →
        Raw.InT x (raw_elements_between above below m)

def elements_between_iff : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t),
      In x (elements_between above below s) ↔
        In x s ∧ above x = true ∧ below x = true

def raw_for_all_between_1 : Prop :=
  ∀ (pred above below : elt → Bool),
    PredCompat pred → AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m →
      raw_for_all_between pred above below m = true → Raw.InT x m →
      above x = true → below x = true → pred x = true

def raw_for_all_between_2 : Prop :=
  ∀ (pred above below : elt → Bool) (m : Raw.tree), Raw.bst m →
    (∀ x, Raw.InT x m → above x = true → below x = true → pred x = true) →
      raw_for_all_between pred above below m = true

def for_all_between_iff : Prop :=
  ∀ (pred above below : elt → Bool),
    PredCompat pred → AboveMonotone above → BelowMonotone below →
    ∀ s : t, for_all_between pred above below s = true ↔
      ∀ x, In x s → above x = true → below x = true → pred x = true

def In_raw_partition_between_1 : Prop :=
  ∀ (above below : elt → Bool) (x : elt) (m : Raw.tree),
    Raw.InT x (raw_partition_between above below m).1 → Raw.InT x m

def In_raw_partition_between_2 : Prop :=
  ∀ (above below : elt → Bool) (x : elt) (m : Raw.tree),
    Raw.InT x (raw_partition_between above below m).2 → Raw.InT x m

def raw_partition_between_ok : Prop :=
  ∀ (above below : elt → Bool) (m : Raw.tree), Raw.bst m →
    Raw.bst (raw_partition_between above below m).1 ∧
      Raw.bst (raw_partition_between above below m).2

def In_raw_partition_between_3 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree),
      Raw.InT x (raw_partition_between above below m).1 →
        above x = true ∧ below x = true

def In_raw_partition_between_4 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m →
      Raw.InT x (raw_partition_between above below m).2 →
        above x = false ∨ below x = false

def In_raw_partition_between_5 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      above x = true → below x = true →
        Raw.InT x (raw_partition_between above below m).1

def In_raw_partition_between_6 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      (above x = false ∨ below x = false) →
        Raw.InT x (raw_partition_between above below m).2

def partition_between_iff_1 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t),
      In x (partition_between above below s).1 ↔
        In x s ∧ above x = true ∧ below x = true

def partition_between_iff_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t),
      In x (partition_between above below s).2 ↔
        In x s ∧ (above x = false ∨ below x = false)

end EqSet

namespace EqSet2

abbrev E := OrderedEquation'.OrderedEquation'
abbrev «X'» := E
abbrev MSet := Make.MSet E
abbrev Raw : Type := Make.Raw.tree E
abbrev EqSet2 : Type := Make.t E
abbrev t := Make.t E
abbrev elt := Make.elt E

namespace MSet

abbrev Mkt := @Make.MSet.Mkt E
abbrev this := @Make.MSet.this E
abbrev is_ok := @Make.MSet.is_ok E

end MSet

namespace Raw

abbrev tree := Make.Raw.tree E
abbrev t := tree
abbrev IsOk (s : tree) : Prop := Make.Raw.IsOk s
abbrev Ok (s : tree) : Prop := Make.Raw.Ok s
abbrev Leaf : tree := Make.Raw.Leaf
abbrev Node := @Make.Raw.Node E
abbrev empty : tree := Make.Raw.empty
abbrev singleton := @Make.Raw.singleton E
export CompCert4Lean.Lib.FSetAVLplus.Make.Raw
  (is_empty mem min_elt max_elt choose fold elements_aux elements
   rev_elements_aux rev_elements cardinal maxdepth mindepth for_all exists_
   compare equal subset subsetl subsetr ltb_tree gtb_tree isok In InT IsRoot
   InLeft InRight Equal Subset Empty For_all Exists lt_tree gt_tree bst InA
   NoDupA Sorted RespectsEq enumeration End More cons compare_more compare_cont
   compare_end flatten_e eq lt CompSpec CompareSpec CompEq CompLt CompGt Cmp
   height create assert_false bal add join remove_min merge remove concat triple
   split inter diff union filter partition singleton_spec create_spec create_bst
   singleton_bst bal_spec bal_bst add_spec add_bst join_spec join_bst
   remove_min_spec remove_min_bst_gt remove_min_bst remove_min_ok
   remove_min_gt_tree merge_spec merge_bst concat_spec concat_bst remove_spec
   remove_bst split_left_spec split_right_spec split_in_spec split_bst
   split_membership_spec union_spec union_bst inter_spec_bst inter_spec inter_bst
   diff_spec_bst diff_spec diff_bst filter_weak_spec filter_spec filter_bst
   partition_fst partition_snd partition_bst ltb_tree_iff gtb_tree_iff isok_iff
   In_1 In_node_iff In_leaf_iff lt_leaf gt_leaf lt_tree_node gt_tree_node
   lt_tree_not_in gt_tree_not_in lt_tree_trans gt_tree_trans empty_spec empty_ok
   is_empty_spec mem_spec min_elt_spec1 min_elt_spec2 min_elt_spec3
   max_elt_spec1 max_elt_spec2 max_elt_spec3 choose_spec1 choose_spec2
   choose_spec3 elements_spec1' elements_spec1 elements_spec2' elements_spec2
   elements_spec2w elements_aux_cardinal elements_cardinal cardinal_spec
   elements_app elements_node rev_elements_app rev_elements_node rev_elements_rev
   sorted_app_inv elements_sort_ok for_all_spec exists_spec fold_spec' fold_spec
   subsetl_spec subsetr_spec subset_spec eq_Leq eq_equiv lt_strorder lt_compat
   flatten_e_elements cons_1 compare_end_Cmp compare_more_Cmp compare_cont_Cmp
   compare_Cmp compare_spec equal_spec mindepth_maxdepth maxdepth_cardinal
   mindepth_cardinal maxdepth_log_cardinal mindepth_log_cardinal join_ok
   concat_ok)

end Raw

abbrev In := @Make.In E
abbrev Equal := @Make.Equal E
abbrev Subset := @Make.Subset E
abbrev Empty := @Make.Empty E
abbrev For_all := @Make.For_all E
abbrev Exists := @Make.Exists E
abbrev eq := @Make.eq E
abbrev lt := @Make.lt E
abbrev empty : t := Make.empty
abbrev is_empty := @Make.is_empty E
abbrev mem := @Make.mem E
abbrev add := @Make.add E
abbrev singleton := @Make.singleton E
abbrev remove := @Make.remove E
abbrev union := @Make.union E
abbrev inter := @Make.inter E
abbrev diff := @Make.diff E
abbrev equal := @Make.equal E
abbrev subset := @Make.subset E
abbrev fold := @Make.fold E
abbrev for_all := @Make.for_all E
abbrev exists_ := @Make.exists_ E
abbrev filter := @Make.filter E
abbrev partition := @Make.partition E
abbrev cardinal := @Make.cardinal E
abbrev elements := @Make.elements E
abbrev choose := @Make.choose E
abbrev min_elt := @Make.min_elt E
abbrev max_elt := @Make.max_elt E
abbrev eq_dec := @Make.eq_dec E
abbrev compare := @Make.compare E
abbrev In_1 := @Make.In_1 E
abbrev eq_refl := @Make.eq_refl E
abbrev eq_sym := @Make.eq_sym E
abbrev eq_trans := @Make.eq_trans E
abbrev mem_1 := @Make.mem_1 E
abbrev mem_2 := @Make.mem_2 E
abbrev equal_1 := @Make.equal_1 E
abbrev equal_2 := @Make.equal_2 E
abbrev subset_1 := @Make.subset_1 E
abbrev subset_2 := @Make.subset_2 E
abbrev empty_1 := @Make.empty_1 E
abbrev is_empty_1 := @Make.is_empty_1 E
abbrev is_empty_2 := @Make.is_empty_2 E
abbrev add_1 := @Make.add_1 E
abbrev add_2 := @Make.add_2 E
abbrev add_3 := @Make.add_3 E
abbrev remove_1 := @Make.remove_1 E
abbrev remove_2 := @Make.remove_2 E
abbrev remove_3 := @Make.remove_3 E
abbrev singleton_1 := @Make.singleton_1 E
abbrev singleton_2 := @Make.singleton_2 E
abbrev union_1 := @Make.union_1 E
abbrev union_2 := @Make.union_2 E
abbrev union_3 := @Make.union_3 E
abbrev inter_1 := @Make.inter_1 E
abbrev inter_2 := @Make.inter_2 E
abbrev inter_3 := @Make.inter_3 E
abbrev diff_1 := @Make.diff_1 E
abbrev diff_2 := @Make.diff_2 E
abbrev diff_3 := @Make.diff_3 E
abbrev fold_1 := @Make.fold_1 E
abbrev cardinal_1 := @Make.cardinal_1 E
abbrev filter_1 := @Make.filter_1 E
abbrev filter_2 := @Make.filter_2 E
abbrev filter_3 := @Make.filter_3 E
abbrev for_all_1 := @Make.for_all_1 E
abbrev for_all_2 := @Make.for_all_2 E
abbrev exists_1 := @Make.exists_1 E
abbrev exists_2 := @Make.exists_2 E
abbrev partition_1 := @Make.partition_1 E
abbrev partition_2 := @Make.partition_2 E
abbrev elements_1 := @Make.elements_1 E
abbrev elements_2 := @Make.elements_2 E
abbrev elements_3w := @Make.elements_3w E
abbrev choose_1 := @Make.choose_1 E
abbrev choose_2 := @Make.choose_2 E
abbrev lt_trans := @Make.lt_trans E
abbrev lt_not_eq := @Make.lt_not_eq E
abbrev elements_3 := @Make.elements_3 E
abbrev min_elt_1 := @Make.min_elt_1 E
abbrev min_elt_2 := @Make.min_elt_2 E
abbrev min_elt_3 := @Make.min_elt_3 E
abbrev max_elt_1 := @Make.max_elt_1 E
abbrev max_elt_2 := @Make.max_elt_2 E
abbrev max_elt_3 := @Make.max_elt_3 E
abbrev choose_3 := @Make.choose_3 E
abbrev MF := Make.MF E
private abbrev AboveMonotone := @Make.AboveMonotone E
private abbrev BelowMonotone := @Make.BelowMonotone E
private abbrev PredCompat := @Make.PredCompat E
abbrev raw_mem_between := @Make.raw_mem_between E
abbrev mem_between := @Make.mem_between E
abbrev raw_elements_between := @Make.raw_elements_between E
abbrev elements_between := @Make.elements_between E
abbrev raw_for_all_between := @Make.raw_for_all_between E
abbrev for_all_between := @Make.for_all_between E
abbrev raw_partition_between := @Make.raw_partition_between E
abbrev partition_between := @Make.partition_between E

def raw_mem_between_1 : Prop :=
  ∀ (above below : elt → Bool) (m : Raw.tree),
    raw_mem_between above below m = true →
      ∃ x, Raw.InT x m ∧ above x = true ∧ below x = true

def raw_mem_between_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      above x = true → below x = true → raw_mem_between above below m = true

def mem_between_1 : Prop :=
  ∀ (above below : elt → Bool) (s : t),
    mem_between above below s = true →
      ∃ x, In x s ∧ above x = true ∧ below x = true

def mem_between_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t), In x s → above x = true → below x = true →
      mem_between above below s = true

def In_raw_elements_between_1 : Prop :=
  ∀ (above below : elt → Bool) (x : elt) (m : Raw.tree),
    Raw.InT x (raw_elements_between above below m) → Raw.InT x m

def raw_elements_between_ok : Prop :=
  ∀ (above below : elt → Bool) (m : Raw.tree),
    Raw.bst m → Raw.bst (raw_elements_between above below m)

def In_raw_elements_between_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree),
      Raw.InT x (raw_elements_between above below m) →
        above x = true ∧ below x = true

def In_raw_elements_between_3 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      above x = true → below x = true →
        Raw.InT x (raw_elements_between above below m)

def elements_between_iff : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t),
      In x (elements_between above below s) ↔
        In x s ∧ above x = true ∧ below x = true

def raw_for_all_between_1 : Prop :=
  ∀ (pred above below : elt → Bool),
    PredCompat pred → AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m →
      raw_for_all_between pred above below m = true → Raw.InT x m →
      above x = true → below x = true → pred x = true

def raw_for_all_between_2 : Prop :=
  ∀ (pred above below : elt → Bool) (m : Raw.tree), Raw.bst m →
    (∀ x, Raw.InT x m → above x = true → below x = true → pred x = true) →
      raw_for_all_between pred above below m = true

def for_all_between_iff : Prop :=
  ∀ (pred above below : elt → Bool),
    PredCompat pred → AboveMonotone above → BelowMonotone below →
    ∀ s : t, for_all_between pred above below s = true ↔
      ∀ x, In x s → above x = true → below x = true → pred x = true

def In_raw_partition_between_1 : Prop :=
  ∀ (above below : elt → Bool) (x : elt) (m : Raw.tree),
    Raw.InT x (raw_partition_between above below m).1 → Raw.InT x m

def In_raw_partition_between_2 : Prop :=
  ∀ (above below : elt → Bool) (x : elt) (m : Raw.tree),
    Raw.InT x (raw_partition_between above below m).2 → Raw.InT x m

def raw_partition_between_ok : Prop :=
  ∀ (above below : elt → Bool) (m : Raw.tree), Raw.bst m →
    Raw.bst (raw_partition_between above below m).1 ∧
      Raw.bst (raw_partition_between above below m).2

def In_raw_partition_between_3 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree),
      Raw.InT x (raw_partition_between above below m).1 →
        above x = true ∧ below x = true

def In_raw_partition_between_4 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m →
      Raw.InT x (raw_partition_between above below m).2 →
        above x = false ∨ below x = false

def In_raw_partition_between_5 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      above x = true → below x = true →
        Raw.InT x (raw_partition_between above below m).1

def In_raw_partition_between_6 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (m : Raw.tree), Raw.bst m → Raw.InT x m →
      (above x = false ∨ below x = false) →
        Raw.InT x (raw_partition_between above below m).2

def partition_between_iff_1 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t),
      In x (partition_between above below s).1 ↔
        In x s ∧ above x = true ∧ below x = true

def partition_between_iff_2 : Prop :=
  ∀ (above below : elt → Bool),
    AboveMonotone above → BelowMonotone below →
    ∀ (x : elt) (s : t),
      In x (partition_between above below s).2 ↔
        In x s ∧ (above x = false ∨ below x = false)

end EqSet2

structure eqs : Type where
  eqs1 : EqSet.t
  eqs2 : EqSet2.t
  eqs_same : ∀ q, EqSet2.In q eqs2 ↔ EqSet.In q eqs1

abbrev mkeqs := eqs.mk
export eqs (eqs1 eqs2 eqs_same)

instance : Coe eqs EqSet.t := ⟨eqs.eqs1⟩

def empty_eqs : eqs :=
  mkeqs EqSet.empty EqSet2.empty (fun q => by
    constructor
    · exact fun h => False.elim (EqSet2.empty_1 q h)
    · exact fun h => False.elim (EqSet.empty_1 q h))

def add_equation (q : equation) (e : eqs) : eqs :=
  mkeqs (EqSet.add q e.eqs1) (EqSet2.add q e.eqs2) (fun q' => by
    constructor
    · intro h
      cases OrderedEquation'.eq_dec q q' with
      | left heq => exact EqSet.add_1 e.eqs1 q q' heq
      | right hne =>
          exact EqSet.add_2 e.eqs1 q q'
            ((e.eqs_same q').mp (EqSet2.add_3 e.eqs2 q q' hne h))
    · intro h
      cases OrderedEquation.eq_dec q q' with
      | left heq => exact EqSet2.add_1 e.eqs2 q q' heq
      | right hne =>
          exact EqSet2.add_2 e.eqs2 q q'
            ((e.eqs_same q').mpr (EqSet.add_3 e.eqs1 q q' hne h)))

def remove_equation (q : equation) (e : eqs) : eqs :=
  mkeqs (EqSet.remove q e.eqs1) (EqSet2.remove q e.eqs2) (fun q' => by
    constructor
    · intro h
      cases OrderedEquation'.eq_dec q q' with
      | left heq => exact False.elim (EqSet2.remove_1 e.eqs2 q q' heq h)
      | right hne =>
          exact EqSet.remove_2 e.eqs1 q q' hne
            ((e.eqs_same q').mp (EqSet2.remove_3 e.eqs2 q q' h))
    · intro h
      cases OrderedEquation.eq_dec q q' with
      | left heq => exact False.elim (EqSet.remove_1 e.eqs1 q q' heq h)
      | right hne =>
          exact EqSet2.remove_2 e.eqs2 q q' hne
            ((e.eqs_same q').mpr (EqSet.remove_3 e.eqs1 q q' h)))

def select_reg_l (r : reg) (q : equation) : Bool :=
  PArith.BinPos.Pos.leb r q.ereg

def select_reg_h (r : reg) (q : equation) : Bool :=
  PArith.BinPos.Pos.leb q.ereg r

def reg_unconstrained (r : reg) (e : eqs) : Bool :=
  !(EqSet.mem_between (select_reg_l r) (select_reg_h r) (eqs1 e))

def select_loc_l (l : loc) : equation → Bool :=
  let lb := Locations.OrderedLoc.diff_low_bound l
  fun q =>
    match Locations.OrderedLoc.compare q.eloc lb with
    | .LT _ => false
    | _ => true

def select_loc_h (l : loc) : equation → Bool :=
  let lh := Locations.OrderedLoc.diff_high_bound l
  fun q =>
    match Locations.OrderedLoc.compare q.eloc lh with
    | .GT _ => false
    | _ => true

def loc_unconstrained (l : loc) (e : eqs) : Bool :=
  !(EqSet2.mem_between (select_loc_l l) (select_loc_h l) (eqs2 e))

def reg_loc_unconstrained (r : reg) (l : loc) (e : eqs) : Bool :=
  reg_unconstrained r e && loc_unconstrained l e

def subst_reg (r1 r2 : reg) (e : eqs) : eqs :=
  EqSet.fold
    (fun q out =>
      add_equation { q with ereg := r2 } (remove_equation q out))
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e)) e

def subst_reg_kind (r1 : reg) (k1 : equation_kind) (r2 : reg)
    (k2 : equation_kind) (e : eqs) : eqs :=
  EqSet.fold
    (fun q out =>
      if boolOfSumbool (IndexedEqKind.eq q.ekind k1) then
        add_equation { ekind := k2, ereg := r2, eloc := q.eloc }
          (remove_equation q out)
      else out)
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e)) e

def subst_loc (l1 l2 : loc) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q out =>
      match out with
      | none => none
      | some current =>
          if decide (l1 = q.eloc) then
            some (add_equation { q with eloc := l2 }
              (remove_equation q current))
          else none)
    (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (some e)

def subst_loc_part (l1 l2 : loc) (k : equation_kind) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q out =>
      match out with
      | none => none
      | some current =>
          if decide (l1 = q.eloc) then
            if boolOfSumbool (IndexedEqKind.eq q.ekind k) then
              some (add_equation { ekind := Full, ereg := q.ereg, eloc := l2 }
                (remove_equation q current))
            else none
          else none)
    (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (some e)

def subst_loc_pair (l1 l2 l2' : loc) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q out =>
      match out with
      | none => none
      | some current =>
          if decide (l1 = q.eloc) then
            if boolOfSumbool (IndexedEqKind.eq q.ekind Full) then
              some (add_equation { ekind := High, ereg := q.ereg, eloc := l2 }
                (add_equation { ekind := Low, ereg := q.ereg, eloc := l2' }
                  (remove_equation q current)))
            else none
          else none)
    (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (some e)

def sel_type (k : equation_kind) (ty : typ) : typ :=
  match k with
  | .Full => ty
  | .Low | .High => Tint

def loc_type_compat (env : regenv) (l : loc) (e : eqs) : Bool :=
  EqSet2.for_all_between
    (fun q => subtype (sel_type q.ekind (env q.ereg)) (Loc.type l))
    (select_loc_l l) (select_loc_h l) (eqs2 e)

def long_type_compat (env : regenv) (l : loc) (e : eqs) : Bool :=
  EqSet2.for_all_between
    (fun q => subtype (env q.ereg) Tlong)
    (select_loc_l l) (select_loc_h l) (eqs2 e)

def add_equations : List reg → List mreg → eqs → Option eqs
  | [], [], e => some e
  | r :: rs, m :: ms, e =>
      add_equations rs ms
        (add_equation { ekind := Full, ereg := r, eloc := R m } e)
  | _, _, _ => none

def add_equations_args :
    List reg → List typ → List (rpair loc) → eqs → Option eqs
  | [], [], [], e => some e
  | r :: rs, _ty :: tys, .One l :: ls, e =>
      add_equations_args rs tys ls
        (add_equation { ekind := Full, ereg := r, eloc := l } e)
  | r :: rs, Tlong :: tys, .Twolong hi lo :: ls, e =>
      if CompCert4Lean.X86_64.Archi.ptr64 then none
      else add_equations_args rs tys ls
        (add_equation { ekind := Low, ereg := r, eloc := lo }
          (add_equation { ekind := High, ereg := r, eloc := hi } e))
  | _, _, _, _ => none

def add_equations_res (r : reg) (ty : typ) (p : rpair mreg)
    (e : eqs) : Option eqs :=
  match p, ty with
  | .One mr, _ => some (add_equation { ekind := Full, ereg := r, eloc := R mr } e)
  | .Twolong hi lo, Tlong =>
      if CompCert4Lean.X86_64.Archi.ptr64 then none
      else some (add_equation { ekind := Low, ereg := r, eloc := R lo }
        (add_equation { ekind := High, ereg := r, eloc := R hi } e))
  | _, _ => none

def remove_equations_res (r : reg) (p : rpair mreg)
    (e : eqs) : Option eqs :=
  match p with
  | .One mr => some (remove_equation { ekind := Full, ereg := r, eloc := R mr } e)
  | .Twolong hi lo =>
      if decide (lo = hi) then none
      else some (remove_equation { ekind := Low, ereg := r, eloc := R lo }
        (remove_equation { ekind := High, ereg := r, eloc := R hi } e))

def add_equation_ros (ros : Sum reg ident) (ros' : Sum mreg ident)
    (e : eqs) : Option eqs :=
  match ros, ros' with
  | .inl r, .inl mr =>
      some (add_equation { ekind := Full, ereg := r, eloc := R mr } e)
  | .inr id, .inr id' => if boolOfSumbool (ident_eq id id') then some e else none
  | _, _ => none

def add_equations_builtin_arg (env : regenv) :
    builtin_arg reg → builtin_arg loc → eqs → Option eqs
  | .BA r, .BA l, e =>
      some (add_equation { ekind := Full, ereg := r, eloc := l } e)
  | .BA r, .BA_splitlong (.BA hi) (.BA lo), e =>
      if decide (env r = Tlong) && CompCert4Lean.X86_64.Archi.splitlong then
        some (add_equation { ekind := Low, ereg := r, eloc := lo }
          (add_equation { ekind := High, ereg := r, eloc := hi } e))
      else none
  | .BA_int n, .BA_int n', e => if Int.eq n n' then some e else none
  | .BA_long n, .BA_long n', e => if Int64.eq n n' then some e else none
  | .BA_float f, .BA_float f', e =>
      if boolOfSumbool (CompCert4Lean.Lib.Floats.Float.eq_dec f f') then some e else none
  | .BA_single f, .BA_single f', e =>
      if boolOfSumbool (CompCert4Lean.Lib.Floats.Float32.eq_dec f f') then some e else none
  | .BA_loadstack chunk ofs, .BA_loadstack chunk' ofs', e =>
      if boolOfSumbool (chunk_eq chunk chunk') && Ptrofs.eq ofs ofs' then some e else none
  | .BA_addrstack ofs, .BA_addrstack ofs', e =>
      if Ptrofs.eq ofs ofs' then some e else none
  | .BA_loadglobal chunk id ofs, .BA_loadglobal chunk' id' ofs', e =>
      if boolOfSumbool (chunk_eq chunk chunk') &&
          boolOfSumbool (ident_eq id id') && Ptrofs.eq ofs ofs' then some e else none
  | .BA_addrglobal id ofs, .BA_addrglobal id' ofs', e =>
      if boolOfSumbool (ident_eq id id') && Ptrofs.eq ofs ofs' then some e else none
  | .BA_splitlong hi lo, .BA_splitlong hi' lo', e =>
      match add_equations_builtin_arg env hi hi' e with
      | none => none
      | some e1 => add_equations_builtin_arg env lo lo' e1
  | .BA_addptr a1 a2, .BA_addptr a1' a2', e =>
      match add_equations_builtin_arg env a1 a1' e with
      | none => none
      | some e1 => add_equations_builtin_arg env a2 a2' e1
  | _, _, _ => none

def add_equations_builtin_args (env : regenv) :
    List (builtin_arg reg) → List (builtin_arg loc) → eqs → Option eqs
  | [], [], e => some e
  | a :: args, a' :: args', e =>
      match add_equations_builtin_arg env a a' e with
      | none => none
      | some e1 => add_equations_builtin_args env args args' e1
  | _, _, _ => none

def add_equations_debug_args (env : regenv) :
    List (builtin_arg reg) → List (builtin_arg loc) → eqs → Option eqs
  | _, [], e => some e
  | a :: args, args'@(a' :: rest), e =>
      match add_equations_builtin_arg env a a' e with
      | none => add_equations_debug_args env args args' e
      | some e1 => add_equations_debug_args env args rest e1
  | _, _, _ => none

def remove_equations_builtin_res (env : regenv) (res : builtin_res reg)
    (res' : builtin_res mreg) (e : eqs) : Option eqs :=
  match res, res' with
  | .BR r, .BR mr =>
      some (remove_equation { ekind := Full, ereg := r, eloc := R mr } e)
  | .BR r, .BR_splitlong (.BR hi) (.BR lo) =>
      if !decide (env r = Tlong) || decide (hi = lo) then none
      else some (remove_equation { ekind := Low, ereg := r, eloc := R lo }
        (remove_equation { ekind := High, ereg := r, eloc := R hi } e))
  | .BR_none, .BR_none => some e
  | _, _ => none

def can_undef : List mreg → eqs → Bool
  | [], _ => true
  | m :: ms, e => loc_unconstrained (R m) e && can_undef ms e

def can_undef_except (l : loc) : List mreg → eqs → Bool
  | [], _ => true
  | m :: ms, e =>
      (decide (l = R m) || loc_unconstrained (R m) e) &&
        can_undef_except l ms e

def no_caller_saves (cfg : CompilerConfig) (e : eqs) : Bool :=
  EqSet.for_all
    (fun q =>
      match q.eloc with
      | .R r => CompCert4Lean.X86.Conventions1.is_callee_save cfg r
      | .S .Outgoing _ _ => false
      | .S _ _ _ => true)
    e

def compat_left (r : reg) (l : loc) (e : eqs) : Bool :=
  EqSet.for_all_between
    (fun q =>
      match q.ekind with
      | .Full => decide (l = q.eloc)
      | _ => false)
    (select_reg_l r) (select_reg_h r) (eqs1 e)

def compat_left2 (r : reg) (l1 l2 : loc) (e : eqs) : Bool :=
  EqSet.for_all_between
    (fun q =>
      match q.ekind with
      | .High => decide (l1 = q.eloc)
      | .Low => decide (l2 = q.eloc)
      | .Full => false)
    (select_reg_l r) (select_reg_h r) (eqs1 e)

def ros_compatible_tailcall (cfg : CompilerConfig) (ros : Sum mreg ident) : Bool :=
  match ros with
  | .inl r => !(CompCert4Lean.X86.Conventions1.is_callee_save cfg r)
  | .inr _ => true

def destroyed_by_move (src dst : loc) : List mreg :=
  match src, dst with
  | .S sl _ _, _ => LTL.destroyed_by_getstack sl
  | _, .S _ _ ty => destroyed_by_setstack ty
  | _, _ => destroyed_by_op Omove

def well_typed_move (env : regenv) (dst : loc) (e : eqs) : Bool :=
  match dst with
  | .R _ => true
  | .S _ _ _ => loc_type_compat env dst e

def track_moves (env : regenv) : moves → eqs → Option eqs
  | [], e => some e
  | .MV src dst :: mv, e =>
      match track_moves env mv e with
      | none => none
      | some e1 =>
          if can_undef_except dst (destroyed_by_move src dst) e1 &&
              well_typed_move env dst e1 then
            subst_loc dst src e1
          else none
  | .MVmakelong src1 src2 dst :: mv, e =>
      if CompCert4Lean.X86_64.Archi.ptr64 then none
      else match track_moves env mv e with
        | none => none
        | some e1 =>
            if long_type_compat env (R dst) e1 then
              subst_loc_pair (R dst) (R src1) (R src2) e1
            else none
  | .MVlowlong src dst :: mv, e =>
      if CompCert4Lean.X86_64.Archi.ptr64 then none
      else match track_moves env mv e with
        | none => none
        | some e1 => subst_loc_part (R dst) (R src) Low e1
  | .MVhighlong src dst :: mv, e =>
      if CompCert4Lean.X86_64.Archi.ptr64 then none
      else match track_moves env mv e with
        | none => none
        | some e1 => subst_loc_part (R dst) (R src) High e1

def transfer_use_def (args : List reg) (res : reg) (args' : List mreg)
    (res' : mreg) (undefs : List mreg) (e : eqs) : Option eqs :=
  let e1 := remove_equation { ekind := Full, ereg := res, eloc := R res' } e
  if reg_loc_unconstrained res (R res') e1 && can_undef undefs e1 then
    add_equations args args' e1
  else none

def kind_first_word : equation_kind :=
  if CompCert4Lean.X86_64.Archi.big_endian then High else Low

def kind_second_word : equation_kind :=
  if CompCert4Lean.X86_64.Archi.big_endian then Low else High

def transfer_aux (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (shape : block_shape) (e : eqs) : Option eqs :=
  match shape with
  | BSnop mv _ =>
      track_moves env mv e
  | BSmove src dst mv _ =>
      track_moves env mv (subst_reg dst src e)
  | BSmakelong src1 src2 dst mv _ =>
      let e1 := subst_reg_kind dst High src1 Full e
      let e2 := subst_reg_kind dst Low src2 Full e1
      if reg_unconstrained dst e2 then track_moves env mv e2 else none
  | BSlowlong src dst mv _ =>
      let e1 := subst_reg_kind dst Full src Low e
      if reg_unconstrained dst e1 then track_moves env mv e1 else none
  | BShighlong src dst mv _ =>
      let e1 := subst_reg_kind dst Full src High e
      if reg_unconstrained dst e1 then track_moves env mv e1 else none
  | BSop op args res mv1 args' res' mv2 _ =>
      match track_moves env mv2 e with
      | none => none
      | some e1 =>
          match transfer_use_def args res args' res' (destroyed_by_op op) e1 with
          | none => none
          | some e2 => track_moves env mv1 e2
  | BSopdead _ _ res mv _ =>
      if reg_unconstrained res e then track_moves env mv e else none
  | BSload chunk addr args dst mv1 args' dst' mv2 _ =>
      match track_moves env mv2 e with
      | none => none
      | some e1 =>
          match transfer_use_def args dst args' dst' (destroyed_by_load chunk addr) e1 with
          | none => none
          | some e2 => track_moves env mv1 e2
  | BSload2 addr addr' args dst mv1 args1' dst1' mv2 args2' dst2' mv3 _ =>
      match track_moves env mv3 e with
      | none => none
      | some e1 =>
          let e2 := remove_equation { ekind := kind_second_word, ereg := dst, eloc := R dst2' } e1
          if loc_unconstrained (R dst2') e2 &&
              can_undef (destroyed_by_load Mint32 addr') e2 then
            match add_equations args args2' e2 with
            | none => none
            | some e3 =>
                match track_moves env mv2 e3 with
                | none => none
                | some e4 =>
                    let e5 := remove_equation { ekind := kind_first_word, ereg := dst, eloc := R dst1' } e4
                    if loc_unconstrained (R dst1') e5 &&
                        can_undef (destroyed_by_load Mint32 addr) e5 &&
                        reg_unconstrained dst e5 then
                      match add_equations args args1' e5 with
                      | none => none
                      | some e6 => track_moves env mv1 e6
                    else none
          else none
  | BSload2_1 addr args dst mv1 args' dst' mv2 _ =>
      match track_moves env mv2 e with
      | none => none
      | some e1 =>
          let e2 := remove_equation { ekind := kind_first_word, ereg := dst, eloc := R dst' } e1
          if reg_loc_unconstrained dst (R dst') e2 &&
              can_undef (destroyed_by_load Mint32 addr) e2 then
            match add_equations args args' e2 with
            | none => none
            | some e3 => track_moves env mv1 e3
          else none
  | BSload2_2 addr addr' args dst mv1 args' dst' mv2 _ =>
      match track_moves env mv2 e with
      | none => none
      | some e1 =>
          let e2 := remove_equation { ekind := kind_second_word, ereg := dst, eloc := R dst' } e1
          if reg_loc_unconstrained dst (R dst') e2 &&
              can_undef (destroyed_by_load Mint32 addr') e2 then
            match add_equations args args' e2 with
            | none => none
            | some e3 => track_moves env mv1 e3
          else none
  | BSloaddead _ _ _ dst mv _ =>
      if reg_unconstrained dst e then track_moves env mv e else none
  | BSstore chunk addr args src mv args' src' _ =>
      if can_undef (destroyed_by_store chunk addr) e then
        match add_equations (src :: args) (src' :: args') e with
        | none => none
        | some e1 => track_moves env mv e1
      else none
  | BSstore2 addr addr' args src mv1 args1' src1' mv2 args2' src2' _ =>
      if can_undef (destroyed_by_store Mint32 addr') e then
        match add_equations args args2'
            (add_equation { ekind := kind_second_word, ereg := src, eloc := R src2' } e) with
        | none => none
        | some e1 =>
            match track_moves env mv2 e1 with
            | none => none
            | some e2 =>
                if can_undef (destroyed_by_store Mint32 addr) e2 then
                  match add_equations args args1'
                      (add_equation { ekind := kind_first_word, ereg := src, eloc := R src1' } e2) with
                  | none => none
                  | some e3 => track_moves env mv1 e3
                else none
      else none
  | BScall sg ros args res mv1 ros' mv2 _ =>
      let args' := CompCert4Lean.X86.Conventions1.loc_arguments cfg sg
      let res' := CompCert4Lean.X86.Conventions1.loc_result sg
      match track_moves env mv2 e with
      | none => none
      | some e1 =>
          match remove_equations_res res res' e1 with
          | none => none
          | some e2 =>
              let resultRegs := regs_of_rpair res'
              let resultOk := resultRegs.all (fun l => reg_loc_unconstrained res (R l) e2)
              if resultOk && no_caller_saves cfg e2 then
                match add_equation_ros ros ros' e2 with
                | none => none
                | some e3 =>
                    match add_equations_args args (proj_sig_args sg) args' e3 with
                    | none => none
                    | some e4 => track_moves env mv1 e4
              else none
  | BStailcall sg ros args mv1 ros' =>
      let args' := CompCert4Lean.X86.Conventions1.loc_arguments cfg sg
      if CompCert4Lean.Backend.Conventions.tailcall_is_possible cfg sg &&
          decide (sg.sig_res = f.fn_sig.sig_res) &&
          ros_compatible_tailcall cfg ros' then
        match add_equation_ros ros ros' empty_eqs with
        | none => none
        | some e1 =>
            match add_equations_args args (proj_sig_args sg) args' e1 with
            | none => none
            | some e2 => track_moves env mv1 e2
      else none
  | BSbuiltin ef args res mv1 args' res' mv2 _ =>
      match track_moves env mv2 e with
      | none => none
      | some e1 =>
          match remove_equations_builtin_res env res res' e1 with
          | none => none
          | some e2 =>
              let regsOk := (params_of_builtin_res res).all (fun r => reg_unconstrained r e2)
              let locsOk := (params_of_builtin_res res').all
                (fun mr => loc_unconstrained (R mr) e2)
              if regsOk && locsOk && can_undef (destroyed_by_builtin ef) e2 then
                match ef with
                | EF_debug _ _ _ =>
                    match add_equations_debug_args env args args' e2 with
                    | none => none
                    | some e3 => track_moves env mv1 e3
                | _ =>
                    match add_equations_builtin_args env args args' e2 with
                    | none => none
                    | some e3 => track_moves env mv1 e3
              else none
  | BScond cond args mv args' _ _ =>
      if can_undef (destroyed_by_cond cond) e then
        match add_equations args args' e with
        | none => none
        | some e1 => track_moves env mv e1
      else none
  | BSjumptable arg mv arg' _ =>
      if can_undef destroyed_by_jumptable e then
        track_moves env mv (add_equation { ekind := Full, ereg := arg, eloc := R arg' } e)
      else none
  | BSreturn none mv => track_moves env mv empty_eqs
  | BSreturn (some arg) mv =>
      match add_equations_res arg (proj_sig_res f.fn_sig)
          (CompCert4Lean.X86.Conventions1.loc_result f.fn_sig) empty_eqs with
      | none => none
      | some e1 => track_moves env mv e1

def transfer (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (shapes : PTree.t block_shape) (pc : RTL.node) (after : res eqs) : res eqs :=
  match after with
  | Error _ => after
  | OK e =>
      match PTree.get pc shapes with
      | none => Error (MSG atPcText :: POS pc :: MSG unmatchedBlockText :: [])
      | some shape =>
          match transfer_aux cfg f env shape e with
          | none => Error (MSG atPcText :: POS pc :: MSG invalidAllocationText :: [])
          | some e' => OK e'

private def analysisEq (x y : res eqs) : Prop :=
  match x, y with
  | OK a, OK b => EqSet.Equal a b
  | Error _, Error _ => True
  | _, _ => False

private def analysisGe (x y : res eqs) : Prop :=
  match x, y with
  | OK a, OK b => EqSet.Subset b a
  | Error _, _ => True
  | _, Error _ => False

private def analysisBeq (x y : res eqs) : Bool :=
  match x, y with
  | OK a, OK b => EqSet.equal a b
  | Error _, Error _ => true
  | _, _ => false

private def analysisLub (x y : res eqs) : res eqs :=
  match x, y with
  | OK a, OK b =>
      OK (mkeqs (EqSet.union a.eqs1 b.eqs1) (EqSet2.union a.eqs2 b.eqs2)
        (fun q => by
          constructor
          · intro h
            rcases EqSet2.union_1 a.eqs2 b.eqs2 q h with h | h
            · exact EqSet.union_2 a.eqs1 b.eqs1 q ((a.eqs_same q).mp h)
            · exact EqSet.union_3 a.eqs1 b.eqs1 q ((b.eqs_same q).mp h)
          · intro h
            rcases EqSet.union_1 a.eqs1 b.eqs1 q h with h | h
            · exact EqSet2.union_2 a.eqs2 b.eqs2 q ((a.eqs_same q).mpr h)
            · exact EqSet2.union_3 a.eqs2 b.eqs2 q ((b.eqs_same q).mpr h)))
  | OK _, Error m => Error m
  | Error m, _ => Error m

private def analysisLattice : SemiLattice where
  t := res eqs
  bot := OK empty_eqs
  lub := analysisLub
  beq := analysisBeq
  eq := analysisEq
  ge := analysisGe

/-! Generated surface for `Backward_Dataflow_Solver(LEq)(NodeSetBackward)`. -/
namespace DS

def L : SemiLattice := analysisLattice

def law_obligation : Prop :=
  SemiLatticeLaws L ∧ NodeSetBackward.law_obligation

def DS : Type :=
  Backward_Dataflow_Solver.DS L NodeSetBackward

def fixpoint {A : Type} (code : PTree.t A)
    (successors : A → List positive)
    (transf : positive → L.t → L.t) : Option (PMap.t L.t) :=
  Backward_Dataflow_Solver.fixpoint L NodeSetBackward code successors transf

def fixpoint_solution (_laws : law_obligation) : Prop :=
  ∀ (A : Type) (code : PTree.t A) (successors : A → List positive)
    (transf : positive → L.t → L.t) (res : PMap.t L.t)
    (n : positive) (instr : A) (s : positive),
    fixpoint code successors transf = some res →
    PTree.get n code = some instr →
    s ∈ successors instr →
    (∀ (n₀ : positive) (a : L.t),
      PTree.get n₀ code = none → L.eq (transf n₀ a) L.bot) →
    L.ge (PMap.get n res) (transf s (PMap.get s res))

def fixpoint_allnodes {A : Type} (code : PTree.t A)
    (successors : A → List positive)
    (transf : positive → L.t → L.t) : Option (PMap.t L.t) :=
  Backward_Dataflow_Solver.fixpoint_allnodes L NodeSetBackward
    code successors transf

def fixpoint_allnodes_solution (_laws : law_obligation) : Prop :=
  ∀ (A : Type) (code : PTree.t A) (successors : A → List positive)
    (transf : positive → L.t → L.t) (res : PMap.t L.t)
    (n : positive) (instr : A) (s : positive),
    fixpoint_allnodes code successors transf = some res →
    PTree.get n code = some instr →
    s ∈ successors instr →
    L.ge (PMap.get n res) (transf s (PMap.get s res))

end DS

def successors_block_shape (bsh : block_shape) : List RTL.node :=
  match bsh with
  | BSnop _ s | BSmove _ _ _ s | BSmakelong _ _ _ _ s
  | BSlowlong _ _ _ s | BShighlong _ _ _ s | BSop _ _ _ _ _ _ _ s
  | BSopdead _ _ _ _ s | BSload _ _ _ _ _ _ _ _ s
  | BSload2 _ _ _ _ _ _ _ _ _ _ _ s | BSload2_1 _ _ _ _ _ _ _ s
  | BSload2_2 _ _ _ _ _ _ _ _ s | BSloaddead _ _ _ _ _ s
  | BSstore _ _ _ _ _ _ _ s | BSstore2 _ _ _ _ _ _ _ _ _ _ s
  | BScall _ _ _ _ _ _ _ s | BSbuiltin _ _ _ _ _ _ _ s => [s]
  | BStailcall _ _ _ _ _ => []
  | BScond _ _ _ _ s1 s2 => [s1, s2]
  | BSjumptable _ _ _ tbl => tbl
  | BSreturn _ _ => []

/-! ## Finite equation universe and fuel-free analysis

Every equation `transfer` can introduce mentions a register and a location
occurring in the block shapes (moves, builtin argument locations, call and
tail-call argument locations). `shapesBound` records the largest register
and the largest absolute stack offset among them. Equations within these
bounds form the finite set `eqUniverse`; the analysis lattice restricted to it
has finite height, which gives `analyze` a well-founded termination measure.

`transfer_bounded` shows `transfer` maps bounded equation sets to bounded
ones, so every value the analysis stores stays in the universe. The bound is
a proof-only invariant: no runtime check is added. -/

def locOfsBound : loc → Nat
  | .R _ => 0
  | .S _ ofs _ => (intOfZ ofs).natAbs

def regsBound (rs : List reg) : Nat :=
  rs.foldl (fun m r => max m (posToNat r)) 0

def locsBound (ls : List loc) : Nat :=
  ls.foldl (fun m l => max m (locOfsBound l)) 0

def movesLocs : moves → List loc
  | [] => []
  | .MV src dst :: mv => src :: dst :: movesLocs mv
  | _ :: mv => movesLocs mv

def rpairLocs : List (rpair loc) → List loc
  | [] => []
  | .One l :: ps => l :: rpairLocs ps
  | .Twolong hi lo :: ps => hi :: lo :: rpairLocs ps

def rosRegs : Sum reg ident → List reg
  | .inl r => [r]
  | .inr _ => []

def shapeRegs : block_shape → List reg
  | BSnop .. => []
  | BSmove src dst .. => [src, dst]
  | BSmakelong src1 src2 dst .. => [src1, src2, dst]
  | BSlowlong src dst .. => [src, dst]
  | BShighlong src dst .. => [src, dst]
  | BSop _ args res .. => res :: args
  | BSopdead _ args res .. => res :: args
  | BSload _ _ args dst .. => dst :: args
  | BSloaddead _ _ args dst .. => dst :: args
  | BSload2 _ _ args dst .. => dst :: args
  | BSload2_1 _ args dst .. => dst :: args
  | BSload2_2 _ _ args dst .. => dst :: args
  | BSstore _ _ args src .. => src :: args
  | BSstore2 _ _ args src .. => src :: args
  | BScall _ ros args res .. => res :: args ++ rosRegs ros
  | BStailcall _ ros args .. => args ++ rosRegs ros
  | BSbuiltin _ args res .. => params_of_builtin_args args ++ params_of_builtin_res res
  | BScond _ args .. => args
  | BSjumptable arg .. => [arg]
  | BSreturn arg _ => arg.toList

def shapeLocs (cfg : CompilerConfig) : block_shape → List loc
  | BSnop mv _ | BSmove _ _ mv _ | BSmakelong _ _ _ mv _ | BSlowlong _ _ mv _
  | BShighlong _ _ mv _ | BSopdead _ _ _ mv _ | BSloaddead _ _ _ _ mv _
  | BSstore _ _ _ _ mv _ _ _ | BScond _ _ mv _ _ _ | BSjumptable _ mv _ _
  | BSreturn _ mv => movesLocs mv
  | BSop _ _ _ mv1 _ _ mv2 _ | BSload _ _ _ _ mv1 _ _ mv2 _
  | BSload2_1 _ _ _ mv1 _ _ mv2 _ | BSload2_2 _ _ _ _ mv1 _ _ mv2 _
  | BSstore2 _ _ _ _ mv1 _ _ mv2 _ _ _ => movesLocs mv1 ++ movesLocs mv2
  | BSload2 _ _ _ _ mv1 _ _ mv2 _ _ mv3 _ =>
      movesLocs mv1 ++ movesLocs mv2 ++ movesLocs mv3
  | BScall sg _ _ _ mv1 _ mv2 _ =>
      movesLocs mv1 ++ movesLocs mv2 ++
        rpairLocs (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg)
  | BStailcall sg _ _ mv1 _ =>
      movesLocs mv1 ++ rpairLocs (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg)
  | BSbuiltin _ _ _ mv1 args' _ mv2 _ =>
      movesLocs mv1 ++ movesLocs mv2 ++ params_of_builtin_args args'

/-- (largest register, largest absolute stack offset) over all block shapes. -/
def shapesBound (cfg : CompilerConfig) (bsh : PTree.t block_shape) : Nat × Nat :=
  PTree.fold (fun acc _ bs =>
      (max acc.1 (regsBound (shapeRegs bs)), max acc.2 (locsBound (shapeLocs cfg bs))))
    bsh (0, 0)

def boundedEq (B : Nat × Nat) (q : equation) : Bool :=
  decide (posToNat q.ereg ≤ B.1) && decide (locOfsBound q.eloc ≤ B.2)

/-! ### The universe and the lattice-height lemma -/

def universeRegs (R : Nat) : List reg :=
  (List.range R).map (fun i => posOfNat (i + 1))

def allSlots : List slot := [Local, Incoming, Outgoing]

def allTyps : List typ := [Tint, Tfloat, Tlong, Tsingle, Tany32, Tany64]

def universeLocs (M : Nat) : List loc :=
  all_mregs.map R ++
    allSlots.flatMap (fun sl => (List.range (2 * M + 1)).flatMap (fun (i : Nat) =>
      allTyps.map (fun ty => S sl (zOfInt ((i : Int) - (M : Int))) ty)))

/-- All equations within bound `B`. Proof-only; never computed. -/
def eqUniverse (B : Nat × Nat) : List equation :=
  [Full, Low, High].flatMap (fun k => (universeRegs B.1).flatMap (fun r =>
    (universeLocs B.2).map (fun l => { ekind := k, ereg := r, eloc := l })))

theorem mem_universeRegs {R : Nat} {r : reg} (h : posToNat r ≤ R) :
    r ∈ universeRegs R := by
  unfold universeRegs
  refine List.mem_map.mpr ⟨posToNat r - 1, ?_, ?_⟩
  · have := posToNat_positive r
    simp only [List.mem_range]
    omega
  · have hp := posToNat_positive r
    have : posToNat r - 1 + 1 = posToNat r := by omega
    rw [this]; exact posOfNat_posToNat r

theorem mem_universeLocs {M : Nat} {l : loc} (h : locOfsBound l ≤ M) :
    l ∈ universeLocs M := by
  unfold universeLocs
  cases l with
  | R r =>
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨r, CompCert4Lean.X86.Machregs.all_mregs_complete r, rfl⟩)
  | S sl ofs ty =>
      apply List.mem_append_right
      simp only [locOfsBound] at h
      refine List.mem_flatMap.mpr ⟨sl, by cases sl <;> simp [allSlots], ?_⟩
      refine List.mem_flatMap.mpr ⟨(intOfZ ofs + M).toNat, ?_, ?_⟩
      · simp only [List.mem_range]
        omega
      · refine List.mem_map.mpr ⟨ty, by cases ty <;> simp [allTyps], ?_⟩
        have : (((intOfZ ofs + M).toNat : Nat) : Int) - (M : Int) = intOfZ ofs := by
          omega
        rw [this, zOfInt_intOfZ]

theorem mem_universe {B : Nat × Nat} {q : equation} (h : boundedEq B q = true) :
    q ∈ eqUniverse B := by
  unfold boundedEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, r, l⟩ := q
  unfold eqUniverse
  refine List.mem_flatMap.mpr ⟨k, by cases k <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨r, mem_universeRegs h.1, ?_⟩
  exact List.mem_map.mpr ⟨l, mem_universeLocs h.2, rfl⟩

private theorem countP_lt_countP {α : Type} (p p' : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p' x = true → p x = true) →
      ∀ x ∈ l, p x = true → p' x = false → l.countP p' < l.countP p := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
      intro hle x hx hpx hpx'
      have hle' : ∀ z ∈ l, p' z = true → p z = true :=
        fun z hz => hle z (List.mem_cons_of_mem _ hz)
      have hmono : l.countP p' ≤ l.countP p :=
        List.countP_mono_left (fun z hz hz' => hle' z hz hz')
      have hy := hle y List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.countP_cons, hpx, hpx']
        simp
        omega
      · have := ih hle' x hx hpx hpx'
        simp only [List.countP_cons]
        cases hy' : p' y <;> cases hy'' : p y <;> simp_all <;> omega

/-- Potential of a node value: decreases along every strict increase of
bounded equation sets, and from absent to present. This is the
lattice-height lemma for the analysis lattice restricted to `eqUniverse B`. -/
def eqsPot (B : Nat × Nat) : Option (res eqs) → Nat
  | none => (eqUniverse B).length + 2
  | some (Error _) => 0
  | some (OK e) => 1 + (eqUniverse B).countP (fun (q : equation) => !EqSet.mem q (eqs1 e))

theorem eqsPot_some_lt_none (B : Nat × Nat) (v : res eqs) :
    eqsPot B (some v) < eqsPot B none := by
  cases v with
  | Error _ => simp [eqsPot]
  | OK e =>
      show 1 + (eqUniverse B).countP (fun (q : equation) => !EqSet.mem q (eqs1 e)) <
        (eqUniverse B).length + 2
      have h : List.countP (α := equation) (fun (q : equation) => !EqSet.mem q (eqs1 e)) (eqUniverse B) ≤
          List.length (α := equation) (eqUniverse B) := List.countP_le_length
      omega

theorem eqsPot_grow (B : Nat × Nat) (old out : res eqs)
    (hout : ∀ e, out = OK e → ∀ q, EqSet.In q (eqs1 e) → boundedEq B q = true)
    (hbeq : analysisBeq old (analysisLub old out) = false) :
    eqsPot B (some (analysisLub old out)) < eqsPot B (some old) := by
  cases old with
  | Error m => cases out <;> simp [analysisLub, analysisBeq] at hbeq
  | OK a =>
      cases out with
      | Error m => simp [analysisLub, eqsPot]; omega
      | OK b =>
          have hb := hout b rfl
          simp only [analysisLub, analysisBeq] at hbeq ⊢
          simp only [eqsPot]
          have hne : ¬ EqSet.Equal (eqs1 a) (EqSet.union (eqs1 a) (eqs1 b)) := by
            intro heq
            have := EqSet.equal_1 _ _ heq
            simp_all
          have hex : ∃ q, EqSet.In q (eqs1 b) ∧ ¬ EqSet.In q (eqs1 a) := by
            apply Classical.byContradiction
            intro hnone
            apply hne
            intro q
            constructor
            · exact EqSet.union_2 _ _ q
            · intro hq
              rcases EqSet.union_1 _ _ q hq with hq | hq
              · exact hq
              · exact Classical.byContradiction (fun hna => hnone ⟨q, hq, hna⟩)
          obtain ⟨q, hqb, hqa⟩ := hex
          have hmem : q ∈ eqUniverse B := mem_universe (hb q hqb)
          have hlt := countP_lt_countP
            (fun (q : equation) => !EqSet.mem q (eqs1 a))
            (fun (q : equation) => !EqSet.mem q (EqSet.union (eqs1 a) (eqs1 b)))
            (eqUniverse B)
            (by
              intro x _ hx
              cases hxa : EqSet.mem x (eqs1 a) with
              | false => rfl
              | true =>
                  have := EqSet.mem_1 (EqSet.union (eqs1 a) (eqs1 b)) x
                    (EqSet.union_2 (eqs1 a) (eqs1 b) x (EqSet.mem_2 (eqs1 a) x hxa))
                  simp [this] at hx)
            q hmem
            (by
              cases hqm : EqSet.mem q (eqs1 a) with
              | false => rfl
              | true => exact absurd (EqSet.mem_2 (eqs1 a) q hqm) hqa)
            (by
              have := EqSet.mem_1 (EqSet.union (eqs1 a) (eqs1 b)) q
                (EqSet.union_3 (eqs1 a) (eqs1 b) q hqb)
              have h2 : EqSet.mem q (EqSet.union (eqs1 a) (eqs1 b)) = true := this
              simp [h2])
          omega

def Bounded (B : Nat × Nat) (e : eqs) : Prop :=
  ∀ q, EqSet.In q (eqs1 e) → boundedEq B q = true

def RegOK (B : Nat × Nat) (r : reg) : Prop := posToNat r ≤ B.1
def LocOK (B : Nat × Nat) (l : loc) : Prop := locOfsBound l ≤ B.2

theorem locOK_R (B : Nat × Nat) (m : mreg) : LocOK B (R m) := by
  simp [LocOK, locOfsBound]

theorem boundedEq_mk {B : Nat × Nat} {k : equation_kind} {r : reg} {l : loc}
    (hr : RegOK B r) (hl : LocOK B l) :
    boundedEq B { ekind := k, ereg := r, eloc := l } = true := by
  simp [boundedEq, RegOK, LocOK] at *
  exact ⟨hr, hl⟩

theorem boundedEq_reg {B : Nat × Nat} {q : equation} (h : boundedEq B q = true) :
    RegOK B q.ereg := by
  simp [boundedEq] at h; exact h.1

theorem boundedEq_loc {B : Nat × Nat} {q : equation} (h : boundedEq B q = true) :
    LocOK B q.eloc := by
  simp [boundedEq] at h; exact h.2

/-! ## Basic operations -/

theorem bounded_empty (B : Nat × Nat) : Bounded B empty_eqs := by
  intro q hq
  exact False.elim (EqSet.empty_1 q hq)

theorem bounded_add {B : Nat × Nat} {e : eqs} {q : equation}
    (he : Bounded B e) (hq : boundedEq B q = true) : Bounded B (add_equation q e) := by
  intro q' hq'
  by_cases h : q = q'
  · subst h; exact hq
  · exact he q' (EqSet.add_3 (eqs1 e) q q' h hq')

theorem bounded_remove {B : Nat × Nat} {e : eqs} {q : equation}
    (he : Bounded B e) : Bounded B (remove_equation q e) := by
  intro q' hq'
  exact he q' (EqSet.remove_3 (eqs1 e) q q' hq')

private theorem inA_of_mem {α : Type} {x : α} (l : List α) (h : x ∈ l) :
    CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList.InA Eq x l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList.InA.cons_hd _ _ rfl
      · exact CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList.InA.cons_tl _ _ (ih h)

/-- Folds over a set whose step preserves boundedness preserve boundedness. -/
theorem bounded_fold {B : Nat × Nat} (s : EqSet.t) (f : EqSet.elt → eqs → eqs)
    (hf : ∀ x a, EqSet.In x s → Bounded B a → Bounded B (f x a))
    (i : eqs) (hi : Bounded B i) : Bounded B (EqSet.fold f s i) := by
  have h1 : EqSet.fold f s i = List.foldl (fun a e => f e a) i (EqSet.elements s) :=
    EqSet.fold_1 s eqs i f
  rw [h1]; clear h1
  have hmem : ∀ x ∈ EqSet.elements s, EqSet.In x s :=
    fun x hx => EqSet.elements_2 s x (inA_of_mem _ hx)
  generalize EqSet.elements s = l at hmem
  induction l generalizing i with
  | nil => exact hi
  | cons x l ih =>
      simp only [List.foldl_cons]
      exact ih _ (hf x i (hmem x (by simp)) hi) (fun y hy => hmem y (by simp [hy]))

/-- Option-valued folds over `EqSet2` (as in `subst_loc*`). -/
theorem bounded_fold2 {B : Nat × Nat} (s : EqSet2.t)
    (g : EqSet2.elt → Option eqs → Option eqs) (hnone : ∀ x, g x none = none)
    (hf : ∀ x a a', EqSet2.In x s → Bounded B a → g x (some a) = some a' → Bounded B a')
    (i r : eqs) (hi : Bounded B i) (h : EqSet2.fold g s (some i) = some r) :
    Bounded B r := by
  have h1 : EqSet2.fold g s (some i) =
      List.foldl (fun a e => g e a) (some i) (EqSet2.elements s) :=
    EqSet2.fold_1 s (Option eqs) (some i) g
  rw [h1] at h; clear h1
  have hmem : ∀ x ∈ EqSet2.elements s, EqSet2.In x s :=
    fun x hx => EqSet2.elements_2 s x (inA_of_mem _ hx)
  generalize EqSet2.elements s = l at hmem h
  have hnil : ∀ l : List EqSet2.elt, List.foldl (fun a e => g e a) none l = none := by
    intro l; induction l with
    | nil => rfl
    | cons x _ ih' => simp only [List.foldl_cons, hnone]; exact ih'
  induction l generalizing i with
  | nil => simp at h; subst h; exact hi
  | cons x l ih =>
      simp only [List.foldl_cons] at h
      cases hfx : g x (some i) with
      | none => rw [hfx, hnil] at h; cases h
      | some a =>
          rw [hfx] at h
          exact ih a (hf x i a (hmem x (by simp)) hi hfx)
            (fun y hy => hmem y (by simp [hy])) h

private theorem in_eb_reg (r : reg) (s : EqSet.t) (x : EqSet.elt)
    (h : EqSet.In x (EqSet.elements_between (select_reg_l r) (select_reg_h r) s)) :
    EqSet.In x s :=
  CompCert4Lean.Lib.FSetAVLplus.Make.In_raw_elements_between_1 _ _ _ x s.this h

private theorem in_eb_loc (l : loc) (e : eqs) (x : EqSet2.elt)
    (h : EqSet2.In x (EqSet2.elements_between (select_loc_l l) (select_loc_h l) (eqs2 e))) :
    EqSet.In x (eqs1 e) :=
  (e.eqs_same x).mp
    (CompCert4Lean.Lib.FSetAVLplus.Make.In_raw_elements_between_1 _ _ _ x (eqs2 e).this h)

theorem bounded_subst_reg {B : Nat × Nat} {r1 r2 : reg} {e : eqs}
    (he : Bounded B e) (hr2 : RegOK B r2) : Bounded B (subst_reg r1 r2 e) := by
  unfold subst_reg
  apply bounded_fold _ _ _ e he
  intro x a hx ha
  apply bounded_add (bounded_remove ha)
  exact boundedEq_mk hr2 (boundedEq_loc (he x (in_eb_reg r1 _ x hx)))

theorem bounded_subst_reg_kind {B : Nat × Nat} {r1 r2 : reg} {k1 k2 : equation_kind}
    {e : eqs} (he : Bounded B e) (hr2 : RegOK B r2) :
    Bounded B (subst_reg_kind r1 k1 r2 k2 e) := by
  unfold subst_reg_kind
  apply bounded_fold _ _ _ e he
  intro x a hx ha
  split
  · apply bounded_add (bounded_remove ha)
    exact boundedEq_mk hr2 (boundedEq_loc (he x (in_eb_reg r1 _ x hx)))
  · exact ha

theorem bounded_subst_loc {B : Nat × Nat} {l1 l2 : loc} {e e' : eqs}
    (he : Bounded B e) (hl2 : LocOK B l2) (h : subst_loc l1 l2 e = some e') :
    Bounded B e' := by
  unfold subst_loc at h
  refine bounded_fold2 _ _ (fun _ => rfl) ?_ e e' he h
  intro x a a' hx ha hfx
  simp only at hfx
  split at hfx
  · cases hfx
    exact bounded_add (bounded_remove ha)
      (boundedEq_mk (boundedEq_reg (he x (in_eb_loc l1 e x hx))) hl2)
  · cases hfx

theorem bounded_subst_loc_part {B : Nat × Nat} {l1 l2 : loc} {k : equation_kind}
    {e e' : eqs} (he : Bounded B e) (hl2 : LocOK B l2)
    (h : subst_loc_part l1 l2 k e = some e') : Bounded B e' := by
  unfold subst_loc_part at h
  refine bounded_fold2 _ _ (fun _ => rfl) ?_ e e' he h
  intro x a a' hx ha hfx
  simp only at hfx
  split at hfx
  · split at hfx
    · cases hfx
      exact bounded_add (bounded_remove ha)
        (boundedEq_mk (boundedEq_reg (he x (in_eb_loc l1 e x hx))) hl2)
    · cases hfx
  · cases hfx

theorem bounded_subst_loc_pair {B : Nat × Nat} {l1 l2 l2' : loc}
    {e e' : eqs} (he : Bounded B e) (hl2 : LocOK B l2) (hl2' : LocOK B l2')
    (h : subst_loc_pair l1 l2 l2' e = some e') : Bounded B e' := by
  unfold subst_loc_pair at h
  refine bounded_fold2 _ _ (fun _ => rfl) ?_ e e' he h
  intro x a a' hx ha hfx
  simp only at hfx
  have hr := boundedEq_reg (he x (in_eb_loc l1 e x hx))
  split at hfx
  · split at hfx
    · cases hfx
      exact bounded_add (bounded_add (bounded_remove ha) (boundedEq_mk hr hl2'))
        (boundedEq_mk hr hl2)
    · cases hfx
  · cases hfx

/-! ## Equation-adding helpers -/

theorem bounded_track_moves {B : Nat × Nat} (env) :
    ∀ (mv : moves) (e e' : eqs), Bounded B e → (∀ l ∈ movesLocs mv, LocOK B l) →
      track_moves env mv e = some e' → Bounded B e'
  | [], e, e', he, _, h => by simp [track_moves] at h; subst h; exact he
  | .MV src dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      cases h1 : track_moves env mv e with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h; simp only at h
          have hb1 := bounded_track_moves env mv e e1 he
            (fun l hl' => hl l (by simp [movesLocs, hl'])) h1
          split at h <;> first
            | cases h
            | exact bounded_subst_loc hb1 (hl src (by simp [movesLocs])) h
  | .MVmakelong src1 src2 dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      split at h
      · cases h
      · cases h1 : track_moves env mv e with
        | none => rw [h1] at h; cases h
        | some e1 =>
            rw [h1] at h; simp only at h
            have hb1 := bounded_track_moves env mv e e1 he
              (fun l hl' => hl l (by simp [movesLocs, hl'])) h1
            split at h <;> first
              | cases h
              | exact bounded_subst_loc_pair hb1 (locOK_R B _) (locOK_R B _) h
  | .MVlowlong src dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      split at h
      · cases h
      · cases h1 : track_moves env mv e with
        | none => rw [h1] at h; cases h
        | some e1 =>
            rw [h1] at h
            exact bounded_subst_loc_part (bounded_track_moves env mv e e1 he
              (fun l hl' => hl l (by simp [movesLocs, hl'])) h1) (locOK_R B _) h
  | .MVhighlong src dst :: mv, e, e', he, hl, h => by
      simp only [track_moves] at h
      split at h
      · cases h
      · cases h1 : track_moves env mv e with
        | none => rw [h1] at h; cases h
        | some e1 =>
            rw [h1] at h
            exact bounded_subst_loc_part (bounded_track_moves env mv e e1 he
              (fun l hl' => hl l (by simp [movesLocs, hl'])) h1) (locOK_R B _) h

theorem bounded_add_equations {B : Nat × Nat} :
    ∀ (rs : List reg) (ms : List mreg) (e e' : eqs), Bounded B e →
      (∀ r ∈ rs, RegOK B r) → add_equations rs ms e = some e' → Bounded B e'
  | [], [], e, e', he, _, h => by simp [add_equations] at h; subst h; exact he
  | r :: rs, m :: ms, e, e', he, hr, h => by
      simp only [add_equations] at h
      exact bounded_add_equations rs ms _ e'
        (bounded_add he (boundedEq_mk (hr r (by simp)) (locOK_R B m)))
        (fun r' h' => hr r' (by simp [h'])) h
  | [], _ :: _, _, _, _, _, h => by simp [add_equations] at h
  | _ :: _, [], _, _, _, _, h => by simp [add_equations] at h

theorem bounded_add_equations_args {B : Nat × Nat} :
    ∀ (rs : List reg) (tys : List typ) (ls : List (rpair loc)) (e e' : eqs),
      Bounded B e → (∀ r ∈ rs, RegOK B r) → (∀ l ∈ rpairLocs ls, LocOK B l) →
      add_equations_args rs tys ls e = some e' → Bounded B e'
  | [], [], [], e, e', he, _, _, h => by simp [add_equations_args] at h; subst h; exact he
  | r :: rs, _ :: tys, .One l :: ls, e, e', he, hr, hl, h => by
      simp only [add_equations_args] at h
      exact bounded_add_equations_args rs tys ls _ e'
        (bounded_add he (boundedEq_mk (hr r (by simp)) (hl l (by simp [rpairLocs]))))
        (fun r' h' => hr r' (by simp [h'])) (fun l' h' => hl l' (by simp [rpairLocs, h'])) h
  | r :: rs, ty :: tys, .Twolong hi lo :: ls, e, e', he, hr, hl, h => by
      cases ty <;> simp only [add_equations_args] at h
      all_goals first
        | (split at h
           · cases h
           · exact bounded_add_equations_args rs tys ls _ e'
               (bounded_add (bounded_add he (boundedEq_mk (hr r (by simp))
                 (hl hi (by simp [rpairLocs])))) (boundedEq_mk (hr r (by simp))
                 (hl lo (by simp [rpairLocs]))))
               (fun r' h' => hr r' (by simp [h']))
               (fun l' h' => hl l' (by simp [rpairLocs, h'])) h)
        | cases h
  | [], [], _ :: _, _, _, _, _, _, h => by simp [add_equations_args] at h
  | [], _ :: _, _, _, _, _, _, _, h => by
      cases ‹List (rpair loc)› <;> simp [add_equations_args] at h
  | _ :: _, [], _, _, _, _, _, _, h => by
      cases ‹List (rpair loc)› <;> simp [add_equations_args] at h
  | _ :: _, _ :: _, [], _, _, _, _, _, h => by simp [add_equations_args] at h

theorem bounded_add_equations_res {B : Nat × Nat} {r : reg} {ty : typ} {p : rpair mreg}
    {e e' : eqs} (he : Bounded B e) (hr : RegOK B r)
    (h : add_equations_res r ty p e = some e') : Bounded B e' := by
  unfold add_equations_res at h
  split at h
  · cases h; exact bounded_add he (boundedEq_mk hr (locOK_R B _))
  · split at h
    · cases h
    · cases h
      exact bounded_add (bounded_add he (boundedEq_mk hr (locOK_R B _)))
        (boundedEq_mk hr (locOK_R B _))
  · cases h

theorem bounded_remove_equations_res {B : Nat × Nat} {r : reg} {p : rpair mreg}
    {e e' : eqs} (he : Bounded B e)
    (h : remove_equations_res r p e = some e') : Bounded B e' := by
  unfold remove_equations_res at h
  split at h
  · cases h; exact bounded_remove he
  · split at h
    · cases h
    · cases h; exact bounded_remove (bounded_remove he)

theorem bounded_add_equation_ros {B : Nat × Nat} {ros : Sum reg ident}
    {ros' : Sum mreg ident} {e e' : eqs} (he : Bounded B e)
    (hr : ∀ r ∈ rosRegs ros, RegOK B r)
    (h : add_equation_ros ros ros' e = some e') : Bounded B e' := by
  unfold add_equation_ros at h
  split at h
  · cases h; exact bounded_add he (boundedEq_mk (hr _ (by simp [rosRegs])) (locOK_R B _))
  · split at h
    · cases h; exact he
    · cases h
  · cases h

theorem bounded_add_equations_builtin_arg {B : Nat × Nat} (env) :
    ∀ (a : builtin_arg reg) (a' : builtin_arg loc) (e e' : eqs), Bounded B e →
      (∀ r ∈ params_of_builtin_arg a, RegOK B r) →
      (∀ l ∈ params_of_builtin_arg a', LocOK B l) →
      add_equations_builtin_arg env a a' e = some e' → Bounded B e' := by
  intro a
  induction a with
  | BA r =>
      intro a' e e' he hr hl h
      cases a' with
      | BA l =>
          simp only [add_equations_builtin_arg] at h; cases h
          exact bounded_add he (boundedEq_mk (hr r (by simp [params_of_builtin_arg]))
            (hl l (by simp [params_of_builtin_arg])))
      | BA_splitlong hi lo =>
          cases hi <;> cases lo <;> simp only [add_equations_builtin_arg] at h
          all_goals first
            | cases h
            | (split at h
               · cases h
                 exact bounded_add (bounded_add he
                   (boundedEq_mk (hr r (by simp [params_of_builtin_arg]))
                     (hl _ (by simp [params_of_builtin_arg]))))
                   (boundedEq_mk (hr r (by simp [params_of_builtin_arg]))
                     (hl _ (by simp [params_of_builtin_arg])))
               · cases h)
      | _ => simp [add_equations_builtin_arg] at h
  | BA_splitlong hi lo ihhi ihlo =>
      intro a' e e' he hr hl h
      cases a' with
      | BA_splitlong hi' lo' =>
          simp only [add_equations_builtin_arg] at h
          cases h1 : add_equations_builtin_arg env hi hi' e with
          | none => rw [h1] at h; cases h
          | some e1 =>
              rw [h1] at h; simp only at h
              exact ihlo lo' e1 e'
                (ihhi hi' e e1 he (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                  (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h1)
                (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h
      | _ => simp [add_equations_builtin_arg] at h
  | BA_addptr a1 a2 ih1 ih2 =>
      intro a' e e' he hr hl h
      cases a' with
      | BA_addptr a1' a2' =>
          simp only [add_equations_builtin_arg] at h
          cases h1 : add_equations_builtin_arg env a1 a1' e with
          | none => rw [h1] at h; cases h
          | some e1 =>
              rw [h1] at h; simp only at h
              exact ih2 a2' e1 e'
                (ih1 a1' e e1 he (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                  (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h1)
                (fun r h' => hr r (by simp [params_of_builtin_arg, h']))
                (fun l h' => hl l (by simp [params_of_builtin_arg, h'])) h
      | _ => simp [add_equations_builtin_arg] at h
  | _ =>
      intro a' e e' he _ _ h
      cases a' <;> simp only [add_equations_builtin_arg] at h
      all_goals first
        | cases h
        | (split at h
           · cases h; exact he
           · cases h)

theorem params_of_builtin_args_cons {A : Type} (a : builtin_arg A) (al : List (builtin_arg A)) :
    params_of_builtin_args (a :: al) = params_of_builtin_arg a ++ params_of_builtin_args al := rfl

theorem bounded_add_equations_builtin_args {B : Nat × Nat} (env) :
    ∀ (args : List (builtin_arg reg)) (args' : List (builtin_arg loc)) (e e' : eqs),
      Bounded B e → (∀ r ∈ params_of_builtin_args args, RegOK B r) →
      (∀ l ∈ params_of_builtin_args args', LocOK B l) →
      add_equations_builtin_args env args args' e = some e' → Bounded B e'
  | [], [], e, e', he, _, _, h => by
      simp [add_equations_builtin_args] at h; subst h; exact he
  | a :: args, a' :: args', e, e', he, hr, hl, h => by
      simp only [add_equations_builtin_args] at h
      cases h1 : add_equations_builtin_arg env a a' e with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h; simp only at h
          exact bounded_add_equations_builtin_args env args args' e1 e'
            (bounded_add_equations_builtin_arg env a a' e e1 he
              (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
              (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h1)
            (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
            (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h
  | [], _ :: _, _, _, _, _, _, h => by simp [add_equations_builtin_args] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [add_equations_builtin_args] at h

theorem bounded_add_equations_debug_args {B : Nat × Nat} (env) :
    ∀ (args : List (builtin_arg reg)) (args' : List (builtin_arg loc)) (e e' : eqs),
      Bounded B e → (∀ r ∈ params_of_builtin_args args, RegOK B r) →
      (∀ l ∈ params_of_builtin_args args', LocOK B l) →
      add_equations_debug_args env args args' e = some e' → Bounded B e'
  | _, [], e, e', he, _, _, h => by
      cases ‹List (builtin_arg reg)› <;> simp [add_equations_debug_args] at h <;>
        (subst h; exact he)
  | a :: args, a' :: rest, e, e', he, hr, hl, h => by
      simp only [add_equations_debug_args] at h
      cases h1 : add_equations_builtin_arg env a a' e with
      | none =>
          rw [h1] at h; simp only at h
          exact bounded_add_equations_debug_args env args (a' :: rest) e e' he
            (fun r h' => hr r (by simp [params_of_builtin_args_cons, h'])) hl h
      | some e1 =>
          rw [h1] at h; simp only at h
          exact bounded_add_equations_debug_args env args rest e1 e'
            (bounded_add_equations_builtin_arg env a a' e e1 he
              (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
              (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h1)
            (fun r h' => hr r (by simp [params_of_builtin_args_cons, h']))
            (fun l h' => hl l (by simp [params_of_builtin_args_cons, h'])) h
  | [], _ :: _, _, _, _, _, _, h => by simp [add_equations_debug_args] at h

theorem bounded_remove_equations_builtin_res {B : Nat × Nat} {env} {res : builtin_res reg}
    {res' : builtin_res mreg} {e e' : eqs} (he : Bounded B e)
    (h : remove_equations_builtin_res env res res' e = some e') : Bounded B e' := by
  unfold remove_equations_builtin_res at h
  split at h
  · cases h; exact bounded_remove he
  · split at h
    · cases h
    · cases h; exact bounded_remove (bounded_remove he)
  · cases h; exact he
  · cases h

theorem bounded_transfer_use_def {B : Nat × Nat} {args : List reg} {res : reg}
    {args' : List mreg} {res' : mreg} {undefs : List mreg} {e e' : eqs}
    (he : Bounded B e) (hr : ∀ r ∈ args, RegOK B r)
    (h : transfer_use_def args res args' res' undefs e = some e') : Bounded B e' := by
  unfold transfer_use_def at h
  simp only at h
  split at h
  · exact bounded_add_equations args args' _ e' (bounded_remove he) hr h
  · cases h

/-! ## `transfer` preserves the universe -/

set_option hygiene false in
local macro "rok" : term => `(fun r hr' => hR r (by simp [shapeRegs, hr']))
set_option hygiene false in
local macro "lok" : term => `(fun l hl' => hL l (by simp [shapeLocs, hl']))
set_option hygiene false in
local macro "rk1" : term => `(hR _ (by simp [shapeRegs]))

theorem bounded_transfer_aux {B : Nat × Nat} (cfg : CompilerConfig) (f : RTL.function)
    (env) (sh : block_shape) (e e' : eqs) (he : Bounded B e)
    (hR : ∀ r ∈ shapeRegs sh, RegOK B r) (hL : ∀ l ∈ shapeLocs cfg sh, LocOK B l)
    (h : transfer_aux cfg f env sh e = some e') : Bounded B e' := by
  cases sh with
  | BSnop mv _ =>
      exact bounded_track_moves env mv e e' he lok h
  | BSmove src dst mv _ =>
      exact bounded_track_moves env mv _ e' (bounded_subst_reg he rk1) lok h
  | BSmakelong src1 src2 dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e'
          (bounded_subst_reg_kind (bounded_subst_reg_kind he rk1) rk1) lok h
      · cases h
  | BSlowlong src dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e' (bounded_subst_reg_kind he rk1) lok h
      · cases h
  | BShighlong src dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e' (bounded_subst_reg_kind he rk1) lok h
      · cases h
  | BSop op args res mv1 args' res' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : transfer_use_def args res args' res' (destroyed_by_op op) e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              exact bounded_track_moves env mv1 e2 e' (bounded_transfer_use_def b1 rok h2) lok h
  | BSopdead _ _ res mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv e e' he lok h
      · cases h
  | BSload chunk addr args dst mv1 args' dst' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : transfer_use_def args dst args' dst' (destroyed_by_load chunk addr) e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              exact bounded_track_moves env mv1 e2 e' (bounded_transfer_use_def b1 rok h2) lok h
  | BSload2 addr addr' args dst mv1 args1' dst1' mv2 args2' dst2' mv3 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv3 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv3 e e1 he lok h1
          split at h
          · cases h3 : add_equations args args2' (remove_equation
                { ekind := kind_second_word, ereg := dst, eloc := R dst2' } e1) with
            | none => simp [h3] at h
            | some e3 =>
                simp only [h3] at h
                have b3 := bounded_add_equations args args2' _ e3 (bounded_remove b1) rok h3
                cases h4 : track_moves env mv2 e3 with
                | none => simp [h4] at h
                | some e4 =>
                    simp only [h4] at h
                    have b4 := bounded_track_moves env mv2 e3 e4 b3 lok h4
                    split at h
                    · cases h6 : add_equations args args1' (remove_equation
                          { ekind := kind_first_word, ereg := dst, eloc := R dst1' } e4) with
                      | none => simp [h6] at h
                      | some e6 =>
                          simp only [h6] at h
                          exact bounded_track_moves env mv1 e6 e'
                            (bounded_add_equations args args1' _ e6 (bounded_remove b4) rok h6)
                            lok h
                    · cases h
          · cases h
  | BSload2_1 addr args dst mv1 args' dst' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          split at h
          · cases h3 : add_equations args args' (remove_equation
                { ekind := kind_first_word, ereg := dst, eloc := R dst' } e1) with
            | none => simp [h3] at h
            | some e3 =>
                simp only [h3] at h
                exact bounded_track_moves env mv1 e3 e'
                  (bounded_add_equations args args' _ e3 (bounded_remove b1) rok h3) lok h
          · cases h
  | BSload2_2 addr addr' args dst mv1 args' dst' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          split at h
          · cases h3 : add_equations args args' (remove_equation
                { ekind := kind_second_word, ereg := dst, eloc := R dst' } e1) with
            | none => simp [h3] at h
            | some e3 =>
                simp only [h3] at h
                exact bounded_track_moves env mv1 e3 e'
                  (bounded_add_equations args args' _ e3 (bounded_remove b1) rok h3) lok h
          · cases h
  | BSloaddead _ _ _ dst mv _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv e e' he lok h
      · cases h
  | BSstore chunk addr args src mv args' src' _ =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equations (src :: args) (src' :: args') e with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            exact bounded_track_moves env mv e1 e'
              (bounded_add_equations _ _ e e1 he rok h1) lok h
      · cases h
  | BSstore2 addr addr' args src mv1 args1' src1' mv2 args2' src2' _ =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equations args args2'
            (add_equation { ekind := kind_second_word, ereg := src, eloc := R src2' } e) with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            have b1 := bounded_add_equations args args2' _ e1
              (bounded_add he (boundedEq_mk rk1 (locOK_R B _))) rok h1
            cases h2 : track_moves env mv2 e1 with
            | none => simp [h2] at h
            | some e2 =>
                simp only [h2] at h
                have b2 := bounded_track_moves env mv2 e1 e2 b1 lok h2
                split at h
                · cases h3 : add_equations args args1'
                      (add_equation { ekind := kind_first_word, ereg := src, eloc := R src1' } e2) with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      exact bounded_track_moves env mv1 e3 e'
                        (bounded_add_equations args args1' _ e3
                          (bounded_add b2 (boundedEq_mk rk1 (locOK_R B _))) rok h3) lok h
                · cases h
      · cases h
  | BScall sg ros args res mv1 ros' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : remove_equations_res res (CompCert4Lean.X86.Conventions1.loc_result sg) e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              have b2 := bounded_remove_equations_res b1 h2
              split at h
              · cases h3 : add_equation_ros ros ros' e2 with
                | none => simp [h3] at h
                | some e3 =>
                    simp only [h3] at h
                    have b3 := bounded_add_equation_ros b2 rok h3
                    cases h4 : add_equations_args args (proj_sig_args sg)
                        (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg) e3 with
                    | none => simp [h4] at h
                    | some e4 =>
                        simp only [h4] at h
                        exact bounded_track_moves env mv1 e4 e'
                          (bounded_add_equations_args _ _ _ e3 e4 b3 rok lok h4) lok h
              · cases h
  | BStailcall sg ros args mv1 ros' =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equation_ros ros ros' empty_eqs with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            have b1 := bounded_add_equation_ros (bounded_empty B) rok h1
            cases h2 : add_equations_args args (proj_sig_args sg)
                (CompCert4Lean.X86.Conventions1.loc_arguments cfg sg) e1 with
            | none => simp [h2] at h
            | some e2 =>
                simp only [h2] at h
                exact bounded_track_moves env mv1 e2 e'
                  (bounded_add_equations_args _ _ _ e1 e2 b1 rok lok h2) lok h
      · cases h
  | BSbuiltin ef args res mv1 args' res' mv2 _ =>
      simp only [transfer_aux] at h
      cases h1 : track_moves env mv2 e with
      | none => simp [h1] at h
      | some e1 =>
          simp only [h1] at h
          have b1 := bounded_track_moves env mv2 e e1 he lok h1
          cases h2 : remove_equations_builtin_res env res res' e1 with
          | none => simp [h2] at h
          | some e2 =>
              simp only [h2] at h
              have b2 := bounded_remove_equations_builtin_res b1 h2
              split at h
              · split at h
                · cases h3 : add_equations_debug_args env args args' e2 with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      exact bounded_track_moves env mv1 e3 e'
                        (bounded_add_equations_debug_args env args args' e2 e3 b2 rok lok h3)
                        lok h
                · cases h3 : add_equations_builtin_args env args args' e2 with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      exact bounded_track_moves env mv1 e3 e'
                        (bounded_add_equations_builtin_args env args args' e2 e3 b2 rok lok h3)
                        lok h
              · cases h
  | BScond cond args mv args' _ _ =>
      simp only [transfer_aux] at h
      split at h
      · cases h1 : add_equations args args' e with
        | none => simp [h1] at h
        | some e1 =>
            simp only [h1] at h
            exact bounded_track_moves env mv e1 e'
              (bounded_add_equations args args' e e1 he rok h1) lok h
      · cases h
  | BSjumptable arg mv arg' _ =>
      simp only [transfer_aux] at h
      split at h
      · exact bounded_track_moves env mv _ e'
          (bounded_add he (boundedEq_mk rk1 (locOK_R B _))) lok h
      · cases h
  | BSreturn arg mv =>
      cases arg with
      | none =>
          simp only [transfer_aux] at h
          exact bounded_track_moves env mv _ e' (bounded_empty B) lok h
      | some a =>
          simp only [transfer_aux] at h
          cases h1 : add_equations_res a (proj_sig_res f.fn_sig)
              (CompCert4Lean.X86.Conventions1.loc_result f.fn_sig) empty_eqs with
          | none => simp [h1] at h
          | some e1 =>
              simp only [h1] at h
              exact bounded_track_moves env mv e1 e'
                (bounded_add_equations_res (bounded_empty B) rk1 h1) lok h


/-! ## Every shape lies within `shapesBound` -/

private theorem foldl_max_ge {α : Type} (g : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init ≤ l.foldl (fun m y => max m (g y)) init ∧
        ∀ x ∈ l, g x ≤ l.foldl (fun m y => max m (g y)) init := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons y l ih =>
      intro init
      simp only [List.foldl_cons]
      have h := ih (max init (g y))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right _ _) h.1
      · exact h.2 x hx

theorem regsBound_ge {rs : List reg} {r : reg} (h : r ∈ rs) : posToNat r ≤ regsBound rs :=
  (foldl_max_ge (fun r : reg => posToNat r) rs 0).2 r h

theorem locsBound_ge {ls : List loc} {l : loc} (h : l ∈ ls) : locOfsBound l ≤ locsBound ls :=
  (foldl_max_ge locOfsBound ls 0).2 l h

private theorem shapesFold_ge (cfg : CompilerConfig) :
    ∀ (L : List (positive × block_shape)) (init : Nat × Nat),
      let g := fun (acc : Nat × Nat) (p : positive × block_shape) =>
        (max acc.1 (regsBound (shapeRegs p.2)), max acc.2 (locsBound (shapeLocs cfg p.2)))
      (init.1 ≤ (L.foldl g init).1 ∧ init.2 ≤ (L.foldl g init).2) ∧
        ∀ p ∈ L, regsBound (shapeRegs p.2) ≤ (L.foldl g init).1 ∧
          locsBound (shapeLocs cfg p.2) ≤ (L.foldl g init).2 := by
  intro L
  induction L with
  | nil => intro init; simp
  | cons y L ih =>
      intro init
      simp only [List.foldl_cons]
      have h := ih (max init.1 (regsBound (shapeRegs y.2)),
        max init.2 (locsBound (shapeLocs cfg y.2)))
      simp only at h
      refine ⟨⟨Nat.le_trans (Nat.le_max_left _ _) h.1.1,
        Nat.le_trans (Nat.le_max_left _ _) h.1.2⟩, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Nat.le_trans (Nat.le_max_right _ _) h.1.1,
          Nat.le_trans (Nat.le_max_right _ _) h.1.2⟩
      · exact h.2 p hp

theorem shapesBound_spec (cfg : CompilerConfig) (bsh : PTree.t block_shape)
    (pc : positive) (sh : block_shape) (h : PTree.get pc bsh = some sh) :
    (∀ r ∈ shapeRegs sh, RegOK (shapesBound cfg bsh) r) ∧
      (∀ l ∈ shapeLocs cfg sh, LocOK (shapesBound cfg bsh) l) := by
  have hmem := PTree.elements_correct_proof bsh pc h
  have hfold : shapesBound cfg bsh = (PTree.elements bsh).foldl
      (fun (acc : Nat × Nat) (p : positive × block_shape) =>
        (max acc.1 (regsBound (shapeRegs p.2)), max acc.2 (locsBound (shapeLocs cfg p.2))))
      (0, 0) := by
    unfold shapesBound
    exact PTree.fold_spec_proof _ _ bsh
  have hge := (shapesFold_ge cfg (PTree.elements bsh) (0, 0)).2 (pc, sh) hmem
  rw [← hfold] at hge
  exact ⟨fun r hr => Nat.le_trans (regsBound_ge hr) hge.1,
    fun l hl => Nat.le_trans (locsBound_ge hl) hge.2⟩

/-- The finite-universe lemma: `transfer` preserves boundedness by
`shapesBound`. -/
theorem transfer_bounded (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) (pc : positive) (e e' : eqs)
    (he : Bounded (shapesBound cfg bsh) e)
    (h : transfer cfg f env bsh pc (OK e) = OK e') :
    Bounded (shapesBound cfg bsh) e' := by
  unfold transfer at h
  cases hsh : PTree.get pc bsh with
  | none => rw [hsh] at h; cases h
  | some sh =>
      rw [hsh] at h
      simp only at h
      cases ht : transfer_aux cfg f env sh e with
      | none => rw [ht] at h; cases h
      | some e2 =>
          rw [ht] at h
          injection h with h
          subst h
          have hb := shapesBound_spec cfg bsh pc sh hsh
          exact bounded_transfer_aux cfg f env sh e e2 he hb.1 hb.2 ht

/-- Analysis values stay bounded (or become `Error`). -/
def AnalysisInv (B : Nat × Nat) (x : res eqs) : Prop :=
  ∀ e, x = OK e → Bounded B e

theorem analysisInv_lub (B : Nat × Nat) (x y : res eqs)
    (hx : AnalysisInv B x) (hy : AnalysisInv B y) : AnalysisInv B (analysisLub x y) := by
  intro e he
  cases x with
  | Error _ => simp [analysisLub] at he
  | OK a =>
      cases y with
      | Error _ => simp [analysisLub] at he
      | OK b =>
          simp only [analysisLub] at he
          injection he with he
          subst he
          intro q hq
          rcases EqSet.union_1 _ _ q hq with hq | hq
          · exact hx a rfl q hq
          · exact hy b rfl q hq

theorem analysisInv_transfer (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) (pc : positive) (x : res eqs)
    (hx : AnalysisInv (shapesBound cfg bsh) x) :
    AnalysisInv (shapesBound cfg bsh) (transfer cfg f env bsh pc x) := by
  intro e' he'
  cases x with
  | Error _ => simp [transfer] at he'
  | OK e => exact transfer_bounded cfg f env bsh pc e e' (hx e rfl) he'

def analysisPotential (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) :
    KildallWF.Potential DS.L (transfer cfg f env bsh) where
  Inv := AnalysisInv (shapesBound cfg bsh)
  inv_bot := by
    intro e he
    change OK empty_eqs = OK e at he
    cases he
    exact bounded_empty _
  inv_lub := analysisInv_lub (shapesBound cfg bsh)
  inv_transf := analysisInv_transfer cfg f env bsh
  pot := eqsPot (shapesBound cfg bsh)
  fresh := fun _ _ _ => eqsPot_some_lt_none _ _
  grow := fun n x old hx _ hbeq =>
    eqsPot_grow _ old _ (analysisInv_transfer cfg f env bsh n x hx) hbeq

/-- Fuel-free backward analysis: the same `Kildall` step iterated by
well-founded recursion. Always returns `some`; the `Option` is kept for
interface stability with `check_function` and its proof. -/
def analyze (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) : Option (PMap.t (res eqs)) :=
  some (KildallWF.Backward.fixpoint_allnodes DS.L NodeSetBackward
    bsh successors_block_shape (transfer cfg f env bsh)
    (analysisPotential cfg f env bsh) KildallWF.nodeSetBackwardSize)

theorem analyze_isSome (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (bsh : PTree.t block_shape) : (analyze cfg f env bsh).isSome = true := rfl

def compat_entry : List reg → List (rpair loc) → eqs → Bool
  | [], [], _ => true
  | r :: rs, .One l :: ls, e => compat_left r l e && compat_entry rs ls e
  | r :: rs, .Twolong hi lo :: ls, e =>
      compat_left2 r hi lo e && compat_entry rs ls e
  | _, _, _ => false

def check_entrypoints_aux (cfg : CompilerConfig) (rtl : RTL.function)
    (ltl : LTL.function) (env : regenv) (e1 : eqs) : Option Unit :=
  match pair_entrypoints rtl ltl with
  | none => none
  | some mv =>
      match track_moves env mv e1 with
      | none => none
      | some e2 =>
          if compat_entry rtl.fn_params
                (CompCert4Lean.Backend.Conventions.loc_parameters cfg rtl.fn_sig) e2 &&
              can_undef destroyed_at_function_entry e2 &&
              boolOfSumbool (zeq rtl.fn_stacksize ltl.fn_stacksize) &&
              boolOfSumbool (signature_eq rtl.fn_sig ltl.fn_sig) then
            some ()
          else none

def check_entrypoints (cfg : CompilerConfig) (rtl : RTL.function)
    (ltl : LTL.function) (env : regenv) (bsh : PTree.t block_shape)
    (a : PMap.t (res eqs)) : res Unit :=
  match transfer cfg rtl env bsh rtl.fn_entrypoint (PMap.get rtl.fn_entrypoint a) with
  | Error m => Error m
  | OK e1 =>
      match check_entrypoints_aux cfg rtl ltl env e1 with
      | none => Error (msg invalidAllocationAtEntryText)
      | some _ => OK ()

def check_function (cfg : CompilerConfig) (rtl : RTL.function)
    (ltl : LTL.function) (env : regenv) : res Unit :=
  let bsh := pair_codes rtl ltl
  match analyze cfg rtl env bsh with
  | none => Error (msg allocationAnalysisDivergesText)
  | some a => check_entrypoints cfg rtl ltl env bsh a

abbrev RegallocOracle := RTL.function → res LTL.function

def regalloc (oracle : RegallocOracle) (f : RTL.function) : res LTL.function :=
  oracle f

def transf_function (cfg : CompilerConfig) (oracle : RegallocOracle)
    (f : RTL.function) : res LTL.function :=
  match CompCert4Lean.Backend.RTLtyping.type_function cfg f with
  | Error m => Error m
  | OK env =>
      match regalloc oracle f with
      | Error m => Error m
      | OK tf =>
          match check_function cfg f tf env with
          | Error m => Error m
          | OK _ => OK tf

def transf_fundef (cfg : CompilerConfig) (oracle : RegallocOracle)
    (fd : RTL.fundef) : res LTL.fundef :=
  CompCert4Lean.Common.AST.transf_partial_fundef (transf_function cfg oracle) fd

def transf_program (cfg : CompilerConfig) (oracle : RegallocOracle)
    (p : RTL.program) : res LTL.program :=
  CompCert4Lean.Common.AST.transform_partial_program
    (transf_fundef cfg oracle) p

namespace EqSet

theorem elements_between_iff_proof : elements_between_iff := by
  intro above below habove hbelow x s
  change Raw.InT x (raw_elements_between above below s.this) ↔
    Raw.InT x s.this ∧ above x = true ∧ below x = true
  constructor
  · intro hx
    have hsubset : ∀ m : Raw.tree, Raw.InT x (raw_elements_between above below m) →
        Raw.InT x m := by
      intro m
      induction m with
      | Leaf => intro h; exact False.elim ((Raw.In_leaf_iff x).mp h)
      | Node height left value right left_ih right_ih =>
          change Raw.InT x (if above value = true then
            if below value = true then
              Raw.join (raw_elements_between above below left) value
                (raw_elements_between above below right)
            else raw_elements_between above below left
          else raw_elements_between above below right) → _
          split
          next habove_value =>
            split
            next hbelow_value =>
              intro h
              rcases (Raw.join_spec
                (raw_elements_between above below left) value
                (raw_elements_between above below right) x).mp h with h | h | h
              · exact .IsRoot height left right value h
              · exact .InLeft height left right value (left_ih h)
              · exact .InRight height left right value (right_ih h)
            next =>
              intro h
              exact .InLeft height left right value (left_ih h)
          next =>
            intro h
            exact .InRight height left right value (right_ih h)
    have hprops : ∀ m : Raw.tree, Raw.InT x (raw_elements_between above below m) →
        above x = true ∧ below x = true := by
      intro m
      induction m with
      | Leaf => intro h; exact False.elim ((Raw.In_leaf_iff x).mp h)
      | Node height left value right left_ih right_ih =>
          change Raw.InT x (if above value = true then
            if below value = true then
              Raw.join (raw_elements_between above below left) value
                (raw_elements_between above below right)
            else raw_elements_between above below left
          else raw_elements_between above below right) → _
          split
          next habove_value =>
            split
            next hbelow_value =>
              intro h
              rcases (Raw.join_spec
                (raw_elements_between above below left) value
                (raw_elements_between above below right) x).mp h with h | h | h
              · exact ⟨habove value x (Or.inl (E.eq_sym x value h)) habove_value,
                  hbelow value x (Or.inl (E.eq_sym x value h)) hbelow_value⟩
              · exact left_ih h
              · exact right_ih h
            next => exact left_ih
          next => exact right_ih
    exact ⟨hsubset s.this hx, (hprops s.this hx).1, (hprops s.this hx).2⟩
  · rintro ⟨hx, habove_x, hbelow_x⟩
    have hmem : ∀ (m : Raw.tree), Raw.bst m → ∀ x,
        above x = true → below x = true → Raw.InT x m →
        Raw.InT x (raw_elements_between above below m) := by
      intro m hm
      induction hm with
      | BSLeaf =>
          intro x _ _ hxin
          exact False.elim ((Raw.In_leaf_iff x).mp hxin)
      | BSNode height value left right hleft hright hlt hgt left_ih right_ih =>
          intro x habove_x hbelow_x hxin
          change Raw.InT x (if above value = true then
            if below value = true then
              Raw.join (raw_elements_between above below left) value
                (raw_elements_between above below right)
            else raw_elements_between above below left
          else raw_elements_between above below right)
          cases hvalue_above : above value with
          | false =>
              rw [Raw.In_node_iff] at hxin
              cases hxin with
              | inl hxin_left =>
                  have hcontra : above value = true :=
                    habove x value (Or.inr (hlt x hxin_left)) habove_x
                  rw [hvalue_above] at hcontra
                  cases hcontra
              | inr hxin =>
                  cases hxin with
                  | inl hxin_eq =>
                      have hcontra : above value = true :=
                        habove x value (Or.inl hxin_eq) habove_x
                      rw [hvalue_above] at hcontra
                      cases hcontra
                  | inr hxin_right => exact right_ih x habove_x hbelow_x hxin_right
          | true =>
              cases hvalue_below : below value with
              | false =>
                  rw [Raw.In_node_iff] at hxin
                  cases hxin with
                  | inl hxin_left => exact left_ih x habove_x hbelow_x hxin_left
                  | inr hxin =>
                      cases hxin with
                      | inl hxin_eq =>
                          have hcontra : below value = true :=
                            hbelow x value (Or.inl hxin_eq) hbelow_x
                          rw [hvalue_below] at hcontra
                          cases hcontra
                      | inr hxin_right =>
                          have hcontra : below value = true :=
                            hbelow x value (Or.inr (hgt x hxin_right)) hbelow_x
                          rw [hvalue_below] at hcontra
                          cases hcontra
              | true =>
                  apply (Raw.join_spec
                    (raw_elements_between above below left) value
                    (raw_elements_between above below right) x).mpr
                  rw [Raw.In_node_iff] at hxin
                  rcases hxin with hxin | hxin | hxin
                  · exact Or.inr (Or.inl (left_ih x habove_x hbelow_x hxin))
                  · exact Or.inl hxin
                  · exact Or.inr (Or.inr (right_ih x habove_x hbelow_x hxin))
    exact hmem s.this s.is_ok.ok x habove_x hbelow_x hx

end EqSet

namespace EqSet

theorem mem_between_2_proof : mem_between_2 := by
  intro above below habove hbelow x s hx habove_x hbelow_x
  exact CompCert4Lean.Lib.FSetAVLplus.Make.mem_between_2 E above below habove
    hbelow x s hx habove_x hbelow_x

end EqSet

namespace EqSet

private theorem raw_for_all_between_1_aux :
    ∀ (pred above below : elt → Bool),
      PredCompat pred → AboveMonotone above → BelowMonotone below →
      ∀ (m : Raw.tree), Raw.bst m → ∀ x,
        raw_for_all_between pred above below m = true →
          Raw.InT x m → above x = true → below x = true → pred x = true := by
  intro pred above below hpred habove hbelow m hm
  induction hm with
  | BSLeaf =>
      intro x _ hx _ _
      exact False.elim ((Raw.In_leaf_iff x).mp hx)
  | BSNode height value left right hleft hright hlt hgt left_ih right_ih =>
      intro x hfa hx habove_x hbelow_x
      change (if above value = true then
        if below value = true then
          raw_for_all_between pred above below left && pred value &&
            raw_for_all_between pred above below right
        else raw_for_all_between pred above below left
      else raw_for_all_between pred above below right) = true at hfa
      cases hvalue_above : above value with
      | false =>
          simp [hvalue_above] at hfa
          rw [Raw.In_node_iff] at hx
          rcases hx with hx_left | hx_value | hx_right
          · have hcontra : above value = true :=
              habove x value (Or.inr (hlt x hx_left)) habove_x
            rw [hvalue_above] at hcontra
            cases hcontra
          · have hcontra : above value = true :=
              habove x value (Or.inl hx_value) habove_x
            rw [hvalue_above] at hcontra
            cases hcontra
          · exact right_ih x hfa hx_right habove_x hbelow_x
      | true =>
          cases hvalue_below : below value with
          | false =>
              simp [hvalue_above, hvalue_below] at hfa
              rw [Raw.In_node_iff] at hx
              rcases hx with hx_left | hx_value | hx_right
              · exact left_ih x hfa hx_left habove_x hbelow_x
              · have hcontra : below value = true :=
                  hbelow x value (Or.inl hx_value) hbelow_x
                rw [hvalue_below] at hcontra
                cases hcontra
              · have hcontra : below value = true :=
                  hbelow x value (Or.inr (hgt x hx_right)) hbelow_x
                rw [hvalue_below] at hcontra
                cases hcontra
          | true =>
              simp [hvalue_above, hvalue_below] at hfa
              have hfa' :
                  raw_for_all_between pred above below left = true ∧
                    pred value = true ∧
                      raw_for_all_between pred above below right = true := by
                simpa only [Bool.and_eq_true, and_assoc] using hfa
              rcases hfa' with ⟨hleft_fa, hvalue_fa, hright_fa⟩
              rw [Raw.In_node_iff] at hx
              rcases hx with hx_left | hx_value | hx_right
              · exact left_ih x hleft_fa hx_left habove_x hbelow_x
              · simpa [hpred x value hx_value] using hvalue_fa
              · exact right_ih x hright_fa hx_right habove_x hbelow_x

private theorem raw_for_all_between_2_aux :
    ∀ (pred above below : elt → Bool),
      ∀ (m : Raw.tree), Raw.bst m →
        (∀ x, Raw.InT x m → above x = true → below x = true → pred x = true) →
          raw_for_all_between pred above below m = true := by
  intro pred above below m hm
  induction hm with
  | BSLeaf => intro hall; rfl
  | BSNode height value left right hleft hright hlt hgt left_ih right_ih =>
      intro hall
      change (if above value = true then
        if below value = true then
          raw_for_all_between pred above below left && pred value &&
            raw_for_all_between pred above below right
        else raw_for_all_between pred above below left
      else raw_for_all_between pred above below right) = true
      cases hvalue_above : above value with
      | false =>
          simp [hvalue_above]
          apply right_ih
          intro x hx habove_x hbelow_x
          exact hall x (.InRight height left right value hx) habove_x hbelow_x
      | true =>
          cases hvalue_below : below value with
          | false =>
              simp [hvalue_above, hvalue_below]
              apply left_ih
              intro x hx habove_x hbelow_x
              exact hall x (.InLeft height left right value hx) habove_x hbelow_x
          | true =>
              simp only [↓reduceIte]
              rw [Bool.and_eq_true, Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · apply left_ih
                intro x hx habove_x hbelow_x
                exact hall x (.InLeft height left right value hx) habove_x hbelow_x
              · exact hall value (.IsRoot height left right value (E.eq_refl value))
                  hvalue_above hvalue_below
              · apply right_ih
                intro x hx habove_x hbelow_x
                exact hall x (.InRight height left right value hx) habove_x hbelow_x

theorem for_all_between_iff_proof : for_all_between_iff := by
  intro pred above below hpred habove hbelow s
  change raw_for_all_between pred above below s.this = true ↔ _
  constructor
  · intro hfa x hx habove_x hbelow_x
    exact raw_for_all_between_1_aux pred above below hpred habove hbelow
      s.this s.is_ok.ok x hfa hx habove_x hbelow_x
  · intro hall
    exact raw_for_all_between_2_aux pred above below s.this s.is_ok.ok hall

end EqSet

namespace EqSet2

theorem for_all_between_iff_proof : for_all_between_iff := by
  intro pred above below hpred hab hbl s
  constructor
  · intro hraw x hx hax hbx
    have aux : ∀ (m : Raw.tree), Raw.bst m →
        ∀ (x : elt), raw_for_all_between pred above below m = true →
          Raw.InT x m → above x = true → below x = true → pred x = true := by
      intro m hbst
      induction hbst with
      | BSLeaf =>
          intro x hraw hx
          cases hx
      | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
          intro x hraw hx hax hbx
          change CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between
            pred above below (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right) = true at hraw
          rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between.eq_2] at hraw
          split at hraw
          next hav =>
            split at hraw
            next hbv =>
              have hs : (raw_for_all_between pred above below left = true ∧
                  pred value = true) ∧ raw_for_all_between pred above below right = true := by
                simpa only [Bool.and_eq_true] using hraw
              rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
              · exact ihl x hs.1.1 hleftx hax hbx
              · rw [← hpred value x (E.eq_sym x value hxv)]
                exact hs.1.2
              · exact ihr x hs.2 hrightx hax hbx
            next hbv =>
              rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
              · exact ihl x hraw hleftx hax hbx
              · have hbad := hbl x value (Or.inl hxv) hbx
                exact False.elim (hbv hbad)
              · have hbad := hbl x value (Or.inr (hgt x hrightx)) hbx
                exact False.elim (hbv hbad)
          next hav =>
            rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
            · have hbad := hab x value (Or.inr (hlt x hleftx)) hax
              exact False.elim (hav hbad)
            · have hbad := hab x value (Or.inl hxv) hax
              exact False.elim (hav hbad)
            · exact ihr x hraw hrightx hax hbx
    exact aux s.this s.is_ok.ok x hraw hx hax hbx
  · intro h
    have aux : ∀ (m : Raw.tree), Raw.bst m →
        (∀ x, Raw.InT x m → above x = true → below x = true → pred x = true) →
          raw_for_all_between pred above below m = true := by
      intro m hbst
      induction hbst with
      | BSLeaf =>
          intro h
          rfl
      | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
          intro h
          change CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between
            pred above below (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right) = true
          rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_for_all_between.eq_2]
          split
          next hav =>
            split
            next hbv =>
              simp only [Bool.and_eq_true]
              exact ⟨⟨ihl (fun x hx hax hbx =>
                  h x (.InLeft info left right value hx) hax hbx),
                h value (.IsRoot info left right value (E.eq_refl value)) hav hbv⟩,
                ihr (fun x hx hax hbx =>
                  h x (.InRight info left right value hx) hax hbx)⟩
            next hbv =>
              exact ihl (fun x hx hax hbx =>
                h x (.InLeft info left right value hx) hax hbx)
          next hav =>
            exact ihr (fun x hx hax hbx =>
              h x (.InRight info left right value hx) hax hbx)
    exact aux s.this s.is_ok.ok h

end EqSet2

namespace EqSet2

theorem mem_between_2_proof : mem_between_2 := by
  intro above below hab hbl x s hx hax hbx
  have aux : ∀ (m : Raw.tree), Raw.bst m →
      ∀ (x : elt), Raw.InT x m → above x = true → below x = true →
        raw_mem_between above below m = true := by
    intro m hbst
    induction hbst with
    | BSLeaf =>
        intro x hx
        cases hx
    | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
        intro x hx hax hbx
        change CompCert4Lean.Lib.FSetAVLplus.Make.raw_mem_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right) = true
        rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_mem_between.eq_2]
        split
        next hav =>
          split
          next hbv => rfl
          next hnbv =>
            rw [Raw.In_node_iff] at hx
            rcases hx with hx | hx | hx
            · exact ihl x hx hax hbx
            · have hbv' := hbl x value (Or.inl hx) hbx
              exact False.elim (hnbv hbv')
            · have hbv' := hbl x value (Or.inr (hgt x hx)) hbx
              exact False.elim (hnbv hbv')
        next hnav =>
          rw [Raw.In_node_iff] at hx
          rcases hx with hx | hx | hx
          · have hav' := hab x value (Or.inr (hlt x hx)) hax
            exact False.elim (hnav hav')
          · have hav' := hab x value (Or.inl hx) hax
            exact False.elim (hnav hav')
          · exact ihr x hx hax hbx
  exact aux s.this s.is_ok.ok x hx hax hbx

private theorem eqset2_elements_between_subset
    (above below : elt → Bool) :
    ∀ (m : Raw.tree) (x : elt),
      Raw.InT x (raw_elements_between above below m) → Raw.InT x m := by
  intro m
  induction m with
  | Leaf =>
      intro x hx
      cases hx
  | Node info left value right ihl ihr =>
      intro x hx
      change Raw.InT x
        (CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right)) at hx
      rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between.eq_2] at hx
      split at hx
      next hav =>
        split at hx
        next hbv =>
          rcases (Raw.join_spec
            (raw_elements_between above below left) value
            (raw_elements_between above below right) x).mp hx with hroot | hleft | hright
          · exact .IsRoot info left right value hroot
          · exact .InLeft info left right value (ihl x hleft)
          · exact .InRight info left right value (ihr x hright)
        next hbv => exact .InLeft info left right value (ihl x hx)
      next hav => exact .InRight info left right value (ihr x hx)

private theorem eqset2_elements_between_bounds
    (above below : elt → Bool)
    (hab : AboveMonotone above) (hbl : BelowMonotone below) :
    ∀ (m : Raw.tree) (x : elt),
      Raw.InT x (raw_elements_between above below m) →
        above x = true ∧ below x = true := by
  intro m
  induction m with
  | Leaf =>
      intro x hx
      cases hx
  | Node info left value right ihl ihr =>
      intro x hx
      change Raw.InT x
        (CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right)) at hx
      rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between.eq_2] at hx
      split at hx
      next hav =>
        split at hx
        next hbv =>
          rcases (Raw.join_spec
            (raw_elements_between above below left) value
            (raw_elements_between above below right) x).mp hx with hroot | hleft | hright
          · exact ⟨hab value x (Or.inl (E.eq_sym x value hroot)) hav,
              hbl value x (Or.inl (E.eq_sym x value hroot)) hbv⟩
          · exact ihl x hleft
          · exact ihr x hright
        next hbv => exact ihl x hx
      next hav => exact ihr x hx

private theorem eqset2_elements_between_in
    (above below : elt → Bool)
    (hab : AboveMonotone above) (hbl : BelowMonotone below) :
    ∀ (m : Raw.tree) (x : elt), Raw.bst m → Raw.InT x m →
      above x = true → below x = true →
        Raw.InT x (raw_elements_between above below m) := by
  intro m
  intro x hbst
  induction hbst with
  | BSLeaf =>
      intro hx
      cases hx
  | @BSNode info value left right hleft hright hlt hgt ihl ihr =>
      intro hx hax hbx
      change Raw.InT x
        (CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between above below
          (CompCert4Lean.Lib.MSetGenTree.tree.Node info left value right))
      rw [CompCert4Lean.Lib.FSetAVLplus.Make.raw_elements_between.eq_2]
      split
      next hav =>
        split
        next hbv =>
          apply (Raw.join_spec
            (raw_elements_between above below left) value
            (raw_elements_between above below right) x).mpr
          rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
          · exact Or.inr (Or.inl (ihl hleftx hax hbx))
          · exact Or.inl hxv
          · exact Or.inr (Or.inr (ihr hrightx hax hbx))
        next hbv =>
          rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
          · exact ihl hleftx hax hbx
          · have hbad := hbl x value (Or.inl hxv) hbx
            exact False.elim (hbv hbad)
          · have hbad := hbl x value (Or.inr (hgt x hrightx)) hbx
            exact False.elim (hbv hbad)
      next hav =>
        rcases (Raw.In_node_iff info left value right x).mp hx with hleftx | hxv | hrightx
        · have hbad := hab x value (Or.inr (hlt x hleftx)) hax
          exact False.elim (hav hbad)
        · have hbad := hab x value (Or.inl hxv) hax
          exact False.elim (hav hbad)
        · exact ihr hrightx hax hbx

theorem elements_between_iff_proof : elements_between_iff := by
  intro above below hab hbl x s
  change Raw.InT x
      (raw_elements_between above below s.this) ↔
    Raw.InT x s.this ∧ above x = true ∧ below x = true
  constructor
  · intro hx
    exact ⟨eqset2_elements_between_subset above below s.this x hx,
      (eqset2_elements_between_bounds above below hab hbl s.this x hx)⟩
  · rintro ⟨hx, hax, hbx⟩
    exact eqset2_elements_between_in above below hab hbl s.this x s.is_ok.ok hx hax hbx

end EqSet2

namespace DS

theorem law_obligation_proof : law_obligation := by
  constructor
  · constructor
    · intro x
      cases x with
      | OK a => exact EqSet.eq_refl a
      | Error _ => trivial
    · intro x y h
      cases x with
      | OK a =>
          cases y with
          | OK b => exact EqSet.eq_sym a b h
          | Error _ => exact False.elim h
      | Error _ =>
          cases y with
          | OK _ => trivial
          | Error _ => trivial
    · intro x y z hxy hyz
      cases x with
      | Error _ =>
          cases y with
          | Error _ =>
              cases z with
              | Error _ => trivial
              | OK _ =>
                  change False at hyz
                  exact False.elim hyz
          | OK _ =>
              change False at hxy
              exact False.elim hxy
      | OK a =>
          cases y with
          | Error _ =>
              change False at hxy
              exact False.elim hxy
          | OK b =>
              cases z with
              | Error _ =>
                  change False at hyz
                  exact False.elim hyz
              | OK c => exact EqSet.eq_trans a b c hxy hyz
    · intro x y h
      cases x with
      | OK a =>
          cases y with
          | OK b => exact EqSet.equal_2 a b h
          | Error _ =>
              change false = true at h
              cases h
      | Error _ =>
          cases y with
          | OK _ =>
              change false = true at h
              cases h
          | Error _ => trivial
    · intro x y h
      cases x with
      | OK a =>
          cases y with
          | OK b =>
              intro q hq
              exact (h q).mpr hq
          | Error _ => exact False.elim h
      | Error _ => trivial
    · intro x y z hxy hyz
      cases x with
      | Error _ => trivial
      | OK a =>
          cases y with
          | Error _ => exact False.elim hxy
          | OK b =>
              cases z with
              | Error _ => exact False.elim hyz
              | OK c =>
                  intro q hq
                  exact hxy q (hyz q hq)
    · intro x
      cases x with
      | OK a =>
          intro q hq
          exact False.elim (EqSet.empty_1 q hq)
      | Error _ => trivial
    · intro x y
      cases x with
      | OK a =>
          cases y with
          | OK b =>
              intro q hq
              exact EqSet.union_2 a b q hq
          | Error _ => trivial
      | Error _ => trivial
    · intro x y
      cases x with
      | OK a =>
          cases y with
          | OK b =>
              intro q hq
              exact EqSet.union_3 a b q hq
          | Error _ => trivial
      | Error _ => trivial
  · exact CompCert4Lean.Backend.Kildall.NodeSetBackward.law_obligation_proof

end DS

namespace DS

theorem fixpoint_allnodes_solution_proof : ∀ (laws : law_obligation), fixpoint_allnodes_solution laws := by
  intro laws A code successors transf res n instr s hfix hcode hsucc
  exact CompCert4Lean.Backend.Kildall.Backward_Dataflow_Solver.fixpoint_allnodes_solution
    L NodeSetBackward laws.1 laws.2 code successors transf res n instr s hfix hcode hsucc

end DS
