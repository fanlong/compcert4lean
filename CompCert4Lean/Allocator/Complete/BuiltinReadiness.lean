import CompCert4Lean.Allocator.Complete.BridgeAllocation
import CompCert4Lean.Backend.RTLtyping
import CompCert4Lean.Backend.RTLSupportedOps

/-!
# RTL builtin readiness from shapes and typing

`BridgeAllocation.RTLBuiltinReady` mixes two kinds of facts about an RTL
builtin: its operand *shapes* (which builtin, how many operands, which
addressing forms) and the register *classes* of its leaves under the
register typing `env`. The shapes do not mention `env`, so the RTL passes
can carry them (`ShapeReady`). The classes follow from well-typedness
(`wt_instr`'s `wt_Ibuiltin`) and the builtin's declared signature
(`SigReady`), except for the base register of a `BA_addptr` address, which
RTL typing does not constrain (`BasesOK`).

`ready_of_shape` combines the three.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinReadiness

open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Op
open CompCert4Lean.Allocator.Complete.BridgeCompat
open CompCert4Lean.Allocator.Complete.BridgeAllocation
open CompCert4Lean.Lib.Maps

/-! ## Shapes -/

def isBA {A : Type} : builtin_arg A → Bool
  | .BA _ => true
  | _ => false

def isBR : builtin_res Reg → Bool
  | .BR _ => true
  | _ => false

def isNone : builtin_res Reg → Bool
  | .BR_none => true
  | _ => false

/-- The address shapes the bridge's memory builtins accept. -/
def addrShape0 {A : Type} : builtin_arg A → Bool
  | .BA _ | .BA_addrstack _ | .BA_addrglobal _ _ => true
  | .BA_addptr (.BA _) (.BA_int _) | .BA_addptr (.BA _) (.BA_long _) => true
  | _ => false

/-- The shape an operand under Selection's constraint `c` must have. -/
def shapeOK {A : Type} : builtin_arg_constraint → builtin_arg A → Bool
  | .OK_addressing, a | .OK_addrstack, a => addrShape0 a
  | .OK_all, _ | .OK_const, _ => true
  | .OK_default, a => isBA a

/-- `shapeOK` along a constraint list, padded with `OK_default` (as Selection
and Constprop read it). -/
def shapesOK {A : Type} : List builtin_arg_constraint → List (builtin_arg A) → Bool
  | _, [] => true
  | cl, a :: al => shapeOK (cl.headD .OK_default) a && shapesOK cl.tail al

def intNames : List String :=
  ["__builtin_bswap", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
    "__builtin_clz", "__builtin_clzl", "__builtin_clzll",
    "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll",
    "__builtin_read16_reversed", "__builtin_read32_reversed"]
def sqrtNames : List String := ["__builtin_fsqrt", "__builtin_sqrt"]
def fmaNames : List String :=
  ["__builtin_fmadd", "__builtin_fmsub", "__builtin_fnmadd", "__builtin_fnmsub"]
def writeNames : List String := ["__builtin_write16_reversed", "__builtin_write32_reversed"]
def nopNames : List String := ["__builtin_membar", "__builtin_nop", "__builtin_unreachable"]

/-- The operand count and result form of an inline builtin. -/
def inlineShape {A : Type} (name : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string)
    (args : List (builtin_arg A)) (res : builtin_res Reg) : Bool :=
  args.all isBA &&
  ((named name intNames && args.length == 1 && isBR res) ||
    (named name sqrtNames && args.length == 1 && isBR res) ||
    (named name fmaNames && args.length == 3 && isBR res) ||
    (named name writeNames && args.length == 2) ||
    (named name nopNames && args.isEmpty))

/-- Builtins whose operands the bridge checks. -/
def needsShapes : external_function → Bool
  | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. => false
  | _ => true

/-- The `env`-free part of `RTLBuiltinReady`. -/
def ShapeReady {A : Type} (v : Bool) (ef : external_function) (args : List (builtin_arg A))
    (res : builtin_res Reg) : Bool :=
  simpleRes res &&
  (!needsShapes ef || shapesOK (CompCert4Lean.X86.Machregs.builtin_constraints ef) args) &&
  match ef with
  | .EF_memcpy size _ =>
      0 ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ size && args.length == 2 && isNone res
  | .EF_vload _ => args.length == 1 && isBR res
  | .EF_vstore _ => args.length == 2 && isNone res
  | .EF_builtin name _ =>
      if stringEqual name "__builtin_va_start" then
        v && args.length == 1 && args.all isBA && isNone res
      else inlineShape name args res
  | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. => true
  | .EF_annot_val .. => args.length == 1 && args.all isBA && isBR res
  | _ => false

/-! ## Signatures and bases -/

def xclass (t : xtype) : Nat := CompCert4Lean.Allocator.registerClass (proj_xtype t)

/-- (P1, P4) The declared signature of an inline builtin has the register
classes its expansion needs, and volatile accesses are not `Many32`/`Many64`. -/
def SigClassReady : external_function → Bool
  | .EF_builtin name sg =>
      (!named name intNames || (sg.sig_args.all (xclass · == 0) && xclass sg.sig_res == 0)) &&
      (!(named name sqrtNames || named name fmaNames) ||
        (sg.sig_args.all (xclass · == 1) && xclass sg.sig_res == 1)) &&
      (!named name writeNames || sg.sig_args.all (xclass · == 0)) &&
      (!stringEqual name "__builtin_va_start" || sg.sig_args.all (xclass · == 0))
  | .EF_vload c | .EF_vstore c => intChunk c || floatChunk c
  | _ => true

/-- `SigClassReady`, and the declared result type is not `Xany32`, which C never
produces (`NoAny32`: RTLgen gives a builtin whose result is unused a fresh result
register when its result type is not `Xvoid`, and RTL typing gives it that type). -/
def SigReady (ef : external_function) : Bool :=
  SigClassReady ef && CompCert4Lean.Backend.RTLSupportedOps.xtypeNA (ef_sig ef).sig_res

/-- (P6) Base registers of `BA_addptr` addresses are integer registers. -/
def BasesOK (env : Env) (args : List (builtin_arg Reg)) : Bool :=
  args.all fun
    | .BA_addptr (.BA r) _ => cls env 0 r
    | _ => true

/-! ## From shapes and typing to readiness -/

open CompCert4Lean.Backend.RTLtyping

theorem regArgs_of_types {env : Env} {c : Nat} :
    ∀ (args : List (builtin_arg Reg)) (ts : List xtype), args.all isBA = true →
      args.map (type_of_builtin_arg env) = ts.map proj_xtype → ts.all (xclass · == c) = true →
      args.all (regArg env c) = true
  | [], _, _, _, _ => rfl
  | a :: as, [], _, h, _ => by simp at h
  | a :: as, t :: ts, ha, h, hc => by
      simp only [List.all_cons, Bool.and_eq_true, List.map_cons, List.cons.injEq] at ha h hc ⊢
      refine ⟨?_, regArgs_of_types as ts ha.2 h.2 hc.2⟩
      cases a <;> simp [isBA] at ha
      simp only [type_of_builtin_arg] at h
      simp [regArg, cls, ← hc.1, xclass, h.1]

theorem args1_of {env : Env} {c : Nat} {args : List (builtin_arg Reg)}
    (h : args.all (regArg env c) = true) (hl : args.length = 1) : args1 env c args = true := by
  match args, hl with
  | [a], _ => simpa [args1] using h

theorem args2_of {env : Env} {c : Nat} {args : List (builtin_arg Reg)}
    (h : args.all (regArg env c) = true) (hl : args.length = 2) : args2 env c args = true := by
  match args, hl with
  | [a, b], _ => simpa [args2] using h

theorem args3_of {env : Env} {c : Nat} {args : List (builtin_arg Reg)}
    (h : args.all (regArg env c) = true) (hl : args.length = 3) : args3 env c args = true := by
  match args, hl with
  | [a, b, d], _ => simpa [args3, Bool.and_assoc] using h

theorem regRes_of {env : Env} {c : Nat} {res : builtin_res Reg} {t : xtype}
    (hb : isBR res = true) (h : type_of_builtin_res env res = proj_xtype t) (hc : xclass t = c) :
    regRes env c res = true := by
  cases res <;> simp [isBR] at hb
  simp only [type_of_builtin_res] at h
  simp [regRes, cls, ← hc, xclass, h]

theorem inline_of_shape {env : Env} {name} {sg : signature} {args : List (builtin_arg Reg)}
    {res : builtin_res Reg} (hs : inlineShape name args res = true)
    (hsig : SigClassReady (.EF_builtin name sg) = true)
    (hargs : args.map (type_of_builtin_arg env) = proj_sig_args sg)
    (hres : type_of_builtin_res env res = proj_sig_res sg) :
    inlineReady env name args res = true := by
  unfold inlineShape at hs
  unfold SigClassReady at hsig
  unfold proj_sig_args at hargs
  unfold proj_sig_res at hres
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff] at hs hsig
  obtain ⟨hall, hs⟩ := hs
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, _⟩ := hsig
  unfold inlineReady
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  rcases hs with ((((⟨⟨hn, hl⟩, hb⟩ | ⟨⟨hn, hl⟩, hb⟩) | ⟨⟨hn, hl⟩, hb⟩) | ⟨hn, hl⟩) | ⟨hn, hl⟩)
  · rcases h0 with h0 | ⟨ha, hr⟩
    · simp [intNames] at h0 hn; rw [hn] at h0; cases h0
    refine .inl (.inl (.inl (.inl ⟨⟨hn, args1_of (regArgs_of_types _ _ hall hargs ha) hl⟩,
      regRes_of hb hres hr⟩)))
  · rcases h1 with h1 | ⟨ha, hr⟩
    · simp [sqrtNames] at h1 hn; rw [hn] at h1; cases h1.1
    refine .inl (.inl (.inl (.inr ⟨⟨hn, args1_of (regArgs_of_types _ _ hall hargs ha) hl⟩,
      regRes_of hb hres hr⟩)))
  · rcases h1 with h1 | ⟨ha, hr⟩
    · simp [fmaNames] at h1 hn; rw [hn] at h1; cases h1.2
    refine .inl (.inl (.inr ⟨⟨hn, args3_of (regArgs_of_types _ _ hall hargs ha) hl⟩,
      regRes_of hb hres hr⟩))
  · rcases h2 with h2 | ha
    · simp [writeNames] at h2 hn; rw [hn] at h2; cases h2
    exact .inl (.inr ⟨hn, args2_of (regArgs_of_types _ _ hall hargs ha) hl⟩)
  · exact .inr ⟨hn, hl⟩

def baseOK (env : Env) : builtin_arg Reg → Bool
  | .BA_addptr (.BA r) _ => cls env 0 r
  | _ => true

theorem cls_ptr {env : Env} {r : Reg} (h : env r = Tptr) : cls env 0 r = true := by
  unfold cls; rw [h]; rfl

theorem addr_of {env : Env} {a : builtin_arg Reg} (hs : addrShape0 a = true)
    (ht : type_of_builtin_arg env a = Tptr) (hb : baseOK env a = true) :
    addrShape env a = true := by
  cases a with
  | BA r => exact cls_ptr ht
  | BA_addrstack _ | BA_addrglobal _ _ => rfl
  | BA_addptr a1 a2 =>
      cases a1 <;> simp [addrShape0] at hs
      cases a2 <;> simp [addrShape0] at hs <;> exact hb
  | _ => simp [addrShape0] at hs

theorem chunk_of {env : Env} {c : memory_chunk} {r : Reg} (hc : (intChunk c || floatChunk c) = true)
    (h : env r = proj_xtype (xtype_of_chunk c)) : chunkClass env c r = true := by
  cases c <;> simp [intChunk, floatChunk] at hc <;>
    simp [chunkClass, cls, h, intChunk, floatChunk, xtype_of_chunk, proj_xtype,
      CompCert4Lean.Allocator.registerClass]

theorem bases_of {env : Env} {args : List (builtin_arg Reg)} (h : BasesOK env args = true) :
    ∀ a ∈ args, baseOK env a = true := by
  intro a ha
  have := List.all_eq_true.mp h a ha
  cases a <;> try rfl
  rename_i a1 a2
  cases a1 <;> first | rfl | exact this

/-- **Readiness from shapes, typing and signatures.** -/
theorem ready_of_shape {cfg f} {v : Bool} {env : Env} {ef : external_function}
    {args : List (builtin_arg Reg)} {res : builtin_res Reg} {s}
    (hwt : wt_instr cfg f env (.Ibuiltin ef args res s)) (hsig : SigReady ef = true)
    (hb : BasesOK env args = true) (hs : ShapeReady v ef args res = true) :
    RTLBuiltinReady v env ef args res = true := by
  replace hsig := ((Bool.and_eq_true _ _).mp hsig).1
  cases hwt with
  | wt_Ibuiltin _ _ _ _ hargs hres _ =>
  have hb' := bases_of hb
  unfold ShapeReady at hs
  unfold RTLBuiltinReady
  simp only [Bool.and_eq_true] at hs ⊢
  obtain ⟨⟨hsr, hsh⟩, hs⟩ := hs
  refine ⟨hsr, ?_⟩
  cases ef with
  | EF_memcpy size al =>
      dsimp only at hs hargs ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs ⊢
      obtain ⟨⟨hz, hl⟩, hn⟩ := hs
      match args, hl, res, hn with
      | [d, s'], _, .BR_none, _ =>
        simp only [needsShapes, Bool.not_true, Bool.false_or,
          CompCert4Lean.X86.Machregs.builtin_constraints, shapesOK, shapeOK,
          List.headD, List.tail, Bool.and_true, Bool.and_eq_true] at hsh
        simp only [List.map, proj_sig_args, ef_sig, proj_xtype, List.cons.injEq] at hargs
        refine ⟨hz, ?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨addr_of hsh.1 hargs.1 (hb' _ (by simp)), addr_of hsh.2 hargs.2.1 (hb' _ (by simp))⟩
  | EF_vload chunk =>
      dsimp only at hs hres hsig ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hl, hn⟩ := hs
      match args, hl, res, hn with
      | [a], _, .BR r, _ =>
        simp only [needsShapes, Bool.not_true, Bool.false_or,
          CompCert4Lean.X86.Machregs.builtin_constraints, shapesOK, shapeOK,
          List.headD, List.tail, Bool.and_true] at hsh
        simp only [List.map, proj_sig_args, ef_sig, proj_xtype, List.cons.injEq] at hargs
        simp only [type_of_builtin_res, proj_sig_res, ef_sig] at hres
        simp only [Bool.and_eq_true]
        exact ⟨addr_of hsh hargs.1 (hb' _ (by simp)), chunk_of hsig hres⟩
  | EF_vstore chunk =>
      dsimp only at hs hres hsig ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hl, hn⟩ := hs
      match args, hl, res, hn with
      | [a, b], _, .BR_none, _ =>
        simp only [needsShapes, Bool.not_true, Bool.false_or,
          CompCert4Lean.X86.Machregs.builtin_constraints, shapesOK, shapeOK,
          List.headD, List.tail, Bool.and_true, Bool.and_eq_true] at hsh
        simp only [List.map, proj_sig_args, ef_sig, List.cons.injEq] at hargs
        obtain ⟨ha, hbs⟩ := hsh
        cases b <;> simp [isBA] at hbs
        have h1 := hargs.1
        simp only [type_of_builtin_arg] at hargs
        simp only [Bool.and_eq_true]
        exact ⟨addr_of ha (by simpa [proj_xtype] using h1) (hb' _ (by simp)),
          chunk_of hsig hargs.2.1⟩
  | EF_builtin name sg =>
      dsimp only at hs hargs hres hsig ⊢
      by_cases hv : stringEqual name "__builtin_va_start" = true
      · simp only [hv, ite_true, Bool.and_eq_true, beq_iff_eq] at hs ⊢
        obtain ⟨⟨⟨hvv, hl⟩, hall⟩, hn⟩ := hs
        refine ⟨hvv, ?_⟩
        have hva : sg.sig_args.all (xclass · == 0) = true := by
          unfold SigClassReady at hsig
          simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsig
          exact hsig.2
        match args, hl, res, hn with
        | [a], _, .BR_none, _ =>
          have := regArgs_of_types [a] sg.sig_args hall hargs hva
          cases a <;> simp [isBA] at hall
          simpa [regArg] using this
      · simp only [hv, ite_false, Bool.false_eq_true] at hs ⊢
        exact inline_of_shape hs hsig hargs hres
  | EF_annot_val kind text targ =>
      dsimp only at hs hargs hres ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨hl, hall⟩, hn⟩ := hs
      match args, hl, res, hn with
      | [.BA a], _, .BR d, _ =>
        simp only [List.map, proj_sig_args, ef_sig, List.cons.injEq, type_of_builtin_arg] at hargs
        simp only [type_of_builtin_res, proj_sig_res, ef_sig] at hres
        cases targ <;> simp [cls, hargs.1, hres, CompCert4Lean.Allocator.registerClass, inj_type,
          proj_xtype]
      | [.BA_int _], _, _, _ | [.BA_long _], _, _, _ | [.BA_float _], _, _, _
      | [.BA_single _], _, _, _ | [.BA_loadstack ..], _, _, _ | [.BA_addrstack _], _, _, _
      | [.BA_loadglobal ..], _, _, _ | [.BA_addrglobal ..], _, _, _
      | [.BA_splitlong ..], _, _, _ | [.BA_addptr ..], _, _, _ => simp [isBA] at hall
  | EF_annot _ _ _ | EF_debug _ _ _ | EF_inline_asm _ _ _ => rfl
  | EF_external _ _ | EF_runtime _ _ | EF_malloc | EF_free => simp at hs

/-! ## Functions -/

abbrev RTLFun := CompCert4Lean.Backend.RTL.function

/-- Every builtin of `f` has a ready shape and a ready signature. Neither
mentions register types, so the RTL passes can carry this. -/
def ShapesReady (f : RTLFun) : Prop :=
  ∀ pc ef args res s, CompCert4Lean.Lib.Maps.PTree.get pc f.fn_code =
      some (.Ibuiltin ef args res s) →
    ShapeReady f.fn_sig.sig_cc.cc_vararg.isSome ef args res = true ∧ SigReady ef = true

/-- (P6) Every `BA_addptr` base register of a builtin of `f` is an integer
register under `env`. -/
def BasesReady (f : RTLFun) (env : Env) : Prop :=
  ∀ pc ef args res s, CompCert4Lean.Lib.Maps.PTree.get pc f.fn_code =
      some (.Ibuiltin ef args res s) → BasesOK env args = true

theorem rtlBuiltinsReady_of {cfg} {f : RTLFun} {env : Env} (hwt : wt_function cfg f env)
    (hs : ShapesReady f) (hb : BasesReady f env) : RTLBuiltinsReady f env := by
  intro pc ef args res s hpc
  obtain ⟨h1, h2⟩ := hs pc ef args res s hpc
  exact ready_of_shape (hwt.wt_instrs pc _ hpc) h2 (hb pc ef args res s hpc) h1

/-- `ShapesReady`, as a check (`--allocator-report` field `builtinShapesReady`). -/
def shapesReadyB (f : RTLFun) : Bool :=
  (PTree.elements f.fn_code).all fun
    | (_, .Ibuiltin ef args res _) =>
        ShapeReady f.fn_sig.sig_cc.cc_vararg.isSome ef args res && SigReady ef
    | _ => true

/-- `BasesReady`, as a check (`--allocator-report` field `builtinBasesOK`). -/
def basesReadyB (f : RTLFun) (env : Env) : Bool :=
  (PTree.elements f.fn_code).all fun
    | (_, .Ibuiltin _ args _ _) => BasesOK env args
    | _ => true

theorem shapesReady_of_check (f : RTLFun) (h : shapesReadyB f = true) : ShapesReady f := by
  intro pc ef args res s hpc
  have := List.all_eq_true.mp h _ (PTree.elements_correct_proof f.fn_code pc hpc)
  simpa using this

theorem basesReady_of_check (f : RTLFun) (env : Env) (h : basesReadyB f env = true) :
    BasesReady f env := by
  intro pc ef args res s hpc
  exact List.all_eq_true.mp h _ (PTree.elements_correct_proof f.fn_code pc hpc)

end CompCert4Lean.Allocator.Complete.BuiltinReadiness