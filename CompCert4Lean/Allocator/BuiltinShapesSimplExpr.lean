import CompCert4Lean.Allocator.BuiltinShapesSimpl
import CompCert4Lean.Cfrontend.SimplExpr
import CompCert4Lean.Cfrontend.CminorgenSupportedOps

/-!
# The builtin frontend premise on Csyntax

`CsyntaxReadyProgram` states the builtin premise on the C abstract syntax.
SimplExpr gives a builtin or call a result temporary unless it is evaluated
for its effects only, so the premise follows SimplExpr's destinations: `eff`
says whether the expression is evaluated for effects. The volatile loads and
stores SimplExpr adds (`EF_vload`, `EF_vstore`) are always ready.
-/

namespace CompCert4Lean.Allocator.BuiltinShapesSimplExpr

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Cfrontend.SimplExpr
open CompCert4Lean.Allocator.BuiltinShapesSelection (FrontReady)
open CompCert4Lean.Allocator.BuiltinShapesClight

abbrev CyExpr := CompCert4Lean.Cfrontend.Csyntax.expr
abbrev CyList := CompCert4Lean.Cfrontend.Csyntax.exprlist
abbrev CyStmt := CompCert4Lean.Cfrontend.Csyntax.statement
abbrev CyLbl := CompCert4Lean.Cfrontend.Csyntax.labeled_statements
abbrev CyDefmap :=
  PTree.t (globdef CompCert4Lean.Cfrontend.Csyntax.fundef CompCert4Lean.Cfrontend.Ctypes.type)

/-! ## Results of the same form -/

theorem front_some (v : Bool) (ef : external_function) (n : Nat) (a b : ident) :
    FrontReady v ef n (some a) = FrontReady v ef n (some b) := by
  cases ef <;> simp [FrontReady, BuiltinShapesSelection.lowered, BuiltinShapesSelection.DefaultReady,
    BuiltinReadiness.ShapeReady, BuiltinShapesRTLgen.resShape,
    CompCert4Lean.Backend.Selection.sel_builtin_res, BridgeAllocation.simpleRes,
    BuiltinReadiness.isBR, BuiltinReadiness.isNone, BuiltinReadiness.inlineShape]

theorem vload_ready (v : Bool) (chunk : memory_chunk) (t : ident)
    (hc : CompCert4Lean.Backend.RTLSupportedOps.chunkOK chunk = true) :
    FrontReady v (.EF_vload chunk) 1 (some t) = true := by
  cases chunk <;> simp_all [FrontReady, BuiltinShapesSelection.lowered,
    BuiltinShapesSelection.DefaultReady, BuiltinReadiness.ShapeReady, BuiltinReadiness.SigReady, BuiltinReadiness.SigClassReady,
    CompCert4Lean.Backend.RTLSupportedOps.xtypeNA, xtype_of_chunk,
    BuiltinShapesRTLgen.resShape, ef_sig, CompCert4Lean.X86.Machregs.builtin_constraints,
    BuiltinReadiness.shapesOK, BuiltinReadiness.shapeOK, BuiltinReadiness.addrShape0,
    BuiltinReadiness.needsShapes, BuiltinReadiness.isBR, BridgeAllocation.simpleRes,
    CompCert4Lean.Backend.Selection.sel_builtin_res, BridgeCompat.intChunk, BridgeCompat.floatChunk,
    CompCert4Lean.Backend.RTLSupportedOps.chunkOK]

theorem vstore_ready (v : Bool) (chunk : memory_chunk)
    (hc : CompCert4Lean.Backend.RTLSupportedOps.chunkOK chunk = true) :
    FrontReady v (.EF_vstore chunk) 2 none = true := by
  cases chunk <;> simp_all [FrontReady, BuiltinShapesSelection.lowered,
    BuiltinShapesSelection.DefaultReady, BuiltinReadiness.ShapeReady, BuiltinReadiness.SigReady, BuiltinReadiness.SigClassReady,
    CompCert4Lean.Backend.RTLSupportedOps.xtypeNA, xtype_of_chunk,
    BuiltinShapesRTLgen.resShape, ef_sig, CompCert4Lean.X86.Machregs.builtin_constraints,
    BuiltinReadiness.shapesOK, BuiltinReadiness.shapeOK, BuiltinReadiness.addrShape0,
    BuiltinReadiness.needsShapes, BuiltinReadiness.isBA, BuiltinReadiness.isNone,
    BridgeAllocation.simpleRes,
    CompCert4Lean.Backend.Selection.sel_builtin_res, BridgeCompat.intChunk, BridgeCompat.floatChunk,
    CompCert4Lean.Backend.RTLSupportedOps.chunkOK]

theorem volatile_chunkOK (ty bf chunk) (h : chunk_for_volatile_type ty bf = some chunk) :
    CompCert4Lean.Backend.RTLSupportedOps.chunkOK chunk = true := by
  unfold chunk_for_volatile_type at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · cases h; exact CompCert4Lean.Cfrontend.CminorgenSupportedOps.access_mode_chunkOK _ _ hc
      · cases h
    · cases h
  · cases h


/-! ## The Csyntax predicate -/

/-- The result of a builtin or call evaluated for its effects only is dropped. -/
def rs (eff : Bool) : Option ident := if eff then none else some .xH

def isEff : destination → Bool
  | .For_effects => true
  | _ => false

/-- The global a callee names, through the casts, dereferences and address-ofs
that SimplExpr and Cshmgen see through. -/
def csyHead : CyExpr → Option ident
  | .Evar x _ => some x
  | .Ederef r _ | .Eaddrof r _ | .Ecast r _ | .Evalof r _ => csyHead r
  | .Ecomma _ r _ => csyHead r
  | _ => none

def cyLen : CyList → Nat
  | .Enil => 0
  | .Econs _ rl => cyLen rl + 1

section Pred
variable (dm : CyDefmap)

def cyCallReady (v : Bool) (callee : Option ident) (n : Nat) (eff : Bool) : Bool :=
  match callee with
  | some id =>
      match PTree.get id dm with
      | some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef _ _ _)) =>
          !ef_inline ef || FrontReady v ef n (rs eff)
      | _ => true
  | none => true

mutual
/-- Every builtin and inlined call of a C expression is `FrontReady`; `eff`
says whether the expression is evaluated for its effects only. -/
def cyReady (v : Bool) (eff : Bool) : CyExpr → Bool
  | .Ebuiltin ef _ rl _ => FrontReady v ef (cyLen rl) (rs eff) && cyListReady v rl
  | .Ecall r1 rl _ =>
      cyCallReady dm v (csyHead r1) (cyLen rl) eff && cyReady v false r1 && cyListReady v rl
  | .Ecast r _ => cyReady v eff r
  | .Eseqand r1 r2 _ | .Eseqor r1 r2 _ => cyReady v false r1 && cyReady v eff r2
  | .Econdition r1 r2 r3 _ => cyReady v false r1 && cyReady v eff r2 && cyReady v eff r3
  | .Ecomma r1 r2 _ => cyReady v true r1 && cyReady v eff r2
  | .Efield r _ _ | .Evalof r _ | .Ederef r _ | .Eaddrof r _ | .Eunop _ r _
  | .Epostincr _ r _ | .Eparen r _ _ => cyReady v false r
  | .Ebinop _ r1 r2 _ | .Eassign r1 r2 _ | .Eassignop _ r1 r2 _ _ =>
      cyReady v false r1 && cyReady v false r2
  | .Eval .. | .Evar .. | .Esizeof .. | .Ealignof .. | .Eloc .. => true

def cyListReady (v : Bool) : CyList → Bool
  | .Enil => true
  | .Econs r rl => cyReady v false r && cyListReady v rl
end

mutual
def cyStmtReady (v : Bool) : CyStmt → Bool
  | .Sdo e => cyReady dm v true e
  | .Ssequence a b => cyStmtReady v a && cyStmtReady v b
  | .Sifthenelse e a b => cyReady dm v false e && cyStmtReady v a && cyStmtReady v b
  | .Swhile e s | .Sdowhile e s => cyReady dm v false e && cyStmtReady v s
  | .Sfor a e b c =>
      cyStmtReady v a && cyReady dm v false e && cyStmtReady v b && cyStmtReady v c
  | .Sreturn (some e) => cyReady dm v false e
  | .Sswitch e ls => cyReady dm v false e && cyLblReady v ls
  | .Slabel _ s => cyStmtReady v s
  | .Sskip | .Sbreak | .Scontinue | .Sreturn none | .Sgoto _ => true

def cyLblReady (v : Bool) : CyLbl → Bool
  | .LSnil => true
  | .LScons _ s rest => cyStmtReady v s && cyLblReady v rest
end

end Pred

/-- The builtin frontend premise on C abstract syntax. -/
def CsyntaxReadyProgram (p : CompCert4Lean.Cfrontend.Csyntax.program) : Prop :=
  ∀ i f, (i, Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.Internal f)) ∈ p.prog_defs →
    cyStmtReady (prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p))
      f.fn_callconv.cc_vararg.isSome f.fn_body = true

/-! ## The SimplExpr monad -/

theorem bind_res {A B : Type} {x : mon A} {f : A → mon B} {g g'' : generator} {b : B} {h}
    (H : CompCert4Lean.Cfrontend.SimplExpr.bind x f g = .Res b g'' h) :
    ∃ (a : A) (g' : generator) (h1 : _) (h2 : _),
      x g = .Res a g' h1 ∧ f a g' = .Res b g'' h2 := by
  cases h1 : x g with
  | Err m => simp [CompCert4Lean.Cfrontend.SimplExpr.bind, h1] at H
  | Res a g' p1 =>
      cases h2 : f a g' with
      | Err m => simp [CompCert4Lean.Cfrontend.SimplExpr.bind, h1, h2] at H
      | Res b' g3 p2 =>
          simp only [CompCert4Lean.Cfrontend.SimplExpr.bind, h1, h2] at H
          cases H
          exact ⟨a, g', p1, p2, rfl, h2⟩

/-! ## Generated statements -/

section Gen
variable (dm' : LDefmap) (v : Bool)

def RL (sl : List LStmt) : Prop := ∀ s ∈ sl, clReady dm' v s = true

theorem RL_nil : RL dm' v [] := fun _ h => nomatch h

theorem RL_append {a b} : RL dm' v (a ++ b) ↔ RL dm' v a ∧ RL dm' v b := by
  simp only [RL, List.mem_append]
  exact ⟨fun h => ⟨fun s hs => h s (.inl hs), fun s hs => h s (.inr hs)⟩,
    fun h s hs => hs.elim (h.1 s) (h.2 s)⟩

theorem RL_cons {s l} : RL dm' v (s :: l) ↔ clReady dm' v s = true ∧ RL dm' v l := by
  simp only [RL, List.mem_cons]
  exact ⟨fun h => ⟨h s (.inl rfl), fun s' hs => h s' (.inr hs)⟩,
    fun h s' hs => hs.elim (fun e => e ▸ h.1) (h.2 s')⟩

theorem do_set_ready : ∀ sd a, RL dm' v (do_set sd a)
  | .SDbase .., _ => (RL_cons dm' v).2 ⟨rfl, RL_nil dm' v⟩
  | .SDcons _ _ _ sd, _ => (RL_cons dm' v).2 ⟨rfl, do_set_ready sd _⟩

theorem finish_ready (dst sl a) (h : RL dm' v sl) : RL dm' v (finish dst sl a).1 := by
  cases dst <;> simp only [finish]
  · exact h
  · exact h
  · exact (RL_append dm' v).2 ⟨h, do_set_ready dm' v _ _⟩

theorem finish_snd (dst sl a) : (finish dst sl a).2 = a := by cases dst <;> rfl

theorem makeseq_rec_ready : ∀ (l : List LStmt) s, clReady dm' v s = true → RL dm' v l →
    clReady dm' v (makeseq_rec s l) = true
  | [], s, hs, _ => hs
  | s' :: l, s, hs, hl => by
      have := (RL_cons dm' v).1 hl
      exact makeseq_rec_ready l _ (by simp [clReady, hs, this.1]) this.2

theorem makeseq_ready (l) (h : RL dm' v l) : clReady dm' v (makeseq l) = true :=
  makeseq_rec_ready dm' v l _ rfl h

theorem make_set_ready (bf t l) : clReady dm' v (make_set bf t l) = true := by
  unfold make_set
  split
  · rfl
  · rename_i chunk hc
    exact vload_ready v chunk t (volatile_chunkOK _ _ _ hc)

theorem make_assign_ready (bf l r) : clReady dm' v (make_assign bf l r) = true := by
  unfold make_assign
  split
  · rfl
  · rename_i chunk hc
    exact vstore_ready v chunk (volatile_chunkOK _ _ _ hc)

theorem valof_ready (ce ty l) {g g' p h} (H : transl_valof ce ty l g = .Res p g' h) :
    RL dm' v p.1 ∧ ∀ id, clHead p.2 = some id → clHead l = some id := by
  unfold transl_valof at H
  split at H
  · obtain ⟨t, g1, _, _, h1, h2⟩ := bind_res H
    obtain ⟨bf, g2, _, _, h3, h4⟩ := bind_res h2
    cases h4
    exact ⟨(RL_cons dm' v).2 ⟨make_set_ready dm' v _ _ _, RL_nil dm' v⟩,
      fun _ h => by simp [clHead] at h⟩
  · cases H
    exact ⟨RL_nil dm' v, fun _ h => h⟩

variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

theorem makeif_ready (a s1 s2) (h1 : clReady dm' v s1 = true) (h2 : clReady dm' v s2 = true) :
    clReady dm' v (makeif a s1 s2) = true := by
  unfold makeif
  repeat' split
  all_goals first | exact h1 | exact h2 | simp [clReady, h1, h2]

end Gen

theorem deref_head (a t id) (h : clHead (Ederef' a t) = some id) : clHead a = some id := by
  unfold Ederef' at h
  split at h
  · split at h
    · simpa [clHead] using h
    · simpa [clHead] using h
  · simpa [clHead] using h

theorem addrof_head (a t id) (h : clHead (Eaddrof' a t) = some id) : clHead a = some id := by
  unfold Eaddrof' at h
  split at h
  · split at h
    · simpa [clHead] using h
    · simpa [clHead] using h
  · simpa [clHead] using h


/-! ## Expressions -/

section Expr
variable (dm : CyDefmap) (dm' : LDefmap) (v : Bool)
  (hdm : ∀ id ef a r c, PTree.get id dm' =
      some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)) →
    PTree.get id dm = some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)))
  [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

omit c64 c32 in
include hdm in
theorem call_ready (r1 : CyExpr) (fn : LExpr) (n) (eff : Bool) (t : Option ident)
    (ht : t = rs eff ∨ (eff = false ∧ t.isSome))
    (hh : ∀ id, clHead fn = some id → csyHead r1 = some id)
    (h : cyCallReady dm v (csyHead r1) n eff = true) :
    clCallReady dm' v (clHead fn) n t = true := by
  cases hc : clHead fn with
  | none => rfl
  | some id =>
      rw [hh id hc] at h
      unfold clCallReady
      unfold cyCallReady at h
      dsimp only at h ⊢
      cases hg : PTree.get id dm' with
      | none => rfl
      | some g =>
          rcases g with (_ | ⟨ef, a, r, c⟩) | _
          · rfl
          · erw [hdm _ _ _ _ _ hg] at h
            rcases ht with rfl | ⟨rfl, ht⟩
            · exact h
            · obtain ⟨t', rfl⟩ := Option.isSome_iff_exists.1 ht
              simpa [rs, front_some v ef n t' .xH] using h
          · rfl

omit c64 c32 in
theorem builtin_ready (ef n) (eff : Bool) (t : Option ident)
    (ht : t = rs eff ∨ (eff = false ∧ t.isSome))
    (h : FrontReady v ef n (rs eff) = true) : FrontReady v ef n t = true := by
  rcases ht with rfl | ⟨rfl, ht⟩
  · exact h
  · obtain ⟨t', rfl⟩ := Option.isSome_iff_exists.1 ht
    simpa [rs, front_some v ef n t' .xH] using h

include hdm in
mutual
theorem transl_expr_ready (ce) : ∀ (e : CyExpr) (dst : destination) {g g' p h},
    transl_expr ce dst e g = .Res p g' h → cyReady dm v (isEff dst) e = true →
    RL dm' v p.1 ∧ ∀ id, clHead p.2 = some id → csyHead e = some id
  | .Eloc _ _ _ _, _, _, _, _, _, H, _ => by cases H
  | .Eparen _ _ _, _, _, _, _, _, H, _ => by cases H
  | .Evar _ _, dst, _, _, _, _, H, _ => by
      simp only [transl_expr, ret] at H; cases H
      exact ⟨finish_ready dm' v _ _ _ (RL_nil dm' v), fun _ h => by
        simpa [finish_snd, clHead, csyHead] using h⟩
  | .Esizeof _ _, dst, _, _, _, _, H, _ | .Ealignof _ _, dst, _, _, _, _, H, _ => by
      simp only [transl_expr, ret] at H; cases H
      exact ⟨finish_ready dm' v _ _ _ (RL_nil dm' v), fun _ h => by
        simp [finish_snd, clHead] at h⟩
  | .Eval val _, dst, _, _, _, _, H, _ => by
      cases val <;> simp only [transl_expr, ret, error] at H <;> cases H <;>
        exact ⟨finish_ready dm' v _ _ _ (RL_nil dm' v), fun _ h => by
          simp [finish_snd, clHead] at h⟩
  | .Ederef r _, dst, _, _, _, _, H, hr => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      have i1 := transl_expr_ready ce r .For_val h1 hr
      exact ⟨finish_ready dm' v _ _ _ i1.1, fun id h => by
        rw [finish_snd] at h; exact i1.2 id (deref_head _ _ _ h)⟩
  | .Eaddrof r _, dst, _, _, _, _, H, hr => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      have i1 := transl_expr_ready ce r .For_val h1 hr
      exact ⟨finish_ready dm' v _ _ _ i1.1, fun id h => by
        rw [finish_snd] at h; exact i1.2 id (addrof_head _ _ _ h)⟩
  | .Efield r _ _, dst, _, _, _, _, H, hr | .Eunop _ r _, dst, _, _, _, _, H, hr => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      have i1 := transl_expr_ready ce r .For_val h1 hr
      exact ⟨finish_ready dm' v _ _ _ i1.1, fun id h => by simp [finish_snd, clHead] at h⟩
  | .Ebinop _ r1 r2 _, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have i1 := transl_expr_ready ce r1 .For_val h1 hr.1
      have i2 := transl_expr_ready ce r2 .For_val h3 hr.2
      exact ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i1.1, i2.1⟩),
        fun id h => by simp [finish_snd, clHead] at h⟩
  | .Evalof l _, dst, _, _, _, _, H, hr => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have i1 := transl_expr_ready ce l .For_val h1 hr
      have i2 := valof_ready dm' v _ _ _ h3
      exact ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i1.1, i2.1⟩), fun id h => by
        rw [finish_snd] at h; simpa [csyHead] using i1.2 id (i2.2 id h)⟩
  | .Ecast r ty, dst, _, _, _, _, H, hr => by
      cases dst with
      | For_effects =>
          have i := transl_expr_ready ce r .For_effects H hr
          exact ⟨i.1, fun id h => by simpa [csyHead] using i.2 id h⟩
      | _ =>
          simp only [transl_expr] at H
          obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
          cases h2
          have i1 := transl_expr_ready ce r .For_val h1 hr
          exact ⟨finish_ready dm' v _ _ _ i1.1, fun id h => by
            rw [finish_snd] at h; simpa [clHead, csyHead] using i1.2 id h⟩
  | .Ecomma r1 r2 _, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have i1 := transl_expr_ready ce r1 .For_effects h1 hr.1
      have i2 := transl_expr_ready ce r2 dst h3 hr.2
      exact ⟨(RL_append dm' v).2 ⟨i1.1, i2.1⟩, fun id h => by
        simpa [csyHead] using i2.2 id h⟩
  | .Eseqand r1 r2 ty, dst, _, _, _, _, H, hr | .Eseqor r1 r2 ty, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      have i1 := transl_expr_ready ce r1 .For_val h1 hr.1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have i2 := transl_expr_ready ce r2 _ h5 hr.2
          cases h6
          refine ⟨(RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2 ⟨?_, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead] at h⟩
          exact makeif_ready dm' v _ _ _ (by first | exact makeseq_ready dm' v _ i2.1 | rfl)
            (by first | exact makeseq_ready dm' v _ i2.1 | rfl)
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          have i2 := transl_expr_ready ce r2 _ h5 hr.2
          cases h6
          refine ⟨(RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2 ⟨?_, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
          exact makeif_ready dm' v _ _ _ (by first | exact makeseq_ready dm' v _ i2.1 | rfl)
            (by first | exact makeseq_ready dm' v _ i2.1 | rfl)
      | For_set sd =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have i2 := transl_expr_ready ce r2 _ h5 hr.2
          cases h6
          refine ⟨(RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2 ⟨?_, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
          exact makeif_ready dm' v _ _ _
            (by first | exact makeseq_ready dm' v _ i2.1
                      | exact makeseq_ready dm' v _ (do_set_ready dm' v _ _))
            (by first | exact makeseq_ready dm' v _ i2.1
                      | exact makeseq_ready dm' v _ (do_set_ready dm' v _ _))
  | .Econdition r1 r2 r3 ty, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      have i1 := transl_expr_ready ce r1 .For_val h1 hr.1.1
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          have i2 := transl_expr_ready ce r2 _ h5 hr.1.2
          have i3 := transl_expr_ready ce r3 _ h7 hr.2
          cases h8
          exact ⟨(RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2 ⟨makeif_ready dm' v _ _ _
            (makeseq_ready dm' v _ i2.1) (makeseq_ready dm' v _ i3.1), RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
      | _ =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          have i2 := transl_expr_ready ce r2 _ h5 hr.1.2
          have i3 := transl_expr_ready ce r3 _ h7 hr.2
          cases h8
          exact ⟨(RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2 ⟨makeif_ready dm' v _ _ _
            (makeseq_ready dm' v _ i2.1) (makeseq_ready dm' v _ i3.1), RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
  | .Eassign l1 r2 _, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨bf, g3, _, _, h5, h6⟩ := bind_res h4
      have i1 := transl_expr_ready ce l1 .For_val h1 hr.1
      have i2 := transl_expr_ready ce r2 .For_val h3 hr.2
      have i12 := (RL_append dm' v).2 ⟨i1.1, i2.1⟩
      cases dst with
      | For_effects =>
          cases h6
          exact ⟨(RL_append dm' v).2 ⟨i12, (RL_cons dm' v).2
            ⟨make_assign_ready dm' v _ _ _, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
      | _ =>
          obtain ⟨t, g4, _, _, h7, h8⟩ := bind_res h6
          cases h8
          refine ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i12, (RL_cons dm' v).2
            ⟨rfl, (RL_cons dm' v).2 ⟨make_assign_ready dm' v _ _ _, RL_nil dm' v⟩⟩⟩),
            fun id h => ?_⟩
          rw [finish_snd] at h
          cases bf <;> simp [make_assign_value, make_normalize, clHead] at h <;>
            split at h <;> simp [clHead] at h
  | .Eassignop _ l1 r2 _ _, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨⟨sl3, a3⟩, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨bf, g4, _, _, h7, h8⟩ := bind_res h6
      have i1 := transl_expr_ready ce l1 .For_val h1 hr.1
      have i2 := transl_expr_ready ce r2 .For_val h3 hr.2
      have i3 := valof_ready dm' v _ _ _ h5
      have i12 := (RL_append dm' v).2 ⟨(RL_append dm' v).2 ⟨i1.1, i2.1⟩, i3.1⟩
      cases dst with
      | For_effects =>
          cases h8
          exact ⟨(RL_append dm' v).2 ⟨i12, (RL_cons dm' v).2
            ⟨make_assign_ready dm' v _ _ _, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h8
          cases h10
          refine ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i12, (RL_cons dm' v).2
            ⟨rfl, (RL_cons dm' v).2 ⟨make_assign_ready dm' v _ _ _, RL_nil dm' v⟩⟩⟩),
            fun id h => ?_⟩
          rw [finish_snd] at h
          cases bf <;> simp [make_assign_value, make_normalize, clHead] at h <;>
            split at h <;> simp [clHead] at h
  | .Epostincr _ l1 _, dst, _, _, _, _, H, hr => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨bf, g2, _, _, h3, h4⟩ := bind_res h2
      have i1 := transl_expr_ready ce l1 .For_val h1 hr
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have i2 := valof_ready dm' v _ _ _ h5
          cases h6
          exact ⟨(RL_append dm' v).2 ⟨(RL_append dm' v).2 ⟨i1.1, i2.1⟩, (RL_cons dm' v).2
            ⟨make_assign_ready dm' v _ _ _, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
      | _ =>
          obtain ⟨t, g3, _, _, h5, h6⟩ := bind_res h4
          cases h6
          exact ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2
            ⟨make_set_ready dm' v _ _ _, (RL_cons dm' v).2
              ⟨make_assign_ready dm' v _ _ _, RL_nil dm' v⟩⟩⟩),
            fun id h => by simp [finish_snd, clHead] at h⟩
  | .Ecall r1 rl ty, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      have i1 := transl_expr_ready ce r1 .For_val h1 hr.1.2
      have i2 := transl_exprlist_ready ce rl h3 hr.2
      have i12 := (RL_append dm' v).2 ⟨i1.1, i2.1⟩
      cases dst with
      | For_effects =>
          cases h4
          refine ⟨(RL_append dm' v).2 ⟨i12, (RL_cons dm' v).2 ⟨?_, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
          simp only [clReady, i2.2]
          exact call_ready dm dm' v hdm r1 a1 _ true none (.inl rfl) i1.2 hr.1.1
      | _ =>
          obtain ⟨t, g3, _, _, h5, h6⟩ := bind_res h4
          cases h6
          refine ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i12, (RL_cons dm' v).2
            ⟨?_, RL_nil dm' v⟩⟩), fun id h => by simp [finish_snd, clHead] at h⟩
          simp only [clReady, i2.2]
          exact call_ready dm dm' v hdm r1 a1 _ false (some t) (.inr ⟨rfl, rfl⟩) i1.2 hr.1.1
  | .Ebuiltin ef tys rl ty, dst, _, _, _, _, H, hr => by
      simp only [cyReady, Bool.and_eq_true] at hr
      simp only [transl_expr] at H
      obtain ⟨⟨sl, al⟩, g1, _, _, h1, h2⟩ := bind_res H
      have i1 := transl_exprlist_ready ce rl h1 hr.2
      cases dst with
      | For_effects =>
          cases h2
          refine ⟨(RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2 ⟨?_, RL_nil dm' v⟩⟩,
            fun id h => by simp [clHead, dummy_expr] at h⟩
          simp only [clReady, i1.2]
          exact builtin_ready v ef _ true none (.inl rfl) hr.1
      | _ =>
          obtain ⟨t, g3, _, _, h5, h6⟩ := bind_res h2
          cases h6
          refine ⟨finish_ready dm' v _ _ _ ((RL_append dm' v).2 ⟨i1.1, (RL_cons dm' v).2
            ⟨?_, RL_nil dm' v⟩⟩), fun id h => by simp [finish_snd, clHead] at h⟩
          simp only [clReady, i1.2]
          exact builtin_ready v ef _ false (some t) (.inr ⟨rfl, rfl⟩) hr.1

theorem transl_exprlist_ready (ce) : ∀ (rl : CyList) {g g' p h},
    transl_exprlist ce rl g = .Res p g' h → cyListReady dm v rl = true →
    RL dm' v p.1 ∧ p.2.length = cyLen rl
  | .Enil, _, _, _, _, H, _ => by
      simp only [transl_exprlist, ret] at H; cases H; exact ⟨RL_nil dm' v, rfl⟩
  | .Econs r rl, _, _, _, _, H, hr => by
      simp only [cyListReady, Bool.and_eq_true] at hr
      simp only [transl_exprlist] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have i1 := transl_expr_ready ce r .For_val h1 hr.1
      have i2 := transl_exprlist_ready ce rl h3 hr.2
      exact ⟨(RL_append dm' v).2 ⟨i1.1, i2.1⟩, by simp [cyLen, i2.2]⟩
end

/-! ## Statements -/

include hdm in
theorem expression_ready (ce e) {g g' p h} (H : transl_expression ce e g = .Res p g' h)
    (hr : cyReady dm v false e = true) : clReady dm' v p.1 = true := by
  simp only [transl_expression] at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  cases h2
  exact makeseq_ready dm' v _ (transl_expr_ready dm dm' v hdm ce e .For_val h1 hr).1

include hdm in
theorem if_ready (ce e s1 s2) {g g' p h} (H : transl_if ce e s1 s2 g = .Res p g' h)
    (hr : cyReady dm v false e = true) (h1 : clReady dm' v s1 = true)
    (h2 : clReady dm' v s2 = true) : clReady dm' v p = true := by
  simp only [transl_if] at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h3, h4⟩ := bind_res H
  cases h4
  exact makeseq_ready dm' v _ ((RL_append dm' v).2
    ⟨(transl_expr_ready dm dm' v hdm ce e .For_val h3 hr).1,
     (RL_cons dm' v).2 ⟨makeif_ready dm' v _ _ _ h1 h2, RL_nil dm' v⟩⟩)

include hdm in
mutual
theorem transl_stmt_ready (ce) : ∀ (s : CyStmt) {g g' ts h},
    transl_stmt ce s g = .Res ts g' h → cyStmtReady dm v s = true → clReady dm' v ts = true
  | .Sskip, _, _, _, _, H, _ | .Sbreak, _, _, _, _, H, _ | .Scontinue, _, _, _, _, H, _
  | .Sgoto _, _, _, _, _, H, _ | .Sreturn none, _, _, _, _, H, _ => by
      simp only [transl_stmt, ret] at H; cases H; rfl
  | .Sdo e, _, _, _, _, H, hr => by
      simp only [transl_stmt, transl_expr_stmt] at H
      obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      exact makeseq_ready dm' v _ (transl_expr_ready dm dm' v hdm ce e .For_effects h1 hr).1
  | .Ssequence a b, _, _, _, _, H, hr => by
      simp only [cyStmtReady, Bool.and_eq_true] at hr
      simp only [transl_stmt] at H
      obtain ⟨ta, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨tb, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      simp [clReady, transl_stmt_ready ce a h1 hr.1, transl_stmt_ready ce b h3 hr.2]
  | .Sifthenelse e a b, _, _, _, _, H, hr => by
      simp only [cyStmtReady, Bool.and_eq_true] at hr
      simp only [transl_stmt] at H
      obtain ⟨ta, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨tb, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨⟨s', c⟩, g3, _, _, h5, h6⟩ := bind_res h4
      have ie := expression_ready dm dm' v hdm ce e h5 hr.1.1
      have ia := transl_stmt_ready ce a h1 hr.1.2
      have ib := transl_stmt_ready ce b h3 hr.2
      split at h6 <;> cases h6 <;> simp [clReady, ie, ia, ib]
  | .Swhile e a, _, _, _, _, H, hr => by
      simp only [cyStmtReady, Bool.and_eq_true] at hr
      simp only [transl_stmt] at H
      obtain ⟨s', g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨ta, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      simp [clReady, if_ready dm dm' v hdm ce e _ _ h1 hr.1 rfl rfl,
        transl_stmt_ready ce a h3 hr.2]
  | .Sdowhile e a, _, _, _, _, H, hr => by
      simp only [cyStmtReady, Bool.and_eq_true] at hr
      simp only [transl_stmt] at H
      obtain ⟨s', g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨ta, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      simp [clReady, if_ready dm dm' v hdm ce e _ _ h1 hr.1 rfl rfl,
        transl_stmt_ready ce a h3 hr.2]
  | .Sfor a e b c, _, _, _, _, H, hr => by
      simp only [cyStmtReady, Bool.and_eq_true] at hr
      simp only [transl_stmt] at H
      obtain ⟨ta, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨s', g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨tb, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨tc, g4, _, _, h7, h8⟩ := bind_res h6
      have ia := transl_stmt_ready ce a h1 hr.1.1.1
      have ie := if_ready dm dm' v hdm ce e _ _ h3 hr.1.1.2 rfl rfl
      have ib := transl_stmt_ready ce b h5 hr.1.2
      have ic := transl_stmt_ready ce c h7 hr.2
      split at h8 <;> cases h8 <;> simp [clReady, ia, ie, ib, ic]
  | .Sreturn (some e), _, _, _, _, H, hr => by
      simp only [cyStmtReady] at hr
      simp only [transl_stmt] at H
      obtain ⟨⟨s', c⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      simp [clReady, expression_ready dm dm' v hdm ce e h1 hr]
  | .Sswitch e ls, _, _, _, _, H, hr => by
      simp only [cyStmtReady, Bool.and_eq_true] at hr
      simp only [transl_stmt] at H
      obtain ⟨⟨s', c⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨tls, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      simp [clReady, expression_ready dm dm' v hdm ce e h1 hr.1,
        transl_lblstmt_ready ce ls h3 hr.2]
  | .Slabel l a, _, _, _, _, H, hr => by
      simp only [cyStmtReady] at hr
      simp only [transl_stmt] at H
      obtain ⟨ta, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      simp [clReady, transl_stmt_ready ce a h1 hr]

theorem transl_lblstmt_ready (ce) : ∀ (ls : CyLbl) {g g' ts h},
    transl_lblstmt ce ls g = .Res ts g' h → cyLblReady dm v ls = true →
    clLblReady dm' v ts = true
  | .LSnil, _, _, _, _, H, _ => by simp only [transl_lblstmt, ret] at H; cases H; rfl
  | .LScons _ s rest, _, _, _, _, H, hr => by
      simp only [cyLblReady, Bool.and_eq_true] at hr
      simp only [transl_lblstmt] at H
      obtain ⟨ts, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨tr, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      simp [clLblReady, transl_stmt_ready ce s h1 hr.1, transl_lblstmt_ready ce rest h3 hr.2]
end

end Expr

/-! ## Programs -/

section Prog
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

/-- SimplExpr turns `CsyntaxReadyProgram` into `ClightReadyProgram`. -/
theorem simplExpr_ready (ctx) (p : CompCert4Lean.Cfrontend.Csyntax.program)
    (p' : CompCert4Lean.Cfrontend.Clight.program)
    (h : transl_program ctx p = .OK p') (hp : CsyntaxReadyProgram p) : ClightReadyProgram p' := by
  unfold transl_program at h
  split at h
  · cases h
  rename_i p1 hp1
  cases h
  have hdm : ∀ id ef a r c, PTree.get id (prog_defmap p1) =
      some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)) →
      PTree.get id (prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p)) =
        some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)) := by
    intro id ef a r c hg
    obtain ⟨g, hg', hf⟩ := BuiltinShapesFront.transform_partial_program2_defmap _ _ _ p1 hp1 id _ hg
    cases g with
    | Internal f =>
        simp only [transl_fundef] at hf; split at hf <;> cases hf
    | External ef0 a0 r0 c0 =>
        simp only [transl_fundef] at hf
        cases hf; exact hg'
  intro i f' hm
  unfold CompCert4Lean.Common.AST.transform_partial_program
    CompCert4Lean.Common.AST.transform_partial_program2 at hp1
  split at hp1
  · cases hp1
  rename_i defs hd
  cases hp1
  obtain ⟨fd, hin, hfd⟩ :=
    CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  cases fd with
  | External ef0 a0 r0 c0 => simp only [transl_fundef] at hfd; cases hfd
  | Internal f =>
      simp only [transl_fundef] at hfd
      cases htf : transl_function ctx p.prog_comp_env f with
      | Error m => rw [htf] at hfd; cases hfd
      | OK tf =>
          rw [htf] at hfd
          cases hfd
          have hr := hp i f hin
          unfold transl_function at htf
          split at htf
          · cases htf
          rename_i tbody g _ hbody
          cases htf
          exact transl_stmt_ready _ _ _ hdm _ _ hbody hr

/-- The Csyntax premise gives the Cminor premises through the whole frontend. -/
theorem csyntax_cminor_ready (ctx cfg) (p : CompCert4Lean.Cfrontend.Csyntax.program)
    (p0 p1 : CompCert4Lean.Cfrontend.Clight.program)
    (p2 : CompCert4Lean.Cfrontend.Csharpminor.program) (p3 : CompCert4Lean.Backend.Cminor.program)
    (h0 : transl_program ctx p = .OK p0)
    (h1 : CompCert4Lean.Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1)
    (h2 : CompCert4Lean.Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : CompCert4Lean.Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (hp : CsyntaxReadyProgram p) :
    BuiltinShapesSelection.CminorReadyProgram p3 ∧
      CompCert4Lean.Backend.SelectionSupportedOps.CminorProgramOK p3 :=
  clight_cminor_ready p1 p2 p3 h2 h3
    (BuiltinShapesSimpl.simplLocals_ready cfg p0 p1 h1 (simplExpr_ready ctx p p0 h0 hp))

end Prog

/-- A decision procedure for `CsyntaxReadyProgram`. -/
def csyntaxReadyB (p : CompCert4Lean.Cfrontend.Csyntax.program) : Bool :=
  let dm := prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p)
  p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => cyStmtReady dm f.fn_callconv.cc_vararg.isSome f.fn_body
    | _ => true

theorem csyntaxReady_of_check (p : CompCert4Lean.Cfrontend.Csyntax.program)
    (h : csyntaxReadyB p = true) : CsyntaxReadyProgram p := by
  intro i f hin
  exact List.all_eq_true.mp h _ hin

end CompCert4Lean.Allocator.BuiltinShapesSimplExpr
