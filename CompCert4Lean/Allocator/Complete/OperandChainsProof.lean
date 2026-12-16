import CompCert4Lean.Allocator.Complete.OperandChains
import CompCert4Lean.Allocator.Complete.SpillTraversal
import CompCert4Lean.Allocator.Complete.SpillShape
import CompCert4Lean.Allocator.Complete.ShapeProof
import CompCert4Lean.Allocator.Complete.ElimOperandsProof

set_option autoImplicit false

/-!
# Operand chains through spill rounds (`WrittenOperands` from `ElimOperands`)

A spill round rewrites each block of the dead-code-eliminated function by `spillInstruction`.
Before the core instruction of a block only moves run; along them the move chains of the
rewritten code follow those of the original code, up to reload temporaries the block inherits
from its start equations (`Sim`). The core's reloaded operands then chain to the original
operands' chains.
-/

namespace CompCert4Lean.Allocator.Complete.OperandChainsProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Allocator.Complete.OperandChains
open CompCert4Lean.Allocator.Complete.ShapeMatching (xtok Tok TShaped AllMv)
open CompCert4Lean.Allocator.Complete.SlotSeparation (instrDefs)
open CompCert4Lean.Config (CompilerConfig)

/-! ## Runs of the spill monad -/

theorem run_bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {s : SpillState} {b : β}
    {s'' : SpillState} (h : (m >>= k).run s = .ok (b, s'')) :
    ∃ a s', m.run s = .ok (a, s') ∧ (k a).run s' = .ok (b, s'') := by
  simp only [StateT.run_bind] at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok r => rw [hm] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem run_pure {α : Type} {a b : α} {s s' : SpillState}
    (h : (pure a : SpillM α).run s = .ok (b, s')) : b = a ∧ s' = s := by
  have h' : (Except.ok (a, s) : Except String (α × SpillState)) = .ok (b, s') := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1.symm, h'.2.symm⟩

theorem run_modify {f : SpillState → SpillState} {s s' : SpillState} {u : PUnit}
    (h : (modify f : SpillM PUnit).run s = .ok (u, s')) : s' = f s := by
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem run_emit {x : XInstruction} {s s' : SpillState} {u : PUnit}
    (h : (emitSpill x).run s = .ok (u, s')) : s' = { s with code := s.code.push x } :=
  run_modify h

theorem run_kill {v : Nat} {s s' : SpillState} {u : PUnit}
    (h : (killValue v).run s = .ok (u, s')) :
    s' = { s with equations := killEquation v s.equations } :=
  run_modify h

theorem run_remember {v w : Nat} {s s' : SpillState} {u : PUnit}
    (h : (rememberValue v w).run s = .ok (u, s')) :
    s' = { s with equations := { value := v, temporary := w } :: s.equations } :=
  run_modify h

theorem run_get_bind {α : Type} {k : SpillState → SpillM α} {s : SpillState} :
    ((get : SpillM SpillState) >>= k).run s = (k s).run s := rfl

theorem run_set_bind {α : Type} {k : PUnit → SpillM α} {s t : SpillState} :
    ((set t : SpillM PUnit) >>= k).run s = (k ()).run t := rfl

theorem run_spillTemporary {v : Nat} {s s' : SpillState} {T : Nat}
    (h : (spillTemporary v).run s = .ok (T, s')) :
    ∃ info : Variable, T = s.variables.size ∧
      s' = { s with variables := s.variables.push { type := info.type } } := by
  unfold spillTemporary at h
  rw [run_get_bind] at h
  cases hv : s.variables[v]? with
  | none =>
      simp only [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | some info =>
      simp only [hv] at h
      rw [run_set_bind] at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨info, rfl, rfl⟩

/-- What `reloadValue` does: nothing (an unspilled value), reuse of an equation's temporary, or
a fresh reload remembered as an equation. -/
theorem run_reload {sp : IndexSet} {v : Nat} {s s' : SpillState} {u : Nat}
    (h : (reloadValue sp v).run s = .ok (u, s')) :
    (u = v ∧ s' = s) ∨
    (∃ e ∈ s.equations, e.value = v ∧ u = e.temporary ∧ s'.code = s.code ∧
      s'.equations = s.equations ∧ s'.variables = s.variables) ∨
    (∃ info : Variable, u = s.variables.size ∧
      s'.variables = s.variables.push { type := info.type } ∧
      s'.code = s.code.push (.reload v u) ∧
      s'.equations = { value := v, temporary := u } :: s.equations) := by
  unfold reloadValue at h
  by_cases hc : sp.contains v
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rw [run_get_bind] at h
    cases hf : s.equations.find? (fun equation => equation.value == v &&
        reuseClass s.variables equation.temporary == reuseClass s.variables v) with
    | some e =>
        simp only [hf] at h
        obtain ⟨_, s2, h2, h3⟩ := run_bind h
        have := run_modify h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        subst this
        have hm := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact .inr (.inl ⟨e, hm, hp.1, rfl, rfl, rfl, rfl⟩)
    | none =>
        simp only [hf] at h
        obtain ⟨T, s2, h2, h⟩ := run_bind h
        obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_remember h4; subst this
        obtain ⟨rfl, rfl⟩ := run_pure h
        exact .inr (.inr ⟨info, rfl, rfl, rfl, rfl⟩)
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact .inl ⟨rfl, rfl⟩

/-! ## Chains -/

theorem chain_nil (z : Nat) : chain [] z = z := rfl

theorem chain_snoc (C : List XInstruction) (y : XInstruction) (z : Nat) :
    chain (C ++ [y]) z = chain C (ShapeKeys.flowSrc y z) := by
  simp [chain, List.foldr_append]

/-- A move-like instruction that does not write `z` keeps its chain. -/
theorem flowSrc_of_not_def {y : XInstruction} {z : Nat} (h : z ∉ instrDefs y) :
    ShapeKeys.flowSrc y z = z := by
  cases y <;> simp only [ShapeKeys.flowSrc, instrDefs, List.mem_singleton] at h ⊢
  all_goals try (rw [ite_eq_right_iff]; intro h'; exact absurd h' h)
  case parmove ss ds _ _ =>
    have : ds.findIdx? (· == z) = none := by
      rw [List.findIdx?_eq_none_iff]; intro a ha
      rw [beq_eq_false_iff_ne]; rintro rfl; exact h ha
    simp [this]

/-! ## The simulation invariant -/

section
variable (N V0 : Nat) (E0 : List Equation)

/-- The chain end `a` of the rewritten code stands for the chain end `b` of the original code:
it is `b`, or a reload temporary of the block's start equations remembered for `b`. -/
def Sim (a b : Nat) : Prop :=
  a = b ∨ ((∃ e ∈ E0, e.temporary = a ∧ e.value = b) ∧ N ≤ a ∧ a < V0)

/-- Along the moves before the core: original variables (except `X`) and equation temporaries
chain in the rewritten code to what they (their values) chain to in the original moves `O`; the
rewritten code writes only original variables and new temporaries. -/
structure Inv (X : Nat → Prop) (O : List XInstruction) (s : SpillState) : Prop where
  size : V0 ≤ s.variables.size
  vars : ∀ v < N, ¬ X v → Sim N V0 E0 (chain s.code.toList v) (chain O v)
  eqs : ∀ e ∈ s.equations, e.temporary < s.variables.size ∧
    Sim N V0 E0 (chain s.code.toList e.temporary) (chain O e.value)
  defs : ∀ y ∈ s.code.toList, ∀ w ∈ instrDefs y, w < N ∨ V0 ≤ w

/-- A tracked operand `u` of the rewritten code standing for `w`. -/
def TP (O : List XInstruction) (s : SpillState) (u w : Nat) : Prop :=
  u < s.variables.size ∧ Sim N V0 E0 (chain s.code.toList u) (chain O w)

/-- Tracked operands stay tracked. -/
def Stable (O : List XInstruction) (s s' : SpillState) : Prop :=
  ∀ u w, TP N V0 E0 O s u w → TP N V0 E0 O s' u w

/-- The code grows by move-like instructions. -/
def Ext (s s' : SpillState) : Prop :=
  ∃ D, s'.code.toList = s.code.toList ++ D ∧ ∀ y ∈ D, xtok y = .mv

end

theorem Stable.refl {N V0 : Nat} {E0 : List Equation} {O : List XInstruction} (s : SpillState) :
    Stable N V0 E0 O s s := fun _ _ h => h

theorem Stable.trans {N V0 : Nat} {E0 : List Equation} {O : List XInstruction}
    {s1 s2 s3 : SpillState} (h1 : Stable N V0 E0 O s1 s2) (h2 : Stable N V0 E0 O s2 s3) :
    Stable N V0 E0 O s1 s3 := fun u w h => h2 u w (h1 u w h)

theorem Ext.refl (s : SpillState) : Ext s s := ⟨[], by simp, by simp⟩

theorem Ext.trans {s1 s2 s3 : SpillState} (h1 : Ext s1 s2) (h2 : Ext s2 s3) : Ext s1 s3 := by
  obtain ⟨D1, e1, m1⟩ := h1
  obtain ⟨D2, e2, m2⟩ := h2
  exact ⟨D1 ++ D2, by rw [e2, e1, List.append_assoc], fun y hy =>
    (List.mem_append.1 hy).elim (m1 y) (m2 y)⟩

theorem Ext.of_code {s s' : SpillState} (h : s'.code = s.code) : Ext s s' :=
  ⟨[], by simp [h], by simp⟩

section
variable {N V0 : Nat} {E0 : List Equation} {X : Nat → Prop} {O : List XInstruction}

theorem Inv.congr {s s' : SpillState} (h : Inv N V0 E0 X O s) (hc : s'.code = s.code)
    (he : s'.equations = s.equations) (hv : s'.variables = s.variables) : Inv N V0 E0 X O s' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨hv ▸ h1, hc ▸ h2, he ▸ hv ▸ hc ▸ h3, hc ▸ h4⟩

theorem Stable.congr {s s' : SpillState} (hc : s'.code = s.code) (hv : s'.variables = s.variables) :
    Stable N V0 E0 O s s' := fun u w h => by unfold TP at *; rw [hc, hv]; exact h

theorem tp_var {s : SpillState} (hNV : N ≤ V0) (hI : Inv N V0 E0 X O s) {v : Nat} (hv : v < N)
    (hX : ¬ X v) : TP N V0 E0 O s v v :=
  ⟨Nat.lt_of_lt_of_le hv (Nat.le_trans hNV hI.size), hI.vars v hv hX⟩

/-- Pushing `reload v T` for a fresh `T`. -/
theorem fresh_reload {s s' : SpillState} {v T : Nat} {info : Variable} (hNV : N ≤ V0)
    (hI : Inv N V0 E0 X O s) (hv : v < N) (hX : ¬ X v) (hT : T = s.variables.size)
    (hvars : s'.variables = s.variables.push info) (hcode : s'.code = s.code.push (.reload v T))
    (heqs : s'.equations = { value := v, temporary := T } :: s.equations) :
    Inv N V0 E0 X O s' ∧ Stable N V0 E0 O s s' ∧ TP N V0 E0 O s' T v := by
  subst hT
  have hsz : s'.variables.size = s.variables.size + 1 := by rw [hvars]; simp
  have hcl : s'.code.toList = s.code.toList ++ [.reload v s.variables.size] := by
    rw [hcode]; simp
  have hkeep : ∀ z, z < s.variables.size → chain s'.code.toList z = chain s.code.toList z := by
    intro z hz
    rw [hcl, chain_snoc]
    congr 1
    simp only [ShapeKeys.flowSrc]
    rw [ite_eq_right_iff]; intro h'; omega
  have hVs := hI.size
  refine ⟨⟨by omega, fun w hw hXw => ?_, fun e he => ?_, fun y hy w hw => ?_⟩, ?_, ?_⟩
  · rw [hkeep w (by omega)]; exact hI.vars w hw hXw
  · rw [heqs] at he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨by dsimp only; omega, ?_⟩
      rw [hcl, chain_snoc]
      simp only [ShapeKeys.flowSrc, ite_true]
      exact hI.vars v hv hX
    · obtain ⟨h1, h2⟩ := hI.eqs e he
      exact ⟨by omega, by rw [hkeep _ h1]; exact h2⟩
  · rw [hcl] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hI.defs y hy w hw
    · simp at hy; subst hy; simp [instrDefs] at hw; omega
  · intro u w ⟨h1, h2⟩
    exact ⟨by omega, by rw [hkeep u h1]; exact h2⟩
  · refine ⟨by omega, ?_⟩
    rw [hcl, chain_snoc]
    simp only [ShapeKeys.flowSrc, ite_true]
    exact hI.vars v hv hX

/-- **A reload** keeps the invariant and tracked operands, and tracks its result. -/
theorem reload_inv {sp : IndexSet} {v u : Nat} {s s' : SpillState} (hNV : N ≤ V0)
    (hI : Inv N V0 E0 X O s) (hv : v < N) (hX : ¬ X v)
    (h : (reloadValue sp v).run s = .ok (u, s')) :
    Inv N V0 E0 X O s' ∧ Stable N V0 E0 O s s' ∧ TP N V0 E0 O s' u v ∧ Ext s s' := by
  rcases run_reload h with ⟨rfl, rfl⟩ | ⟨e, he, hev, rfl, hc, heq, hvs⟩ |
    ⟨info, rfl, hvs, hc, heq⟩
  · exact ⟨hI, Stable.refl _, tp_var hNV hI hv hX, Ext.refl _⟩
  · have hI' := hI.congr hc heq hvs
    refine ⟨hI', Stable.congr hc hvs, ?_, Ext.of_code hc⟩
    obtain ⟨h1, h2⟩ := hI.eqs e he
    rw [hev] at h2
    exact ⟨hvs ▸ h1, hc ▸ h2⟩
  · obtain ⟨h1, h2, h3⟩ := fresh_reload hNV hI hv hX rfl hvs hc heq
    exact ⟨h1, h2, h3, ⟨[.reload v s.variables.size], by rw [hc]; simp, by simp [xtok]⟩⟩

end

/-! ## Operand lists related pointwise -/

/-- `us` and `ws` have the same length and are related position by position. -/
def Pw (R : Nat → Nat → Prop) (us ws : List Nat) : Prop :=
  us.length = ws.length ∧ ∀ p ∈ us.zip ws, R p.1 p.2

section
variable {R : Nat → Nat → Prop}

theorem Pw.nil : Pw R [] [] := ⟨rfl, by simp⟩

theorem Pw.cons {u w : Nat} {us ws : List Nat} (h : R u w) (hs : Pw R us ws) :
    Pw R (u :: us) (w :: ws) :=
  ⟨by simp [hs.1], fun p hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h
    · exact hs.2 p hp⟩

theorem Pw.append {a b c d : List Nat} (h1 : Pw R a b) (h2 : Pw R c d) : Pw R (a ++ c) (b ++ d) :=
  ⟨by simp [h1.1, h2.1], fun p hp => by
    rw [List.zip_append h1.1] at hp
    exact (List.mem_append.1 hp).elim (h1.2 p) (h2.2 p)⟩

theorem Pw.mono {R' : Nat → Nat → Prop} {us ws : List Nat} (h : Pw R us ws)
    (hR : ∀ u w, R u w → R' u w) : Pw R' us ws :=
  ⟨h.1, fun p hp => hR _ _ (h.2 p hp)⟩

theorem Pw.self {ws : List Nat} (h : ∀ w ∈ ws, R w w) : Pw R ws ws := by
  induction ws with
  | nil => exact Pw.nil
  | cons w ws ih =>
      exact Pw.cons (h w (by simp)) (ih fun v hv => h v (by simp [hv]))

theorem Pw.zip {us ws : List Nat} (h : Pw R us ws) :
    ∀ (args : List reg), ∀ p ∈ args.zip us, ∃ q ∈ args.zip ws, q.1 = p.1 ∧ R p.2 q.2 := by
  intro args
  induction args generalizing us ws with
  | nil => simp
  | cons a args ih =>
      intro p hp
      cases us with
      | nil => simp at hp
      | cons u us =>
          cases ws with
          | nil => simp [Pw] at h
          | cons w ws =>
              simp only [List.zip_cons_cons, List.mem_cons] at hp
              have hw : R u w := h.2 (u, w) (by simp)
              have ht : Pw R us ws := ⟨by simpa using h.1, fun q hq => h.2 q (by simp [hq])⟩
              rcases hp with rfl | hp
              · exact ⟨(a, w), by simp, rfl, hw⟩
              · obtain ⟨q, hq, h1, h2⟩ := ih ht p hp
                exact ⟨q, by simp [hq], h1, h2⟩

end

/-- The operand pairs of `x` correspond, register by register, to those of `y`, the variables
related by `R`. -/
def PairRel (R : Nat → Nat → Prop) (x y : XInstruction) : Prop :=
  ∀ ins, ∀ p ∈ operandPairs ins x, ∃ q ∈ operandPairs ins y, q.1 = p.1 ∧ R p.2 q.2

section
variable {R : Nat → Nat → Prop}
open RTL

theorem pairRel_op {o : X86.Op.operation} {us ws : List Nat} {r r' : Nat} (h : Pw R us ws) :
    PairRel R (.op o us r) (.op o ws r') := by
  intro ins p hp
  cases ins with
  | Iop _ args _ _ => exact h.zip args p hp
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_load {c : memory_chunk} {a : X86.Op.addressing} {us ws : List Nat} {r r' : Nat}
    (h : Pw R us ws) : PairRel R (.load c a us r) (.load c a ws r') := by
  intro ins p hp
  cases ins with
  | Iload _ _ args _ _ => exact h.zip args p hp
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_store {c : memory_chunk} {a : X86.Op.addressing} {us ws : List Nat} {u w : Nat}
    (h : Pw R us ws) (hs : R u w) : PairRel R (.store c a us u) (.store c a ws w) := by
  intro ins p hp
  cases ins with
  | Istore _ _ args src _ => exact (Pw.cons hs h).zip (src :: args) p hp
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_cond {c : X86.Op.condition} {us ws : List Nat} {s1 s2 : RTL.node}
    (h : Pw R us ws) : PairRel R (.cond c us s1 s2) (.cond c ws s1 s2) := by
  intro ins p hp
  cases ins with
  | Icond _ args _ _ => exact h.zip args p hp
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_jumptable {u w : Nat} {tbl : List RTL.node} (h : R u w) :
    PairRel R (.jumptable u tbl) (.jumptable w tbl) := by
  intro ins p hp
  cases ins with
  | Ijumptable arg _ => exact (Pw.cons h Pw.nil).zip [arg] p (by simpa [operandPairs, ShapeWebs.argPairs] using hp)
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_ret {ws : List Nat} (h : ∀ w ∈ ws, R w w) : PairRel R (.ret ws) (.ret ws) := by
  intro ins p hp
  cases ins with
  | Ireturn res =>
      cases res with
      | none => simp [operandPairs, ShapeWebs.argPairs] at hp
      | some a => exact (Pw.self h).zip [a] p (by simpa [operandPairs, ShapeWebs.argPairs] using hp)
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_branch {s : RTL.node} : PairRel R (.branch s) (.branch s) := by
  intro ins p hp
  cases ins with
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

/-- Targets related by `R`. -/
def TgtRel (R : Nat → Nat → Prop) : Sum Nat ident → Sum Nat ident → Prop
  | .inl u, .inl w => R u w
  | .inr a, .inr b => a = b
  | _, _ => False

theorem targetPairs_rel {t t' : Sum Nat ident} (h : TgtRel R t t') (ros : Sum reg ident) :
    ∀ p ∈ targetPairs ros t, ∃ q ∈ targetPairs ros t', q.1 = p.1 ∧ R p.2 q.2 := by
  intro p hp
  cases ros <;> cases t <;> cases t' <;> simp [targetPairs, TgtRel] at hp h ⊢
  subst hp; exact ⟨rfl, h⟩

theorem pairRel_call {sg : signature} {t t' : Sum Nat ident} {ws res : List Nat}
    (ht : TgtRel R t t') (h : ∀ w ∈ ws, R w w) :
    PairRel R (.call sg t ws res) (.call sg t' ws res) := by
  intro ins p hp
  cases ins with
  | Icall _ ros args _ _ =>
      simp only [operandPairs, List.mem_append] at hp ⊢
      rcases hp with hp | hp
      · obtain ⟨q, hq, h1, h2⟩ := (Pw.self h).zip args p hp
        exact ⟨q, .inl hq, h1, h2⟩
      · obtain ⟨q, hq, h1, h2⟩ := targetPairs_rel ht ros p hp
        exact ⟨q, .inr hq, h1, h2⟩
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_tailcall {sg : signature} {t t' : Sum Nat ident} {ws : List Nat}
    (ht : TgtRel R t t') (h : ∀ w ∈ ws, R w w) :
    PairRel R (.tailcall sg t ws) (.tailcall sg t' ws) := by
  intro ins p hp
  cases ins with
  | Itailcall _ ros args =>
      simp only [operandPairs, List.mem_append] at hp ⊢
      rcases hp with hp | hp
      · obtain ⟨q, hq, h1, h2⟩ := (Pw.self h).zip args p hp
        exact ⟨q, .inl hq, h1, h2⟩
      · obtain ⟨q, hq, h1, h2⟩ := targetPairs_rel ht ros p hp
        exact ⟨q, .inr hq, h1, h2⟩
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs] at hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

theorem pairRel_builtin {e : external_function} {xs ys : List (builtin_arg Nat)}
    {r r' : builtin_res Nat} (h : Pw R (params_of_builtin_args xs) (params_of_builtin_args ys)) :
    PairRel R (.builtin e xs r) (.builtin e ys r') := by
  intro ins p hp
  cases ins with
  | Ibuiltin ef args _ _ =>
      cases ef
      case EF_debug => simp [operandPairs] at hp
      all_goals exact h.zip _ p hp
  | _ => simp [operandPairs, ShapeWebs.argPairs] at hp

end

/-! ## Runs of the helpers -/

section
variable {N V0 : Nat} {E0 : List Equation} {X : Nat → Prop} {O : List XInstruction}

theorem Stable.of_grow {s s' : SpillState} (hc : s'.code = s.code)
    (hv : s.variables.size ≤ s'.variables.size) : Stable N V0 E0 O s s' :=
  fun u w ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hv, by rw [hc]; exact h2⟩

theorem reloads_inv {sp : IndexSet} (hNV : N ≤ V0) :
    ∀ (vs : List Nat) {s s' : SpillState} {us : List Nat}, Inv N V0 E0 X O s →
      (∀ v ∈ vs, v < N ∧ ¬ X v) → (vs.mapM (reloadValue sp)).run s = .ok (us, s') →
      Inv N V0 E0 X O s' ∧ Stable N V0 E0 O s s' ∧ Pw (TP N V0 E0 O s') us vs ∧ Ext s s'
  | [], s, s', us, hI, _, h => by
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨hI, Stable.refl _, Pw.nil, Ext.refl _⟩
  | v :: vs, s, s', us, hI, hvs, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      have hv := hvs v (by simp)
      obtain ⟨i1, st1, tp1, e1⟩ := reload_inv hNV hI hv.1 hv.2 h1
      obtain ⟨i2, st2, tp2, e2⟩ := reloads_inv hNV vs i1 (fun w hw => hvs w (by simp [hw])) h2
      exact ⟨i2, st1.trans st2, Pw.cons (st2 u v tp1) tp2, e1.trans e2⟩

/-- A reload avoids a variable `T` no equation names. -/
theorem reload_avoid {sp : IndexSet} {v u T : Nat} {s s' : SpillState}
    (h : (reloadValue sp v).run s = .ok (u, s')) (hT : T < s.variables.size)
    (he : ∀ e ∈ s.equations, e.temporary ≠ T) (hv : v ≠ T) :
    u ≠ T ∧ T < s'.variables.size ∧ ∀ e ∈ s'.equations, e.temporary ≠ T := by
  rcases run_reload h with ⟨rfl, rfl⟩ | ⟨e, hm, -, rfl, -, heq, hvs⟩ | ⟨info, rfl, hvs, -, heq⟩
  · exact ⟨hv, hT, he⟩
  · exact ⟨he e hm, hvs ▸ hT, heq ▸ he⟩
  · refine ⟨by omega, by rw [hvs]; simp; omega, fun e hm => ?_⟩
    rw [heq] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · dsimp only; omega
    · exact he e hm

theorem reloads_avoid {sp : IndexSet} {T : Nat} :
    ∀ (vs : List Nat) {s s' : SpillState} {us : List Nat},
      (vs.mapM (reloadValue sp)).run s = .ok (us, s') → T < s.variables.size →
      (∀ e ∈ s.equations, e.temporary ≠ T) → (∀ v ∈ vs, v ≠ T) →
      (∀ u ∈ us, u ≠ T) ∧ T < s'.variables.size ∧ ∀ e ∈ s'.equations, e.temporary ≠ T
  | [], s, s', us, h, hT, he, _ => by
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨by simp, hT, he⟩
  | v :: vs, s, s', us, h, hT, he, hvs => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a1, b1, c1⟩ := reload_avoid h1 hT he (hvs v (by simp))
      obtain ⟨a2, b2, c2⟩ := reloads_avoid vs h2 b1 c1 (fun w hw => hvs w (by simp [hw]))
      exact ⟨by simpa [a1] using a2, b2, c2⟩

theorem reloadBuiltin_inv {sp : IndexSet} (hNV : N ≤ V0) :
    ∀ (a : builtin_arg Nat) {s s' : SpillState} {a' : builtin_arg Nat}, Inv N V0 E0 X O s →
      (∀ v ∈ params_of_builtin_arg a, v < N ∧ ¬ X v) →
      (reloadBuiltin sp a).run s = .ok (a', s') →
      Inv N V0 E0 X O s' ∧ Stable N V0 E0 O s s' ∧
        Pw (TP N V0 E0 O s') (params_of_builtin_arg a') (params_of_builtin_arg a) ∧ Ext s s'
  | .BA x, s, s', a', hI, hvs, h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      have hv := hvs x (by simp [params_of_builtin_arg])
      obtain ⟨i1, st1, tp1, e1⟩ := reload_inv hNV hI hv.1 hv.2 h1
      exact ⟨i1, st1, Pw.cons tp1 Pw.nil, e1⟩
  | .BA_splitlong hi lo, s, s', a', hI, hvs, h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨i1, st1, tp1, e1⟩ := reloadBuiltin_inv hNV hi hI
        (fun v hv => hvs v (by simp [params_of_builtin_arg, hv])) h1
      obtain ⟨i2, st2, tp2, e2⟩ := reloadBuiltin_inv hNV lo i1
        (fun v hv => hvs v (by simp [params_of_builtin_arg, hv])) h2
      exact ⟨i2, st1.trans st2, (tp1.mono st2).append tp2, e1.trans e2⟩
  | .BA_addptr hi lo, s, s', a', hI, hvs, h => by
      unfold reloadBuiltin at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨w, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨i1, st1, tp1, e1⟩ := reloadBuiltin_inv hNV hi hI
        (fun v hv => hvs v (by simp [params_of_builtin_arg, hv])) h1
      obtain ⟨i2, st2, tp2, e2⟩ := reloadBuiltin_inv hNV lo i1
        (fun v hv => hvs v (by simp [params_of_builtin_arg, hv])) h2
      exact ⟨i2, st1.trans st2, (tp1.mono st2).append tp2, e1.trans e2⟩
  | .BA_int _, s, s', a', hI, _, h | .BA_long _, s, s', a', hI, _, h
  | .BA_float _, s, s', a', hI, _, h | .BA_single _, s, s', a', hI, _, h
  | .BA_loadstack _ _, s, s', a', hI, _, h | .BA_addrstack _, s, s', a', hI, _, h
  | .BA_loadglobal _ _ _, s, s', a', hI, _, h | .BA_addrglobal _ _, s, s', a', hI, _, h => by
      unfold reloadBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨hI, Stable.refl _, Pw.nil, Ext.refl _⟩

theorem params_cons {A : Type} (a : builtin_arg A) (l : List (builtin_arg A)) :
    params_of_builtin_args (a :: l) = params_of_builtin_arg a ++ params_of_builtin_args l := rfl

theorem reloadBuiltins_inv {sp : IndexSet} (hNV : N ≤ V0) :
    ∀ (as : List (builtin_arg Nat)) {s s' : SpillState} {as' : List (builtin_arg Nat)},
      Inv N V0 E0 X O s → (∀ v ∈ params_of_builtin_args as, v < N ∧ ¬ X v) →
      (as.mapM (reloadBuiltin sp)).run s = .ok (as', s') →
      Inv N V0 E0 X O s' ∧ Stable N V0 E0 O s s' ∧
        Pw (TP N V0 E0 O s') (params_of_builtin_args as') (params_of_builtin_args as) ∧ Ext s s'
  | [], s, s', as', hI, _, h => by
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨hI, Stable.refl _, Pw.nil, Ext.refl _⟩
  | a :: as, s, s', as', hI, hvs, h => by
      rw [List.mapM_cons] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨us', s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨i1, st1, tp1, e1⟩ := reloadBuiltin_inv hNV a hI
        (fun v hv => hvs v (by rw [params_cons]; simp [hv])) h1
      obtain ⟨i2, st2, tp2, e2⟩ := reloadBuiltins_inv hNV as i1
        (fun v hv => hvs v (by rw [params_cons]; simp [hv])) h2
      refine ⟨i2, st1.trans st2, ?_, e1.trans e2⟩
      rw [params_cons, params_cons]
      exact (tp1.mono st2).append tp2

end

theorem run_forM_emit : ∀ (l : List XInstruction) {s s' : SpillState} {u : PUnit},
    (l.forM emitSpill).run s = .ok (u, s') →
    s'.code.toList = s.code.toList ++ l ∧ s'.variables = s.variables
  | [], s, s', u, h => by
      obtain ⟨-, rfl⟩ := run_pure h
      simp
  | x :: l, s, s', u, h => by
      change ((emitSpill x) >>= fun _ => l.forM emitSpill).run s = _ at h
      obtain ⟨_, s1, h1, h⟩ := run_bind h
      have := run_emit h1; subst this
      obtain ⟨h2, h3⟩ := run_forM_emit l h
      exact ⟨by rw [h2]; simp, h3⟩

/-- `saveValue` leaves the code and returns spills. -/
theorem run_saveValue {sp : IndexSet} {v : Nat} {s s' : SpillState} {r : Nat × List XInstruction}
    (h : (saveValue sp v).run s = .ok (r, s')) :
    s'.code = s.code ∧ s.variables.size ≤ s'.variables.size ∧ ∀ z ∈ r.2, xtok z = .mv := by
  unfold saveValue at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have := run_kill h1; subst this
  by_cases hc : sp.contains v
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨T, s2, h2, h⟩ := run_bind h
    obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
    obtain ⟨_, s3, h3, h⟩ := run_bind h
    have := run_remember h3; subst this
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨rfl, by simp, by simp [xtok]⟩
  · simp only [hc, Bool.not_false, ite_true] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨rfl, Nat.le_refl _, by simp⟩

theorem run_saveBuiltin {sp : IndexSet} :
    ∀ (a : builtin_res Nat) {s s' : SpillState} {r : builtin_res Nat × List XInstruction},
      (saveBuiltin sp a).run s = .ok (r, s') →
      s'.code = s.code ∧ s.variables.size ≤ s'.variables.size ∧ ∀ z ∈ r.2, xtok z = .mv
  | .BR x, s, s', r, h => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact run_saveValue h1
  | .BR_none, s, s', r, h => by
      unfold saveBuiltin at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨rfl, Nat.le_refl _, by simp⟩
  | .BR_splitlong hi lo, s, s', r, h => by
      unfold saveBuiltin at h
      obtain ⟨p, s1, h1, h⟩ := run_bind h
      obtain ⟨q, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨a1, b1, c1⟩ := run_saveBuiltin hi h1
      obtain ⟨a2, b2, c2⟩ := run_saveBuiltin lo h2
      exact ⟨a2.trans a1, Nat.le_trans b1 b2, fun z hz =>
        (List.mem_append.1 hz).elim (c1 z) (c2 z)⟩

theorem run_forM_kill : ∀ (ds : List Nat) {s s' : SpillState} {u : PUnit},
    (ds.forM killValue).run s = .ok (u, s') →
    s'.code = s.code ∧ s'.variables = s.variables ∧
      ∀ e ∈ s'.equations, e ∈ s.equations ∧ e.value ∉ ds ∧ e.temporary ∉ ds
  | [], s, s', u, h => by
      obtain ⟨-, rfl⟩ := run_pure h
      exact ⟨rfl, rfl, fun e he => ⟨he, by simp, by simp⟩⟩
  | d :: ds, s, s', u, h => by
      change ((killValue d) >>= fun _ => ds.forM killValue).run s = _ at h
      obtain ⟨_, s1, h1, h⟩ := run_bind h
      have := run_kill h1; subst this
      obtain ⟨h2, h3, h4⟩ := run_forM_kill ds h
      refine ⟨h2, h3, fun e he => ?_⟩
      obtain ⟨he1, he2, he3⟩ := h4 e he
      simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at he1
      refine ⟨he1.1, ?_, ?_⟩
      · rw [List.mem_cons, not_or]; exact ⟨he1.2.1, he2⟩
      · rw [List.mem_cons, not_or]; exact ⟨he1.2.2, he3⟩

theorem mem_killEquation {d : Nat} {E : List Equation} {e : Equation}
    (h : e ∈ killEquation d E) : e ∈ E ∧ e.value ≠ d ∧ e.temporary ≠ d := by
  simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem flowSrc_parmove_lt {ss ds : List Nat} {it ft v N : Nat} (hv : v < N)
    (hss : ∀ x ∈ ss, x < N) : ShapeKeys.flowSrc (.parmove ss ds it ft) v < N := by
  simp only [ShapeKeys.flowSrc]
  split
  · rename_i j _
    cases hj : ss[j]? with
    | none => simpa using hv
    | some x => simpa using hss x (List.mem_of_getElem? hj)
  · exact hv

section
variable {N V0 : Nat} {E0 : List Equation} {O : List XInstruction}

theorem Inv.trim {X : Nat → Prop} {s : SpillState} (h : Inv N V0 E0 X O s) (age : Nat) :
    Inv N V0 E0 X O { s with equations := trimEquations 3 age s.equations } := by
  refine ⟨h.size, h.vars, fun e he => ?_, h.defs⟩
  obtain ⟨e', he', hv, ht⟩ := trimEquations_mem 3 age s.equations e he
  rw [hv, ht]; exact h.eqs e' he'

/-- **A move before the core** keeps the invariant, against the original moves extended by it. -/
theorem mv_step {sp : IndexSet} {age : Nat} (hNV : N ≤ V0) {s s' : SpillState} {y : XInstruction}
    (hI : Inv N V0 E0 (fun _ => False) O s) (hy : xtok y = .mv)
    (hvars : ∀ v ∈ instrVars y, v < N)
    (h : (spillInstruction sp age y).run s = .ok ((), s')) :
    Inv N V0 E0 (fun _ => False) (O ++ [y]) s' ∧ Ext s s' := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hI1 : Inv N V0 E0 (fun _ => False) O s1 := hs1 ▸ hI.trim age
  have hc1 : Ext s s1 := Ext.of_code (by rw [hs1])
  clear h1
  cases y with
  | move a d =>
      dsimp only at h
      have ha : a < N := hvars a (by simp [instrVars])
      have hd : d < N := hvars d (by simp [instrVars])
      have hfs : ∀ v, v < N → ShapeKeys.flowSrc (.move a d) v < N := by
        intro v hv; simp only [ShapeKeys.flowSrc]; split <;> omega
      split at h
      · -- a move into a machine register other than AX, CX and DX: no equation survives it
        obtain ⟨_, s2, h2, h⟩ := run_bind h
        have := run_modify h2; subst this
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_modify h; subst this
        have hcl : (s1.code.push (.move a d)).toList = s1.code.toList ++ [.move a d] := by simp
        refine ⟨⟨hI1.size, fun v hv _ => ?_, fun e he => by simp at he, fun z hz w hw => ?_⟩, ?_⟩
        · simp only [hcl, chain_snoc, chain_snoc (C := O)]
          exact hI1.vars _ (hfs v hv) id
        · simp only [hcl, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hI1.defs z hz w hw
          · simp [instrDefs] at hw; subst hw; exact .inl hd
        · exact hc1.trans ⟨[.move a d], hcl, by simp [xtok]⟩
      split at h
      · obtain ⟨u, s2, h2, h⟩ := run_bind h
        obtain ⟨i2, -, tp2, e2⟩ := reload_inv hNV hI1 ha (fun h => h) h2
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_kill h4; subst this
        have := run_remember h; subst this
        have hcl : (s2.code.push (.spill u d)).toList = s2.code.toList ++ [.spill u d] := by simp
        refine ⟨⟨i2.size, fun v hv _ => ?_, fun e he => ?_, fun z hz w hw => ?_⟩, ?_⟩
        · simp only [hcl, chain_snoc, chain_snoc (C := O)]
          simp only [ShapeKeys.flowSrc]
          by_cases hvd : v = d
          · simp only [hvd, ite_true]; exact tp2.2
          · simp only [hvd, ite_false]; exact i2.vars v hv id
        · simp only [List.mem_cons] at he
          rcases he with rfl | he
          · refine ⟨tp2.1, ?_⟩
            simp only [hcl, chain_snoc, ShapeKeys.flowSrc, ite_true]
            split <;> exact tp2.2
          · obtain ⟨he, hvd, htd⟩ := mem_killEquation he
            obtain ⟨h1, h2⟩ := i2.eqs e he
            refine ⟨h1, ?_⟩
            simp only [hcl, chain_snoc, ShapeKeys.flowSrc, htd, hvd, ite_false]
            exact h2
        · simp only [hcl, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact i2.defs z hz w hw
          · simp [instrDefs] at hw; subst hw; exact .inl hd
        · exact hc1.trans (e2.trans ⟨[.spill u d], hcl, by simp [xtok]⟩)
      · obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_kill h; subst this
        have hcl : (s1.code.push (.move a d)).toList = s1.code.toList ++ [.move a d] := by simp
        refine ⟨⟨hI1.size, fun v hv _ => ?_, fun e he => ?_, fun z hz w hw => ?_⟩, ?_⟩
        · simp only [hcl, chain_snoc, chain_snoc (C := O)]
          exact hI1.vars _ (hfs v hv) id
        · obtain ⟨he, hvd, htd⟩ := mem_killEquation he
          obtain ⟨h1, h2⟩ := hI1.eqs e he
          refine ⟨h1, ?_⟩
          simp only [hcl, chain_snoc, chain_snoc (C := O), ShapeKeys.flowSrc, htd, hvd, ite_false]
          exact h2
        · simp only [hcl, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hI1.defs z hz w hw
          · simp [instrDefs] at hw; subst hw; exact .inl hd
        · exact hc1.trans ⟨[.move a d], hcl, by simp [xtok]⟩
  | parmove ss ds it ft =>
      dsimp only at h
      have hss : ∀ x ∈ ss, x < N := fun x hx => hvars x (by simp [instrVars, hx])
      have hds : ∀ x ∈ ds, x < N := fun x hx => hvars x (by simp [instrVars, hx])
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      obtain ⟨hc4, hv4, he4⟩ := run_forM_kill ds h
      have hcl : s'.code.toList = s1.code.toList ++ [.parmove ss ds it ft] := by rw [hc4]; simp
      refine ⟨⟨hv4 ▸ hI1.size, fun v hv _ => ?_, fun e he => ?_, fun z hz w hw => ?_⟩, ?_⟩
      · simp only [hcl, chain_snoc, chain_snoc (C := O)]
        exact hI1.vars _ (flowSrc_parmove_lt hv hss) id
      · obtain ⟨he, hvd, htd⟩ := he4 e he
        obtain ⟨h1, h2⟩ := hI1.eqs e he
        refine ⟨hv4 ▸ h1, ?_⟩
        simp only [hcl, chain_snoc, chain_snoc (C := O)]
        rw [flowSrc_of_not_def (y := .parmove ss ds it ft) (by simpa [instrDefs] using htd),
          flowSrc_of_not_def (y := .parmove ss ds it ft) (by simpa [instrDefs] using hvd)]
        exact h2
      · rw [hcl] at hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hI1.defs z hz w hw
        · exact .inl (hds w (by simpa [instrDefs] using hw))
      · exact hc1.trans ⟨[.parmove ss ds it ft], hcl, by simp [xtok]⟩
  | reload a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | spill a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | _ => simp [xtok] at hy

end

theorem run_map {α β : Type} {f : α → β} {m : SpillM α} {s s' : SpillState} {b : β}
    (h : (f <$> m).run s = .ok (b, s')) : ∃ a, m.run s = .ok (a, s') ∧ b = f a := by
  simp only [StateT.run_map] at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok r =>
      rw [hm] at h
      obtain ⟨a, s1⟩ := r
      simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨a, by rw [h.2], h.1.symm⟩

section
variable {N V0 : Nat} {E0 : List Equation} {O : List XInstruction}

theorem Inv.grow {X : Nat → Prop} {s s' : SpillState} (h : Inv N V0 E0 X O s)
    (hc : s'.code = s.code) (he : s'.equations = s.equations)
    (hv : s.variables.size ≤ s'.variables.size) : Inv N V0 E0 X O s' := by
  refine ⟨Nat.le_trans h.size hv, hc ▸ h.vars, fun e he' => ?_, hc ▸ h.defs⟩
  rw [he] at he'
  obtain ⟨h1, h2⟩ := h.eqs e he'
  exact ⟨Nat.lt_of_lt_of_le h1 hv, hc ▸ h2⟩

/-- Pushing `move a T` for a new temporary `T` no equation names. -/
theorem Inv.push_move {X : Nat → Prop} {s s' : SpillState} {a T : Nat} (hNV : N ≤ V0)
    (h : Inv N V0 E0 X O s) (hT : V0 ≤ T) (heq : ∀ e ∈ s.equations, e.temporary ≠ T)
    (hc : s'.code.toList = s.code.toList ++ [.move a T]) (hv : s'.variables = s.variables)
    (he : s'.equations = s.equations) :
    Inv N V0 E0 X O s' ∧ (∀ u w, TP N V0 E0 O s u w → u ≠ T → TP N V0 E0 O s' u w) ∧
      chain s'.code.toList T = chain s.code.toList a := by
  have hkeep : ∀ z, z ≠ T → chain s'.code.toList z = chain s.code.toList z := by
    intro z hz; rw [hc, chain_snoc]; simp [ShapeKeys.flowSrc, hz]
  refine ⟨⟨hv ▸ h.size, fun v hv' hX => ?_, fun e he' => ?_, fun z hz w hw => ?_⟩, ?_, ?_⟩
  · rw [hkeep v (by omega)]; exact h.vars v hv' hX
  · rw [he] at he'
    obtain ⟨h1, h2⟩ := h.eqs e he'
    exact ⟨hv ▸ h1, by rw [hkeep _ (heq e he')]; exact h2⟩
  · rw [hc] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h.defs z hz w hw
    · simp at hz; subst hz; simp [instrDefs] at hw; omega
  · intro u w ⟨h1, h2⟩ hu
    exact ⟨hv ▸ h1, by rw [hkeep u hu]; exact h2⟩
  · rw [hc, chain_snoc]; simp [ShapeKeys.flowSrc]

end

section
variable (N V0 : Nat) (E0 : List Equation) (O : List XInstruction)

/-- What the core instruction `y` emits from `s`: moves `R`, its rewriting `xC` whose operands
chain (through `R`) to those of `y` in `O`, and moves `S`. -/
def CoreOut (s : SpillState) (y : XInstruction) (s' : SpillState) : Prop :=
  ∃ R xC S, s'.code.toList = s.code.toList ++ R ++ xC :: S ∧ (∀ z ∈ R, xtok z = .mv) ∧
    (∀ z ∈ S, xtok z = .mv) ∧ (∀ z ∈ s.code.toList ++ R, ∀ w ∈ instrDefs z, w < N ∨ V0 ≤ w) ∧
    PairRel (fun u w => Sim N V0 E0 (chain (s.code.toList ++ R) u) (chain O w)) xC y

end

section
variable {N V0 : Nat} {E0 : List Equation} {O : List XInstruction}

theorem Inv.clear {X : Nat → Prop} {s : SpillState} (h : Inv N V0 E0 X O s) :
    Inv N V0 E0 X O { s with equations := [] } :=
  ⟨h.size, h.vars, fun e he => (by cases he), h.defs⟩

theorem finish {X : Nat → Prop} {s s2 s' : SpillState} {xC y : XInstruction}
    {S : List XInstruction} (hI : Inv N V0 E0 X O s2) (hE : Ext s s2)
    (hP : PairRel (TP N V0 E0 O s2) xC y)
    (hc : s'.code.toList = s2.code.toList ++ xC :: S) (hS : ∀ z ∈ S, xtok z = .mv) :
    CoreOut N V0 E0 O s y s' := by
  obtain ⟨R, hR, hRm⟩ := hE
  refine ⟨R, xC, S, by simp [hc, hR], hRm, hS, by rw [← hR]; exact hI.defs, ?_⟩
  intro ins p hp
  obtain ⟨q, hq, h1, h2⟩ := hP ins p hp
  exact ⟨q, hq, h1, by rw [← hR]; exact h2.2⟩

theorem emit_tail {s s' : SpillState} {x : XInstruction} {S : List XInstruction} {u : PUnit}
    (h : (emitSpill x >>= fun _ => S.forM emitSpill).run s = .ok (u, s')) :
    s'.code.toList = s.code.toList ++ x :: S := by
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have := run_emit h1; subst this
  rw [(run_forM_emit S h).1]; simp

/-- **The core instruction** of a block, from the invariant over the moves `O` before it. -/
theorem core_step {sp : IndexSet} {age : Nat} (hNV : N ≤ V0) {s s' : SpillState}
    {vs : Array Variable} {y : XInstruction}
    (hI : Inv N V0 E0 (fun _ => False) O s) (hy : xtok y ≠ .mv)
    (hvars : ∀ v ∈ instrVars y, v < N) (hsh : LTLReady.InsShapeIn vs y)
    (h : (spillInstruction sp age y).run s = .ok ((), s')) : CoreOut N V0 E0 O s y s' := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hI1 : Inv N V0 E0 (fun _ => False) O s1 := hs1 ▸ hI.trim age
  have hc1 : Ext s s1 := Ext.of_code (by rw [hs1])
  clear h1
  cases y with
  | op o args r =>
      dsimp only at h
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      have gen : ((do
          let arguments ← args.mapM (reloadValue sp)
          let (result, after) ← saveValue sp r
          emitSpill (.op o arguments result)
          after.forM emitSpill : SpillM Unit)).run s1 = .ok ((), s') →
          CoreOut N V0 E0 O s (.op o args r) s' := by
        intro h
        obtain ⟨us, s2, h2, h⟩ := run_bind h
        obtain ⟨i2, -, pw2, e2⟩ := reloads_inv hNV args hI1
          (fun v hv => ⟨hargs v hv, id⟩) h2
        obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
        obtain ⟨hc3, hv3, hm3⟩ := run_saveValue h3
        exact finish i2 (hc1.trans e2) (pairRel_op pw2) (by rw [emit_tail h, hc3]) hm3
      cases hta : twoAddress o
      · simp only [hta] at h
        exact gen h
      cases args with
      | nil => simp only [hta] at h; exact gen h
      | cons first rest =>
          simp only [hta] at h
          have hfirst : first < N := hargs first (by simp)
          have hrest : ∀ v ∈ rest, v < N := fun v hv => hargs v (by simp [hv])
          have hr : r < N := hvars r (by simp [instrVars])
          have hshape : first = r ∨ r ∉ rest := hsh hta
          have hV := hI1.size
          cases hcr : sp.contains r <;> cases hcf : sp.contains first <;>
            simp only [hcr, hcf] at h
          · -- neither spilled
            obtain ⟨us, s2, h2, h⟩ := run_bind h
            obtain ⟨i2, -, pw2, e2⟩ := reloads_inv hNV rest hI1 (fun v hv => ⟨hrest v hv, id⟩) h2
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_emit h3; subst this
            have := run_kill h; subst this
            exact finish (S := []) (xC := .op o (first :: us) r) i2 (hc1.trans e2)
              (pairRel_op (Pw.cons (tp_var hNV i2 hfirst id) pw2)) (by simp) (by simp)
          · -- the first operand spilled, the result not
            have hne : first ≠ r := by rintro rfl; rw [hcr] at hcf; cases hcf
            have hnr : r ∉ rest := hshape.resolve_left hne
            obtain ⟨_, s2, h2, h⟩ := run_bind h
            have := run_kill h2; subst this
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            have hcl : (s1.code.push (.move first r)).toList = s1.code.toList ++ [.move first r] := by
              simp
            let sA : SpillState := { s1 with
              equations := { value := first, temporary := r } :: killEquation r s1.equations,
              code := s1.code.push (.move first r) }
            have hkeep : ∀ z, z ≠ r → chain sA.code.toList z = chain s1.code.toList z := by
              intro z hz; show chain (s1.code.push _).toList z = _
              rw [hcl, chain_snoc]; simp [ShapeKeys.flowSrc, hz]
            have hrr : chain sA.code.toList r = chain s1.code.toList first := by
              show chain (s1.code.push _).toList r = _
              rw [hcl, chain_snoc]; simp [ShapeKeys.flowSrc]
            have hA : Inv N V0 E0 (· = r) O sA := by
              refine ⟨hV, fun v hv hX => ?_, fun e he => ?_, fun z hz w hw => ?_⟩
              · rw [hkeep v hX]; exact hI1.vars v hv id
              · simp only [sA, List.mem_cons] at he
                rcases he with rfl | he
                · exact ⟨by show r < s1.variables.size; omega,
                    by show Sim N V0 E0 (chain sA.code.toList r) (chain O first)
                       rw [hrr]; exact hI1.vars first hfirst id⟩
                · obtain ⟨he, -, htd⟩ := mem_killEquation he
                  obtain ⟨h1, h2⟩ := hI1.eqs e he
                  exact ⟨h1, by rw [hkeep _ htd]; exact h2⟩
              · simp only [sA, hcl, List.mem_append, List.mem_singleton] at hz
                rcases hz with hz | rfl
                · exact hI1.defs z hz w hw
                · simp [instrDefs] at hw; subst hw; exact .inl hr
            have tpA : TP N V0 E0 O sA r first :=
              ⟨by show r < s1.variables.size; omega, by rw [hrr]; exact hI1.vars first hfirst id⟩
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            obtain ⟨i5, st5, pw5, e5⟩ := reloads_inv hNV rest hA
              (fun v hv => ⟨hrest v hv, fun h => hnr (h ▸ hv)⟩) h5
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            have := run_kill h; subst this
            exact finish (S := []) (xC := .op o (r :: us) r) i5 (hc1.trans (Ext.trans (⟨[.move first r], hcl, by simp [xtok]⟩ : Ext s1 sA) e5))
              (pairRel_op (Pw.cons (st5 _ _ tpA) pw5)) (by simp) (by simp)
          · -- the result spilled, the first operand not
            obtain ⟨T, s2, h2, h⟩ := run_bind h
            obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
            have i2 : Inv N V0 E0 (fun _ => False) O
                { s1 with variables := s1.variables.push { type := info.type } } :=
              hI1.grow rfl rfl (by simp)
            obtain ⟨us, s3, h3, h⟩ := run_bind h
            obtain ⟨i3, -, pw3, e3⟩ := reloads_inv hNV rest i2 (fun v hv => ⟨hrest v hv, id⟩) h3
            obtain ⟨hav, hT3, heq3⟩ := reloads_avoid (T := s1.variables.size) rest h3 (by simp)
              (fun e he => by have := (hI1.eqs e he).1; dsimp only at he ⊢; omega)
              (fun v hv => by have := hrest v hv; omega)
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            let s4 : SpillState := { s3 with code := s3.code.push (.move first s1.variables.size) }
            obtain ⟨i4, tr4, hch4⟩ := Inv.push_move (s' := s4) (a := first) hNV i3 hV heq3
              (by simp [s4]) rfl rfl
            have tp4 : TP N V0 E0 O s4 s1.variables.size first :=
              ⟨hT3, by rw [hch4]; exact i3.vars first hfirst id⟩
            have pw4 := Pw.cons tp4 (⟨pw3.1, fun p hp => tr4 _ _ (pw3.2 p hp)
              (hav _ (List.of_mem_zip hp).1)⟩ : Pw _ us rest)
            obtain ⟨_, s5, h5, h⟩ := run_bind h
            have := run_emit h5; subst this
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            obtain ⟨_, s7, h7, h⟩ := run_bind h
            have := run_kill h7; subst this
            have := run_remember h; subst this
            exact finish (S := [.spill s1.variables.size r])
              (xC := .op o (s1.variables.size :: us) s1.variables.size) i4
              (hc1.trans ((Ext.of_code rfl).trans (e3.trans ⟨[.move first s1.variables.size],
                by simp [s4], by simp [xtok]⟩)))
              (pairRel_op pw4) (by simp [s4]) (by simp [xtok])
          · -- both spilled
            obtain ⟨T, s2, h2, h⟩ := run_bind h
            obtain ⟨info, rfl, rfl⟩ := run_spillTemporary h2
            obtain ⟨_, s3, h3, h⟩ := run_bind h
            have := run_remember h3; subst this
            obtain ⟨_, s4, h4, h⟩ := run_bind h
            have := run_emit h4; subst this
            let s4 : SpillState := { s1 with
              variables := s1.variables.push { type := info.type },
              equations := { value := first, temporary := s1.variables.size } :: s1.equations,
              code := s1.code.push (.reload first s1.variables.size) }
            obtain ⟨i4, -, tp4⟩ := fresh_reload (info := { type := info.type }) (s := s1) (s' := s4)
              hNV hI1 hfirst id rfl rfl rfl rfl
            obtain ⟨us, s5, h5, h⟩ := run_bind h
            obtain ⟨i5, st5, pw5, e5⟩ := reloads_inv hNV rest i4 (fun v hv => ⟨hrest v hv, id⟩) h5
            obtain ⟨_, s6, h6, h⟩ := run_bind h
            have := run_emit h6; subst this
            obtain ⟨_, s7, h7, h⟩ := run_bind h
            have := run_emit h7; subst this
            obtain ⟨_, s8, h8, h⟩ := run_bind h
            have := run_kill h8; subst this
            obtain ⟨_, s9, h9, h⟩ := run_bind h
            have := run_kill h9; subst this
            have := run_remember h; subst this
            exact finish (S := [.spill s1.variables.size r])
              (xC := .op o (s1.variables.size :: us) s1.variables.size) i5
              (hc1.trans (Ext.trans (⟨[.reload first s1.variables.size], by simp [s4],
                by simp [xtok]⟩ : Ext s1 s4) e5))
              (pairRel_op (Pw.cons (st5 _ _ tp4) pw5)) (by simp) (by simp [xtok])
  | load c a args r =>
      dsimp only at h
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨i2, -, pw2, e2⟩ := reloads_inv hNV args hI1 (fun v hv => ⟨hargs v hv, id⟩) h2
      obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
      obtain ⟨hc3, hv3, hm3⟩ := run_saveValue h3
      exact finish i2 (hc1.trans e2) (pairRel_load pw2) (by rw [emit_tail h, hc3]) hm3
  | store c a args src =>
      dsimp only at h
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      have hsrc : src < N := hvars src (by simp [instrVars])
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨i2, -, pw2, e2⟩ := reloads_inv hNV args hI1 (fun v hv => ⟨hargs v hv, id⟩) h2
      obtain ⟨u, s3, h3, h⟩ := run_bind h
      obtain ⟨i3, st3, tp3, e3⟩ := reload_inv hNV i2 hsrc id h3
      have := run_emit h; subst this
      exact finish (S := []) (xC := .store c a us u) i3 (hc1.trans (e2.trans e3))
        (pairRel_store (pw2.mono st3) tp3) (by simp) (by simp)
  | call sg tgt args res =>
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      have hT : ∃ tgt' s2, Inv N V0 E0 (fun _ => False) O s2 ∧ Ext s1 s2 ∧
          TgtRel (TP N V0 E0 O s2) tgt' tgt ∧
          (((emitSpill (.call sg tgt' args res)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            obtain ⟨i2, -, tp2, e2⟩ := reload_inv hNV hI1.clear
              (hvars v (by simp [instrVars, targetUses])) id h2'
            exact ⟨Sum.inl u, s2, i2, (Ext.of_code rfl).trans e2, tp2, h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, hI1.clear, Ext.of_code rfl, rfl, h⟩
      obtain ⟨tgt', s2, i2, e2, t2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact finish (S := []) (xC := .call sg tgt' args res) i2 (hc1.trans e2)
        (pairRel_call t2 fun w hw => tp_var hNV i2 (hargs w hw) id) (by simp) (by simp)
  | tailcall sg tgt args =>
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      have hT : ∃ tgt' s2, Inv N V0 E0 (fun _ => False) O s2 ∧ Ext s1 s2 ∧
          TgtRel (TP N V0 E0 O s2) tgt' tgt ∧
          (((emitSpill (.tailcall sg tgt' args)) >>= fun _ =>
            (modify fun state => { state with equations := [] } : SpillM Unit)).run s2 =
            .ok ((), s')) := by
        cases tgt with
        | inl v =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨u, h2', rfl⟩ := run_map h2
            obtain ⟨i2, -, tp2, e2⟩ := reload_inv hNV hI1.clear
              (hvars v (by simp [instrVars, targetUses])) id h2'
            exact ⟨Sum.inl u, s2, i2, (Ext.of_code rfl).trans e2, tp2, h⟩
        | inr id' =>
            dsimp only at h
            obtain ⟨_, s0', h0', h⟩ := run_bind h
            have := run_modify h0'; subst this
            obtain ⟨tgt', s2, h2, h⟩ := run_bind h
            obtain ⟨h2a, h2b⟩ := run_pure h2
            rw [h2a, h2b] at h
            exact ⟨Sum.inr id', _, hI1.clear, Ext.of_code rfl, rfl, h⟩
      obtain ⟨tgt', s2, i2, e2, t2, h⟩ := hT
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      have := run_modify h; subst this
      exact finish (S := []) (xC := .tailcall sg tgt' args) i2 (hc1.trans e2)
        (pairRel_tailcall t2 fun w hw => tp_var hNV i2 (hargs w hw) id) (by simp) (by simp)
  | cond c args s1' s2' =>
      dsimp only at h
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      obtain ⟨us, s2, h2, h⟩ := run_bind h
      obtain ⟨i2, -, pw2, e2⟩ := reloads_inv hNV args hI1 (fun v hv => ⟨hargs v hv, id⟩) h2
      have := run_emit h; subst this
      exact finish (S := []) (xC := .cond c us s1' s2') i2 (hc1.trans e2) (pairRel_cond pw2)
        (by simp) (by simp)
  | jumptable a tbl =>
      dsimp only at h
      obtain ⟨u, s2, h2, h⟩ := run_bind h
      obtain ⟨i2, -, tp2, e2⟩ := reload_inv hNV hI1 (hvars a (by simp [instrVars])) id h2
      have := run_emit h; subst this
      exact finish (S := []) (xC := .jumptable u tbl) i2 (hc1.trans e2) (pairRel_jumptable tp2)
        (by simp) (by simp)
  | ret args =>
      dsimp only at h
      have hargs : ∀ v ∈ args, v < N := fun v hv => hvars v (by simp [instrVars, hv])
      obtain ⟨_, s2, h2, h⟩ := run_bind h
      have := run_emit h2; subst this
      have := run_modify h; subst this
      exact finish (S := []) (xC := .ret args) hI1 hc1
        (pairRel_ret fun w hw => tp_var hNV hI1 (hargs w hw) id) (by simp) (by simp)
  | branch t =>
      dsimp only at h
      have := run_emit h; subst this
      exact finish (S := []) (xC := .branch t) hI1 hc1 pairRel_branch (by simp) (by simp)
  | builtin e args r =>
      have hargs : ∀ v ∈ params_of_builtin_args args, v < N := fun v hv =>
        hvars v (by simp [instrVars, hv])
      have hpw1 : Pw (TP N V0 E0 O s1) (params_of_builtin_args args) (params_of_builtin_args args) :=
        Pw.self fun w hw => tp_var hNV hI1 (hargs w hw) id
      cases e
      all_goals dsimp only [clearsAroundBuiltin, Bool.false_eq_true, ↓reduceIte] at h
      all_goals first
        | (obtain ⟨⟨r', after⟩, s2, h2, h⟩ := run_bind h
           obtain ⟨hc2, -, hm2⟩ := run_saveBuiltin r h2
           exact finish (xC := .builtin _ args r') hI1 hc1 (pairRel_builtin hpw1)
             (by rw [emit_tail h, hc2]) hm2)
        | (have hI1' := hI1
           have hc1' : Ext s1 s1 := Ext.refl _
           obtain ⟨us, s2, h2, h⟩ := run_bind h
           obtain ⟨i2, -, pw2, e2⟩ := reloadBuiltins_inv hNV args hI1'
             (fun v hv => ⟨hargs v hv, id⟩) h2
           obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
           obtain ⟨hc3, -, hm3⟩ := run_saveBuiltin r h3
           first
             | exact finish (xC := .builtin _ us r') i2 (hc1.trans (hc1'.trans e2))
                 (pairRel_builtin pw2) (by rw [emit_tail (by simpa using h), hc3]) hm3
             | (obtain ⟨_, s4, h4, h⟩ := run_bind h
                obtain ⟨_, s5, h5, h⟩ := run_bind h
                have := run_modify h; subst this
                have := run_emit h4; subst this
                obtain ⟨hc5, -⟩ := run_forM_emit after h5
                exact finish (xC := .builtin _ us r') i2 (hc1.trans (hc1'.trans e2))
                  (pairRel_builtin pw2) (by show s5.code.toList = _; rw [hc5]; simp [hc3]) hm3))
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           have hs := run_modify h1'
           subst hs
           have hI1' := hI1.clear
           have hc1' : Ext s1 { s1 with equations := [] } := Ext.of_code rfl
           obtain ⟨us, s2, h2, h⟩ := run_bind h
           obtain ⟨i2, -, pw2, e2⟩ := reloadBuiltins_inv hNV args hI1'
             (fun v hv => ⟨hargs v hv, id⟩) h2
           obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
           obtain ⟨hc3, -, hm3⟩ := run_saveBuiltin r h3
           first
             | exact finish (xC := .builtin _ us r') i2 (hc1.trans (hc1'.trans e2))
                 (pairRel_builtin pw2) (by rw [emit_tail (by simpa using h), hc3]) hm3
             | (obtain ⟨_, s4, h4, h⟩ := run_bind h
                obtain ⟨_, s5, h5, h⟩ := run_bind h
                have := run_modify h; subst this
                have := run_emit h4; subst this
                obtain ⟨hc5, -⟩ := run_forM_emit after h5
                exact finish (xC := .builtin _ us r') i2 (hc1.trans (hc1'.trans e2))
                  (pairRel_builtin pw2) (by show s5.code.toList = _; rw [hc5]; simp [hc3]) hm3))
        | (obtain ⟨_, s1', h1', h⟩ := run_bind h
           obtain ⟨hk1, hk2, hk3⟩ := run_forM_kill _ h1'
           have hI1' : Inv N V0 E0 _ O s1' :=
             ⟨by rw [hk2]; exact hI1.size, fun v hv hx => by rw [hk1]; exact hI1.vars v hv hx,
              fun e he => by rw [hk1, hk2]; exact hI1.eqs e (hk3 e he).1,
              by rw [hk1]; exact hI1.defs⟩
           have hpw1' : Pw (TP N V0 E0 O s1') (params_of_builtin_args args)
               (params_of_builtin_args args) :=
             Pw.self fun w hw => tp_var hNV hI1' (hargs w hw) id
           obtain ⟨⟨r', after⟩, s2, h2, h⟩ := run_bind h
           obtain ⟨hc2, -, hm2⟩ := run_saveBuiltin r h2
           exact finish (xC := .builtin _ args r') hI1' (hc1.trans (Ext.of_code hk1))
             (pairRel_builtin hpw1') (by rw [emit_tail h, hc2]) hm2)
  | move _ _ => simp [xtok] at hy
  | reload _ _ => simp [xtok] at hy
  | spill _ _ => simp [xtok] at hy
  | parmove _ _ _ _ => simp [xtok] at hy

end

/-! ## After the core: only moves and the branch -/

/-- A move-like instruction or a branch. -/
def MvB (z : XInstruction) : Prop := xtok z = .mv ∨ ∃ t, z = .branch t

/-- The code grows by moves and branches. -/
def ExtB (s s' : SpillState) : Prop :=
  ∃ D, s'.code.toList = s.code.toList ++ D ∧ ∀ y ∈ D, MvB y

theorem Ext.extB {s s' : SpillState} (h : Ext s s') : ExtB s s' := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h1, fun y hy => .inl (h2 y hy)⟩

theorem ExtB.trans {s1 s2 s3 : SpillState} (h1 : ExtB s1 s2) (h2 : ExtB s2 s3) : ExtB s1 s3 := by
  obtain ⟨D1, e1, m1⟩ := h1
  obtain ⟨D2, e2, m2⟩ := h2
  exact ⟨D1 ++ D2, by rw [e2, e1, List.append_assoc], fun y hy =>
    (List.mem_append.1 hy).elim (m1 y) (m2 y)⟩

theorem ExtB.push {s s' : SpillState} {z : XInstruction} (hz : MvB z)
    (h : s'.code = s.code.push z) : ExtB s s' := ⟨[z], by rw [h]; simp, by simpa using hz⟩

theorem reload_ext {sp : IndexSet} {v u : Nat} {s s' : SpillState}
    (h : (reloadValue sp v).run s = .ok (u, s')) : Ext s s' := by
  rcases run_reload h with ⟨-, rfl⟩ | ⟨_, -, -, -, hc, -, -⟩ | ⟨_, -, -, hc, -⟩
  · exact Ext.refl _
  · exact Ext.of_code hc
  · exact ⟨[.reload v u], by rw [hc]; simp, by simp [xtok]⟩

/-- A move or branch after the core emits moves and branches. -/
theorem tail_step {sp : IndexSet} {age : Nat} {s s' : SpillState} {y : XInstruction} (hy : MvB y)
    (h : (spillInstruction sp age y).run s = .ok ((), s')) : ExtB s s' := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  have hs1 := run_modify h1
  have hc1 : ExtB s s1 := (Ext.of_code (by rw [hs1])).extB
  clear h1
  refine hc1.trans ?_
  cases y with
  | move a d =>
      dsimp only at h
      split at h
      · obtain ⟨_, s2, h2, h⟩ := run_bind h
        have := run_modify h2; subst this
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_modify h; subst this
        exact ExtB.push (.inl rfl) rfl
      split at h
      · obtain ⟨u, s2, h2, h⟩ := run_bind h
        obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        obtain ⟨_, s4, h4, h⟩ := run_bind h
        have := run_kill h4; subst this
        have := run_remember h; subst this
        exact (reload_ext h2).extB.trans (ExtB.push (.inl rfl) rfl)
      · obtain ⟨_, s3, h3, h⟩ := run_bind h
        have := run_emit h3; subst this
        have := run_kill h; subst this
        exact ExtB.push (.inl rfl) rfl
  | parmove ss ds it ft =>
      dsimp only at h
      obtain ⟨_, s3, h3, h⟩ := run_bind h
      have := run_emit h3; subst this
      obtain ⟨hc4, -, -⟩ := run_forM_kill ds h
      exact ExtB.push (.inl rfl) hc4
  | branch t =>
      dsimp only at h
      have := run_emit h; subst this
      exact ExtB.push (.inr ⟨t, rfl⟩) rfl
  | reload a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | spill a d =>
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at h
  | _ => rcases hy with hy | ⟨_, hy⟩ <;> cases hy

theorem tail_step' {sp : IndexSet} {age : Nat} {b : Bool} {s s' : SpillState} {y : XInstruction}
    (hy : MvB y) (h : (spillStep sp age b y).run s = .ok ((), s')) : ExtB s s' := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have := tail_step hy h1
  cases b <;> exact this

theorem mv_step' {N V0 : Nat} {E0 : List Equation} {O : List XInstruction} {sp : IndexSet}
    {age : Nat} {b : Bool} (hNV : N ≤ V0) {s s' : SpillState} {y : XInstruction}
    (hI : Inv N V0 E0 (fun _ => False) O s) (hy : xtok y = .mv)
    (hvars : ∀ v ∈ instrVars y, v < N)
    (h : (spillStep sp age b y).run s = .ok ((), s')) :
    Inv N V0 E0 (fun _ => False) (O ++ [y]) s' ∧ Ext s s' := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have hI' : Inv N V0 E0 (fun _ => False) O (SpillStep.clearIf b s) := by
    cases b
    · exact hI
    · exact hI.clear
  obtain ⟨i1, e1⟩ := mv_step hNV hI' hy hvars h1
  cases b
  · exact ⟨i1, e1⟩
  · exact ⟨i1.clear, e1⟩

theorem core_step' {N V0 : Nat} {E0 : List Equation} {O : List XInstruction} {sp : IndexSet}
    {age : Nat} {b : Bool} (hNV : N ≤ V0) {s s' : SpillState}
    {vs : Array Variable} {y : XInstruction}
    (hI : Inv N V0 E0 (fun _ => False) O s) (hy : xtok y ≠ .mv)
    (hvars : ∀ v ∈ instrVars y, v < N) (hsh : LTLReady.InsShapeIn vs y)
    (h : (spillStep sp age b y).run s = .ok ((), s')) : CoreOut N V0 E0 O s y s' := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have hI' : Inv N V0 E0 (fun _ => False) O (SpillStep.clearIf b s) := by
    cases b
    · exact hI
    · exact hI.clear
  have := core_step hNV hI' hy hvars hsh h1
  cases b <;> exact this

theorem forM_run_cons {sp : IndexSet} {age : Nat} {b : Bool} {y : XInstruction} {l : List XInstruction}
    {s s' : SpillState} {u : PUnit}
    (h : ((y :: l).forM (spillStep sp age b)).run s = .ok (u, s')) :
    ∃ s1, (spillStep sp age b y).run s = .ok ((), s1) ∧
      (l.forM (spillStep sp age b)).run s1 = .ok (u, s') := by
  change ((spillStep sp age b y) >>= fun _ => l.forM (spillStep sp age b)).run s = _ at h
  obtain ⟨_, s1, h1, h⟩ := run_bind h
  exact ⟨s1, h1, h⟩

theorem forM_run_append {sp : IndexSet} {age : Nat} {b : Bool} :
    ∀ (l1 : List XInstruction) {l2 : List XInstruction} {s s' : SpillState} {u : PUnit},
      ((l1 ++ l2).forM (spillStep sp age b)).run s = .ok (u, s') →
      ∃ s1, (l1.forM (spillStep sp age b)).run s = .ok ((), s1) ∧
        (l2.forM (spillStep sp age b)).run s1 = .ok (u, s')
  | [], l2, s, s', u, h => ⟨s, rfl, h⟩
  | a :: l1, l2, s, s', u, h => by
      obtain ⟨t, h1, h⟩ := forM_run_cons (l := l1 ++ l2) h
      obtain ⟨t1, h2, h3⟩ := forM_run_append l1 h
      refine ⟨t1, ?_, h3⟩
      change ((spillStep sp age b a) >>= fun _ => l1.forM (spillStep sp age b)).run s = _
      rw [StateT.run_bind, h1]
      exact h2

theorem tail_run {sp : IndexSet} {age : Nat} {b : Bool} :
    ∀ (l : List XInstruction) {s s' : SpillState} {u : PUnit}, (∀ y ∈ l, MvB y) →
      (l.forM (spillStep sp age b)).run s = .ok (u, s') → ExtB s s'
  | [], s, s', u, _, h => by
      obtain ⟨-, rfl⟩ := run_pure h
      exact (Ext.refl _).extB
  | y :: l, s, s', u, hl, h => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      exact (tail_step' (hl y (by simp)) h1).trans (tail_run l (fun z hz => hl z (by simp [hz])) h)

section
variable {N V0 : Nat} {E0 : List Equation}

theorem mv_run {sp : IndexSet} {age : Nat} {b : Bool} (hNV : N ≤ V0) :
    ∀ (l : List XInstruction) {O : List XInstruction} {s s' : SpillState} {u : PUnit},
      Inv N V0 E0 (fun _ => False) O s → (∀ y ∈ l, xtok y = .mv) →
      (∀ y ∈ l, ∀ v ∈ instrVars y, v < N) →
      (l.forM (spillStep sp age b)).run s = .ok (u, s') →
      Inv N V0 E0 (fun _ => False) (O ++ l) s' ∧ Ext s s'
  | [], O, s, s', u, hI, _, _, h => by
      obtain ⟨-, rfl⟩ := run_pure h
      exact ⟨by simpa using hI, Ext.refl _⟩
  | y :: l, O, s, s', u, hI, hm, hv, h => by
      obtain ⟨s1, h1, h⟩ := forM_run_cons h
      obtain ⟨i1, e1⟩ := mv_step' hNV hI (hm y (by simp)) (hv y (by simp)) h1
      obtain ⟨i2, e2⟩ := mv_run hNV l i1 (fun z hz => hm z (by simp [hz]))
        (fun z hz => hv z (by simp [hz])) h
      exact ⟨by simpa using i2, e1.trans e2⟩

end

/-! ## Token shapes -/

def MvBt (t : Tok) : Prop := t = .mv ∨ ∃ s, t = .branch s

/-- After a non-move token only moves and branches follow. -/
def AC (ts : List Tok) : Prop := ∀ A t B, ts = A ++ t :: B → t ≠ .mv → ∀ u ∈ B, MvBt u

theorem ac_tail {t : Tok} {rest : List Tok} (h : ∀ u ∈ rest, MvBt u) : AC (t :: rest) := by
  intro A t' B hts _ u hu
  cases A with
  | nil => simp at hts; exact h u (hts.2 ▸ hu)
  | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at hts
      exact h u (by rw [hts.2]; simp [hu])

theorem ac_mv : ∀ {ms ts : List Tok}, AllMv ms → AC ts → AC (ms ++ ts)
  | [], _, _, h => by simpa using h
  | m :: ms, ts, hm, h => by
      intro A t B hts ht u hu
      have hm0 : m = .mv := hm m (by simp)
      cases A with
      | nil => simp at hts; exact absurd (hts.1 ▸ hm0) ht
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hts
          exact ac_mv (fun t ht => hm t (by simp [ht])) h A t B hts.2 ht u hu

theorem mvbt_allMv {ms : List Tok} (h : AllMv ms) : ∀ u ∈ ms, MvBt u := fun u hu => .inl (h u hu)

theorem tshaped_ac {ins : RTL.instruction} {ts : List Tok} (h : TShaped ins ts) : AC ts := by
  have hb : ∀ s, ∀ u ∈ [Tok.branch s], MvBt u := fun s u hu => by simp at hu; exact .inr ⟨s, hu⟩
  have hnil : ∀ u ∈ ([] : List Tok), MvBt u := by simp
  have hmb : ∀ (ms : List Tok) s, AllMv ms → ∀ u ∈ ms ++ [Tok.branch s], MvBt u := by
    intro ms s hm u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact .inl (hm u hu)
    · exact hb s u hu
  cases ins <;> simp only [TShaped] at h
  case Inop s =>
    obtain ⟨ms, hm, rfl⟩ := h; exact ac_mv hm (ac_tail hnil)
  case Iop =>
    obtain ⟨ms, ms', hm, hm', rfl | rfl⟩ := h
    · rw [List.append_assoc]; exact ac_mv hm (ac_mv hm' (ac_tail hnil))
    · rw [List.append_assoc, List.cons_append]; exact ac_mv hm (ac_tail (hmb ms' _ hm'))
  case Iload =>
    obtain ⟨ms, ms', hm, hm', rfl | rfl⟩ := h
    · rw [List.append_assoc]; exact ac_mv hm (ac_mv hm' (ac_tail hnil))
    · rw [List.append_assoc, List.cons_append]; exact ac_mv hm (ac_tail (hmb ms' _ hm'))
  case Istore =>
    obtain ⟨ms, hm, rfl⟩ := h; exact ac_mv hm (ac_tail (hb _))
  case Icall =>
    obtain ⟨ms, ms', hm, hm', rfl⟩ := h
    rw [List.append_assoc, List.cons_append]; exact ac_mv hm (ac_tail (hmb ms' _ hm'))
  case Itailcall =>
    obtain ⟨ms, hm, rfl⟩ := h; exact ac_mv hm (ac_tail hnil)
  case Ibuiltin =>
    obtain ⟨ms, ms', hm, hm', rfl⟩ := h
    rw [List.append_assoc, List.cons_append]; exact ac_mv hm (ac_tail (hmb ms' _ hm'))
  case Icond =>
    obtain ⟨ms, hm, rfl⟩ := h; exact ac_mv hm (ac_tail hnil)
  case Ijumptable =>
    obtain ⟨ms, hm, rfl⟩ := h; exact ac_mv hm (ac_tail hnil)
  case Ireturn =>
    obtain ⟨ms, hm, rfl⟩ := h; exact ac_mv hm (ac_tail hnil)

theorem mvB_of_tok {z : XInstruction} (h : MvBt (xtok z)) : MvB z := by
  rcases h with h | ⟨s, h⟩
  · exact .inl h
  · cases z <;> simp [xtok] at h; subst h; exact .inr ⟨_, rfl⟩

theorem after_core {ins : RTL.instruction} {l A B : List XInstruction} {y : XInstruction}
    (h : TShaped ins (l.map xtok)) (hl : l = A ++ y :: B) (hy : xtok y ≠ .mv) : ∀ z ∈ B, MvB z := by
  intro z hz
  subst hl
  refine mvB_of_tok (tshaped_ac h (A.map xtok) (xtok y) (B.map xtok) (by simp) hy _ ?_)
  exact List.mem_map_of_mem hz

/-! ## One block -/

theorem split_first : ∀ l : List XInstruction, (∀ z ∈ l, xtok z = .mv) ∨
    ∃ A y B, l = A ++ y :: B ∧ (∀ z ∈ A, xtok z = .mv) ∧ xtok y ≠ .mv
  | [] => .inl (by simp)
  | z :: l => by
      by_cases hz : xtok z = .mv
      · rcases split_first l with h | ⟨A, y, B, rfl, hA, hy⟩
        · exact .inl fun w hw => by
            rcases List.mem_cons.1 hw with rfl | hw
            · exact hz
            · exact h w hw
        · exact .inr ⟨z :: A, y, B, rfl, fun w hw => by
            rcases List.mem_cons.1 hw with rfl | hw
            · exact hz
            · exact hA w hw, hy⟩
      · exact .inr ⟨[], z, l, rfl, by simp, hz⟩

theorem locate {P : XInstruction → Prop} :
    ∀ {A B pre post : List XInstruction} {xC x : XInstruction}, (∀ z ∈ A, P z) →
      (∀ z ∈ B, P z) → ¬ P x → A ++ xC :: B = pre ++ x :: post → pre = A ∧ x = xC
  | [], B, pre, post, xC, x, _, hB, hx, h => by
      cases pre with
      | nil => simp at h; exact ⟨rfl, h.1.symm⟩
      | cons a pre =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd (hB x (by rw [h.2]; simp)) hx
  | a :: A, B, pre, post, xC, x, hA, hB, hx, h => by
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd (h.1 ▸ hA a (by simp)) hx
      | cons p pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨e1, e2⟩ := locate (fun z hz => hA z (by simp [hz])) hB hx h.2
          exact ⟨by rw [e1, h.1], e2⟩

theorem operandPairs_branch (ins : RTL.instruction) (t : RTL.node) :
    operandPairs ins (.branch t) = [] := by
  cases ins with
  | Ibuiltin ef _ _ _ => cases ef <;> simp [operandPairs, ShapeWebs.argPairs]
  | _ => simp [operandPairs, ShapeWebs.argPairs]

/-- **Operand chains of one rewritten block.** In the spill rewriting of a block of `X1` from
start equations with temporaries `≥ X1.variables.size`, the move chain of each operand of a
non-move instruction ends where the original operand's chain ends (`root`), or at the temporary
of a start equation remembered for it, which the instructions before never write. -/
theorem block_chains {X1 : XFunction} (hwf : XWellFormed X1) (hshape : LTLReady.EmitShape X1)
    {sp : IndexSet} {age k : Nat} {b0 : XBlock} (hb0 : X1.blocks[k]? = some b0)
    {ins : RTL.instruction} (hT : TShaped ins (b0.instructions.map xtok)) (root : reg → Nat)
    (G : reg → Prop)
    (hO : ∀ pre x post, b0.instructions = pre ++ x :: post → xtok x ≠ .mv →
      operandPairs ins x ≠ [] →
      (∀ y ∈ pre, xtok y = .mv) ∧ ∀ p ∈ operandPairs ins x, chain pre p.2 = root p.1 ∧ G p.1)
    {s0 s1 : SpillState} (hc : s0.code = #[]) (hN : X1.variables.size ≤ s0.variables.size)
    (hE : ∀ e ∈ s0.equations, X1.variables.size ≤ e.temporary ∧ e.temporary < s0.variables.size)
    {iso : Bool} (hrun : (b0.instructions.forM (spillStep sp age iso)).run s0 = .ok ((), s1)) :
    ∀ pre x post, s1.code.toList = pre ++ x :: post → xtok x ≠ .mv →
    ∀ p ∈ operandPairs ins x, G p.1 ∧ (chain pre p.2 = root p.1 ∨
      ((∃ e ∈ s0.equations, e.temporary = chain pre p.2 ∧ e.value = root p.1) ∧
        ∀ y ∈ pre, chain pre p.2 ∉ instrDefs y)) := by
  intro pre x post hsplit hx p hp
  let N := X1.variables.size
  let V0 := s0.variables.size
  let E0 := s0.equations
  have hmem : b0 ∈ X1.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0)
  have hvars : ∀ y ∈ b0.instructions, ∀ v ∈ instrVars y, v < N := fun y hy v hv =>
    ((hwf.2 b0 hmem).2 y hy).1 v hv
  have hsh : ∀ y ∈ b0.instructions, LTLReady.InsShapeIn X1.variables y := fun y hy =>
    hshape b0 hmem y hy
  have hc0 : s0.code.toList = [] := by rw [hc]
  have hI0 : Inv N V0 E0 (fun _ => False) [] s0 := by
    refine ⟨Nat.le_refl _, fun v _ _ => ?_, fun e he => ?_, fun z hz => ?_⟩
    · rw [hc0]; exact .inl rfl
    · obtain ⟨h1, h2⟩ := hE e he
      refine ⟨h2, ?_⟩
      rw [hc0]
      exact .inr ⟨⟨e, he, rfl, rfl⟩, h1, h2⟩
    · rw [hc0] at hz; cases hz
  have hxb : ¬ MvB x := by
    rintro (h | ⟨t, rfl⟩)
    · exact hx h
    · rw [operandPairs_branch] at hp; cases hp
  rcases split_first b0.instructions with hall | ⟨A, y, B, hAB, hA, hy⟩
  · obtain ⟨-, D, hD, hDm⟩ := mv_run (E0 := E0) (sp := sp) (age := age) (Nat.le_trans (Nat.le_refl _) hN)
      b0.instructions hI0 hall (fun y hy => hvars y hy) hrun
    rw [hD, hc0, List.nil_append] at hsplit
    exact absurd (hDm x (by rw [hsplit]; simp)) hx
  · have hrun' := hrun
    rw [hAB] at hrun'
    obtain ⟨sA, hA1, hrest⟩ := forM_run_append A hrun'
    obtain ⟨sY, hY, hB⟩ := forM_run_cons hrest
    have hAm : ∀ z ∈ A, z ∈ b0.instructions := fun z hz => by rw [hAB]; simp [hz]
    have hym : y ∈ b0.instructions := by rw [hAB]; simp
    obtain ⟨iA, DA, hDA, hDAm⟩ := mv_run (E0 := E0) (sp := sp) (age := age) hN A hI0 hA
      (fun z hz => hvars z (hAm z hz)) hA1
    simp only [List.nil_append] at iA
    obtain ⟨R, xC, S, hcY, hR, hS, hdefs, hrel⟩ :=
      core_step' hN iA hy (hvars y hym) (hsh y hym) hY
    obtain ⟨D, hD, hDm⟩ := tail_run B (after_core hT hAB hy) hB
    rw [hD, hcY, hDA, hc0, List.nil_append, List.append_assoc, List.cons_append] at hsplit
    obtain ⟨hpre, rfl⟩ := locate (P := MvB) (fun z hz => .inl ((List.mem_append.1 hz).elim
      (hDAm z) (hR z))) (fun z hz => (List.mem_append.1 hz).elim (fun h => .inl (hS z h))
      (hDm z)) hxb hsplit
    obtain ⟨q, hq, hq1, hsim⟩ := hrel ins p hp
    have hne : operandPairs ins y ≠ [] := fun h => by rw [h] at hq; cases hq
    obtain ⟨-, hchain⟩ := hO A y B hAB hy hne
    obtain ⟨hroot, hG⟩ := hchain q hq
    rw [hq1] at hroot hG
    refine ⟨hG, ?_⟩
    rw [hDA, hc0, List.nil_append, hroot] at hsim
    rw [hpre]
    rcases hsim with hsim | ⟨hex, hNa, haV⟩
    · exact .inl hsim
    · refine .inr ⟨hex, fun z hz hd => ?_⟩
      rw [hDA, hc0, List.nil_append] at hdefs
      rcases hdefs z hz _ hd with h | h <;> omega

/-! ## The trace -/

open SpillTraversal in
/-- **`WrittenOperands` from `ElimOperands`**: the move chains of the dead-code-eliminated
function survive every spill round, up to inherited reload temporaries. -/
theorem writtenOperands {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hEl : ElimOperands cfg context f) : WrittenOperands cfg context f := by
  intro t origin ht ho i b hb hi ins hins hcov pre x post hsplit hx p hp
  obtain ⟨types, htypes, hinit, -, -⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -, hsh0⟩ := Outcome.of_ok (buildXTL_spec cfg f types hwt) hinit
  let X1 := (eliminateDeadCode t.initial t.initialLiveness).1
  obtain ⟨hwf1, hno1, -, -, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  have hsh1 : LTLReady.EmitShape X1 := LTLReady.eliminateDeadCode_emitShape _ _ hsh0
  have hpred1 : LivenessSound.PredWF X1 :=
    LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
  have hX1 : ShapeMatching.XShapedFn f X1 :=
    (ShapeMatching.buildXTL_shaped cfg f types hinit).of_rel (ShapeMatching.eliminateDeadCode_rel _ _)
  have hent1 : X1.entry = t.initial.entry := rfl
  rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
  · rw [he] at hb hi
    have hne : operandPairs ins x ≠ [] := fun h => by rw [h] at hp; cases hp
    obtain ⟨hch, hor⟩ := (hEl t origin ht ho i b hb hi ins hins hcov pre x post hsplit hx hne).2 p hp
    exact .inl (by rw [hch]; exact hor)
  · let N := X1.variables.size
    have hrel := ShapeMatching.insertSpills_rel _ _ _ hs
    have hent2 : t.function.entry = X1.entry := hrel.entry
    obtain ⟨fin, -, -, hruns⟩ := insertSpills_runs (original := X1) (step := fun H _ => H)
      (close := fun _ H => H)
      (I := fun E _ vs => ∀ e ∈ E, N ≤ e.temporary ∧ e.temporary < vs.size ∧ e.value < vs.size)
      (S := fun s => Extends X1.variables s.variables)
      (R := fun s s' => Extends s.variables s'.variables) rd hpred1
      (fun _ _ e he => by cases he) (fun _ _ hs => hs) (fun s => Extends.refl _)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ => Extends.refl _)
      (fun s s' E H hR hI e he => by
        obtain ⟨h1, h2, h3⟩ := hI e he
        exact ⟨h1, Nat.lt_of_lt_of_le h2 hR.1, Nat.lt_of_lt_of_le h3 hR.1⟩)
      (fun index block hblock s0 s1 H hS0 hc0 hI0 hrun => by
        have hmem : block ∈ X1.blocks.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
        have hshape : SOutcome SpillShape.spillErrors
            (SpillShape.ShapeAt s0.variables N SpillShape.NoAllow)
            (fun _ s => SpillShape.ShapeAt s0.variables N SpillShape.NoAllow s)
            (block.instructions.forM (spillStep sp (roundAge rd) (touchesOutside block))) :=
          SOutcome.forM _ _ fun y hy =>
            SpillStep.soutcome_spillStep (fun _ h => ⟨h.1, by simp, h.2.2⟩) <|
            SpillShape.spillInstruction_shape hS0.1 sp _ y ((hwf1.2 block hmem).2 y hy)
              (InsShapeIn.mono (hsh1 block hmem y hy) hS0)
        have hwfs : SOutcome [] (SpillAt N) (fun _ s => SpillAt N s)
            (block.instructions.forM (spillStep sp (roundAge rd) (touchesOutside block))) :=
          SOutcome.forM _ _ fun y hy =>
            spillStep_spec sp _ _ _ y ((hwf1.2 block hmem).2 y hy) (hno1 block hmem y hy)
        have h1 := Outcome.of_ok (hshape s0 ⟨Extends.refl _, fun e he => .inl (hI0 e he).1,
          by simp [hc0]⟩) hrun
        have h2 := Outcome.of_ok (hwfs s0 ⟨⟨fun e he => ⟨(hI0 e he).2.2, (hI0 e he).2.1⟩,
          by simp [hc0]⟩, hS0.1⟩) hrun
        refine ⟨hS0.trans h1.1, h1.1, fun e he => ⟨?_, (h2.1.1 e he).2, (h2.1.1 e he).1⟩⟩
        exact (h1.2.1 e he).elim id False.elim)
      (Extends.refl _) hs
    obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc0, hE0, hrun, hins', hinc, -⟩ :=
      hruns i b hb
    rw [hb] at hb'; cases hb'
    obtain ⟨b'', hb'', hsrc, -⟩ := hrel.block i b0 hb0
    rw [hb] at hb''; cases hb''
    have hi1 : i ≠ t.initial.entry := by rw [← hent1, ← hent2]; exact hi
    have hins0 : PTree.get b0.source f.fn_code = some ins := by rw [← hsrc]; exact hins
    have hT := hX1.shape b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0)) ins hins0
    have hEq : ∀ e ∈ s0.equations, N ≤ e.temporary ∧ e.temporary < s0.variables.size := by
      rw [hE0]
      rcases hinc with rfl | ⟨hI, -⟩
      · intro e he; cases he
      · exact fun e he => ⟨(hI e he).1, (hI e he).2.1⟩
    have := block_chains hwf1 hsh1 hb0 hT (useRoot t i)
      (fun r => regKey r ∈ (origin[useRoot t i r]?.getD []))
      (fun pre x post h1 h2 h3 => hEl t origin ht ho i b0 hb0 hi1 ins hins0 hcov pre x post h1 h2 h3)
      hc0 hS0.1 hEq hrun pre x post (hins' ▸ hsplit) hx p hp
    obtain ⟨hG, hch | ⟨-, hun⟩⟩ := this
    · exact .inl (by rw [hch]; exact hG)
    · exact .inr hun

/-- `WrittenOperands` without premises: `ElimOperands` is `ElimOperandsProof.elimOperands`. -/
theorem writtenOperands' (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    WrittenOperands cfg context f :=
  writtenOperands (ElimOperandsProof.elimOperands cfg context f)

end CompCert4Lean.Allocator.Complete.OperandChainsProof
