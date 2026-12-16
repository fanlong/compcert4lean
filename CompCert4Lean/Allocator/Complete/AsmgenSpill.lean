import CompCert4Lean.Allocator.Complete.AsmgenBuildXTL
import CompCert4Lean.Allocator.Complete.SpillTraversal

/-!
# Spill code keeps the variable classes Asmgen expects

`insertSpills_cx`: if every instruction of `original` satisfies `CX`, then so does every
instruction `insertSpills` produces, given that slot-fixed variables have their slot's type
(`FixTy`), machine variables are fixed to their registers, and no spilled variable is fixed
to a register.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.AsmgenSpill

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady CompCert4Lean.Allocator.Complete.AsmgenColours
open CompCert4Lean.Allocator.Complete.AsmgenXC
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix run_bind run_pure run_throw)
open CompCert4Lean.Allocator.Complete.BuiltinFacts (Forall2 ConsX)

/-! ## Variable facts -/

theorem info_mono {V V' : Array Variable} (hV : Prefix V V') {v : Nat} (hv : v < V.size) :
    variableInfo (xv V') v = variableInfo (xv V) v := by
  simp only [info_xv, hV.2 v hv]

/-- Slot-fixed variables have their slot's type. -/
def FixTy (V : Array Variable) : Prop :=
  ∀ (v : Nat) (x : Variable), V[v]? = some x → ∀ sl o ty, x.fixed = some (.S sl o ty) → x.type = ty

theorem FixTy.ext {V V' : Array Variable} (h : FixTy V) (hV : XTLFixed.Ext V V') : FixTy V' := by
  intro v x hx sl o ty hf
  by_cases hv : v < V.size
  · rw [hV.2.1 v hv] at hx; exact h v x hx sl o ty hf
  · rw [hV.2.2 v x (by omega) hx] at hf; cases hf

theorem vclass_reuse {V : Array Variable} (hT : FixTy V) (v : Nat) :
    vclass (xv V) v = reuseClass V v := by
  unfold vclass reuseClass
  rw [info_xv]
  cases h : V[v]? with
  | none => rfl
  | some x =>
      simp only [Option.getD_some]
      cases hf : x.fixed with
      | none => rfl
      | some l =>
          cases l with
          | R m => rfl
          | S sl o ty => simp [locationClass, hT v x h sl o ty hf]

/-- `v` is not fixed to a register. -/
def NotR (V : Array Variable) (v : Nat) : Prop := ∀ m, (variableInfo (xv V) v).fixed ≠ some (.R m)

theorem vclass_notR {V : Array Variable} (hT : FixTy V) {v : Nat} (h : NotR V v) :
    vclass (xv V) v = registerClass (variableInfo (xv V) v).type := by
  rw [vclass_reuse hT]
  unfold reuseClass
  rw [← info_xv]
  generalize hi : variableInfo (xv V) v = x at h
  simp only [NotR, hi] at h
  cases hf : x.fixed with
  | none => simp only [hf]
  | some l =>
      cases l with
      | R m => exact absurd hf (h m)
      | S => simp only [hf]

theorem good_of_notR {V : Array Variable} {v : Nat} (h : NotR V v) : NoFP0.Good (xv V) v := h .FP0

/-- A replacement `t` of `v`, as reloads and saves produce. -/
structure TmpOK (V : Array Variable) (v t : Nat) : Prop where
  ltv : v < V.size
  lt : t < V.size
  good : NoFP0.Good (xv V) t
  cls : vclass (xv V) t = vclass (xv V) v

theorem TmpOK.mono {V V' : Array Variable} {v t : Nat} (h : TmpOK V v t) (hV : Prefix V V') :
    TmpOK V' v t := by
  refine ⟨Nat.lt_of_lt_of_le h.ltv hV.1, Nat.lt_of_lt_of_le h.lt hV.1, ?_, ?_⟩
  · exact good_congr (info_mono hV h.lt).symm h.good
  · rw [vclass_congr (info_mono hV h.lt), vclass_congr (info_mono hV h.ltv)]; exact h.cls

theorem notSlot_mono {V V' : Array Variable} {t : Nat} (h : NotSlot (xv V) t) (ht : t < V.size)
    (hV : Prefix V V') : NotSlot (xv V') t := notSlot_congr (info_mono hV ht).symm h

theorem good_mono {V V' : Array Variable} {t : Nat} (h : NoFP0.Good (xv V) t) (ht : t < V.size)
    (hV : Prefix V V') : NoFP0.Good (xv V') t := good_congr (info_mono hV ht).symm h

theorem notInc_mono {V V' : Array Variable} {t : Nat} (h : NotInc (xv V) t) (ht : t < V.size)
    (hV : Prefix V V') : NotInc (xv V') t := notInc_congr (info_mono hV ht).symm h

theorem vclass_mono {V V' : Array Variable} {t : Nat} (ht : t < V.size) (hV : Prefix V V') :
    vclass (xv V') t = vclass (xv V) t := vclass_congr (info_mono hV ht)

/-- A reload equation's temporary. -/
def EqOK (V : Array Variable) (e : Equation) : Prop :=
  e.temporary < V.size ∧ NoFP0.Good (xv V) e.temporary ∧ NotSlot (xv V) e.temporary

theorem EqOK.mono {V V' : Array Variable} {e : Equation} (h : EqOK V e) (hV : Prefix V V') :
    EqOK V' e :=
  ⟨Nat.lt_of_lt_of_le h.1 hV.1, good_mono h.2.1 h.1 hV, notSlot_mono h.2.2 h.1 hV⟩

/-! ## The spill state -/

variable (cfg : CompCert4Lean.Config.CompilerConfig) (V0 : Array Variable) (spilled : IndexSet)

/-- Every variable added after `V0` has the type of an earlier variable not fixed to a register. -/
def TyOK (V0 V : Array Variable) : Prop :=
  ∀ i y, V[i]? = some y → V0.size ≤ i →
    ∃ j < i, ∃ z, V[j]? = some z ∧ (∀ m, z.fixed ≠ some (.R m)) ∧ y.type = z.type

theorem TyOK.push {V0 V : Array Variable} (h : TyOK V0 V) {v : Nat} {z : Variable} (hz : V[v]? = some z)
    (hn : ∀ m, z.fixed ≠ some (.R m)) : TyOK V0 (V.push { type := z.type }) := by
  have hv : v < V.size := (Array.getElem?_eq_some_iff.mp hz).1
  intro i y hi hle
  rw [Array.getElem?_push] at hi
  split at hi
  · rename_i he
    cases hi
    exact ⟨v, by omega, z, by rw [Array.getElem?_push_lt hv, ← Array.getElem?_eq_getElem]; exact hz, hn, rfl⟩
  · obtain ⟨j, hj, z', hz', hn', ht⟩ := h i y hi hle
    have hjl : j < V.size := (Array.getElem?_eq_some_iff.mp hz').1
    exact ⟨j, hj, z', by rw [Array.getElem?_push_lt hjl, ← Array.getElem?_eq_getElem]; exact hz', hn', ht⟩

/-- The spill-state invariant. -/
structure SI (s : SpillState) : Prop where
  ext : XTLFixed.Ext V0 s.variables
  eqs : ∀ e ∈ s.equations, EqOK s.variables e
  code : ∀ x ∈ s.code.toList, CX cfg s.variables x
  tys : TyOK V0 s.variables

/-- From a state satisfying `SI` whose variables satisfy `P`, `m` ends in an `SI` state that
extends the variables and satisfies `Q`. -/
def HS {α : Type} (P : Array Variable → Prop) (m : SpillM α) (Q : α → Array Variable → Prop) : Prop :=
  ∀ s a s', SI cfg V0 s → P s.variables → m.run s = .ok (a, s') →
    SI cfg V0 s' ∧ XTLFixed.Ext s.variables s'.variables ∧ Q a s'.variables

variable {cfg V0 spilled}

theorem HS.bind {α β : Type} {P : Array Variable → Prop} {m : SpillM α} {k : α → SpillM β}
    {Q : α → Array Variable → Prop} {S : β → Array Variable → Prop}
    (hm : HS cfg V0 P m Q) (hk : ∀ a, HS cfg V0 (Q a) (k a) S) : HS cfg V0 P (m >>= k) S := by
  intro s b s' hs hp h
  obtain ⟨a, s1, h1, h2⟩ := run_bind h
  obtain ⟨hs1, hp1, hq⟩ := hm s a s1 hs hp h1
  obtain ⟨hs2, hp2, hr⟩ := hk a s1 b s' hs1 hq h2
  exact ⟨hs2, hp1.trans hp2, hr⟩

theorem HS.seq {α β : Type} {P : Array Variable → Prop} {m : SpillM α} {k : SpillM β}
    {Q : Array Variable → Prop} {S : β → Array Variable → Prop}
    (hm : HS cfg V0 P m fun _ => Q) (hk : HS cfg V0 Q k S) : HS cfg V0 P (m >>= fun _ => k) S :=
  HS.bind hm fun _ => hk

theorem hs_pure {α : Type} {P : Array Variable → Prop} {Q : α → Array Variable → Prop} {a : α}
    (h : ∀ V, P V → Q a V) : HS cfg V0 P (pure a) Q := by
  intro s b s' hs hp hr
  obtain ⟨rfl, rfl⟩ := run_pure hr
  exact ⟨hs, XTLFixed.Ext.refl _, h _ hp⟩

theorem hs_throw {α : Type} (msg : String) (P : Array Variable → Prop) (Q : α → Array Variable → Prop) :
    HS cfg V0 P (throw msg : SpillM α) Q := fun _ _ _ _ _ hr => (run_throw hr).elim

theorem HS.weaken {α : Type} {P P' : Array Variable → Prop} {m : SpillM α}
    {Q Q' : α → Array Variable → Prop} (h : HS cfg V0 P m Q) (hp : ∀ V, P' V → P V)
    (hq : ∀ a V, Q a V → Q' a V) : HS cfg V0 P' m Q' := fun s a s' hs hp' hr =>
  let r := h s a s' hs (hp _ hp') hr; ⟨r.1, r.2.1, hq _ _ r.2.2⟩

/-- A fact that survives extending the variables. -/
def Mono (F : Array Variable → Prop) : Prop := ∀ V V', XTLFixed.Ext V V' → F V → F V'

theorem HS.frame {α : Type} {P : Array Variable → Prop} {m : SpillM α} {Q : α → Array Variable → Prop}
    {F : Array Variable → Prop} (hF : Mono F) (h : HS cfg V0 P m Q) :
    HS cfg V0 (fun V => P V ∧ F V) m (fun a V => Q a V ∧ F V) := fun s a s' hs hp hr =>
  let r := h s a s' hs hp.1 hr; ⟨r.1, r.2.1, r.2.2, hF _ _ r.2.1 hp.2⟩

theorem hs_modify (f : SpillState → SpillState) (hf : ∀ s, SI cfg V0 s → SI cfg V0 (f s))
    (hv : ∀ s, (f s).variables = s.variables) (P : Array Variable → Prop) :
    HS cfg V0 P (modify f : SpillM Unit) fun _ => P := by
  intro s a s' hs hp h
  simp only [StateT.run_modify] at h
  cases h
  exact ⟨hf s hs, by rw [hv]; exact XTLFixed.Ext.refl _, by rw [hv]; exact hp⟩

theorem hs_trim (n m : Nat) (P : Array Variable → Prop) :
    HS cfg V0 P (modify fun state => { state with equations := trimEquations n m state.equations } :
      SpillM Unit) fun _ => P := by
  refine hs_modify _ ?_ (fun _ => ?_) P
  rotate_left; · rfl
  intro s hs
  refine ⟨hs.ext, fun e he => ?_, hs.code, hs.tys⟩
  obtain ⟨e0, h0, -, h2⟩ := NoFP0.trim_sub n m _ e he
  have := hs.eqs e0 h0
  unfold EqOK at this ⊢; rw [h2]; exact this

theorem hs_clear (P : Array Variable → Prop) :
    HS cfg V0 P (modify fun state => { state with equations := [] } : SpillM Unit) fun _ => P := by
  refine hs_modify _ ?_ (fun _ => ?_) P
  rotate_left; · rfl
  intro s hs
  exact ⟨hs.ext, fun e he => (by cases he), hs.code, hs.tys⟩

theorem hs_kill (v : Nat) (P : Array Variable → Prop) : HS cfg V0 P (killValue v) fun _ => P := by
  unfold killValue
  refine hs_modify _ ?_ (fun _ => ?_) P
  rotate_left; · rfl
  intro s hs
  exact ⟨hs.ext, fun e he => hs.eqs e (List.mem_filter.mp he).1, hs.code, hs.tys⟩

theorem hs_forM_kill (P : Array Variable → Prop) :
    ∀ l : List Nat, HS cfg V0 P (l.forM killValue) fun _ => P
  | [] => by unfold List.forM; exact hs_pure fun _ h => h
  | x :: l => by
      unfold List.forM
      exact HS.seq (hs_kill x P) (hs_forM_kill P l)

theorem hs_bump (P : Array Variable → Prop) :
    HS cfg V0 P (modify fun state => { state with reloadsReused := state.reloadsReused + 1 } :
      SpillM Unit) fun _ => P := by
  refine hs_modify _ ?_ (fun _ => ?_) P
  rotate_left; · rfl
  intro s hs
  exact ⟨hs.ext, hs.eqs, hs.code, hs.tys⟩

theorem hs_remember (v t : Nat) (P : Array Variable → Prop) :
    HS cfg V0 (fun V => P V ∧ EqOK V { value := v, temporary := t }) (rememberValue v t) fun _ => P := by
  intro s a s' hs hp h
  simp only [rememberValue, StateT.run_modify] at h
  cases h
  refine ⟨⟨hs.ext, fun e he => ?_, hs.code, hs.tys⟩, XTLFixed.Ext.refl _, hp.1⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact hp.2
  · exact hs.eqs e he

theorem hs_emit (x : XInstruction) (P : Array Variable → Prop) :
    HS cfg V0 (fun V => P V ∧ CX cfg V x) (emitSpill x) fun _ => P := by
  intro s a s' hs hp h
  simp only [emitSpill, StateT.run_modify] at h
  cases h
  refine ⟨⟨hs.ext, hs.eqs, fun y hy => ?_, hs.tys⟩, XTLFixed.Ext.refl _, hp.1⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact hs.code y hy
  · exact hp.2

theorem hs_forM_emit (P : Array Variable → Prop) :
    ∀ l : List XInstruction, HS cfg V0 (fun V => P V ∧ ∀ y ∈ l, CX cfg V y) (l.forM emitSpill) fun _ => P
  | [] => by unfold List.forM; exact hs_pure fun _ h => h.1
  | x :: l => by
      unfold List.forM
      refine HS.weaken (HS.seq (hs_emit x _) (hs_forM_emit P l)) (P := fun V =>
        (P V ∧ ∀ y ∈ l, CX cfg V y) ∧ CX cfg V x) ?_ fun _ _ h => h
      · intro V h
        exact ⟨⟨h.1, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩, h.2 x List.mem_cons_self⟩

/-! ## The spilled-variable facts -/

theorem notR_ext {V V' : Array Variable} {v : Nat} (h : NotR V v) (hV : XTLFixed.Ext V V') :
    NotR V' v := by
  by_cases hv : v < V.size
  · intro m; rw [info_mono (Prefix.of_ext hV) hv]; exact h m
  · intro m hm
    rw [info_xv] at hm
    cases hx : V'[v]? with
    | none => rw [hx] at hm; cases hm
    | some x =>
        rw [hx] at hm
        simp only [Option.getD_some] at hm
        rw [hV.2.2 v x (by omega) hx] at hm
        cases hm

/-- Slot-fixed variables have their slot's type, and spilled variables are not fixed to
registers. -/
def SpOK (spilled : IndexSet) (V : Array Variable) : Prop :=
  FixTy V ∧ ∀ v, spilled.contains v = true → NotR V v

theorem spOK_mono : Mono (SpOK spilled) := fun _ _ hV h =>
  ⟨h.1.ext hV, fun v hv => notR_ext (h.2 v hv) hV⟩

theorem spOK_of (hT0 : FixTy V0) (hsp : ∀ v, spilled.contains v = true → NotR V0 v)
    {s : SpillState} (hs : SI cfg V0 s) : SpOK spilled s.variables :=
  spOK_mono _ _ hs.ext ⟨hT0, hsp⟩

/-- The temporary of a spilled `v`: its fresh variable of `v`'s type. -/
theorem hs_spillTemporary (v : Nat) :
    HS cfg V0 (fun V => v < V.size ∧ NotR V v) (spillTemporary v)
      fun t V => Un V t (variableInfo (xv V) v).type ∧ v < V.size := by
  intro s t s' hs ⟨hv, hnr⟩ h
  simp only [spillTemporary, StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · rename_i info hinfo
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] at h
    cases h
    have hE : XTLFixed.Ext s.variables (s.variables.push { type := info.type }) :=
      XTLFixed.Ext.push _ _ rfl
    have hP := Prefix.of_ext hE
    refine ⟨⟨hs.ext.trans hE, fun e he => (hs.eqs e he).mono hP, fun y hy => (hs.code y hy).mono hP,
      hs.tys.push hinfo (fun m e => hnr m (by rw [info_xv, hinfo]; exact e))⟩,
      hE, ?_, by simp; omega⟩
    simp only
    rw [info_mono hP hv, info_xv, hinfo]
    simp [Un]
  · cases h

/-! ## Reloads and saves -/

/-- What a reload or save of `v` returns. -/
def RV (spilled : IndexSet) (V : Array Variable) (v t : Nat) : Prop :=
  TmpOK V v t ∧ (spilled.contains v = true → NotSlot (xv V) t) ∧ (spilled.contains v = false → t = v)

theorem RV.mono {V V' : Array Variable} {v t : Nat} (h : RV spilled V v t) (hV : XTLFixed.Ext V V') :
    RV spilled V' v t :=
  ⟨h.1.mono (Prefix.of_ext hV), fun hc => notSlot_mono (h.2.1 hc) h.1.lt (Prefix.of_ext hV), h.2.2⟩

theorem RV.self {V : Array Variable} {v : Nat} (hv : v < V.size) (hg : NoFP0.Good (xv V) v)
    (hc : spilled.contains v = false) : RV spilled V v v :=
  ⟨⟨hv, hv, hg, rfl⟩, fun h => (by rw [hc] at h; cases h), fun _ => rfl⟩

theorem RV.notSlot {V : Array Variable} {v t : Nat} (h : RV spilled V v t) (hv : NotSlot (xv V) v) :
    NotSlot (xv V) t := by
  cases hc : spilled.contains v
  · rw [h.2.2 hc]; exact hv
  · exact h.2.1 hc

theorem RV.notInc {V : Array Variable} {v t : Nat} (h : RV spilled V v t) (hv : NotInc (xv V) v) :
    NotInc (xv V) t := by
  cases hc : spilled.contains v
  · rw [h.2.2 hc]; exact hv
  · exact fun o ty e => h.2.1 hc _ o ty e

/-- A machine variable is never spilled. -/
theorem RV.machine {V : Array Variable} {v t : Nat} (h : RV spilled V v t) (hsp : SpOK spilled V)
    {m : mreg} (hm : (variableInfo (xv V) v).fixed = some (.R m)) : t = v := by
  cases hc : spilled.contains v
  · exact h.2.2 hc
  · exact absurd hm (hsp.2 v hc m)

theorem Un.ext {V V' : Array Variable} {v : Nat} {t : typ} (h : Un V v t) (hV : XTLFixed.Ext V V') :
    Un V' v t := h.mono (Prefix.of_ext hV)

section
variable (hT0 : FixTy V0) (hsp : ∀ v, spilled.contains v = true → NotR V0 v)
include hT0 hsp

theorem hs_reload (v : Nat) :
    HS cfg V0 (fun V => v < V.size ∧ NoFP0.Good (xv V) v) (reloadValue spilled v)
      fun t V => RV spilled V v t := by
  intro s t s' hs ⟨hv, hg⟩ h
  unfold reloadValue at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨hs, XTLFixed.Ext.refl _, RV.self hv hg (by simpa using hc)⟩
  rename_i hc
  have hc' : spilled.contains v = true := by simpa using hc
  obtain ⟨st, s1, h1, h⟩ := run_bind h
  simp only [StateT.run_get] at h1
  cases h1
  have hsp' := spOK_of hT0 hsp hs
  split at h
  · rename_i e he
    obtain ⟨u, s2, h2, h⟩ := run_bind h
    simp only [StateT.run_modify] at h2
    cases h2
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hmem := List.mem_of_find?_eq_some he
    have hchk := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have heq := hs.eqs e hmem
    refine ⟨⟨hs.ext, hs.eqs, hs.code, hs.tys⟩, XTLFixed.Ext.refl _, ⟨⟨hv, heq.1, heq.2.1, ?_⟩,
      fun _ => heq.2.2, fun h => by rw [hc'] at h; cases h⟩⟩
    simp only
    rw [vclass_reuse hsp'.1, vclass_reuse hsp'.1]; exact hchk.2
  · obtain ⟨t, s2, h2, h⟩ := run_bind h
    obtain ⟨u3, s3, h3, h⟩ := run_bind h
    obtain ⟨u4, s', h4, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨hs2, hE2, hu, hv2⟩ := hs_spillTemporary v s t s2 hs ⟨hv, hsp'.2 v hc'⟩ h2
    have hsp2 := spOK_of hT0 hsp hs2
    have hg2 := good_mono hg hv (Prefix.of_ext hE2)
    have hcx : CX cfg s2.variables (.reload v t) := by
      refine ⟨fun w hw => ?_, hg2, Un.good hu, ?_, Un.notInc hu⟩
      · simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hv2
        · exact Un.lt hu
      · rw [Un.vclass hu, vclass_notR hsp2.1 (hsp2.2 v hc')]
    obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True) s2 u3 s3 hs2 ⟨trivial, hcx⟩ h3
    have hu3 := Un.ext hu hE3
    obtain ⟨hs', hE4, -⟩ := hs_remember (cfg := cfg) (V0 := V0) v t (fun _ => True) s3 u4 s' hs3
      ⟨trivial, Un.lt hu3, Un.good hu3, Un.notSlot hu3⟩ h4
    have hu4 := Un.ext hu3 hE4
    have hE := hE2.trans (hE3.trans hE4)
    refine ⟨hs', hE, ⟨⟨Nat.lt_of_lt_of_le hv hE.1, Un.lt hu4, Un.good hu4, ?_⟩, fun _ => Un.notSlot hu4,
      fun h => by rw [hc'] at h; cases h⟩⟩
    rw [Un.vclass hu4, vclass_notR (spOK_of hT0 hsp hs').1 ((spOK_of hT0 hsp hs').2 v hc'),
      info_mono (Prefix.of_ext (hE3.trans hE4)) hv2]

theorem hs_save (v : Nat) :
    HS cfg V0 (fun V => v < V.size ∧ NoFP0.Good (xv V) v ∧ NotInc (xv V) v) (saveValue spilled v)
      fun r V => RV spilled V v r.1 ∧ ∀ y ∈ r.2, CX cfg V y := by
  intro s r s' hs ⟨hv, hg, hni⟩ h
  unfold saveValue at h
  obtain ⟨u, s1, h1, h⟩ := run_bind h
  obtain ⟨hs1, hE1, -⟩ := hs_kill (cfg := cfg) (V0 := V0) v (fun _ => True) s u s1 hs trivial h1
  have hv1 := Nat.lt_of_lt_of_le hv hE1.1
  have hg1 := good_mono hg hv (Prefix.of_ext hE1)
  have hni1 := notInc_mono hni hv (Prefix.of_ext hE1)
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨hs1, hE1, RV.self hv1 hg1 (by simpa using hc), fun y hy => by cases hy⟩
  rename_i hc
  have hc' : spilled.contains v = true := by simpa using hc
  obtain ⟨t, s2, h2, h⟩ := run_bind h
  obtain ⟨u3, s3, h3, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_pure h
  obtain ⟨hs2, hE2, hu, hv2⟩ := hs_spillTemporary v s1 t s2 hs1 ⟨hv1, (spOK_of hT0 hsp hs1).2 v hc'⟩ h2
  obtain ⟨hs3, hE3, -⟩ := hs_remember (cfg := cfg) (V0 := V0) v t (fun _ => True) s2 u3 s' hs2
    ⟨trivial, Un.lt hu, Un.good hu, Un.notSlot hu⟩ h3
  have hu3 := Un.ext hu hE3
  have hE := hE1.trans (hE2.trans hE3)
  have hsp3 := spOK_of hT0 hsp hs3
  have hcls : vclass (xv s'.variables) t = vclass (xv s'.variables) v := by
    rw [Un.vclass hu3, vclass_notR hsp3.1 (hsp3.2 v hc'), info_mono (Prefix.of_ext hE3) hv2]
  refine ⟨hs3, hE, ⟨⟨Nat.lt_of_lt_of_le hv hE.1, Un.lt hu3, Un.good hu3, hcls⟩, fun _ => Un.notSlot hu3,
    fun h => by rw [hc'] at h; cases h⟩, fun y hy => ?_⟩
  simp only [List.mem_singleton] at hy
  subst hy
  have hP := Prefix.of_ext (hE2.trans hE3)
  refine ⟨fun w hw => ?_, Un.good hu3, good_mono hg1 hv1 hP, hcls, notInc_mono hni1 hv1 hP⟩
  simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Un.lt hu3
  · exact Nat.lt_of_lt_of_le hv hE.1

/-- Facts on a list of variables that survive extension. -/
def VarsOK (l : List Nat) (V : Array Variable) : Prop := ∀ v ∈ l, v < V.size ∧ NoFP0.Good (xv V) v

omit hT0 hsp in
theorem varsOK_mono (l : List Nat) : Mono (VarsOK l) := fun _ _ hV h v hv =>
  ⟨Nat.lt_of_lt_of_le (h v hv).1 hV.1, good_mono (h v hv).2 (h v hv).1 (Prefix.of_ext hV)⟩

omit hT0 hsp in
theorem rvs_mono {l ts : List Nat} : Mono (fun V => Forall2 (RV spilled V) l ts) := by
  intro V V' hV h
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hx.mono hV) ih

omit hT0 hsp in
theorem rv_mono {v t : Nat} : Mono (fun V => RV spilled V v t) := fun _ _ hV h => h.mono hV

theorem hs_reloads : ∀ l : List Nat,
    HS cfg V0 (VarsOK l) (l.mapM (reloadValue spilled)) fun ts V => Forall2 (RV spilled V) l ts
  | [] => by
      simp only [List.mapM_nil]
      exact hs_pure fun _ _ => .nil
  | v :: l => by
      rw [List.mapM_cons]
      refine HS.bind (HS.weaken (HS.frame (varsOK_mono l) (hs_reload hT0 hsp v)) (fun V h =>
        ⟨h v List.mem_cons_self, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩) fun _ _ h => h) fun t => ?_
      refine HS.bind (HS.weaken (HS.frame rv_mono (hs_reloads l)) (fun V h => ⟨h.2, h.1⟩)
        fun _ _ h => h) fun ts => hs_pure fun V h => .cons h.2 h.1

/-- Every variable of `l'` replaces one of `l`. -/
def Rel (sp : IndexSet) (l l' : List Nat) (V : Array Variable) : Prop := ∀ t ∈ l', ∃ v ∈ l, RV sp V v t

omit hT0 hsp in
theorem rel_mono {l l' : List Nat} : Mono (Rel spilled l l') := fun _ _ hV h t ht =>
  let ⟨v, hv, hr⟩ := h t ht; ⟨v, hv, hr.mono hV⟩

omit hT0 hsp in
theorem rel_append {l1 l2 m1 m2 : List Nat} {V : Array Variable} (h1 : Rel spilled l1 m1 V)
    (h2 : Rel spilled l2 m2 V) : Rel spilled (l1 ++ l2) (m1 ++ m2) V := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, hr⟩ := h1 t ht; exact ⟨v, List.mem_append_left _ hv, hr⟩
  · obtain ⟨v, hv, hr⟩ := h2 t ht; exact ⟨v, List.mem_append_right _ hv, hr⟩

omit hT0 hsp in
theorem varsOK_append {l1 l2 : List Nat} {V : Array Variable} (h : VarsOK (l1 ++ l2) V) :
    VarsOK l1 V ∧ VarsOK l2 V :=
  ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩

theorem hs_reloadBuiltin : ∀ a : builtin_arg Nat,
    HS cfg V0 (VarsOK (params_of_builtin_arg a)) (reloadBuiltin spilled a)
      fun a' V => Rel spilled (params_of_builtin_arg a) (params_of_builtin_arg a') V
  | .BA v => by
      simp only [reloadBuiltin]
      refine HS.bind (HS.weaken (hs_reload hT0 hsp v) (fun V h => h v (by simp [params_of_builtin_arg]))
        fun _ _ h => h) fun t => hs_pure fun V h => ?_
      intro w hw
      simp only [params_of_builtin_arg, List.mem_singleton] at hw
      subst hw
      exact ⟨v, by simp [params_of_builtin_arg], h⟩
  | .BA_splitlong x y | .BA_addptr x y => by
      simp only [reloadBuiltin, params_of_builtin_arg]
      refine HS.bind (HS.weaken (HS.frame (varsOK_mono _) (hs_reloadBuiltin x))
        (fun V h => varsOK_append h) fun _ _ h => h) fun a => ?_
      refine HS.bind (HS.weaken (HS.frame rel_mono (hs_reloadBuiltin y))
        (fun V h => ⟨h.2, h.1⟩) fun _ _ h => h) fun b => hs_pure fun V h => ?_
      simp only [params_of_builtin_arg]
      exact rel_append h.2 h.1
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack .. | .BA_addrstack _
  | .BA_loadglobal .. | .BA_addrglobal .. => by
      simp only [reloadBuiltin]
      exact hs_pure fun _ _ t ht => by simp [params_of_builtin_arg] at ht

theorem hs_reloadArgs : ∀ as : List (builtin_arg Nat),
    HS cfg V0 (VarsOK (params_of_builtin_args as)) (as.mapM (reloadBuiltin spilled))
      fun as' V => Rel spilled (params_of_builtin_args as) (params_of_builtin_args as') V
  | [] => by
      simp only [List.mapM_nil]
      exact hs_pure fun _ _ t ht => by simp [params_of_builtin_args] at ht
  | a :: as => by
      rw [List.mapM_cons]
      refine HS.bind (HS.weaken (HS.frame (varsOK_mono _) (hs_reloadBuiltin hT0 hsp a))
        (fun V h => by rw [NoFP0.params_args_cons] at h; exact varsOK_append h) fun _ _ h => h) fun a' => ?_
      refine HS.bind (HS.weaken (HS.frame rel_mono (hs_reloadArgs as))
        (fun V h => ⟨h.2, h.1⟩) fun _ _ h => h) fun as' => hs_pure fun V h => ?_
      rw [NoFP0.params_args_cons, NoFP0.params_args_cons]
      exact rel_append h.2 h.1

/-- The results' variables, writable. -/
def ResOK (l : List Nat) (V : Array Variable) : Prop :=
  ∀ v ∈ l, v < V.size ∧ NoFP0.Good (xv V) v ∧ NotInc (xv V) v

omit hT0 hsp in
theorem resOK_mono (l : List Nat) : Mono (ResOK l) := fun _ _ hV h v hv =>
  ⟨Nat.lt_of_lt_of_le (h v hv).1 hV.1, good_mono (h v hv).2.1 (h v hv).1 (Prefix.of_ext hV),
    notInc_mono (h v hv).2.2 (h v hv).1 (Prefix.of_ext hV)⟩

omit hT0 hsp in
theorem cxs_mono (l : List XInstruction) : Mono (fun V => ∀ y ∈ l, CX cfg V y) := fun _ _ hV h y hy =>
  (h y hy).mono (Prefix.of_ext hV)

theorem hs_saveBuiltin : ∀ r : builtin_res Nat,
    HS cfg V0 (ResOK (params_of_builtin_res r)) (saveBuiltin spilled r)
      fun p V => Rel spilled (params_of_builtin_res r) (params_of_builtin_res p.1) V ∧
        ∀ y ∈ p.2, CX cfg V y
  | .BR v => by
      simp only [saveBuiltin]
      refine HS.bind (HS.weaken (hs_save hT0 hsp v) (fun V h => h v (by simp [params_of_builtin_res]))
        fun _ _ h => h) fun p => hs_pure fun V h => ⟨?_, h.2⟩
      intro w hw
      simp only [params_of_builtin_res, List.mem_singleton] at hw
      subst hw
      exact ⟨v, by simp [params_of_builtin_res], h.1⟩
  | .BR_none => by
      simp only [saveBuiltin]
      exact hs_pure fun _ _ => ⟨fun t ht => by simp [params_of_builtin_res] at ht, fun y hy => by cases hy⟩
  | .BR_splitlong x y => by
      simp only [saveBuiltin, params_of_builtin_res]
      refine HS.bind (HS.weaken (HS.frame (resOK_mono _) (hs_saveBuiltin x))
        (fun V h => ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩)
        fun _ _ h => h) fun a => ?_
      refine HS.bind (HS.weaken (HS.frame (F := fun V => Rel spilled (params_of_builtin_res x)
          (params_of_builtin_res a.1) V ∧ ∀ y ∈ a.2, CX cfg V y)
          (fun _ _ hV h => ⟨rel_mono _ _ hV h.1, cxs_mono _ _ _ hV h.2⟩) (hs_saveBuiltin y))
        (fun V h => ⟨h.2, h.1⟩) fun _ _ h => h) fun b => hs_pure fun V h => ?_
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [params_of_builtin_res]
        exact rel_append h.2.1 h.1.1
      · rcases List.mem_append.mp hz with hz | hz
        · exact h.2.2 z hz
        · exact h.1.2 z hz
end

/-! ## Rebuilt instructions -/

/-- Machine variables are fixed to their registers. -/
def MachV (V : Array Variable) : Prop := ∀ m, (variableInfo (xv V) (machineIndex m)).fixed = some (.R m)

theorem lt_of_fixed {V : Array Variable} {v : Nat} {l : loc} (h : (variableInfo (xv V) v).fixed = some l) :
    v < V.size := by
  rcases Nat.lt_or_ge v V.size with hv | hv
  · exact hv
  · rw [info_xv, Array.getElem?_eq_none hv] at h
    cases h

theorem machV_mono : Mono MachV := fun _ _ hV h m => by
  rw [info_mono (Prefix.of_ext hV) (lt_of_fixed (h m))]; exact h m

theorem cx_mono (x : XInstruction) : Mono (fun V => CX cfg V x) := fun _ _ hV h => h.mono (Prefix.of_ext hV)

theorem map_vclass_mono {V V' : Array Variable} {l : List Nat} (hl : ∀ v ∈ l, v < V.size)
    (hV : Prefix V V') : l.map (vclass (xv V')) = l.map (vclass (xv V)) :=
  List.map_congr_left fun v hv => vclass_mono (hl v hv) hV

theorem rvs_map {V : Array Variable} {l ts : List Nat} (h : Forall2 (RV spilled V) l ts) :
    ts.map (vclass (xv V)) = l.map (vclass (xv V)) := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp only [List.map_cons, hx.1.cls, ih]

theorem rvs_ok {V : Array Variable} {l ts : List Nat} (h : Forall2 (RV spilled V) l ts) :
    ∀ t ∈ ts, t < V.size ∧ NoFP0.Good (xv V) t := by
  induction h with
  | nil => intro t ht; cases ht
  | cons hx _ ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hx.1.lt, hx.1.good⟩
      · exact ih t ht

theorem rvs_consX {V : Array Variable} {l ts : List Nat} {cs : List (Option mreg)}
    (h : Forall2 (RV spilled V) l ts) (hsp : SpOK spilled V) (hm : MachV V) (hc : ConsX l cs) :
    ConsX ts cs := by
  intro i t m ht hci
  obtain ⟨v, hv, hr⟩ := h.get i t ht
  have e := hc i v m hv hci
  subst e
  rw [hr.machine hsp (hm m)]

theorem op_cx {V : Array Variable} {o : operation} {args args' : List Nat} {r r' : Nat}
    (hx : CX cfg V (.op o args r)) (hl : args'.map (vclass (xv V)) = args.map (vclass (xv V)))
    (hg : ∀ t ∈ r' :: args', t < V.size ∧ NoFP0.Good (xv V) t) (hcls : vclass (xv V) r' = vclass (xv V) r)
    (hcons : ConsX args' (operationConstraints o).1)
    (hres : ∀ m, (operationConstraints o).2 = some m → r' = machineIndex m)
    (hlen : args'.length = args.length) (hns : NotSlot (xv V) r') : CX cfg V (.op o args' r') := by
  obtain ⟨-, hg0, hs, hm, hcl, hcd, -, -, hne, -⟩ := hx
  refine ⟨fun v hv => (hg v hv).1, fun v hv => (hg v hv).2, hs, hm, hl.trans hcl, hcls.trans hcd,
    hcons, hres, fun h e => hne h (by rw [e] at hlen; exact List.length_eq_zero_iff.mp hlen.symm), hns⟩

section
variable (hT0 : FixTy V0) (hsp : ∀ v, spilled.contains v = true → NotR V0 v)
include hT0 hsp

theorem hs_target (tgt : Sum Nat ident) :
    HS cfg V0 (fun V => (∀ v ∈ targetUses tgt, v < V.size) ∧ ∀ v, tgt = .inl v → NoFP0.Good (xv V) v)
      (match tgt with
        | .inl value => Sum.inl <$> reloadValue spilled value
        | .inr symbol => pure (Sum.inr symbol))
      fun tgt' V => (∀ v, tgt' = .inl v → ∃ w, tgt = .inl w ∧ RV spilled V w v) ∧
        ∀ v, tgt' = .inr v → tgt = .inr v := by
  cases tgt with
  | inl w =>
      simp only [map_eq_pure_bind]
      refine HS.bind (HS.weaken (hs_reload hT0 hsp w)
        (fun V h => ⟨h.1 w (by simp [targetUses]), h.2 w rfl⟩) fun _ _ h => h) fun t => ?_
      refine hs_pure fun V h => ⟨fun v e => ?_, fun v e => by cases e⟩
      cases e; exact ⟨w, rfl, h⟩
  | inr sym =>
      exact hs_pure fun V _ => by simp

omit hT0 hsp in
theorem target_cx {V : Array Variable} {tgt tgt' : Sum Nat ident}
    (hl : ∀ v, tgt' = .inl v → ∃ w, tgt = .inl w ∧ RV spilled V w v)
    (hx : ∀ v, tgt = .inl v → NoFP0.Good (xv V) v ∧ vclass (xv V) v = 0) :
    (∀ v ∈ targetUses tgt', v < V.size) ∧ ∀ v, tgt' = .inl v → NoFP0.Good (xv V) v ∧ vclass (xv V) v = 0 := by
  refine ⟨fun v hv => ?_, fun v e => ?_⟩
  · cases tgt' with
    | inl t =>
        simp only [targetUses, List.mem_singleton] at hv; subst hv
        obtain ⟨w, -, hr⟩ := hl _ rfl; exact hr.1.lt
    | inr _ => simp [targetUses] at hv
  · obtain ⟨w, rfl, hr⟩ := hl v e
    exact ⟨hr.1.good, hr.1.cls.trans (hx w rfl).2⟩

omit hT0 hsp in
theorem consX_tail {a : Nat} {l : List Nat} {cs : List (Option mreg)} (h : ConsX (a :: l) cs) :
    ConsX l cs.tail := by
  intro i v m hv hc
  cases cs with
  | nil => simp at hc
  | cons c cs => exact h (i + 1) v m (by simpa using hv) (by simpa using hc)

omit hT0 hsp in
theorem consX_of_tail {b : Nat} {l : List Nat} {cs : List (Option mreg)} (h : ConsX l cs.tail)
    (h0 : ∀ m, cs[0]? ≠ some (some m)) : ConsX (b :: l) cs := by
  intro i v m hv hc
  cases i with
  | zero => exact absurd hc (h0 m)
  | succ i =>
      cases cs with
      | nil => simp at hc
      | cons c cs => exact h i v m (by simpa using hv) (by simpa using hc)

omit hT0 hsp in
theorem two_cls {V : Array Variable} {o : operation} {first r : Nat} {rest : List Nat}
    (hx : CX cfg V (.op o (first :: rest) r)) (htw : twoAddress o = true) :
    vclass (xv V) first = vclass (xv V) r := by
  obtain ⟨-, -, hs, -, hcl, hcd, -⟩ := hx
  cases e : (type_of_operation o).1 with
  | nil => rw [e] at hcl; simp at hcl
  | cons ty0 tys =>
      rw [e] at hcl
      simp only [List.map_cons, List.cons.injEq] at hcl
      rw [hcl.1, hcd, two_class htw hs e]

omit hT0 hsp in
theorem two_cx {V : Array Variable} {o : operation} {first r a r' : Nat} {rest ts : List Nat}
    (hx : CX cfg V (.op o (first :: rest) r)) (htw : twoAddress o = true)
    (hr : Forall2 (RV spilled V) rest ts) (hsp : SpOK spilled V) (hm : MachV V)
    (ha : a < V.size ∧ NoFP0.Good (xv V) a) (hac : vclass (xv V) a = vclass (xv V) r)
    (hr' : r' < V.size ∧ NoFP0.Good (xv V) r') (hrc : vclass (xv V) r' = vclass (xv V) r)
    (hns : NotSlot (xv V) r') : CX cfg V (.op o (a :: ts) r') := by
  refine op_cx hx (by simp only [List.map_cons, rvs_map hr, hac, two_cls hx htw]) (fun t ht => ?_) hrc
    (consX_of_tail (rvs_consX hr hsp hm (consX_tail hx.2.2.2.2.2.2.1)) (two_pin0 htw))
    (fun m e => by rw [two_noRes htw] at e; cases e) (by simp [forall2_length hr]) hns
  simp only [List.mem_cons] at ht
  rcases ht with rfl | rfl | ht
  · exact hr'
  · exact ha
  · exact rvs_ok hr t ht

omit hT0 hsp in
theorem mv_cx {V : Array Variable} {a b : Nat} (ha : a < V.size) (hb : b < V.size) (h : MV (xv V) a b) :
    CX cfg V (.move a b) ∧ CX cfg V (.reload a b) ∧ CX cfg V (.spill a b) := by
  have hv : ∀ w ∈ [a, b], w < V.size := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ha
    · exact hb
  exact ⟨⟨hv, h⟩, ⟨hv, h⟩, ⟨hv, h⟩⟩

omit hT0 hsp in
theorem rel_res {V : Array Variable} {l l' : List Nat} (h : Rel spilled l l' V)
    (hn : ∀ v ∈ l, NotInc (xv V) v) :
    ∀ t ∈ l', t < V.size ∧ NoFP0.Good (xv V) t ∧ NotInc (xv V) t := fun t ht =>
  let ⟨v, hv, hr⟩ := h t ht; ⟨hr.1.lt, hr.1.good, hr.notInc (hn v hv)⟩

omit hT0 hsp in
theorem rel_args {V : Array Variable} {l l' : List Nat} (h : Rel spilled l l' V)
    (hn : ∀ v ∈ l, NotSlot (xv V) v) :
    ∀ t ∈ l', t < V.size ∧ NoFP0.Good (xv V) t ∧ NotSlot (xv V) t := fun t ht =>
  let ⟨v, hv, hr⟩ := h t ht; ⟨hr.1.lt, hr.1.good, hr.notSlot (hn v hv)⟩

theorem hs_spillInstruction (maxAge : Nat) (x : XInstruction) :
    HS cfg V0 (fun V => CX cfg V x ∧ MachV V) (spillInstruction spilled maxAge x) fun _ _ => True := by
  intro s u s' hs ⟨hx, hm⟩ h
  unfold spillInstruction at h
  obtain ⟨u1, s1, h1, h'⟩ := run_bind h
  clear h; have h := h'; clear h'
  obtain ⟨hs1, hE1, -⟩ := hs_trim (cfg := cfg) (V0 := V0) 3 maxAge (fun _ => True) s u1 s1 hs trivial h1
  have hx1 := cx_mono (cfg := cfg) x _ _ hE1 hx
  have hm1 := machV_mono _ _ hE1 hm
  clear hx hm h1 hs
  cases x with
  | move a d =>
      obtain ⟨hb, hga, hgd, hcl, hni⟩ := hx1
      have ha : a < s1.variables.size := hb a (by simp [instrVars])
      have hd : d < s1.variables.size := hb d (by simp [instrVars])
      simp only at h
      split at h
      · obtain ⟨u2, s2, h2, h⟩ := run_bind h
        obtain ⟨hs2, hE2, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s1 u2 s2 hs1 trivial h2
        obtain ⟨u3, s3, h3, h⟩ := run_bind h
        obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.move a d) (fun _ => True) s2 u3 s3 hs2
          ⟨trivial, fun w hw => Nat.lt_of_lt_of_le (hb w hw) hE2.1, good_mono hga ha (Prefix.of_ext hE2),
            good_mono hgd hd (Prefix.of_ext hE2),
            by rw [vclass_mono ha (Prefix.of_ext hE2), vclass_mono hd (Prefix.of_ext hE2)]; exact hcl,
            notInc_mono hni hd (Prefix.of_ext hE2)⟩ h3
        obtain ⟨hs4, hE4, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s3 u s' hs3 trivial h
        exact ⟨hs4, hE1.trans (hE2.trans (hE3.trans hE4)), trivial⟩
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨t, s2, h2, h⟩ := run_bind h
        obtain ⟨hs2, hE2, hr⟩ := hs_reload hT0 hsp a s1 t s2 hs1 ⟨ha, hga⟩ h2
        have hP2 := Prefix.of_ext hE2
        obtain ⟨u3, s3, h3, h⟩ := run_bind h
        obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.spill t d) (fun _ => True) s2 u3 s3 hs2
          ⟨trivial, fun w hw => by
            simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact hr.1.lt
            · exact Nat.lt_of_lt_of_le hd hE2.1,
          hr.1.good, good_mono hgd hd hP2,
          by rw [hr.1.cls, vclass_mono ha hP2, vclass_mono hd hP2]; exact hcl,
          notInc_mono hni hd hP2⟩ h3
        have hr3 := hr.mono hE3
        obtain ⟨u4, s4, h4, h⟩ := run_bind h
        obtain ⟨hs4, hE4, -⟩ := hs_kill (cfg := cfg) (V0 := V0) d (fun _ => True) s3 u4 s4 hs3 trivial h4
        have hr4 := hr3.mono hE4
        obtain ⟨hs5, hE5, -⟩ := hs_remember (cfg := cfg) (V0 := V0) d t (fun _ => True) s4 u s' hs4
          ⟨trivial, hr4.1.lt, hr4.1.good, hr4.2.1 hc.1⟩ h
        exact ⟨hs5, hE1.trans (hE2.trans (hE3.trans (hE4.trans hE5))), trivial⟩
      · obtain ⟨u3, s3, h3, h⟩ := run_bind h
        obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.move a d) (fun _ => True) s1 u3 s3 hs1
          ⟨trivial, hb, hga, hgd, hcl, hni⟩ h3
        obtain ⟨hs4, hE4, -⟩ := hs_kill (cfg := cfg) (V0 := V0) d (fun _ => True) s3 u s' hs3 trivial h
        exact ⟨hs4, hE1.trans (hE3.trans hE4), trivial⟩
  | reload _ _ | spill _ _ => exact (run_throw h).elim
  | parmove ss ds t1 t2 =>
      obtain ⟨u3, s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True) s1 u3 s3 hs1 ⟨trivial, hx1⟩ h3
      obtain ⟨hs4, hE4, -⟩ := hs_forM_kill (cfg := cfg) (V0 := V0) (fun _ => True) ds s3 u s' hs3 trivial h
      exact ⟨hs4, hE1.trans (hE3.trans hE4), trivial⟩
  | branch _ =>
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True) s1 u s' hs1 ⟨trivial, hx1⟩ h
      exact ⟨hs3, hE1.trans hE3, trivial⟩
  | ret _ =>
      obtain ⟨u3, s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True) s1 u3 s3 hs1 ⟨trivial, hx1⟩ h3
      obtain ⟨hs4, hE4, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s3 u s' hs3 trivial h
      exact ⟨hs4, hE1.trans (hE3.trans hE4), trivial⟩
  | op o args r =>
      simp only at h
      split at h
      · rename_i first rest htw
        have hrl : r < s1.variables.size := hx1.1 r (by simp [instrVars])
        have hfl : first < s1.variables.size := hx1.1 first (by simp [instrVars])
        have hrestOK : ∀ (V : Array Variable), XTLFixed.Ext s1.variables V → VarsOK rest V := fun V hV v hv =>
          ⟨(cx_mono _ _ _ hV hx1).1 v (by simp [instrVars, hv]), (cx_mono _ _ _ hV hx1).2.1 v (by simp [hv])⟩
        split at h
        · -- neither spilled
          obtain ⟨ts, s2, h2, h⟩ := run_bind h
          obtain ⟨hs2, hE2, hr⟩ := hs_reloads hT0 hsp rest s1 ts s2 hs1 (hrestOK _ (XTLFixed.Ext.refl _)) h2
          have hx2 := cx_mono _ _ _ hE2 hx1
          obtain ⟨u3, s3, h3, h⟩ := run_bind h
          obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.op o (first :: ts) r) (fun _ => True)
            s2 u3 s3 hs2 ⟨trivial, two_cx hx2 htw hr (spOK_of hT0 hsp hs2) (machV_mono _ _ hE2 hm1)
              ⟨hx2.1 first (by simp [instrVars]), hx2.2.1 first (by simp)⟩ (two_cls hx2 htw)
              ⟨hx2.1 r (by simp [instrVars]), hx2.2.1 r (by simp)⟩ rfl hx2.2.2.2.2.2.2.2.2.2⟩ h3
          obtain ⟨hs4, hE4, -⟩ := hs_kill (cfg := cfg) (V0 := V0) r (fun _ => True) s3 u s' hs3 trivial h
          exact ⟨hs4, hE1.trans (hE2.trans (hE3.trans hE4)), trivial⟩
        · -- result spilled
          rename_i hcr _
          obtain ⟨t, s2, h2, h⟩ := run_bind h
          obtain ⟨hs2, hE2, hu, -⟩ := hs_spillTemporary r s1 t s2 hs1 ⟨hrl, (spOK_of hT0 hsp hs1).2 r hcr⟩ h2
          obtain ⟨ts, s3, h3, h⟩ := run_bind h
          obtain ⟨hs3, hE3, hr⟩ := hs_reloads hT0 hsp rest s2 ts s3 hs2 (hrestOK _ hE2) h3
          have hx3 := cx_mono _ _ _ (hE2.trans hE3) hx1
          have hu3 := Un.ext hu hE3
          have hsp3 := spOK_of hT0 hsp hs3
          have hrl3 := hx3.1 r (by simp [instrVars])
          have htr : vclass (xv s3.variables) t = vclass (xv s3.variables) r := by
            rw [Un.vclass hu3, vclass_notR hsp3.1 (hsp3.2 r hcr), info_mono (Prefix.of_ext hE3) (by
              exact Nat.lt_of_lt_of_le hrl hE2.1)]
          have hns3 : NotSlot (xv s3.variables) r := hx3.2.2.2.2.2.2.2.2.2
          have hgr3 := hx3.2.1 r (by simp)
          have hcfr := two_cls hx3 htw
          obtain ⟨u4, s4, h4, h⟩ := run_bind h
          obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.move first t) (fun _ => True)
            s3 u4 s4 hs3 ⟨trivial, (mv_cx (hx3.1 first (by simp [instrVars])) hu3.lt
              ⟨hx3.2.1 first (by simp), hu3.good, hcfr.trans htr.symm, hu3.notInc⟩).1⟩ h4
          have hcx := two_cx hx3 htw hr hsp3 (machV_mono _ _ (hE2.trans hE3) hm1) ⟨hu3.lt, hu3.good⟩ htr
            ⟨hu3.lt, hu3.good⟩ htr hu3.notSlot
          have hsx := (mv_cx (cfg := cfg) hu3.lt hrl3 ⟨hu3.good, hgr3, htr, fun o ty => hns3 _ o ty⟩).2.2
          obtain ⟨u5, s5, h5, h⟩ := run_bind h
          obtain ⟨hs5, hE5, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True)
            s4 u5 s5 hs4 ⟨trivial, cx_mono _ _ _ hE4 hcx⟩ h5
          obtain ⟨u6, s6, h6, h⟩ := run_bind h
          obtain ⟨hs6, hE6, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True)
            s5 u6 s6 hs5 ⟨trivial, cx_mono _ _ _ (hE4.trans hE5) hsx⟩ h6
          obtain ⟨u7, s7, h7, h⟩ := run_bind h
          obtain ⟨hs7, hE7, -⟩ := hs_kill (cfg := cfg) (V0 := V0) r (fun _ => True) s6 u7 s7 hs6 trivial h7
          have hP := Prefix.of_ext (hE4.trans (hE5.trans (hE6.trans hE7)))
          obtain ⟨hs8, hE8, -⟩ := hs_remember (cfg := cfg) (V0 := V0) r t (fun _ => True) s7 u s' hs7
            ⟨trivial, (hu3.mono hP).lt, (hu3.mono hP).good, (hu3.mono hP).notSlot⟩ h
          exact ⟨hs8, hE1.trans (hE2.trans (hE3.trans (hE4.trans (hE5.trans (hE6.trans (hE7.trans hE8)))))),
            trivial⟩
        · -- first spilled
          obtain ⟨u2, s2, h2, h⟩ := run_bind h
          obtain ⟨hs2, hE2, -⟩ := hs_kill (cfg := cfg) (V0 := V0) r (fun _ => True) s1 u2 s2 hs1 trivial h2
          have hx2 := cx_mono _ _ _ hE2 hx1
          have hrl2 := hx2.1 r (by simp [instrVars])
          have hns2 : NotSlot (xv s2.variables) r := hx2.2.2.2.2.2.2.2.2.2
          have hgr2 := hx2.2.1 r (by simp)
          obtain ⟨u3, s3, h3, h⟩ := run_bind h
          obtain ⟨hs3, hE3, -⟩ := hs_remember (cfg := cfg) (V0 := V0) first r (fun _ => True) s2 u3 s3 hs2
            ⟨trivial, hrl2, hgr2, hns2⟩ h3
          have hx3 := cx_mono _ _ _ hE3 hx2
          obtain ⟨u4, s4, h4, h⟩ := run_bind h
          obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.move first r) (fun _ => True)
            s3 u4 s4 hs3 ⟨trivial, (mv_cx (hx3.1 first (by simp [instrVars])) (hx3.1 r (by simp [instrVars]))
              ⟨hx3.2.1 first (by simp), hx3.2.1 r (by simp), two_cls hx3 htw,
                fun o ty => hx3.2.2.2.2.2.2.2.2.2 _ o ty⟩).1⟩ h4
          have hE := hE2.trans (hE3.trans hE4)
          obtain ⟨ts, s5, h5, h⟩ := run_bind h
          obtain ⟨hs5, hE5, hr⟩ := hs_reloads hT0 hsp rest s4 ts s5 hs4 (hrestOK _ hE) h5
          have hx5 := cx_mono _ _ _ (hE.trans hE5) hx1
          obtain ⟨u6, s6, h6, h⟩ := run_bind h
          obtain ⟨hs6, hE6, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True)
            s5 u6 s6 hs5 ⟨trivial, two_cx hx5 htw hr (spOK_of hT0 hsp hs5) (machV_mono _ _ (hE.trans hE5) hm1)
              ⟨hx5.1 r (by simp [instrVars]), hx5.2.1 r (by simp)⟩ rfl
              ⟨hx5.1 r (by simp [instrVars]), hx5.2.1 r (by simp)⟩ rfl hx5.2.2.2.2.2.2.2.2.2⟩ h6
          obtain ⟨hs7, hE7, -⟩ := hs_kill (cfg := cfg) (V0 := V0) r (fun _ => True) s6 u s' hs6 trivial h
          exact ⟨hs7, hE1.trans (hE.trans (hE5.trans (hE6.trans hE7))), trivial⟩
        · -- both spilled
          rename_i hcr _
          obtain ⟨t, s2, h2, h⟩ := run_bind h
          obtain ⟨hs2, hE2, hu, -⟩ := hs_spillTemporary r s1 t s2 hs1 ⟨hrl, (spOK_of hT0 hsp hs1).2 r hcr⟩ h2
          obtain ⟨u3, s3, h3, h⟩ := run_bind h
          obtain ⟨hs3, hE3, -⟩ := hs_remember (cfg := cfg) (V0 := V0) first t (fun _ => True) s2 u3 s3 hs2
            ⟨trivial, hu.lt, hu.good, hu.notSlot⟩ h3
          have hx3 := cx_mono _ _ _ (hE2.trans hE3) hx1
          have hu3 := Un.ext hu hE3
          have hsp3 := spOK_of hT0 hsp hs3
          have htr3 : vclass (xv s3.variables) t = vclass (xv s3.variables) r := by
            rw [Un.vclass hu3, vclass_notR hsp3.1 (hsp3.2 r hcr), info_mono (Prefix.of_ext hE3) (by
              exact Nat.lt_of_lt_of_le hrl hE2.1)]
          obtain ⟨u4, s4, h4, h⟩ := run_bind h
          obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.reload first t) (fun _ => True)
            s3 u4 s4 hs3 ⟨trivial, (mv_cx (hx3.1 first (by simp [instrVars])) hu3.lt
              ⟨hx3.2.1 first (by simp), hu3.good, (two_cls hx3 htw).trans htr3.symm, hu3.notInc⟩).2.1⟩ h4
          have hE := hE2.trans (hE3.trans hE4)
          obtain ⟨ts, s5, h5, h⟩ := run_bind h
          obtain ⟨hs5, hE5, hr⟩ := hs_reloads hT0 hsp rest s4 ts s5 hs4 (hrestOK _ hE) h5
          have hx5 := cx_mono _ _ _ (hE.trans hE5) hx1
          have hu5 := Un.ext hu (hE3.trans (hE4.trans hE5))
          have hsp5 := spOK_of hT0 hsp hs5
          have hrl5 := hx5.1 r (by simp [instrVars])
          have htr : vclass (xv s5.variables) t = vclass (xv s5.variables) r := by
            rw [Un.vclass hu5, vclass_notR hsp5.1 (hsp5.2 r hcr), info_mono
              (Prefix.of_ext (hE3.trans (hE4.trans hE5))) (Nat.lt_of_lt_of_le hrl hE2.1)]
          have hns5 : NotSlot (xv s5.variables) r := hx5.2.2.2.2.2.2.2.2.2
          have hcx := two_cx hx5 htw hr hsp5 (machV_mono _ _ (hE.trans hE5) hm1) ⟨hu5.lt, hu5.good⟩ htr
            ⟨hu5.lt, hu5.good⟩ htr hu5.notSlot
          have hsx := (mv_cx (cfg := cfg) hu5.lt hrl5 ⟨hu5.good, hx5.2.1 r (by simp), htr, fun o ty => hns5 _ o ty⟩).2.2
          obtain ⟨u6, s6, h6, h⟩ := run_bind h
          obtain ⟨hs6, hE6, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True)
            s5 u6 s6 hs5 ⟨trivial, hcx⟩ h6
          obtain ⟨u7, s7, h7, h⟩ := run_bind h
          obtain ⟨hs7, hE7, -⟩ := hs_emit (cfg := cfg) (V0 := V0) _ (fun _ => True)
            s6 u7 s7 hs6 ⟨trivial, cx_mono _ _ _ hE6 hsx⟩ h7
          obtain ⟨u8, s8, h8, h⟩ := run_bind h
          obtain ⟨hs8, hE8, -⟩ := hs_kill (cfg := cfg) (V0 := V0) r (fun _ => True) s7 u8 s8 hs7 trivial h8
          obtain ⟨u9, s9, h9, h⟩ := run_bind h
          obtain ⟨hs9, hE9, -⟩ := hs_kill (cfg := cfg) (V0 := V0) t (fun _ => True) s8 u9 s9 hs8 trivial h9
          have hP := Prefix.of_ext (hE6.trans (hE7.trans (hE8.trans hE9)))
          obtain ⟨hs10, hE10, -⟩ := hs_remember (cfg := cfg) (V0 := V0) r t (fun _ => True) s9 u s' hs9
            ⟨trivial, (hu5.mono hP).lt, (hu5.mono hP).good, (hu5.mono hP).notSlot⟩ h
          exact ⟨hs10, hE1.trans (hE.trans (hE5.trans (hE6.trans (hE7.trans (hE8.trans (hE9.trans hE10)))))),
            trivial⟩
      · rename_i args _ _ _
        obtain ⟨hb, hg, hsup, hne, hcl, hcd, hcons, hres, h2a, hns⟩ := hx1
        obtain ⟨ts, s2, h2, h⟩ := run_bind h
        obtain ⟨hs2, hE2, hr⟩ := hs_reloads hT0 hsp args s1 ts s2 hs1
          (fun v hv => ⟨hb v (List.mem_cons_of_mem _ hv), hg v (List.mem_cons_of_mem _ hv)⟩) h2
        obtain ⟨⟨r', after⟩, s3, h3, h⟩ := run_bind h
        have hP2 := Prefix.of_ext hE2
        have hrl : r < s1.variables.size := hb r List.mem_cons_self
        obtain ⟨hs3, hE3, hr', haf⟩ := hs_save hT0 hsp r s2 _ s3 hs2
          ⟨Nat.lt_of_lt_of_le hrl hE2.1, good_mono (hg r List.mem_cons_self) hrl hP2,
            notInc_mono (fun o ty => hns _ o ty) hrl hP2⟩ h3
        have hr3 := rvs_mono _ _ hE3 hr
        have hx3 := cx_mono (cfg := cfg) (.op o args r) _ _ (hE2.trans hE3)
          ⟨hb, hg, hsup, hne, hcl, hcd, hcons, hres, h2a, hns⟩
        have hsp3 := spOK_of hT0 hsp hs3
        have hm3 := machV_mono _ _ (hE2.trans hE3) hm1
        obtain ⟨u4, s4, h4, h⟩ := run_bind h
        obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.op o ts r') (fun _ => True) s3 u4 s4 hs3
          ⟨trivial, op_cx hx3 (rvs_map hr3)
            (by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact ⟨hr'.1.lt, hr'.1.good⟩
              · exact rvs_ok hr3 t ht)
            hr'.1.cls (rvs_consX hr3 hsp3 hm3 hx3.2.2.2.2.2.2.1)
            (fun m hm => by
              have := hx3.2.2.2.2.2.2.2.1 m hm
              subst this
              exact (hr'.machine hsp3 (hm3 m)).trans rfl)
            (forall2_length hr3).symm
            (hr'.notSlot hx3.2.2.2.2.2.2.2.2.2)⟩ h4
        obtain ⟨hs5, hE5, -⟩ := hs_forM_emit (cfg := cfg) (V0 := V0) (fun _ => True) after s4 u s' hs4
          ⟨trivial, cxs_mono after _ _ hE4 haf⟩ h
        exact ⟨hs5, hE1.trans (hE2.trans (hE3.trans (hE4.trans hE5))), trivial⟩
  | load ch a args d =>
      obtain ⟨hb, hg, hcl, hcd, hni⟩ := hx1
      obtain ⟨ts, s2, h2, h⟩ := run_bind h
      obtain ⟨hs2, hE2, hr⟩ := hs_reloads hT0 hsp args s1 ts s2 hs1
        (fun v hv => ⟨hb v (List.mem_cons_of_mem _ hv), hg v (List.mem_cons_of_mem _ hv)⟩) h2
      obtain ⟨⟨d', after⟩, s3, h3, h⟩ := run_bind h
      have hP2 := Prefix.of_ext hE2
      have hdl : d < s1.variables.size := hb d List.mem_cons_self
      obtain ⟨hs3, hE3, hr', haf⟩ := hs_save hT0 hsp d s2 _ s3 hs2
        ⟨Nat.lt_of_lt_of_le hdl hE2.1, good_mono (hg d List.mem_cons_self) hdl hP2,
          notInc_mono hni hdl hP2⟩ h3
      have hr3 := rvs_mono _ _ hE3 hr
      have hP3 := Prefix.of_ext (hE2.trans hE3)
      obtain ⟨u4, s4, h4, h⟩ := run_bind h
      obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.load ch a ts d') (fun _ => True) s3 u4 s4 hs3
        ⟨trivial, fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hr'.1.lt
            · exact (rvs_ok hr3 t ht).1,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hr'.1.good
            · exact (rvs_ok hr3 t ht).2,
          by rw [rvs_map hr3, map_vclass_mono (fun v hv => hb v (List.mem_cons_of_mem _ hv)) hP3]; exact hcl,
          by rw [hr'.1.cls, vclass_mono hdl hP3]; exact hcd,
          hr'.notInc (notInc_mono hni hdl hP3)⟩ h4
      obtain ⟨hs5, hE5, -⟩ := hs_forM_emit (cfg := cfg) (V0 := V0) (fun _ => True) after s4 u s' hs4
        ⟨trivial, cxs_mono after _ _ hE4 haf⟩ h
      exact ⟨hs5, hE1.trans (hE2.trans (hE3.trans (hE4.trans hE5))), trivial⟩
  | store ch a args src =>
      obtain ⟨hb, hg, hcl, hcs⟩ := hx1
      obtain ⟨ts, s2, h2, h⟩ := run_bind h
      obtain ⟨hs2, hE2, hr⟩ := hs_reloads hT0 hsp args s1 ts s2 hs1
        (fun v hv => ⟨hb v (List.mem_cons_of_mem _ hv), hg v (List.mem_cons_of_mem _ hv)⟩) h2
      have hP2 := Prefix.of_ext hE2
      have hsl : src < s1.variables.size := hb src List.mem_cons_self
      obtain ⟨src', s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, hr'⟩ := hs_reload hT0 hsp src s2 _ s3 hs2
        ⟨Nat.lt_of_lt_of_le hsl hE2.1, good_mono (hg src List.mem_cons_self) hsl hP2⟩ h3
      have hr3 := rvs_mono _ _ hE3 hr
      have hP3 := Prefix.of_ext (hE2.trans hE3)
      obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.store ch a ts src') (fun _ => True) s3 u s' hs3
        ⟨trivial, fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hr'.1.lt
            · exact (rvs_ok hr3 t ht).1,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hr'.1.good
            · exact (rvs_ok hr3 t ht).2,
          by rw [rvs_map hr3, map_vclass_mono (fun v hv => hb v (List.mem_cons_of_mem _ hv)) hP3]; exact hcl,
          by rw [hr'.1.cls, vclass_mono hsl hP3]; exact hcs⟩ h
      exact ⟨hs4, hE1.trans (hE2.trans (hE3.trans hE4)), trivial⟩
  | cond c args t1 t2 =>
      obtain ⟨hb, hg, hcl⟩ := hx1
      obtain ⟨ts, s2, h2, h⟩ := run_bind h
      obtain ⟨hs2, hE2, hr⟩ := hs_reloads hT0 hsp args s1 ts s2 hs1 (fun v hv => ⟨hb v hv, hg v hv⟩) h2
      have hP2 := Prefix.of_ext hE2
      obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.cond c ts t1 t2) (fun _ => True) s2 u s' hs2
        ⟨trivial, fun t ht => (rvs_ok hr t ht).1, fun t ht => (rvs_ok hr t ht).2,
          by rw [rvs_map hr, map_vclass_mono (l := args) hb hP2]; exact hcl⟩ h
      exact ⟨hs4, hE1.trans (hE2.trans hE4), trivial⟩
  | jumptable a tbl =>
      obtain ⟨hb, hg, hcl⟩ := hx1
      have hal : a < s1.variables.size := hb a List.mem_cons_self
      obtain ⟨a', s2, h2, h⟩ := run_bind h
      obtain ⟨hs2, hE2, hr⟩ := hs_reload hT0 hsp a s1 a' s2 hs1 ⟨hal, hg⟩ h2
      have hP2 := Prefix.of_ext hE2
      obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.jumptable a' tbl) (fun _ => True) s2 u s' hs2
        ⟨trivial, fun t ht => by
            simp only [instrVars, List.mem_singleton] at ht; subst ht; exact hr.1.lt,
          hr.1.good, by rw [hr.1.cls, vclass_mono hal hP2]; exact hcl⟩ h
      exact ⟨hs4, hE1.trans (hE2.trans hE4), trivial⟩
  | call sg tgt args res =>
      simp only at h
      obtain ⟨hb, hx⟩ := hx1
      obtain ⟨u0, s1c, h0, h⟩ := run_bind h
      obtain ⟨hs1c, hE1c, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s1 u0 s1c hs1 trivial h0
      simp only [StateT.run_modify, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      obtain ⟨tgt', s2, h2, h⟩ : ∃ tgt' s2, (match tgt with
          | .inl value => Sum.inl <$> reloadValue spilled value
          | .inr symbol => pure (Sum.inr symbol) : SpillM (Sum Nat ident)).run { s1 with equations := [] } = .ok (tgt', s2) ∧
          (do emitSpill (.call sg tgt' args res); modify fun state => { state with equations := [] } : SpillM Unit).run s2 =
            .ok (u, s') := by
        cases tgt <;> exact run_bind h
      obtain ⟨hs2, hE2, hl, -⟩ := hs_target hT0 hsp tgt _ tgt' s2 hs1c
        ⟨fun v hv => hb v (by simp [instrVars, hv]), fun v e => (hx v e).1⟩ h2
      have hP2 := Prefix.of_ext hE2
      have ht := target_cx hl (V := s2.variables) fun v e =>
        ⟨good_mono (hx v e).1 (hb v (by simp [instrVars, e, targetUses])) hP2,
          (vclass_mono (hb v (by simp [instrVars, e, targetUses])) hP2).trans (hx v e).2⟩
      obtain ⟨u3, s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.call sg tgt' args res) (fun _ => True) s2 u3 s3 hs2
        ⟨trivial, fun v hv => by
            simp only [instrVars, List.mem_append] at hv
            rcases hv with (hv | hv) | hv
            · exact ht.1 v hv
            · exact Nat.lt_of_lt_of_le (hb v (by simp [instrVars, hv])) hE2.1
            · exact Nat.lt_of_lt_of_le (hb v (by simp [instrVars, hv])) hE2.1,
          ht.2⟩ h3
      obtain ⟨hs4, hE4, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s3 u s' hs3 trivial h
      exact ⟨hs4, hE1.trans (hE1c.trans (hE2.trans (hE3.trans hE4))), trivial⟩
  | tailcall sg tgt args =>
      simp only at h
      obtain ⟨hb, hx, hw⟩ := hx1
      obtain ⟨u0, s1c, h0, h⟩ := run_bind h
      obtain ⟨hs1c, hE1c, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s1 u0 s1c hs1 trivial h0
      simp only [StateT.run_modify, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      obtain ⟨tgt', s2, h2, h⟩ : ∃ tgt' s2, (match tgt with
          | .inl value => Sum.inl <$> reloadValue spilled value
          | .inr symbol => pure (Sum.inr symbol) : SpillM (Sum Nat ident)).run { s1 with equations := [] } = .ok (tgt', s2) ∧
          (do emitSpill (.tailcall sg tgt' args); modify fun state => { state with equations := [] } : SpillM Unit).run s2 =
            .ok (u, s') := by
        cases tgt <;> exact run_bind h
      obtain ⟨hs2, hE2, hl, -⟩ := hs_target hT0 hsp tgt _ tgt' s2 hs1c
        ⟨fun v hv => hb v (by simp [instrVars, hv]), fun v e => (hx v e).1⟩ h2
      have hP2 := Prefix.of_ext hE2
      have ht := target_cx hl (V := s2.variables) fun v e =>
        ⟨good_mono (hx v e).1 (hb v (by simp [instrVars, e, targetUses])) hP2,
          (vclass_mono (hb v (by simp [instrVars, e, targetUses])) hP2).trans (hx v e).2⟩
      obtain ⟨u3, s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.tailcall sg tgt' args) (fun _ => True) s2 u3 s3 hs2
        ⟨trivial, fun v hv => by
            simp only [instrVars, List.mem_append] at hv
            rcases hv with hv | hv
            · exact ht.1 v hv
            · exact Nat.lt_of_lt_of_le (hb v (by simp [instrVars, hv])) hE2.1,
          ht.2, hw⟩ h3
      obtain ⟨hs4, hE4, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s3 u s' hs3 trivial h
      exact ⟨hs4, hE1.trans (hE1c.trans (hE2.trans (hE3.trans hE4))), trivial⟩
  | builtin ef args res =>
      simp only at h
      split at h
      all_goals first | (exfalso; rename_i heq; cases heq; done) | skip
      -- annotations and debug: arguments unchanged
      rename_i heq; cases heq
      obtain ⟨hb, hA, hR⟩ := hx1
      obtain ⟨p, s2, h2, h⟩ := run_bind h
      obtain ⟨hs2, hE2, hrel, haf⟩ := hs_saveBuiltin hT0 hsp _ s1 p s2 hs1
        (fun v hv => ⟨hb v (by simp [instrVars, hv]), hR v hv⟩) h2
      have hP2 := Prefix.of_ext hE2
      have hres := rel_res hrel fun v hv => notInc_mono (hR v hv).2 (hb v (by simp [instrVars, hv])) hP2
      obtain ⟨u3, s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.builtin _ _ p.1) (fun _ => True) s2 u3 s3 hs2
        ⟨trivial, fun v hv => by
            simp only [instrVars, List.mem_append] at hv
            rcases hv with hv | hv
            · exact Nat.lt_of_lt_of_le (hb v (by simp [instrVars, hv])) hE2.1
            · exact (hres v hv).1,
          fun v hv => ⟨good_mono (hA v hv).1 (hb v (by simp [instrVars, hv])) hP2,
            notSlot_mono (hA v hv).2 (hb v (by simp [instrVars, hv])) hP2⟩,
          fun v hv => (hres v hv).2⟩ h3
      obtain ⟨hs4, hE4, -⟩ := hs_forM_emit (cfg := cfg) (V0 := V0) (fun _ => True) _ s3 u s' hs3
        ⟨trivial, cxs_mono _ _ _ hE3 haf⟩ h
      exact ⟨hs4, hE1.trans (hE2.trans (hE3.trans hE4)), trivial⟩
      rename_i heq; cases heq
      -- debug: the argument equations are killed first
      obtain ⟨_, s1k, hk, h'⟩ := run_bind h
      obtain ⟨hs1k, hE1k, -⟩ := hs_forM_kill (cfg := cfg) (V0 := V0) (fun _ => True) _ s1 _ s1k hs1
        trivial hk
      have hx1k := cx_mono (cfg := cfg) _ _ _ hE1k hx1
      have hE1k' := hE1.trans hE1k
      clear h hx1 hs1 hE1 hk
      have h := h'
      have hx1 := hx1k
      have hs1 := hs1k
      have hE1 := hE1k'
      clear h' hx1k hs1k hE1k'
      obtain ⟨hb, hA, hR⟩ := hx1
      obtain ⟨p, s2, h2, h⟩ := run_bind h
      obtain ⟨hs2, hE2, hrel, haf⟩ := hs_saveBuiltin hT0 hsp _ s1k p s2 hs1
        (fun v hv => ⟨hb v (by simp [instrVars, hv]), hR v hv⟩) h2
      have hP2 := Prefix.of_ext hE2
      have hres := rel_res hrel fun v hv => notInc_mono (hR v hv).2 (hb v (by simp [instrVars, hv])) hP2
      obtain ⟨u3, s3, h3, h⟩ := run_bind h
      obtain ⟨hs3, hE3, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.builtin _ _ p.1) (fun _ => True) s2 u3 s3 hs2
        ⟨trivial, fun v hv => by
            simp only [instrVars, List.mem_append] at hv
            rcases hv with hv | hv
            · exact Nat.lt_of_lt_of_le (hb v (by simp [instrVars, hv])) hE2.1
            · exact (hres v hv).1,
          fun v hv => ⟨good_mono (hA v hv).1 (hb v (by simp [instrVars, hv])) hP2,
            notSlot_mono (hA v hv).2 (hb v (by simp [instrVars, hv])) hP2⟩,
          fun v hv => (hres v hv).2⟩ h3
      obtain ⟨hs4, hE4, -⟩ := hs_forM_emit (cfg := cfg) (V0 := V0) (fun _ => True) _ s3 u s' hs3
        ⟨trivial, cxs_mono _ _ _ hE3 haf⟩ h
      exact ⟨hs4, hE1.trans (hE2.trans (hE3.trans hE4)), trivial⟩
      rename_i heq; cases heq
      -- inline assembly clears the equations first
      split at h
      obtain ⟨_, s1c, hm, h'⟩ := run_bind h
      obtain ⟨hs1c, hE1c, -⟩ := hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s1 _ s1c hs1
        trivial hm
      have hx1c := cx_mono (cfg := cfg) _ _ _ hE1c hx1
      have hE1c' := hE1.trans hE1c
      clear h hx1 hs1 hE1 hm
      have h := h'
      have hx1 := hx1c
      have hs1 := hs1c
      have hE1 := hE1c'
      clear h' hx1c hs1c hE1c'
      all_goals
        obtain ⟨hb, hA, hR⟩ := hx1
        obtain ⟨as', s2, h2, h⟩ := run_bind h
        obtain ⟨hs2, hE2, hrelA⟩ := hs_reloadArgs hT0 hsp _ _ as' s2 hs1
          (fun v hv => ⟨hb v (by simp [instrVars, hv]), (hA v hv).1⟩) h2
        have hP2 := Prefix.of_ext hE2
        obtain ⟨p, s3, h3, h⟩ := run_bind h
        obtain ⟨hs3, hE3, hrel, haf⟩ := hs_saveBuiltin hT0 hsp _ s2 p s3 hs2
          (fun v hv => ⟨Nat.lt_of_lt_of_le (hb v (by simp [instrVars, hv])) hE2.1,
            good_mono (hR v hv).1 (hb v (by simp [instrVars, hv])) hP2,
            notInc_mono (hR v hv).2 (hb v (by simp [instrVars, hv])) hP2⟩) h3
        have hP3 := Prefix.of_ext (hE2.trans hE3)
        have hres := rel_res hrel fun v hv => notInc_mono (hR v hv).2 (hb v (by simp [instrVars, hv])) hP3
        have hargs := rel_args (rel_mono _ _ hE3 hrelA) fun v hv =>
          notSlot_mono (hA v hv).2 (hb v (by simp [instrVars, hv])) hP3
        obtain ⟨u4, s4, h4, h⟩ := run_bind h
        obtain ⟨hs4, hE4, -⟩ := hs_emit (cfg := cfg) (V0 := V0) (.builtin _ as' p.1) (fun _ => True) s3 u4 s4 hs3
          ⟨trivial, fun v hv => by
              simp only [instrVars, List.mem_append] at hv
              rcases hv with hv | hv
              · exact (hargs v hv).1
              · exact (hres v hv).1,
            fun v hv => (hargs v hv).2, fun v hv => (hres v hv).2⟩ h4
        obtain ⟨u5, s5, h5, h⟩ := run_bind h
        obtain ⟨hs5, hE5, -⟩ := hs_forM_emit (cfg := cfg) (V0 := V0) (fun _ => True) _ s4 u5 s5 hs4
          ⟨trivial, cxs_mono _ _ _ hE4 haf⟩ h5
        have hE := hE1.trans (hE2.trans (hE3.trans (hE4.trans hE5)))
        try split at h
        all_goals first
          | exact (match hs_clear (cfg := cfg) (V0 := V0) (fun _ => True) s5 u s' hs5 trivial h with
              | ⟨hs6, hE6, _⟩ => ⟨hs6, hE.trans hE6, trivial⟩)
          | exact (match run_pure h with | ⟨_, h'⟩ => h' ▸ ⟨hs5, hE, trivial⟩)
end

/-! ## Blocks and rounds -/

section
variable (hT0 : FixTy V0) (hsp : ∀ v, spilled.contains v = true → NotR V0 v)
include hT0 hsp

omit hT0 hsp in
theorem hs_spillStep {maxAge : Nat} {x : XInstruction} {P Q : Array Variable → Prop} (b : Bool)
    (h : HS cfg V0 P (spillInstruction spilled maxAge x) fun _ => Q) :
    HS cfg V0 P (spillStep spilled maxAge b x) fun _ => Q := by
  unfold spillStep
  split
  · exact HS.seq (hs_clear P) (HS.seq h (hs_clear Q))
  · exact h

theorem hs_forM_spill (maxAge : Nat) (b : Bool) : ∀ l : List XInstruction,
    HS cfg V0 (fun V => (∀ x ∈ l, CX cfg V x) ∧ MachV V) (l.forM (spillStep spilled maxAge b))
      fun _ _ => True
  | [] => by unfold List.forM; exact hs_pure fun _ _ => trivial
  | x :: l => by
      unfold List.forM
      refine HS.seq (Q := fun V => (∀ y ∈ l, CX cfg V y) ∧ MachV V)
        (hs_spillStep b (HS.weaken (HS.frame (F := fun V => (∀ y ∈ l, CX cfg V y) ∧ MachV V)
          (fun _ _ hV h => ⟨cxs_mono l _ _ hV h.1, machV_mono _ _ hV h.2⟩)
          (hs_spillInstruction hT0 hsp maxAge x))
          (fun V h => ⟨⟨h.1 x List.mem_cons_self, h.2⟩, fun y hy => h.1 y (List.mem_cons_of_mem _ hy), h.2⟩)
          fun _ _ h => h.2)) (hs_forM_spill maxAge b l)

end

open SpillTraversal in
/-- **Spill rounds keep every instruction colourable.** -/
theorem insertSpills_cx {original g : XFunction} {spilled : IndexSet} {round n : Nat}
    (hT0 : FixTy original.variables) (hsp : ∀ v, spilled.contains v = true → NotR original.variables v)
    (hm : MachV original.variables) (hpred : LivenessSound.PredWF original)
    (hx : ∀ blk ∈ original.blocks.toList, ∀ x ∈ blk.instructions, CX cfg original.variables x)
    (h : insertSpills original spilled round = .ok (g, n)) :
    (∀ blk ∈ g.blocks.toList, ∀ x ∈ blk.instructions, CX cfg g.variables x) ∧
      TyOK original.variables g.variables := by
  obtain ⟨fin, hfin, hSfin, hall⟩ := insertSpills_runs (original := original) (spilled := spilled)
    (step := fun H _ => H) (close := fun _ H => H)
    (I := fun E _ vs => ∀ e ∈ E, EqOK vs e)
    (S := fun s => XTLFixed.Ext original.variables s.variables ∧ (∀ x ∈ s.code.toList, CX cfg s.variables x) ∧
      TyOK original.variables s.variables)
    (R := fun s s' => XTLFixed.Ext s.variables s'.variables) round hpred
    (fun _ _ e he => by cases he)
    (fun s E hs => ⟨hs.1, fun x hx => by simp at hx, hs.2.2⟩)
    (fun s => XTLFixed.Ext.refl _) (fun _ _ _ h1 h2 => h1.trans h2) (fun s E => XTLFixed.Ext.refl _)
    (fun s s' E H hR hI e he => (hI e he).mono (Prefix.of_ext hR))
    (by
      intro index block hblock s0 s1 H hS0 hc0 hI0 hrun
      have hsi : SI cfg original.variables s0 := ⟨hS0.1, hI0, fun x hx => by simp [hc0] at hx, hS0.2.2⟩
      have hmem : block ∈ original.blocks.toList := by
        simp only [Array.mem_toList_iff]; exact Array.mem_of_getElem? hblock
      obtain ⟨hs1, hE, -⟩ := hs_forM_spill (cfg := cfg) hT0 hsp (roundAge round) _ block.instructions s0 () s1 hsi
        ⟨fun x hx' => (hx block hmem x hx').mono (Prefix.of_ext hS0.1), machV_mono _ _ hS0.1 hm⟩ hrun
      exact ⟨⟨hs1.ext, hs1.code, hs1.tys⟩, hE, hs1.eqs⟩)
    ⟨XTLFixed.Ext.refl _, fun x hx => by simp at hx, fun i y hi hle => by
      have := (Array.getElem?_eq_some_iff.mp hi).1
      simp only at this; omega⟩ h
  refine ⟨?_, by rw [hfin]; exact hSfin.2.2⟩
  intro blk hblk x hxb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hblk
  have hg : g.blocks[j]? = some g.blocks.toList[j] := by simp
  obtain ⟨visited, b0, b, E, s0, s1, hb0, hb, hS0, hc0, hE0, hrun, hins, hinc, hR⟩ := hall j _ hg
  simp only [hg, Option.some.injEq] at hb
  subst hb
  rw [hins] at hxb
  rw [hfin]
  have hI0 : ∀ e ∈ s0.equations, EqOK s0.variables e := by
    rw [hE0]
    rcases hinc with rfl | ⟨hI, -⟩
    · intro e he; cases he
    · exact hI
  have hsi : SI cfg original.variables s0 := ⟨hS0.1, hI0, fun x hx => by simp [hc0] at hx, hS0.2.2⟩
  have hmem : b0 ∈ original.blocks.toList := by
    simp only [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb0
  obtain ⟨hs1, -, -⟩ := hs_forM_spill (cfg := cfg) hT0 hsp _ _ b0.instructions s0 () s1 hsi
    ⟨fun x hx' => (hx b0 hmem x hx').mono (Prefix.of_ext hS0.1), machV_mono _ _ hS0.1 hm⟩ hrun
  exact (hs1.code x hxb).mono (Prefix.of_ext hR)
