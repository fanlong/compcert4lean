import CompCert4Lean.Backend.RTLgen
import CompCert4Lean.Backend.CminorSeltyping
import CompCert4Lean.Backend.Inliningtyping

/-!
# RTLgen preserves typing and runtime-call agreement

This file maps well-typed CminorSel (`CminorSeltyping`) to well-typed RTL.
The proof follows the state monad, as in `Inliningtyping`.

The register typing grows with the state. A fresh register gets its type
when it is allocated for an expression, from that expression's typing.
Variable registers are typed by the CminorSel environment, and let-bound
registers by the let-type list.

Every written instruction is `Inliningtyping.Good`. Its registers are
below `st_nextreg`. Each successor is written already or still pending.
-/

namespace CompCert4Lean.Backend.RTLgentyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Backend.RTLgen
open CompCert4Lean.Backend.RuntimeCalls
open CompCert4Lean.Backend.Inliningtyping (Good instr_regs good_congr plt_ple)
open CompCert4Lean.Backend.CminorSeltyping
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-! ## The invariant -/

section Inv

variable (cfg : Cfg) (rsig : signature) (H : ident → signature → Prop)

/-- `m` is written in `s`, or pending. -/
def Reach (s : RTLgen.state) (P : node → Prop) (m : node) : Prop :=
  PTree.get m s.st_code ≠ none ∨ P m

structure Inv (s : RTLgen.state) (env : regenv) (P : node → Prop) : Prop where
  good : ∀ n i, PTree.get n s.st_code = some i → Good cfg rsig H env i
  regs : ∀ n i, PTree.get n s.st_code = some i → ∀ r, r ∈ instr_regs i → Plt r s.st_nextreg
  succ : ∀ n i, PTree.get n s.st_code = some i → ∀ m, m ∈ successors_instr i → Reach s P m

/-- The mapping's registers are typed by `venv` and `le`, and are below `b`. -/
structure MapOK (venv : ident → typ) (env : regenv) (le : List typ) (map : mapping)
    (b : positive) : Prop where
  vars : ∀ id r, PTree.get id map.map_vars = some r → env r = venv id ∧ Plt r b
  lets : ∀ (n : Nat) r, map.map_letvars[n]? = some r → (∃ t, le[n]? = some t ∧ env r = t) ∧ Plt r b

end Inv

section Basic

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}

theorem incr_get {s s' : RTLgen.state} (inc : state_incr s s') {m : node} {i : instruction}
    (h : PTree.get m s.st_code = some i) : PTree.get m s'.st_code = some i := by
  cases inc with
  | state_incr_intro _ _ hc =>
      rcases hc m with h0 | h0
      · rw [h] at h0; cases h0
      · rw [h0, h]

theorem incr_reach {s s' : RTLgen.state} {P : node → Prop} (inc : state_incr s s') {m : node}
    (h : Reach s P m) : Reach s' P m := by
  rcases h with h | h
  · left
    cases hg : PTree.get m s.st_code with
    | none => exact absurd hg h
    | some i => rw [incr_get inc hg]; simp
  · exact Or.inr h

theorem incr_reg {s s' : RTLgen.state} (inc : state_incr s s') :
    Ple s.st_nextreg s'.st_nextreg := by
  cases inc with
  | state_incr_intro _ h _ => exact h

theorem ple_trans {a b c : positive} (h1 : Ple a b) (h2 : Ple b c) : Ple a c :=
  Nat.le_trans h1 h2

theorem mapok_transport {venv : ident → typ} {env env' : regenv} {le : List typ}
    {map : mapping} {b b' : positive} (h : MapOK venv env le map b)
    (hag : ∀ r, Plt r b → env' r = env r) (hb : Ple b b') : MapOK venv env' le map b' := by
  refine ⟨fun id r hr => ?_, fun n r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := h.vars id r hr
    exact ⟨(hag r h2).trans h1, plt_ple h2 hb⟩
  · obtain ⟨⟨t, ht, h1⟩, h2⟩ := h.lets n r hr
    exact ⟨⟨t, ht, (hag r h2).trans h1⟩, plt_ple h2 hb⟩

theorem inv_extend {s : RTLgen.state} {env env' : regenv} {P : node → Prop}
    (h : Inv cfg rsig H s env P) (hag : ∀ r, Plt r s.st_nextreg → env' r = env r) :
    Inv cfg rsig H s env' P :=
  ⟨fun n i hi => good_congr (h.good n i hi) (fun r hr => hag r (h.regs n i hi r hr)),
    h.regs, h.succ⟩

/-- Writing `i` at an empty node keeps the invariant. -/
theorem inv_write {s s' : RTLgen.state} {env : regenv} {P : node → Prop} {n : node}
    {i : instruction} (h : Inv cfg rsig H s env P)
    (hcode : s'.st_code = PTree.set n i s.st_code) (hreg : s'.st_nextreg = s.st_nextreg)
    (hempty : PTree.get n s.st_code = none)
    (hg : Good cfg rsig H env i) (hr : ∀ r, r ∈ instr_regs i → Plt r s.st_nextreg)
    (hs : ∀ m, m ∈ successors_instr i → Reach s P m) :
    Inv cfg rsig H s' env P ∧ PTree.get n s'.st_code = some i ∧
      (∀ m j, PTree.get m s.st_code = some j → PTree.get m s'.st_code = some j) := by
  have hget : ∀ m j, PTree.get m s'.st_code = some j →
      (m = n ∧ j = i) ∨ PTree.get m s.st_code = some j := by
    intro m j hj
    rw [hcode, PTree.gsspec_proof m n i s.st_code] at hj
    cases hp : peq m n with
    | left he => rw [hp] at hj; cases hj; exact Or.inl ⟨he, rfl⟩
    | right _ => rw [hp] at hj; exact Or.inr hj
  have hold : ∀ m j, PTree.get m s.st_code = some j → PTree.get m s'.st_code = some j := by
    intro m j hj
    rw [hcode, PTree.gsspec_proof m n i s.st_code]
    cases hp : peq m n with
    | left he => subst he; rw [hempty] at hj; cases hj
    | right _ => exact hj
  have hreach : ∀ m, Reach s P m → Reach s' P m := by
    rintro m (hm | hm)
    · left
      cases hg' : PTree.get m s.st_code with
      | none => exact absurd hg' hm
      | some j => rw [hold m j hg']; simp
    · exact Or.inr hm
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hold⟩
  · intro m j hj
    rcases hget m j hj with ⟨-, rfl⟩ | hj
    · exact hg
    · exact h.good m j hj
  · intro m j hj
    rw [hreg]
    rcases hget m j hj with ⟨-, rfl⟩ | hj
    · exact hr
    · exact h.regs m j hj
  · intro m j hj m' hm'
    rcases hget m j hj with ⟨-, rfl⟩ | hj
    · exact hreach m' (hs m' hm')
    · exact hreach m' (h.succ m j hj m' hm')
  · rw [hcode, PTree.gsspec_proof n n i s.st_code]
    cases hp : peq n n with
    | left _ => rfl
    | right hne => exact absurd rfl hne

theorem bind_inv {A B : Type} {f : RTLgen.mon A} {g : A → RTLgen.mon B} {s s' : RTLgen.state}
    {v : B} {i : state_incr s s'} (h : RTLgen.bind f g s = .OK v s' i) :
    ∃ (a : A) (s1 : RTLgen.state) (i1 : state_incr s s1) (i2 : state_incr s1 s'),
      f s = .OK a s1 i1 ∧ g a s1 = .OK v s' i2 := by
  cases hf : f s with
  | Error msg => simp [RTLgen.bind, hf] at h
  | OK a s1 i1 =>
      cases hg : g a s1 with
      | Error msg => simp [RTLgen.bind, hf, hg] at h
      | OK b s2 i2 =>
          simp [RTLgen.bind, hf, hg] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨a, s1, i1, i2, rfl, hg⟩

theorem add_instr_inv {s s' : RTLgen.state} {env : regenv} {P : node → Prop} {n : node}
    {i : instruction} {inc : state_incr s s'} (hadd : add_instr i s = .OK n s' inc)
    (h : Inv cfg rsig H s env P) (hg : Good cfg rsig H env i)
    (hr : ∀ r, r ∈ instr_regs i → Plt r s.st_nextreg)
    (hs : ∀ m, m ∈ successors_instr i → Reach s P m) :
    Inv cfg rsig H s' env P ∧ PTree.get n s'.st_code = some i ∧
      s'.st_nextreg = s.st_nextreg := by
  have hc : s'.st_code = PTree.set s.st_nextnode i s.st_code ∧
      s'.st_nextreg = s.st_nextreg ∧ n = s.st_nextnode := by
    simp only [add_instr] at hadd
    cases hadd
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc1, hc2, rfl⟩ := hc
  have hempty : PTree.get s.st_nextnode s.st_code = none := by
    rcases s.st_wf s.st_nextnode with hlt | hn
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact hn
  obtain ⟨h1, h2, -⟩ := inv_write h hc1 hc2 hempty hg hr hs
  exact ⟨h1, h2, hc2⟩

theorem new_reg_inv {s s' : RTLgen.state} {r : reg} {inc : state_incr s s'}
    (hn : new_reg s = .OK r s' inc) :
    r = s.st_nextreg ∧ s'.st_code = s.st_code ∧
      s'.st_nextreg = PArith.BinPos.Pos.succ s.st_nextreg := by
  simp only [new_reg] at hn
  cases hn
  exact ⟨rfl, rfl, rfl⟩

theorem plt_succ (p : positive) : Plt p (PArith.BinPos.Pos.succ p) := Plt_succ p

/-- The register typing with fresh register `r` given type `t`. -/
def tset (env : regenv) (r : reg) (t : typ) : regenv := fun x => if x = r then t else env x

theorem tset_below {env : regenv} {r x : reg} {t : typ} (hx : Plt x r) : tset env r t x = env x := by
  unfold tset
  have : x ≠ r := by intro he; subst he; exact Nat.lt_irrefl _ hx
  simp [this]

theorem tset_same (env : regenv) (r : reg) (t : typ) : tset env r t r = t := by
  simp [tset]

theorem inv_regs_mono {s s' : RTLgen.state} {env : regenv} {P : node → Prop}
    (h : Inv cfg rsig H s env P) (hc : s'.st_code = s.st_code)
    (hr : Ple s.st_nextreg s'.st_nextreg) : Inv cfg rsig H s' env P := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i hi; rw [hc] at hi; exact h.good n i hi
  · intro n i hi r hrr; rw [hc] at hi; exact plt_ple (h.regs n i hi r hrr) hr
  · intro n i hi m hm
    rw [hc] at hi
    rcases h.succ n i hi m hm with h1 | h1
    · left; rw [hc]; exact h1
    · exact Or.inr h1

end Basic

/-! ## Register allocation for expressions -/

section Alloc

variable {venv : ident → typ} {H : ident → signature → Prop}

theorem ret_inv {A : Type} {x y : A} {s s' : RTLgen.state} {inc : state_incr s s'}
    (h : RTLgen.ret x s = .OK y s' inc) : y = x ∧ s' = s := by
  simp only [RTLgen.ret] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem find_var_inv {map : mapping} {id : ident} {s s' : RTLgen.state} {r : reg}
    {inc : state_incr s s'} (h : find_var map id s = .OK r s' inc) :
    PTree.get id map.map_vars = some r ∧ s' = s := by
  unfold find_var at h
  cases hg : PTree.get id map.map_vars with
  | none => simp only [hg] at h; simp [RTLgen.error] at h
  | some r' =>
      simp only [hg] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact ⟨rfl, rfl⟩

theorem find_letvar_inv {map : mapping} {n : Nat} {s s' : RTLgen.state} {r : reg}
    {inc : state_incr s s'} (h : find_letvar map n s = .OK r s' inc) :
    map.map_letvars[n]? = some r ∧ s' = s := by
  unfold find_letvar at h
  cases hg : map.map_letvars[n]? with
  | none => simp only [hg] at h; simp [RTLgen.error] at h
  | some r' =>
      simp only [hg] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact ⟨rfl, rfl⟩

/-- What allocating a register for an expression of type `t` gives. -/
def AllocOK (env : regenv) (s s1 : RTLgen.state) (r : reg) (t : typ) : Prop :=
  ∃ env1 : regenv, (∀ x, Plt x s.st_nextreg → env1 x = env x) ∧ env1 r = t ∧
    Plt r s1.st_nextreg ∧ s1.st_code = s.st_code ∧ Ple s.st_nextreg s1.st_nextreg

theorem alloc_reg_ok {le : List typ} {a : CminorSel.expr} {t : typ} {map : mapping}
    {env : regenv} {s s1 : RTLgen.state} {r : reg} {inc : state_incr s s1}
    (hwt : wt_expr venv H le a t) (h : alloc_reg map a s = .OK r s1 inc)
    (hm : MapOK venv env le map s.st_nextreg) : AllocOK env s s1 r t := by
  have hfresh : new_reg s = .OK r s1 inc → AllocOK env s s1 r t := by
    intro hn
    obtain ⟨rfl, hc, hr⟩ := new_reg_inv hn
    refine ⟨tset env s.st_nextreg t, fun x hx => tset_below hx, tset_same _ _ _, ?_, hc, ?_⟩
    · rw [hr]; exact plt_succ _
    · rw [hr]; exact Nat.le_of_lt (plt_succ _)
  cases a with
  | Evar id =>
      obtain ⟨hr, rfl⟩ := find_var_inv h
      cases hwt
      obtain ⟨h1, h2⟩ := hm.vars id r hr
      exact ⟨env, fun _ _ => rfl, h1, h2, rfl, Nat.le_refl _⟩
  | Eletvar n =>
      obtain ⟨hr, rfl⟩ := find_letvar_inv h
      cases hwt with
      | wt_Eletvar _ _ _ ht =>
          obtain ⟨⟨t', ht', h1⟩, h2⟩ := hm.lets n r hr
          rw [ht] at ht'; cases ht'
          exact ⟨env, fun _ _ => rfl, h1, h2, rfl, Nat.le_refl _⟩
  | Eop _ _ => exact hfresh h
  | Eload _ _ _ => exact hfresh h
  | Econdition _ _ _ => exact hfresh h
  | Elet _ _ => exact hfresh h
  | Ebuiltin _ _ => exact hfresh h
  | Eexternal _ _ _ => exact hfresh h

theorem alloc_regs_ok {le : List typ} {map : mapping} :
    ∀ {al : CminorSel.exprlist} {tl : List typ} {env : regenv} {s s1 : RTLgen.state}
      {rl : List reg} {inc : state_incr s s1},
      wt_exprlist venv H le al tl → alloc_regs map al s = .OK rl s1 inc →
      MapOK venv env le map s.st_nextreg →
      ∃ env1 : regenv, (∀ x, Plt x s.st_nextreg → env1 x = env x) ∧ rl.map env1 = tl ∧
        (∀ r, r ∈ rl → Plt r s1.st_nextreg) ∧ s1.st_code = s.st_code ∧
        Ple s.st_nextreg s1.st_nextreg
  | .Enil, tl, env, s, s1, rl, inc, hwt, h, _ => by
      cases hwt
      simp only [alloc_regs] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact ⟨env, fun _ _ => rfl, rfl, (fun _ h => by cases h), rfl, Nat.le_refl _⟩
  | .Econs a bl, tl, env, s, s1, rl, inc, hwt, h, hm => by
      cases hwt with
      | wt_Econs _ _ _ t tl' ha hbl =>
      simp only [alloc_regs] at h
      obtain ⟨r, s2, i2, _, h1, h⟩ := bind_inv h
      obtain ⟨rl', s3, i3, _, h2, h⟩ := bind_inv h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      obtain ⟨env1, hag1, hr1, hlt1, hc1, hple1⟩ := alloc_reg_ok ha h1 hm
      obtain ⟨env2, hag2, hr2, hlt2, hc2, hple2⟩ :=
        alloc_regs_ok hbl h2 (mapok_transport hm hag1 hple1)
      refine ⟨env2, fun x hx => (hag2 x (plt_ple hx hple1)).trans (hag1 x hx), ?_, ?_,
        hc2.trans hc1, ple_trans hple1 hple2⟩
      · show env2 r :: rl'.map env2 = t :: tl'
        rw [hag2 r hlt1, hr1, hr2]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact plt_ple hlt1 hple2
        · exact hlt2 x hx

end Alloc

end CompCert4Lean.Backend.RTLgentyping
