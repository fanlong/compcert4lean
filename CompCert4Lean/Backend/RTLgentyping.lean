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

/-! ## Expressions -/

section Expr

variable {cfg : Cfg} {rsig : signature} {venv : ident → typ} {H : ident → signature → Prop}

/-- The outcome of translating an expression from `s` to `s'`, ending at `n`. -/
def Res (cfg : Cfg) (rsig : signature) (H : ident → signature → Prop) (env : regenv)
    (s s' : RTLgen.state) (P : node → Prop) (n : node) : Prop :=
  ∃ env' : regenv, Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
    Reach s' P n ∧ Ple s.st_nextreg s'.st_nextreg

theorem res_trans {env env1 : regenv} {s s1 s' : RTLgen.state} {P : node → Prop} {n : node}
    (hag1 : ∀ r, Plt r s.st_nextreg → env1 r = env r) (hple1 : Ple s.st_nextreg s1.st_nextreg)
    (h : Res cfg rsig H env1 s1 s' P n) : Res cfg rsig H env s s' P n := by
  obtain ⟨env', h1, h2, h3, h4⟩ := h
  exact ⟨env', h1, fun r hr => (h2 r (plt_ple hr hple1)).trans (hag1 r hr), h3,
    ple_trans hple1 h4⟩

theorem mapok_letvar {env : regenv} {le : List typ} {map : mapping} {b : positive} {r : reg}
    {t : typ} {b' : positive} (h : MapOK venv env le map b) (hr : env r = t) (hlt : Plt r b')
    (hb : Ple b b') : MapOK venv env (t :: le) (add_letvar map r) b' := by
  refine ⟨fun id r' hr' => ?_, fun n r' hr' => ?_⟩
  · obtain ⟨h1, h2⟩ := h.vars id r' hr'
    exact ⟨h1, plt_ple h2 hb⟩
  · cases n with
    | zero =>
        simp only [add_letvar, List.getElem?_cons_zero, Option.some.injEq] at hr'
        subst hr'
        exact ⟨⟨t, rfl, hr⟩, hlt⟩
    | succ n =>
        simp only [add_letvar, List.getElem?_cons_succ] at hr'
        obtain ⟨⟨t', ht', h1⟩, h2⟩ := h.lets n r' hr'
        exact ⟨⟨t', by simpa using ht', h1⟩, plt_ple h2 hb⟩

theorem move_good {env : regenv} {src dst : reg} {succ : node} (h : env dst = env src) :
    Good cfg rsig H env (Iop Omove [src] dst succ) := by
  refine ⟨⟨fun _ _ _ _ _ _ heq => (by cases heq), fun _ _ _ _ heq => (by cases heq),
    fun _ hid => (by simp [addr_globals, globals_operation] at hid)⟩, ?_⟩
  intro g _ hs
  exact wt_Iopmove src dst succ h (hs succ (by simp [successors_instr]))

theorem add_move_ok {env : regenv} {P : node → Prop} {rs rd : reg} {nd n : node}
    {s s' : RTLgen.state} {inc : state_incr s s'} (h : add_move rs rd nd s = .OK n s' inc)
    (hinv : Inv cfg rsig H s env P) (hty : env rd = env rs) (hrs : Plt rs s.st_nextreg)
    (hrd : Plt rd s.st_nextreg) (hnd : Reach s P nd) : Res cfg rsig H env s s' P n := by
  unfold add_move at h
  split at h
  · obtain ⟨rfl, rfl⟩ := ret_inv h
    exact ⟨env, hinv, fun _ _ => rfl, hnd, Nat.le_refl _⟩
  · obtain ⟨h1, h2, h3⟩ := add_instr_inv h hinv (move_good hty)
      (fun r hr => by
        simp [instr_regs, instr_uses, instr_defs] at hr
        rcases hr with rfl | rfl <;> assumption)
      (fun m hm => by simp [successors_instr] at hm; subst hm; exact hnd)
    exact ⟨env, h1, fun _ _ => rfl, Or.inl (by rw [h2]; simp), by rw [h3]; exact Nat.le_refl _⟩

/-- Emitting one instruction, then translating its arguments. -/
theorem emit_ok {env env1 : regenv} {P : node → Prop} {i : instruction} {n0 : node}
    {s s1 s2 : RTLgen.state} {i2 : state_incr s1 s2}
    (hag1 : ∀ r, Plt r s.st_nextreg → env1 r = env r) (hple1 : Ple s.st_nextreg s1.st_nextreg)
    (hinv1 : Inv cfg rsig H s1 env1 P)
    (hadd : add_instr i s1 = .OK n0 s2 i2) (hg : Good cfg rsig H env1 i)
    (hr : ∀ r, r ∈ instr_regs i → Plt r s1.st_nextreg)
    (hs : ∀ m, m ∈ successors_instr i → Reach s1 P m) :
    Inv cfg rsig H s2 env1 P ∧ Reach s2 P n0 ∧ s2.st_nextreg = s1.st_nextreg := by
  obtain ⟨h1, h2, h3⟩ := add_instr_inv hadd hinv1 hg hr hs
  exact ⟨h1, Or.inl (by rw [h2]; simp), h3⟩

theorem noaddr_call {i : instruction} (hc : ∀ sg ros args res s, i ≠ Icall sg ros args res s)
    (ht : ∀ sg ros args, i ≠ Itailcall sg ros args)
    (hn : ∀ id, id ∈ addr_globals i → ∀ sg, ¬ H id sg) : InstrAgrees H i :=
  ⟨fun sg _ args res s _ heq => absurd heq (hc sg _ args res s),
    fun sg _ args _ heq => absurd heq (ht sg _ args), hn⟩

theorem params_ba : ∀ rl : List reg, params_of_builtin_args (rl.map (BA (A := reg))) = rl
  | [] => rfl
  | x :: xs => by
      have := params_ba xs
      simp only [params_of_builtin_args, List.map, List.foldr, params_of_builtin_arg] at this ⊢
      rw [this]; rfl

theorem globals_ba : ∀ rl : List reg, globals_of_builtin_args (rl.map (BA (A := reg))) = []
  | [] => rfl
  | x :: xs => by
      have := globals_ba xs
      simp only [globals_of_builtin_args, List.map, List.foldr, globals_of_builtin_arg] at this ⊢
      rw [this]; rfl

mutual

theorem expr_ok : ∀ (a : CminorSel.expr) {le : List typ} {t : typ} {map : mapping} {rd : reg}
    {nd n : node} {s s' : RTLgen.state} {inc : state_incr s s'} {env : regenv}
    {P : node → Prop},
    wt_expr venv H le a t → transl_expr map a rd nd s = .OK n s' inc →
    Inv cfg rsig H s env P → MapOK venv env le map s.st_nextreg → env rd = t →
    Plt rd s.st_nextreg → Reach s P nd → Res cfg rsig H env s s' P n
  | .Evar v, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty, hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨r, s1, i1, i2, h1, h2⟩ := bind_inv h
      obtain ⟨hr, rfl⟩ := find_var_inv h1
      cases hwt
      obtain ⟨hr1, hr2⟩ := hm.vars v r hr
      exact add_move_ok h2 hinv (hty.trans hr1.symm) hr2 hrd hnd
  | .Eletvar k, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty, hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨r, s1, i1, i2, h1, h2⟩ := bind_inv h
      obtain ⟨hr, rfl⟩ := find_letvar_inv h1
      cases hwt with
      | wt_Eletvar _ _ _ hk =>
          obtain ⟨⟨t', ht', hr1⟩, hr2⟩ := hm.lets k r hr
          rw [hk] at ht'; cases ht'
          exact add_move_ok h2 hinv (hty.trans hr1.symm) hr2 hrd hnd
  | .Eop op al, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty, hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n0, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_Eopmove _ a _ ha =>
          have hal : wt_exprlist venv H le (.Econs a .Enil) [t] :=
            .wt_Econs _ _ _ _ _ ha (.wt_Enil _)
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          match rl, hmap1, hlt1, h2, h3 with
          | [r1], hmap1, hlt1, h2, h3 =>
            have hr1 : env1 r1 = t := List.cons.inj hmap1 |>.1
            obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h2
              (move_good ((hag1 rd hrd).trans (hty.trans hr1.symm)))
              (fun r hr => by
                simp [instr_regs, instr_uses, instr_defs] at hr
                rcases hr with rfl | rfl
                · exact hlt1 _ (by simp)
                · exact plt_ple hrd hple1)
              (fun m hm' => by
                simp [successors_instr] at hm'; subst hm'
                exact incr_reach i1 hnd)
            refine res_trans hag1 hple1 ?_
            refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
            exact exprlist_ok _ hal h3 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
              hmap1 (fun r hr => by rw [hreg2]; exact hlt1 r hr) hreach2
      | wt_Eop _ _ _ hop hno hal =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h2
            ⟨noaddr_call (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
                (fun id hid => hno id hid),
              fun g _ hs => wt_Iop op rl rd nd hop hmap1 ((hag1 rd hrd).trans hty)
                (hs nd (by simp [successors_instr]))⟩
            (fun r hr => by
              simp [instr_regs, instr_uses, instr_defs] at hr
              rcases hr with hr | rfl
              · exact hlt1 _ hr
              · exact plt_ple hrd hple1)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact incr_reach i1 hnd)
          refine res_trans hag1 hple1 ?_
          refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
          exact exprlist_ok _ hal h3 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
            hmap1 (fun r hr => by rw [hreg2]; exact hlt1 r hr) hreach2
  | .Eload chunk addr al, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty,
      hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n0, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_Eload _ _ _ _ hno hal =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h2
            ⟨noaddr_call (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
                (fun id hid => hno id hid),
              fun g _ hs => wt_Iload chunk addr rl rd nd hmap1 ((hag1 rd hrd).trans hty)
                (hs nd (by simp [successors_instr]))⟩
            (fun r hr => by
              simp [instr_regs, instr_uses, instr_defs] at hr
              rcases hr with hr | rfl
              · exact hlt1 _ hr
              · exact plt_ple hrd hple1)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact incr_reach i1 hnd)
          refine res_trans hag1 hple1 ?_
          refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
          exact exprlist_ok _ hal h3 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
            hmap1 (fun r hr => by rw [hreg2]; exact hlt1 r hr) hreach2
  | .Ebuiltin ef al, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty,
      hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n0, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_Ebuiltin _ _ _ hal =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          have hba : List.map (type_of_builtin_arg env1) (rl.map BA) = rl.map env1 := by
            rw [List.map_map]; rfl
          have hpar := params_ba rl
          have hglob := globals_ba rl
          obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h2
            ⟨noaddr_call (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
                (fun id hid => by simp [addr_globals, hglob] at hid),
              fun g _ hs => wt_Ibuiltin ef (rl.map BA) (BR rd) nd
                (by cases ef <;> first | trivial | (show List.map _ _ = _; rw [hba]; exact hmap1))
                ((hag1 rd hrd).trans hty)
                (hs nd (by simp [successors_instr]))⟩
            (fun r hr => by
              simp only [instr_regs, instr_uses, instr_defs, hpar, List.mem_append,
                List.mem_singleton] at hr
              rcases hr with hr | rfl
              · exact hlt1 _ hr
              · exact plt_ple hrd hple1)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact incr_reach i1 hnd)
          refine res_trans hag1 hple1 ?_
          refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
          exact exprlist_ok _ hal h3 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
            hmap1 (fun r hr => by rw [hreg2]; exact hlt1 r hr) hreach2
  | .Eexternal id sg al, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty,
      hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n0, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_Eexternal _ _ _ _ hsig hal =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h2
            ⟨⟨(fun sg0 id0 args0 res0 s0 sg' heq hh => by
                cases heq; exact hsig sg' hh),
              (fun _ _ _ _ he => by cases he),
              (fun _ hid => by simp [addr_globals] at hid)⟩,
              fun g _ hs => wt_Icall sg (.inr id) rl rd nd trivial hmap1 ((hag1 rd hrd).trans hty)
                (hs nd (by simp [successors_instr]))⟩
            (fun r hr => by
              simp [instr_regs, instr_uses, instr_defs] at hr
              rcases hr with hr | rfl
              · exact hlt1 _ hr
              · exact plt_ple hrd hple1)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact incr_reach i1 hnd)
          refine res_trans hag1 hple1 ?_
          refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
          exact exprlist_ok _ hal h3 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
            hmap1 (fun r hr => by rw [hreg2]; exact hlt1 r hr) hreach2
  | .Econdition c a b, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty,
      hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨nf, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨nt, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_Econdition _ _ _ _ _ hc ha hb =>
          obtain ⟨env1, hinv1, hag1, hr1, hple1⟩ := expr_ok b hb h1 hinv hm hty hrd hnd
          refine res_trans hag1 hple1 ?_
          obtain ⟨env2, hinv2, hag2, hr2, hple2⟩ := expr_ok a ha h2 hinv1
            (mapok_transport hm hag1 hple1) ((hag1 rd hrd).trans hty) (plt_ple hrd hple1)
            (incr_reach i1 hnd)
          refine res_trans hag2 hple2 ?_
          exact cond_ok c hc h3 hinv2 (mapok_transport (mapok_transport hm hag1 hple1) hag2 hple2)
            hr2 (incr_reach i2 hr1)
  | .Elet b c, le, t, map, rd, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty, hrd, hnd => by
      simp only [transl_expr] at h
      obtain ⟨r, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨nc, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_Elet _ _ _ t1 _ hb hc =>
          obtain ⟨rfl, hc1, hr1⟩ := new_reg_inv h1
          let env1 := tset env s.st_nextreg t1
          have hag1 : ∀ x, Plt x s.st_nextreg → env1 x = env x := fun x hx => tset_below hx
          have hple1 : Ple s.st_nextreg s1.st_nextreg := by
            rw [hr1]; exact Nat.le_of_lt (plt_succ _)
          have hlt1 : Plt s.st_nextreg s1.st_nextreg := by rw [hr1]; exact plt_succ _
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          have hnd1 : Reach s1 P nd := by
            rcases hnd with h0 | h0
            · left; rw [hc1]; exact h0
            · exact Or.inr h0
          refine res_trans hag1 hple1 ?_
          obtain ⟨env2, hinv2, hag2, hr2, hple2⟩ := expr_ok c hc h2 hinv1
            (mapok_letvar (mapok_transport hm hag1 (Nat.le_refl _)) (tset_same _ _ _) hlt1 hple1)
            ((hag1 rd hrd).trans hty) (plt_ple hrd hple1) hnd1
          refine res_trans hag2 hple2 ?_
          exact expr_ok b hb h3 hinv2 (mapok_transport (mapok_transport hm hag1 hple1) hag2 hple2)
            ((hag2 _ hlt1).trans (tset_same _ _ _)) (plt_ple hlt1 hple2) hr2

theorem exprlist_ok : ∀ (al : CminorSel.exprlist) {le : List typ} {tl : List typ}
    {map : mapping} {rl : List reg} {nd n : node} {s s' : RTLgen.state}
    {inc : state_incr s s'} {env : regenv} {P : node → Prop},
    wt_exprlist venv H le al tl → transl_exprlist map al rl nd s = .OK n s' inc →
    Inv cfg rsig H s env P → MapOK venv env le map s.st_nextreg → rl.map env = tl →
    (∀ r, r ∈ rl → Plt r s.st_nextreg) → Reach s P nd → Res cfg rsig H env s s' P n
  | .Enil, le, tl, map, rl, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty, hrl, hnd => by
      cases rl with
      | nil =>
          simp only [transl_exprlist] at h
          obtain ⟨rfl, rfl⟩ := ret_inv h
          exact ⟨env, hinv, fun _ _ => rfl, hnd, Nat.le_refl _⟩
      | cons r rs => simp [transl_exprlist, RTLgen.error] at h
  | .Econs b bs, le, tl, map, rl, nd, n, s, s', inc, env, P, hwt, h, hinv, hm, hty, hrl,
      hnd => by
      cases rl with
      | nil => simp [transl_exprlist, RTLgen.error] at h
      | cons r rs =>
          simp only [transl_exprlist] at h
          obtain ⟨no, s1, i1, _, h1, h2⟩ := bind_inv h
          cases hwt with
          | wt_Econs _ _ _ t tl' hb hbs =>
              have hty' := List.cons.inj (show env r :: rs.map env = t :: tl' from hty)
              obtain ⟨env1, hinv1, hag1, hr1, hple1⟩ := exprlist_ok bs hbs h1 hinv hm hty'.2
                (fun x hx => hrl x (List.mem_cons_of_mem _ hx)) hnd
              have hr : Plt r s.st_nextreg := hrl r (List.mem_cons_self ..)
              refine res_trans hag1 hple1 ?_
              exact expr_ok b hb h2 hinv1 (mapok_transport hm hag1 hple1)
                ((hag1 r hr).trans hty'.1) (plt_ple hr hple1) hr1

theorem cond_ok : ∀ (c : CminorSel.condexpr) {le : List typ} {map : mapping}
    {ntrue nfalse n : node} {s s' : RTLgen.state} {inc : state_incr s s'} {env : regenv}
    {P : node → Prop},
    wt_condexpr venv H le c → transl_condexpr map c ntrue nfalse s = .OK n s' inc →
    Inv cfg rsig H s env P → MapOK venv env le map s.st_nextreg →
    Reach s P ntrue → Reach s P nfalse → Res cfg rsig H env s s' P n
  | .CEcond cond al, le, map, ntrue, nfalse, n, s, s', inc, env, P, hwt, h, hinv, hm, ht,
      hf => by
      simp only [transl_condexpr] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n0, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_CEcond _ _ _ hal =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h2
            ⟨noaddr_call (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
                (fun id hid => by simp [addr_globals] at hid),
              fun g _ hs => wt_Icond cond rl ntrue nfalse hmap1
                (hs ntrue (by simp [successors_instr])) (hs nfalse (by simp [successors_instr]))⟩
            (fun r hr => by
              simp [instr_regs, instr_uses, instr_defs] at hr
              exact hlt1 _ hr)
            (fun m hm' => by
              simp [successors_instr] at hm'
              rcases hm' with rfl | rfl
              · exact incr_reach i1 ht
              · exact incr_reach i1 hf)
          refine res_trans hag1 hple1 ?_
          refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
          exact exprlist_ok _ hal h3 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
            hmap1 (fun r hr => by rw [hreg2]; exact hlt1 r hr) hreach2
  | .CEcondition a b c, le, map, ntrue, nfalse, n, s, s', inc, env, P, hwt, h, hinv, hm, ht,
      hf => by
      simp only [transl_condexpr] at h
      obtain ⟨nc, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨nb, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_CEcondition _ _ _ _ ha hb hc =>
          obtain ⟨env1, hinv1, hag1, hr1, hple1⟩ := cond_ok c hc h1 hinv hm ht hf
          refine res_trans hag1 hple1 ?_
          obtain ⟨env2, hinv2, hag2, hr2, hple2⟩ := cond_ok b hb h2 hinv1
            (mapok_transport hm hag1 hple1) (incr_reach i1 ht) (incr_reach i1 hf)
          refine res_trans hag2 hple2 ?_
          exact cond_ok a ha h3 hinv2 (mapok_transport (mapok_transport hm hag1 hple1) hag2 hple2)
            hr2 (incr_reach i2 hr1)
  | .CElet b c, le, map, ntrue, nfalse, n, s, s', inc, env, P, hwt, h, hinv, hm, ht, hf => by
      simp only [transl_condexpr] at h
      obtain ⟨r, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨nc, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_CElet _ _ _ t1 hb hc =>
          obtain ⟨rfl, hc1, hr1⟩ := new_reg_inv h1
          let env1 := tset env s.st_nextreg t1
          have hag1 : ∀ x, Plt x s.st_nextreg → env1 x = env x := fun x hx => tset_below hx
          have hple1 : Ple s.st_nextreg s1.st_nextreg := by
            rw [hr1]; exact Nat.le_of_lt (plt_succ _)
          have hlt1 : Plt s.st_nextreg s1.st_nextreg := by rw [hr1]; exact plt_succ _
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          have hre : ∀ m, Reach s P m → Reach s1 P m := by
            rintro m (h0 | h0)
            · left; rw [hc1]; exact h0
            · exact Or.inr h0
          refine res_trans hag1 hple1 ?_
          obtain ⟨env2, hinv2, hag2, hr2, hple2⟩ := cond_ok c hc h2 hinv1
            (mapok_letvar (mapok_transport hm hag1 (Nat.le_refl _)) (tset_same _ _ _) hlt1 hple1) (hre _ ht) (hre _ hf)
          refine res_trans hag2 hple2 ?_
          exact expr_ok b hb h3 hinv2 (mapok_transport (mapok_transport hm hag1 hple1) hag2 hple2)
            ((hag2 _ hlt1).trans (tset_same _ _ _)) (plt_ple hlt1 hple2) hr2

end

end Expr

/-! ## Builtin arguments -/

section Builtin

variable {venv : ident → typ} {H : ident → signature → Prop}

theorem wt_exprlist_append {le : List typ} :
    ∀ {l1 l2 : List CminorSel.expr} {t1 t2 : List typ},
      wt_exprlist venv H le (exprlist_of_expr_list l1) t1 →
      wt_exprlist venv H le (exprlist_of_expr_list l2) t2 →
      wt_exprlist venv H le (exprlist_of_expr_list (l1 ++ l2)) (t1 ++ t2)
  | [], l2, t1, t2, h1, h2 => by
      cases h1; exact h2
  | a :: l1, l2, t1, t2, h1, h2 => by
      cases h1 with
      | wt_Econs _ _ _ t tl ha hl =>
          exact .wt_Econs _ _ _ _ _ ha (wt_exprlist_append hl h2)

/-- What converting a typed builtin argument gives. -/
def ConvOK (a : builtin_arg CminorSel.expr) (t : typ) (tl : List typ) : Prop :=
  ∀ (env : regenv) (rl rest : List reg), rl.map env = tl →
    type_of_builtin_arg env (convert_builtin_arg a (rl ++ rest)).1 = t ∧
    (convert_builtin_arg a (rl ++ rest)).2 = rest ∧
    params_of_builtin_arg (convert_builtin_arg a (rl ++ rest)).1 = rl ∧
    globals_of_builtin_arg (convert_builtin_arg a (rl ++ rest)).1 = globals_of_builtin_arg a

theorem split_map (env : reg → typ) :
    ∀ {rl : List reg} {tl1 tl2 : List typ}, rl.map env = tl1 ++ tl2 →
      (rl.take tl1.length).map env = tl1 ∧ (rl.drop tl1.length).map env = tl2
  | rl, [], tl2, h => by simpa using h
  | [], t :: tl1, tl2, h => by cases h
  | r :: rs, t :: tl1, tl2, h => by
      have h' := List.cons.inj (show env r :: rs.map env = t :: (tl1 ++ tl2) from h)
      obtain ⟨h1, h2⟩ := split_map env h'.2
      exact ⟨by simp [h'.1, h1], by simpa using h2⟩

theorem map_eq_nil {env : regenv} {rl : List reg} (h : rl.map env = []) : rl = [] := by
  cases rl with
  | nil => rfl
  | cons _ _ => cases h

theorem conv_ok {a : builtin_arg CminorSel.expr} {t : typ} (h : wt_barg venv H a t) :
    ∃ tl, wt_exprlist venv H [] (exprlist_of_expr_list (params_of_builtin_arg a)) tl ∧
      ConvOK a t tl := by
  induction h with
  | wt_BA e t he =>
      refine ⟨[t], .wt_Econs _ _ _ _ _ he (.wt_Enil _), ?_⟩
      intro env rl rest hrl
      match rl, hrl with
      | [r], hrl =>
          have hr : env r = t := (List.cons.inj (show env r :: [] = t :: [] from hrl)).1
          simp [convert_builtin_arg, type_of_builtin_arg, params_of_builtin_arg,
            globals_of_builtin_arg, hr]
  | wt_BA_splitlong hi lo t1 t2 _ _ ih1 ih2 =>
      obtain ⟨tl1, hw1, hc1⟩ := ih1
      obtain ⟨tl2, hw2, hc2⟩ := ih2
      refine ⟨tl1 ++ tl2, wt_exprlist_append hw1 hw2, ?_⟩
      intro env rl rest hrl
      have hlen := split_map env hrl
      obtain ⟨a1, a2, a3, a4⟩ := hc1 env (rl.take tl1.length) (rl.drop tl1.length ++ rest) hlen.1
      obtain ⟨b1, b2, b3, b4⟩ := hc2 env (rl.drop tl1.length) rest hlen.2
      have e : rl ++ rest = rl.take tl1.length ++ (rl.drop tl1.length ++ rest) := by
        rw [← List.append_assoc, List.take_append_drop]
      simp only [convert_builtin_arg, e, a2, b2]
      simp only [type_of_builtin_arg, params_of_builtin_arg, globals_of_builtin_arg, a3, b3,
        a4, b4, List.take_append_drop, and_self]
  | wt_BA_addptr a1 a2 t1 t2 _ _ ih1 ih2 =>
      obtain ⟨tl1, hw1, hc1⟩ := ih1
      obtain ⟨tl2, hw2, hc2⟩ := ih2
      refine ⟨tl1 ++ tl2, wt_exprlist_append hw1 hw2, ?_⟩
      intro env rl rest hrl
      have hlen := split_map env hrl
      obtain ⟨a1, a2, a3, a4⟩ := hc1 env (rl.take tl1.length) (rl.drop tl1.length ++ rest) hlen.1
      obtain ⟨b1, b2, b3, b4⟩ := hc2 env (rl.drop tl1.length) rest hlen.2
      have e : rl ++ rest = rl.take tl1.length ++ (rl.drop tl1.length ++ rest) := by
        rw [← List.append_assoc, List.take_append_drop]
      simp only [convert_builtin_arg, e, a2, b2]
      simp only [type_of_builtin_arg, params_of_builtin_arg, globals_of_builtin_arg, a3, b3,
        a4, b4, List.take_append_drop, and_self]
  | _ =>
      refine ⟨[], .wt_Enil _, ?_⟩
      intro env rl rest hrl
      cases map_eq_nil hrl
      simp [convert_builtin_arg, type_of_builtin_arg, params_of_builtin_arg,
        globals_of_builtin_arg]

theorem convs_ok :
    ∀ {args : List (builtin_arg CminorSel.expr)} {ts : List typ},
      list_forall2 (wt_barg venv H) args ts →
      ∃ tl, wt_exprlist venv H [] (exprlist_of_expr_list (params_of_builtin_args args)) tl ∧
        ∀ (env : regenv) (rl : List reg), rl.map env = tl →
          (convert_builtin_args args rl).map (type_of_builtin_arg env) = ts ∧
          params_of_builtin_args (convert_builtin_args args rl) = rl ∧
          globals_of_builtin_args (convert_builtin_args args rl) = globals_of_builtin_args args
  | [], [], .nil _ => by
      refine ⟨[], .wt_Enil _, ?_⟩
      intro env rl hrl
      cases map_eq_nil hrl
      simp [convert_builtin_args, params_of_builtin_args, globals_of_builtin_args]
  | a :: args, t :: ts, .cons _ _ ha hl => by
      obtain ⟨tl1, hw1, hc1⟩ := conv_ok ha
      obtain ⟨tl2, hw2, hc2⟩ := convs_ok hl
      refine ⟨tl1 ++ tl2, ?_, ?_⟩
      · have : params_of_builtin_args (a :: args) =
            params_of_builtin_arg a ++ params_of_builtin_args args := rfl
        rw [this]; exact wt_exprlist_append hw1 hw2
      · intro env rl hrl
        have hlen := split_map env hrl
        obtain ⟨a1, a2, a3, a4⟩ := hc1 env (rl.take tl1.length) (rl.drop tl1.length) hlen.1
        obtain ⟨b1, b2, b3⟩ := hc2 env (rl.drop tl1.length) hlen.2
        rw [List.take_append_drop] at a1 a2 a3 a4
        simp only [convert_builtin_args, a2, List.map_cons, a1, b1]
        refine ⟨by trivial, ?_, ?_⟩
        · show params_of_builtin_arg _ ++ params_of_builtin_args _ = rl
          rw [a3, b2, List.take_append_drop]
        · show globals_of_builtin_arg _ ++ globals_of_builtin_args _ =
            globals_of_builtin_arg a ++ globals_of_builtin_args args
          rw [a4, b3]

theorem exists_types :
    ∀ {args : List (builtin_arg CminorSel.expr)},
      (∀ a, a ∈ args → ∃ t, wt_barg venv H a t) → ∃ ts, list_forall2 (wt_barg venv H) args ts
  | [], _ => ⟨[], .nil _⟩
  | a :: args, h => by
      obtain ⟨t, ht⟩ := h a (List.mem_cons_self ..)
      obtain ⟨ts, hts⟩ := exists_types (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact ⟨t :: ts, .cons _ _ ht hts⟩

end Builtin

/-! ## Statements -/

section Stmt

variable {cfg : Cfg} {rsig : signature} {venv : ident → typ} {H : ident → signature → Prop}

theorem inv_mono_P {s : RTLgen.state} {env : regenv} {P Q : node → Prop}
    (h : Inv cfg rsig H s env P) (hPQ : ∀ m, P m → Reach s Q m) : Inv cfg rsig H s env Q := by
  refine ⟨h.good, h.regs, fun n i hi m hm => ?_⟩
  rcases h.succ n i hi m hm with h1 | h1
  · exact Or.inl h1
  · exact hPQ m h1

theorem update_instr_inv {n : node} {i : instruction} {s s' : RTLgen.state} {u : Unit}
    {inc : state_incr s s'} (h : update_instr n i s = .OK u s' inc) :
    s'.st_code = PTree.set n i s.st_code ∧ s'.st_nextreg = s.st_nextreg ∧
      PTree.get n s.st_code = none := by
  unfold update_instr at h
  split at h
  · rename_i hlt hempty _ _
    cases h
    exact ⟨rfl, rfl, hempty⟩
  · cases h

theorem reserve_instr_inv {n : node} {s s' : RTLgen.state} {inc : state_incr s s'}
    (h : reserve_instr s = .OK n s' inc) :
    s'.st_code = s.st_code ∧ s'.st_nextreg = s.st_nextreg := by
  simp only [reserve_instr] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem transl_exit_inv {nexits : List node} {k : Nat} {n : node} {s s' : RTLgen.state}
    {inc : state_incr s s'} (h : transl_exit nexits k s = .OK n s' inc) :
    n ∈ nexits ∧ s' = s := by
  unfold transl_exit at h
  cases hg : nexits[k]? with
  | none => simp only [hg] at h; simp [RTLgen.error] at h
  | some ne =>
      simp only [hg] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact ⟨List.mem_of_getElem? hg, rfl⟩

theorem transl_jumptable_inv {nexits : List node} :
    ∀ {tbl : List Nat} {ns : List node} {s s' : RTLgen.state} {inc : state_incr s s'},
      transl_jumptable nexits tbl s = .OK ns s' inc →
      (∀ m, m ∈ ns → m ∈ nexits) ∧ ns.length = tbl.length ∧ s' = s
  | [], ns, s, s', inc, h => by
      simp only [transl_jumptable] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact ⟨(fun _ h => by cases h), rfl, rfl⟩
  | t :: tl, ns, s, s', inc, h => by
      simp only [transl_jumptable] at h
      obtain ⟨n1, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨nl, s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      obtain ⟨hn1, rfl⟩ := transl_exit_inv h1
      obtain ⟨hnl, hlen, rfl⟩ := transl_jumptable_inv h2
      refine ⟨fun m hm => ?_, by simp [hlen], rfl⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hn1
      · exact hnl m hm

theorem llz_aux_eq {A B : Type} :
    ∀ (l1 : List A) (l2 : List B) (acc : Z), l1.length = l2.length →
      list_length_z_aux l1 acc = list_length_z_aux l2 acc
  | [], [], _, _ => rfl
  | _ :: l1, _ :: l2, acc, h => by
      simp only [list_length_z_aux]
      exact llz_aux_eq l1 l2 _ (by simpa using h)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem llz_eq {A B : Type} {l1 : List A} {l2 : List B} (h : l1.length = l2.length) :
    list_length_z l1 = list_length_z l2 := by
  unfold list_length_z; exact llz_aux_eq l1 l2 _ h

theorem reach_of_code {s s' : RTLgen.state} {P : node → Prop} {m : node}
    (hc : s'.st_code = s.st_code) (h : Reach s P m) : Reach s' P m := by
  rcases h with h | h
  · left; rw [hc]; exact h
  · exact Or.inr h

theorem exitexpr_ok : ∀ (a : CminorSel.exitexpr) {le : List typ} {map : mapping}
    {nexits : List node} {n : node} {s s' : RTLgen.state} {inc : state_incr s s'}
    {env : regenv} {P : node → Prop},
    wt_exitexpr venv H le a → transl_exitexpr map a nexits s = .OK n s' inc →
    Inv cfg rsig H s env P → MapOK venv env le map s.st_nextreg →
    (∀ m, m ∈ nexits → Reach s P m) → Res cfg rsig H env s s' P n
  | .XEexit k, le, map, nexits, n, s, s', inc, env, P, hwt, h, hinv, hm, hex => by
      simp only [transl_exitexpr] at h
      obtain ⟨hn, rfl⟩ := transl_exit_inv h
      exact ⟨env, hinv, fun _ _ => rfl, hex n hn, Nat.le_refl _⟩
  | .XEjumptable a tbl, le, map, nexits, n, s, s', inc, env, P, hwt, h, hinv, hm, hex => by
      simp only [transl_exitexpr] at h
      obtain ⟨r, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨tbl', s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨n1, s3, i3, _, h3, h4⟩ := bind_inv h
      obtain ⟨htbl, hlen, rfl⟩ := transl_jumptable_inv h2
      cases hwt with
      | wt_XEjumptable _ _ _ ha hsize =>
          obtain ⟨env1, hag1, hr1, hlt1, hc1, hple1⟩ := alloc_reg_ok ha h1 hm
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          obtain ⟨hinv2, hreach2, hreg2⟩ := emit_ok hag1 hple1 hinv1 h3
            ⟨noaddr_call (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
                (fun id hid => by simp [addr_globals] at hid),
              fun g _ hs => wt_Ijumptable r tbl' hr1 (fun m hm' => hs m (by simpa [successors_instr]))
                (by
                  have : list_length_z tbl' = list_length_z tbl := llz_eq hlen
                  rw [this]; exact hsize)⟩
            (fun r' hr => by
              simp [instr_regs, instr_uses, instr_defs] at hr
              subst hr; exact hlt1)
            (fun m hm' => by
              simp [successors_instr] at hm'
              exact reach_of_code hc1 (hex m (htbl m hm')))
          refine res_trans hag1 hple1 ?_
          refine res_trans (fun _ _ => rfl) (by rw [hreg2]; exact Nat.le_refl _) ?_
          exact expr_ok a ha h4 hinv2 (mapok_transport hm hag1 (by rw [hreg2]; exact hple1))
            hr1 (by rw [hreg2]; exact hlt1) hreach2
  | .XEcondition c a b, le, map, nexits, n, s, s', inc, env, P, hwt, h, hinv, hm, hex => by
      simp only [transl_exitexpr] at h
      obtain ⟨nc, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨nb, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_XEcondition _ _ _ _ hc ha hb =>
          obtain ⟨env1, hinv1, hag1, hr1, hple1⟩ := exitexpr_ok b hb h1 hinv hm hex
          refine res_trans hag1 hple1 ?_
          obtain ⟨env2, hinv2, hag2, hr2, hple2⟩ := exitexpr_ok a ha h2 hinv1
            (mapok_transport hm hag1 hple1) (fun m hm' => incr_reach i1 (hex m hm'))
          refine res_trans hag2 hple2 ?_
          exact cond_ok c hc h3 hinv2 (mapok_transport (mapok_transport hm hag1 hple1) hag2 hple2)
            hr2 (incr_reach i2 hr1)
  | .XElet a b, le, map, nexits, n, s, s', inc, env, P, hwt, h, hinv, hm, hex => by
      simp only [transl_exitexpr] at h
      obtain ⟨r, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n1, s2, i2, _, h2, h3⟩ := bind_inv h
      cases hwt with
      | wt_XElet _ _ _ t1 ha hb =>
          obtain ⟨rfl, hc1, hr1⟩ := new_reg_inv h1
          let env1 := tset env s.st_nextreg t1
          have hag1 : ∀ x, Plt x s.st_nextreg → env1 x = env x := fun x hx => tset_below hx
          have hple1 : Ple s.st_nextreg s1.st_nextreg := by
            rw [hr1]; exact Nat.le_of_lt (plt_succ _)
          have hlt1 : Plt s.st_nextreg s1.st_nextreg := by rw [hr1]; exact plt_succ _
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          refine res_trans hag1 hple1 ?_
          obtain ⟨env2, hinv2, hag2, hr2, hple2⟩ := exitexpr_ok b hb h2 hinv1
            (mapok_letvar (mapok_transport hm hag1 (Nat.le_refl _)) (tset_same _ _ _) hlt1 hple1)
            (fun m hm' => reach_of_code hc1 (hex m hm'))
          refine res_trans hag2 hple2 ?_
          exact expr_ok a ha h3 hinv2 (mapok_transport (mapok_transport hm hag1 hple1) hag2 hple2)
            ((hag2 _ hlt1).trans (tset_same _ _ _)) (plt_ple hlt1 hple2) hr2

theorem alloc_optreg_ok {optid : Option ident} {sg : signature} {map : mapping} {le : List typ}
    {env : regenv} {s s1 : RTLgen.state} {r : reg} {inc : state_incr s s1}
    (hwt : wt_optid venv optid sg) (h : alloc_optreg map optid s = .OK r s1 inc)
    (hm : MapOK venv env le map s.st_nextreg) : AllocOK env s s1 r (proj_sig_res sg) := by
  cases optid with
  | some id =>
      simp only [alloc_optreg] at h
      obtain ⟨hr, rfl⟩ := find_var_inv h
      obtain ⟨h1, h2⟩ := hm.vars id r hr
      exact ⟨env, fun _ _ => rfl, h1.trans hwt, h2, rfl, Nat.le_refl _⟩
  | none =>
      simp only [alloc_optreg] at h
      obtain ⟨rfl, hc, hr⟩ := new_reg_inv h
      refine ⟨tset env s.st_nextreg _, fun x hx => tset_below hx, tset_same _ _ _, ?_, hc, ?_⟩
      · rw [hr]; exact plt_succ _
      · rw [hr]; exact Nat.le_of_lt (plt_succ _)

theorem bres_ok {ef : external_function} {res : builtin_res ident} {map : mapping}
    {le : List typ} {env : regenv} {s s1 : RTLgen.state} {res' : builtin_res reg}
    {inc : state_incr s s1}
    (hwt : wt_bres venv ef res) (h : convert_builtin_res map (ef_sig ef).sig_res res s = .OK res' s1 inc)
    (hm : MapOK venv env le map s.st_nextreg) :
    ∃ env1 : regenv, (∀ x, Plt x s.st_nextreg → env1 x = env x) ∧
      type_of_builtin_res env1 res' = proj_sig_res (ef_sig ef) ∧
      (∀ r, instr_defs (Ibuiltin ef [] res' xH) = some r → Plt r s1.st_nextreg) ∧
      s1.st_code = s.st_code ∧ Ple s.st_nextreg s1.st_nextreg := by
  cases res with
  | BR id =>
      simp only [convert_builtin_res] at h
      obtain ⟨r, s2, i2, _, h1, h2⟩ := bind_inv h
      obtain ⟨hr, rfl⟩ := find_var_inv h1
      obtain ⟨rfl, rfl⟩ := ret_inv h2
      obtain ⟨e1, e2⟩ := hm.vars id r hr
      exact ⟨env, fun _ _ => rfl, e1.trans hwt, fun r' hr' => by
        simp [instr_defs] at hr'; subst hr'; exact e2, rfl, Nat.le_refl _⟩
  | BR_none =>
      simp only [convert_builtin_res] at h
      split at h
      · rename_i hv
        obtain ⟨rfl, rfl⟩ := ret_inv h
        refine ⟨env, fun _ _ => rfl, ?_, fun r' hr' => by simp [instr_defs] at hr',
          rfl, Nat.le_refl _⟩
        simp [type_of_builtin_res, proj_sig_res, hv, proj_xtype]
      · obtain ⟨r, s2, i2, _, h1, h2⟩ := bind_inv h
        obtain ⟨rfl, rfl⟩ := ret_inv h2
        obtain ⟨rfl, hc, hr⟩ := new_reg_inv h1
        refine ⟨tset env s.st_nextreg (proj_sig_res (ef_sig ef)), fun x hx => tset_below hx,
          tset_same _ _ _, fun r' hr' => ?_, hc, ?_⟩
        · simp only [instr_defs] at hr'; cases hr'; rw [hr]; exact plt_succ _
        · rw [hr]; exact Nat.le_of_lt (plt_succ _)
  | BR_splitlong _ _ => exact absurd hwt id

end Stmt

/-! ## Statements, continued -/

section Stmt2

variable {cfg : Cfg} {rsig : signature} {venv : ident → typ} {H : ident → signature → Prop}

def stmt_labels : CminorSel.stmt → List ident
  | .Sseq a b | .Sifthenelse _ a b => stmt_labels a ++ stmt_labels b
  | .Sloop a | .Sblock a => stmt_labels a
  | .Slabel l a => l :: stmt_labels a
  | _ => []

def RetOK (env : regenv) (rret : Option reg) (tret : xtype) (b : positive) : Prop :=
  match rret with
  | none => tret = Xvoid
  | some r => tret ≠ Xvoid ∧ env r = proj_xtype tret ∧ Plt r b

/-- The context a statement is translated in. -/
structure Ctx (cfg : Cfg) (rsig : signature) (venv : ident → typ) (H : ident → signature → Prop)
    (env : regenv) (s : RTLgen.state) (P : node → Prop) (map : mapping) (nexits : List node)
    (nret : node) (rret : Option reg) (tret : xtype) : Prop where
  mapok : MapOK venv env [] map s.st_nextreg
  exits : ∀ m, m ∈ nexits → Reach s P m
  ret : Reach s P nret
  rr : RetOK env rret tret s.st_nextreg

theorem ctx_step {env env1 : regenv} {s s1 : RTLgen.state} {P : node → Prop} {map : mapping}
    {nexits : List node} {nret : node} {rret : Option reg} {tret : xtype}
    (h : Ctx cfg rsig venv H env s P map nexits nret rret tret)
    (hag : ∀ r, Plt r s.st_nextreg → env1 r = env r) (hple : Ple s.st_nextreg s1.st_nextreg)
    (hre : ∀ m, Reach s P m → Reach s1 P m) :
    Ctx cfg rsig venv H env1 s1 P map nexits nret rret tret := by
  refine ⟨mapok_transport h.mapok hag hple, fun m hm => hre m (h.exits m hm), hre _ h.ret, ?_⟩
  have := h.rr
  unfold RetOK at this ⊢
  cases rret with
  | none => exact this
  | some r =>
      obtain ⟨a, b, c⟩ := this
      exact ⟨a, (hag r c).trans b, plt_ple c hple⟩

/-- The outcome of translating a statement. -/
def SRes (cfg : Cfg) (rsig : signature) (H : ident → signature → Prop) (env : regenv)
    (s s' : RTLgen.state) (P : node → Prop) (n : node) (ngoto : labelmap)
    (labels : List ident) : Prop :=
  Res cfg rsig H env s s' P n ∧
    ∀ lbl, lbl ∈ labels → ∃ m, PTree.get lbl ngoto = some m ∧ PTree.get m s'.st_code ≠ none

theorem res_sres {env : regenv} {s s' : RTLgen.state} {P : node → Prop} {n : node}
    {ngoto : labelmap} (h : Res cfg rsig H env s s' P n) :
    SRes cfg rsig H env s s' P n ngoto [] :=
  ⟨h, fun _ h => by cases h⟩

theorem dom_incr {s s' : RTLgen.state} (inc : state_incr s s') {m : node}
    (h : PTree.get m s.st_code ≠ none) : PTree.get m s'.st_code ≠ none := by
  cases hg : PTree.get m s.st_code with
  | none => exact absurd hg h
  | some i => rw [incr_get inc hg]; simp

end Stmt2

/-! ## The statement lemma -/

section StmtOK

variable {cfg : Cfg} {rsig : signature} {venv : ident → typ} {H : ident → signature → Prop}

theorem noaddr_simple {i : instruction} (hc : ∀ sg ros args res s, i ≠ Icall sg ros args res s)
    (ht : ∀ sg ros args, i ≠ Itailcall sg ros args) (hn : addr_globals i = []) :
    InstrAgrees H i :=
  noaddr_call hc ht (fun id hid => by rw [hn] at hid; cases hid)

theorem stmt_ok {tret : xtype} (htret : tret = rsig.sig_res) :
    ∀ (st : CminorSel.stmt) {map : mapping} {nd : node} {nexits : List node} {ngoto : labelmap}
      {nret : node} {rret : Option reg} {n : node} {s s' : RTLgen.state}
      {inc : state_incr s s'} {env : regenv} {P : node → Prop},
      wt_stmt cfg venv H tret st →
      transl_stmt map st nd nexits ngoto nret rret s = .OK n s' inc →
      Inv cfg rsig H s env P → Ctx cfg rsig venv H env s P map nexits nret rret tret →
      Reach s P nd → (∀ lbl m, PTree.get lbl ngoto = some m → P m) →
      SRes cfg rsig H env s s' P n ngoto (stmt_labels st)
  | .Sskip, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc, hnd,
      hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact res_sres ⟨env, hinv, fun _ _ => rfl, hnd, Nat.le_refl _⟩
  | .Sassign v b, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨r, s1, i1, _, h1, h2⟩ := bind_inv h
      obtain ⟨hr, rfl⟩ := find_var_inv h1
      cases hwt with
      | wt_Sassign _ _ hb =>
          obtain ⟨e1, e2⟩ := hc.mapok.vars v r hr
          exact res_sres (expr_ok b hb h2 hinv hc.mapok e1 e2 hnd)
  | .Sstore chunk addr al b, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h,
      hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨r, s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨no, s3, i3, _, h3, h⟩ := bind_inv h
      obtain ⟨ns, s4, i4, _, h4, h5⟩ := bind_inv h
      cases hwt with
      | wt_Sstore _ _ _ _ hno hal hb =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hc.mapok
          have hm1 := mapok_transport hc.mapok hag1 hple1
          obtain ⟨env2, hag2, hr2, hlt2, hc2, hple2⟩ := alloc_reg_ok hb h2 hm1
          have hag12 : ∀ x, Plt x s.st_nextreg → env2 x = env x :=
            fun x hx => (hag2 x (plt_ple hx hple1)).trans (hag1 x hx)
          have hple12 := ple_trans hple1 hple2
          have hinv2 := inv_regs_mono (inv_extend hinv hag12) (hc2.trans hc1) hple12
          have hmap2 : rl.map env2 = type_of_addressing addr := by
            rw [← hmap1]; exact List.map_congr_left (fun x hx => hag2 x (hlt1 x hx))
          obtain ⟨hinv3, hreach3, hreg3⟩ := emit_ok hag12 hple12 hinv2 h3
            ⟨noaddr_call (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
                (fun id hid => hno id hid),
              fun g _ hs => wt_Istore chunk addr rl r nd hmap2 hr2
                (hs nd (by simp [successors_instr]))⟩
            (fun x hx => by
              simp [instr_regs, instr_uses, instr_defs] at hx
              rcases hx with rfl | hx
              · exact hlt2
              · exact plt_ple (hlt1 _ hx) hple2)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact reach_of_code (hc2.trans hc1) hnd)
          refine res_sres (res_trans hag12 hple12 ?_)
          refine res_trans (fun _ _ => rfl) (by rw [hreg3]; exact Nat.le_refl _) ?_
          have hm3 : MapOK venv env2 [] map s3.st_nextreg :=
            mapok_transport hc.mapok hag12 (by rw [hreg3]; exact hple12)
          obtain ⟨env4, hinv4, hag4, hr4, hple4⟩ := expr_ok b hb h4 hinv3 hm3 hr2
            (by rw [hreg3]; exact hlt2) hreach3
          refine res_trans hag4 hple4 ?_
          exact exprlist_ok al hal h5 hinv4 (mapok_transport hm3 hag4 hple4)
            ((List.map_congr_left (fun x hx => hag4 x (by
              rw [hreg3]; exact plt_ple (hlt1 x hx) hple2))).trans hmap2)
            (fun x hx => plt_ple (by rw [hreg3]; exact plt_ple (hlt1 x hx) hple2) hple4) hr4
  | .Sseq st1 st2, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨ns, s1, i1, _, h1, h2⟩ := bind_inv h
      cases hwt with
      | wt_Sseq _ _ hw1 hw2 =>
          obtain ⟨⟨env1, hinv1, hag1, hr1, hple1⟩, hl2⟩ := stmt_ok htret st2 hw2 h1 hinv hc hnd hgoto
          obtain ⟨⟨env2, hinv2, hag2, hr2, hple2⟩, hl1⟩ := stmt_ok htret st1 hw1 h2 hinv1
            (ctx_step hc hag1 hple1 (fun m => incr_reach i1)) hr1 hgoto
          refine ⟨res_trans hag1 hple1 ⟨env2, hinv2, hag2, hr2, hple2⟩, fun lbl hl => ?_⟩
          rcases List.mem_append.mp hl with hl | hl
          · exact hl1 lbl hl
          · obtain ⟨m, hm, hd⟩ := hl2 lbl hl
            exact ⟨m, hm, dom_incr (by assumption) hd⟩
  | .Sexit k, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨hn, rfl⟩ := transl_exit_inv h
      exact res_sres ⟨env, hinv, fun _ _ => rfl, hc.exits n hn, Nat.le_refl _⟩
  | .Sswitch a, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      cases hwt with
      | wt_Sswitch _ ha => exact res_sres (exitexpr_ok a ha h hinv hc.mapok hc.exits)
  | .Sgoto lbl, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      cases hg : PTree.get lbl ngoto with
      | none => simp only [hg] at h; simp [RTLgen.error] at h
      | some m =>
          simp only [hg] at h
          obtain ⟨rfl, rfl⟩ := ret_inv h
          exact res_sres ⟨env, hinv, fun _ _ => rfl, Or.inr (hgoto lbl _ hg), Nat.le_refl _⟩
  | .Sreturn opta, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      cases opta with
      | none =>
          simp only [transl_stmt] at h
          obtain ⟨rfl, rfl⟩ := ret_inv h
          exact res_sres ⟨env, hinv, fun _ _ => rfl, hc.ret, Nat.le_refl _⟩
      | some a =>
          cases rret with
          | none => simp [transl_stmt, RTLgen.error] at h
          | some r =>
              simp only [transl_stmt] at h
              cases hwt with
              | wt_Sreturn_some _ ha =>
                  obtain ⟨_, hr1, hr2⟩ := hc.rr
                  exact res_sres (expr_ok a ha h hinv hc.mapok hr1 hr2 hc.ret)
  | .Sblock body, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      cases hwt with
      | wt_Sblock _ hb =>
          exact stmt_ok htret body hb h hinv
            ⟨hc.mapok, fun m hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hnd) (hc.exits m),
              hc.ret, hc.rr⟩ hnd hgoto
  | .Sifthenelse c st1 st2, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h,
      hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      cases hwt with
      | wt_Sifthenelse _ _ _ hcw hw1 hw2 =>
          split at h
          · obtain ⟨nf, s1, i1, _, h1, h⟩ := bind_inv h
            obtain ⟨nt, s2, i2, _, h2, h3⟩ := bind_inv h
            obtain ⟨⟨env1, hinv1, hag1, hr1, hple1⟩, hl2⟩ := stmt_ok htret st2 hw2 h1 hinv hc hnd hgoto
            have hc1 := ctx_step hc hag1 hple1 (fun m => incr_reach i1)
            obtain ⟨⟨env2, hinv2, hag2, hr2, hple2⟩, hl1⟩ := stmt_ok htret st1 hw1 h2 hinv1 hc1
              (incr_reach i1 hnd) hgoto
            have hc2 := ctx_step hc1 hag2 hple2 (fun m => incr_reach i2)
            obtain ⟨env3, hinv3, hag3, hr3, hple3⟩ := cond_ok c hcw h3 hinv2 hc2.mapok hr2
              (incr_reach i2 hr1)
            refine ⟨res_trans hag1 hple1 (res_trans hag2 hple2 ⟨env3, hinv3, hag3, hr3, hple3⟩),
              fun lbl hl => ?_⟩
            rcases List.mem_append.mp hl with hl | hl
            · obtain ⟨m, hm, hd⟩ := hl1 lbl hl
              exact ⟨m, hm, dom_incr (by assumption) hd⟩
            · obtain ⟨m, hm, hd⟩ := hl2 lbl hl
              exact ⟨m, hm, dom_incr (by assumption) (dom_incr i2 hd)⟩
          · obtain ⟨nt, s1, i1, _, h1, h⟩ := bind_inv h
            obtain ⟨nf, s2, i2, _, h2, h3⟩ := bind_inv h
            obtain ⟨⟨env1, hinv1, hag1, hr1, hple1⟩, hl1⟩ := stmt_ok htret st1 hw1 h1 hinv hc hnd hgoto
            have hc1 := ctx_step hc hag1 hple1 (fun m => incr_reach i1)
            obtain ⟨⟨env2, hinv2, hag2, hr2, hple2⟩, hl2⟩ := stmt_ok htret st2 hw2 h2 hinv1 hc1
              (incr_reach i1 hnd) hgoto
            have hc2 := ctx_step hc1 hag2 hple2 (fun m => incr_reach i2)
            obtain ⟨env3, hinv3, hag3, hr3, hple3⟩ := cond_ok c hcw h3 hinv2 hc2.mapok
              (incr_reach i2 hr1) hr2
            refine ⟨res_trans hag1 hple1 (res_trans hag2 hple2 ⟨env3, hinv3, hag3, hr3, hple3⟩),
              fun lbl hl => ?_⟩
            rcases List.mem_append.mp hl with hl | hl
            · obtain ⟨m, hm, hd⟩ := hl1 lbl hl
              exact ⟨m, hm, dom_incr (by assumption) (dom_incr i2 hd)⟩
            · obtain ⟨m, hm, hd⟩ := hl2 lbl hl
              exact ⟨m, hm, dom_incr (by assumption) hd⟩
  | .Slabel lbl body, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv,
      hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨ns, s1, i1, _, h1, h⟩ := bind_inv h
      cases hwt with
      | wt_Slabel _ _ hb =>
      obtain ⟨⟨env1, hinv1, hag1, hr1, hple1⟩, hl⟩ := stmt_ok htret body hb h1 hinv hc hnd hgoto
      cases hg : PTree.get lbl ngoto with
      | none => simp only [hg] at h; simp [RTLgen.error] at h
      | some m =>
          simp only [hg] at h
          obtain ⟨u, s2, i2, _, h2, h3⟩ := bind_inv h
          obtain ⟨rfl, rfl⟩ := ret_inv h3
          have h2' : update_instr m (Inop n) s1 = .OK u s' i2 := by
            unfold handle_error at h2
            split at h2
            · rename_i heq; cases h2; exact heq
            · simp [RTLgen.error] at h2
          obtain ⟨hcode, hreg, hempty⟩ := update_instr_inv h2'
          obtain ⟨hinv2, hget2, hold⟩ := inv_write hinv1 hcode hreg hempty
            (⟨noaddr_simple (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he) rfl,
              fun g _ hs => wt_Inop n (hs n (by simp [successors_instr]))⟩)
            (fun r hr => by simp [instr_regs, instr_uses, instr_defs] at hr)
            (fun m' hm' => by simp [successors_instr] at hm'; subst hm'; exact hr1)
          refine ⟨⟨env1, hinv2, hag1, ?_, by rw [hreg]; exact hple1⟩, fun l hl' => ?_⟩
          · rcases hr1 with h0 | h0
            · left
              cases hj : PTree.get n s1.st_code with
              | none => exact absurd hj h0
              | some j => rw [hold n j hj]; simp
            · exact Or.inr h0
          · rcases List.mem_cons.mp hl' with rfl | hl'
            · exact ⟨m, hg, by rw [hget2]; simp⟩
            · obtain ⟨m', hm', hd⟩ := hl l hl'
              refine ⟨m', hm', ?_⟩
              cases hj : PTree.get m' s1.st_code with
              | none => exact absurd hj hd
              | some j => rw [hold m' j hj]; simp
  | .Sloop body, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h, hinv, hc,
      hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨n1, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n2, s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨u, s3, i3, _, h3, h4⟩ := bind_inv h
      obtain ⟨hc1, hreg1⟩ := reserve_instr_inv h1
      cases hwt with
      | wt_Sloop _ hb =>
      let P' : node → Prop := fun m => P m ∨ m = n1
      have hre : ∀ m, Reach s P m → Reach s1 P' m := by
        rintro m (h0 | h0)
        · left; rw [hc1]; exact h0
        · exact Or.inr (Or.inl h0)
      have hinv1 : Inv cfg rsig H s1 env P' :=
        inv_mono_P (inv_regs_mono hinv hc1 (by rw [hreg1]; exact Nat.le_refl _))
          (fun m hm => Or.inr (Or.inl hm))
      have hctx1 : Ctx cfg rsig venv H env s1 P' map nexits nret rret tret := by
        have := ctx_step (P := P) hc (fun _ _ => rfl) (by rw [hreg1]; exact Nat.le_refl _)
          (fun m hm => reach_of_code hc1 hm)
        exact ⟨this.mapok, fun m hm => hre m (hc.exits m hm), hre _ hc.ret, this.rr⟩
      obtain ⟨⟨env2, hinv2, hag2, hr2, hple2⟩, hl⟩ := stmt_ok htret body hb h2 hinv1 hctx1
        (Or.inr (Or.inr rfl)) (fun l m hm => Or.inl (hgoto l m hm))
      obtain ⟨hcode, hreg3, hempty⟩ := update_instr_inv h3
      obtain ⟨hinv3, hget3, hold3⟩ := inv_write hinv2 hcode hreg3 hempty
        (⟨noaddr_simple (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he) rfl,
          fun g _ hs => wt_Inop n2 (hs n2 (by simp [successors_instr]))⟩)
        (fun r hr => by simp [instr_regs, instr_uses, instr_defs] at hr)
        (fun m' hm' => by simp [successors_instr] at hm'; subst hm'; exact hr2)
      have hdom3 : ∀ m, Reach s2 P' m → Reach s3 P m := by
        rintro m (h0 | h0 | h0)
        · left
          cases hj : PTree.get m s2.st_code with
          | none => exact absurd hj h0
          | some j => rw [hold3 m j hj]; simp
        · exact Or.inr h0
        · subst h0; left; rw [hget3]; simp
      have hinv3' : Inv cfg rsig H s3 env2 P := by
        refine inv_mono_P hinv3 (fun m hm => ?_)
        rcases hm with hm | rfl
        · exact Or.inr hm
        · left; rw [hget3]; simp
      obtain ⟨hinv4, hreach4, hreg4⟩ := emit_ok (fun _ _ => rfl) (Nat.le_refl _) hinv3' h4
        (⟨noaddr_simple (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he) rfl,
          fun g _ hs => wt_Inop n2 (hs n2 (by simp [successors_instr]))⟩)
        (fun r hr => by simp [instr_regs, instr_uses, instr_defs] at hr)
        (fun m' hm' => by simp [successors_instr] at hm'; subst hm'; exact hdom3 _ hr2)
      refine ⟨⟨env2, hinv4, fun r hr => hag2 r (by rw [hreg1]; exact hr), hreach4, ?_⟩,
        fun l hl' => ?_⟩
      · rw [hreg4, hreg3]; exact ple_trans (by rw [hreg1]; exact Nat.le_refl _) hple2
      · obtain ⟨m', hm', hd⟩ := hl l hl'
        refine ⟨m', hm', dom_incr (by assumption) ?_⟩
        cases hj : PTree.get m' s2.st_code with
        | none => exact absurd hj hd
        | some j => rw [hold3 m' j hj]; simp
  | .Scall optid sg (.inr id) cl, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P,
      hwt, h, hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨r, s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨n1, s3, i3, _, h3, h4⟩ := bind_inv h
      cases hwt with
      | wt_Scall _ _ _ _ hcal hal hopt =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hc.mapok
          have hm1 := mapok_transport hc.mapok hag1 hple1
          obtain ⟨env2, hag2, hr2, hlt2, hc2, hple2⟩ := alloc_optreg_ok hopt h2 hm1
          have hag12 : ∀ x, Plt x s.st_nextreg → env2 x = env x :=
            fun x hx => (hag2 x (plt_ple hx hple1)).trans (hag1 x hx)
          have hple12 := ple_trans hple1 hple2
          have hinv2 := inv_regs_mono (inv_extend hinv hag12) (hc2.trans hc1) hple12
          have hmap2 : rl.map env2 = proj_sig_args sg := by
            rw [← hmap1]; exact List.map_congr_left (fun x hx => hag2 x (hlt1 x hx))
          obtain ⟨hinv3, hreach3, hreg3⟩ := emit_ok hag12 hple12 hinv2 h3
            ⟨⟨(fun sg0 id0 args0 res0 s0 sg' heq hh => by
                cases heq; exact hcal sg' hh),
              (fun _ _ _ _ he => by cases he),
              (fun _ hid => by simp [addr_globals] at hid)⟩,
              fun g _ hs => wt_Icall sg (.inr id) rl r nd trivial hmap2 hr2
                (hs nd (by simp [successors_instr]))⟩
            (fun x hx => by
              simp [instr_regs, instr_uses, instr_defs] at hx
              rcases hx with hx | rfl
              · exact plt_ple (hlt1 _ hx) hple2
              · exact hlt2)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact reach_of_code (hc2.trans hc1) hnd)
          refine res_sres (res_trans hag12 hple12 ?_)
          refine res_trans (fun _ _ => rfl) (by rw [hreg3]; exact Nat.le_refl _) ?_
          exact exprlist_ok cl hal h4 hinv3
            (mapok_transport hc.mapok hag12 (by rw [hreg3]; exact hple12)) hmap2
            (fun x hx => by rw [hreg3]; exact plt_ple (hlt1 x hx) hple2) hreach3
  | .Scall optid sg (.inl b) cl, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P,
      hwt, h, hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rf, s0, i0, _, h0, h⟩ := bind_inv h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨r, s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨n1, s3, i3, _, h3, h⟩ := bind_inv h
      obtain ⟨n2, s4, i4, _, h4, h5⟩ := bind_inv h
      cases hwt with
      | wt_Scall _ _ _ _ hcal hal hopt =>
          obtain ⟨env0, hag0, hr0, hlt0, hc0, hple0⟩ := alloc_reg_ok hcal h0 hc.mapok
          have hm0 := mapok_transport hc.mapok hag0 hple0
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm0
          have hm1 := mapok_transport hm0 hag1 hple1
          obtain ⟨env2, hag2, hr2, hlt2, hc2, hple2⟩ := alloc_optreg_ok hopt h2 hm1
          have hag02 : ∀ x, Plt x s.st_nextreg → env2 x = env x := fun x hx =>
            (hag2 x (plt_ple (plt_ple hx hple0) hple1)).trans
              ((hag1 x (plt_ple hx hple0)).trans (hag0 x hx))
          have hple02 := ple_trans hple0 (ple_trans hple1 hple2)
          have hinv2 := inv_regs_mono (inv_extend hinv hag02) (hc2.trans (hc1.trans hc0)) hple02
          have hmap2 : rl.map env2 = proj_sig_args sg := by
            rw [← hmap1]; exact List.map_congr_left (fun x hx => hag2 x (hlt1 x hx))
          have hrf2 : env2 rf = Tptr := by
            rw [hag2 rf (plt_ple hlt0 hple1), hag1 rf hlt0, hr0]
          have hrflt : Plt rf s2.st_nextreg := plt_ple (plt_ple hlt0 hple1) hple2
          obtain ⟨hinv3, hreach3, hreg3⟩ := emit_ok hag02 hple02 hinv2 h3
            ⟨⟨(fun sg0 id0 args0 res0 s0 sg' heq hh => by cases heq),
                (fun _ _ _ _ he => by cases he),
                (fun _ hid => by simp [addr_globals] at hid)⟩,
              fun g _ hs => wt_Icall sg (.inl rf) rl r nd hrf2 hmap2 hr2
                (hs nd (by simp [successors_instr]))⟩
            (fun x hx => by
              simp [instr_regs, instr_uses, instr_defs] at hx
              rcases hx with rfl | hx | rfl
              · exact hrflt
              · exact plt_ple (hlt1 _ hx) hple2
              · exact hlt2)
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact reach_of_code (hc2.trans (hc1.trans hc0)) hnd)
          refine res_sres (res_trans hag02 hple02 ?_)
          refine res_trans (fun _ _ => rfl) (by rw [hreg3]; exact Nat.le_refl _) ?_
          have hm3 : MapOK venv env2 [] map s3.st_nextreg :=
            mapok_transport hc.mapok hag02 (by rw [hreg3]; exact hple02)
          obtain ⟨env4, hinv4, hag4, hr4, hple4⟩ := exprlist_ok cl hal h4 hinv3 hm3 hmap2
            (fun x hx => by rw [hreg3]; exact plt_ple (hlt1 x hx) hple2) hreach3
          refine res_trans hag4 hple4 ?_
          exact expr_ok b hcal h5 hinv4 (mapok_transport hm3 hag4 hple4)
            ((hag4 rf (by rw [hreg3]; exact hrflt)).trans hrf2)
            (plt_ple (by rw [hreg3]; exact hrflt) hple4) hr4
  | .Stailcall sg (.inr id) cl, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P,
      hwt, h, hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n1, s3, i3, _, h3, h4⟩ := bind_inv h
      cases hwt with
      | wt_Stailcall _ _ _ hcal hal hres hposs =>
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hc.mapok
          have hinv1 := inv_regs_mono (inv_extend hinv hag1) hc1 hple1
          obtain ⟨hinv3, hreach3, hreg3⟩ := emit_ok hag1 hple1 hinv1 h3
            ⟨⟨(fun _ _ _ _ _ _ he => by cases he),
              (fun sg0 id0 args0 sg' heq hh => by cases heq; exact hcal sg' hh),
              (fun _ hid => by simp [addr_globals] at hid)⟩,
              fun g hg _ => wt_Itailcall sg (.inr id) rl trivial hmap1
                (by rw [hg, hres, htret]) hposs⟩
            (fun x hx => by
              simp [instr_regs, instr_uses, instr_defs] at hx
              exact hlt1 _ hx)
            (fun m hm' => by simp [successors_instr] at hm')
          refine res_sres (res_trans hag1 hple1 ?_)
          refine res_trans (fun _ _ => rfl) (by rw [hreg3]; exact Nat.le_refl _) ?_
          exact exprlist_ok cl hal h4 hinv3
            (mapok_transport hc.mapok hag1 (by rw [hreg3]; exact hple1)) hmap1
            (fun x hx => by rw [hreg3]; exact hlt1 x hx) hreach3
  | .Stailcall sg (.inl b) cl, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P,
      hwt, h, hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rf, s0, i0, _, h0, h⟩ := bind_inv h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨n1, s3, i3, _, h3, h⟩ := bind_inv h
      obtain ⟨n2, s4, i4, _, h4, h5⟩ := bind_inv h
      cases hwt with
      | wt_Stailcall _ _ _ hcal hal hres hposs =>
          obtain ⟨env0, hag0, hr0, hlt0, hc0, hple0⟩ := alloc_reg_ok hcal h0 hc.mapok
          have hm0 := mapok_transport hc.mapok hag0 hple0
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hal h1 hm0
          have hag01 : ∀ x, Plt x s.st_nextreg → env1 x = env x := fun x hx =>
            (hag1 x (plt_ple hx hple0)).trans (hag0 x hx)
          have hple01 := ple_trans hple0 hple1
          have hinv1 := inv_regs_mono (inv_extend hinv hag01) (hc1.trans hc0) hple01
          have hrf1 : env1 rf = Tptr := by rw [hag1 rf hlt0, hr0]
          have hrflt : Plt rf s1.st_nextreg := plt_ple hlt0 hple1
          obtain ⟨hinv3, hreach3, hreg3⟩ := emit_ok hag01 hple01 hinv1 h3
            ⟨⟨(fun _ _ _ _ _ _ he => by cases he),
              (fun sg0 id0 args0 sg' heq hh => by cases heq),
              (fun _ hid => by simp [addr_globals] at hid)⟩,
              fun g hg _ => wt_Itailcall sg (.inl rf) rl hrf1 hmap1
                (by rw [hg, hres, htret]) hposs⟩
            (fun x hx => by
              simp [instr_regs, instr_uses, instr_defs] at hx
              rcases hx with rfl | hx
              · exact hrflt
              · exact hlt1 _ hx)
            (fun m hm' => by simp [successors_instr] at hm')
          refine res_sres (res_trans hag01 hple01 ?_)
          refine res_trans (fun _ _ => rfl) (by rw [hreg3]; exact Nat.le_refl _) ?_
          have hm3 : MapOK venv env1 [] map s3.st_nextreg :=
            mapok_transport hc.mapok hag01 (by rw [hreg3]; exact hple01)
          obtain ⟨env4, hinv4, hag4, hr4, hple4⟩ := exprlist_ok cl hal h4 hinv3 hm3 hmap1
            (fun x hx => by rw [hreg3]; exact hlt1 x hx) hreach3
          refine res_trans hag4 hple4 ?_
          exact expr_ok b hcal h5 hinv4 (mapok_transport hm3 hag4 hple4)
            ((hag4 rf (by rw [hreg3]; exact hrflt)).trans hrf1)
            (plt_ple (by rw [hreg3]; exact hrflt) hple4) hr4
  | .Sbuiltin res ef args, map, nd, nexits, ngoto, nret, rret, n, s, s', inc, env, P, hwt, h,
      hinv, hc, hnd, hgoto => by
      simp only [transl_stmt] at h
      obtain ⟨rl, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨res', s2, i2, _, h2, h⟩ := bind_inv h
      obtain ⟨n1, s3, i3, _, h3, h4⟩ := bind_inv h
      cases hwt with
      | wt_Sbuiltin _ _ _ hb hres =>
          obtain ⟨hno, hb2⟩ := hb
          have hts : ∃ ts, list_forall2 (wt_barg venv H) args ts ∧
              (match ef with
                | .EF_annot _ _ _ | .EF_debug _ _ _ => True
                | _ => ts = proj_sig_args (ef_sig ef)) := by
            cases ef <;> first
              | exact ⟨_, hb2, rfl⟩
              | exact (exists_types hb2).imp fun _ h => ⟨h, trivial⟩
          obtain ⟨ts, hts1, hts2⟩ := hts
          obtain ⟨tl, hwl, hconv⟩ := convs_ok hts1
          obtain ⟨env1, hag1, hmap1, hlt1, hc1, hple1⟩ := alloc_regs_ok hwl h1 hc.mapok
          obtain ⟨cty, cpar, cglob⟩ := hconv env1 rl hmap1
          have hm1 := mapok_transport hc.mapok hag1 hple1
          obtain ⟨env2, hag2, hr2, hlt2, hc2, hple2⟩ := bres_ok hres h2 hm1
          have hag12 : ∀ x, Plt x s.st_nextreg → env2 x = env x :=
            fun x hx => (hag2 x (plt_ple hx hple1)).trans (hag1 x hx)
          have hple12 := ple_trans hple1 hple2
          have hinv2 := inv_regs_mono (inv_extend hinv hag12) (hc2.trans hc1) hple12
          have cty2 : (convert_builtin_args args rl).map (type_of_builtin_arg env2) = ts := by
            rw [Inliningtyping.builtin_args_congr (env := env1) _
              (fun r hr => hag2 r (hlt1 r (by rw [cpar] at hr; exact hr)))]
            exact cty
          obtain ⟨hinv3, hreach3, hreg3⟩ := emit_ok hag12 hple12 hinv2 h3
            ⟨⟨(fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ he => by cases he),
                (fun id hid => by
                  simp only [addr_globals, cglob] at hid
                  exact hno id hid)⟩,
              fun g _ hs => wt_Ibuiltin ef _ res' nd
                (by
                  revert hts2
                  cases ef <;> first
                    | (intro; trivial)
                    | (intro hts2; show List.map _ _ = _; rw [cty2]; exact hts2))
                hr2 (hs nd (by simp [successors_instr]))⟩
            (fun x hx => by
              simp only [instr_regs, instr_uses, List.mem_append] at hx
              rcases hx with hx | hx
              · rw [cpar] at hx; exact plt_ple (hlt1 _ hx) hple2
              · revert hx
                cases hd : instr_defs (Ibuiltin ef (convert_builtin_args args rl) res' nd) with
                | none => intro hx; cases hx
                | some r0 =>
                    intro hx
                    simp only [List.mem_singleton] at hx
                    subst hx
                    exact hlt2 _ (by rw [← hd]; cases res' <;> rfl))
            (fun m hm' => by
              simp [successors_instr] at hm'; subst hm'
              exact reach_of_code (hc2.trans hc1) hnd)
          refine res_sres (res_trans hag12 hple12 ?_)
          refine res_trans (fun _ _ => rfl) (by rw [hreg3]; exact Nat.le_refl _) ?_
          exact exprlist_ok _ hwl h4 hinv3
            (mapok_transport hc.mapok hag12 (by rw [hreg3]; exact hple12))
            ((List.map_congr_left (fun x hx => hag2 x (hlt1 x hx))).trans hmap1)
            (fun x hx => by rw [hreg3]; exact plt_ple (hlt1 x hx) hple2) hreach3

end StmtOK

/-! ## Functions -/

section Fun

variable {cfg : Cfg} {venv : ident → typ} {H : ident → signature → Prop}

theorem reserve_labels_inv :
    ∀ (st : CminorSel.stmt) {lm lm' : labelmap} {s s' : RTLgen.state} {inc : state_incr s s'},
      reserve_labels st lm s = .OK lm' s' inc →
      s'.st_code = s.st_code ∧ s'.st_nextreg = s.st_nextreg ∧
        ∀ lbl m, PTree.get lbl lm' = some m → PTree.get lbl lm = some m ∨ lbl ∈ stmt_labels st
  | .Sseq a b, lm, lm', s, s', inc, h => by
      simp only [reserve_labels] at h
      obtain ⟨lm1, s1, _, _, h1, h2⟩ := bind_inv h
      obtain ⟨c1, r1, l1⟩ := reserve_labels_inv b h1
      obtain ⟨c2, r2, l2⟩ := reserve_labels_inv a h2
      refine ⟨c2.trans c1, r2.trans r1, fun lbl m hm => ?_⟩
      rcases l2 lbl m hm with hm | hm
      · rcases l1 lbl m hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_right _ hm)
      · exact Or.inr (List.mem_append_left _ hm)
  | .Sifthenelse c a b, lm, lm', s, s', inc, h => by
      simp only [reserve_labels] at h
      obtain ⟨lm1, s1, _, _, h1, h2⟩ := bind_inv h
      obtain ⟨c1, r1, l1⟩ := reserve_labels_inv b h1
      obtain ⟨c2, r2, l2⟩ := reserve_labels_inv a h2
      refine ⟨c2.trans c1, r2.trans r1, fun lbl m hm => ?_⟩
      rcases l2 lbl m hm with hm | hm
      · rcases l1 lbl m hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_right _ hm)
      · exact Or.inr (List.mem_append_left _ hm)
  | .Sloop a, lm, lm', s, s', inc, h => by
      simp only [reserve_labels] at h
      exact reserve_labels_inv a h
  | .Sblock a, lm, lm', s, s', inc, h => by
      simp only [reserve_labels] at h
      exact reserve_labels_inv a h
  | .Slabel l a, lm, lm', s, s', inc, h => by
      simp only [reserve_labels] at h
      obtain ⟨lm1, s1, _, _, h1, h2⟩ := bind_inv h
      obtain ⟨c1, r1, l1⟩ := reserve_labels_inv a h1
      simp only [alloc_label] at h2
      obtain ⟨n, s2, _, _, h3, h4⟩ := bind_inv h2
      obtain ⟨rfl, rfl⟩ := ret_inv h4
      obtain ⟨c3, r3⟩ := reserve_instr_inv h3
      refine ⟨c3.trans c1, r3.trans r1, fun lbl m hm => ?_⟩
      rw [PTree.gsspec_proof lbl l n lm1] at hm
      cases hp : peq lbl l with
      | left he => exact Or.inr (by rw [he]; exact List.mem_cons_self ..)
      | right _ =>
          rw [hp] at hm
          rcases l1 lbl m hm with hm | hm
          · exact Or.inl hm
          · exact Or.inr (List.mem_cons_of_mem _ hm)
  | .Sskip, lm, lm', s, s', inc, h
  | .Sassign _ _, lm, lm', s, s', inc, h
  | .Sstore _ _ _ _, lm, lm', s, s', inc, h
  | .Scall _ _ _ _, lm, lm', s, s', inc, h
  | .Stailcall _ _ _, lm, lm', s, s', inc, h
  | .Sbuiltin _ _ _, lm, lm', s, s', inc, h
  | .Sexit _, lm, lm', s, s', inc, h
  | .Sswitch _, lm, lm', s, s', inc, h
  | .Sreturn _, lm, lm', s, s', inc, h
  | .Sgoto _, lm, lm', s, s', inc, h => by
      simp only [reserve_labels] at h
      obtain ⟨rfl, rfl⟩ := ret_inv h
      exact ⟨rfl, rfl, fun _ _ hm => Or.inl hm⟩

/-- What allocating registers for a list of variables gives. -/
theorem add_vars_ok :
    ∀ (l : List ident) {map map' : mapping} {rl : List reg} {s s' : RTLgen.state}
      {inc : state_incr s s'} {env : regenv},
      add_vars map l s = .OK (rl, map') s' inc → MapOK venv env [] map s.st_nextreg →
      map.map_letvars = [] →
      ∃ env' : regenv, (∀ x, Plt x s.st_nextreg → env' x = env x) ∧
        MapOK venv env' [] map' s'.st_nextreg ∧ map'.map_letvars = [] ∧
        rl.map env' = l.map venv ∧ (∀ r, r ∈ rl → Ple s.st_nextreg r ∧ Plt r s'.st_nextreg) ∧
        list_norepet rl ∧ s'.st_code = s.st_code ∧ Ple s.st_nextreg s'.st_nextreg
  | [], map, map', rl, s, s', inc, env, h, hm, hl => by
      simp only [add_vars] at h
      obtain ⟨he, rfl⟩ := ret_inv h
      cases he
      exact ⟨env, fun _ _ => rfl, hm, hl, rfl, (fun _ h => by cases h), list_norepet.nil _, rfl,
        Nat.le_refl _⟩
  | n1 :: nl, map, map', rl, s, s', inc, env, h, hm, hl => by
      simp only [add_vars] at h
      obtain ⟨⟨rl1, map1⟩, s1, i1, _, h1, h⟩ := bind_inv h
      obtain ⟨env1, hag1, hm1, hl1, hmap1, hrl1, hnr1, hc1, hple1⟩ := add_vars_ok nl h1 hm hl
      simp only at h
      obtain ⟨⟨r1, map2⟩, s2, i2, _, h2, h3⟩ := bind_inv h
      simp only at h3
      obtain ⟨he, rfl⟩ := ret_inv h3
      cases he
      simp only [add_var] at h2
      obtain ⟨r, s', i3, _, h4, h5⟩ := bind_inv h2
      obtain ⟨he2, rfl⟩ := ret_inv h5
      cases he2
      obtain ⟨rfl, hc3, hr3⟩ := new_reg_inv h4
      have hlt : Plt s1.st_nextreg s'.st_nextreg := by rw [hr3]; exact plt_succ _
      refine ⟨tset env1 s1.st_nextreg (venv n1), fun x hx =>
          (tset_below (plt_ple hx hple1)).trans (hag1 x hx), ⟨fun id r hr => ?_, fun k r hr => ?_⟩,
        hl1, ?_, fun r hr => ?_, ?_, hc3.trans hc1, ple_trans hple1 (Nat.le_of_lt hlt)⟩
      · simp only at hr
        have hgs := PTree.gsspec_proof (A := reg) (show positive from id) (show positive from n1)
          s1.st_nextreg map1.map_vars
        rw [hgs] at hr
        cases hp : peq id n1 with
        | left he => rw [hp] at hr; cases hr; subst he; exact ⟨tset_same _ _ _, hlt⟩
        | right _ =>
            rw [hp] at hr
            obtain ⟨e1, e2⟩ := hm1.vars id r hr
            exact ⟨(tset_below e2).trans e1, plt_ple e2 (Nat.le_of_lt hlt)⟩
      · simp only [hl1] at hr; cases hr
      · show tset env1 s1.st_nextreg (venv n1) s1.st_nextreg :: rl1.map _ = venv n1 :: nl.map venv
        rw [← hmap1]
        rw [List.map_congr_left (fun x hx => tset_below (hrl1 x hx).2)]
        exact congrArg (· :: _) (tset_same _ _ _)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨hple1, hlt⟩
        · obtain ⟨a, b⟩ := hrl1 r hr
          exact ⟨a, plt_ple b (Nat.le_of_lt hlt)⟩
      · refine .cons _ (fun hm' => ?_) hnr1
        exact Nat.lt_irrefl _ (hrl1 _ hm').2

theorem transl_function_wt {f : CminorSel.function} {f' : RTL.function}
    (hwt : CminorSeltyping.wt_function cfg venv H f)
    (h : transl_function f = .OK f') :
    ∃ env, RTLtyping.wt_function cfg f' env ∧ FunAgrees H f' := by
  unfold transl_function at h
  cases ht : transl_fun f init_state with
  | Error _ => rw [ht] at h; cases h
  | OK v s6 inc =>
  rw [ht] at h
  obtain ⟨nentry, rparams⟩ := v
  simp only at h
  cases h
  simp only [transl_fun] at ht
  obtain ⟨ngoto, s1, i1, _, h1, ht⟩ := bind_inv ht
  obtain ⟨c1, r1, l1⟩ := reserve_labels_inv f.fn_body h1
  obtain ⟨⟨rparams', map1⟩, s2, i2, _, h2, ht⟩ := bind_inv ht
  simp only at ht
  obtain ⟨⟨_, map2⟩, s3, i3, _, h3, ht⟩ := bind_inv ht
  simp only at ht
  obtain ⟨rret, s4, i4, _, h4, ht⟩ := bind_inv ht
  obtain ⟨nret, s5, i5, _, h5, ht⟩ := bind_inv ht
  obtain ⟨nentry', s6, i6, _, h6, ht⟩ := bind_inv ht
  obtain ⟨he, rfl⟩ := ret_inv ht
  cases he
  have hm0 : MapOK venv (fun _ => Tint) [] init_mapping s1.st_nextreg :=
    ⟨(fun id r hr => by
        simp only [init_mapping] at hr
        exact nomatch hr.symm.trans (PTree.gempty reg (show positive from id))),
      fun n r hr => by simp [init_mapping] at hr⟩
  obtain ⟨env2, -, hm2, hl2, hmap2, hrl2, hnr2, hc2, hple2⟩ :=
    add_vars_ok f.fn_params h2 hm0 rfl
  obtain ⟨env3, hag3, hm3, -, -, -, -, hc3, hple3⟩ := add_vars_ok f.fn_vars h3 hm2 hl2
  obtain ⟨rfl, hc4, hr4⟩ := new_reg_inv h4
  let rsig := f.fn_sig
  let env4 := tset env3 s3.st_nextreg (proj_sig_res rsig)
  have hag4 : ∀ x, Plt x s3.st_nextreg → env4 x = env3 x := fun x hx => tset_below hx
  have hple4 : Ple s3.st_nextreg s4.st_nextreg := by rw [hr4]; exact Nat.le_of_lt (plt_succ _)
  have hlt4 : Plt s3.st_nextreg s4.st_nextreg := by rw [hr4]; exact plt_succ _
  let P0 : node → Prop := fun m => ∃ lbl, PTree.get lbl ngoto = some m
  have hempty4 : ∀ n i, PTree.get n s4.st_code = some i → False := by
    intro n i hi
    rw [hc4, hc3, hc2, c1] at hi
    exact nomatch hi.symm.trans (PTree.gempty instruction n)
  have hinv4 : Inv cfg rsig H s4 env4 P0 :=
    ⟨fun n i hi => (hempty4 n i hi).elim, fun n i hi => (hempty4 n i hi).elim,
      fun n i hi => (hempty4 n i hi).elim⟩
  have hgood : Good cfg rsig H env4 (Ireturn (ret_reg f.fn_sig s3.st_nextreg)) := by
    refine ⟨noaddr_simple (fun _ _ _ _ _ he => by cases he) (fun _ _ _ he => by cases he) rfl,
      fun g hg _ => ?_⟩
    unfold ret_reg
    split
    · rename_i hv; exact wt_Ireturn_none (by rw [hg]; exact hv)
    · rename_i hv
      exact wt_Ireturn_some _ _ (by rw [hg]; exact hv) (by rw [hg]; exact tset_same _ _ _) rfl
  obtain ⟨hinv5, hget5, hreg5⟩ := add_instr_inv h5 hinv4 hgood
    (fun r hr => by
      unfold ret_reg at hr
      split at hr
      · simp [instr_regs, instr_uses, instr_defs] at hr
      · simp only [instr_regs, instr_uses, instr_defs, List.append_nil] at hr
        cases hr with
        | head => exact hlt4
        | tail _ h => cases h)
    (fun m hm => by simp [successors_instr] at hm)
  have hag24 : ∀ x, Plt x s2.st_nextreg → env4 x = env2 x := fun x hx =>
    (hag4 x (plt_ple hx hple3)).trans (hag3 x hx)
  have hctx : Ctx cfg rsig venv H env4 s5 P0 map2 [] nret (ret_reg f.fn_sig s3.st_nextreg)
      f.fn_sig.sig_res := by
    refine ⟨mapok_transport hm3 hag4 (by rw [hreg5]; exact hple4), (fun _ h => by cases h),
      Or.inl (by rw [hget5]; simp), ?_⟩
    unfold ret_reg
    by_cases hv : f.fn_sig.sig_res = Xvoid
    · rw [if_pos hv]; exact hv
    · rw [if_neg hv]; exact ⟨hv, tset_same _ _ _, by rw [hreg5]; exact hlt4⟩
  have hwtb := hwt.body
  obtain ⟨⟨env6, hinv6, hag6, hreach6, hple6⟩, hlab⟩ := stmt_ok (rsig := rsig) rfl f.fn_body hwtb
    h6 hinv5 hctx (Or.inl (by rw [hget5]; simp)) (fun lbl m hm => ⟨lbl, hm⟩)
  have hP : ∀ m, P0 m → PTree.get m s6.st_code ≠ none := by
    rintro m ⟨lbl, hm⟩
    rcases l1 lbl m hm with hm' | hm'
    · exact nomatch hm'.symm.trans (PTree.gempty node (show positive from lbl))
    · obtain ⟨m', hm'', hd⟩ := hlab lbl hm'
      rw [hm] at hm''; cases hm''; exact hd
  have hvalid : ∀ m, Reach s6 P0 m → ∃ i, PTree.get m s6.st_code = some i := by
    rintro m (hd | hd)
    · cases hg : PTree.get m s6.st_code with
      | none => exact absurd hg hd
      | some i => exact ⟨i, rfl⟩
    · have := hP m hd
      cases hg : PTree.get m s6.st_code with
      | none => exact absurd hg this
      | some i => exact ⟨i, rfl⟩
  refine ⟨env6, ⟨?_, hnr2, ?_, ?_⟩, ?_⟩
  · show rparams.map env6 = proj_sig_args f.fn_sig
    have hlt : ∀ r, r ∈ rparams → Plt r s5.st_nextreg := fun r hr => by
      rw [hreg5]; exact plt_ple (plt_ple (hrl2 r hr).2 hple3) hple4
    exact (List.map_congr_left (fun r hr => hag6 r (hlt r hr))).trans
      ((List.map_congr_left (fun r hr => hag24 r (hrl2 r hr).2)).trans (hmap2.trans hwt.params))
  · intro pc i hi
    exact (hinv6.good pc i hi).2 _ rfl (fun m hm => hvalid m (hinv6.succ pc i hi m hm))
  · exact hvalid _ hreach6
  · intro pc i hi
    exact (hinv6.good pc i hi).1

end Fun

/-! ## Programs -/

section Prog

open CompCert4Lean.Common.Errors

variable {cfg : Cfg} {H : ident → signature → Prop}

/-- RTLgen output is well typed, and its functions agree with `H`, when
every CminorSel function is well typed for some variable typing. -/
theorem transl_program_wt {p : CminorSel.program} {p' : RTL.program}
    (hp : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs →
      ∃ venv, CminorSeltyping.wt_function cfg venv H f)
    (h : transl_program p = .OK p') :
    wt_program cfg p' ∧ ∀ i f, (i, Gfun (Internal f)) ∈ p'.prog_defs → FunAgrees H f := by
  unfold transl_program transform_partial_program transform_partial_program2 at h
  cases hd : transf_globdefs (fun _ f => transl_fundef f) (fun _ v => (Common.Errors.OK v : res Unit))
      p.prog_defs with
  | Error _ => simp [hd] at h
  | OK defs =>
      simp [hd] at h
      cases h
      have key : ∀ i fd', (i, Gfun fd') ∈ defs → ∃ fd, (i, Gfun fd) ∈ p.prog_defs ∧
          transl_fundef fd = Common.Errors.OK fd' := fun i fd' hm => transf_globdefs_mem _ _ _ _ hd i fd' hm
      have hfun : ∀ i f', (i, Gfun (Internal f')) ∈ defs →
          ∃ env, RTLtyping.wt_function cfg f' env ∧ FunAgrees H f' := by
        intro i f' hm
        obtain ⟨fd, hin, hfd⟩ := key i _ hm
        cases fd with
        | External ef =>
          simp only [transl_fundef, transf_partial_fundef] at hfd
          cases hfd
        | Internal f =>
            simp only [transl_fundef, transf_partial_fundef] at hfd
            cases hf : transl_function f with
            | Error _ => simp [hf] at hfd
            | OK g =>
                simp [hf] at hfd
                cases hfd
                obtain ⟨venv, hw⟩ := hp i f hin
                exact transl_function_wt hw hf
      refine ⟨fun i fd' hm => ?_, fun i f' hm => (hfun i f' hm).elim fun _ h => h.2⟩
      cases fd' with
      | External ef => exact wt_fundef_external ef
      | Internal f' =>
          obtain ⟨env, hw, -⟩ := hfun i f' hm
          exact wt_function_internal _ env hw

end Prog

end CompCert4Lean.Backend.RTLgentyping
