import CompCert4Lean.Cfrontend.Cminorgen
import CompCert4Lean.Backend.SelectionReady
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# Cminorgen produces `CmFunReady` Cminor

`CsFunReady` is the Csharpminor counterpart of `SelectionReady.CmFunReady`:
variables (`Evar`, `Sset` and call results) are parameters or temporaries,
`Sexit n` is below the number of enclosing `Sblock`s, `return e` only occurs
in functions with a result, and labels are distinct and defined.

Cminorgen copies variables, labels and gotos. It wraps each switch in one
block per case plus one (`transl_lblstmt`) and shifts exits over them
(`shift_exit`), and the switch table and default stay below that count
(`switch_table_lt`). `transl_program_ready` proves that every Cminor function
is `CmFunReady` when every Csharpminor function is `CsFunReady`.
-/

namespace CompCert4Lean.Cfrontend.CminorgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Csharpminor
open CompCert4Lean.Cfrontend.Cminorgen
open CompCert4Lean.Backend.SelectionReady (CmV CmReady cmLabels cmGotos CmFunReady)

/-! ## The Csharpminor predicate -/

/-- Every variable of a Csharpminor expression passes `V`. -/
def CsV (V : ident → Bool) : Csharpminor.expr → Prop
  | .Evar id => V id = true
  | .Eaddrof _ | .Econst _ => True
  | .Eunop _ a | .Eload _ a => CsV V a
  | .Ebinop _ a b => CsV V a ∧ CsV V b

mutual
  /-- Variables pass `V`, exits are below the block depth `d`, and `return e`
  only occurs when `R`. -/
  def CsReady (V : ident → Bool) (R : Prop) : Nat → Csharpminor.stmt → Prop
    | _, .Sskip | _, .Sreturn none | _, .Sgoto _ => True
    | _, .Sset id a => V id = true ∧ CsV V a
    | _, .Sstore _ a b => CsV V a ∧ CsV V b
    | _, .Scall optid _ fn args =>
        (∀ id, optid = some id → V id = true) ∧ CsV V fn ∧ ∀ a ∈ args, CsV V a
    | _, .Sbuiltin optid _ args => (∀ id, optid = some id → V id = true) ∧ ∀ a ∈ args, CsV V a
    | d, .Sseq s1 s2 => CsReady V R d s1 ∧ CsReady V R d s2
    | d, .Sifthenelse c s1 s2 => CsV V c ∧ CsReady V R d s1 ∧ CsReady V R d s2
    | d, .Sloop s | d, .Slabel _ s => CsReady V R d s
    | d, .Sblock s => CsReady V R (d + 1) s
    | d, .Sexit n => n < d
    | d, .Sswitch _ a ls => CsV V a ∧ LReady V R d ls
    | _, .Sreturn (some a) => R ∧ CsV V a

  def LReady (V : ident → Bool) (R : Prop) : Nat → Csharpminor.lbl_stmt → Prop
    | _, .LSnil => True
    | d, .LScons _ s ls => CsReady V R d s ∧ LReady V R d ls
end

mutual
  def csLabels : Csharpminor.stmt → List ident
    | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => csLabels s1 ++ csLabels s2
    | .Sloop s | .Sblock s => csLabels s
    | .Slabel l s => l :: csLabels s
    | .Sswitch _ _ ls => lsLabels ls
    | _ => []

  def lsLabels : Csharpminor.lbl_stmt → List ident
    | .LSnil => []
    | .LScons _ s ls => csLabels s ++ lsLabels ls
end

mutual
  def csGotos : Csharpminor.stmt → List ident
    | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => csGotos s1 ++ csGotos s2
    | .Sloop s | .Sblock s | .Slabel _ s => csGotos s
    | .Sgoto l => [l]
    | .Sswitch _ _ ls => lsGotos ls
    | _ => []

  def lsGotos : Csharpminor.lbl_stmt → List ident
    | .LSnil => []
    | .LScons _ s ls => csGotos s ++ lsGotos ls
end

/-- What RTLgen needs of a Csharpminor function, before Cminorgen. -/
def CsFunReady (f : Csharpminor.function) : Prop :=
  CsReady (fun x => decide (x ∈ f.fn_params ++ f.fn_temps)) (f.fn_sig.sig_res ≠ Xvoid) 0
      f.fn_body ∧
    (csLabels f.fn_body).Nodup ∧ ∀ g ∈ csGotos f.fn_body, g ∈ csLabels f.fn_body

/-! ## Expressions -/

variable {V : ident → Bool} {R : Prop}

theorem transl_expr_ready {cenv : compilenv} :
    ∀ {e : Csharpminor.expr} {te}, transl_expr cenv e = .OK te → CsV V e → CmV V te
  | .Evar _, te, h, hv => by simp only [transl_expr] at h; cases h; exact hv
  | .Eaddrof id, te, h, _ => by
      simp only [transl_expr] at h; cases h
      unfold var_addr; split <;> trivial
  | .Econst _, te, h, _ => by simp only [transl_expr] at h; cases h; trivial
  | .Eunop _ a, te, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i t1 h1; cases h; exact transl_expr_ready (e := a) (te := t1) h1 hv
  | .Eload _ a, te, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i t1 h1; cases h; exact transl_expr_ready (e := a) (te := t1) h1 hv
  | .Ebinop _ a b, te, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i t1 h1
        split at h
        · cases h
        · rename_i t2 h2
          cases h
          exact ⟨transl_expr_ready h1 hv.1, transl_expr_ready h2 hv.2⟩

theorem transl_exprlist_ready {cenv : compilenv} :
    ∀ {el : List Csharpminor.expr} {tl}, transl_exprlist cenv el = .OK tl →
      (∀ a ∈ el, CsV V a) → ∀ a ∈ tl, CmV V a
  | [], tl, h, _ => by simp only [transl_exprlist] at h; cases h; simp
  | e :: el, tl, h, hv => by
      simp only [transl_exprlist] at h
      split at h
      · cases h
      · rename_i t1 h1
        split at h
        · cases h
        · rename_i t2 h2
          cases h
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact transl_expr_ready h1 (hv e (by simp))
          · exact transl_exprlist_ready h2 (fun b hb => hv b (by simp [hb])) a ha

/-! ## Exits -/

/-- The number of source blocks in an exit environment. -/
def trueCount : List Bool → Nat
  | [] => 0
  | true :: e => trueCount e + 1
  | false :: e => trueCount e

theorem shift_exit_lt : ∀ (xe : List Bool) (n : Nat), n < trueCount xe →
    shift_exit xe n < xe.length
  | [], n, h => by simp [trueCount] at h
  | false :: e, n, h => by
      simp only [shift_exit, List.length_cons]
      exact Nat.succ_lt_succ (shift_exit_lt e n h)
  | true :: e, 0, _ => by simp [shift_exit]
  | true :: e, n + 1, h => by
      simp only [shift_exit, List.length_cons]
      exact Nat.succ_lt_succ (shift_exit_lt e n (by simpa [trueCount] using h))

def lsLen : Csharpminor.lbl_stmt → Nat
  | .LSnil => 0
  | .LScons _ _ ls => lsLen ls + 1

theorem switch_env_eq : ∀ (ls : Csharpminor.lbl_stmt) (xe : List Bool),
    switch_env ls xe = List.replicate (lsLen ls) false ++ xe
  | .LSnil, _ => rfl
  | .LScons _ _ ls, xe => by
      simp only [switch_env, lsLen, List.replicate_succ, List.cons_append]
      rw [switch_env_eq ls xe]

theorem trueCount_falses (m : Nat) (xe : List Bool) :
    trueCount (List.replicate m false ++ xe) = trueCount xe := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, trueCount, ih]

theorem switch_table_lt : ∀ (ls : Csharpminor.lbl_stmt) (j : Nat),
    (switch_table ls j).2 < j + lsLen ls + 1 ∧ ∀ c ∈ (switch_table ls j).1, c.2 < j + lsLen ls + 1
  | .LSnil, j => by simp [switch_table, lsLen]
  | .LScons none _ ls, j => by
      have ih := switch_table_lt ls (j + 1)
      simp only [switch_table, lsLen]
      revert ih
      generalize switch_table ls (j + 1) = r
      obtain ⟨tbl, dflt⟩ := r
      intro ih
      refine ⟨by omega, fun c hc => ?_⟩
      have := ih.2 c hc
      omega
  | .LScons (some n) _ ls, j => by
      have ih := switch_table_lt ls (j + 1)
      simp only [switch_table, lsLen]
      revert ih
      generalize switch_table ls (j + 1) = r
      obtain ⟨tbl, dflt⟩ := r
      intro ih
      refine ⟨by have := ih.1; dsimp only at this ⊢; omega, fun c hc => ?_⟩
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · dsimp only; omega
      · have := ih.2 c hc
        omega

/-! ## Statements -/

mutual
  theorem transl_stmt_ready {cenv : compilenv} :
      ∀ {s : Csharpminor.stmt} {xenv : List Bool} {d : Nat} {ts},
        transl_stmt cenv xenv s = .OK ts → CsReady V R d s → d ≤ trueCount xenv →
        CmReady V R xenv.length ts ∧ cmLabels ts = csLabels s ∧ cmGotos ts = csGotos s
    | .Sskip, xenv, d, ts, h, _, _ => by
        simp only [transl_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩
    | .Sset id e, xenv, d, ts, h, hr, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i te he; cases h
          exact ⟨⟨hr.1, transl_expr_ready he hr.2⟩, rfl, rfl⟩
    | .Sstore _ a b, xenv, d, ts, h, hr, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact ⟨⟨transl_expr_ready h1 hr.1, transl_expr_ready h2 hr.2⟩, rfl, rfl⟩
    | .Scall optid _ fn args, xenv, d, ts, h, hr, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact ⟨⟨hr.1, transl_expr_ready h1 hr.2.1, transl_exprlist_ready h2 hr.2.2⟩, rfl, rfl⟩
    | .Sbuiltin optid _ args, xenv, d, ts, h, hr, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t2 h2; cases h
          exact ⟨⟨hr.1, transl_exprlist_ready h2 hr.2⟩, rfl, rfl⟩
    | .Sseq s1 s2, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            obtain ⟨a1, b1, c1⟩ := transl_stmt_ready h1 hr.1 hd
            obtain ⟨a2, b2, c2⟩ := transl_stmt_ready h2 hr.2 hd
            exact ⟨⟨a1, a2⟩, by simp [cmLabels, csLabels, b1, b2],
              by simp [cmGotos, csGotos, c1, c2]⟩
    | .Sifthenelse e s1 s2, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i te he
          split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2; cases h
              obtain ⟨a1, b1, c1⟩ := transl_stmt_ready h1 hr.2.1 hd
              obtain ⟨a2, b2, c2⟩ := transl_stmt_ready h2 hr.2.2 hd
              exact ⟨⟨transl_expr_ready he hr.1, a1, a2⟩, by simp [cmLabels, csLabels, b1, b2],
                by simp [cmGotos, csGotos, c1, c2]⟩
    | .Sloop s, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          obtain ⟨a1, b1, c1⟩ := transl_stmt_ready h1 hr hd
          exact ⟨a1, by simp [cmLabels, csLabels, b1], by simp [cmGotos, csGotos, c1]⟩
    | .Sblock s, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          obtain ⟨a1, b1, c1⟩ := transl_stmt_ready (xenv := true :: xenv) (d := d + 1) h1 hr
            (by simp [trueCount]; omega)
          exact ⟨a1, by simp [cmLabels, csLabels, b1], by simp [cmGotos, csGotos, c1]⟩
    | .Sexit n, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h; cases h
        exact ⟨shift_exit_lt xenv n (Nat.lt_of_lt_of_le hr hd), rfl, rfl⟩
    | .Sswitch isLong e ls, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h
        have hst := switch_table_lt ls 0
        revert h hst
        generalize switch_table ls 0 = r
        obtain ⟨tbl, dflt⟩ := r
        intro h hst
        dsimp only at h hst
        split at h
        · cases h
        · rename_i te he
          rw [switch_env_eq] at h
          have hb : CmReady V R (xenv.length + lsLen ls + 1) (.Sswitch isLong te tbl dflt) :=
            ⟨transl_expr_ready he hr.1, by omega, fun c hc => by have := hst.2 c hc; omega⟩
          obtain ⟨a, l, g⟩ := transl_lblstmt_ready h hr.2 hd rfl
            (by simpa [Nat.add_comm, Nat.add_assoc] using hb)
          exact ⟨a, by rw [l]; simp [cmLabels, csLabels], by rw [g]; simp [cmGotos, csGotos]⟩
    | .Sreturn none, xenv, d, ts, h, _, _ => by
        simp only [transl_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩
    | .Sreturn (some e), xenv, d, ts, h, hr, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i te he; cases h
          exact ⟨⟨hr.1, transl_expr_ready he hr.2⟩, rfl, rfl⟩
    | .Slabel l s, xenv, d, ts, h, hr, hd => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          obtain ⟨a1, b1, c1⟩ := transl_stmt_ready h1 hr hd
          exact ⟨a1, by simp [cmLabels, csLabels, b1], by simp [cmGotos, csGotos, c1]⟩
    | .Sgoto l, xenv, d, ts, h, _, _ => by
        simp only [transl_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩

  theorem transl_lblstmt_ready {cenv : compilenv} :
      ∀ {ls : Csharpminor.lbl_stmt} {xe x : List Bool} {d : Nat} {body ts},
        transl_lblstmt cenv xe ls body = .OK ts → LReady V R d ls → d ≤ trueCount x →
        xe = List.replicate (lsLen ls) false ++ x →
        CmReady V R (lsLen ls + x.length + 1) body →
        CmReady V R x.length ts ∧ cmLabels ts = cmLabels body ++ lsLabels ls ∧
          cmGotos ts = cmGotos body ++ lsGotos ls
    | .LSnil, xe, x, d, body, ts, h, _, _, hx, hb => by
        simp only [transl_lblstmt] at h; cases h
        simp only [lsLen, Nat.zero_add] at hb
        exact ⟨⟨hb, trivial⟩, by simp [cmLabels, lsLabels], by simp [cmGotos, lsGotos]⟩
    | .LScons _ s ls, xe, x, d, body, ts, h, hr, hd, hx, hb => by
        simp only [transl_lblstmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          subst hx
          simp only [lsLen] at h1 h hb
          have hl : (List.replicate (lsLen ls + 1) false ++ x).length = lsLen ls + x.length + 1 := by
            simp; omega
          obtain ⟨a1, b1, c1⟩ := transl_stmt_ready h1 hr.1 (by rw [trueCount_falses]; exact hd)
          rw [hl] at a1
          have htail : (List.replicate (lsLen ls + 1) false ++ x).tail =
              List.replicate (lsLen ls) false ++ x := by simp [List.replicate_succ]
          rw [htail] at h
          obtain ⟨a, l, g⟩ := transl_lblstmt_ready h hr.2 hd rfl
            ⟨show CmReady V R (lsLen ls + x.length + 1 + 1) body by
              rw [show lsLen ls + x.length + 1 + 1 = lsLen ls + 1 + x.length + 1 by omega]; exact hb, a1⟩
          exact ⟨a, by rw [l]; simp [cmLabels, lsLabels, b1],
            by rw [g]; simp [cmGotos, lsGotos, c1]⟩
end

/-! ## Functions and programs -/

theorem transl_function_ready {f : Csharpminor.function} {f' : Backend.Cminor.function}
    (hr : CsFunReady f) (h : transl_function f = .OK f') : CmFunReady f' := by
  unfold transl_function at h
  dsimp only at h
  split at h
  · unfold transl_funbody at h
    split at h
    · cases h
    · rename_i body hb
      cases h
      obtain ⟨hs, hnd, hgo⟩ := hr
      obtain ⟨a, l, g⟩ := transl_stmt_ready (xenv := ([] : List Bool)) (d := 0) hb hs (Nat.le_refl _)
      exact ⟨a, by simpa [l] using hnd, by simpa [l, g] using hgo⟩
  · cases h

theorem transl_program_ready {p : Csharpminor.program} {p' : Backend.Cminor.program}
    (h : transl_program p = .OK p')
    (hr : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → CsFunReady f) :
    ∀ i f, (i, Gfun (Internal f)) ∈ p'.prog_defs → CmFunReady f := by
  unfold transl_program transform_partial_program transform_partial_program2 at h
  cases hd : transf_globdefs (fun _ f => transl_fundef f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at h
  | OK defs =>
      simp [hd] at h
      cases h
      intro i f hm
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
      cases fd with
      | External ef =>
          simp only [transl_fundef, transf_partial_fundef] at hfd
          cases hfd
      | Internal g =>
          simp only [transl_fundef, transf_partial_fundef] at hfd
          split at hfd
          · cases hfd
          · rename_i g' hg
            cases hfd
            exact transl_function_ready (hr i g hin) hg

end CompCert4Lean.Cfrontend.CminorgenReady
