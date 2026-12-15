import CompCert4Lean.Cfrontend.CshmgenReady

/-!
# SimplLocals preserves `ClFunReady`

SimplLocals turns lifted variables into temporaries that it declares
(`add_lifted`), rewrites `x = e` on a lifted `x` into `Sset`, and adds
parameter stores and debug annotations that only mention parameters. It keeps
every `break`, `continue`, `return`, label and goto in place.
`transf_program_ready` proves that every function of the output is
`ClFunReady` when every function of the input is.
-/

namespace CompCert4Lean.Cfrontend.SimplLocalsReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.SimplLocals
open CompCert4Lean.Cfrontend.CshmgenReady (TV ClReady ClLReady clLabels clLGotos clLLabels
  clGotos ClFunReady)

variable {V V' : ident → Bool} {R : Prop} {cenv : compilenv}

/-! ## Expressions -/

theorem simpl_expr_tv (hV : ∀ x, V x = true → V' x = true)
    (hc : ∀ x, VSet.mem x cenv = true → V' x = true) :
    ∀ a : expr, TV V a → TV V' (simpl_expr cenv a)
  | .Econst_int .., _ | .Econst_float .., _ | .Econst_single .., _ | .Econst_long .., _
  | .Esizeof .., _ | .Ealignof .., _ => rfl
  | .Evar id ty, _ => by
      simp only [simpl_expr]; split
      · rename_i hm; exact hc id hm
      · rfl
  | .Etempvar x ty, h => hV x h
  | .Ederef a _, h | .Eaddrof a _, h | .Eunop _ a _, h | .Ecast a _, h | .Efield a _ _, h =>
      simpl_expr_tv hV hc a h
  | .Ebinop _ a b _, h => by
      simp only [TV, SimplLocalsTy.exprVars, Bool.and_eq_true, simpl_expr] at h ⊢
      exact ⟨simpl_expr_tv hV hc a h.1, simpl_expr_tv hV hc b h.2⟩

theorem simpl_exprlist_tv (hV : ∀ x, V x = true → V' x = true)
    (hc : ∀ x, VSet.mem x cenv = true → V' x = true) {al : List expr}
    (h : ∀ a ∈ al, TV V a) : ∀ a ∈ simpl_exprlist cenv al, TV V' a := by
  intro a ha
  simp only [simpl_exprlist, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact simpl_expr_tv hV hc b (h b hb)

theorem make_cast_tv {a : expr} (ty) (h : TV V a) : TV V (make_cast a ty) := by
  unfold make_cast; split <;> exact h

/-! ## Flat wrappers -/

/-- `t` adds no exits, returns, labels or gotos to `s`. -/
def Wraps (V : ident → Bool) (R : Prop) (s t : statement) : Prop :=
  ∀ b c, ClReady V R b c s → ClReady V R b c t ∧ clLabels t = clLabels s ∧ clGotos t = clGotos s

theorem wraps_refl (s) : Wraps V R s s := fun _ _ h => ⟨h, rfl, rfl⟩

theorem wraps_trans {s t u} (h1 : Wraps V R s t) (h2 : Wraps V R t u) : Wraps V R s u :=
  fun b c h => by
    obtain ⟨a1, l1, g1⟩ := h1 b c h
    obtain ⟨a2, l2, g2⟩ := h2 b c a1
    exact ⟨a2, l2.trans l1, g2.trans g1⟩

/-- A statement with no exits, returns, labels or gotos. -/
def Flat (V : ident → Bool) (R : Prop) (s : statement) : Prop :=
  ∀ b c, ClReady V R b c s ∧ clLabels s = [] ∧ clGotos s = []

theorem wraps_seq {x s} (hx : Flat V R x) : Wraps V R s (.Ssequence x s) := fun b c h => by
  obtain ⟨a, l, g⟩ := hx b c
  exact ⟨⟨a, h⟩, by simp [clLabels, l], by simp [clGotos, g]⟩

theorem debug_temp_flat {id ty} (h : V id = true) : Flat V R (Sdebug_temp id ty) := by
  refine fun _ _ => ⟨?_, rfl, rfl⟩
  simp only [Sdebug_temp, ClReady]
  exact ⟨fun _ hn => (nomatch hn), by simpa [TV, SimplLocalsTy.exprVars] using h⟩

theorem debug_var_flat {id ty} : Flat V R (Sdebug_var id ty) := by
  refine fun _ _ => ⟨?_, rfl, rfl⟩
  simp only [Sdebug_var, ClReady]
  exact ⟨fun _ hn => (nomatch hn), by simp [TV, SimplLocalsTy.exprVars]⟩

theorem Sset_debug_flat {cfg id ty} {a : expr} (hid : V id = true) (ha : TV V a) :
    Flat V R (Sset_debug cfg id ty a) := by
  unfold Sset_debug
  split
  · intro b c
    exact ⟨⟨⟨hid, make_cast_tv ty ha⟩, (debug_temp_flat hid b c).1⟩, rfl, rfl⟩
  · exact fun _ _ => ⟨⟨hid, make_cast_tv ty ha⟩, rfl, rfl⟩

theorem add_debug_vars_wraps (cfg vars s) : Wraps V R s (add_debug_vars cfg vars s) := by
  unfold add_debug_vars
  split
  · induction vars with
    | nil => exact wraps_refl s
    | cons p ps ih =>
        simp only [List.foldr_cons, add_debug_var]
        exact wraps_trans ih (wraps_seq debug_var_flat)
  · exact wraps_refl s

theorem add_debug_params_wraps (cfg params s) (hp : ∀ p ∈ params, V p.1 = true) :
    Wraps V R s (add_debug_params cfg params s) := by
  unfold add_debug_params
  split
  · induction params with
    | nil => exact wraps_refl s
    | cons p ps ih =>
        simp only [List.foldr_cons, add_debug_param]
        exact wraps_trans (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))
          (wraps_seq (debug_temp_flat (hp p List.mem_cons_self)))
  · exact wraps_refl s

theorem store_params_wraps : ∀ (params : List (ident × Ctypes.type)) s,
    (∀ p ∈ params, V p.1 = true) → Wraps V R s (store_params cenv params s)
  | [], s, _ => wraps_refl s
  | (id, ty) :: ps, s, hp => by
      have ih := store_params_wraps ps s (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      have hid : V id = true := hp (id, ty) List.mem_cons_self
      simp only [store_params, X86.Conventions1.parameter_needs_normalization]
      split
      · exact ih
      · refine wraps_trans ih (wraps_seq fun _ _ => ⟨⟨rfl, ?_⟩, rfl, rfl⟩)
        simpa [TV, SimplLocalsTy.exprVars] using hid

/-! ## Statements -/

set_option hygiene false in
/-- Peel one `match … with | .Error => … | .OK x => …` off `h`. -/
local macro "peel " x:ident hx:ident : tactic => `(tactic| (
  split at h
  · cases h
  rename_i $x:ident $hx:ident))

mutual
theorem simpl_stmt_ready {cfg} (hV : ∀ x, V x = true → V' x = true)
    (hc : ∀ x, VSet.mem x cenv = true → V' x = true) :
    ∀ {b c : Bool} (s : statement) {s'}, simpl_stmt cfg cenv s = .OK s' → ClReady V R b c s →
      ClReady V' R b c s' ∧ clLabels s' = clLabels s ∧ clGotos s' = clGotos s
  | _, _, .Sskip, s', h, _ | _, _, .Sgoto _, s', h, _ | _, _, .Sreturn none, s', h, _
  | _, _, .Sbreak, s', h, _ | _, _, .Scontinue, s', h, _ => by
      simp only [simpl_stmt] at h; cases h; exact ⟨‹_›, rfl, rfl⟩
  | b, c, .Sassign a1 a2, s', h, hr => by
      simp only [simpl_stmt] at h
      split at h
      · rename_i id hid
        cases h
        have hm : VSet.mem id cenv = true := by
          unfold is_liftable_var at hid; split at hid
          · split at hid
            · cases hid; assumption
            · cases hid
          · cases hid
        obtain ⟨a, l, g⟩ := Sset_debug_flat (V := V') (R := R) (cfg := cfg) (ty := typeof a1)
          (hc id hm) (simpl_expr_tv hV hc a2 hr.2) b c
        exact ⟨a, l, g⟩
      · cases h
        exact ⟨⟨simpl_expr_tv hV hc a1 hr.1, simpl_expr_tv hV hc a2 hr.2⟩, rfl, rfl⟩
  | _, _, .Sset id a, s', h, hr => by
      simp only [simpl_stmt] at h
      peel u hu
      cases h; exact ⟨⟨hV id hr.1, simpl_expr_tv hV hc a hr.2⟩, rfl, rfl⟩
  | _, _, .Scall x a al, s', h, hr => by
      simp only [simpl_stmt] at h
      peel u hu
      cases h
      exact ⟨⟨fun id hx => hV id (hr.1 id hx), simpl_expr_tv hV hc a hr.2.1,
        simpl_exprlist_tv hV hc hr.2.2⟩, rfl, rfl⟩
  | _, _, .Sbuiltin x ef tys al, s', h, hr => by
      simp only [simpl_stmt] at h
      peel u hu
      cases h
      exact ⟨⟨fun id hx => hV id (hr.1 id hx), simpl_exprlist_tv hV hc hr.2⟩, rfl, rfl⟩
  | _, _, .Ssequence s1 s2, s', h, hr => by
      simp only [simpl_stmt] at h
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := simpl_stmt_ready hV hc s1 h1 hr.1
      obtain ⟨a2, b2, c2⟩ := simpl_stmt_ready hV hc s2 h2 hr.2
      exact ⟨⟨a1, a2⟩, by simp [clLabels, b1, b2], by simp [clGotos, c1, c2]⟩
  | _, _, .Sifthenelse e s1 s2, s', h, hr => by
      simp only [simpl_stmt] at h
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := simpl_stmt_ready hV hc s1 h1 hr.2.1
      obtain ⟨a2, b2, c2⟩ := simpl_stmt_ready hV hc s2 h2 hr.2.2
      exact ⟨⟨simpl_expr_tv hV hc e hr.1, a1, a2⟩, by simp [clLabels, b1, b2],
        by simp [clGotos, c1, c2]⟩
  | _, _, .Sloop s1 s2, s', h, hr => by
      simp only [simpl_stmt] at h
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := simpl_stmt_ready hV hc s1 h1 hr.1
      obtain ⟨a2, b2, c2⟩ := simpl_stmt_ready hV hc s2 h2 hr.2
      exact ⟨⟨a1, a2⟩, by simp [clLabels, b1, b2], by simp [clGotos, c1, c2]⟩
  | _, _, .Sreturn (some e), s', h, hr => by
      simp only [simpl_stmt] at h
      cases h
      exact ⟨⟨hr.1, simpl_expr_tv hV hc e hr.2⟩, rfl, rfl⟩
  | _, _, .Sswitch a sl, s', h, hr => by
      simp only [simpl_stmt] at h
      peel t ht
      cases h
      obtain ⟨a1, b1, c1⟩ := simpl_lblstmt_ready hV hc sl ht hr.2
      exact ⟨⟨simpl_expr_tv hV hc a hr.1, a1⟩, by simp [clLabels, b1], by simp [clGotos, c1]⟩
  | _, _, .Slabel l s, s', h, hr => by
      simp only [simpl_stmt] at h
      peel t ht
      cases h
      obtain ⟨a1, b1, c1⟩ := simpl_stmt_ready hV hc s ht hr
      exact ⟨a1, by simp [clLabels, b1], by simp [clGotos, c1]⟩

theorem simpl_lblstmt_ready {cfg} (hV : ∀ x, V x = true → V' x = true)
    (hc : ∀ x, VSet.mem x cenv = true → V' x = true) :
    ∀ {c : Bool} (sl : labeled_statements) {sl'}, simpl_lblstmt cfg cenv sl = .OK sl' →
      ClLReady V R c sl →
      ClLReady V' R c sl' ∧ clLLabels sl' = clLLabels sl ∧ clLGotos sl' = clLGotos sl
  | _, .LSnil, sl', h, _ => by
      simp only [simpl_lblstmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩
  | _, .LScons n s sl, sl', h, hr => by
      simp only [simpl_lblstmt] at h
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := simpl_stmt_ready hV hc s h1 hr.1
      obtain ⟨a2, b2, c2⟩ := simpl_lblstmt_ready hV hc sl h2 hr.2
      exact ⟨⟨a1, a2⟩, by simp [clLLabels, b1, b2], by simp [clLGotos, c1, c2]⟩
end

/-! ## Functions and programs -/

theorem transf_function_ready {cfg} {f f' : function} (hr : ClFunReady f)
    (e : transf_function cfg f = .OK f') : ClFunReady f' := by
  unfold transf_function at e
  dsimp only at e
  split at e
  · split at e
    · cases e
    · rename_i body hbody
      cases e
      obtain ⟨hs, hnd, hgo⟩ := hr
      have hV : ∀ x, decide (x ∈ f.fn_params.map Prod.fst ++ f.fn_temps.map Prod.fst) = true →
          decide (x ∈ f.fn_params.map Prod.fst ++
            (add_lifted (cenv_for f) f.fn_vars f.fn_temps).map Prod.fst) = true := by
        intro x hx
        simp only [add_lifted, List.map_append, List.mem_append, decide_eq_true_eq] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      have hc : ∀ x : ident, VSet.mem x (cenv_for f) = true →
          decide (x ∈ f.fn_params.map Prod.fst ++
            (add_lifted (cenv_for f) f.fn_vars f.fn_temps).map Prod.fst) = true := by
        intro x hm
        have hd : x ∈ f.fn_params.map Prod.fst ∨ x ∈ f.fn_vars.map Prod.fst := by
          simpa [SimplLocalsTy.names] using SimplLocalsTy.cenv_domain hm
        simp only [add_lifted, List.map_append, List.mem_append, decide_eq_true_eq]
        rcases hd with hd | hd
        · exact Or.inl hd
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
          exact Or.inr (Or.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, hm⟩)))
      have hp : ∀ p ∈ f.fn_params, decide (p.1 ∈ f.fn_params.map Prod.fst ++
          (add_lifted (cenv_for f) f.fn_vars f.fn_temps).map Prod.fst) = true := by
        intro p hp
        simp only [List.mem_append, decide_eq_true_eq]
        exact Or.inl (List.mem_map_of_mem hp)
      obtain ⟨a1, l1, g1⟩ := simpl_stmt_ready hV hc _ hbody hs
      obtain ⟨a, l, g⟩ := wraps_trans (add_debug_vars_wraps cfg _ _)
        (wraps_trans (store_params_wraps _ _ hp) (add_debug_params_wraps cfg _ _ hp)) false false a1
      refine ⟨a, ?_, ?_⟩
      · rw [l, l1]; exact hnd
      · rw [l, l1, g, g1]; exact hgo
  · cases e

/-- Every function of the SimplLocals output is `ClFunReady` when every
function of its input is. -/
theorem transf_program_ready {cfg} {p p' : program}
    (hr : ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs → ClFunReady f)
    (e : transf_program cfg p = .OK p') :
    ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p'.prog_defs → ClFunReady f := by
  unfold transf_program transform_partial_program transform_partial_program2 at e
  split at e
  · cases e
  · rename_i q hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq; cases e
      intro i g' hm
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
      cases fd with
      | Internal g =>
          simp only [SimplLocals.transf_fundef] at hfd
          split at hfd
          · cases hfd
          · rename_i g'' hg
            cases hfd
            exact transf_function_ready (hr i g hin) hg
      | External => simp only [SimplLocals.transf_fundef] at hfd; cases hfd

end CompCert4Lean.Cfrontend.SimplLocalsReady
