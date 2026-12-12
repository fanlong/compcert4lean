import CompCert4Lean.Backend.CSEproof
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# CSE preserves RTL well-typedness

The invariant is a typing `tv` of value numbers. It is consistent with
the register map and with every equation. The analysis preserves the
invariant, so it holds at every program point of the fixpoint. Every
rewrite of `transf_instr` is then well typed.

A direct call to an `EF_runtime` helper is numbered as a `Builtin`. That
needs the call-site signature to agree with the helper's declared signature.
`RuntimeCallsAgree` assumes this. Without it CSE can produce ill-typed code;
see `tests/typing/CSESignature.lean`.
-/

namespace CompCert4Lean.Backend.CSEtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.CSE
open CompCert4Lean.Backend.CSEdomain
open CompCert4Lean.Backend.CSEproof
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Backend.ValueDomain

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Builtins
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.X86.Op
open CompCert4Lean.X86.CombineOp (combine_cond combine_addr combine_op)

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig
private abbrev reg := CompCert4Lean.Backend.Registers.reg

/-! ## The typing invariant -/

def rhs_res_ty : rhs → typ
  | .Op op _ => (type_of_operation op).2
  | .Load chunk _ _ _ => type_of_chunk chunk
  | .Builtin bf _ => proj_sig_res (builtin_function_sig bf)

def rhs_args_wt (tv : valnum → typ) : rhs → Prop
  | .Op op vl => vl.map tv = (type_of_operation op).1
  | .Load _ addr vl _ => vl.map tv = type_of_addressing addr
  | .Builtin _ _ => True

def eq_wt (tv : valnum → typ) : equation → Prop
  | .Eq v _ rh => rhs_args_wt tv rh ∧ tv v = rhs_res_ty rh

structure TNum (env : regenv) (tv : valnum → typ) (n : numbering) : Prop where
  wf : wf_numbering n
  reg : ∀ r v, PTree.get r n.num_reg = some v → tv v = env r
  eqs : ∀ e, e ∈ n.num_eqs → eq_wt tv e

/-! ## Map lemmas -/

private theorem tget_set_same {A : Type} (r : positive) (x : A) (m : PTree.t A) :
    PTree.get r (PTree.set r x m) = some x := PTree.gss r x m

private theorem tget_set_other {A : Type} {r r' : positive} (x : A) (m : PTree.t A)
    (h : r ≠ r') : PTree.get r (PTree.set r' x m) = PTree.get r m := PTree.gso x m h

private theorem tget_remove {A : Type} {r r' : positive} {x : A} (m : PTree.t A) :
    PTree.get r (PTree.remove r' m) = some x → r ≠ r' ∧ PTree.get r m = some x := by
  intro h
  by_cases hr : r = r'
  · subst hr
    rw [@PTree.grs_proof A r m] at h
    cases h
  · rw [@PTree.gro_proof A r r' m hr] at h
    exact ⟨hr, h⟩

private theorem mget_set {A : Type} (i j : positive) (x : A) (m : PMap.t A) :
    PMap.get i (PMap.set j x m) = if i = j then x else PMap.get i m := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact PMap.gss i x m
  · simp only [h, ite_false]; exact PMap.gso x m h

/-! ## Value-number typings and freshness -/

open Classical in
noncomputable def upd (tv : valnum → typ) (k : valnum) (t : typ) : valnum → typ :=
  fun w => if w = k then t else tv w

private theorem upd_same (tv : valnum → typ) (k : valnum) (t : typ) : upd tv k t k = t := by
  simp [upd]

private theorem upd_lt (tv : valnum → typ) (k : valnum) (t : typ) (w : valnum)
    (h : Plt w k) : upd tv k t w = tv w := by
  have : w ≠ k := Plt_ne _ _ h
  simp [upd, this]

private theorem map_agree {tv tv' : valnum → typ} {next : valnum} (vl : List valnum)
    (hagree : ∀ w, Plt w next → tv' w = tv w) (hvl : ∀ w, w ∈ vl → Plt w next) :
    vl.map tv' = vl.map tv :=
  List.map_congr_left (fun w hw => hagree w (hvl w hw))

private theorem rhs_args_agree {tv tv' : valnum → typ} {next : valnum} (rh : rhs)
    (hagree : ∀ w, Plt w next → tv' w = tv w) (hwf : wf_rhs next rh)
    (h : rhs_args_wt tv rh) : rhs_args_wt tv' rh := by
  cases rh with
  | Op op vl =>
      change vl.map tv' = _
      rw [map_agree vl hagree hwf]; exact h
  | Load chunk addr vl p =>
      change vl.map tv' = _
      rw [map_agree vl hagree hwf]; exact h
  | Builtin bf args => trivial

private theorem eq_wt_agree {tv tv' : valnum → typ} {next : valnum} (e : equation)
    (hagree : ∀ w, Plt w next → tv' w = tv w) (hwf : wf_equation next e)
    (h : eq_wt tv e) : eq_wt tv' e := by
  cases e with
  | Eq v s rh =>
      obtain ⟨hlt, hrhs⟩ := hwf
      obtain ⟨ha, hr⟩ := h
      exact ⟨rhs_args_agree rh hagree hrhs ha, by rw [hagree v hlt]; exact hr⟩

private theorem ple_succ' (p : positive) : Ple p (PArith.BinPos.Pos.succ p) :=
  Nat.le_of_lt (Plt_succ p)

private theorem plt_ple_trans' {a b c : positive} (h1 : Plt a b) (h2 : Ple b c) : Plt a c :=
  Plt_Ple_trans a b c h1 h2

private theorem ple_trans' {a b c : positive} (h1 : Ple a b) (h2 : Ple b c) : Ple a c :=
  Ple_trans a b c h1 h2

theorem empty_typed (env : regenv) (tv : valnum → typ) : TNum env tv empty_numbering := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he; cases he
  · intro r v h
    change PTree.get r (PTree.empty valnum) = some v at h
    rw [PTree.gempty valnum r] at h; cases h
  · intro r v h
    change r ∈ PMap.get v (PMap.init ([] : List reg)) at h
    rw [PMap.gi v ([] : List reg)] at h; cases h
  · intro r v h
    change PTree.get r (PTree.empty valnum) = some v at h
    rw [PTree.gempty valnum r] at h; cases h
  · intro e he; cases he

/-! ## Numbering operations preserve the invariant -/

theorem valnum_reg_typed {env : regenv} {tv : valnum → typ} {n n' : numbering} {r : reg}
    {v : valnum} (h : TNum env tv n) (hv : valnum_reg n r = (n', v)) :
    ∃ tv', TNum env tv' n' ∧ tv' v = env r ∧ Plt v n'.num_next ∧
      Ple n.num_next n'.num_next ∧ ∀ w, Plt w n.num_next → tv' w = tv w := by
  unfold valnum_reg at hv
  cases hget : PTree.get r n.num_reg with
  | some v' =>
      simp only [hget] at hv
      cases hv
      exact ⟨tv, h, h.reg r _ hget, h.wf.wf_num_reg r _ hget, Ple_refl _, fun _ _ => rfl⟩
  | none =>
      simp only [hget] at hv
      cases hv
      have hagree : ∀ w, Plt w n.num_next → upd tv n.num_next (env r) w = tv w :=
        fun w hw => upd_lt _ _ _ w hw
      refine ⟨upd tv n.num_next (env r), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, upd_same _ _ _,
        Plt_succ _, ple_succ' _, hagree⟩
      · intro e he
        exact wf_equation_incr _ _ e (h.wf.wf_num_eqs e he) (ple_succ' _)
      · intro r0 v0 h0
        by_cases hr : r0 = r
        · subst hr
          rw [tget_set_same] at h0
          cases h0
          exact Plt_succ _
        · rw [tget_set_other _ _ hr] at h0
          exact Plt_trans_succ _ _ (h.wf.wf_num_reg r0 v0 h0)
      · intro r0 v0 h0
        change r0 ∈ PMap.get v0 (PMap.set n.num_next [r] n.num_val) at h0
        rw [mget_set (A := List reg) v0 n.num_next] at h0
        by_cases hv0 : v0 = n.num_next
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)] at h0
          have h0 := List.mem_singleton.mp h0
          subst h0 hv0
          exact tget_set_same _ _ _
        · simp only [hv0, ite_false] at h0
          have hold := h.wf.wf_num_val r0 v0 h0
          have hr : r0 ≠ r := by
            intro hr; subst hr; rw [hget] at hold; cases hold
          change PTree.get r0 (PTree.set r n.num_next n.num_reg) = some v0
          rw [tget_set_other _ _ hr]; exact hold
      · intro r0 v0 h0
        change PTree.get r0 (PTree.set r n.num_next n.num_reg) = some v0 at h0
        by_cases hr : r0 = r
        · subst hr
          rw [tget_set_same] at h0
          cases h0
          exact upd_same _ _ _
        · rw [tget_set_other _ _ hr] at h0
          rw [hagree v0 (h.wf.wf_num_reg r0 v0 h0)]
          exact h.reg r0 v0 h0
      · intro e he
        exact eq_wt_agree e hagree (h.wf.wf_num_eqs e he) (h.eqs e he)

theorem valnum_regs_typed {env : regenv} :
    ∀ (rs : List reg) {tv : valnum → typ} {n n' : numbering} {vs : List valnum},
      TNum env tv n → valnum_regs n rs = (n', vs) →
      ∃ tv', TNum env tv' n' ∧ vs.map tv' = rs.map env ∧ (∀ w, w ∈ vs → Plt w n'.num_next) ∧
        Ple n.num_next n'.num_next ∧ ∀ w, Plt w n.num_next → tv' w = tv w
  | [], tv, n, n', vs, h, hv => by
      simp only [valnum_regs] at hv
      cases hv
      refine ⟨tv, h, rfl, ?_, Ple_refl _, fun _ _ => rfl⟩
      intro w hw; simp at hw
  | r :: rs, tv, n, n', vs, h, hv => by
      simp only [valnum_regs] at hv
      cases h1 : valnum_reg n r with
      | mk n1 v1 =>
          cases h2 : valnum_regs n1 rs with
          | mk ns vs' =>
              simp only [h1, h2] at hv
              cases hv
              obtain ⟨tv1, ht1, hv1, hlt1, hple1, hag1⟩ := valnum_reg_typed h h1
              obtain ⟨tv2, ht2, hvs2, hlt2, hple2, hag2⟩ := valnum_regs_typed rs ht1 h2
              refine ⟨tv2, ht2, ?_, ?_, ple_trans' hple1 hple2, ?_⟩
              · simp only [List.map_cons, hvs2]
                rw [hag2 v1 hlt1, hv1]; rfl
              · intro w hw
                rcases List.mem_cons.mp hw with hw | hw
                · subst hw; exact plt_ple_trans' hlt1 hple2
                · exact hlt2 w hw
              · intro w hw
                rw [hag2 w (plt_ple_trans' hw hple1), hag1 w hw]

theorem valnum_builtin_arg_typed {env : regenv} :
    ∀ (a : builtin_arg reg) {tv : valnum → typ} {n n' : numbering} {a' : builtin_arg valnum},
      TNum env tv n → valnum_builtin_arg n a = (n', a') →
      ∃ tv', TNum env tv' n' ∧ (∀ w, w ∈ params_of_builtin_arg a' → Plt w n'.num_next) ∧
        Ple n.num_next n'.num_next ∧ ∀ w, Plt w n.num_next → tv' w = tv w
  | .BA r, tv, n, n', a', h, hv => by
      simp only [valnum_builtin_arg] at hv
      cases h1 : valnum_reg n r with
      | mk n1 v1 =>
          simp only [h1] at hv
          cases hv
          obtain ⟨tv1, ht1, _, hlt1, hple1, hag1⟩ := valnum_reg_typed h h1
          refine ⟨tv1, ht1, ?_, hple1, hag1⟩
          intro w hw
          simp only [params_of_builtin_arg, List.mem_singleton] at hw
          subst hw; exact hlt1
  | .BA_splitlong a1 a2, tv, n, n', a', h, hv => by
      simp only [valnum_builtin_arg] at hv
      cases h1 : valnum_builtin_arg n a1 with
      | mk n1 v1 =>
          cases h2 : valnum_builtin_arg n1 a2 with
          | mk n2 v2 =>
              simp only [h1, h2] at hv
              cases hv
              obtain ⟨tv1, ht1, hlt1, hple1, hag1⟩ := valnum_builtin_arg_typed a1 h h1
              obtain ⟨tv2, ht2, hlt2, hple2, hag2⟩ := valnum_builtin_arg_typed a2 ht1 h2
              refine ⟨tv2, ht2, ?_, ple_trans' hple1 hple2, ?_⟩
              · intro w hw
                simp only [params_of_builtin_arg, List.mem_append] at hw
                rcases hw with hw | hw
                · exact plt_ple_trans' (hlt1 w hw) hple2
                · exact hlt2 w hw
              · intro w hw
                rw [hag2 w (plt_ple_trans' hw hple1), hag1 w hw]
  | .BA_addptr a1 a2, tv, n, n', a', h, hv => by
      simp only [valnum_builtin_arg] at hv
      cases h1 : valnum_builtin_arg n a1 with
      | mk n1 v1 =>
          cases h2 : valnum_builtin_arg n1 a2 with
          | mk n2 v2 =>
              simp only [h1, h2] at hv
              cases hv
              obtain ⟨tv1, ht1, hlt1, hple1, hag1⟩ := valnum_builtin_arg_typed a1 h h1
              obtain ⟨tv2, ht2, hlt2, hple2, hag2⟩ := valnum_builtin_arg_typed a2 ht1 h2
              refine ⟨tv2, ht2, ?_, ple_trans' hple1 hple2, ?_⟩
              · intro w hw
                simp only [params_of_builtin_arg, List.mem_append] at hw
                rcases hw with hw | hw
                · exact plt_ple_trans' (hlt1 w hw) hple2
                · exact hlt2 w hw
              · intro w hw
                rw [hag2 w (plt_ple_trans' hw hple1), hag1 w hw]
  | .BA_int _, tv, n, n', a', h, hv
  | .BA_long _, tv, n, n', a', h, hv
  | .BA_float _, tv, n, n', a', h, hv
  | .BA_single _, tv, n, n', a', h, hv
  | .BA_loadstack _ _, tv, n, n', a', h, hv
  | .BA_addrstack _, tv, n, n', a', h, hv
  | .BA_loadglobal _ _ _, tv, n, n', a', h, hv
  | .BA_addrglobal _ _, tv, n, n', a', h, hv => by
      simp only [valnum_builtin_arg] at hv
      cases hv
      exact ⟨tv, h, fun _ hw => by simp [params_of_builtin_arg] at hw, Ple_refl _,
        fun _ _ => rfl⟩

theorem valnum_builtin_args_typed {env : regenv} :
    ∀ (al : List (builtin_arg reg)) {tv : valnum → typ} {n n' : numbering}
      {al' : List (builtin_arg valnum)},
      TNum env tv n → valnum_builtin_args n al = (n', al') →
      ∃ tv', TNum env tv' n' ∧ (∀ w, w ∈ params_of_builtin_args al' → Plt w n'.num_next) ∧
        Ple n.num_next n'.num_next ∧ ∀ w, Plt w n.num_next → tv' w = tv w
  | [], tv, n, n', al', h, hv => by
      simp only [valnum_builtin_args] at hv
      cases hv
      exact ⟨tv, h, fun _ hw => by simp [params_of_builtin_args] at hw, Ple_refl _,
        fun _ _ => rfl⟩
  | a :: al, tv, n, n', al', h, hv => by
      simp only [valnum_builtin_args] at hv
      cases h1 : valnum_builtin_arg n a with
      | mk n1 v1 =>
          cases h2 : valnum_builtin_args n1 al with
          | mk n2 v2 =>
              simp only [h1, h2] at hv
              cases hv
              obtain ⟨tv1, ht1, hlt1, hple1, hag1⟩ := valnum_builtin_arg_typed a h h1
              obtain ⟨tv2, ht2, hlt2, hple2, hag2⟩ := valnum_builtin_args_typed al ht1 h2
              refine ⟨tv2, ht2, ?_, ple_trans' hple1 hple2, ?_⟩
              · intro w hw
                simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hw
                rcases hw with hw | hw
                · exact plt_ple_trans' (hlt1 w hw) hple2
                · exact hlt2 w hw
              · intro w hw
                rw [hag2 w (plt_ple_trans' hw hple1), hag1 w hw]

/-- Binding `rd` to an existing value number of the right type. -/
theorem assign_typed {env : regenv} {tv : valnum → typ} {n : numbering} {rd : reg}
    {v : valnum} (h : TNum env tv n) (hv : Plt v n.num_next) (ht : tv v = env rd) :
    TNum env tv (numbering.mk n.num_next n.num_eqs (PTree.set rd v n.num_reg)
      (update_reg n rd v)) := by
  refine ⟨⟨h.wf.wf_num_eqs, ?_, ?_⟩, ?_, h.eqs⟩
  · intro r0 v0 h0
    change PTree.get r0 (PTree.set rd v n.num_reg) = some v0 at h0
    by_cases hr : r0 = rd
    · subst hr; rw [tget_set_same] at h0; cases h0; exact hv
    · rw [tget_set_other _ _ hr] at h0; exact h.wf.wf_num_reg r0 v0 h0
  · intro r0 v0 h0
    exact update_reg_charact n rd v r0 v0 h.wf h0
  · intro r0 v0 h0
    change PTree.get r0 (PTree.set rd v n.num_reg) = some v0 at h0
    by_cases hr : r0 = rd
    · subst hr; rw [tget_set_same] at h0; cases h0; exact ht
    · rw [tget_set_other _ _ hr] at h0; exact h.reg r0 v0 h0

private theorem compat_res_args {rh rh' : rhs} (hc : rhs_compat rh rh') (tv : valnum → typ) :
    rhs_res_ty rh' = rhs_res_ty rh ∧ (rhs_args_wt tv rh' ↔ rhs_args_wt tv rh) := by
  cases hc <;> exact ⟨rfl, Iff.rfl⟩

theorem add_rhs_typed {env : regenv} {tv : valnum → typ} {n : numbering} {rd : reg}
    {rh : rhs} (h : TNum env tv n) (hwf : wf_rhs n.num_next rh) (hargs : rhs_args_wt tv rh)
    (hres : env rd = rhs_res_ty rh) : ∃ tv', TNum env tv' (add_rhs n rd rh) := by
  unfold add_rhs
  cases hf : find_valnum_rhs rh n.num_eqs with
  | some vres =>
      obtain ⟨rh', hin, hc⟩ := find_valnum_rhs_charact rh vres n.num_eqs hf
      have hwt := h.eqs _ hin
      have hlt := (h.wf.wf_num_eqs _ hin).1
      refine ⟨tv, assign_typed h hlt ?_⟩
      rw [hwt.2, (compat_res_args hc tv).1, hres]
  | none =>
      let tv' := upd tv n.num_next (env rd)
      have hagree : ∀ w, Plt w n.num_next → tv' w = tv w := fun w hw => upd_lt _ _ _ w hw
      let n1 : numbering :=
        { num_next := PArith.BinPos.Pos.succ n.num_next
          num_eqs := .Eq n.num_next true rh :: n.num_eqs
          num_reg := n.num_reg
          num_val := n.num_val }
      have h1 : TNum env tv' n1 := by
        refine ⟨⟨?_, ?_, h.wf.wf_num_val⟩, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst he
            exact ⟨Plt_succ _, fun w hw => Plt_trans_succ _ _ (hwf w hw)⟩
          · exact wf_equation_incr _ _ e (h.wf.wf_num_eqs e he) (ple_succ' _)
        · intro r0 v0 h0
          exact Plt_trans_succ _ _ (h.wf.wf_num_reg r0 v0 h0)
        · intro r0 v0 h0
          rw [hagree v0 (h.wf.wf_num_reg r0 v0 h0)]
          exact h.reg r0 v0 h0
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst he
            exact ⟨rhs_args_agree rh hagree hwf hargs, by
              show upd tv n.num_next (env rd) n.num_next = _
              rw [upd_same]; exact hres⟩
          · exact eq_wt_agree e hagree (h.wf.wf_num_eqs e he) (h.eqs e he)
      exact ⟨tv', assign_typed (n := n1) h1 (Plt_succ _) (upd_same _ _ _)⟩

/-- Typing of an operation's result register, covering moves. -/
def OpTyped (env : regenv) (op : operation) (args : List reg) (rd : reg) : Prop :=
  (op = Omove ∧ ∃ r, args = [r] ∧ env rd = env r) ∨
  (op ≠ Omove ∧ args.map env = (type_of_operation op).1 ∧ env rd = (type_of_operation op).2)

theorem add_op_typed {env : regenv} {tv : valnum → typ} {n : numbering} {rd : reg}
    {op : operation} {rs : List reg} (h : TNum env tv n) (hwt : OpTyped env op rs rd) :
    ∃ tv', TNum env tv' (add_op n rd op rs) := by
  rcases hwt with ⟨hop, r, hrs, hty⟩ | ⟨hop, hargs, hres⟩
  · subst hop hrs
    unfold add_op
    simp only [is_move_operation]
    cases h1 : valnum_reg n r with
    | mk n1 v =>
        obtain ⟨tv1, ht1, hv, hlt, _, _⟩ := valnum_reg_typed h h1
        exact ⟨tv1, assign_typed ht1 hlt (by rw [hv, hty])⟩
  · unfold add_op
    have hmove : is_move_operation op rs = none := by
      unfold is_move_operation
      split
      · exact absurd rfl hop
      · rfl
    rw [hmove]
    cases h1 : valnum_regs n rs with
    | mk n1 vs =>
        obtain ⟨tv1, ht1, hvs, hlt, _, _⟩ := valnum_regs_typed rs h h1
        exact add_rhs_typed ht1 hlt (show vs.map tv1 = _ by rw [hvs, hargs]) hres

theorem add_load_typed {env : regenv} {tv : valnum → typ} {n : numbering} {rd : reg}
    {chunk : memory_chunk} {addr : addressing} {rs : List reg} {p : aptr}
    (h : TNum env tv n) (hargs : rs.map env = type_of_addressing addr)
    (hres : env rd = type_of_chunk chunk) :
    ∃ tv', TNum env tv' (add_load n rd chunk addr rs p) := by
  unfold add_load
  cases h1 : valnum_regs n rs with
  | mk n1 vs =>
      obtain ⟨tv1, ht1, hvs, hlt, _, _⟩ := valnum_regs_typed rs h h1
      exact add_rhs_typed ht1 hlt (show vs.map tv1 = _ by rw [hvs, hargs]) hres

theorem add_builtin_typed {env : regenv} {tv : valnum → typ} {n : numbering}
    {res : builtin_res reg} {bf : builtin_function} {args : List (builtin_arg reg)}
    (h : TNum env tv n)
    (hres : ∀ rd, res = .BR rd → env rd = proj_sig_res (builtin_function_sig bf)) :
    ∃ tv', TNum env tv' (add_builtin n res bf args) := by
  unfold add_builtin
  cases res with
  | BR rd =>
      cases h1 : valnum_builtin_args n args with
      | mk n1 args1 =>
          obtain ⟨tv1, ht1, hlt, _, _⟩ := valnum_builtin_args_typed args h h1
          exact add_rhs_typed ht1 hlt trivial (hres rd rfl)
  | BR_none => exact ⟨tv, h⟩
  | BR_splitlong _ _ => exact ⟨tv, h⟩

theorem set_unknown_typed {env : regenv} {tv : valnum → typ} {n : numbering} {rd : reg}
    (h : TNum env tv n) : TNum env tv (set_unknown n rd) := by
  refine ⟨⟨h.wf.wf_num_eqs, ?_, ?_⟩, ?_, h.eqs⟩
  · intro r0 v0 h0
    exact h.wf.wf_num_reg r0 v0 (tget_remove (r' := rd) n.num_reg h0).2
  · intro r0 v0 h0
    obtain ⟨hne, hin⟩ := forget_reg_charact n rd r0 v0 h.wf h0
    change PTree.get r0 (PTree.remove rd n.num_reg) = some v0
    rw [@PTree.gro_proof valnum r0 rd n.num_reg hne]
    exact h.wf.wf_num_val r0 v0 hin
  · intro r0 v0 h0
    exact h.reg r0 v0 (tget_remove (r' := rd) n.num_reg h0).2

theorem set_res_unknown_typed {env : regenv} {tv : valnum → typ} {n : numbering}
    {res : builtin_res reg} (h : TNum env tv n) : TNum env tv (set_res_unknown n res) := by
  cases res with
  | BR rd => exact set_unknown_typed h
  | BR_none => exact h
  | BR_splitlong _ _ => exact h

theorem kill_equations_typed {env : regenv} {tv : valnum → typ} {n : numbering}
    {pred : rhs → Bool} (h : TNum env tv n) : TNum env tv (kill_equations pred n) := by
  have hsub : ∀ e, e ∈ (kill_equations pred n).num_eqs → e ∈ n.num_eqs := by
    intro e he
    cases e with
    | Eq l s r => exact (kill_eqs_charact pred l s r n.num_eqs he).2
  exact ⟨⟨fun e he => h.wf.wf_num_eqs e (hsub e he), h.wf.wf_num_reg, h.wf.wf_num_val⟩,
    h.reg, fun e he => h.eqs e (hsub e he)⟩

theorem add_store_result_typed {env : regenv} {tv : valnum → typ} {cfg : Cfg} {app : VA.t}
    {n : numbering} {chunk : memory_chunk} {addr : addressing} {rargs : List reg} {rsrc : reg}
    (h : TNum env tv n) (hargs : rargs.map env = type_of_addressing addr)
    (hsrc : env rsrc = type_of_chunk chunk) :
    ∃ tv', TNum env tv' (add_store_result cfg app n chunk addr rargs rsrc) := by
  unfold add_store_result
  split
  · cases h1 : valnum_reg n rsrc with
    | mk n1 vsrc =>
        cases h2 : valnum_regs n1 rargs with
        | mk n2 vargs =>
            obtain ⟨tv1, ht1, hv1, hlt1, _, _⟩ := valnum_reg_typed h h1
            obtain ⟨tv2, ht2, hvs2, hlt2, hple2, hag2⟩ := valnum_regs_typed rargs ht1 h2
            simp only [h2]
            refine ⟨tv2, ⟨⟨?_, ht2.wf.wf_num_reg, ht2.wf.wf_num_val⟩, ht2.reg, ?_⟩⟩
            · intro e he
              rcases List.mem_cons.mp he with he | he
              · subst he
                exact ⟨plt_ple_trans' hlt1 hple2, hlt2⟩
              · exact ht2.wf.wf_num_eqs e he
            · intro e he
              rcases List.mem_cons.mp he with he | he
              · subst he
                refine ⟨show vargs.map tv2 = _ by rw [hvs2, hargs], ?_⟩
                show tv2 vsrc = type_of_chunk chunk
                rw [hag2 vsrc hlt1, hv1, hsrc]
              · exact ht2.eqs e he
  · exact ⟨tv, h⟩

private theorem shift_memcpy_eq_typed {tv : valnum → typ} {src sz delta : Z} {e e' : equation}
    (hs : shift_memcpy_eq src sz delta e = some e') (h : eq_wt tv e) : eq_wt tv e' := by
  unfold shift_memcpy_eq at hs
  split at hs
  · dsimp only at hs
    split at hs
    · cases hs
      exact ⟨rfl, h.2⟩
    · cases hs
  · cases hs

theorem add_memcpy_typed {env : regenv} {tv : valnum → typ} {n1 n2 : numbering}
    {asrc adst : aptr} {sz : Z} (h1 : TNum env tv n1) (h2 : TNum env tv n2)
    (hnext : n2.num_next = n1.num_next) : TNum env tv (add_memcpy n1 n2 asrc adst sz) := by
  unfold add_memcpy
  split
  · refine ⟨⟨?_, h2.wf.wf_num_reg, h2.wf.wf_num_val⟩, h2.reg, ?_⟩
    · intro e he
      rcases add_memcpy_eqs_charact e _ _ _ n2.num_eqs n1.num_eqs he with he | ⟨e0, he0, hs⟩
      · exact h2.wf.wf_num_eqs e he
      · change wf_equation n2.num_next e
        rw [hnext]
        exact shift_memcpy_eq_wf _ _ _ e0 e _ hs (h1.wf.wf_num_eqs e0 he0)
    · intro e he
      rcases add_memcpy_eqs_charact e _ _ _ n2.num_eqs n1.num_eqs he with he | ⟨e0, he0, hs⟩
      · exact h2.eqs e he
      · exact shift_memcpy_eq_typed hs (h1.eqs e0 he0)
  · exact h2

/-! ## The analysis -/

/-- A direct call to an `EF_runtime` helper uses the helper's declared
signature. CSE numbers such a call as the helper's builtin. -/
def CallAgrees (dm : defmap) (i : instruction) : Prop :=
  ∀ sg id args res s name sg', i = Icall sg (.inr id) args res s →
    PTree.get id dm = some (Gfun (External (EF_runtime name sg'))) → sg' = sg

/-- Every direct call to an `EF_runtime` helper in `f` uses the helper's
declared signature. -/
def RuntimeCallsAgree (dm : defmap) (f : function) : Prop :=
  ∀ pc i, PTree.get pc f.fn_code = some i → CallAgrees dm i

theorem runtime_sig {dm : defmap} {sg : signature} {ros : Sum reg ident} {args : List reg}
    {res : reg} {s : node} {bf : builtin_function}
    (hca : CallAgrees dm (Icall sg ros args res s))
    (hk : is_known_runtime_function dm ros = some bf) : builtin_function_sig bf = sg := by
  unfold is_known_runtime_function at hk
  split at hk
  · cases hk
  · rename_i id
    split at hk
    · rename_i name sg' hget
      rw [lookup_builtin_function_sig name sg' bf hk]
      exact hca sg id args res s name sg' rfl hget
    · cases hk

theorem transfer_typed {cfg : Cfg} {f : function} {env : regenv} {dm : defmap}
    {approx : PMap.t VA.t} (hwt : wt_function cfg f env) (hca : RuntimeCallsAgree dm f)
    (pc : node) (n : numbering) (h : ∃ tv, TNum env tv n) :
    ∃ tv, TNum env tv (transfer cfg f dm approx pc n) := by
  obtain ⟨tv, h⟩ := h
  unfold transfer
  cases hi : PTree.get pc f.fn_code with
  | none => exact ⟨tv, h⟩
  | some i =>
      have hc := hca pc i hi
      simp only []
      cases hwt.wt_instrs pc i hi with
      | wt_Inop s _ => exact ⟨tv, h⟩
      | wt_Iopmove r1 r s hty _ => exact add_op_typed h (Or.inl ⟨rfl, r1, rfl, hty⟩)
      | wt_Iop op args res s hop ha hr _ => exact add_op_typed h (Or.inr ⟨hop, ha, hr⟩)
      | wt_Iload chunk addr args dst s ha hd _ => exact add_load_typed h ha hd
      | wt_Istore chunk addr args src s ha hs _ =>
          exact add_store_result_typed (kill_equations_typed h) ha hs
      | wt_Icall sg ros args res s _ _ hres _ =>
          simp only []
          split
          · exact ⟨tv, empty_typed env tv⟩
          · rename_i bf hk
            exact add_builtin_typed (kill_equations_typed h) (fun rd hrd => by
              cases hrd; rw [hres, runtime_sig hc hk])
      | wt_Itailcall _ _ _ _ _ _ _ => exact ⟨tv, empty_typed env tv⟩
      | wt_Ibuiltin ef args res s _ hres _ =>
          cases ef with
          | EF_vstore _ => exact ⟨tv, set_res_unknown_typed (kill_equations_typed h)⟩
          | EF_builtin name sg =>
              simp only []
              split
              · rename_i bf hl
                exact add_builtin_typed h (fun rd hrd => by
                  subst hrd
                  rw [lookup_builtin_function_sig name sg bf hl]
                  exact hres)
              · exact ⟨tv, set_res_unknown_typed (kill_equations_typed h)⟩
          | EF_memcpy sz al =>
              simp only []
              split
              · exact ⟨tv, set_res_unknown_typed
                  (add_memcpy_typed h (kill_equations_typed h) rfl)⟩
              · exact ⟨tv, empty_typed env tv⟩
          | EF_vload _ | EF_annot _ _ _ | EF_annot_val _ _ _ | EF_debug _ _ _ =>
              exact ⟨tv, set_res_unknown_typed h⟩
          | EF_external _ _ | EF_runtime _ _ | EF_malloc | EF_free | EF_inline_asm _ _ _ =>
              exact ⟨tv, empty_typed env tv⟩
      | wt_Icond _ _ _ _ _ _ _ => exact ⟨tv, h⟩
      | wt_Ijumptable _ _ _ _ _ => exact ⟨tv, h⟩
      | wt_Ireturn_none _ => exact ⟨tv, h⟩
      | wt_Ireturn_some _ _ _ _ _ => exact ⟨tv, h⟩

theorem analyze_typed
    [binary64_certificate : CompCert4Lean.Backend.CSE.Binary64NormalizeCertificate]
    [binary32_certificate : CompCert4Lean.Backend.CSE.Binary32NormalizeCertificate]
    {cfg : Cfg} {f : function} {env : regenv} {dm : defmap}
    {approx : PMap.t VA.t} {approxs : PMap.t numbering}
    (hwt : wt_function cfg f env) (hca : RuntimeCallsAgree dm f)
    (ha : analyze (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg f dm approx = some approxs)
    (pc : node) : ∃ tv, TNum env tv (PMap.get pc approxs) := by
  exact CompCert4Lean.Backend.Kildall.BBlock_solver.fixpoint_invariant
    (Solver.L (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate))
    f.fn_entrypoint
    (Solver.law_obligation_proof (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate))
    f.fn_code successors_instr (transfer cfg f dm approx)
    (fun n => ∃ tv, TNum env tv n)
    ⟨fun _ => Tint, empty_typed env _⟩
    (fun pc' _ x _ hx => transfer_typed hwt hca pc' x hx)
    approxs pc ha

/-! ## Combining operations preserves types -/

section Combine

open CompCert4Lean.X86.CombineOp (combine_cond combine_cond' combine_compimm_ne_0
  combine_compimm_eq_0 combine_compimm_ne_1 combine_compimm_eq_1 combine_addr combine_addr_32
  combine_addr_64 combine_op)

variable {tv : valnum → typ} {get : valnum → Option rhs}

/-- Every equation `get` returns is well typed. -/
def GetTyped (tv : valnum → typ) (get : valnum → Option rhs) : Prop :=
  ∀ v rh, get v = some rh → rhs_args_wt tv rh ∧ tv v = rhs_res_ty rh

private theorem negate_condition_type (c : condition) :
    type_of_condition (negate_condition c) = type_of_condition c := by
  cases c <;> rfl

private theorem offset_addressing_type {ty : typ} {a a' : addressing} {n : Z}
    (h : offset_addressing a n = some a') :
    type_of_addressing_gen ty a' = type_of_addressing_gen ty a := by
  unfold offset_addressing at h
  dsimp only at h
  split at h
  · cases h
    cases a <;> rfl
  · cases h

private theorem get_op {hg : GetTyped tv get} {x : valnum} {op : operation} {ys : List valnum}
    (h : get x = some (.Op op ys)) :
    ys.map tv = (type_of_operation op).1 ∧ tv x = (type_of_operation op).2 := hg x _ h

set_option hygiene false in
local macro "finish_get" : tactic => `(tactic| (
  cases h
  all_goals first
    | exact (hg _ _ ‹_›).1
    | (rw [negate_condition_type]; exact (hg _ _ ‹_›).1)))

private theorem compimm_ne_0_typed (hg : GetTyped tv get) {x : valnum} {c : condition}
    {ys : List valnum} (h : combine_compimm_ne_0 get x = some (c, ys)) :
    ys.map tv = type_of_condition c := by
  simp only [combine_compimm_ne_0] at h
  split at h <;> finish_get

private theorem compimm_eq_0_typed (hg : GetTyped tv get) {x : valnum} {c : condition}
    {ys : List valnum} (h : combine_compimm_eq_0 get x = some (c, ys)) :
    ys.map tv = type_of_condition c := by
  simp only [combine_compimm_eq_0] at h
  split at h <;> finish_get

private theorem compimm_ne_1_typed (hg : GetTyped tv get) {x : valnum} {c : condition}
    {ys : List valnum} (h : combine_compimm_ne_1 get x = some (c, ys)) :
    ys.map tv = type_of_condition c := by
  simp only [combine_compimm_ne_1] at h
  split at h <;> finish_get

private theorem compimm_eq_1_typed (hg : GetTyped tv get) {x : valnum} {c : condition}
    {ys : List valnum} (h : combine_compimm_eq_1 get x = some (c, ys)) :
    ys.map tv = type_of_condition c := by
  simp only [combine_compimm_eq_1] at h
  split at h <;> finish_get

set_option hygiene false in
local macro "finish_cond" : tactic => `(tactic| (
  all_goals first
    | (simp [combine_cond] at h; done)
    | (simp only [combine_cond] at h
       split at h
       · first | exact compimm_ne_0_typed hg h | exact compimm_eq_0_typed hg h
       · split at h
         · first | exact compimm_ne_1_typed hg h | exact compimm_eq_1_typed hg h
         · cases h)))

theorem combine_cond_typed (hg : GetTyped tv get) {cond cond' : condition}
    {vl vl' : List valnum}
    (h : combine_cond get cond vl = some (cond', vl')) : vl'.map tv = type_of_condition cond' := by
  cases cond with
  | Ccompimm c n =>
      cases c <;> rcases vl with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> finish_cond
  | Ccompuimm c n =>
      cases c <;> rcases vl with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> finish_cond
  | _ => simp [combine_cond] at h

theorem combine_addr_32_typed (hg : GetTyped tv get) {addr addr' : addressing}
    {vl vl' : List valnum} (h : combine_addr_32 get addr vl = some (addr', vl')) :
    vl'.map tv = type_of_addressing32 addr' := by
  cases addr with
  | Aindexed n =>
      rcases vl with _ | ⟨x, _ | ⟨y, rest⟩⟩
      all_goals simp only [combine_addr_32] at h
      all_goals try cases h
      split at h
      · rename_i a ys hgx
        split at h
        · rename_i a' ho
          cases h
          have := (hg _ _ hgx).1
          unfold type_of_addressing32 at *
          rw [offset_addressing_type ho]
          exact this
        · cases h
      · cases h
  | _ => simp [combine_addr_32] at h

theorem combine_addr_64_typed (hg : GetTyped tv get) {addr addr' : addressing}
    {vl vl' : List valnum} (h : combine_addr_64 get addr vl = some (addr', vl')) :
    vl'.map tv = type_of_addressing64 addr' := by
  cases addr with
  | Aindexed n =>
      rcases vl with _ | ⟨x, _ | ⟨y, rest⟩⟩
      all_goals simp only [combine_addr_64] at h
      all_goals try cases h
      split at h
      · rename_i a ys hgx
        split at h
        · rename_i a' ho
          cases h
          have := (hg _ _ hgx).1
          unfold type_of_addressing64 at *
          rw [offset_addressing_type ho]
          exact this
        · cases h
      · cases h
  | _ => simp [combine_addr_64] at h

theorem combine_addr_typed (hg : GetTyped tv get) {addr addr' : addressing}
    {vl vl' : List valnum} (h : combine_addr get addr vl = some (addr', vl')) :
    vl'.map tv = type_of_addressing addr' := by
  have h64 : combine_addr_64 get addr vl = some (addr', vl') := h
  exact combine_addr_64_typed hg h64

/-- Typing of an operation's arguments and result type `T`, covering moves. -/
def OpTy (T : typ) (op : operation) (tys : List typ) : Prop :=
  (op = Omove ∧ tys = [T]) ∨
  (op ≠ Omove ∧ tys = (type_of_operation op).1 ∧ (type_of_operation op).2 = T)

set_option hygiene false in
local macro "finish_imm" : tactic => `(tactic| (
  rcases vl with _ | ⟨x, _ | ⟨y, rest⟩⟩
  all_goals simp only [combine_op] at h
  all_goals try cases h
  split at h
  · cases h
    rename_i hgx
    exact Or.inr ⟨by simp, (hg _ _ hgx).1, ht.2.2⟩
  · cases h))

theorem combine_op_typed (hg : GetTyped tv get) {T : typ} {op op' : operation}
    {vl vl' : List valnum} (h : combine_op get op vl = some (op', vl'))
    (ht : OpTy T op (vl.map tv)) : OpTy T op' (vl'.map tv) := by
  rcases ht with ⟨rfl, _⟩ | ht
  · simp [combine_op] at h
  cases op with
  | Olea addr =>
      simp only [combine_op] at h
      split at h
      · cases h
        rename_i haddr
        exact Or.inr ⟨by simp, combine_addr_32_typed hg haddr, ht.2.2⟩
      · cases h
  | Oleal addr =>
      simp only [combine_op] at h
      split at h
      · cases h
        rename_i haddr
        exact Or.inr ⟨by simp, combine_addr_64_typed hg haddr, ht.2.2⟩
      · cases h
  | Oandimm n => finish_imm
  | Oorimm n => finish_imm
  | Oxorimm n => finish_imm
  | Oandlimm n => finish_imm
  | Oorlimm n => finish_imm
  | Oxorlimm n => finish_imm
  | Ocmp cond =>
      simp only [combine_op] at h
      split at h
      · cases h
        rename_i b _
        cases b <;> exact Or.inr ⟨by simp, rfl, ht.2.2⟩
      · split at h
        · cases h
          rename_i hc
          exact Or.inr ⟨by simp, combine_cond_typed hg hc, ht.2.2⟩
        · cases h
  | Osel cond ty =>
      rcases vl with _ | ⟨x, _ | ⟨y, rest⟩⟩
      all_goals simp only [combine_op] at h
      all_goals try cases h
      obtain ⟨_, hargs, hres⟩ := ht
      simp only [type_of_operation, List.map_cons, List.cons.injEq] at hargs hres
      obtain ⟨hx, hy, hrest⟩ := hargs
      split at h
      · cases h
        rename_i b _
        refine Or.inl ⟨rfl, ?_⟩
        cases b
        · show [tv y] = [T]; rw [hy, hres]
        · show [tv x] = [T]; rw [hx, hres]
      · split at h
        · cases h
          exact Or.inl ⟨rfl, show [tv x] = [T] by rw [hx, hres]⟩
        · split at h
          · rename_i hc
            split at h
            · cases h
              refine Or.inr ⟨by simp, ?_, hres⟩
              show tv y :: tv x :: _ = ty :: ty :: _
              rw [hx, hy, negate_condition_type, combine_cond_typed hg hc]
            · cases h
              refine Or.inr ⟨by simp, ?_, hres⟩
              show tv x :: tv y :: _ = ty :: ty :: _
              rw [hx, hy, combine_cond_typed hg hc]
          · cases h
  | _ => simp [combine_op] at h

end Combine

/-! ## Value-number lookups and reduction -/

theorem reg_valnum_typed {env : regenv} {tv : valnum → typ} {n : numbering} {v : valnum}
    {r : reg} (h : TNum env tv n) (hr : reg_valnum n v = some r) : env r = tv v := by
  unfold reg_valnum at hr
  cases hl : PMap.get v n.num_val with
  | nil => rw [hl] at hr; cases hr
  | cons r0 rest =>
      rw [hl] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      have hin : r0 ∈ PMap.get v n.num_val := by rw [hl]; exact List.mem_cons_self
      exact (h.reg r0 v (h.wf.wf_num_val r0 v hin)).symm

theorem regs_valnums_typed {env : regenv} {tv : valnum → typ} {n : numbering}
    (h : TNum env tv n) : ∀ (vl : List valnum) (rl : List reg),
      regs_valnums n vl = some rl → rl.map env = vl.map tv
  | [], rl, hr => by
      simp only [regs_valnums] at hr
      cases hr; rfl
  | v :: vl, rl, hr => by
      simp only [regs_valnums] at hr
      split at hr
      · rename_i r1 rs h1 h2
        cases hr
        show env r1 :: rs.map env = tv v :: vl.map tv
        rw [reg_valnum_typed h h1, regs_valnums_typed h vl rs h2]
      · cases hr

theorem find_rhs_typed {env : regenv} {tv : valnum → typ} {n : numbering} {rh : rhs}
    {r : reg} (h : TNum env tv n) (hf : find_rhs n rh = some r) : env r = rhs_res_ty rh := by
  unfold find_rhs at hf
  split at hf
  · cases hf
  · rename_i vres hv
    obtain ⟨strict, rh', hin, hc⟩ := find_valnum_rhs'_charact rh vres n.num_eqs hv
    rw [reg_valnum_typed h hf, (h.eqs _ hin).2, (compat_res_args hc tv).1]

theorem get_typed {env : regenv} {tv : valnum → typ} {n : numbering} (h : TNum env tv n) :
    GetTyped tv (fun v => find_valnum_num v n.num_eqs) := by
  intro v rh hv
  exact h.eqs _ (find_valnum_num_charact v rh n.num_eqs hv)

theorem reduce_rec_typed {A : Type} {env : regenv} {tv : valnum → typ} {n : numbering}
    (f : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
    (Q : A → List typ → Prop) (h : TNum env tv n)
    (hstep : ∀ op vl op' vl', f (fun v => find_valnum_num v n.num_eqs) op vl = some (op', vl') →
      Q op (vl.map tv) → Q op' (vl'.map tv)) :
    ∀ (k : Nat) (op : A) (vl : List valnum) (res : A × List reg),
      Q op (vl.map tv) → reduce_rec f n k op vl = some res → Q res.1 (res.2.map env)
  | 0, _, _, _, _, hr => by simp [reduce_rec] at hr
  | k + 1, op, vl, res, hq, hr => by
      simp only [reduce_rec] at hr
      split at hr
      · cases hr
      · rename_i op' vl' hf
        have hq' := hstep op vl op' vl' hf hq
        split at hr
        · split at hr
          · rename_i rl hrl
            cases hr
            show Q op' (rl.map env)
            rw [regs_valnums_typed h vl' rl hrl]
            exact hq'
          · cases hr
        · rename_i res' hres
          cases hr
          exact reduce_rec_typed f Q h hstep k op' vl' _ hq' hres

theorem reduce_typed {A : Type} {env : regenv} {tv : valnum → typ} {n : numbering}
    (f : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
    (Q : A → List typ → Prop) (h : TNum env tv n)
    (hstep : ∀ op vl op' vl', f (fun v => find_valnum_num v n.num_eqs) op vl = some (op', vl') →
      Q op (vl.map tv) → Q op' (vl'.map tv))
    (op : A) (rl : List reg) (vl : List valnum) (hv : Q op (vl.map tv)) (hr : Q op (rl.map env)) :
    Q (reduce f n op rl vl).1 ((reduce f n op rl vl).2.map env) := by
  unfold reduce
  split
  · exact hr
  · rename_i res hres
    exact reduce_rec_typed f Q h hstep 4 op vl res hv hres

/-! ## The rewritten instructions -/

private theorem opty_wt {cfg : Cfg} {g : function} {env : regenv} {op : operation}
    {args : List reg} {res : reg} {s : node} (h : OpTy (env res) op (args.map env))
    (hs : valid_successor g s) : wt_instr cfg g env (Iop op args res s) := by
  rcases h with ⟨rfl, ha⟩ | ⟨hop, ha, hr⟩
  · rcases args with _ | ⟨r, _ | ⟨r', rest⟩⟩
    · nomatch ha
    · exact wt_Iopmove r res s (List.cons.inj (show [env r] = [env res] from ha)).1.symm hs
    · nomatch (List.cons.inj (show env r :: env r' :: rest.map env = [env res] from ha)).2
  · exact wt_Iop op args res s hop ha hr.symm hs

theorem transf_instr_typed {cfg : Cfg} {g : function} {env : regenv} {dm : defmap}
    {n : numbering} {tv : valnum → typ} {i : instruction} (htn : TNum env tv n)
    (hc : CallAgrees dm i) (hw : wt_instr cfg g env i) :
    wt_instr cfg g env (transf_instr dm n i) := by
  have hg := get_typed htn
  cases hw with
  | wt_Inop s h1 => exact wt_Inop s h1
  | wt_Iopmove r1 r s hty h1 => exact wt_Iopmove r1 r s hty h1
  | wt_Iop op args res s hop ha hr h1 =>
      unfold transf_instr
      split
      · exact wt_Iop op args res s hop ha hr h1
      · cases hv : valnum_regs n args with
        | mk n1 vl =>
            obtain ⟨tv1, ht1, hvl, _, _, _⟩ := valnum_regs_typed args htn hv
            simp only []
            split
            · rename_i r hf
              refine wt_Iopmove r res s ?_ h1
              rw [find_rhs_typed ht1 hf, hr]; rfl
            · have hq := reduce_typed combine_op (OpTy (env res)) ht1
                (fun op vl op' vl' hf hq => combine_op_typed (get_typed ht1) hf hq) op args vl
                (Or.inr ⟨hop, by rw [hvl, ha], hr.symm⟩) (Or.inr ⟨hop, ha, hr.symm⟩)
              exact opty_wt hq h1
  | wt_Iload chunk addr args dst s ha hd h1 =>
      unfold transf_instr
      cases hv : valnum_regs n args with
      | mk n1 vl =>
          obtain ⟨tv1, ht1, hvl, _, _, _⟩ := valnum_regs_typed args htn hv
          simp only []
          split
          · rename_i r hf
            refine wt_Iopmove r dst s ?_ h1
            rw [find_rhs_typed ht1 hf, hd]; rfl
          · have hq := reduce_typed combine_addr (fun addr tys => tys = type_of_addressing addr) ht1
              (fun _ _ _ _ hf _ => combine_addr_typed (get_typed ht1) hf) addr args vl
              (by rw [hvl, ha]) ha
            exact wt_Iload _ _ _ dst s hq hd h1
  | wt_Istore chunk addr args src s ha hs h1 =>
      unfold transf_instr
      cases hv : valnum_regs n args with
      | mk n1 vl =>
          obtain ⟨tv1, ht1, hvl, _, _, _⟩ := valnum_regs_typed args htn hv
          simp only []
          have hq := reduce_typed combine_addr (fun addr tys => tys = type_of_addressing addr) ht1
            (fun _ _ _ _ hf _ => combine_addr_typed (get_typed ht1) hf) addr args vl
            (by rw [hvl, ha]) ha
          exact wt_Istore _ _ _ src s hq hs h1
  | wt_Icall sg ros args res s hros ha hres h1 =>
      unfold transf_instr
      split
      · exact wt_Icall sg ros args res s hros ha hres h1
      · rename_i bf hk
        cases hv : valnum_builtin_args n (args.map (fun r => .BA r)) with
        | mk n1 args' =>
            obtain ⟨tv1, ht1, _, _, _⟩ := valnum_builtin_args_typed _ htn hv
            simp only []
            split
            · rename_i r hf
              refine wt_Iopmove r res s ?_ h1
              rw [find_rhs_typed ht1 hf, hres]
              show proj_sig_res sg = proj_sig_res (builtin_function_sig bf)
              rw [runtime_sig hc hk]
            · exact wt_Icall sg ros args res s hros ha hres h1
  | wt_Itailcall sg ros args h1 h2 h3 h4 => exact wt_Itailcall sg ros args h1 h2 h3 h4
  | wt_Ibuiltin ef args res s ha hres h1 =>
      cases ef
      case EF_builtin name sg =>
        cases res
        case BR rd =>
          unfold transf_instr
          split
          · rename_i bf hl
            cases hv : valnum_builtin_args n args with
            | mk n1 args' =>
                obtain ⟨tv1, ht1, _, _, _⟩ := valnum_builtin_args_typed _ htn hv
                simp only []
                split
                · rename_i r hf
                  refine wt_Iopmove r rd s ?_ h1
                  rw [find_rhs_typed ht1 hf]
                  show env rd = proj_sig_res (builtin_function_sig bf)
                  rw [lookup_builtin_function_sig name sg bf hl]
                  exact hres
                · exact wt_Ibuiltin _ args _ s ha hres h1
          · exact wt_Ibuiltin _ args _ s ha hres h1
        all_goals exact wt_Ibuiltin _ args _ s ha hres h1
      all_goals exact wt_Ibuiltin _ args res s ha hres h1
  | wt_Icond cond args s1 s2 ha h1 h2 =>
      unfold transf_instr
      cases hv : valnum_regs n args with
      | mk n1 vl =>
          obtain ⟨tv1, ht1, hvl, _, _, _⟩ := valnum_regs_typed args htn hv
          simp only []
          split
          · rename_i b _
            cases b
            · exact wt_Inop s2 h2
            · exact wt_Inop s1 h1
          · have hq := reduce_typed combine_cond (fun c tys => tys = type_of_condition c) ht1
              (fun _ _ _ _ hf _ => combine_cond_typed (get_typed ht1) hf) cond args vl
              (by rw [hvl, ha]) ha
            exact wt_Icond _ _ s1 s2 hq h1 h2
  | wt_Ijumptable arg tbl h1 h2 h3 => exact wt_Ijumptable arg tbl h1 h2 h3
  | wt_Ireturn_none h1 => exact wt_Ireturn_none h1
  | wt_Ireturn_some arg ty h1 h2 h3 => exact wt_Ireturn_some arg ty h1 h2 h3

/-! ## Functions and programs -/

section

variable [binary64_certificate : CompCert4Lean.Backend.CSE.Binary64NormalizeCertificate]
variable [binary32_certificate : CompCert4Lean.Backend.CSE.Binary32NormalizeCertificate]

theorem transf_function_wt {cfg : Cfg} {dm : defmap} {rm : romem} {f f' : function}
    {env : regenv} (hwt : wt_function cfg f env) (hca : RuntimeCallsAgree dm f)
    (h : CSE.transf_function (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg dm rm f = OK f') :
    wt_function cfg f' env := by
  unfold CSE.transf_function at h
  dsimp only at h
  split at h
  · cases h
  · rename_i approxs ha
    cases h
    let tr := fun pc i => transf_instr dm (PMap.get pc approxs) i
    show wt_function cfg (RTL.transf_function tr f) env
    refine wt_transf_function tr hwt (fun pc i hi => ?_)
    obtain ⟨tv, htv⟩ := analyze_typed hwt hca ha pc
    exact transf_instr_typed htv (hca pc i hi)
      (wt_instr_mono (fun s hs => (valid_successor_transf tr f s).2 hs) rfl
        (hwt.wt_instrs pc i hi))

/-- Every internal function of `p` calls `EF_runtime` helpers of `p` at their
declared signatures. -/
def ProgramRuntimeCallsAgree (p : program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → RuntimeCallsAgree (prog_defmap p) f

theorem transf_program_wt (cfg : Cfg) (p p' : program) (hrc : ProgramRuntimeCallsAgree p)
    (h : CSE.transf_program (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg p = OK p')
    (hp : wt_program cfg p) : wt_program cfg p' :=
  wt_program_transform_partial_mem cfg _ p p'
    (fun i f _ env hin hf hwt => ⟨env, transf_function_wt hwt (hrc i f hin) hf⟩) hp h

end

end CompCert4Lean.Backend.CSEtyping
