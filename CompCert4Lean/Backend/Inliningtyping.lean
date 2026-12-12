import CompCert4Lean.Backend.Inliningspec
import CompCert4Lean.Backend.RTLruntimeCalls

/-!
# Inlining preserves RTL well-typedness and runtime-call agreement

The proof follows the expansion monad directly. A typing of the registers
grows with the state. Each inlined body owns a fresh block of registers,
typed by the callee's own typing. Every instruction written satisfies
three conditions. It is well typed in any function with the root
signature whose code contains its successors. Its registers are below
`st_nextreg`. Each successor is already written or still pending, and
every pending node is written before the expansion ends.

The call-site guard (`can_inline` only inlines when the call signature is
the callee's) makes argument moves and return moves well typed.
-/

namespace CompCert4Lean.Backend.Inliningtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.Inlining
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Backend.RuntimeCalls
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-! ## Registers of an instruction -/

def instr_regs (i : instruction) : List reg :=
  instr_uses i ++ (match instr_defs i with | some r => [r] | none => [])

private theorem ple_max_l (p q : positive) : Ple p (PArith.BinPos.Pos.max p q) := by
  unfold Ple PArith.BinPos.Pos.le PArith.BinPos.Pos.max
  split <;> omega

private theorem ple_max_r (p q : positive) : Ple q (PArith.BinPos.Pos.max p q) := by
  unfold Ple PArith.BinPos.Pos.le PArith.BinPos.Pos.max
  split <;> omega

private theorem ple_trans' {a b c : positive} (h1 : Ple a b) (h2 : Ple b c) : Ple a c :=
  Ple_trans a b c h1 h2

private theorem foldl_max_ge (m : positive) :
    ∀ (l : List positive) (n : positive), Ple m n → Ple m (l.foldl PArith.BinPos.Pos.max n)
  | [], _, h => h
  | x :: xs, n, h => foldl_max_ge m xs _ (ple_trans' h (ple_max_l n x))

private theorem foldl_max_mem (r : positive) :
    ∀ (l : List positive) (n : positive), r ∈ l → Ple r (l.foldl PArith.BinPos.Pos.max n)
  | [], _, h => by cases h
  | x :: xs, n, h => by
      rcases List.mem_cons.mp h with h | h
      · subst h; exact foldl_max_ge r xs _ (ple_max_r n r)
      · exact foldl_max_mem r xs _ h

private theorem max_reg_instr_regs (m : positive) (pc : node) (i : instruction) (r : reg)
    (h : r ∈ instr_regs i) : Ple r (max_reg_instr m pc i) := by
  unfold instr_regs at h
  rcases List.mem_append.mp h with h | h
  · cases i with
    | Inop _ => cases h
    | Iop _ args res _ => exact foldl_max_mem r args _ h
    | Iload _ _ args _ _ => exact foldl_max_mem r args _ h
    | Istore _ _ args src _ =>
        rcases List.mem_cons.mp h with h | h
        · subst h; exact foldl_max_ge r args _ (ple_max_l _ _)
        · exact foldl_max_mem r args _ h
    | Icall _ ros args res _ =>
        cases ros with
        | inl f =>
            rcases List.mem_cons.mp h with h | h
            · subst h; exact foldl_max_ge r args _ (ple_max_l _ _)
            · exact foldl_max_mem r args _ h
        | inr _ => exact foldl_max_mem r args _ h
    | Itailcall _ ros args =>
        cases ros with
        | inl f =>
            rcases List.mem_cons.mp h with h | h
            · subst h; exact foldl_max_ge r args _ (ple_max_l _ _)
            · exact foldl_max_mem r args _ h
        | inr _ => exact foldl_max_mem r args _ h
    | Ibuiltin _ args res _ => exact foldl_max_mem r _ _ h
    | Icond _ args _ _ => exact foldl_max_mem r args _ h
    | Ijumptable arg _ =>
        obtain rfl := List.mem_singleton.mp h; exact ple_max_l _ _
    | Ireturn o =>
        cases o with
        | none => cases h
        | some a => obtain rfl := List.mem_singleton.mp h; exact ple_max_l _ _
  · split at h
    · rename_i r0 hd
      obtain rfl := List.mem_singleton.mp h
      exact max_reg_instr_def m pc i r hd
    · cases h

private theorem fold_max_reg_bound (f : function) (pc : node) (i : instruction) (r : reg)
    (hget : PTree.get pc f.fn_code = some i) (hr : r ∈ instr_regs i) :
    Ple r (PTree.fold max_reg_instr f.fn_code .xH) := by
  revert hget
  apply PTree_Properties.fold_rec_proof (V := instruction) (A := positive) (f := max_reg_instr)
    (P := fun c m => PTree.get pc c = some i → Ple r m) (init := .xH) (mFinal := f.fn_code)
  · intro c c' m hext hc hcode
    exact hc (by rw [hext pc]; exact hcode)
  · intro hcode
    have : PTree.get pc (PTree.empty instruction) = none := by cases pc <;> rfl
    rw [this] at hcode; cases hcode
  · intro c m k v _ _ hc hcode
    rw [PTree.gsspec_proof pc k v c] at hcode
    cases hpk : peq pc k with
    | left _ =>
        rw [hpk] at hcode
        cases hcode
        exact max_reg_instr_regs m k i r hr
    | right _ =>
        rw [hpk] at hcode
        exact ple_trans' (hc hcode) (max_reg_instr_ge m k v)

theorem max_reg_function_regs (f : function) (pc : node) (i : instruction) (r : reg)
    (hget : PTree.get pc f.fn_code = some i) (hr : r ∈ instr_regs i) :
    Ple r (max_reg_function f) := by
  unfold max_reg_function
  exact ple_trans' (fold_max_reg_bound f pc i r hget hr) (ple_max_l _ _)

/-! ## `wt_instr` depends only on the instruction's registers -/

private theorem map_congr' {env env' : regenv} (l : List reg)
    (h : ∀ r, r ∈ l → env' r = env r) : l.map env' = l.map env :=
  List.map_congr_left h

private theorem builtin_args_congr {env env' : regenv} :
    ∀ (l : List (builtin_arg reg)),
      (∀ r, r ∈ params_of_builtin_args l → env' r = env r) →
      l.map (type_of_builtin_arg env') = l.map (type_of_builtin_arg env)
  | [], _ => rfl
  | a :: l, h => by
      have hl := builtin_args_congr l (fun r hr => h r (by
        simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
        right; exact hr))
      simp only [List.map_cons, hl]
      congr 1
      cases a with
      | BA r =>
          exact h r (by simp [params_of_builtin_args, params_of_builtin_arg])
      | _ => rfl

theorem wt_instr_congr {cfg : Cfg} {g : function} {env env' : regenv} {i : instruction}
    (hw : wt_instr cfg g env i) (h : ∀ r, r ∈ instr_regs i → env' r = env r) :
    wt_instr cfg g env' i := by
  have hu : ∀ r, r ∈ instr_uses i → env' r = env r :=
    fun r hr => h r (List.mem_append_left _ hr)
  cases hw with
  | wt_Inop s h1 => exact wt_Inop s h1
  | wt_Iopmove r1 r s hty h1 =>
      refine wt_Iopmove r1 r s ?_ h1
      rw [h r (by simp [instr_regs, instr_defs]), hty, hu r1 (by simp [instr_uses])]
  | wt_Iop op args res s hop ha hr h1 =>
      refine wt_Iop op args res s hop ?_ ?_ h1
      · rw [map_congr' args hu]; exact ha
      · rw [h res (by simp [instr_regs, instr_defs])]; exact hr
  | wt_Iload chunk addr args dst s ha hd h1 =>
      refine wt_Iload chunk addr args dst s ?_ ?_ h1
      · rw [map_congr' args hu]; exact ha
      · rw [h dst (by simp [instr_regs, instr_defs])]; exact hd
  | wt_Istore chunk addr args src s ha hs h1 =>
      refine wt_Istore chunk addr args src s ?_ ?_ h1
      · rw [map_congr' args (fun r hr => hu r (List.mem_cons_of_mem _ hr))]; exact ha
      · rw [hu src (List.mem_cons_self ..)]; exact hs
  | wt_Icall sg ros args res s hros ha hr h1 =>
      refine wt_Icall sg ros args res s ?_ ?_ ?_ h1
      · cases ros with
        | inl f => show env' f = Tptr; rw [hu f (by simp [instr_uses])]; exact hros
        | inr _ => trivial
      · cases ros with
        | inl f => rw [map_congr' args (fun r hr => hu r (List.mem_cons_of_mem _ hr))]; exact ha
        | inr _ => rw [map_congr' args hu]; exact ha
      · rw [h res (by simp [instr_regs, instr_defs])]; exact hr
  | wt_Itailcall sg ros args hros ha h3 h4 =>
      refine wt_Itailcall sg ros args ?_ ?_ h3 h4
      · cases ros with
        | inl f => show env' f = Tptr; rw [hu f (by simp [instr_uses])]; exact hros
        | inr _ => trivial
      · cases ros with
        | inl f => rw [map_congr' args (fun r hr => hu r (List.mem_cons_of_mem _ hr))]; exact ha
        | inr _ => rw [map_congr' args hu]; exact ha
  | wt_Ibuiltin ef args res s ha hr h1 =>
      refine wt_Ibuiltin ef args res s ?_ ?_ h1
      · have := builtin_args_congr args hu
        cases ef <;> first | trivial | (show List.map _ args = _; rw [this]; exact ha)
      · cases res with
        | BR r => rw [show type_of_builtin_res env' (.BR r) = env' r from rfl,
            h r (by simp [instr_regs, instr_defs])]; exact hr
        | BR_none => exact hr
        | BR_splitlong _ _ => exact hr
  | wt_Icond cond args s1 s2 ha h1 h2 =>
      exact wt_Icond cond args s1 s2 (by rw [map_congr' args hu]; exact ha) h1 h2
  | wt_Ijumptable arg tbl ha h1 h2 =>
      exact wt_Ijumptable arg tbl (by rw [hu arg (by simp [instr_uses])]; exact ha) h1 h2
  | wt_Ireturn_none h1 => exact wt_Ireturn_none h1
  | wt_Ireturn_some arg ty h1 h2 h3 =>
      refine wt_Ireturn_some arg ty h1 ?_ ?_
      · rw [hu arg (by simp [instr_uses])]; exact h2
      · rw [hu arg (by simp [instr_uses])]; exact h3

/-! ## Shifting preserves types and globals -/

theorem sop_type (ctx : context) (op : operation) :
    type_of_operation (sop ctx op) = type_of_operation op := by
  unfold sop
  cases op <;> try rfl
  all_goals (rename_i addr; cases addr <;> rfl)

theorem sop_move (ctx : context) (op : operation) : sop ctx op = Omove ↔ op = Omove := by
  unfold sop
  cases op <;> simp [shift_stack_operation]

theorem saddr_type (ctx : context) (addr : addressing) :
    type_of_addressing (saddr ctx addr) = type_of_addressing addr := by
  unfold saddr; cases addr <;> rfl

theorem saddr_globals (ctx : context) (addr : addressing) :
    globals_addressing (saddr ctx addr) = globals_addressing addr := by
  unfold saddr; cases addr <;> rfl

theorem sop_globals (ctx : context) (op : operation) :
    globals_operation (sop ctx op) = globals_operation op := by
  unfold sop
  cases op <;> try rfl
  all_goals (rename_i addr; cases addr <;> rfl)

theorem sbuiltinarg_globals (ctx : context) :
    ∀ a : builtin_arg reg, globals_of_builtin_arg (sbuiltinarg ctx a) = globals_of_builtin_arg a
  | .BA_splitlong a1 a2 => by
      simp only [sbuiltinarg, globals_of_builtin_arg, sbuiltinarg_globals ctx a1,
        sbuiltinarg_globals ctx a2]
  | .BA_addptr a1 a2 => by
      simp only [sbuiltinarg, globals_of_builtin_arg, sbuiltinarg_globals ctx a1,
        sbuiltinarg_globals ctx a2]
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => rfl

theorem sbuiltinargs_globals (ctx : context) (al : List (builtin_arg reg)) :
    globals_of_builtin_args (al.map (sbuiltinarg ctx)) = globals_of_builtin_args al := by
  induction al with
  | nil => rfl
  | cons a al ih =>
      simp only [List.map_cons, globals_of_builtin_args, List.foldr_cons] at *
      rw [sbuiltinarg_globals, ih]

theorem sbuiltinarg_params (ctx : context) :
    ∀ a : builtin_arg reg,
      params_of_builtin_arg (sbuiltinarg ctx a) = (params_of_builtin_arg a).map (sreg ctx)
  | .BA_splitlong a1 a2 => by
      simp only [sbuiltinarg, params_of_builtin_arg, sbuiltinarg_params ctx a1,
        sbuiltinarg_params ctx a2, List.map_append]
  | .BA_addptr a1 a2 => by
      simp only [sbuiltinarg, params_of_builtin_arg, sbuiltinarg_params ctx a1,
        sbuiltinarg_params ctx a2, List.map_append]
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => rfl

theorem sbuiltinargs_params (ctx : context) (al : List (builtin_arg reg)) :
    params_of_builtin_args (al.map (sbuiltinarg ctx)) =
      (params_of_builtin_args al).map (sreg ctx) := by
  induction al with
  | nil => rfl
  | cons a al ih =>
      simp only [List.map_cons, params_of_builtin_args, List.foldr_cons, List.map_append] at *
      rw [sbuiltinarg_params, ih]

theorem sbuiltinarg_type {env envf : regenv} (ctx : context) (a : builtin_arg reg)
    (h : ∀ r, r ∈ params_of_builtin_arg a → env (sreg ctx r) = envf r) :
    type_of_builtin_arg env (sbuiltinarg ctx a) = type_of_builtin_arg envf a := by
  cases a with
  | BA r => exact h r (by simp [params_of_builtin_arg])
  | _ => rfl

theorem sbuiltinargs_type {env envf : regenv} (ctx : context) :
    ∀ (al : List (builtin_arg reg)),
      (∀ r, r ∈ params_of_builtin_args al → env (sreg ctx r) = envf r) →
      (al.map (sbuiltinarg ctx)).map (type_of_builtin_arg env) =
        al.map (type_of_builtin_arg envf)
  | [], _ => rfl
  | a :: al, h => by
      simp only [List.map_cons]
      rw [sbuiltinarg_type ctx a (fun r hr => h r (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]; left; exact hr)),
        sbuiltinargs_type ctx al (fun r hr => h r (by
          simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]; right; exact hr))]

theorem sbuiltinres_type {env envf : regenv} (ctx : context) (res : builtin_res reg)
    (h : ∀ r, res = .BR r → env (sreg ctx r) = envf r) :
    type_of_builtin_res env (sbuiltinres ctx res) = type_of_builtin_res envf res := by
  cases res with
  | BR r => exact h r rfl
  | _ => rfl

theorem sregs_type {env envf : regenv} (ctx : context) (l : List reg)
    (h : ∀ r, r ∈ l → env (sreg ctx r) = envf r) :
    (sregs ctx l).map env = l.map envf := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      show env (sreg ctx r) :: (sregs ctx l).map env = envf r :: l.map envf
      rw [h r (List.mem_cons_self ..), ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]

/-! ## Register arithmetic -/

theorem posToNat_add (a b : positive) :
    posToNat (PArith.BinPos.Pos.add a b) = posToNat a + posToNat b := by
  have ha := posToNat_positive a
  simpa [PArith.BinPos.Pos.add] using posToNat_posOfNat (by omega : 0 < posToNat a + posToNat b)

theorem sreg_lt {ctx : context} {r : reg} {bound : positive} (hr : Ple r ctx.mreg)
    (hb : Ple (PArith.BinPos.Pos.add ctx.dreg ctx.mreg) bound) : Plt (sreg ctx r) bound := by
  have h1 := Inliningspec.shiftpos_below r ctx.dreg
  unfold sreg
  unfold Plt PArith.BinPos.Pos.lt at *
  unfold Ple PArith.BinPos.Pos.le at hr hb
  have e1 := posToNat_add r ctx.dreg
  have e2 := posToNat_add ctx.dreg ctx.mreg
  omega

/-! ## The invariant -/

section Inv

variable (cfg : Cfg) (rsig : signature) (H : ident → signature → Prop)

/-- An instruction of the expanded code is good under `env`: it calls helpers
at their signatures, and it is well typed in any function with the root
signature whose code contains its successors. -/
def Good (env : regenv) (i : instruction) : Prop :=
  InstrAgrees H i ∧ ∀ g : function, g.fn_sig = rsig →
    (∀ s, s ∈ successors_instr i → valid_successor g s) → wt_instr cfg g env i

structure Inv (s : Inlining.state) (env : regenv) (P : node → Prop) : Prop where
  good : ∀ n i, PTree.get n s.st_code = some i → Good cfg rsig H env i
  regs : ∀ n i, PTree.get n s.st_code = some i → ∀ r, r ∈ instr_regs i → Plt r s.st_nextreg
  succ : ∀ n i, PTree.get n s.st_code = some i →
    ∀ m, m ∈ successors_instr i → PTree.get m s.st_code ≠ none ∨ P m

/-- The expansion context `ctx` of function `f`, typed by `envf`, is
consistent with `env`. Pending nodes `P` include the nodes `ctx` will write
and the return point. -/
structure CtxOK (env : regenv) (P : node → Prop) (bound : positive) (ctx : context)
    (f : function) (envf : regenv) : Prop where
  wt : wt_function cfg f envf
  agree : FunAgrees H f
  mreg : ctx.mreg = max_reg_function f
  regmap : ∀ r, Ple r ctx.mreg → env (sreg ctx r) = envf r
  below : Ple (PArith.BinPos.Pos.add ctx.dreg ctx.mreg) bound
  prom : ∀ pc, PTree.get pc f.fn_code ≠ none → P (spc ctx pc)
  ret : match ctx.retinfo with
    | none => f.fn_sig.sig_res = rsig.sig_res
    | some (rpc, rreg) => env rreg = proj_sig_res f.fn_sig ∧ P rpc ∧ Plt rreg bound

end Inv

theorem good_congr {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}
    {env env' : regenv} {i : instruction} (h : Good cfg rsig H env i)
    (hag : ∀ r, r ∈ instr_regs i → env' r = env r) : Good cfg rsig H env' i :=
  ⟨h.1, fun g hg hs => wt_instr_congr (h.2 g hg hs) hag⟩

theorem inv_extend {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}
    {s : Inlining.state} {env env' : regenv} {P : node → Prop} (h : Inv cfg rsig H s env P)
    (hag : ∀ r, Plt r s.st_nextreg → env' r = env r) : Inv cfg rsig H s env' P :=
  ⟨fun n i hi => good_congr (h.good n i hi) (fun r hr => hag r (h.regs n i hi r hr)),
    h.regs, h.succ⟩

/-! ## Instructions copied without inlining -/

/-- The instruction `expand_instr` writes for `i` when nothing is inlined. -/
def straight (ctx : context) : instruction → instruction
  | .Inop s => .Inop (spc ctx s)
  | .Iop op args res s => .Iop (sop ctx op) (sregs ctx args) (sreg ctx res) (spc ctx s)
  | .Iload chunk addr args dst s =>
      .Iload chunk (saddr ctx addr) (sregs ctx args) (sreg ctx dst) (spc ctx s)
  | .Istore chunk addr args src s =>
      .Istore chunk (saddr ctx addr) (sregs ctx args) (sreg ctx src) (spc ctx s)
  | .Icall sg ros args res s => .Icall sg (sros ctx ros) (sregs ctx args) (sreg ctx res) (spc ctx s)
  | .Itailcall sg ros args =>
      match ctx.retinfo with
      | none => .Itailcall sg (sros ctx ros) (sregs ctx args)
      | some (rpc, rreg) => .Icall sg (sros ctx ros) (sregs ctx args) rreg rpc
  | .Ibuiltin ef args res s =>
      .Ibuiltin ef (args.map (sbuiltinarg ctx)) (sbuiltinres ctx res) (spc ctx s)
  | .Icond cond args s1 s2 => .Icond cond (sregs ctx args) (spc ctx s1) (spc ctx s2)
  | .Ijumptable arg tbl => .Ijumptable (sreg ctx arg) (tbl.map (spc ctx))
  | .Ireturn res =>
      match ctx.retinfo with
      | none => .Ireturn (res.map (sreg ctx))
      | some ri => inline_return ctx res ri

def retregs (ctx : context) : List reg :=
  match ctx.retinfo with
  | some (_, rreg) => [rreg]
  | none => []

def retnodes (ctx : context) : List node :=
  match ctx.retinfo with
  | some (rpc, _) => [rpc]
  | none => []

theorem straight_regs (ctx : context) (i : instruction) (r : reg)
    (hr : r ∈ instr_regs (straight ctx i)) :
    (∃ r0, r0 ∈ instr_regs i ∧ r = sreg ctx r0) ∨ r ∈ retregs ctx := by
  cases i with
  | Itailcall sg ros args =>
      simp only [straight] at hr
      unfold retregs
      split at hr <;> rename_i heq <;> rw [heq] <;>
        cases ros <;> simp_all [instr_regs, instr_uses, instr_defs, sregs, sros] <;> grind
  | Ireturn res =>
      simp only [straight] at hr
      unfold retregs
      split at hr <;> rename_i heq
      · rw [heq]; cases res <;> simp_all [instr_regs, instr_uses, instr_defs]
      · rename_i ri
        obtain ⟨rpc, rreg⟩ := ri
        rw [heq]
        cases res <;> simp_all [inline_return, instr_regs, instr_uses, instr_defs]
  | Ibuiltin ef args res s =>
      left
      cases res <;> simp_all [straight, instr_regs, instr_uses, instr_defs, sbuiltinres,
        sbuiltinargs_params] <;> grind
  | Icall sg ros args res s =>
      left
      cases ros <;> simp_all [straight, instr_regs, instr_uses, instr_defs, sregs, sros] <;> grind
  | _ =>
      left
      simp_all [straight, instr_regs, instr_uses, instr_defs, sregs] <;> grind

theorem wt_successors {cfg : Cfg} {f : function} {env : regenv} {i : instruction}
    (hw : wt_instr cfg f env i) (s : node) (hs : s ∈ successors_instr i) :
    valid_successor f s := by
  cases hw <;> simp only [successors_instr, List.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  all_goals first
    | (subst hs; assumption)
    | (rcases hs with rfl | rfl <;> assumption)
    | (rename_i h _; exact h s hs)
    | cases hs

theorem straight_succs (ctx : context) (i : instruction) (m : node)
    (hm : m ∈ successors_instr (straight ctx i)) :
    (∃ s, s ∈ successors_instr i ∧ m = spc ctx s) ∨ m ∈ retnodes ctx := by
  cases i with
  | Itailcall sg ros args =>
      simp only [straight] at hm; unfold retnodes
      split at hm <;> rename_i heq <;> rw [heq] <;> simp_all [successors_instr]
  | Ireturn res =>
      simp only [straight] at hm; unfold retnodes
      split at hm <;> rename_i heq
      · rw [heq]; simp_all [successors_instr]
      · rename_i ri
        obtain ⟨rpc, rreg⟩ := ri
        rw [heq]
        cases res <;> simp_all [inline_return, successors_instr]
  | _ => left; simp_all [straight, successors_instr] <;> grind

section Straight

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}
  {env : regenv} {P : node → Prop} {bound : positive} {ctx : context}
  {f : function} {envf : regenv}

private theorem proj_res_eq {a b : signature} (h : a.sig_res = b.sig_res) :
    proj_sig_res a = proj_sig_res b := by
  unfold proj_sig_res; rw [h]

theorem straight_good (hc : CtxOK cfg rsig H env P bound ctx f envf) {pc : node}
    {i : instruction} (hi : PTree.get pc f.fn_code = some i) :
    Good cfg rsig H env (straight ctx i) ∧
      (∀ r, r ∈ instr_regs (straight ctx i) → Plt r bound) ∧
      (∀ m, m ∈ successors_instr (straight ctx i) → P m) := by
  have hw := hc.wt.wt_instrs pc i hi
  have ha := hc.agree pc i hi
  have hle : ∀ r, r ∈ instr_regs i → Ple r ctx.mreg := fun r hr => by
    rw [hc.mreg]; exact max_reg_function_regs f pc i r hi hr
  have hmap : ∀ r, r ∈ instr_regs i → env (sreg ctx r) = envf r :=
    fun r hr => hc.regmap r (hle r hr)
  have hu : ∀ r, r ∈ instr_uses i → env (sreg ctx r) = envf r :=
    fun r hr => hmap r (List.mem_append_left _ hr)
  have hd : ∀ r, instr_defs i = some r → env (sreg ctx r) = envf r :=
    fun r hr => hmap r (List.mem_append_right _ (by rw [hr]; exact List.mem_singleton_self _))
  have hret := hc.ret
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- runtime-call agreement
    refine ⟨?_, ?_, ?_⟩
    · intro sg id args res s sg' heq hh
      cases i with
      | Icall sg0 ros args0 res0 s0 =>
          simp only [straight] at heq
          cases ros with
          | inl _ => simp [sros] at heq
          | inr id0 =>
              simp only [sros, instruction.Icall.injEq, Sum.inr.injEq] at heq
              obtain ⟨rfl, rfl, -⟩ := heq
              exact ha.call _ _ _ _ _ _ rfl hh
      | Itailcall sg0 ros args0 =>
          simp only [straight] at heq
          split at heq
          · cases heq
          · cases ros with
            | inl _ => simp [sros] at heq
            | inr id0 =>
                simp only [sros, instruction.Icall.injEq, Sum.inr.injEq] at heq
                obtain ⟨rfl, rfl, -⟩ := heq
                exact ha.tailcall _ _ _ _ rfl hh
      | Ireturn res0 =>
          simp only [straight] at heq
          split at heq
          · cases heq
          · rename_i ri _
            obtain ⟨rpc, rreg⟩ := ri
            cases res0 <;> simp [inline_return] at heq
      | _ => simp [straight] at heq
    · intro sg id args sg' heq hh
      cases i with
      | Itailcall sg0 ros args0 =>
          simp only [straight] at heq
          split at heq
          · cases ros with
            | inl _ => simp [sros] at heq
            | inr id0 =>
                simp only [sros, instruction.Itailcall.injEq, Sum.inr.injEq] at heq
                obtain ⟨rfl, rfl, -⟩ := heq
                exact ha.tailcall _ _ _ _ rfl hh
          · cases heq
      | Ireturn res0 =>
          simp only [straight] at heq
          split at heq
          · cases heq
          · rename_i ri _
            obtain ⟨rpc, rreg⟩ := ri
            cases res0 <;> simp [inline_return] at heq
      | _ => simp [straight] at heq
    · intro id hid sg
      apply ha.noaddr id _ sg
      cases i with
      | Iop op _ _ _ => simpa [straight, addr_globals, sop_globals] using hid
      | Iload _ addr _ _ _ => simpa [straight, addr_globals, saddr_globals] using hid
      | Istore _ addr _ _ _ => simpa [straight, addr_globals, saddr_globals] using hid
      | Ibuiltin _ args _ _ => simpa [straight, addr_globals, sbuiltinargs_globals] using hid
      | Itailcall _ _ _ =>
          simp only [straight] at hid; split at hid <;> simp [addr_globals] at hid
      | Ireturn res0 =>
          simp only [straight] at hid
          split at hid
          · simp [addr_globals] at hid
          · rename_i ri _
            obtain ⟨rpc, rreg⟩ := ri
            cases res0 <;> simp [inline_return, addr_globals, globals_operation] at hid
      | _ => simp [straight, addr_globals] at hid
  · -- typing
    intro g hg hs
    cases hw with
    | wt_Inop s _ => exact wt_Inop _ (hs _ (by simp [straight, successors_instr]))
    | wt_Iopmove r1 r s hty _ =>
        refine wt_Iopmove (sreg ctx r1) (sreg ctx r) _ ?_ (hs _ (by simp [straight, successors_instr]))
        rw [hd r rfl, hu r1 (by simp [instr_uses]), hty]
    | wt_Iop op args res s hop hargs hres _ =>
        refine wt_Iop (sop ctx op) _ _ _ (fun h => hop ((sop_move ctx op).1 h)) ?_ ?_
          (hs _ (by simp [straight, successors_instr]))
        · rw [sregs_type ctx args (fun r hr => hu r hr), sop_type]; exact hargs
        · rw [hd res rfl, sop_type]; exact hres
    | wt_Iload chunk addr args dst s hargs hdst _ =>
        refine wt_Iload chunk _ _ _ _ ?_ ?_ (hs _ (by simp [straight, successors_instr]))
        · rw [sregs_type ctx args (fun r hr => hu r hr), saddr_type]; exact hargs
        · rw [hd dst rfl]; exact hdst
    | wt_Istore chunk addr args src s hargs hsrc _ =>
        refine wt_Istore chunk _ _ _ _ ?_ ?_ (hs _ (by simp [straight, successors_instr]))
        · rw [sregs_type ctx args (fun r hr => hu r (List.mem_cons_of_mem _ hr)), saddr_type]
          exact hargs
        · rw [hu src (List.mem_cons_self ..)]; exact hsrc
    | wt_Icall sg ros args res s hros hargs hres _ =>
        refine wt_Icall sg _ _ _ _ ?_ ?_ ?_ (hs _ (by simp [straight, successors_instr]))
        · cases ros with
          | inl r => show env (sreg ctx r) = Tptr; rw [hu r (by simp [instr_uses])]; exact hros
          | inr _ => trivial
        · cases ros with
          | inl r =>
              rw [sregs_type ctx args (fun r' hr => hu r' (List.mem_cons_of_mem _ hr))]; exact hargs
          | inr _ => rw [sregs_type ctx args (fun r' hr => hu r' hr)]; exact hargs
        · rw [hd res rfl]; exact hres
    | wt_Itailcall sg ros args hros hargs hres hposs =>
        have hros' : (match sros ctx ros with
            | .inl r => env r = Tptr
            | .inr _ => True) := by
          cases ros with
          | inl r => show env (sreg ctx r) = Tptr; rw [hu r (by simp [instr_uses])]; exact hros
          | inr _ => trivial
        have hargs' : (sregs ctx args).map env = proj_sig_args sg := by
          cases ros with
          | inl r =>
              rw [sregs_type ctx args (fun r' hr => hu r' (List.mem_cons_of_mem _ hr))]; exact hargs
          | inr _ => rw [sregs_type ctx args (fun r' hr => hu r' hr)]; exact hargs
        simp only [straight]
        revert hs
        simp only [straight]
        split
        · rename_i heq
          rw [heq] at hret
          intro _
          refine wt_Itailcall sg _ _ hros' hargs' ?_ hposs
          rw [hg, hres, hret]
        · rename_i rpc rreg heq
          rw [heq] at hret
          intro hs
          refine wt_Icall sg _ _ rreg rpc hros' hargs' ?_ (hs _ (by simp [successors_instr]))
          rw [hret.1]; exact proj_res_eq hres.symm
    | wt_Ibuiltin ef args res s hargs hres _ =>
        refine wt_Ibuiltin ef _ _ _ ?_ ?_ (hs _ (by simp [straight, successors_instr]))
        · have := sbuiltinargs_type (env := env) (envf := envf) ctx args (fun r hr => hu r hr)
          cases ef <;> first | trivial | (show List.map _ _ = _; rw [this]; exact hargs)
        · rw [sbuiltinres_type ctx res (fun r hr => by subst hr; exact hd r rfl)]; exact hres
    | wt_Icond cond args s1 s2 hargs _ _ =>
        refine wt_Icond cond _ _ _ ?_ (hs _ (by simp [straight, successors_instr]))
          (hs _ (by simp [straight, successors_instr]))
        rw [sregs_type ctx args (fun r hr => hu r hr)]; exact hargs
    | wt_Ijumptable arg tbl harg _ hsize =>
        refine wt_Ijumptable _ _ ?_ (fun s hs' => hs s (by simpa [straight, successors_instr] using hs')) ?_
        · rw [hu arg (by simp [instr_uses])]; exact harg
        · rw [list_length_z_map]; exact hsize
    | wt_Ireturn_none hres =>
        simp only [straight]
        revert hs
        simp only [straight]
        split
        · rename_i heq
          rw [heq] at hret
          intro _
          exact wt_Ireturn_none (by rw [hg, ← hret, hres])
        · rename_i ri heq
          obtain ⟨rpc, rreg⟩ := ri
          intro hs
          exact wt_Inop rpc (hs _ (by simp [inline_return, successors_instr]))
    | wt_Ireturn_some arg ty hres harg hty =>
        simp only [straight]
        revert hs
        simp only [straight]
        split
        · rename_i heq
          rw [heq] at hret
          intro _
          refine wt_Ireturn_some (sreg ctx arg) ty (by rw [hg, ← hret]; exact hres) ?_ ?_
          · rw [hu arg (by simp [instr_uses]), hg, harg]; exact proj_res_eq hret
          · rw [hu arg (by simp [instr_uses])]; exact hty
        · rename_i ri heq
          obtain ⟨rpc, rreg⟩ := ri
          rw [heq] at hret
          intro hs
          refine wt_Iopmove (sreg ctx arg) rreg rpc ?_
            (hs _ (by simp [inline_return, successors_instr]))
          rw [hret.1, hu arg (by simp [instr_uses]), harg]
  · intro r hr
    rcases straight_regs ctx i r hr with ⟨r0, h0, rfl⟩ | h0
    · exact sreg_lt (hle r0 h0) hc.below
    · unfold retregs at h0
      revert hret
      split at h0
      · rename_i heq
        rw [heq]
        obtain rfl := List.mem_singleton.mp h0
        exact fun h => h.2.2
      · cases h0
  · intro m hm
    rcases straight_succs ctx i m hm with ⟨s, hs, rfl⟩ | h0
    · obtain ⟨j, hj⟩ := wt_successors hw s hs
      exact hc.prom s (by rw [hj]; simp)
    · unfold retnodes at h0
      revert hret
      split at h0
      · rename_i heq
        rw [heq]
        obtain rfl := List.mem_singleton.mp h0
        exact fun h => h.2.1
      · cases h0

end Straight

/-! ## The expansion monad -/

theorem bind_inv {A B : Type} {x : mon A} {f : A → mon B} {s s'' : Inlining.state} {y : B}
    {i : sincr s s''} (h : Inlining.bind x f s = R y s'' i) :
    ∃ vx s' i1 i2, x s = R vx s' i1 ∧ f vx s' = R y s'' i2 := by
  unfold Inlining.bind at h
  cases hx : x s with
  | R vx s' i1 =>
      rw [hx] at h
      simp only at h
      cases hf : f vx s' with
      | R vy s3 i3 =>
          rw [hf] at h
          simp only at h
          cases h
          exact ⟨vx, s', i1, i3, rfl, hf⟩

def Dom (s : Inlining.state) (m : node) : Prop := PTree.get m s.st_code ≠ none

def DomMono (s s' : Inlining.state) : Prop := ∀ m, Dom s m → Dom s' m

theorem dommono_trans {s1 s2 s3 : Inlining.state} (h1 : DomMono s1 s2) (h2 : DomMono s2 s3) :
    DomMono s1 s3 := fun m h => h2 m (h1 m h)

theorem sincr_reg {s s' : Inlining.state} (i : sincr s s') : Ple s.st_nextreg s'.st_nextreg := by
  cases i with
  | intro h _ _ => exact h

section Monad

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}

theorem plt_ple {a b c : positive} (h1 : Plt a b) (h2 : Ple b c) : Plt a c :=
  Plt_Ple_trans a b c h1 h2

theorem inv_mono_P {s : Inlining.state} {env : regenv} {P Q : node → Prop}
    (h : Inv cfg rsig H s env P) (hPQ : ∀ m, P m → Dom s m ∨ Q m) : Inv cfg rsig H s env Q := by
  refine ⟨h.good, h.regs, fun n i hi m hm => ?_⟩
  rcases h.succ n i hi m hm with h1 | h1
  · exact Or.inl h1
  · exact hPQ m h1

theorem inv_set {nn : positive} {s : Inlining.state} {env : regenv} {P : node → Prop} {n : node}
    {i : instruction} (h : Inv cfg rsig H s env P) (hg : Good cfg rsig H env i)
    (hr : ∀ r, r ∈ instr_regs i → Plt r s.st_nextreg)
    (hs : ∀ m, m ∈ successors_instr i → Dom s m ∨ P m) :
    Inv cfg rsig H (Inlining.state.mk s.st_nextreg nn (PTree.set n i s.st_code) s.st_stksize) env P ∧
      DomMono s (Inlining.state.mk s.st_nextreg nn (PTree.set n i s.st_code) s.st_stksize) ∧
      Dom (Inlining.state.mk s.st_nextreg nn (PTree.set n i s.st_code) s.st_stksize) n := by
  have hdom : DomMono s (Inlining.state.mk s.st_nextreg nn (PTree.set n i s.st_code) s.st_stksize) := by
    intro m hm
    show PTree.get m (PTree.set n i s.st_code) ≠ none
    rw [PTree.gsspec_proof m n i s.st_code]
    cases peq m n <;> simp_all [Dom]
  have hget : ∀ m j, PTree.get m (PTree.set n i s.st_code) = some j →
      (m = n ∧ j = i) ∨ PTree.get m s.st_code = some j := by
    intro m j hj
    rw [PTree.gsspec_proof m n i s.st_code] at hj
    cases hp : peq m n with
    | left he => rw [hp] at hj; cases hj; exact Or.inl ⟨he, rfl⟩
    | right _ => rw [hp] at hj; exact Or.inr hj
  refine ⟨⟨?_, ?_, ?_⟩, hdom, ?_⟩
  · intro m j hj
    rcases hget m j hj with ⟨-, rfl⟩ | hj
    · exact hg
    · exact h.good m j hj
  · intro m j hj
    rcases hget m j hj with ⟨-, rfl⟩ | hj
    · exact hr
    · exact h.regs m j hj
  · intro m j hj m' hm'
    rcases hget m j hj with ⟨-, rfl⟩ | hj
    · rcases hs m' hm' with h1 | h1
      · exact Or.inl (hdom m' h1)
      · exact Or.inr h1
    · rcases h.succ m j hj m' hm' with h1 | h1
      · exact Or.inl (hdom m' h1)
      · exact Or.inr h1
  · show PTree.get n (PTree.set n i s.st_code) ≠ none
    rw [PTree.gsspec_proof n n i s.st_code]
    cases hp : peq n n with
    | left _ => simp
    | right hne => exact absurd rfl hne

theorem set_instr_inv {s s' : Inlining.state} {env : regenv} {P : node → Prop} {n : node}
    {i : instruction} {inc : sincr s s'} (hset : set_instr n i s = R () s' inc)
    (h : Inv cfg rsig H s env P) (hg : Good cfg rsig H env i)
    (hr : ∀ r, r ∈ instr_regs i → Plt r s.st_nextreg)
    (hs : ∀ m, m ∈ successors_instr i → Dom s m ∨ P m) :
    Inv cfg rsig H s' env P ∧ DomMono s s' ∧ Dom s' n ∧ s'.st_nextreg = s.st_nextreg := by
  simp only [set_instr] at hset
  cases hset
  have := inv_set (nn := s.st_nextnode) (n := n) h hg hr hs
  exact ⟨this.1, this.2.1, this.2.2, rfl⟩

private theorem move_good {env : regenv} {src dst : reg} {succ : node}
    (h : env dst = env src) : Good cfg rsig H env (Iop Omove [src] dst succ) := by
  refine ⟨⟨fun _ _ _ _ _ _ heq => (by cases heq), fun _ _ _ _ heq => (by cases heq),
    fun _ hid => (by simp [addr_globals, globals_operation] at hid)⟩, ?_⟩
  intro g _ hs
  exact wt_Iopmove src dst succ h (hs succ (by simp [successors_instr]))

theorem add_moves_inv {env : regenv} {P : node → Prop} :
    ∀ (srcs dsts : List reg) (succ : node) (s s' : Inlining.state) (pc1 : node)
      (inc : sincr s s'),
      add_moves srcs dsts succ s = R pc1 s' inc →
      Inv cfg rsig H s env P → srcs.map env = dsts.map env →
      (∀ r, r ∈ srcs ++ dsts → Plt r s.st_nextreg) → Dom s succ →
      Inv cfg rsig H s' env P ∧ DomMono s s' ∧ Dom s' pc1 ∧ s'.st_nextreg = s.st_nextreg
  | src :: srcs, dst :: dsts, succ, s, s', pc1, inc, h, hinv, hmap, hregs, hsucc => by
      simp only [add_moves] at h
      obtain ⟨next, s1, i1, i2, h1, h2⟩ := bind_inv h
      simp only [add_instr] at h1
      cases h1
      have hmap := List.cons.inj (show env src :: srcs.map env = env dst :: dsts.map env from hmap)
      have hset := inv_set (nn := PArith.BinPos.Pos.succ s.st_nextnode) (n := s.st_nextnode) hinv (move_good (succ := succ) hmap.1.symm)
        (fun r hr => hregs r (by
          simp only [instr_regs, instr_uses, instr_defs, List.mem_append, List.mem_singleton] at hr
          rcases hr with rfl | rfl <;> simp))
        (fun m hm => by
          simp only [successors_instr, List.mem_singleton] at hm
          subst hm; exact Or.inl hsucc)
      obtain ⟨hi', hd', hn', hr'⟩ := add_moves_inv srcs dsts _ _ s' pc1 i2 h2 hset.1 hmap.2
        (fun r hr => hregs r (by
          simp only [List.mem_append, List.mem_cons] at hr ⊢; rcases hr with hr | hr <;> simp [hr])) hset.2.2
      exact ⟨hi', dommono_trans hset.2.1 hd', hn', hr'⟩
  | [], _, succ, s, s', pc1, inc, h, hinv, _, _, hsucc => by
      simp only [add_moves, Inlining.ret] at h
      cases h
      exact ⟨hinv, fun _ h => h, hsucc, rfl⟩
  | _ :: _, [], succ, s, s', pc1, inc, h, hinv, _, _, hsucc => by
      simp only [add_moves, Inlining.ret] at h
      cases h
      exact ⟨hinv, fun _ h => h, hsucc, rfl⟩

end Monad

/-! ## Typing a fresh register block -/

open Classical in
/-- `env`, with the block of `nreg` registers from `dreg` typed by `envg`. -/
noncomputable def extend (env : regenv) (dreg nreg : positive) (envg : regenv) : regenv :=
  fun x => if h : ∃ r, Ple r nreg ∧ shiftpos r dreg = x then envg (Classical.choose h) else env x

theorem extend_in (env : regenv) (dreg nreg : positive) (envg : regenv) (r : reg)
    (hr : Ple r nreg) : extend env dreg nreg envg (shiftpos r dreg) = envg r := by
  have h : ∃ r', Ple r' nreg ∧ shiftpos r' dreg = shiftpos r dreg := ⟨r, hr, rfl⟩
  unfold extend
  rw [dif_pos h]
  congr 1
  exact Inliningspec.shiftpos_inj _ _ _ (Classical.choose_spec h).2

theorem extend_below (env : regenv) (dreg nreg : positive) (envg : regenv) (x : reg)
    (hx : Plt x dreg) : extend env dreg nreg envg x = env x := by
  unfold extend
  rw [dif_neg]
  rintro ⟨r, _, rfl⟩
  exact Inliningspec.shiftpos_not_below r dreg hx

section Ctx

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}

theorem ctxok_transport {env env' : regenv} {P : node → Prop} {b b' : positive}
    {ctx : context} {f : function} {envf : regenv} (h : CtxOK cfg rsig H env P b ctx f envf)
    (hag : ∀ r, Plt r b → env' r = env r) (hb : Ple b b') :
    CtxOK cfg rsig H env' P b' ctx f envf := by
  refine ⟨h.wt, h.agree, h.mreg, ?_, ple_trans' h.below hb, h.prom, ?_⟩
  · intro r hr
    rw [hag _ (sreg_lt hr h.below)]
    exact h.regmap r hr
  · have hret := h.ret
    revert hret
    split
    · exact id
    · rename_i rpc rreg _
      rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [hag _ h3]; exact h1, h2, plt_ple h3 hb⟩

end Ctx

/-! ## Inlining a call -/

section Inline

variable (cfg : Cfg) (rsig : signature) (H : ident → signature → Prop)

def HF (fe : funenv) : Prop :=
  ∀ id g, PTree.get id fe = some g → ∃ envg, wt_function cfg g envg ∧ FunAgrees H g

/-- `run` expands `f` in context `ctx`, preserving the invariant and
writing every node of `f`. -/
def RunOK (fe : funenv) (run : context → function → mon Unit) : Prop :=
  ∀ ctx f envf s x s' (inc : sincr s s') env P, run ctx f s = R x s' inc →
    HF cfg H fe → Inv cfg rsig H s env P → CtxOK cfg rsig H env P s.st_nextreg ctx f envf →
    ∃ env', Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
      DomMono s s' ∧ (∀ pc, PTree.get pc f.fn_code ≠ none → Dom s' (spc ctx pc)) ∧
      Ple s.st_nextreg s'.st_nextreg

end Inline

section InlineProofs

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}

theorem hf_remove {fe : funenv} (id : ident) (h : HF cfg H fe) : HF cfg H (PTree.remove id fe) := by
  intro id' g hg
  by_cases he : id' = id
  · subst he; rw [@PTree.grs_proof function id' fe] at hg; cases hg
  · rw [@PTree.gro_proof function id' id fe he] at hg; exact h id' g hg

theorem inv_regs_mono {s t : Inlining.state} {env : regenv} {P : node → Prop}
    (h : Inv cfg rsig H s env P) (hc : t.st_code = s.st_code)
    (hr : Ple s.st_nextreg t.st_nextreg) : Inv cfg rsig H t env P := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i hi; rw [hc] at hi; exact h.good n i hi
  · intro n i hi r hr'; rw [hc] at hi; exact plt_ple (h.regs n i hi r hr') hr
  · intro n i hi m hm
    rw [hc] at hi
    rcases h.succ n i hi m hm with h1 | h1
    · exact Or.inl (by show PTree.get m t.st_code ≠ none; rw [hc]; exact h1)
    · exact Or.inr h1

theorem inline_common {fe : funenv}
    {rec : ∀ fe', size_fenv fe' < size_fenv fe → context → function → mon Unit}
    {fe' : funenv} {L : size_fenv fe' < size_fenv fe}
    (hrec : RunOK cfg rsig H fe' (rec fe' L)) (hF : HF cfg H fe')
    {ctx : context} {f g : function} {envf envg : regenv} {env : regenv} {P : node → Prop}
    {s s' : Inlining.state} {pc1 : node} {inc : sincr s s'} {args : List reg}
    (hc : CtxOK cfg rsig H env P s.st_nextreg ctx f envf) (hinv : Inv cfg rsig H s env P)
    (hgwt : wt_function cfg g envg) (hgag : FunAgrees H g)
    (hargs : args.map envf = proj_sig_args g.fn_sig) (hargsle : ∀ r, r ∈ args → Ple r ctx.mreg)
    (mk : positive → positive → context) (hmk_dreg : ∀ a b, (mk a b).dreg = b)
    (hmk_mreg : ∀ a b, (mk a b).mreg = max_reg_function g)
    (hmk_ret : ∀ a b (env1 : regenv) (nb : positive),
      (∀ r, Plt r s.st_nextreg → env1 r = env r) → Ple s.st_nextreg nb →
      match (mk a b).retinfo with
      | none => g.fn_sig.sig_res = rsig.sig_res
      | some (rpc, rreg) => env1 rreg = proj_sig_res g.fn_sig ∧ P rpc ∧ Plt rreg nb)
    (h : Inlining.bind (reserve_nodes (max_pc_function g)) (fun dpc =>
      Inlining.bind (reserve_regs (max_reg_function g)) (fun dreg =>
        Inlining.bind (rec fe' L (mk dpc dreg) g) (fun _ =>
          add_moves (sregs ctx args) (sregs (mk dpc dreg) g.fn_params)
            (spc (mk dpc dreg) g.fn_entrypoint)))) s = R pc1 s' inc) :
    ∃ env', Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
      DomMono s s' ∧ Dom s' pc1 ∧ Ple s.st_nextreg s'.st_nextreg := by
  obtain ⟨dpc, s1, i1, _, h1, h⟩ := bind_inv h
  simp only [reserve_nodes] at h1
  cases h1
  obtain ⟨dreg, s2, i2, _, h2, h⟩ := bind_inv h
  simp only [reserve_regs] at h2
  cases h2
  obtain ⟨u, s3, i3, i4, h3, h4⟩ := bind_inv h
  -- names
  let nreg := max_reg_function g
  have hret0 := hmk_ret s.st_nextnode s.st_nextreg
  have hdreg0 := hmk_dreg s.st_nextnode s.st_nextreg
  have hmreg0 := hmk_mreg s.st_nextnode s.st_nextreg
  generalize mk s.st_nextnode s.st_nextreg = ctx' at h3 h4 hret0 hdreg0 hmreg0
  let nb := PArith.BinPos.Pos.add s.st_nextreg nreg
  let env1 := extend env s.st_nextreg nreg envg
  have hag1 : ∀ r, Plt r s.st_nextreg → env1 r = env r := fun r hr => extend_below _ _ _ _ _ hr
  have hnb : Ple s.st_nextreg nb := by
    unfold Ple PArith.BinPos.Pos.le
    have := posToNat_add s.st_nextreg nreg
    show posToNat s.st_nextreg ≤ posToNat (PArith.BinPos.Pos.add s.st_nextreg nreg)
    omega
  let P' : node → Prop := fun m => P m ∨ ∃ pc, PTree.get pc g.fn_code ≠ none ∧ m = spc ctx' pc
  have hinv2 : Inv cfg rsig H (Inlining.state.mk nb (PArith.BinPos.Pos.add s.st_nextnode
      (max_pc_function g)) s.st_code s.st_stksize) env1 P' :=
    inv_mono_P (inv_regs_mono (inv_extend hinv hag1) rfl hnb) (fun m hm => Or.inr (Or.inl hm))
  have hctx' : CtxOK cfg rsig H env1 P' nb ctx' g envg := by
    refine ⟨hgwt, hgag, hmreg0, ?_, ?_, ?_, ?_⟩
    · intro r hr
      show env1 (shiftpos r ctx'.dreg) = envg r
      rw [hdreg0]
      exact extend_in _ _ _ _ r (by rw [hmreg0] at hr; exact hr)
    · rw [hdreg0, hmreg0]; exact Nat.le_refl _
    · intro pc hpc; exact Or.inr ⟨pc, hpc, rfl⟩
    · have := hret0 env1 nb hag1 hnb
      revert this
      cases ctx'.retinfo with
      | none => exact id
      | some ri =>
          obtain ⟨rpc, rreg⟩ := ri
          rintro ⟨a, b, c⟩; exact ⟨a, Or.inl b, c⟩
  obtain ⟨env2, hinv3, hag2, hdom3, hfill, hple3⟩ := hrec ctx' g envg _ u s3 i3 env1 P' h3 hF hinv2 hctx'
  have hag21 : ∀ r, Plt r s.st_nextreg → env2 r = env r :=
    fun r hr => by rw [hag2 r (plt_ple hr hnb), hag1 r hr]
  have hsrc : ∀ r, r ∈ sregs ctx args → Plt r s.st_nextreg := by
    intro r hr
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
    exact sreg_lt (hargsle r0 h0) hc.below
  have hdst : ∀ r, r ∈ sregs ctx' g.fn_params → Plt r nb := by
    intro r hr
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
    exact sreg_lt (by rw [hmreg0]; exact max_reg_function_params g r0 h0) hctx'.below
  have hmap : (sregs ctx args).map env2 = (sregs ctx' g.fn_params).map env2 := by
    have e1 : (sregs ctx args).map env2 = (sregs ctx args).map env :=
      List.map_congr_left (fun r hr => hag21 r (hsrc r hr))
    have e2 : (sregs ctx' g.fn_params).map env2 = (sregs ctx' g.fn_params).map env1 :=
      List.map_congr_left (fun r hr => hag2 r (hdst r hr))
    have e3 := sregs_type (env := env) ctx args (fun r hr => hc.regmap r (hargsle r hr))
    have e4 := sregs_type (env := env1) ctx' g.fn_params (fun r hr => hctx'.regmap r
        (by rw [hmreg0]; exact max_reg_function_params g r hr))
    exact e1.trans (e3.trans (hargs.trans (hgwt.wt_params.symm.trans (e4.symm.trans e2.symm))))
  have hentry : Dom s3 (spc ctx' g.fn_entrypoint) := by
    obtain ⟨j, hj⟩ := hgwt.wt_entrypoint
    exact hfill _ (by rw [hj]; simp)
  obtain ⟨hinv4, hdom4, hpc1, hreg4⟩ := add_moves_inv _ _ _ s3 s' pc1 i4 h4 hinv3 hmap
    (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact plt_ple (hsrc r hr) (ple_trans' hnb hple3)
      · exact plt_ple (hdst r hr) hple3) hentry
  refine ⟨env2, inv_mono_P hinv4 (fun m hm => ?_), hag21, ?_, hpc1, ?_⟩
  · rcases hm with hm | ⟨pc, hpc, rfl⟩
    · exact Or.inr hm
    · exact Or.inl (hdom4 _ (hfill pc hpc))
  · intro m hm
    exact hdom4 m (hdom3 m (by unfold Dom at hm ⊢; exact hm))
  · rw [hreg4]; exact ple_trans' hnb hple3

end InlineProofs

/-! ## One instruction -/

section Instr

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}

private theorem inop_good {env : regenv} (n : node) : Good cfg rsig H env (Inop n) :=
  ⟨⟨fun _ _ _ _ _ _ heq => (by cases heq), fun _ _ _ _ heq => (by cases heq),
    fun _ hid => (by simp [addr_globals] at hid)⟩,
    fun _ _ hs => wt_Inop n (hs n (by simp [successors_instr]))⟩

theorem straight_case {ctx : context} {f : function} {envf env : regenv} {P : node → Prop}
    {s s' : Inlining.state} {inc : sincr s s'} {pc : node} {instr : instruction}
    (hc : CtxOK cfg rsig H env P s.st_nextreg ctx f envf) (hinv : Inv cfg rsig H s env P)
    (hi : PTree.get pc f.fn_code = some instr)
    (h : set_instr (spc ctx pc) (straight ctx instr) s = R () s' inc) :
    ∃ env', Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
      DomMono s s' ∧ Dom s' (spc ctx pc) ∧ Ple s.st_nextreg s'.st_nextreg := by
  obtain ⟨hg, hr, hs⟩ := straight_good hc hi
  obtain ⟨h1, h2, h3, h4⟩ := set_instr_inv h hinv hg hr (fun m hm => Or.inr (hs m hm))
  exact ⟨env, h1, fun _ _ => rfl, h2, h3, by rw [h4]; exact Nat.le_refl _⟩

theorem inlined_case {ctx : context} {env : regenv} {P : node → Prop}
    {s s1 s' : Inlining.state} {inc : sincr s1 s'} {pc next : node}
    (hinv : Inv cfg rsig H s env P)
    (h1 : ∃ env', Inv cfg rsig H s1 env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
      DomMono s s1 ∧ Dom s1 next ∧ Ple s.st_nextreg s1.st_nextreg)
    (h : set_instr (spc ctx pc) (Inop next) s1 = R () s' inc) :
    ∃ env', Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
      DomMono s s' ∧ Dom s' (spc ctx pc) ∧ Ple s.st_nextreg s'.st_nextreg := by
  obtain ⟨env1, hinv1, hag1, hdom1, hnext, hple1⟩ := h1
  obtain ⟨h2, h3, h4, h5⟩ := set_instr_inv h hinv1 (inop_good next)
    (fun r hr => by simp [instr_regs, instr_uses, instr_defs] at hr)
    (fun m hm => by simp [successors_instr] at hm; subst hm; exact Or.inl hnext)
  exact ⟨env1, h2, hag1, dommono_trans hdom1 h3, h4, by rw [h5]; exact hple1⟩

theorem expand_instr_ok {fe : funenv}
    {rec : ∀ fe', size_fenv fe' < size_fenv fe → context → function → mon Unit}
    (hrec : ∀ fe' L, RunOK cfg rsig H fe' (rec fe' L)) (hF : HF cfg H fe)
    {ctx : context} {f : function} {envf env : regenv} {P : node → Prop}
    {s s' : Inlining.state} {inc : sincr s s'} {pc : node} {instr : instruction}
    (hc : CtxOK cfg rsig H env P s.st_nextreg ctx f envf) (hinv : Inv cfg rsig H s env P)
    (hi : PTree.get pc f.fn_code = some instr)
    (h : expand_instr fe rec ctx pc instr s = R () s' inc) :
    ∃ env', Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
      DomMono s s' ∧ Dom s' (spc ctx pc) ∧ Ple s.st_nextreg s'.st_nextreg := by
  have hw := hc.wt.wt_instrs pc _ hi
  have hle : ∀ r, r ∈ instr_regs instr → Ple r ctx.mreg := fun r hr => by
    rw [hc.mreg]; exact max_reg_function_regs f pc instr r hi hr
  cases instr with
  | Icall sg ros args res succ =>
      simp only [expand_instr] at h
      generalize can_inline fe sg ros = d at h
      cases d with
      | Cannot_inline => exact straight_case hc hinv hi h
      | Can_inline id g htgt lookup hsig =>
        obtain ⟨next, s1, i1, i2, h1, h2⟩ := bind_inv h
        obtain ⟨envg, hgwt, hgag⟩ := hF id g lookup
        cases hw with
        | wt_Icall _ _ _ _ _ _ hargs hres hsucc =>
            refine inlined_case hinv ?_ h2
            refine inline_common (hrec _ _) (hf_remove id hF) hc hinv hgwt hgag
              (by rw [hsig]; exact hargs)
              (fun r hr => hle r (by cases ros <;> simp [instr_regs, instr_uses, hr]))
              (fun dpc dreg => callcontext ctx dpc dreg (max_reg_function g) g.fn_stacksize succ res)
              (fun _ _ => rfl) (fun _ _ => rfl) ?_ h1
            intro a b env1 nb hag hnb
            have hres_le : Ple res ctx.mreg := hle res (by simp [instr_regs, instr_defs])
            have hlt := sreg_lt hres_le hc.below
            refine ⟨?_, ?_, plt_ple hlt hnb⟩
            · show env1 (sreg ctx res) = _
              rw [hag _ hlt, hc.regmap res hres_le, hres, hsig]
            · obtain ⟨j, hj⟩ := hsucc
              exact hc.prom succ (by rw [hj]; simp)
  | Itailcall sg ros args =>
      simp only [expand_instr] at h
      generalize can_inline fe sg ros = d at h
      cases d with
      | Cannot_inline =>
        have : set_instr (spc ctx pc) (straight ctx (Itailcall sg ros args)) s = R () s' inc := by
          simp only [straight]
          revert h
          cases ctx.retinfo with
          | none => exact id
          | some ri => obtain ⟨rpc, rreg⟩ := ri; exact id
        exact straight_case hc hinv hi this
      | Can_inline id g htgt lookup hsig =>
        obtain ⟨next, s1, i1, i2, h1, h2⟩ := bind_inv h
        obtain ⟨envg, hgwt, hgag⟩ := hF id g lookup
        cases hw with
        | wt_Itailcall _ _ _ _ hargs hres _ =>
            refine inlined_case hinv ?_ h2
            refine inline_common (hrec _ _) (hf_remove id hF) hc hinv hgwt hgag
              (by rw [hsig]; exact hargs)
              (fun r hr => hle r (by cases ros <;> simp [instr_regs, instr_uses, hr]))
              (fun dpc dreg => tailcontext ctx dpc dreg (max_reg_function g) g.fn_stacksize)
              (fun _ _ => rfl) (fun _ _ => rfl) ?_ h1
            intro a b env1 nb hag hnb
            have hret := hc.ret
            show match ctx.retinfo with
              | none => g.fn_sig.sig_res = rsig.sig_res
              | some (rpc, rreg) => env1 rreg = proj_sig_res g.fn_sig ∧ P rpc ∧ Plt rreg nb
            revert hret
            cases ctx.retinfo with
            | none => intro hret; rw [hsig, hres, hret]
            | some ri =>
                obtain ⟨rpc, rreg⟩ := ri
                rintro ⟨h1, h2, h3⟩
                refine ⟨?_, h2, plt_ple h3 hnb⟩
                rw [hag _ h3, h1]
                unfold proj_sig_res; rw [hsig, hres]
  | Ireturn res =>
      have : set_instr (spc ctx pc) (straight ctx (Ireturn res)) s = R () s' inc := by
        simp only [straight]
        simp only [expand_instr] at h
        revert h
        cases ctx.retinfo with
        | none => exact id
        | some ri => exact id
      exact straight_case hc hinv hi this
  | Inop _ => exact straight_case hc hinv hi h
  | Iop _ _ _ _ => exact straight_case hc hinv hi h
  | Iload _ _ _ _ _ => exact straight_case hc hinv hi h
  | Istore _ _ _ _ _ => exact straight_case hc hinv hi h
  | Ibuiltin _ _ _ _ => exact straight_case hc hinv hi h
  | Icond _ _ _ _ => exact straight_case hc hinv hi h
  | Ijumptable _ _ => exact straight_case hc hinv hi h

end Instr

/-! ## Whole CFG -/

section Cfg

variable {cfg : Cfg} {rsig : signature} {H : ident → signature → Prop}

open CompCert4Lean.Backend.Inliningspec in
theorem iter_ok {fe : funenv}
    {rec : ∀ fe', size_fenv fe' < size_fenv fe → context → function → mon Unit}
    (hrec : ∀ fe' L, RunOK cfg rsig H fe' (rec fe' L)) (hF : HF cfg H fe)
    {ctx : context} {f : function} {envf : regenv} {P : node → Prop} :
    ∀ (l : List (positive × instruction)) {s s' : Inlining.state} {inc : sincr s s'}
      {env : regenv},
      mlist_iter2 (expand_instr fe rec ctx) l s = R () s' inc →
      (∀ p, p ∈ l → PTree.get p.1 f.fn_code = some p.2) →
      Inv cfg rsig H s env P → CtxOK cfg rsig H env P s.st_nextreg ctx f envf →
      ∃ env', Inv cfg rsig H s' env' P ∧ (∀ r, Plt r s.st_nextreg → env' r = env r) ∧
        DomMono s s' ∧ (∀ p, p ∈ l → Dom s' (spc ctx p.1)) ∧
        Ple s.st_nextreg s'.st_nextreg
  | [], s, s', inc, env, h, _, hinv, _ => by
      simp only [mlist_iter2, Inlining.ret] at h
      cases h
      exact ⟨env, hinv, fun _ _ => rfl, fun _ h => h, (fun _ hp => by cases hp),
        Nat.le_refl _⟩
  | (pc, i) :: l, s, s', inc, env, h, hl, hinv, hc => by
      simp only [mlist_iter2] at h
      obtain ⟨u, s1, i1, i2, h1, h2⟩ := bind_inv h
      cases u
      obtain ⟨env1, hinv1, hag1, hdom1, hpc1, hple1⟩ :=
        expand_instr_ok hrec hF hc hinv (hl (pc, i) (List.mem_cons_self ..)) h1
      obtain ⟨env2, hinv2, hag2, hdom2, hl2, hple2⟩ :=
        iter_ok hrec hF l h2 (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hinv1
          (ctxok_transport hc hag1 hple1)
      refine ⟨env2, hinv2, fun r hr => ?_, dommono_trans hdom1 hdom2, ?_, ple_trans' hple1 hple2⟩
      · rw [hag2 r (plt_ple hr hple1), hag1 r hr]
      · intro p hp
        rcases List.mem_cons.mp hp with hp | hp
        · subst hp; exact hdom2 _ hpc1
        · exact hl2 p hp

open CompCert4Lean.Backend.Inliningspec in
theorem rec_ok {fe : funenv}
    {rec : ∀ fe', size_fenv fe' < size_fenv fe → context → function → mon Unit}
    (hrec : ∀ fe' L, RunOK cfg rsig H fe' (rec fe' L)) :
    RunOK cfg rsig H fe (expand_cfg_rec fe rec) := by
  intro ctx f envf s x s' inc env P h hF hinv hc
  simp only [expand_cfg_rec] at h
  obtain ⟨u, s1, i1, i2, h1, h2⟩ := bind_inv h
  simp only [request_stack] at h1
  cases h1
  obtain ⟨i', hit⟩ := ptree_mfold_spec _ _ _ _ _ _ _ h2
  obtain ⟨env', hinv', hag, hdom, hl, hple⟩ := iter_ok hrec hF _ hit
    (fun p hp => PTree.elements_complete_proof _ _ _ hp)
    (inv_regs_mono hinv rfl (Nat.le_refl _)) hc
  refine ⟨env', hinv', hag, fun m hm => hdom m hm, fun pc hpc => ?_, hple⟩
  cases hg : PTree.get pc f.fn_code with
  | none => exact absurd hg hpc
  | some i => exact hl (pc, i) (PTree.elements_correct_proof _ _ hg)

open CompCert4Lean.Foundation.Recursion.Rocq.Coq.Init.Wf
open CompCert4Lean.Foundation.Recursion.Rocq.Coq.Arith.Wf_nat in
theorem expand_cfg_ok (fe : funenv) : RunOK cfg rsig H fe (expand_cfg fe) := by
  apply well_founded_ind (R := ltof _ size_fenv)
    (P := fun fe => RunOK cfg rsig H fe (expand_cfg fe))
  · exact well_founded_ltof _ _
  · intro fe ih ctx f envf s x s' inc env P h
    unfold expand_cfg at h
    rw [CompCert4Lean.Lib.Wfsimpl.unroll_Fixm] at h
    exact rec_ok (rec := fun fe' _ => expand_cfg fe') (fun fe' L => ih fe' L) ctx f envf s x s'
      inc env P h

end Cfg

/-! ## Functions -/

section Fun

variable {cfg : Cfg} {H : ident → signature → Prop}

theorem norepet_map_inj {A B : Type} (g : A → B) (hg : ∀ x y, g x = g y → x = y) :
    ∀ {l : List A}, list_norepet l → list_norepet (l.map g)
  | _, .nil _ => .nil _
  | _, .cons hd hnot htl => by
      refine .cons (g hd) ?_ (norepet_map_inj g hg htl)
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
      exact hnot (hg _ _ he ▸ hx)

open CompCert4Lean.Backend.Inliningspec in
theorem transf_function_wt {fe : funenv} {f f' : function} {envf : regenv}
    (hF : HF cfg H fe) (hwt : wt_function cfg f envf) (hag : FunAgrees H f)
    (h : Inlining.transf_function fe f = .OK f') :
    ∃ env', wt_function cfg f' env' ∧ FunAgrees H f' := by
  unfold Inlining.transf_function at h
  cases he : expand_function fe f initstate with
  | R ctx s3 inc =>
  rw [he] at h
  simp only at h
  split at h
  case h_2 => cases h
  case h_1 =>
  cases h
  simp only [expand_function] at he
  obtain ⟨dpc, s1, i1, _, h1, he⟩ := bind_inv he
  simp only [reserve_nodes] at h1
  cases h1
  obtain ⟨dreg, s2, i2, _, h2, he⟩ := bind_inv he
  simp only [reserve_regs] at h2
  cases h2
  obtain ⟨u, s3, i3, i4, h3, h4⟩ := bind_inv he
  simp only [Inlining.ret] at h4
  cases h4
  -- the root context
  generalize hctx : initcontext initstate.st_nextnode initstate.st_nextreg (max_reg_function f)
    f.fn_stacksize = ctx at h3
  have hdreg : ctx.dreg = initstate.st_nextreg := by rw [← hctx]; rfl
  have hmreg : ctx.mreg = max_reg_function f := by rw [← hctx]; rfl
  have hret : ctx.retinfo = none := by rw [← hctx]; rfl
  let nb := PArith.BinPos.Pos.add initstate.st_nextreg (max_reg_function f)
  let env1 := extend (fun _ => Tint) initstate.st_nextreg (max_reg_function f) envf
  let P0 : node → Prop := fun m => ∃ pc, PTree.get pc f.fn_code ≠ none ∧ m = spc ctx pc
  have hinv : Inv cfg f.fn_sig H (Inlining.state.mk nb
      (PArith.BinPos.Pos.add initstate.st_nextnode (max_pc_function f))
      initstate.st_code initstate.st_stksize) env1 P0 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro n i hi <;>
      exact nomatch hi.symm.trans (PTree.gempty instruction n)
  have hc : CtxOK cfg f.fn_sig H env1 P0 nb ctx f envf := by
    refine ⟨hwt, hag, hmreg, ?_, ?_, ?_, ?_⟩
    · intro r hr
      show env1 (shiftpos r ctx.dreg) = envf r
      rw [hdreg]
      exact extend_in _ _ _ _ r (by rw [hmreg] at hr; exact hr)
    · rw [hdreg, hmreg]; exact Nat.le_refl _
    · intro pc hpc; exact ⟨pc, hpc, rfl⟩
    · rw [hret]
  obtain ⟨env', hinv', hag', _, hfill, _⟩ :=
    expand_cfg_ok (cfg := cfg) (rsig := f.fn_sig) (H := H) fe ctx f envf _ u s3 i3 env1 P0 h3 hF hinv hc
  have hP : ∀ m, P0 m → Dom s3 m := by
    rintro m ⟨pc, hpc, rfl⟩; exact hfill pc hpc
  have hdst : ∀ r, r ∈ sregs ctx f.fn_params → Plt r nb := by
    intro r hr
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
    exact sreg_lt (by rw [hmreg]; exact max_reg_function_params f r0 h0) hc.below
  refine ⟨env', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show (sregs ctx f.fn_params).map env' = proj_sig_args f.fn_sig
    have e2 : (sregs ctx f.fn_params).map env' = (sregs ctx f.fn_params).map env1 :=
      List.map_congr_left (fun r hr => hag' r (hdst r hr))
    have e4 := sregs_type (env := env1) ctx f.fn_params (fun r hr => hc.regmap r
        (by rw [hmreg]; exact max_reg_function_params f r hr))
    exact e2.trans (e4.trans hwt.wt_params)
  · exact norepet_map_inj (sreg ctx) (fun x y hxy => shiftpos_inj x y _ hxy) hwt.wt_norepet
  · intro pc i hi
    refine (hinv'.good pc i hi).2 _ rfl (fun m hm => ?_)
    have := hinv'.succ pc i hi m hm
    have hd : Dom s3 m := this.elim id (hP m)
    unfold Dom at hd
    cases hg : PTree.get m s3.st_code with
    | none => exact absurd hg hd
    | some j => exact ⟨j, hg⟩
  · obtain ⟨j, hj⟩ := hwt.wt_entrypoint
    have hd := hfill f.fn_entrypoint (by rw [hj]; simp)
    unfold Dom at hd
    show ∃ i, PTree.get (spc ctx f.fn_entrypoint) s3.st_code = some i
    cases hg : PTree.get (spc ctx f.fn_entrypoint) s3.st_code with
    | none => exact absurd hg hd
    | some j => exact ⟨j, rfl⟩
  · intro pc i hi
    exact (hinv'.good pc i hi).1

end Fun

/-! ## Programs -/

section Prog

open CompCert4Lean.Common.Errors

theorem transf_globdefs_var_mem {A B V W : Type} (tfun : ident → A → res B)
    (tvar : ident → V → res W) :
    ∀ (defs : List (ident × globdef A V)) (defs' : List (ident × globdef B W)),
      transf_globdefs tfun tvar defs = OK defs' →
      ∀ i w, (i, Gvar w) ∈ defs' → ∃ v, (i, Gvar v) ∈ defs ∧ w.gvar_init = v.gvar_init
  | [], defs', h, i, w, hm => by
      simp [transf_globdefs] at h
      subst h
      cases hm
  | (j, .Gfun f) :: rest, defs', h, i, w, hm => by
      simp only [transf_globdefs] at h
      cases hf : tfun j f with
      | Error _ => simp [hf] at h
      | OK g =>
          cases hr : transf_globdefs tfun tvar rest with
          | Error _ => simp [hf, hr] at h
          | OK tail =>
              simp [hf, hr] at h
              subst h
              rcases List.mem_cons.mp hm with he | hm
              · simp at he
              · obtain ⟨v, hin, hv⟩ := transf_globdefs_var_mem tfun tvar rest tail hr i w hm
                exact ⟨v, List.mem_cons_of_mem _ hin, hv⟩
  | (j, .Gvar v) :: rest, defs', h, i, w, hm => by
      simp only [transf_globdefs] at h
      cases hv : transf_globvar tvar j v with
      | Error _ => simp [hv] at h
      | OK g =>
          cases hr : transf_globdefs tfun tvar rest with
          | Error _ => simp [hv, hr] at h
          | OK tail =>
              simp [hv, hr] at h
              subst h
              rcases List.mem_cons.mp hm with he | hm
              · simp only [Prod.mk.injEq, globdef.Gvar.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                refine ⟨v, List.mem_cons_self .., ?_⟩
                unfold transf_globvar at hv
                split at hv
                · cases hv
                · cases hv; rfl
              · obtain ⟨v', hin, hv'⟩ := transf_globdefs_var_mem tfun tvar rest tail hr i w hm
                exact ⟨v', List.mem_cons_of_mem _ hin, hv'⟩

/-- Agreement through a partial function transformation that preserves
agreement of each function with the source program's helpers. -/
theorem transform_partial_agree (tf : function → res function) (p p' : program)
    (ht : transform_partial_program (transf_partial_fundef tf) p = OK p')
    (h : RuntimeCallsAgree p)
    (hf : ∀ i f f', (i, Gfun (Internal f)) ∈ p.prog_defs → tf f = OK f' →
      FunAgrees (IsHelper p) f') :
    RuntimeCallsAgree p' := by
  unfold transform_partial_program transform_partial_program2 at ht
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at ht
  | OK defs =>
      simp [hd] at ht
      have hdefs : p'.prog_defs = defs := by cases ht; rfl
      have hH : ∀ id sg, IsHelper p' id sg → IsHelper p id sg := by
        rintro id sg ⟨name, hm⟩
        rw [hdefs] at hm
        obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem _ _ _ _ hd _ _ hm
        cases fd with
        | Internal f =>
            simp only [transf_partial_fundef] at hfd
            cases hf : tf f with
            | Error _ => simp [hf] at hfd
            | OK _ => simp [hf] at hfd
        | External ef =>
            simp [transf_partial_fundef] at hfd
            cases hfd
            exact ⟨name, hin⟩
      refine ⟨?_, ?_⟩
      · intro i f' hm pc ins hins
        rw [hdefs] at hm
        obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem _ _ _ _ hd _ _ hm
        cases fd with
        | External ef => simp [transf_partial_fundef] at hfd
        | Internal f =>
            simp only [transf_partial_fundef] at hfd
            cases hf' : tf f with
            | Error _ => simp [hf'] at hfd
            | OK g =>
                simp [hf'] at hfd
                cases hfd
                have ha := hf i f _ hin hf' pc ins hins
                exact ⟨fun sg id args res s sg' heq hh => ha.call sg id args res s sg' heq (hH _ _ hh),
                  fun sg id args sg' heq hh => ha.tailcall sg id args sg' heq (hH _ _ hh),
                  fun id hid sg hh => ha.noaddr id hid sg (hH _ _ hh)⟩
      · intro i w hm id ofs hinit sg hh
        rw [hdefs] at hm
        obtain ⟨v, hin, hv⟩ := transf_globdefs_var_mem _ _ _ _ hd _ _ hm
        rw [hv] at hinit
        exact h.vars i v hin id ofs hinit sg (hH _ _ hh)

theorem funenv_hf {cfg : Cfg} {H : ident → signature → Prop} (icfg : InliningConfig)
    (p : program) (hwt : wt_program cfg p)
    (hag : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → FunAgrees H f) :
    HF cfg H (funenv_program icfg p) := by
  intro id g hg
  have hm := in_prog_defmap _ _ p id _ (Inliningspec.funenv_program_compat icfg p id g hg)
  cases hwt _ _ hm with
  | wt_function_internal _ env h => exact ⟨env, h, hag _ _ hm⟩

theorem funagrees_false (f : function) : FunAgrees (fun _ _ => False) f :=
  fun _ _ _ => ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim, fun _ _ _ h => h⟩

theorem transf_program_wt (cfg : Cfg) (icfg : InliningConfig) (p p' : program)
    (ht : Inlining.transf_program icfg p = OK p') (hwt : wt_program cfg p) :
    wt_program cfg p' := by
  have hF : HF cfg (fun _ _ => False) (funenv_program icfg p) :=
    funenv_hf icfg p hwt (fun _ f _ => funagrees_false f)
  refine wt_program_transform_partial_mem cfg _ p p' (fun i f f' env _ htf hw => ?_) hwt ht
  exact (transf_function_wt hF hw (funagrees_false f) htf).imp fun _ h => h.1

theorem transf_program_agree (cfg : Cfg) (icfg : InliningConfig) (p p' : program)
    (ht : Inlining.transf_program icfg p = OK p') (hwt : wt_program cfg p)
    (hag : RuntimeCallsAgree p) : RuntimeCallsAgree p' := by
  have hF := funenv_hf (cfg := cfg) icfg p hwt hag.funs
  refine transform_partial_agree _ p p' ht hag (fun i f f' hin htf => ?_)
  cases hwt _ _ hin with
  | wt_function_internal _ env hw =>
      exact (transf_function_wt hF hw (hag.funs i f hin) htf).elim fun _ h => h.2

end Prog

end CompCert4Lean.Backend.Inliningtyping
