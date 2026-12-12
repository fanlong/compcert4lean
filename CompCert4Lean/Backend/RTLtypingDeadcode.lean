import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.Deadcode
import CompCert4Lean.Backend.RTLruntimeCalls

/-!
# Deadcode preserves RTL well-typedness

Deadcode replaces an operation or load whose result is needed only as the
32-bit integer zero (`is_int_zero`) by `Ointconst zero`. That is well-typed
only when the result register has type `Tint`. The neededness analysis only
ever attaches a 32-bit mask `nval.I` to registers of type `Tint`: every such
need comes from an integer operation, an integer store or a move between
registers of the same type. This file proves that invariant over the
neededness fixpoint and derives preservation of `wt_function`.
-/

namespace CompCert4Lean.Backend.RTLtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.NeedDomain
open CompCert4Lean.Backend.Kildall
open CompCert4Lean.X86.Op
open CompCert4Lean.X86.NeedOp

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-! ## A generic invariant for the dataflow solver -/

/-- Any predicate that holds of `bot`, is closed under `lub` and is preserved by
the transfer function holds of every value of a `fixpoint_from` result. -/
theorem fixpoint_from_invariant {A : Type} {LAT : SemiLattice} {NS : NodeSetOps}
    (code : PTreeT A) (successors : A → List positive)
    (transf : positive → LAT.t → LAT.t) (P : LAT.t → Prop)
    (P_bot : P LAT.bot) (P_lub : ∀ x y, P x → P y → P (LAT.lub x y))
    (P_transf : ∀ n x, P x → P (transf n x))
    (start : Dataflow_Solver.state LAT NS)
    (hstart : ∀ x v, PTree.get x start.aval = some v → P v)
    (res : PMapT LAT.t)
    (hfix : Dataflow_Solver.fixpoint_from code successors transf start = some res) :
    ∀ pc, P (PMap.get pc res) := by
  let inv : Dataflow_Solver.state LAT NS → Prop :=
    fun st => ∀ x v, PTree.get x st.aval = some v → P v
  have habs : ∀ st n, inv st → P (Dataflow_Solver.abstr_value n st) := by
    intro st n hst
    unfold Dataflow_Solver.abstr_value
    cases h : PTree.get n st.aval with
    | none => exact P_bot
    | some v => exact hst n v h
  have hset : ∀ (st : Dataflow_Solver.state LAT NS) n (v : LAT.t), inv st → P v →
      ∀ x w, PTree.get x (PTree.set n v (st.aval : PTree.tree LAT.t)) = some w → P w := by
    intro st n v hst hv x w hx
    rw [PTree.gsspec_proof] at hx
    cases hpeq : CompCert4Lean.Lib.Coqlib.peq x n with
    | left heq =>
        rw [hpeq] at hx
        cases hx
        exact hv
    | right hne =>
        rw [hpeq] at hx
        exact hst x w hx
  have hprop : ∀ (st : Dataflow_Solver.state LAT NS) (v : LAT.t) (n : positive),
      inv st → P v → inv (Dataflow_Solver.propagate_succ st v n) := by
    intro st v n hst hv
    unfold Dataflow_Solver.propagate_succ
    cases hget : PTree.get n st.aval with
    | none => exact hset st n v hst hv
    | some oldl =>
        by_cases hbeq : LAT.beq oldl (LAT.lub oldl v) = true
        · simp only [hbeq, ↓reduceIte]
          exact hst
        · have hfalse : LAT.beq oldl (LAT.lub oldl v) = false :=
            Bool.eq_false_iff.mpr hbeq
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          exact hset st n _ hst (P_lub _ _ (hst n oldl hget) hv)
  have hlist : ∀ (l : List positive) (st : Dataflow_Solver.state LAT NS) (v : LAT.t),
      inv st → P v → inv (Dataflow_Solver.propagate_succ_list st v l) := by
    intro l
    induction l with
    | nil => intro st v hst _; exact hst
    | cons n rem ih =>
        intro st v hst hv
        exact ih _ v (hprop st v n hst hv) hv
  have hstep : ∀ st, inv st →
      match Dataflow_Solver.step code successors transf st with
      | .inl b => ∀ pc, P (PMap.get pc b)
      | .inr st' => inv st' := by
    intro st hst
    unfold Dataflow_Solver.step
    cases hpick : NS.pick st.worklist with
    | none =>
        simp only []
        intro pc
        unfold PMap.get
        cases h : PTree.get pc st.aval with
        | none => exact P_bot
        | some v => exact hst pc v h
    | some pair =>
        rcases pair with ⟨n, rem⟩
        cases hcode : PTree.get n code with
        | none =>
            simp only [hcode]
            exact hst
        | some instr =>
            simp only [hcode]
            exact hlist _ { aval := st.aval, worklist := rem, visited := st.visited }
              _ hst (P_transf n _ (habs st n hst))
  exact CompCert4Lean.Lib.Iteration.PrimIter.iterate_prop _ _
    (Dataflow_Solver.step code successors transf) inv (fun b => ∀ pc, P (PMap.get pc b))
    (fun a ha => by
      have h := hstep a ha
      revert h
      cases Dataflow_Solver.step code successors transf a <;> exact id)
    start res hfix hstart

/-! ## Neededness: 32-bit masks only on `Tint` registers -/

section Deadcode

/-- Every register whose need is a 32-bit mask has type `Tint`. -/
def NIok (env : regenv) (ne : nenv) : Prop := ∀ r m, NE.get r ne = .I m → env r = Tint

theorem ne_get_set (p q : positive) (v : nval) (x : NE.t) :
    NE.get q (NE.set p v x) = if q = p then v else NE.get q x := by
  have h := NE.gsspec_proof p v x q
  change NE.get q (NE.set p v x) = _ at h
  rw [h]
  cases hpq : CompCert4Lean.Lib.Coqlib.peq q p with
  | left heq => simp only [heq, ↓reduceIte]; rfl
  | right hne => simp [hne]

theorem ne_get_lub (q : positive) (x y : NE.t) :
    NE.get q (NE.lub x y) = nlub (NE.get q x) (NE.get q y) := by
  unfold NE.lub NE.get
  erw [PTree.gcombine_proof _ rfl]
  cases hx : PTree.get q x <;> cases hy : PTree.get q y <;>
    simp [NVal.lub, NVal.bot, nlub] <;> first | rfl | (rename_i a _; cases a <;> rfl) | (rename_i a; cases a <;> rfl)

theorem NIok_bot (env : regenv) : NIok env NE.bot := by
  intro r m h
  unfold NE.get NE.bot at h
  rw [PTree.gempty] at h
  cases h

theorem nlub_I {a b : nval} {m} (h : nlub a b = .I m) :
    (∃ m', a = .I m') ∨ (∃ m', b = .I m') := by
  cases a <;> cases b <;> simp [nlub] at h ⊢

theorem NIok_lub {env : regenv} {x y : NE.t} (hx : NIok env x) (hy : NIok env y) :
    NIok env (NE.lub x y) := by
  intro r m h
  rw [ne_get_lub] at h
  rcases nlub_I h with ⟨m', h'⟩ | ⟨m', h'⟩
  · exact hx r m' h'
  · exact hy r m' h'

theorem NIok_set {env : regenv} {ne : NE.t} {p : positive} {v : nval}
    (hne : NIok env ne) (hv : ∀ m, v = .I m → env p = Tint) : NIok env (NE.set p v ne) := by
  intro r m h
  rw [ne_get_set] at h
  by_cases hr : r = p
  · subst hr; simp at h; exact hv m h
  · simp [hr] at h; exact hne r m h

theorem NIok_kill {env : regenv} {ne : NE.t} (r : positive) (hne : NIok env ne) :
    NIok env (Deadcode.kill r ne) :=
  NIok_set hne (by intro m h; cases h)

theorem NIok_add_need_all {env : regenv} {ne : NE.t} (r : positive) (hne : NIok env ne) :
    NIok env (Deadcode.add_need_all r ne) :=
  NIok_set hne (by intro m h; cases h)

theorem NIok_add_need {env : regenv} {ne : NE.t} {r : positive} {nv : nval}
    (hne : NIok env ne) (hv : ∀ m, nv = .I m → env r = Tint) :
    NIok env (Deadcode.add_need r nv ne) := by
  apply NIok_set hne
  intro m h
  rcases nlub_I h with ⟨m', h'⟩ | ⟨m', h'⟩
  · exact hv m' h'
  · exact hne r m' h'

theorem NIok_add_needs_all {env : regenv} :
    ∀ (rs : List reg) {ne : NE.t}, NIok env ne → NIok env (Deadcode.add_needs_all rs ne)
  | [], _, h => h
  | r :: rs, _, h => NIok_add_need_all r (NIok_add_needs_all rs h)

/-- Positionwise: a 32-bit mask is only requested for a `Tint` argument. -/
def NeedsOK : List typ → List nval → Prop
  | t :: ts, n :: ns => (∀ m, n = .I m → t = Tint) ∧ NeedsOK ts ns
  | _, _ => True

theorem NIok_add_needs {env : regenv} :
    ∀ (rs : List reg) (ns : List nval) {ne : NE.t}, NIok env ne →
      NeedsOK (rs.map env) ns → NIok env (Deadcode.add_needs rs ns ne)
  | [], _, _, h, _ => by simpa [Deadcode.add_needs] using h
  | r :: rs, [], _, h, _ => by
      simpa [Deadcode.add_needs] using NIok_add_needs_all (r :: rs) h
  | r :: rs, n :: ns, _, h, hok => by
      simp only [Deadcode.add_needs]
      exact NIok_add_need (NIok_add_needs rs ns h hok.2) hok.1


theorem needs_of_condition_ok (c : condition) :
    NeedsOK (type_of_condition c) (needs_of_condition c) := by
  cases c <;> simp [NeedsOK, needs_of_condition, type_of_condition, op1, maskzero]

theorem needs_of_addressing32_ok (a : addressing) (nv : nval) :
    NeedsOK (type_of_addressing32 a) (needs_of_addressing a nv) := by
  cases a <;> simp [NeedsOK, needs_of_addressing, type_of_addressing32,
    type_of_addressing_gen, op1, op2]

theorem modarith_I {nv : nval} {m : _} (h : modarith nv = .I m) : ∃ m', nv = .I m' := by
  cases nv <;> simp [modarith] at h ⊢

theorem needs_of_addressing64_ok (a : addressing) (nv : nval) (hnv : ∀ m, nv ≠ .I m) :
    NeedsOK (type_of_addressing64 a) (needs_of_addressing a nv) := by
  have h1 : ∀ m, modarith nv ≠ .I m := fun m h => by
    obtain ⟨m', h'⟩ := modarith_I h; exact hnv m' h'
  have h2 : ∀ m, modarith (modarith nv) ≠ .I m := fun m h => by
    obtain ⟨m', h'⟩ := modarith_I h; exact h1 m' h'
  cases a <;> simp [NeedsOK, needs_of_addressing, type_of_addressing64,
    type_of_addressing_gen, op1, op2] <;> first | exact h1 | exact h2 | skip

theorem needs_of_operation_ok (op : operation) (nv : nval)
    (hres : ∀ m, nv = .I m → (type_of_operation op).2 = Tint) :
    NeedsOK (type_of_operation op).1 (needs_of_operation op nv) := by
  cases op <;> simp [NeedsOK, needs_of_operation, type_of_operation, op1, op2,
    needs_of_condition_ok, needs_of_addressing32_ok] at hres ⊢
  all_goals first
    | exact needs_of_addressing64_ok _ _ hres
    | (cases nv <;> simp_all [modarith, NeedDomain.default, bitwise, loword, hiword,
        andlimm, orlimm, shllimm, shrlimm, shrluimm, rorl])

theorem store_argument_ok (chunk : memory_chunk) :
    ∀ m, store_argument chunk = .I m → type_of_chunk chunk = Tint := by
  cases chunk <;> simp [store_argument, type_of_chunk]

theorem NIok_transfer_builtin_arg {env : regenv} :
    ∀ (a : builtin_arg reg) (nv : nval) (na : NA.t), NIok env na.1 →
      (∀ m, nv = .I m → type_of_builtin_arg env a = Tint) →
      NIok env (Deadcode.transfer_builtin_arg nv na a).1 := by
  intro a
  induction a with
  | BA r =>
      intro nv na h hv
      obtain ⟨ne, nm⟩ := na
      exact NIok_add_need h hv
  | BA_splitlong hi lo ihhi ihlo =>
      intro nv na h _
      obtain ⟨ne, nm⟩ := na
      exact ihlo _ _ (ihhi _ _ h (by intro m hm; cases hm)) (by intro m hm; cases hm)
  | BA_addptr hi lo ihhi ihlo =>
      intro nv na h _
      obtain ⟨ne, nm⟩ := na
      exact ihlo _ _ (ihhi _ _ h (by intro m hm; cases hm)) (by intro m hm; cases hm)
  | _ =>
      intro nv na h _
      obtain ⟨ne, nm⟩ := na
      exact h

theorem NIok_transfer_builtin_args {env : regenv} :
    ∀ (al : List (builtin_arg reg)) (na : NA.t), NIok env na.1 →
      NIok env (Deadcode.transfer_builtin_args na al).1
  | [], _, h => h
  | a :: al, na, h => by
      unfold Deadcode.transfer_builtin_args
      simp only [List.foldl]
      exact NIok_transfer_builtin_args al _
        (NIok_transfer_builtin_arg a All na h (by intro m hm; cases hm))

theorem NIok_kill_builtin_res {env : regenv} {ne : NE.t} (res : builtin_res reg)
    (h : NIok env ne) : NIok env (Deadcode.kill_builtin_res res ne) := by
  cases res with
  | BR r => exact NIok_kill r h
  | BR_none => exact h
  | BR_splitlong _ _ => exact h

theorem NIok_ite_fst {env : regenv} {c : Bool} {a b : NA.t}
    (ha : NIok env a.1) (hb : NIok env b.1) : NIok env (if c = true then a else b).1 := by
  cases c <;> assumption

theorem NIok_transfer_builtin {env : regenv} (cfg : Cfg) (app : _)
    (ef : external_function) (args : List (builtin_arg reg)) (res : builtin_res reg)
    (ne : NE.t) (nm : _)
    (hargs : match ef with
        | .EF_annot _ _ _ | .EF_debug _ _ _ => True
        | _ => List.map (type_of_builtin_arg env) args = proj_sig_args (ef_sig ef))
    (h : NIok env ne) :
    NIok env (Deadcode.transfer_builtin cfg app ef args res ne nm).1 := by
  revert hargs h
  refine Deadcode.transfer_builtin_ind cfg app
    (fun ef args res ne _ r =>
      (match ef with
        | .EF_annot _ _ _ | .EF_debug _ _ _ => True
        | _ => List.map (type_of_builtin_arg env) args = proj_sig_args (ef_sig ef)) →
      NIok env ne → NIok env r.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ef args res ne nm
  · intros; rename_i h
    exact NIok_transfer_builtin_arg _ _ (_, _) (NIok_kill_builtin_res _ h)
      (by intro m hm; cases hm)
  · intros; rename_i chunk _ _ _ _ hargs h
    refine NIok_transfer_builtin_arg _ _ _
      (NIok_transfer_builtin_arg _ _ (_, _) (NIok_kill_builtin_res _ h) ?_)
      (by intro m hm; cases hm)
    intro m hm
    have := store_argument_ok chunk m hm
    simp [ef_sig, proj_sig_args] at hargs
    rw [hargs.2]
    cases chunk <;> simp_all [proj_xtype, xtype_of_chunk, type_of_chunk]
  · intros; rename_i h
    exact NIok_transfer_builtin_args _ (_, _) (NIok_kill_builtin_res _ h)
  · intros; rename_i h; exact h
  · intros; rename_i h
    exact NIok_transfer_builtin_args _ (_, _) (NIok_kill_builtin_res _ h)
  · intros; rename_i h
    exact NIok_transfer_builtin_args _ (_, _) (NIok_kill_builtin_res _ h)
  · intros; rename_i h; exact NIok_kill_builtin_res _ h
  · intros; rename_i h; exact h
  · intros; rename_i h
    exact NIok_transfer_builtin_args _ (_, _) (NIok_kill_builtin_res _ h)
  · intros; rename_i h
    exact NIok_transfer_builtin_args _ (_, _) (NIok_kill_builtin_res _ h)
  · intros; rename_i h
    exact NIok_transfer_builtin_args _ (_, _) (NIok_kill_builtin_res _ h)

theorem NIok_add_ros_need_all {env : regenv} {ne : NE.t} (ros : Sum reg ident)
    (h : NIok env ne) : NIok env (Deadcode.add_ros_need_all ros ne) := by
  cases ros with
  | inl r => exact NIok_add_need_all r h
  | inr _ => exact h

theorem NIok_add_opt_need_all {env : regenv} {ne : NE.t} (o : Option reg)
    (h : NIok env ne) : NIok env (Deadcode.add_opt_need_all o ne) := by
  cases o with
  | some r => exact NIok_add_need_all r h
  | none => exact h

theorem NIok_transfer (cfg : Cfg) (f : function) (dm : _) (approx : _) (env : regenv)
    (hwt : wt_function cfg f env) :
    ∀ pc (na : NA.t), NIok env na.1 →
      NIok env (Deadcode.transfer cfg f dm approx pc na).1 := by
  intro pc na h
  obtain ⟨ne, nm⟩ := na
  unfold Deadcode.transfer
  cases hget : PTree.get pc f.fn_code with
  | none => exact NIok_bot env
  | some i =>
      have hi := hwt.wt_instrs pc i hget
      cases hi with
      | wt_Inop => exact h
      | wt_Iopmove r1 r s hty _ =>
          refine NIok_ite_fst h (NIok_ite_fst (NIok_kill r h) ?_)
          refine NIok_add_needs [r1] _ (NIok_kill r h) ⟨?_, trivial⟩
          intro m hm
          exact hty ▸ h r m hm
      | wt_Iop op args res s _ hargs hres _ =>
          refine NIok_ite_fst h (NIok_ite_fst (NIok_kill res h) ?_)
          refine NIok_add_needs args _ (NIok_kill res h) ?_
          rw [hargs]
          exact needs_of_operation_ok op _ (fun m hm => hres.symm.trans (h res m hm))
      | wt_Iload chunk addr args dst s _ _ _ =>
          exact NIok_ite_fst h (NIok_ite_fst (NIok_kill dst h)
            (NIok_add_needs_all args (NIok_kill dst h)))
      | wt_Istore chunk addr args src s _ hsrc _ =>
          exact NIok_ite_fst (NIok_add_needs_all args
            (NIok_add_need h (fun m hm => hsrc.trans (store_argument_ok chunk m hm)))) h
      | wt_Icall sg ros args res s _ _ _ _ =>
          dsimp only
          split
          · exact NIok_add_needs_all args (NIok_add_ros_need_all ros (NIok_kill res h))
          · exact NIok_ite_fst h
              (NIok_add_needs_all args (NIok_add_ros_need_all ros (NIok_kill res h)))
      | wt_Itailcall sg ros args _ _ _ _ =>
          exact NIok_add_needs_all args (NIok_add_ros_need_all ros (NIok_bot env))
      | wt_Ibuiltin ef args res s hargs _ _ =>
          exact NIok_transfer_builtin cfg _ ef args res ne nm hargs h
      | wt_Icond cond args s1 s2 hargs _ _ =>
          dsimp only
          split
          · exact h
          refine NIok_add_needs args _ h ?_
          rw [hargs]
          exact needs_of_condition_ok cond
      | wt_Ijumptable arg tbl _ _ _ => exact NIok_add_need_all arg h
      | wt_Ireturn_none _ => exact NIok_add_opt_need_all none h
      | wt_Ireturn_some arg _ _ _ _ => exact NIok_add_opt_need_all (some arg) h

theorem deadcode_analyze_NIok (cfg : Cfg) (f : function) (dm : _) (approx : _) (env : regenv)
    (hwt : wt_function cfg f env) (an : _)
    (han : Deadcode.analyze cfg f dm approx = some an) :
    ∀ pc, NIok env (PMap.get pc an).1 := by
  unfold Deadcode.analyze Deadcode.DS.fixpoint Backward_Dataflow_Solver.fixpoint
    Dataflow_Solver.fixpoint_nodeset at han
  exact fixpoint_from_invariant (LAT := Deadcode.DS.L) (NS := NodeSetBackward)
    _ _ _ (fun na => NIok env na.1) (NIok_bot env)
    (fun _ _ hx hy => NIok_lub hx hy) (NIok_transfer cfg f dm approx env hwt) _
    (by intro x v hx; simp only [Dataflow_Solver.start_state_nodeset] at hx
        rw [PTree.gempty] at hx; cases hx) an han

theorem is_int_zero_I {nv : nval} (h : Deadcode.is_int_zero nv = true) : ∃ m, nv = .I m := by
  cases nv <;> simp [Deadcode.is_int_zero] at h ⊢

theorem operation_is_redundant_type {op : operation} {nv : nval}
    (h : operation_is_redundant op nv = true) : ∃ t, type_of_operation op = ([t], t) := by
  cases op <;> simp [operation_is_redundant] at h <;> exact ⟨_, rfl⟩

theorem deadcode_transf_instr_wt (cfg : Cfg) (f : function) (dm : _) (approx : _)
    (an : _) (env : regenv) (hwt : wt_function cfg f env)
    (hN : ∀ pc, NIok env (PMap.get pc an).1) (pc : node) (i : instruction)
    (hget : PTree.get pc f.fn_code = some i) :
    wt_instr cfg (RTL.transf_function (Deadcode.transf_instr cfg dm approx an) f) env
      (Deadcode.transf_instr cfg dm approx an pc i) := by
  have hS : ∀ s, valid_successor f s →
      valid_successor (RTL.transf_function (Deadcode.transf_instr cfg dm approx an) f) s :=
    fun s hs => (valid_successor_transf _ f s).mpr hs
  have hi := hwt.wt_instrs pc i hget
  have hmono := wt_instr_mono (f' := RTL.transf_function (Deadcode.transf_instr cfg dm approx an) f)
    hS rfl hi
  have hzero : ∀ r s, valid_successor f s → Deadcode.is_int_zero (nreg (PMap.get pc an).1 r) = true →
      wt_instr cfg (RTL.transf_function (Deadcode.transf_instr cfg dm approx an) f) env
        (Iop (Ointconst CompCert4Lean.Lib.Integers.Int.zero) [] r s) := by
    intro r s hs hz
    obtain ⟨m, hm⟩ := is_int_zero_I hz
    exact wt_Iop _ [] r s (by intro h; cases h) rfl (hN pc r m hm) (hS s hs)
  cases hi with
  | wt_Iopmove r1 r s _ hs =>
      simp only [Deadcode.transf_instr]
      split
      · exact wt_Inop s (hS s hs)
      split
      · exact hzero r s hs ‹_›
      split
      · simp [operation_is_redundant] at *
      · exact hmono
  | wt_Iop op args res s hop hargs hres hs =>
      simp only [Deadcode.transf_instr]
      split
      · exact wt_Inop s (hS s hs)
      split
      · exact hzero res s hs ‹_›
      split
      · rename_i hred
        obtain ⟨t, ht⟩ := operation_is_redundant_type hred
        rw [ht] at hargs hres
        split
        · rename_i arg tl
          have h1 : env arg = t := (List.cons.inj hargs).1
          exact wt_Iopmove arg res s (hres.trans h1.symm) (hS s hs)
        · exact hmono
      · exact hmono
  | wt_Iload chunk addr args dst s _ _ hs =>
      simp only [Deadcode.transf_instr]
      split
      · exact wt_Inop s (hS s hs)
      split
      · exact hzero dst s hs ‹_›
      · exact hmono
  | wt_Istore chunk addr args src s _ _ hs =>
      simp only [Deadcode.transf_instr]
      split
      · exact hmono
      · exact wt_Inop s (hS s hs)
  | wt_Icall sg ros args res s _ _ _ hs =>
      simp only [Deadcode.transf_instr]
      split
      · exact hmono
      split
      · exact wt_Inop s (hS s hs)
      · exact hmono
  | wt_Ibuiltin ef args res s _ _ hs =>
      simp only [Deadcode.transf_instr]
      split
      all_goals first
        | (rename_i heq; cases heq; done)
        | exact hmono
        | (rename_i heq; cases heq
           split <;> first | exact hmono | exact wt_Inop _ (hS _ hs))
  | wt_Icond cond args s1 s2 _ hs1 _ =>
      simp only [Deadcode.transf_instr]
      split
      · exact wt_Inop s1 (hS s1 hs1)
      · exact hmono
  | _ => exact hmono

private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

theorem deadcode_transf_function_wt
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (dm : _) (rm : _) :
    PreservesWTPartial cfg (Deadcode.transf_function cfg dm rm) := by
  intro f f' env htf hwt
  unfold Deadcode.transf_function at htf
  dsimp only at htf
  split at htf
  · rename_i an han
    cases htf
    refine ⟨env, ?_⟩
    exact wt_transf_function _ hwt
      (deadcode_transf_instr_wt cfg f dm _ an env hwt
        (deadcode_analyze_NIok cfg f dm _ env hwt an han))
  · cases htf

/-- Deadcode preserves well-typedness of whole programs. -/
theorem deadcode_transf_program_wt
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p p' : program) (hp : wt_program cfg p)
    (ht : Deadcode.transf_program cfg p = .OK p') : wt_program cfg p' :=
  wt_program_transform_partial cfg _
    (deadcode_transf_function_wt cfg (prog_defmap p) (ValueAnalysis.romem_for cfg p)) p p' hp ht

end Deadcode

/-! ## Deadcode preserves runtime-call agreement -/

section Agree

open CompCert4Lean.Backend.RuntimeCalls
open CompCert4Lean.Common.Errors

theorem transf_globdefs_mem_var {A B V W : Type} (tfun : ident → A → res B)
    (tvar : ident → V → res W) :
    ∀ (defs : List (ident × globdef A V)) (defs' : List (ident × globdef B W)),
      transf_globdefs tfun tvar defs = OK defs' →
      ∀ i v', (i, Gvar v') ∈ defs' →
        ∃ v, (i, Gvar v) ∈ defs ∧ transf_globvar tvar i v = OK v'
  | [], defs', h, i, v', hm => by
      simp [transf_globdefs] at h
      subst h
      cases hm
  | (j, .Gfun f) :: rest, defs', h, i, v', hm => by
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
              · obtain ⟨v, hin, hv⟩ := transf_globdefs_mem_var tfun tvar rest tail hr i v' hm
                exact ⟨v, List.mem_cons_of_mem _ hin, hv⟩
  | (j, .Gvar v) :: rest, defs', h, i, v', hm => by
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
                exact ⟨v, List.mem_cons_self .., hv⟩
              · obtain ⟨v0, hin, hv0⟩ := transf_globdefs_mem_var tfun tvar rest tail hr i v' hm
                exact ⟨v0, List.mem_cons_of_mem _ hin, hv0⟩

/-- A partial function transformation that keeps `FunAgrees` for every
helper predicate preserves `RuntimeCallsAgree`. -/
theorem transform_partial_agree (tf : function → res function)
    (htf : ∀ H f f', tf f = OK f' → FunAgrees H f → FunAgrees H f') (p p' : program)
    (ht : transform_partial_program (transf_partial_fundef tf) p = OK p')
    (h : RuntimeCallsAgree p) : RuntimeCallsAgree p' := by
  unfold transform_partial_program transform_partial_program2 at ht
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at ht
  | OK defs =>
      simp [hd] at ht
      have hdefs : p'.prog_defs = defs := by injection ht with ht'; subst ht'; rfl
      have hH : ∀ id sg, IsHelper p' id sg → IsHelper p id sg := by
        rintro id sg ⟨name, hm⟩
        rw [hdefs] at hm
        obtain ⟨fd, hin, hfd⟩ := transf_globdefs_mem _ _ _ _ hd id _ hm
        cases fd with
        | External ef =>
            simp [transf_partial_fundef] at hfd
            cases hfd
            exact ⟨name, hin⟩
        | Internal f =>
            simp only [transf_partial_fundef] at hfd
            cases hf : tf f with
            | Error _ => simp [hf] at hfd
            | OK _ => simp [hf] at hfd
      refine ⟨?_, ?_⟩
      · intro i f' hin
        rw [hdefs] at hin
        obtain ⟨fd, hin', hfd⟩ := transf_globdefs_mem _ _ _ _ hd i _ hin
        cases fd with
        | External ef => simp [transf_partial_fundef] at hfd
        | Internal f =>
            simp only [transf_partial_fundef] at hfd
            cases hf : tf f with
            | Error _ => simp [hf] at hfd
            | OK g =>
                simp [hf] at hfd
                subst hfd
                have ha := h.funs i f hin'
                refine htf _ f g hf ?_
                intro pc ins hins
                have hi := ha pc ins hins
                exact ⟨fun sg id args res s sg' heq hh => hi.call sg id args res s sg' heq (hH _ _ hh),
                  fun sg id args sg' heq hh => hi.tailcall sg id args sg' heq (hH _ _ hh),
                  fun id hid sg hh => hi.noaddr id hid sg (hH _ _ hh)⟩
      · intro i v' hin id ofs hinit sg hh
        rw [hdefs] at hin
        obtain ⟨v, hin', hv⟩ := transf_globdefs_mem_var _ _ _ _ hd i v' hin
        simp [transf_globvar] at hv
        subst hv
        exact h.vars i v hin' id ofs hinit sg (hH _ _ hh)

theorem deadcode_fun_agree
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (dm : _) (rm : _) (H : ident → signature → Prop) (f f' : function)
    (htf : Deadcode.transf_function cfg dm rm f = OK f') (h : FunAgrees H f) :
    FunAgrees H f' := by
  unfold Deadcode.transf_function at htf
  dsimp only at htf
  split at htf
  · rename_i an _
    cases htf
    intro pc i'' hi''
    have hi' := (get_transf (Deadcode.transf_instr cfg dm _ an) f pc).symm.trans hi''
    cases hi : PTree.get pc f.fn_code with
    | none => simp [hi] at hi'
    | some i =>
        simp only [hi, Option.map_some, Option.some.injEq] at hi'
        subst hi'
        have ha := h pc i hi
        have hnop : ∀ s, InstrAgrees H (Inop s) := fun s =>
          ⟨fun _ _ _ _ _ _ heq => (by cases heq), fun _ _ _ _ heq => (by cases heq),
            fun _ hid => (by cases hid)⟩
        have hzero : ∀ r s, InstrAgrees H
            (Iop (Ointconst CompCert4Lean.Lib.Integers.Int.zero) [] r s) := fun r s =>
          ⟨fun _ _ _ _ _ _ heq => (by cases heq), fun _ _ _ _ heq => (by cases heq),
            fun _ hid => (by cases hid)⟩
        have hmove : ∀ a r s, InstrAgrees H (Iop Omove [a] r s) := fun a r s =>
          ⟨fun _ _ _ _ _ _ heq => (by cases heq), fun _ _ _ _ heq => (by cases heq),
            fun _ hid => (by cases hid)⟩
        unfold Deadcode.transf_instr
        repeat' (first | (dsimp only) | split)
        all_goals first | exact hnop _ | exact hzero _ _ | exact hmove _ _ _ | exact ha
  · cases htf

/-- Deadcode preserves runtime-call agreement. -/
theorem deadcode_transf_program_agree
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p p' : program) (ht : Deadcode.transf_program cfg p = .OK p')
    (h : RuntimeCallsAgree p) : RuntimeCallsAgree p' :=
  transform_partial_agree _ (fun H f f' hf ha => deadcode_fun_agree cfg _ _ H f f' hf ha) p p'
    ht h

end Agree

end CompCert4Lean.Backend.RTLtyping
