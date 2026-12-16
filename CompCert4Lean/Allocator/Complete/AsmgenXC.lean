import CompCert4Lean.Allocator.Complete.AsmgenColours
import CompCert4Lean.Allocator.Complete.EntryBlockProof

/-!
# Variable classes of XTL instructions, relative to a variable table

`AsmgenColours.XC` reads an XTL function only through `variableInfo`. Here it is stated
relative to a variable table `V` (`CX`: every variable of the instruction is in `V`, and `XC`
holds of `V`), which survives extending `V` (`CX.mono`). The builders and the spill rounds
extend the table as they go.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.AsmgenXC

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady CompCert4Lean.Allocator.Complete.AsmgenColours
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix)

/-- An XTL function with variable table `V`. -/
def xv (V : Array Variable) : XFunction :=
  { signature := signature_main, stacksize := .Z0, variables := V, blocks := #[], entry := 0 }

theorem info_xv (V : Array Variable) (v : Nat) :
    variableInfo (xv V) v = V[v]?.getD { type := .Tint } := rfl

/-- `XC` relative to `V`, with every variable of the instruction in `V`. -/
def CX (cfg : CompCert4Lean.Config.CompilerConfig) (V : Array Variable) (x : XInstruction) : Prop :=
  (∀ v ∈ instrVars x, v < V.size) ∧ XC cfg (xv V) x

/-! ## Congruence -/

section
variable {X Y : XFunction} {v : Nat}

theorem vclass_congr (h : variableInfo X v = variableInfo Y v) : vclass X v = vclass Y v := by
  unfold vclass; rw [h]

theorem good_congr (h : variableInfo X v = variableInfo Y v) : NoFP0.Good X v → NoFP0.Good Y v := by
  unfold NoFP0.Good; rw [h]; exact id

theorem notInc_congr (h : variableInfo X v = variableInfo Y v) : NotInc X v → NotInc Y v := by
  unfold NotInc; rw [h]; exact id

theorem notSlot_congr (h : variableInfo X v = variableInfo Y v) : NotSlot X v → NotSlot Y v := by
  unfold NotSlot; rw [h]; exact id

theorem mv_congr {s d : Nat} (hs : variableInfo X s = variableInfo Y s)
    (hd : variableInfo X d = variableInfo Y d) : MV X s d → MV Y s d := fun ⟨a, b, c, e⟩ =>
  ⟨good_congr hs a, good_congr hd b, by rw [← vclass_congr hs, ← vclass_congr hd, c],
    notInc_congr hd e⟩

theorem map_vclass_congr {as : List Nat} (h : ∀ v ∈ as, variableInfo X v = variableInfo Y v) :
    as.map (vclass X) = as.map (vclass Y) :=
  List.map_congr_left fun v hv => vclass_congr (h v hv)

end

theorem xc_congr {cfg : CompCert4Lean.Config.CompilerConfig} {X Y : XFunction} (x : XInstruction)
    (h : ∀ v ∈ instrVars x, variableInfo X v = variableInfo Y v) : XC cfg X x → XC cfg Y x := by
  intro hx
  cases x with
  | move s d | reload s d | spill s d =>
      exact mv_congr (h s (by simp [instrVars])) (h d (by simp [instrVars])) hx
  | parmove ss ds t1 t2 =>
      obtain ⟨hp, g1, g2⟩ := hx
      refine ⟨fun p hp' => mv_congr (h _ ?_) (h _ ?_) (hp p hp'),
        good_congr (h _ (by simp [instrVars])) g1, good_congr (h _ (by simp [instrVars])) g2⟩
      · simp [instrVars, (List.of_mem_zip hp').1]
      · simp [instrVars, (List.of_mem_zip hp').2]
  | op op as d =>
      obtain ⟨hg, hs, hm, hcl, hcd, hcons, hres, hne, hns⟩ := hx
      have h' : ∀ v ∈ d :: as, variableInfo X v = variableInfo Y v := fun v hv => h v hv
      refine ⟨fun v hv => good_congr (h' v hv) (hg v hv), hs, hm, ?_, ?_, hcons, hres, hne,
        notSlot_congr (h' d List.mem_cons_self) hns⟩
      · rw [← hcl]; exact (map_vclass_congr fun v hv => h' v (List.mem_cons_of_mem _ hv)).symm
      · rw [← hcd]; exact (vclass_congr (h' d List.mem_cons_self)).symm
  | load ch a as d =>
      obtain ⟨hg, hcl, hld, hni⟩ := hx
      have h' : ∀ v ∈ d :: as, variableInfo X v = variableInfo Y v := fun v hv => h v hv
      refine ⟨fun v hv => good_congr (h' v hv) (hg v hv), ?_, ?_, notInc_congr (h' d List.mem_cons_self) hni⟩
      · rw [← hcl]; exact (map_vclass_congr fun v hv => h' v (List.mem_cons_of_mem _ hv)).symm
      · rw [hld, vclass_congr (h' d List.mem_cons_self)]
  | store ch a as d =>
      obtain ⟨hg, hcl, hld⟩ := hx
      have h' : ∀ v ∈ d :: as, variableInfo X v = variableInfo Y v := fun v hv => h v hv
      refine ⟨fun v hv => good_congr (h' v hv) (hg v hv), ?_, ?_⟩
      · rw [← hcl]; exact (map_vclass_congr fun v hv => h' v (List.mem_cons_of_mem _ hv)).symm
      · rw [hld, vclass_congr (h' d List.mem_cons_self)]
  | call sg t as rs =>
      intro v hv
      subst hv
      have e := h v (by simp [instrVars, targetUses])
      obtain ⟨a, b⟩ := hx v rfl
      exact ⟨good_congr e a, (vclass_congr e).symm.trans b⟩
  | tailcall sg t as =>
      refine ⟨fun v hv => ?_, hx.2⟩
      subst hv
      have e := h v (by simp [instrVars, targetUses])
      obtain ⟨a, b⟩ := hx.1 v rfl
      exact ⟨good_congr e a, (vclass_congr e).symm.trans b⟩
  | builtin ef as r =>
      refine ⟨fun v hv => ?_, fun v hv => ⟨good_congr (h v (by simp [instrVars, hv])) (hx.2 v hv).1,
        notInc_congr (h v (by simp [instrVars, hv])) (hx.2 v hv).2⟩⟩
      have e := h v (by simp [instrVars, hv])
      exact ⟨good_congr e (hx.1 v hv).1, notSlot_congr e (hx.1 v hv).2⟩
  | cond c as _ _ =>
      refine ⟨fun v hv => good_congr (h v hv) (hx.1 v hv), ?_⟩
      rw [← hx.2]; exact (map_vclass_congr h).symm
  | jumptable a _ =>
      have e := h a (by simp [instrVars])
      exact ⟨good_congr e hx.1, (vclass_congr e).symm.trans hx.2⟩
  | branch _ | ret _ => trivial

theorem CX.mono {cfg : CompCert4Lean.Config.CompilerConfig} {V V' : Array Variable}
    {x : XInstruction} (h : CX cfg V x) (hV : Prefix V V') : CX cfg V' x := by
  refine ⟨fun v hv => Nat.lt_of_lt_of_le (h.1 v hv) hV.1, xc_congr x (fun v hv => ?_) h.2⟩
  simp only [info_xv, hV.2 v (h.1 v hv)]

/-! ## Atoms -/

section
variable {V : Array Variable} {v : Nat}

/-- `v` is an unfixed variable of type `t`. -/
def Un (V : Array Variable) (v : Nat) (t : typ) : Prop := V[v]? = some { type := t }

/-- `v` is a variable fixed to `l`. -/
def Fx (V : Array Variable) (v : Nat) (l : loc) : Prop := XTLFixed.fixedAt V v = some l

theorem Un.mono {V V' : Array Variable} {t : typ} (h : Un V v t) (hV : Prefix V V') : Un V' v t := by
  unfold Un at *; rw [hV.2 v (Array.getElem?_eq_some_iff.mp h).1]; exact h

theorem Fx.mono {V V' : Array Variable} {l : loc} (h : Fx V v l) (hV : Prefix V V') : Fx V' v l :=
  hV.fixedAt h

theorem Un.lt {t : typ} (h : Un V v t) : v < V.size := (Array.getElem?_eq_some_iff.mp h).1

theorem Fx.lt {l : loc} (h : Fx V v l) : v < V.size := XTLFixed.fixedAt_lt h

theorem Un.info {t : typ} (h : Un V v t) : variableInfo (xv V) v = { type := t } := by
  rw [info_xv, h]; rfl

theorem Fx.info {l : loc} (h : Fx V v l) : (variableInfo (xv V) v).fixed = some l :=
  XTLFixed.variableInfo_of_fixedAt (f := xv V) h

theorem Un.vclass {t : typ} (h : Un V v t) : AsmgenColours.vclass (xv V) v = registerClass t := by
  unfold AsmgenColours.vclass; rw [h.info]

theorem Fx.vclass {l : loc} (h : Fx V v l) : AsmgenColours.vclass (xv V) v = locationClass l := by
  unfold AsmgenColours.vclass; rw [h.info]

theorem Un.good {t : typ} (h : Un V v t) : NoFP0.Good (xv V) v := by
  unfold NoFP0.Good; rw [h.info]; exact fun h => nomatch h

theorem Fx.good {l : loc} (h : Fx V v l) (hl : l ≠ .R FP0) : NoFP0.Good (xv V) v := by
  unfold NoFP0.Good; rw [h.info]; exact fun e => hl (Option.some.inj e)

theorem Un.notInc {t : typ} (h : Un V v t) : NotInc (xv V) v := by
  intro o ty; rw [h.info]; exact fun h => nomatch h

theorem Un.notSlot {t : typ} (h : Un V v t) : NotSlot (xv V) v := by
  intro sl o ty; rw [h.info]; exact fun h => nomatch h

theorem Fx.notInc {l : loc} (h : Fx V v l) (hl : ∀ o ty, l ≠ .S .Incoming o ty) : NotInc (xv V) v := by
  intro o ty; rw [h.info]; exact fun e => hl o ty (Option.some.inj e)

theorem Fx.notSlot {m : mreg} (h : Fx V v (.R m)) : NotSlot (xv V) v := by
  intro sl o ty; rw [h.info]; exact fun h => nomatch h

end

end CompCert4Lean.Allocator.Complete.AsmgenXC

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.AsmgenXC

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op

/-! ## Operation and chunk tables -/

theorem op_pin {op : operation} {i : Nat} {m : mreg}
    (h : (operationConstraints op).1[i]? = some (some m)) :
    m ≠ .FP0 ∧ ∃ ty, (type_of_operation op).1[i]? = some ty ∧ machineClass m = registerClass ty := by
  cases op <;> simp only [operationConstraints] at h <;>
    (rcases i with _ | _ | _ | i <;> simp at h) <;> (subst h) <;>
    simp [type_of_operation, machineClass, registerClass]

theorem op_resPin {op : operation} {m : mreg} (h : (operationConstraints op).2 = some m) :
    m ≠ .FP0 ∧ machineClass m = registerClass (type_of_operation op).2 := by
  cases op <;> simp only [operationConstraints] at h <;> (try cases h) <;>
    simp [type_of_operation, machineClass, registerClass]

theorem two_noRes {op : operation} (h : twoAddress op = true) : (operationConstraints op).2 = none := by
  cases op <;> simp_all [twoAddress, operationConstraints]

theorem two_args {op : operation} (h : twoAddress op = true) (hs : opSupported op = true) :
    (type_of_operation op).1 ≠ [] := by
  cases op <;> simp_all [twoAddress, opSupported, type_of_operation]

theorem load_class {ch : memory_chunk} (h : loadSupported ch = true) :
    loadClass (CompCert4Lean.Backend.Stacking.simplify_load ch) = some (registerClass (type_of_chunk ch)) := by
  cases ch <;> simp_all [loadSupported, loadClass, CompCert4Lean.Backend.Stacking.simplify_load,
    type_of_chunk, registerClass]

theorem store_class {ch : memory_chunk} (h : storeSupported ch = true) :
    storeClass (CompCert4Lean.Backend.Stacking.simplify_store ch) = some (registerClass (type_of_chunk ch)) := by
  cases ch <;> simp_all [storeSupported, storeClass, CompCert4Lean.Backend.Stacking.simplify_store,
    type_of_chunk, registerClass]

/-! ## Calling conventions (System V) -/

open CompCert4Lean.X86.Conventions1 in
theorem elf64_class : ∀ (tys : List typ) (ir fr ofs : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z) (i : Nat) (p : rpair loc),
    (loc_arguments_elf64 tys ir fr ofs)[i]? = some p →
      ∃ l ty, p = .One l ∧ tys[i]? = some ty ∧ locationClass l = registerClass ty ∧
        l ≠ .R .FP0 ∧ ∀ o t, l ≠ .S .Incoming o t
  | [], _, _, _, i, p, h => by simp [loc_arguments_elf64] at h
  | ty :: tys, ir, fr, ofs, i, p, h => by
      simp only [loc_arguments_elf64] at h
      have nth : ∀ {l : List mreg} {n : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z} {r : mreg}, CompCert4Lean.Lib.Coqlib.list_nth_z l n = some r →
          r ∈ l := fun {l n r} h => CompCert4Lean.Lib.Coqlib.list_nth_z_in _ l n r h
      split at h <;> split at h <;> rename_i hn <;>
        (rcases i with _ | i
         · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
           subst h
           refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩
           all_goals first
             | (intro o t h; cases h; done)
             | (intro h; cases h; done)
             | (have := nth hn
                simp [int_param_regs_elf64, float_param_regs_elf64] at this
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rfl) <;> decide)
             | (simp_all [locationClass, registerClass]; done)
             | (rfl)
             | (intro h; injection h with h; subst h
                have := nth hn
                simp [int_param_regs_elf64, float_param_regs_elf64] at this)
         · simp only [List.getElem?_cons_succ] at h
           obtain ⟨l, t, h1, h2, h3⟩ := elf64_class tys _ _ _ i p h
           exact ⟨l, t, h1, by simpa using h2, h3⟩)


open CompCert4Lean.X86.Conventions1 in
theorem args_class (cfg : CompCert4Lean.Config.CompilerConfig) (hw : X86_64.Archi.win64 cfg = false)
    (sg : signature) {i : Nat} {p : rpair loc} (h : (loc_arguments cfg sg)[i]? = some p) :
    ∃ l ty, p = .One l ∧ (proj_sig_args sg)[i]? = some ty ∧ locationClass l = registerClass ty ∧
      l ≠ .R .FP0 ∧ ∀ o t, l ≠ .S .Incoming o t := by
  unfold loc_arguments at h
  simp only [show X86_64.Archi.ptr64 = true from rfl, hw, ite_true, Bool.false_eq_true, ite_false] at h
  exact elf64_class _ _ _ _ i p h

theorem params_class (cfg : CompCert4Lean.Config.CompilerConfig) (hw : X86_64.Archi.win64 cfg = false)
    (sg : signature) {i : Nat} {p : rpair loc} (h : (Conventions.loc_parameters cfg sg)[i]? = some p) :
    ∃ l ty, p = .One l ∧ (proj_sig_args sg)[i]? = some ty ∧ locationClass l = registerClass ty ∧
      l ≠ .R .FP0 := by
  unfold Conventions.loc_parameters at h
  rw [List.getElem?_map] at h
  cases hq : (X86.Conventions1.loc_arguments cfg sg)[i]? with
  | none => rw [hq] at h; cases h
  | some q =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨l, ty, rfl, h1, h2, h3, -⟩ := args_class cfg hw sg hq
      refine ⟨_, ty, rfl, h1, ?_, ?_⟩
      · unfold Conventions.parameter_of_argument; split <;> simp_all [locationClass]
      · unfold Conventions.parameter_of_argument; split
        · exact fun h => nomatch h
        · exact h3

theorem result_class (sg : signature) :
    ∃ r, X86.Conventions1.loc_result sg = .One r ∧ r ≠ .FP0 ∧
      machineClass r = registerClass (proj_sig_res sg) := by
  simp only [X86.Conventions1.loc_result, X86.Conventions1.loc_result_64,
    show X86_64.Archi.ptr64 = true from rfl, ite_true]
  split <;> rename_i h <;> simp [h, machineClass, registerClass]

theorem foldl_regs (l : List (rpair loc)) (h : ∀ x ∈ regs_of_rpairs l, ∃ r, x = .R r) :
    ∀ n, CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.fold_left Conventions.max_outgoing_2 l n = n := by
  induction l with
  | nil => intro n; rfl
  | cons p l ih =>
      intro n
      have hl : ∀ x ∈ regs_of_rpairs l, ∃ r, x = .R r := fun x hx =>
        h x (by simp [regs_of_rpairs]; exact Or.inr hx)
      show CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.fold_left _ l (Conventions.max_outgoing_2 n p) = n
      rw [ih hl]
      cases p with
      | One a =>
          obtain ⟨r, rfl⟩ := h a (by simp [regs_of_rpairs, regs_of_rpair])
          rfl
      | Twolong a b =>
          obtain ⟨r, rfl⟩ := h a (by simp [regs_of_rpairs, regs_of_rpair])
          obtain ⟨r', rfl⟩ := h b (by simp [regs_of_rpairs, regs_of_rpair])
          rfl

theorem tailcall_size {cfg : CompCert4Lean.Config.CompilerConfig} {sg : signature}
    (h : Conventions.tailcall_possible cfg sg) : Conventions.size_arguments cfg sg = .Z0 := by
  unfold Conventions.size_arguments
  refine foldl_regs _ (fun x hx => ?_) _
  have := h x hx
  cases x with
  | R r => exact ⟨r, rfl⟩
  | S _ _ _ => exact this.elim


/-! ## Moves -/

section
variable {cfg : CompCert4Lean.Config.CompilerConfig}
open EntryBlockProof

/-- A move from `s` to `d`, both variables of `V`. -/
def MVin (V : Array Variable) (s d : Nat) : Prop := s < V.size ∧ d < V.size ∧ AsmgenColours.MV (xv V) s d

theorem MVin.mono {V V' : Array Variable} {s d : Nat} (h : MVin V s d) (hV : Prefix V V') :
    MVin V' s d := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.lt_of_lt_of_le h1 hV.1, Nat.lt_of_lt_of_le h2 hV.1, mv_congr ?_ ?_ h3⟩
  · simp only [info_xv, hV.2 s h1]
  · simp only [info_xv, hV.2 d h2]

theorem cx_move {V : Array Variable} {s d : Nat} (h : MVin V s d) : CX cfg V (.move s d) :=
  ⟨by simp [instrVars, h.1, h.2.1], h.2.2⟩

theorem moveList_cx {V : Array Variable} {a b : List Nat} {code : List XInstruction}
    (h : moveList a b = .ok code) (hm : ∀ p ∈ a.zip b, p.1 ≠ p.2 → MVin V p.1 p.2) :
    ∀ x ∈ code, CX cfg V x := by
  unfold moveList at h
  by_cases hl : (a.length == b.length) = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind,
      Except.bind, Except.ok.injEq] at h
    subst h
    intro x hx
    obtain ⟨⟨s, d⟩, hp, hx⟩ := List.mem_filterMap.mp hx
    by_cases e : s = d
    · simp [e] at hx
    · simp only [beq_iff_eq, e, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      exact cx_move (hm _ hp e)
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem run_fresh_eq (t : typ) {s s' : BuildState} {v : Nat} (h : (fresh t).run s = .ok (v, s')) :
    v = s.variables.size ∧ s'.variables = s.variables.push { type := t } := by
  simp [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure, StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem fresh_un (t : typ) {s s' : BuildState} {v : Nat} (h : (fresh t).run s = .ok (v, s')) :
    Un s'.variables v t ∧ Prefix s.variables s'.variables := by
  obtain ⟨rfl, e⟩ := run_fresh_eq t h
  rw [e]
  exact ⟨by simp [Un], Prefix.push _ _⟩

theorem parallel_cx {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s'))
    (hm : ∀ p ∈ a.zip b, MVin s.variables p.1 p.2) :
    Prefix s.variables s'.variables ∧ ∀ x ∈ code, CX cfg s'.variables x := by
  unfold parallel at h
  dsimp only at h
  split at h
  · rename_i hc
    have hlen : a.length = b.length := by simpa using hc
    split at h
    · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨Prefix.refl _, fun _ h => nomatch h⟩
    · obtain ⟨hm', rfl⟩ := run_lift h
      exact ⟨Prefix.refl _, moveList_cx hm' fun p hp _ => hm p hp⟩
    · obtain ⟨it, s2, h2, h⟩ := run_bind h
      obtain ⟨ft, s3, h3, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨u2, p2⟩ := fresh_un _ h2
      obtain ⟨u3, p3⟩ := fresh_un _ h3
      have p := p2.trans p3
      refine ⟨p, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      have hm' : ∀ q ∈ a.zip b, MVin s'.variables q.1 q.2 := fun q hq => (hm q hq).mono p
      have u2' := u2.mono p3
      refine ⟨fun v hv => ?_, fun q hq => (hm' q hq).2.2, u2'.good, u3.good⟩
      simp only [instrVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (hv | hv) | rfl | rfl
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have := hm' (a[i], b[i]'(hlen ▸ hi)) (List.mem_iff_getElem.mpr ⟨i, by simp [hi, ← hlen], by simp⟩)
        exact this.1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have := hm' (a[i]'(hlen ▸ hi), b[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hi, hlen], by simp⟩)
        exact this.2.1
      · exact u2'.lt
      · exact u3.lt
  · obtain ⟨u, s1, h1, _⟩ := run_bind h
    exact (run_throw h1).elim

end

end CompCert4Lean.Allocator.Complete.AsmgenXC
