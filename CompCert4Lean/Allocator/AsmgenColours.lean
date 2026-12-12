import CompCert4Lean.Allocator.AsmgenEmission
import CompCert4Lean.Allocator.AsmgenSupport

/-!
# From variable classes to emission facts (step 2 of `allocate_asmgenReady`)

`xl_of_xc` derives `AsmgenEmission.XL`, the emitter's per-instruction premise stated on
colours, from two facts:

* `XC`, a per-instruction fact on the XTL function: the classes of the instruction's variables
  (`vclass`: a fixed variable's location class, otherwise the register class of its type) are
  the classes Asmgen expects; pinned operands are machine registers' variables; moves join
  variables of one class and never write an incoming slot;
* `CF`, a fact on the colouring: a variable not fixed to `FP0` gets a good location of its
  class, fixed variables keep their location, and a variable gets a non-`Local` slot only if it
  is fixed to it.
-/

namespace CompCert4Lean.Allocator.AsmgenColours

open CompCert4Lean.Allocator CompCert4Lean.Allocator.AsmgenReady
open CompCert4Lean.Allocator.AsmgenEmission
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps

/-- The class of a variable: its fixed location's, or its type's. -/
def vclass (X : XFunction) (v : Nat) : Nat :=
  match (variableInfo X v).fixed with
  | some l => locationClass l
  | none => registerClass (variableInfo X v).type

/-- Colouring facts. -/
structure CF (cfg : CompCert4Lean.Config.CompilerConfig) (sig : signature) (X : XFunction)
    (col : Coloring) : Prop where
  loc : ∀ v l, NoFP0.Good X v → col.locations[v]? = some l →
    GoodLoc cfg sig l ∧ (locationClass l = vclass X v ∨ Any64 l)
  fixed : ∀ v l, (variableInfo X v).fixed = some l → col.locations[v]? = some l
  stack : ∀ v sl o ty, col.locations[v]? = some (.S sl o ty) →
    sl = .Local ∨ (variableInfo X v).fixed = some (.S sl o ty)

/-- `d` is not fixed to an incoming slot. -/
def NotInc (X : XFunction) (d : Nat) : Prop :=
  ∀ o ty, (variableInfo X d).fixed ≠ some (.S .Incoming o ty)

/-- `d` is not fixed to any slot. -/
def NotSlot (X : XFunction) (d : Nat) : Prop :=
  ∀ sl o ty, (variableInfo X d).fixed ≠ some (.S sl o ty)

/-- A move from `s` to `d`. -/
def MV (X : XFunction) (s d : Nat) : Prop :=
  NoFP0.Good X s ∧ NoFP0.Good X d ∧ vclass X s = vclass X d ∧ NotInc X d

/-- What the classes of an XTL instruction's variables satisfy. -/
def XC (cfg : CompCert4Lean.Config.CompilerConfig) (X : XFunction) : XInstruction → Prop
  | .move s d | .reload s d | .spill s d => MV X s d
  | .parmove ss ds t1 t2 => (∀ p ∈ ss.zip ds, MV X p.1 p.2) ∧ NoFP0.Good X t1 ∧ NoFP0.Good X t2
  | .op op as d => (∀ v ∈ d :: as, NoFP0.Good X v) ∧ opSupported op = true ∧ op ≠ .Omove ∧
      as.map (vclass X) = (type_of_operation op).1.map registerClass ∧
      vclass X d = registerClass (type_of_operation op).2 ∧
      BuiltinFacts.ConsX as (operationConstraints op).1 ∧
      (∀ m, (operationConstraints op).2 = some m → d = machineIndex m) ∧
      (twoAddress op = true → as ≠ []) ∧ NotSlot X d
  | .load ch a as d => (∀ v ∈ d :: as, NoFP0.Good X v) ∧
      as.map (vclass X) = (type_of_addressing a).map registerClass ∧
      loadClass (CompCert4Lean.Backend.Stacking.simplify_load ch) = some (vclass X d) ∧ NotInc X d
  | .store ch a as s => (∀ v ∈ s :: as, NoFP0.Good X v) ∧
      as.map (vclass X) = (type_of_addressing a).map registerClass ∧
      storeClass (CompCert4Lean.Backend.Stacking.simplify_store ch) = some (vclass X s)
  | .call _ t _ _ => ∀ v, t = .inl v → NoFP0.Good X v ∧ vclass X v = 0
  | .tailcall sg t _ => (∀ v, t = .inl v → NoFP0.Good X v ∧ vclass X v = 0) ∧
      ∀ f, CompCert4Lean.Backend.Lineartyping.wt_instr cfg f (.Ltailcall sg (.inr .xH)) = true
  | .builtin _ as r => (∀ v ∈ params_of_builtin_args as, NoFP0.Good X v ∧ NotSlot X v) ∧
      ∀ v ∈ params_of_builtin_res r, NoFP0.Good X v ∧ NotInc X v
  | .cond c as _ _ => (∀ v ∈ as, NoFP0.Good X v) ∧
      as.map (vclass X) = (type_of_condition c).map registerClass
  | .jumptable a _ => NoFP0.Good X a ∧ vclass X a = 0
  | .branch _ | .ret _ => True

/-! ## Lists -/


theorem mapM_forall2 {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → BuiltinFacts.Forall2 (fun a b => f a = .ok b) l l'
  | [], l', h => by
      simp [List.mapM_nil, pure, Except.pure] at h; subst h; exact .nil
  | a :: l, l', h => by
      simp only [List.mapM_cons, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i b hb
        split at h
        · cases h
        · rename_i l'' hl
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact .cons hb (mapM_forall2 hl)

theorem forall2_zip {α β : Type} {R : α → β → Prop} :
    ∀ {ss : List α} {ls : List β} {ds : List α} {ld : List β}, BuiltinFacts.Forall2 R ss ls → BuiltinFacts.Forall2 R ds ld →
      ∀ p ∈ ls.zip ld, ∃ q ∈ ss.zip ds, R q.1 p.1 ∧ R q.2 p.2
  | _, _, _, _, .nil, _, p, hp => by simp at hp
  | _, _, _, _, .cons _ _, .nil, p, hp => by simp at hp
  | s :: ss, l :: ls, d :: ds, e :: ld, .cons h1 t1, .cons h2 t2, p, hp => by
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨(s, d), List.mem_cons_self, h1, h2⟩
      · obtain ⟨q, hq, hr⟩ := forall2_zip t1 t2 p hp
        exact ⟨q, List.mem_cons_of_mem _ hq, hr⟩

theorem forall2_length {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, BuiltinFacts.Forall2 R l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [forall2_length t]

theorem zip_classOK : ∀ (tys : List typ) (ras : List mreg), (∀ r ∈ ras, r ≠ .FP0) →
    ras.map machineClass = tys.map registerClass →
    ((tys.zip ras).all fun (ty, r) => classOK ty r) = true
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | ty :: tys, r :: ras, hr, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, zip_classOK tys ras (fun r h' => hr r (List.mem_cons_of_mem _ h')) h.2⟩
      simp [classOK, regClass_of (hr r List.mem_cons_self), h.1]

theorem fixedOK_of : ∀ (cs : List (Option mreg)) (ras : List mreg),
    (∀ (i : Nat) m r, cs[i]? = some (some m) → ras[i]? = some r → r = m) → fixedOK cs ras = true
  | [], _, _ => rfl
  | _ :: _, [], _ => by cases ‹Option mreg› <;> rfl
  | c :: cs, r :: ras, h => by
      simp only [fixedOK, Bool.and_eq_true]
      refine ⟨?_, fixedOK_of cs ras fun i m r' hc hr => h (i + 1) m r' hc hr⟩
      cases c with
      | none => rfl
      | some m => exact (AsmgenReady.regEqual_iff).2 (h 0 m r rfl rfl)

/-! ## Operation tables -/

theorem opReady_of {op : operation} {args : List mreg} {dst : mreg} (hm : op ≠ .Omove)
    (hs : opSupported op = true) (hg : genericOpReady op args dst = true) :
    opReady op args dst = true := by
  cases op <;> simp_all [opReady, opSupported]

theorem two_class {op : operation} (ht : twoAddress op = true) (hs : opSupported op = true)
    {ty0 : typ} {tys : List typ} (h : (type_of_operation op).1 = ty0 :: tys) :
    registerClass ty0 = registerClass (type_of_operation op).2 := by
  cases op <;> simp_all [twoAddress, opSupported, type_of_operation] <;>
    (obtain ⟨rfl, -⟩ := h; rfl)

theorem two_pin0 {op : operation} (ht : twoAddress op = true) (m : mreg) :
    (operationConstraints op).1[0]? ≠ some (some m) := by
  cases op <;> simp_all [twoAddress, operationConstraints]

theorem map_length_eq {α β γ : Type} {f : α → γ} {g : β → γ} {a : List α} {b : List β}
    (h : a.map f = b.map g) : a.length = b.length := by
  have := congrArg List.length h; simpa using this

theorem addressing_class (a : addressing) : ∀ t ∈ type_of_addressing a, registerClass t = 0 := by
  cases a <;> simp [type_of_addressing, type_of_addressing_gen, Tptr,
    CompCert4Lean.X86_64.Archi.ptr64, registerClass]

theorem isInt_of {r : mreg} (h : r ≠ .FP0) (hc : machineClass r = 0) : isInt r = true := by
  simp [isInt, regClass_of h, hc]

theorem addrReady_of {a : addressing} {ras : List mreg} (hne : ∀ r ∈ ras, r ≠ .FP0)
    (h : ras.map machineClass = (type_of_addressing a).map registerClass) :
    addrReady a ras = true := by
  simp only [addrReady, Bool.and_eq_true, beq_iff_eq]
  refine ⟨map_length_eq h, List.all_eq_true.mpr fun r hr => isInt_of (hne r hr) ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have h1 := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h1
  have hi' : i < (type_of_addressing a).length := by rw [← map_length_eq h]; exact hi
  rw [List.getElem?_eq_getElem hi'] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [h1]; exact addressing_class a _ (List.getElem_mem hi')

theorem wt_builtin_res_true (ty : typ) :
    ∀ r : builtin_res mreg, CompCert4Lean.Backend.Lineartyping.wt_builtin_res ty r = true
  | .BR r => by simp [CompCert4Lean.Backend.Lineartyping.wt_builtin_res, BuiltinFacts.subtype_mreg]
  | .BR_none => rfl
  | .BR_splitlong hi lo => by
      simp [CompCert4Lean.Backend.Lineartyping.wt_builtin_res, wt_builtin_res_true _ hi,
        wt_builtin_res_true _ lo]

section
variable {cfg : CompCert4Lean.Config.CompilerConfig} {sig : signature} {X : XFunction}
  {col : Coloring} (hcf : CF cfg sig X col)
  (hmach : ∀ m, (variableInfo X (machineIndex m)).fixed = some (.R m))
include hcf

theorem reg_of {v : Nat} {r : mreg} (hv : NoFP0.Good X v) (h : allocatedRegister col v = .ok r) :
    r ≠ .FP0 ∧ machineClass r = vclass X v := by
  obtain ⟨h1, h2⟩ := hcf.loc v _ hv (EmissionLocations.allocatedRegister_some h)
  exact ⟨h1, h2.resolve_right not_any64_R⟩

theorem loc_of {v : Nat} {l : loc} (hv : NoFP0.Good X v) (h : allocatedLocation col v = .ok l) :
    GoodLoc cfg sig l ∧ (locationClass l = vclass X v ∨ Any64 l) :=
  hcf.loc v _ hv (EmissionLocations.allocatedLocation_some h)

theorem notInc_of {d : Nat} {l : loc} (hd : NotInc X d) (h : allocatedLocation col d = .ok l) :
    ∀ o ty, l ≠ .S .Incoming o ty := by
  rintro o ty rfl
  rcases hcf.stack d _ o ty (EmissionLocations.allocatedLocation_some h) with e | e
  · cases e
  · exact hd o ty e

theorem regs_of : ∀ {as : List Nat} {ras : List mreg}, (∀ v ∈ as, NoFP0.Good X v) →
    BuiltinFacts.Forall2 (fun a b => allocatedRegister col a = .ok b) as ras →
    (∀ r ∈ ras, r ≠ .FP0) ∧ ras.map machineClass = as.map (vclass X)
  | _, _, _, .nil => ⟨(fun _ h => nomatch h), rfl⟩
  | v :: as, r :: ras, hg, .cons hxy t => by
      have := reg_of hcf (hg _ List.mem_cons_self) hxy
      obtain ⟨ih1, ih2⟩ := regs_of (fun v h => hg v (List.mem_cons_of_mem _ h)) t
      refine ⟨fun r' hr => ?_, by simp [ih2, this.2]⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact this.1
      · exact ih1 r' hr

include hmach in
theorem pinned_of {as : List Nat} {ras : List mreg} {cs : List (Option mreg)}
    (hc : BuiltinFacts.ConsX as cs)
    (h : BuiltinFacts.Forall2 (fun a b => allocatedRegister col a = .ok b) as ras) :
    ∀ (i : Nat) m r, cs[i]? = some (some m) → ras[i]? = some r → r = m := by
  intro i m r hci hri
  have hl := forall2_length h
  have hi : i < as.length := by
    have := (List.getElem?_eq_some_iff.mp hri).1; omega
  obtain ⟨v, hv⟩ : ∃ v, as[i]? = some v := ⟨as[i], List.getElem?_eq_getElem hi⟩
  have hvm := hc i v m hv hci
  subst hvm
  have hloc := hcf.fixed _ _ (hmach m)
  obtain ⟨x, hx, hxr⟩ := BuiltinFacts.Forall2.get h i r hri
  rw [hv] at hx
  cases hx
  have := EmissionLocations.allocatedRegister_some hxr
  rw [hloc] at this
  cases this
  rfl

include hmach in
theorem resFixed_of {op : operation} {d : Nat} {rd : mreg}
    (hd : ∀ m, (operationConstraints op).2 = some m → d = machineIndex m)
    (h : allocatedRegister col d = .ok rd) : resultFixedOK (operationConstraints op).2 rd = true := by
  cases hc : (operationConstraints op).2 with
  | none => rfl
  | some m =>
      have := hd m hc
      subst this
      have h1 := EmissionLocations.allocatedRegister_some h
      rw [hcf.fixed _ _ (hmach m)] at h1
      cases h1
      exact (AsmgenReady.regEqual_iff).2 rfl

include hmach in
theorem opX_of {op : operation} {as : List Nat} {d : Nat} {ras : List mreg} {rd : mreg}
    (hx : XC cfg X (.op op as d)) (hras : as.mapM (allocatedRegister col) = .ok ras)
    (hrd : allocatedRegister col d = .ok rd) : OpX op ras rd := by
  obtain ⟨hg, hs, hm, hcl, hcd, hcons, hres, hne, -⟩ := hx
  have h2 := mapM_forall2 hras
  obtain ⟨hne0, hmc⟩ := regs_of hcf (fun v hv => hg v (List.mem_cons_of_mem _ hv)) h2
  rw [hcl] at hmc
  obtain ⟨hdn, hdc⟩ := reg_of hcf (hg d List.mem_cons_self) hrd
  rw [hcd] at hdc
  have hpin := pinned_of hcf hmach hcons h2
  have hrf := resFixed_of hcf hmach hres hrd
  have hclassd : classOK (type_of_operation op).2 rd = true := by
    simp [classOK, regClass_of hdn, hdc]
  unfold OpX
  split
  · rename_i htwo
    obtain ⟨s0, rest, rfl⟩ : ∃ s0 rest, ras = s0 :: rest := by
      cases ras with
      | nil =>
          have := forall2_length h2
          cases as with
          | nil => exact absurd rfl (hne htwo)
          | cons _ _ => simp at this
      | cons s0 rest => exact ⟨s0, rest, rfl⟩
    obtain ⟨ty0, tys, htys⟩ : ∃ ty0 tys, (type_of_operation op).1 = ty0 :: tys := by
      cases h' : (type_of_operation op).1 with
      | nil => rw [h'] at hmc; simp at hmc
      | cons ty0 tys => exact ⟨ty0, tys, rfl⟩
    rw [htys] at hmc
    simp only [List.map_cons, List.cons.injEq] at hmc
    have hs0 := hne0 s0 List.mem_cons_self
    have hcls : machineClass s0 = machineClass rd := by
      rw [hmc.1, hdc, two_class htwo hs htys]
    refine ⟨s0, rest, rfl, hs0, hdn, hcls, opReady_of hm hs ?_⟩
    have hmc' : (rd :: rest).map machineClass = (type_of_operation op).1.map registerClass := by
      rw [htys]; simp [hmc.2, ← hmc.1, hcls]
    have hne' : ∀ r ∈ rd :: rest, r ≠ .FP0 := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hdn
      · exact hne0 r (List.mem_cons_of_mem _ hr)
    simp only [genericOpReady, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨(map_length_eq hmc'), zip_classOK _ _ hne' hmc'⟩, hclassd⟩, by simp [htwo]⟩, ?_⟩, hrf⟩
    refine fixedOK_of _ _ fun i m r hc hr => ?_
    cases i with
    | zero => exact absurd hc (two_pin0 htwo m)
    | succ i => exact hpin (i + 1) m r hc hr
  · rename_i htwo
    refine opReady_of hm hs ?_
    have hmc' := hmc
    simp only [genericOpReady, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨map_length_eq hmc', zip_classOK _ _ hne0 hmc'⟩, hclassd⟩, by simp [htwo]⟩,
      fixedOK_of _ _ hpin⟩, hrf⟩

theorem move_of {s d : Nat} {a b : loc} (hx : MV X s d) (ha : allocatedLocation col s = .ok a)
    (hb : allocatedLocation col d = .ok b) : MoveOK cfg sig a b := by
  obtain ⟨hgs, hgd, hc, hni⟩ := hx
  obtain ⟨h1, c1⟩ := loc_of hcf hgs ha
  obtain ⟨h2, c2⟩ := loc_of hcf hgd hb
  refine ⟨h1, h2, ?_, notInc_of hcf hni hb⟩
  rcases c1 with c1 | c1
  · rcases c2 with c2 | c2
    · exact Or.inl (by rw [c1, c2, hc])
    · exact Or.inr (Or.inr c2)
  · exact Or.inr (Or.inl c1)

include hmach in
/-- **`XL` from `XC`** under the colouring facts, given that the parallel moves' locations
are `Shared` (moves from one location carry one class of value). -/
theorem xl_of_xc (x : XInstruction) (hx : XC cfg X x)
    (hsh : ∀ ss ds t1 t2 ls ld, x = .parmove ss ds t1 t2 → ss.mapM (allocatedLocation col) = .ok ls →
      ds.mapM (allocatedLocation col) = .ok ld → Shared (ls.zip ld)) : XL cfg sig col x := by
  cases x with
  | move s d | reload s d | spill s d => exact fun a b ha hb => move_of hcf hx ha hb
  | parmove ss ds t1 t2 =>
      intro ls ld r1 r2 hls hld h1 h2
      obtain ⟨hp, g1, g2⟩ := hx
      refine ⟨fun p hpm => ?_, hsh _ _ _ _ _ _ rfl hls hld, (reg_of hcf g1 h1).1, (reg_of hcf g2 h2).1⟩
      obtain ⟨q, hq, ha, hb⟩ := forall2_zip (mapM_forall2 hls) (mapM_forall2 hld) p hpm
      exact move_of hcf (hp q hq) ha hb
  | op op as d => exact fun ras rd hras hrd => opX_of hcf hmach hx hras hrd
  | load ch a as d =>
      intro ras rd hras hrd
      obtain ⟨hg, hcl, hld, -⟩ := hx
      obtain ⟨hne, hmc⟩ := regs_of hcf (fun v hv => hg v (List.mem_cons_of_mem _ hv))
        (mapM_forall2 hras)
      rw [hcl] at hmc
      obtain ⟨hdn, hdc⟩ := reg_of hcf (hg d List.mem_cons_self) hrd
      simp only [AsmgenEmission.Ready, ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true]
      refine ⟨⟨⟨addrReady_of hne hmc, by simp [hld]⟩, by simp [hld, regClass_of hdn, hdc]⟩, ?_⟩
      simp [CompCert4Lean.Backend.Lineartyping.wt_instr, BuiltinFacts.subtype_mreg]
  | store ch a as d =>
      intro ras rd hras hrd
      obtain ⟨hg, hcl, hld⟩ := hx
      obtain ⟨hne, hmc⟩ := regs_of hcf (fun v hv => hg v (List.mem_cons_of_mem _ hv))
        (mapM_forall2 hras)
      rw [hcl] at hmc
      obtain ⟨hdn, hdc⟩ := reg_of hcf (hg d List.mem_cons_self) hrd
      simp only [AsmgenEmission.Ready, ltlInstrReady, ltlToLinear, linearInstrReady, Bool.and_eq_true]
      refine ⟨⟨⟨addrReady_of hne hmc, by simp [hld]⟩, by simp [hld, regClass_of hdn, hdc]⟩, ?_⟩
      rfl
  | call sg t _ _ =>
      intro t' ht
      cases t with
      | inl v =>
          simp only [allocatedTarget, bind, Except.bind, pure, Except.pure] at ht
          split at ht
          · cases ht
          rename_i r hr
          cases ht
          obtain ⟨hg, hc⟩ := hx v rfl
          obtain ⟨hn, hcr⟩ := reg_of hcf hg hr
          simp [AsmgenEmission.Ready, ltlInstrReady, ltlToLinear, linearInstrReady, rosReady,
            isInt_of hn (hcr.trans hc), CompCert4Lean.Backend.Lineartyping.wt_instr]
      | inr _ =>
          simp only [allocatedTarget, pure, Except.pure] at ht
          cases ht
          rfl
  | tailcall sg t _ =>
      intro t' ht
      obtain ⟨hx, hwt⟩ := hx
      have hwt' := hwt (sigShell sig)
      simp only [CompCert4Lean.Backend.Lineartyping.wt_instr] at hwt'
      cases t with
      | inl v =>
          simp only [allocatedTarget, bind, Except.bind, pure, Except.pure] at ht
          split at ht
          · cases ht
          rename_i r hr
          cases ht
          obtain ⟨hg, hc⟩ := hx v rfl
          obtain ⟨hn, hcr⟩ := reg_of hcf hg hr
          simp [AsmgenEmission.Ready, ltlInstrReady, ltlToLinear, linearInstrReady, rosReady,
            isInt_of hn (hcr.trans hc), CompCert4Lean.Backend.Lineartyping.wt_instr, hwt']
      | inr _ =>
          simp only [allocatedTarget, pure, Except.pure] at ht
          cases ht
          simp [AsmgenEmission.Ready, ltlInstrReady, ltlToLinear, linearInstrReady, rosReady,
            CompCert4Lean.Backend.Lineartyping.wt_instr, hwt']
  | builtin ef as r =>
      intro as' r' has hr
      simp only [AsmgenEmission.Ready, ltlInstrReady, ltlToLinear, linearInstrReady, Bool.true_and,
        CompCert4Lean.Backend.Lineartyping.wt_instr, wt_builtin_res_true]
      refine CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.forallb_forall _ _ |>.mpr ?_
      intro l hl
      refine EmissionLocations.builtinArgs_q (Q := fun l =>
        CompCert4Lean.Backend.Lineartyping.loc_valid cfg (sigShell sig) l = true) ?_ has l hl
      intro v hv l hcol
      obtain ⟨hg, hns⟩ := hx.1 v hv
      cases l with
      | R _ => rfl
      | S sl o ty =>
          rcases hcf.stack v sl o ty hcol with rfl | e
          · exact (hcf.loc v _ hg hcol).1.2
          · exact absurd e (hns sl o ty)
  | cond c as _ _ =>
      intro ras hras
      obtain ⟨hg, hcl⟩ := hx
      obtain ⟨hne, hmc⟩ := regs_of hcf hg (mapM_forall2 hras)
      rw [hcl] at hmc
      simp only [condReady, Bool.and_eq_true, beq_iff_eq]
      exact ⟨map_length_eq hmc, zip_classOK _ _ hne hmc⟩
  | jumptable a _ =>
      intro r hr
      obtain ⟨hn, hc⟩ := reg_of hcf hx.1 hr
      exact isInt_of hn (hc.trans hx.2)
  | branch _ | ret _ => trivial

end

end CompCert4Lean.Allocator.AsmgenColours
